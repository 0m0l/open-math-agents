import FormalConjectures.ErdosProblems.«210»
noncomputable section
namespace E_
abbrev Q3:=ℝ
abbrev Q4:=ℂ
abbrev Q5:=SignType
abbrev Q6:=MvPolynomial
abbrev Q7:=Finset
alias Q8:=congrFun
alias Q9:=congrArg
alias Qa:=Or.inl
alias Qb:=Or.inr
alias Qc:=Ne.symm
alias Qd:=Subtype.ext
alias Qe:=Prod.ext
alias Qf:=Fin.ext
alias Qg:=Fin.sum_univ_three
alias Qh:=Pi.smul_apply
alias Qi:=QuotientAddGroup.induction_on
alias Qj:=Nat.sub_add_cancel
alias Qk:=Multiset.mem_toFinset
alias Ql:=Finset.card_image_of_injective
alias Qm:=Finset.card_image_of_injOn
alias Qn:=Finset.card_le_card
alias Qo:=Finset.card_union_le
alias Qp:=Finset.card_biUnion_le
alias Qq:=Finset.card_union_of_disjoint
alias Qr:=Finset.card_filter_add_card_filter_not
alias Qs:=Finset.card_insert_of_notMem
alias Qt:=Finset.card_erase_of_mem
alias Qu:=Finset.card_image_le
alias Qv:=Finset.card_pair
alias Qw:=Finset.card_singleton
alias Qx:=Finset.card_product
alias Qy:=Finset.card_filter
alias Qz:=Finset.card_erase_le
alias QA:=Finset.card_eq_zero
alias QB:=Finset.card_pos
alias QC:=Finset.eq_of_subset_of_card_le
alias QD:=Finset.filter_subset
alias QE:=Finset.sdiff_subset
alias QF:=Finset.union_subset
alias QG:=Finset.mem_filter
alias QH:=Finset.mem_image
alias QI:=Finset.mem_image_of_mem
alias QJ:=Finset.mem_union
alias QK:=Finset.mem_union_left
alias QL:=Finset.mem_union_right
alias QM:=Finset.mem_sdiff
alias QN:=Finset.mem_inter
alias QO:=Finset.mem_erase
alias QP:=Finset.mem_of_mem_erase
alias QQ:=Finset.mem_insert
alias QS:=Finset.mem_singleton
alias QT:=Finset.mem_singleton_self
alias QU:=Finset.mem_product
alias QV:=Finset.mem_biUnion
alias QW:=Finset.mem_coe
alias QX:=Finset.mem_univ
alias QY:=Finset.notMem_empty
alias QZ:=Finset.sum_le_sum
alias X1:=Finset.sum_congr
alias X2:=Finset.sum_const
alias X3:=Finset.sum_add_distrib
alias X4:=Finset.sum_mul
alias X5:=Finset.mul_sum
alias X6:=Finset.sum_comm
alias X7:=mul_ne_zero
alias X8:=mul_eq_zero
alias X9:=div_ne_zero
alias Xa:=sub_ne_zero
alias Xb:=sub_eq_zero
alias Xc:=neg_ne_zero
alias Xd:=pow_ne_zero
alias Xe:=inv_ne_zero
alias Xf:=one_ne_zero
alias Xg:=two_ne_zero
alias Xh:=inv_mul_cancel₀
alias Xi:=mul_left_cancel₀
alias Xj:=div_mul_cancel₀
alias Xk:=mul_div_cancel₀
alias Xl:=smul_eq_mul
alias Xn:=lt_of_le_of_ne
alias Xp:=lt_or_gt_of_ne
alias Xq:=le_of_lt
alias Xr:=Nat.mul_le_mul_left
alias Xt:=Nat.cast_nonneg
alias Xu:=Nat.cast_pos
alias Xv:=Nat.cast_ne_zero
alias Xw:=map_mul
alias Xx:=mul_zero
alias Xy:=zero_mul
alias Xz:=zero_smul
alias XA:=mul_comm
alias XB:=mul_assoc
alias XC:=add_comm
alias XD:=add_assoc
alias XE:=add_zero
alias XF:=zero_add
alias XG:=mul_one
alias XH:=one_mul
alias XI:=sub_self
alias XJ:=neg_neg
alias XK:=dif_pos
end E_
section
open scoped BigOperators Classical EuclideanGeometry
open Finset Matrix
open Function hiding eval
open EuclideanGeometry (mem_ordinaryLines)
namespace E_
noncomputable section
abbrev Vec3:=Fin 3->Q3
def dot3 (u v:Vec3):Q3:=u 0*v 0+u 1*v 1+u 2*v 2
def q8 (u v:Vec3):Vec3
 | ⟨0,_⟩ => u 1*v 2 - u 2*v 1
 | ⟨1,_⟩ => u 2*v 0 - u 0*v 2
 | ⟨2,_⟩ => u 0*v 1 - u 1*v 0
lemma qG (u v:Vec3):dot3 u v=dot3 v u:=by unfold dot3;ring
lemma zJ (c:Q3) (u v:Vec3):dot3 (c•u) v=c*dot3 u v:=by simp [dot3];ring
lemma zN (c:Q3) (u v:Vec3):dot3 u (c•v)=c*dot3 u v:=by simp [dot3];ring
lemma ww (u v w:Vec3):dot3 (u+v) w=dot3 u w+dot3 v w:=by simp [dot3];ring
lemma q0k (u v w:Vec3):dot3 u (v+w)=dot3 u v+dot3 u w:=by simp [dot3];ring
lemma jw (u v:Vec3):dot3 (-u) v = -dot3 u v:=by simp [dot3];ring
lemma q0j (u v:Vec3):dot3 u (-v) = -dot3 u v:=by simp [dot3];ring
lemma za {u:Vec3}:dot3 u u=0↔u=0:=
 ⟨fun h => by unfold dot3 at h;ext i;fin_cases i <;> (dsimp;nlinarith),by rintro rfl;simp [dot3]⟩
lemma zU (u v:Vec3):dot3 u (q8 u v)=0:=by dsimp [dot3,q8];ring
lemma wC (u v:Vec3):dot3 v (q8 u v)=0:=by dsimp [dot3,q8];ring
lemma j6 (u v:Vec3):q8 u v = -q8 v u:=by ext i;fin_cases i <;> (dsimp [q8];ring)
lemma jq (c:Q3) (u v:Vec3):q8 (c•u) v=c•q8 u v:=by ext i;fin_cases i <;> (dsimp [q8];ring)
lemma jj (c:Q3) (u v:Vec3):q8 u (c•v)=c•q8 u v:=by ext i;fin_cases i <;> (dsimp [q8];ring)
lemma kA (u:Vec3):q8 u u=0:=by ext i;fin_cases i <;> (dsimp [q8];ring)
lemma k6 (u v w:Vec3):q8 (q8 u v) w=dot3 u w•v - dot3 v w•u:=by ext i;fin_cases i <;> (dsimp [q8,dot3];ring)
lemma qq {u v:Vec3} (hu:u≠0):q8 u v=0 ↔ ∃ c:Q3,v=c•u:=
 ⟨λ h => ⟨dot3 v u / dot3 u u,by
  have h1:dot3 u u•v - dot3 v u•u=0:=by rw [<- k6,h];ext i;fin_cases i <;> simp [q8]
  rw [div_eq_inv_mul,mul_smul,<- Xb.mp h1,inv_smul_smul₀ (mt za.mp hu)]⟩,
  by rintro ⟨c,rfl⟩;rw [jj,kA,smul_zero]⟩
lemma qb {u v w:Vec3} (h1:q8 u v≠0) (h2:dot3 u w=0) (h0:dot3 v w=0) :
 ∃ c:Q3,w=c•q8 u v:=(qq h1).mp (by rw [k6,h2,h0,Xz,Xz,XI])
def rp2S:Setoid {x:Vec3 // x≠0} where
 r u v:=∃ c:Q3,c≠0/\u.1=c•v.1
 iseqv:=⟨fun _ => ⟨1,Xf,by simp⟩,fun ⟨c,hc,h⟩ => ⟨c⁻¹,Xe hc,by rw [h,inv_smul_smul₀ hc]⟩,
  fun ⟨c,hc,h1⟩ ⟨d,hd,h2⟩ => ⟨c*d,X7 hc hd,by rw [h1,h2,mul_smul]⟩⟩
def RP2:Type:=Quotient rp2S
namespace RP2
def mk (v:Vec3) (hv:v≠0):RP2:=Quotient.mk rp2S ⟨v,hv⟩
lemma qg {u v:Vec3} {hu:u≠0} {hv:v≠0}:mk u hu=mk v hv ↔ ∃ c:Q3,c≠0/\u=c•v:=Quotient.eq (r:=rp2S)
def rep (p:RP2):Vec3:=(Quotient.out p).1
lemma rep_ne_zero (p:RP2):p.rep≠0:=(Quotient.out p).2
lemma qT (p:RP2):mk p.rep p.rep_ne_zero=p:=Quotient.out_eq p
lemma zf {v:Vec3} (hv:v≠0):∃ c:Q3,c≠0/\(mk v hv).rep=c•v:=qg.mp (qT _)
lemma wy (p q:RP2):p=q↔q8 p.rep q.rep=0:=by
 have h:=@qg p.rep q.rep p.rep_ne_zero q.rep_ne_zero;rw [qT,qT] at h;rw [h];refine ⟨fun ⟨_,_,e⟩ => by rw [e,jq,kA,smul_zero],fun e => ?_⟩
 rw [j6,neg_eq_zero] at e;obtain ⟨c,hc⟩:=(qq q.rep_ne_zero).mp e;exact ⟨c,fun h0 => p.rep_ne_zero (by simpa [h0] using hc),hc⟩
def inc (p l:RP2):Prop:=dot3 p.rep l.rep=0
lemma qu {u v:Vec3} (hu:u≠0) (hv:v≠0):inc (mk u hu) (mk v hv)↔dot3 u v=0:=by
 obtain ⟨_,a,h1⟩:=zf hu;obtain ⟨_,b,h2⟩:=zf hv;simp [inc,h1,h2,zJ,zN,a,b]
lemma wY (p l:RP2):inc p l↔inc l p:=by unfold inc;rw [qG]
lemma qO {p q:RP2} (h0:p≠q):q8 p.rep q.rep≠0:=λ h => h0 ((wy p q).mpr h)
def join (p q:RP2) (h0:p≠q):RP2:=mk (q8 p.rep q.rep) (qO h0)
lemma zx {p q:RP2} (h0:p≠q):inc p (join p q h0):=by
 obtain ⟨_,_,h⟩:=zf (qO h0);simp [inc,join,h,zN,zU]
lemma zw {p q:RP2} (h0:p≠q):inc q (join p q h0):=by
 obtain ⟨_,_,h⟩:=zf (qO h0);simp [inc,join,h,zN,wC]
lemma qw {p q l:RP2} (h1:p≠q) (hp:inc p l) (hq:inc q l):l=join p q h1:=by
 rw [<- qT l,join,qg];obtain ⟨c,hc⟩:=qb (qO h1) hp hq;exact ⟨c,fun h0 => l.rep_ne_zero (by simpa [h0] using hc),hc⟩
lemma jv {p q l₁ l₂:RP2} (hl:l₁≠l₂) (h2:inc p l₁) (h3:inc p l₂) (h1:inc q l₁) (h0:inc q l₂):p=q:=
 (qw hl ((wY _ _).mp h2) ((wY _ _).mp h3)).trans (qw hl ((wY _ _).mp h1) ((wY _ _).mp h0)).symm
lemma jL (M:GL (Fin 3) Q3) {v:Vec3} (hv:v≠0):M.val.mulVec v≠0:=λ h =>
 hv <| by simpa [mulVec_mulVec] using Q9 M⁻¹.val.mulVec h
lemma zR (M:GL (Fin 3) Q3) {w:Vec3} (hw:w≠0):M⁻¹.val.transpose.mulVec w≠0:=λ h =>
 hw <| by simpa [mulVec_mulVec,<- transpose_mul] using Q9 M.val.transpose.mulVec h
def qI (M:GL (Fin 3) Q3) (p:RP2):RP2:=mk (M.val.mulVec p.rep) (jL M p.rep_ne_zero)
def qR (M:GL (Fin 3) Q3) (l:RP2):RP2:=mk (M⁻¹.val.transpose.mulVec l.rep) (zR M l.rep_ne_zero)
lemma kD (M:GL (Fin 3) Q3) {v:Vec3} (hv:v≠0):qI M (mk v hv)=mk (M.val.mulVec v) (jL M hv):=by
 obtain ⟨c,hc,h⟩:=zf hv;exact qg.mpr ⟨c,hc,by rw [h,mulVec_smul]⟩
lemma kU (M:GL (Fin 3) Q3) {w:Vec3} (hw:w≠0):qR M (mk w hw)=mk (M⁻¹.val.transpose.mulVec w) (zR M hw):=by
 obtain ⟨c,hc,h⟩:=zf hw;exact qg.mpr ⟨c,hc,by rw [h,mulVec_smul]⟩
lemma qD (M:GL (Fin 3) Q3) (p l:RP2):inc (qI M p) (qR M l)↔inc p l:=by
 rw [qI,qR,qu];have hd:∀ u v,dot3 (M.val.mulVec u) v=dot3 u (M.val.transpose.mulVec v):=fun _ _ => by simp only [dot3,mulVec,dotProduct,Qg,transpose_apply];ring
 rw [hd,mulVec_mulVec,<- transpose_mul];simp [inc]
lemma zh (M:GL (Fin 3) Q3):Injective (qI M):=
 LeftInverse.injective (g:=qI M⁻¹) λ p => by
  change qI M⁻¹ (mk _ _)=p;rw [kD];conv_rhs => rw [<- qT p]
  exact qg.mpr ⟨1,Xf,by simp [mulVec_mulVec]⟩
lemma zM (M:GL (Fin 3) Q3) (l:RP2):qR M (qR M⁻¹ l)=l:=by
 change qR M (mk _ _)=l;rw [kU];conv_rhs => rw [<- qT l]
 exact qg.mpr ⟨1,Xf,by simp [mulVec_mulVec,<- transpose_mul]⟩
lemma jW (M:GL (Fin 3) Q3):Injective (qR M):=
 LeftInverse.injective (g:=qR M⁻¹) fun l => by simpa using zM M⁻¹ l
def qJ (P:Q7 RP2) (l:RP2):Q7 RP2:=P.filter (λ p => inc p l)
def k9 (p q:RP2):RP2:=if h:p≠q then join p q h else p
def qZ (P:Q7 RP2):Q7 RP2:=((P ×ˢ P).filter (λ pq => pq.1≠pq.2)).image (λ pq => k9 pq.1 pq.2)
lemma qU {P:Q7 RP2} {l:RP2}:l∈qZ P↔2<=(qJ P l).card:=by
 rw [Nat.succ_le_iff,one_lt_card_iff,qZ];simp only [QH,QG,QU,Prod.exists,qJ];refine ⟨fun ⟨p,q,⟨⟨a,b⟩,h⟩,e⟩ => ?_,fun ⟨p,q,⟨a,c⟩,⟨b,d⟩,h⟩ => ⟨p,q,⟨⟨a,b⟩,h⟩,by simp [k9,h,(qw h c d).symm]⟩⟩
 simp only [k9,XK h] at e;exact ⟨p,q,⟨a,e▸zx h⟩,⟨b,e▸zw h⟩,h⟩
def qK (P:Q7 RP2):Q7 RP2:=(qZ P).filter (λ l => (qJ P l).card=2)
lemma wi {P:Q7 RP2} {l:RP2}:l∈qK P↔(qJ P l).card=2:=by simp only [qK,QG,qU];omega
def q5 (P:Q7 RP2):Prop:=∀ l:RP2,∃ p∈P,¬ inc p l
lemma jZ (M:GL (Fin 3) Q3) (P:Q7 RP2) (l:RP2):qJ (P.image (qI M)) (qR M l)=(qJ P l).image (qI M):=by
 rw [qJ,qJ,filter_image];congr 1;ext p;simp [qD]
lemma wc (M:GL (Fin 3) Q3) (P:Q7 RP2):(qK (P.image (qI M))).card=(qK P).card:=by
 rw [show qK (P.image (qI M))=(qK P).image (qR M) by
  ext l;simp only [wi,QH]
  refine ⟨λ h => ⟨qR M⁻¹ l,?_,zM M l⟩,
   by rintro ⟨_,hl,rfl⟩;rwa [jZ,Ql _ (zh M)]⟩
  have h1:=jZ M P (qR M⁻¹ l);rw [zM] at h1
  rwa [h1,Ql _ (zh M)] at h,Ql _ (jW M)]
def jB (p:EuclideanSpace Q3 (Fin 2)):RP2:=mk ![p 0,p 1,1] (by intro h;have:=Q8 h 2;simp at this)
lemma j5:Injective jB:=λ a b h => by
 obtain ⟨c,_,e⟩:=qg.mp h;have hc:1=c:=by simpa using Q8 e 2
 subst hc;ext i;fin_cases i <;> [simpa using Q8 e 0;simpa using Q8 e 1]
def jAff {a b:ℝ²} (h:a≠b):RP2:=join (jB a) (jB b) (λ e => h (j5 e))
lemma kX {a b x:ℝ²} (h3:a≠b):inc (jB x) (jAff h3)↔x∈line[Q3,a,b]:=by
 let v (p:ℝ²):Vec3:=![p 0,p 1,1];have nz (p:ℝ²):v p≠0:=fun h => by simpa [v] using Q8 h 2
 obtain ⟨_,ha,h1⟩:=zf (nz a);obtain ⟨_,hb,h2⟩:=zf (nz b);suffices (x 0 - a 0)*(b 1 - a 1) - (x 1 - a 1)*(b 0 - a 0)=0↔x∈line[Q3,a,b] by
  rw [<- this,jB,jAff,join,qu];change dot3 (v x) (q8 (jB a).rep (jB b).rep)=0↔_
  rw [show (jB a).rep=_ from h1,show (jB b).rep=_ from h2,jq,jj,zN,zN,
   show dot3 (v x) (q8 (v a) (v b)) = -((x 0 - a 0)*(b 1 - a 1) - (x 1 - a 1)*(b 0 - a 0)) by dsimp [v,dot3,q8];ring]
  simp only [X8,ha,hb,false_or,neg_eq_zero]
 have lm (t:Q3) (i:Fin 2):(AffineMap.lineMap a b t) i=t*(b i - a i)+a i:=by simp [AffineMap.lineMap_apply]
 rw [mem_affineSpan_pair_iff_exists_lineMap_eq];refine ⟨fun h => ?_,by rintro ⟨t,rfl⟩;rw [lm,lm];ring⟩
 have hd:(b 0 - a 0)^2+(b 1 - a 1)^2≠0:=fun h0 => h3 <| by ext i;fin_cases i <;> (dsimp;nlinarith)
 refine ⟨((x 0 - a 0)*(b 0 - a 0)+(x 1 - a 1)*(b 1 - a 1)) / ((b 0 - a 0)^2+(b 1 - a 1)^2),?_⟩;ext i;rw [lm];fin_cases i
 · change _*(b 0 - a 0)+a 0=x 0;field_simp;linear_combination -(b 1 - a 1)*h
 · change _*(b 1 - a 1)+a 1=x 1;field_simp;linear_combination (b 0 - a 0)*h
lemma ke (s:Q7 (EuclideanSpace Q3 (Fin 2))) :
  ¬ Collinear Q3 (s:Set (EuclideanSpace Q3 (Fin 2)))↔q5 (s.image jB):=by
 refine ⟨λ h l => ?_,λ h hc => ?_⟩
 · by_contra! ha;apply h
   by_cases h2:1 < s.card
   · obtain ⟨a,h1,b,hb,h0⟩:=one_lt_card.mp h2
     have hl:l=jAff h0:=qw _ (ha _ (QI _ h1)) (ha _ (QI _ hb));refine (collinear_iff_of_mem (QW.mpr h1)).mpr ⟨b - a,λ x hx => ?_⟩
     obtain ⟨t,ht⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp <| (kX h0).mp (hl▸ha _ (QI _ (QW.mp hx)));exact ⟨t,by simpa [AffineMap.lineMap_apply,XC] using ht.symm⟩
   · exact Erdos210.collinear_of_card_lt_three (by omega)
 · by_cases h2:1 < s.card
   · obtain ⟨a,ha,b,hb,h0⟩:=one_lt_card.mp h2
     obtain ⟨_,hq,hn⟩:=h (jAff h0);obtain ⟨x,hx,rfl⟩:=QH.mp hq;exact hn ((kX h0).mpr (hc.mem_affineSpan_of_mem_of_ne ha hb hx h0))
   · obtain ⟨a,ha⟩:=card_le_one_iff_subset_singleton.mp (Nat.le_of_not_lt h2)
     obtain ⟨_,hq,hn⟩:=h (mk ![0,1,-(a 1)] (by intro e;simpa using Q8 e 1))
     obtain ⟨x,hx,rfl⟩:=QH.mp hq;rw [QS.mp (ha hx)] at hn;exact hn (by rw [jB,qu];simp [dot3])
lemma kK (s:Q7 (EuclideanSpace Q3 (Fin 2))) :
  (qK (s.image jB)).card=(EuclideanGeometry.ordinaryLines s).card:=by
 let F l:=s.filter (λ x => inc (jB x) l)
 have hi l:(F l).image jB=qJ (s.image jB) l:=by rw [qJ,filter_image]
 have hf {a b} (h:a≠b):F (jAff h)=s.filter (· ∈ line[Q3,a,b]):=by ext x;simp [F,kX h]
 have h2 l (hl:l∈qK (s.image jB)):∃ (a b:ℝ²) (h0:a≠b),a∈s/\b∈s/\l=jAff h0/\F l={a,b}:=by
  obtain ⟨a,b,h0,t⟩:=card_eq_two.mp (by rw [<- Ql _ j5,hi,wi.mp hl])
  have ha:=QG.mp (t▸mem_insert_self a {b});have hb:=QG.mp (t▸mem_insert_of_mem (QT b));exact ⟨a,b,h0,ha.1,hb.1,qw _ ha.2 hb.2,t⟩
 refine card_bij (λ l _ => affineSpan Q3 (F l:Set _)) ?_ ?_ ?_
 · intro l hl;obtain ⟨a,b,h0,ha,hb,e,t⟩:=h2 l hl
   rw [mem_ordinaryLines,t,coe_pair];exact ⟨⟨a,ha,b,hb,h0,rfl⟩,by rw [<- hf h0,<- e,t,Qv h0]⟩
 · intro x hx y hy h1
   obtain ⟨a,b,_,_,_,e1,t1⟩:=h2 x hx;obtain ⟨c,d,h3,_,_,e2,t2⟩:=h2 y hy;rw [t1,t2,coe_pair,coe_pair] at h1;rw [e1]
   exact (qw _ (e2▸(kX h3).mpr (h1▸left_mem_affineSpan_pair Q3 a b))
    (e2▸(kX h3).mpr (h1▸right_mem_affineSpan_pair Q3 a b))).symm
 · intro L hL;obtain ⟨⟨a,ha,b,hb,h0,rfl⟩,hc⟩:=mem_ordinaryLines.mp hL
   have t:F (jAff h0)={a,b}:=by
    rw [hf h0];exact (QC (insert_subset (QG.mpr ⟨ha,left_mem_affineSpan_pair Q3 a b⟩)
     (singleton_subset_iff.mpr (QG.mpr ⟨hb,right_mem_affineSpan_pair Q3 a b⟩))) (by rw [hc,Qv h0])).symm
   exact ⟨jAff h0,wi.mpr (by rw [<- hi,t,Ql _ j5,Qv h0]),by rw [t,coe_pair]⟩
open MvPolynomial LinearMap Module Submodule
def qf (f:Q6 (Fin 3) Q3) (p:RP2):Prop:=eval p.rep f=0
lemma jO {d:ℕ} {f:Q6 (Fin 3) Q3} (hf:f.IsHomogeneous d) (c:Q3) (v:Vec3) :
  eval (c•v) f=c^d*eval v f:=by
 rw [eval_eq',eval_eq',X5];refine X1 rfl λ e he => ?_
 have hd : ∑ i:Fin 3,e i=d:=by simpa [Finsupp.weight_apply,Finsupp.sum_fintype] using hf (mem_support_iff.mp he)
 simp only [Qh,Xl,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,hd];ring
lemma zv {d:ℕ} {f:Q6 (Fin 3) Q3} (hf:f.IsHomogeneous d) {v:Vec3} (hv:v≠0) :
 qf f (mk v hv)↔eval v f=0:=by obtain ⟨c,hc,h⟩:=zf hv;simp [qf,h,jO hf,Xd d hc]
def jf (l:RP2):Q6 (Fin 3) Q3:=C (l.rep 0)*X 0+C (l.rep 1)*X 1+C (l.rep 2)*X 2
lemma ko (l:RP2) (v:Vec3):eval v (jf l)=dot3 v l.rep:=by simp only [jf,dot3,map_add,Xw,eval_C,eval_X];ring
lemma jF (l p:RP2):qf (jf l) p↔inc p l:=by unfold qf inc;rw [ko]
lemma zs (l:RP2):(jf l).IsHomogeneous 1:=((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_C_mul_X _ _)
lemma ku (l:RP2):jf l≠0:=fun h => l.rep_ne_zero <| za.mp (by rw [<- ko,h,map_zero])
abbrev CI:={p:Fin 4 × Fin 4 // p.1.1+p.2.1<=3}
abbrev CV:=homogeneousSubmodule (Fin 3) Q3 3
def cm (p:CI):Fin 3 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![p.1.1.1,p.1.2.1,3 - p.1.1.1 - p.1.2.1]
lemma cmD (p:CI):(cm p).degree=3:=by
 change (cm p).sum (fun _ n => n)=3;rw [Finsupp.sum_fintype _ _ (by simp),Qg]
 change p.1.1.1+p.1.2.1+(3 - p.1.1.1 - p.1.2.1)=3;have:=p.2;omega
lemma cmI:Injective cm:=λ _ _ h =>
 Qd (Qe (Qf (Q8 (Finsupp.equivFunOnFinite.symm.injective h) 0)) (Qf (Q8 (Finsupp.equivFunOnFinite.symm.injective h) 1)))
def cEq:CV ≃ₗ[Q3] (CI->Q3) where
 toFun f p:=coeff (cm p) f.1
 map_add' _ _:=by ext;simp
 map_smul' _ _:=by ext;simp
 invFun c:=⟨∑ p:CI,monomial (cm p) (c p),IsHomogeneous.sum _ _ _ λ p _ => isHomogeneous_monomial (c p) (cmD p)⟩
 left_inv f:=Qd <| MvPolynomial.ext _ _ λ d => by
  simp only [coeff_sum,coeff_monomial]
  by_cases hd:d.degree=3
  · have hs:d 0+d 1+d 2=3:=by change d.sum (fun _ n => n)=3 at hd;rwa [Finsupp.sum_fintype _ _ (by simp),Qg] at hd
    let h1:CI:=⟨(⟨d 0,by omega⟩,⟨d 1,by omega⟩),by dsimp;omega⟩
    have h0:cm h1=d:=by ext k;fin_cases k <;> (simp [cm,h1];try omega)
    rw [sum_eq_single_of_mem h1 (QX _) λ q _ hq => if_neg (λ h => hq (cmI (h.trans h0.symm))),if_pos h0,h0]
  · rw [f.2.coeff_eq_zero hd];exact sum_eq_zero fun p _ => if_neg (by rintro rfl;exact hd (cmD p))
 right_inv c:=by ext p;simp only [coeff_sum,coeff_monomial];rw [sum_eq_single_of_mem p (QX _) fun q _ hq => if_neg (cmI.ne hq),if_pos rfl]
lemma q1a:Fintype.card CI=10:=by decide
lemma jS (pts:Fin 9->RP2) :
  ∃ f:Q6 (Fin 3) Q3,f≠0/\f.IsHomogeneous 3 /\ ∀ i,qf f (pts i):=by
 let ev:(CI->Q3) →ₗ[Q3] (Fin 9->Q3):=⟨⟨fun c i => eval (pts i).rep (cEq.symm c).1,fun _ _ => by ext;simp⟩,fun _ _ => by ext;simp⟩
 obtain ⟨c,hc,h0⟩:=exists_mem_ne_zero_of_ne_bot (show ker ev ≠ ⊥ from λ h => by
  have:=finrank_le_finrank_of_injective (ker_eq_bot.mp h);rw [finrank_fintype_fun_eq_card,q1a,finrank_fin_fun] at this;omega)
 exact ⟨(cEq.symm c).1,λ h => h0 (cEq.symm.map_eq_zero_iff.mp (Qd h)),(cEq.symm c).2,λ i => Q8 (mem_ker.mp hc) i⟩
def mc (a b c:RP2):CV:=⟨jf a*jf b*jf c,((zs _).mul (zs _)).mul (zs _)⟩
lemma q0c (a b c:RP2) (v:Vec3):eval v (mc a b c).1=dot3 v a.rep*dot3 v b.rep*dot3 v c.rep:=by simp [mc,ko]
theorem q09
  (L M:Fin 3->RP2) (P:Fin 3->Fin 3->RP2)
  (h4:∀ i j,L i≠M j) (h2:∀ i j,inc (P i j) (L i)) (h3:∀ i j,inc (P i j) (M j))
  (h5:∀ i₁ j₁ i₂ j₂,P i₁ j₁=P i₂ j₂->i₁=i₂/\j₁=j₂)
  (C:Q6 (Fin 3) Q3) (h6:C.IsHomogeneous 3)
  (hy:∀ i j,¬ (i=2/\j=2)->qf C (P i j)):qf C (P 2 2):=by
 have hp:∀ {i₁ j₁ i₂ j₂},(i₁≠i₂\/j₁≠j₂)->P i₁ j₁≠P i₂ j₂:=λ h e => let ⟨a,b⟩:=h5 _ _ _ _ e;h.elim (· a) (· b)
 have hL:∀ {i j k},i≠k->¬ inc (P i j) (L k):=λ {i j k} h hi => hp (.inl h) (jv (h4 k j) hi (h3 i j) (h2 k j) (h3 k j))
 have hM:∀ {i j k},j≠k->¬ inc (P i j) (M k):=λ {i j k} h hi => hp (.inr h) (jv (h4 i k) (h2 i j) hi (h2 i k) (h3 i k))
 let S:Q7 (Fin 3 × Fin 3):=univ.erase (2,2);let Q (x:S):=P x.1.1 x.1.2;let ev:CV →ₗ[Q3] (S->Q3):=⟨⟨fun f x => eval (Q x).rep f.1,fun _ _ => by ext;simp⟩,fun _ _ => by ext;simp⟩
 have h0 (a b c:RP2) (x:S) (h:inc (Q x) a\/inc (Q x) b\/inc (Q x) c):ev (mc a b c) x=0:=by
  rw [show ev (mc a b c) x=_ from q0c a b c (Q x).rep];rcases h with h | h | h <;> simp [show dot3 _ _=0 from h]
 have h1 (a b c:RP2) (x:S) (ha:¬ inc (Q x) a) (hb:¬ inc (Q x) b) (hc:¬ inc (Q x) c):ev (mc a b c) x≠0:=by
  rw [show ev (mc a b c) x=_ from q0c a b c (Q x).rep];exact X7 (X7 ha hb) hc
 have h7 {r c} (h:(r,c)∈S):¬ (r=2/\c=2):=by simpa [S] using h
 have hB:Surjective ev:=by
  let sw (k:Fin 3):Fin 3:=if k=0 then 1 else 0;have h8:∀ x y:Fin 3,x≠2->y=x\/y=2\/y=sw x:=by decide
  have hsw':∀ x:Fin 3,x≠2->sw x≠x:=by decide
  have hn:(2:Fin 3)≠0:=by decide
  have hl:(2:Fin 3)≠1:=by decide
  have hu:∀ s:S,∃ f:CV,ev f s≠0 /\ ∀ t:S,t≠s->ev f t=0:=by
   rintro ⟨⟨i,j⟩,hs⟩
   by_cases hi:i=2
   · subst hi;have hj:j≠2:=λ h => h7 hs ⟨rfl,h⟩
     refine ⟨mc (M (sw j)) (L 0) (L 1),h1 _ _ _ _ (hM (hsw' j hj).symm) (hL hn) (hL hl),λ ⟨⟨r,c⟩,hrc⟩ hts => h0 _ _ _ _ ?_⟩
     fin_cases r <;> first | exact .inr (.inl (h2 _ _)) | exact .inr (.inr (h2 _ _)) | (rcases h8 j c hj with rfl | rfl | rfl <;> first | exact (hts rfl).elim | exact (h7 hrc ⟨rfl,rfl⟩).elim | exact .inl (h3 _ _))
   · by_cases hj:j=2
     · subst hj;refine ⟨mc (L (sw i)) (M 0) (M 1),h1 _ _ _ _ (hL (hsw' i hi).symm) (hM hn) (hM hl),λ ⟨⟨r,c⟩,hrc⟩ hts => h0 _ _ _ _ ?_⟩
       fin_cases c <;> first | exact .inr (.inl (h3 _ _)) | exact .inr (.inr (h3 _ _)) | (rcases h8 i r hi with rfl | rfl | rfl <;> first | exact (hts rfl).elim | exact (h7 hrc ⟨rfl,rfl⟩).elim | exact .inl (h2 _ _))
     · have hd:P i 2≠P 2 j:=hp (.inl hi)
       refine ⟨mc (L (sw i)) (M (sw j)) (join (P i 2) (P 2 j) hd),
        h1 _ _ _ _ (hL (hsw' i hi).symm) (hM (hsw' j hj).symm) λ hN =>
         hL (Qc hi) (((qw (hp (.inr hj)) hN (zx hd)).trans (qw _ (h2 i j) (h2 i 2)).symm)▸zw hd),
        λ ⟨⟨r,c⟩,hrc⟩ hts => h0 _ _ _ _ ?_⟩
       rcases h8 i r hi with rfl | rfl | rfl <;> (try rcases h8 j c hj with rfl | rfl | rfl) <;> first | exact (hts rfl).elim | exact (h7 hrc ⟨rfl,rfl⟩).elim | exact .inl (h2 _ _) | exact .inr (.inl (h3 _ _)) | exact .inr (.inr (zx hd)) | exact .inr (.inr (zw hd))
  intro y;choose f hf hf0 using hu;refine ⟨∑ s:S,(y s / ev (f s) s)•f s,funext λ t => ?_⟩
  simp only [map_sum,map_smul,Finset.sum_apply,Qh,Xl];rw [sum_eq_single_of_mem t (QX _) fun s _ hst => by rw [hf0 s t hst.symm,Xx],Xj _ (hf t)]
 let ev':(CI->Q3) →ₗ[Q3] (S->Q3):=ev.comp cEq.symm.toLinearMap;have hr:finrank Q3 (ker ev')=2:=by
  have h:=finrank_range_add_finrank_ker ev';rw [range_eq_top.mpr (show Surjective ev' from hB.comp cEq.symm.surjective),finrank_top,finrank_fintype_fun_eq_card,finrank_fintype_fun_eq_card,Fintype.card_coe,show S.card=8 by decide,q1a] at h;omega
 let fL:=mc (L 0) (L 1) (L 2);let fM:=mc (M 0) (M 1) (M 2);have memK {f:CV} (h:ev f=0):cEq f∈ker ev':=by simp [mem_ker,ev',h]
 let b:Fin 2->ker ev':=![⟨cEq fL,memK <| funext fun ⟨⟨r,_⟩,_⟩ => h0 _ _ _ _ (by fin_cases r <;> simp [Q,h2])⟩,
  ⟨cEq fM,memK <| funext fun ⟨⟨_,c⟩,_⟩ => h0 _ _ _ _ (by fin_cases c <;> simp [Q,h3])⟩]
 have pk:∀ {a b' l:RP2} (m:Fin 3->RP2),a≠b'->inc a l->inc b' l->(∀ k,m k≠l) ->
   ∃ v:Vec3,dot3 v l.rep=0 /\ ∀ k,dot3 v (m k).rep≠0:=by
  intro a b' l m hm ha hb hq;let r k:=-dot3 a.rep (m k).rep / dot3 b'.rep (m k).rep;set t:=univ.sup' ⟨0,QX _⟩ r+1;refine ⟨a.rep+t•b'.rep,by rw [ww,zJ,show dot3 a.rep l.rep=0 from ha,show dot3 b'.rep l.rep=0 from hb];ring,fun k h => ?_⟩
  rw [ww,zJ] at h
  by_cases hbm:dot3 b'.rep (m k).rep=0
  · exact hq k ((qw hm (by rw [hbm,Xx,XE] at h;exact h) hbm).trans (qw hm ha hb).symm)
  · have:r k < t:=lt_add_of_le_of_pos (le_sup' r (QX k)) zero_lt_one
    have:t=r k:=by dsimp [r];field_simp;linarith
    linarith
 have hx:LinearIndependent Q3 b:=Fintype.linearIndependent_iff.mpr λ g hg => by
  have h9 v:g 0*(dot3 v (L 0).rep*dot3 v (L 1).rep*dot3 v (L 2).rep) +
    g 1*(dot3 v (M 0).rep*dot3 v (M 1).rep*dot3 v (M 2).rep)=0:=by
   simpa [b,Fin.sum_univ_two,map_add,map_smul,smul_eq_C_mul,fL,fM,q0c] using Q9 (λ x:ker ev' => eval v (cEq.symm x.1).1) hg
  have hh:(0:Fin 3)≠1:=by decide
  obtain ⟨v,ho,hw⟩:=pk M (hp (.inr hh)) (h2 0 0) (h2 0 1) λ k => (h4 0 k).symm
  obtain ⟨w,hA,hz⟩:=pk L (hp (.inl hh)) (h3 0 0) (h3 1 0) λ k => h4 k 0
  have h1:=h9 v;simp [ho,hw] at h1;have h0:=h9 w;simp [hA,hz] at h0;intro i;fin_cases i <;> assumption
 have ht:span Q3 (Set.range b) = ⊤:=eq_top_of_finrank_eq (by rw [finrank_span_eq_card hx,Fintype.card_fin,hr])
 obtain ⟨c,hc⟩:=(mem_span_range_iff_exists_fun Q3).mp (show (⟨cEq ⟨C,h6⟩,memK <| funext fun ⟨⟨r,c⟩,hrc⟩ => hy r c (h7 hrc)⟩:ker ev')∈span Q3 (Set.range b) by rw [ht];trivial)
 unfold qf;rw [show C=c 0•fL.1+c 1•fM.1 by simpa [b,Fin.sum_univ_two,map_add,map_smul] using (Q9 (fun x:ker ev' => (cEq.symm x.1).1) hc).symm]
 simp only [smul_eq_C_mul,map_add,Xw,eval_C,fL,fM,q0c,
  show dot3 (P 2 2).rep (L 2).rep=0 from h2 2 2,show dot3 (P 2 2).rep (M 2).rep=0 from h3 2 2];ring
end RP2
end
end E_
end
section
open scoped BigOperators Classical
open MvPolynomial Finset Matrix
namespace E_
lemma hdeg {K:Type*} [CommRing K] {n d:ℕ} {P:Q6 (Fin n) K}
 (h:P.IsHomogeneous d) {m} (hm:coeff m P≠0) : ∑ i,m i=d:=by
 simpa [Finsupp.weight_apply,Finsupp.sum_fintype] using h hm
section LinSubst
variable {K:Type*} [CommRing K]
def zD (M:Matrix (Fin 3) (Fin 3) K) :
 Q6 (Fin 3) K →ₐ[K] Q6 (Fin 3) K:=
 aeval λ i:Fin 3 => ∑ j:Fin 3,C (M i j)*X j
lemma j7 (M:Matrix (Fin 3) (Fin 3) K) (i:Fin 3) :
 zD M (X i) = ∑ j:Fin 3,C (M i j)*X j:=by simp [zD]
lemma kP (M:Matrix (Fin 3) (Fin 3) K) (c:K) :
 zD M (C c)=C c:=by simp [zD]
lemma z6 (M:Matrix (Fin 3) (Fin 3) K) (P:Q6 (Fin 3) K) (v:Fin 3->K) :
 eval v (zD M P)=eval (M.mulVec v) P:=by
 induction P using MvPolynomial.induction_on with
 | C _ => simp [zD] | add _ _ a b => simp [a,b] | mul_X _ _ a => simp [a,j7,mulVec,dotProduct]
lemma jI:zD (1:Matrix (Fin 3) (Fin 3) K)=AlgHom.id K _:=
 algHom_ext fun i => by simp [j7,one_apply]
lemma k3 (M N:Matrix (Fin 3) (Fin 3) K) :
 (zD M).comp (zD N)=zD (N*M):=
 algHom_ext λ i => by
  simp only [AlgHom.comp_apply,j7,map_sum,Xw,kP,mul_apply,X5,X4];rw [X6];exact X1 rfl fun _ _ => X1 rfl fun _ _ => by ring
def kM (g:GL (Fin 3) K) :
 Q6 (Fin 3) K ≃ₐ[K] Q6 (Fin 3) K:=
 AlgEquiv.ofAlgHom (zD g.1) (zD (g⁻¹).1)
  (by rw [k3,show (g⁻¹).1*g.1=1 from g.inv_mul,jI])
  (by rw [k3,show g.1*(g⁻¹).1=1 from g.mul_inv,jI])
lemma zT (M:Matrix (Fin 3) (Fin 3) K) {P:Q6 (Fin 3) K} {d:ℕ}
 (hP:P.IsHomogeneous d):(zD M P).IsHomogeneous d:=by
 have hl (i:Fin 3):(zD M (X i)).IsHomogeneous 1:=by
  rw [j7];exact IsHomogeneous.sum _ _ _ fun j _ => by simpa using (isHomogeneous_C _ (M i j)).mul (isHomogeneous_X K j)
 rw [P.as_sum,map_sum];refine IsHomogeneous.sum _ _ _ λ s hs => ?_
 rw [monomial_eq,Xw,kP,Finsupp.prod,map_prod];have hp (t:Q7 (Fin 3)):(∏ i∈t,zD M (X i)^s i).IsHomogeneous (∑ i∈t,s i):=by
  induction t using Finset.induction_on with
  | empty => simpa using isHomogeneous_one (Fin 3) K
  | insert a t h ih => rw [prod_insert h,sum_insert h];exact (by simpa using (hl a).pow (s a):IsHomogeneous _ (s a)).mul ih
 have hd : ∑ i∈s.support,s i=d:=by simpa [Finsupp.weight_apply,Finsupp.sum] using hP (mem_support_iff.mp hs)
 simpa [hd] using (isHomogeneous_C _ (coeff s P)).mul (hp s.support)
end LinSubst
lemma zE {K:Type*} [Field K] {n:ℕ}
 {F G:Q6 (Fin n) K} {d:ℕ}
 (hF:F.IsHomogeneous d) (h3:F≠0) (h2:G ∣ F) :
 ∃ e ≤ d,G.IsHomogeneous e:=by
 rcases h2 with ⟨H,h⟩
 let s:=G.support.image Finsupp.degree;let t:=H.support.image Finsupp.degree;have gn:s.Nonempty:=(support_nonempty.mpr fun z:G=0 => h3 (by rw [h,z,Xy])).image _
 have hn:t.Nonempty:=(support_nonempty.mpr fun z:H=0 => h3 (by rw [h,z,Xx])).image _
 set a0:=s.min' gn;set a1:=s.max' gn;set b0:=t.min' hn;set b1:=t.max' hn;let h0:=homogeneousComponent (R:=K) (σ:=Fin n);have hc (P:Q6 (Fin n) K) {k} (hk:k∈P.support.image Finsupp.degree):h0 k P≠0:=by
  rcases QH.mp hk with ⟨m,hm,rfl⟩
  exact fun z => mem_support_iff.mp hm (by simpa [h0,coeff_homogeneousComponent] using Q9 (coeff m) z)
 have hb (a b) (ha:a∈s) (hb:b∈t)
   (hu:∀ x∈G.support,∀ y∈H.support,x.degree+y.degree=a+b->x.degree=a/\y.degree=b):a+b=d:=by
  obtain ⟨m,hm⟩:=support_nonempty.mpr (X7 (hc G ha) (hc H hb));have cm:=mem_support_iff.mp hm;have md:m.degree=a+b:=by rw [Finsupp.degree_eq_weight_one];exact ((homogeneousComponent_isHomogeneous a G).mul (homogeneousComponent_isHomogeneous b H)) cm
  have eq:coeff m (G*H)=coeff m (h0 a G*h0 b H):=by
   rw [coeff_mul,coeff_mul];refine X1 rfl λ p hp => ?_
   rw [coeff_homogeneousComponent,coeff_homogeneousComponent]
   by_cases h1:p.1∈G.support/\p.2∈H.support
   · obtain ⟨rfl,rfl⟩:=hu _ h1.1 _ h1.2 (by rw [<- map_add,HasAntidiagonal.mem_antidiagonal.mp hp,md]);simp
   · rcases not_and_or.mp h1 with z | z <;> simp [notMem_support_iff.mp z]
  have fd:m.degree=d:=by rw [Finsupp.degree_eq_weight_one];exact hF (by rw [h,eq];exact cm)
  omega
 have:=hb a0 b0 (min'_mem _ _) (min'_mem _ _) fun x hx y hy _ => by have:=min'_le s _ (QI _ hx);have:=min'_le t _ (QI _ hy);omega
 have:=hb a1 b1 (max'_mem _ _) (max'_mem _ _) fun x hx y hy _ => by have:=le_max' s _ (QI _ hx);have:=le_max' t _ (QI _ hy);omega
 have:=min'_le s _ (max'_mem s gn);have:=min'_le t _ (max'_mem t hn);refine ⟨a0,by omega,fun m hm => ?_⟩
 have mm:=QI Finsupp.degree (mem_support_iff.mpr hm);have:=min'_le s _ mm;have:=le_max' s _ mm;have me:m.degree=a0:=by omega
 rwa [Finsupp.degree_eq_weight_one] at me
lemma zS {K:Type*} [Field K] [Infinite K] :
 ∀ {n:ℕ} {P:Q6 (Fin n) K},P≠0 -> ∃ v:Fin n->K,eval v P≠0:=by
 intro n;induction n with
 | zero =>
  intro P hP;refine ⟨Fin.elim0,λ z => hP ?_⟩
  have c:P=C (coeff 0 P):=by ext m;rw [Subsingleton.elim m 0,coeff_C,if_pos rfl]
  rw [c,eval_C] at z;rw [c,z,map_zero]
 | succ n ih =>
  intro P hP;let p:=finSuccEquiv K n P;have p0:p≠0:=fun z => hP ((finSuccEquiv K n).injective (by simpa [p] using z))
  have ⟨k,hk⟩:∃ k,p.coeff k≠0:=by by_contra z;push Not at z;exact p0 (Polynomial.ext fun k => by simpa using z k)
  obtain ⟨w,hw⟩:=ih hk;let q:=p.map (eval w);have q0:q≠0:=fun z => hw <| by simpa [q] using Q9 (·.coeff k) z
  obtain ⟨t,ht⟩:=(Set.infinite_univ.sdiff q.roots.toFinset.finite_toSet).nonempty
  exact ⟨Fin.cons t w,λ z => ht.2 <| QW.mpr <| Qk.mpr <|
   (Polynomial.mem_roots q0).mpr <| by dsimp [Polynomial.IsRoot,q,p];rwa [<- eval_eq_eval_mv_eval']⟩
lemma wd {K:Type*} [CommRing K] {n:ℕ}
 {P:Q6 (Fin n) K} (hP:P.IsHomogeneous 0) :
 ∃ c:K,P=C c:=by
 refine ⟨coeff 0 P,?_⟩;ext m;rw [coeff_C];split_ifs with hm
 · subst hm;rfl
 · by_contra z;exact hm (Finsupp.ext λ i => sum_eq_zero_iff.mp (hdeg hP z) i (QX i)).symm
lemma zL {K:Type*} [Field K] {n:ℕ}
 {P:Q6 (Fin n) K} {d:ℕ} (hP:P.IsHomogeneous d) (h0:P≠0) :
 IsUnit P↔d=0:=by
 constructor
 · intro u;rcases u.exists_right_inv with ⟨Q,h⟩
   obtain ⟨e,he,pe⟩:=zE (isHomogeneous_one (Fin n) K) Xf ⟨Q,h.symm⟩;obtain ⟨m,hm⟩:=support_nonempty.mpr h0;have:=(hP (mem_support_iff.mp hm)).symm.trans (pe (mem_support_iff.mp hm));omega
 · rintro rfl;obtain ⟨c,rfl⟩:=wd hP
   exact isUnit_iff_exists_inv.mpr ⟨C c⁻¹,by rw [<- Xw,mul_inv_cancel₀ (fun z => h0 (by simp [z])),map_one]⟩
def jC {K:Type*} [CommRing K] (l:Fin 3->K):Q6 (Fin 3) K:=
 ∑ i:Fin 3,C (l i)*X i
lemma jt {K:Type*} [CommRing K] (l v:Fin 3->K) :
 eval v (jC l) = ∑ i:Fin 3,l i*v i:=by simp [jC]
section HomResultant
variable {K:Type*} [Field K]
lemma k5 {n:ℕ} {P:Q6 (Fin n) K} {d:ℕ}
 (hP:P.IsHomogeneous d) (t:K) (v:Fin n->K) :
 eval (t•v) P=t^d*eval v P:=by
 rw [eval_eq',eval_eq',X5];refine X1 rfl λ m hm => ?_
 simp only [Qh,Xl,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,hdeg hP (mem_support_iff.mp hm)];ring
lemma jh {F:Q6 (Fin 3) K} {d:ℕ}
 (hF:F.IsHomogeneous d) (k:ℕ) :
 ((finSuccEquiv K 2 F).coeff k).IsHomogeneous (d - k):=λ m hm => by
 rw [finSuccEquiv_coeff_coeff] at hm;have h:=hdeg hF hm;rw [Fin.sum_univ_succ] at h;simp only [Finsupp.cons_zero,Finsupp.cons_succ] at h;simpa [Finsupp.weight_apply,Finsupp.sum_fintype] using (by omega : ∑ i,m i=d - k)
lemma wH {F:Q6 (Fin 3) K} {d:ℕ}
 (hF:F.IsHomogeneous d) :
 (finSuccEquiv K 2 F).natDegree<=d:=by
 by_contra hlt;push Not at hlt
 obtain ⟨m,hm⟩:=support_nonempty.mpr <| Polynomial.leadingCoeff_ne_zero.mpr
  (fun z => by rw [z,Polynomial.natDegree_zero] at hlt;omega:finSuccEquiv K 2 F≠0)
 have hc:=mem_support_iff.mp hm;rw [Polynomial.leadingCoeff,finSuccEquiv_coeff_coeff] at hc;have h:=hdeg hF hc;rw [Fin.sum_univ_succ] at h;simp only [Finsupp.cons_zero,Finsupp.cons_succ] at h;omega
lemma w5 {F:Q6 (Fin 3) K} {d:ℕ}
 (hF:F.IsHomogeneous d) :
 (finSuccEquiv K 2 F).coeff d=C (eval ![1,0,0] F):=by
 obtain ⟨c,hc⟩:=wd (by simpa using jh hF d)
 rw [hc];congr 1;have h1:coeff (Finsupp.single (0:Fin 3) d) F=c:=by
  have h0:coeff (0:Fin 2 →₀ ℕ) ((finSuccEquiv K 2 F).coeff d)=c:=by rw [hc,coeff_C,if_pos rfl]
  rwa [finSuccEquiv_coeff_coeff,show Finsupp.cons d (0:Fin 2 →₀ ℕ)=Finsupp.single (0:Fin 3) d by ext i;exact Fin.cases (by simp) (fun _ => by simp) i] at h0
 rw [<- h1,eval_eq'];symm;rw [sum_eq_single (Finsupp.single 0 d)]
 · simp [Fin.prod_univ_three]
 · intro m hm h2
   have hd:m 0+m 1+m 2=d:=Qg (⇑m)▸hdeg hF (mem_support_iff.mp hm);have z:m 1≠0\/m 2≠0:=by by_contra h;push Not at h;exact h2 (Finsupp.ext fun i => by fin_cases i <;> simp <;> omega)
   rw [Fin.prod_univ_three];rcases z with h | h <;> simp [zero_pow h]
 · intro h;simp [notMem_support_iff.mp h]
def wN (F G:Q6 (Fin 3) K) (d₁ d₂:ℕ):Q6 (Fin 2) K:=
 Polynomial.resultant (finSuccEquiv K 2 F) (finSuccEquiv K 2 G) d₁ d₂
lemma wG {F G:Q6 (Fin 3) K} {d₁ d₂:ℕ}
 (hF:F.IsHomogeneous d₁) (hG:G.IsHomogeneous d₂) :
 (wN F G d₁ d₂).IsHomogeneous (d₁*d₂):=by
 unfold wN Polynomial.resultant;rw [det_apply]
 refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
 set M:=Polynomial.sylvester (finSuccEquiv K 2 F) (finSuccEquiv K 2 G) d₁ d₂;let w (j:Fin (d₁+d₂)):ℕ:=j.addCases (d₂ + ·.1) (d₁ + ·.1)
 by_cases hv:∀ j,(σ j).1<=w j
 · have he (j):(M (σ j) j).IsHomogeneous (w j - (σ j).1):=by
    dsimp [M,Polynomial.sylvester,w];induction j using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left,Set.mem_Icc];split_ifs with h
      · rw [show d₂+i.1 - (σ (Fin.castAdd d₂ i)).1=d₂ - ((σ (Fin.castAdd d₂ i)).1 - i.1) by omega];exact jh hG _
      · exact isHomogeneous_zero _ _ _
    | right i =>
      simp only [Fin.addCases_right,Set.mem_Icc];split_ifs with h
      · rw [show d₁+i.1 - (σ (Fin.natAdd d₁ i)).1=d₁ - ((σ (Fin.natAdd d₁ i)).1 - i.1) by omega];exact jh hF _
      · exact isHomogeneous_zero _ _ _
   have hp (s:Q7 (Fin (d₁+d₂))):(∏ j∈s,M (σ j) j).IsHomogeneous (∑ j∈s,(w j - (σ j).1)):=by
    induction s using Finset.induction_on with
    | empty => simpa using isHomogeneous_one (Fin 2) K
    | insert a t h ih => rw [prod_insert h,sum_insert h];exact (he a).mul ih
   have hs : ∑ j,(w j - (σ j).1)=d₁*d₂:=by
    have ha:(∑ j,(w j - (σ j).1)) + ∑ j,(σ j).1 = ∑ j,w j:=by rw [<- X3];exact X1 rfl fun j _ => Qj (hv j)
    have hf (n:ℕ):(∑ i:Fin n,i.1)*2=n*(n - 1):=by rw [Fin.sum_univ_eq_sum_range (fun k => k),sum_range_id_mul_two]
    have hr:(∑ j:Fin (d₁+d₂),(σ j).1)*2=(d₁+d₂)*(d₁+d₂ - 1):=by rw [Equiv.sum_comp σ (fun i:Fin (d₁+d₂) => i.1),hf]
    have hc:(∑ j,w j)*2=(d₁+d₂)*(d₁+d₂ - 1)+2*(d₁*d₂):=by
     rw [Fin.sum_univ_add];simp only [w,Fin.addCases_left,Fin.addCases_right,X3,X2,card_univ,Fintype.card_fin,Xl,add_mul,hf]
     cases d₁ with | zero => simp | succ a => cases d₂ with | zero => simp | succ b => rw [show a+1+(b+1) - 1=a+b+1 by omega,Nat.add_sub_cancel,Nat.add_sub_cancel];ring
    omega
   rw [Units.smul_def,zsmul_eq_mul,show ((Equiv.Perm.sign σ:ℤ):Q6 (Fin 2) K)=C ((Equiv.Perm.sign σ:ℤ):K) by simp]
   simpa using (isHomogeneous_C (Fin 2) ((Equiv.Perm.sign σ:ℤ):K)).mul (hs▸hp univ)
 · push Not at hv;obtain ⟨j,hj⟩:=hv
   have hz:M (σ j) j=0:=by
    dsimp [M,Polynomial.sylvester,w] at hj ⊢;induction j using Fin.addCases with
    | left _ => simp only [Fin.addCases_left,Set.mem_Icc] at hj ⊢;rw [if_neg (by omega)]
    | right _ => simp only [Fin.addCases_right,Set.mem_Icc] at hj ⊢;rw [if_neg (by omega)]
   have h0 : ∏ i:Fin (d₁+d₂),M (σ i) i=0:=prod_eq_zero (QX j) hz;rw [h0,smul_zero];exact isHomogeneous_zero _ _ _
lemma j8
 {F G:Q6 (Fin 3) K} {d₁ d₂:ℕ}
 (hF:F.IsHomogeneous d₁) (hG:G.IsHomogeneous d₂)
 (h4:eval ![1,0,0] F≠0) (h7:eval ![1,0,0] G≠0)
 (hf:IsRelPrime F G) :
 wN F G d₁ d₂≠0:=by
 intro z0;set R:=Q6 (Fin 2) K;let L:=FractionRing R;let φ:R →+* L:=algebraMap R L;have h6:=IsFractionRing.injective R L;let e:=finSuccEquiv K 2;set f:=e F;set g:=e G;have de:∀ {P:Q6 (Fin 3) K} {d},P.IsHomogeneous d->eval ![1,0,0] P≠0->(e P).natDegree=d:=
  fun hP h1 => le_antisymm (wH hP) (Polynomial.le_natDegree_of_ne_zero fun z => h1 (C_injective (Fin 2) K (by simpa [e,w5 hP] using z)))
 have fd:=de hF h4;set fL:=f.map φ;set gL:=g.map φ;have fdL:=(Polynomial.natDegree_map_eq_of_injective h6 f).trans fd;have gdL:=(Polynomial.natDegree_map_eq_of_injective h6 g).trans (de hG h7)
 have nc:¬ IsCoprime fL gL:=(Polynomial.resultant_eq_zero_iff.mp <| by
  rw [fdL,gdL];dsimp [fL,gL];rw [Polynomial.resultant_map_map];change φ (wN F G d₁ d₂)=0;rw [z0,map_zero]).2
 let h:=EuclideanDomain.gcd fL gL;have f0:f≠0:=fun z => h4 <| C_injective (Fin 2) K (by simpa [f,e,w5 hF] using Q9 (·.coeff d₁) z)
 have fL0:fL≠0:=fun z => f0 <| Polynomial.map_injective φ h6 (by simpa [fL] using z)
 obtain ⟨h5,h3⟩:h ∣ fL:=EuclideanDomain.gcd_dvd_left fL gL;obtain ⟨h9,h8⟩:h ∣ gL:=EuclideanDomain.gcd_dvd_right fL gL;have h0:h≠0:=fun z => fL0 (by rw [h3,z,Xy])
 have f10:h5≠0:=fun z => fL0 (by rw [h3,z,Xx])
 have hd:1<=h.natDegree:=by
  by_contra hlt;obtain ⟨c,hc⟩:=Polynomial.natDegree_eq_zero.mp (by omega:h.natDegree=0)
  rcases (show IsUnit h by rw [<- hc];exact (Ne.isUnit fun z => h0 (by rw [<- hc,z,map_zero])).map Polynomial.C).exists_right_inv with ⟨u,hu⟩
  exact nc ⟨u*EuclideanDomain.gcdA fL gL,u*EuclideanDomain.gcdB fL gL,by linear_combination u*(EuclideanDomain.gcd_eq_gcd_ab fL gL).symm+hu⟩
 have cl (p:Polynomial L):∃ (c:R) (pR:Polynomial R),c≠0/\pR.map φ=Polynomial.C (φ c)*p:=by
  induction p using Polynomial.induction_on' with
  | add _ _ a b =>
    obtain ⟨c1,r1,h1,hg⟩:=a;obtain ⟨c2,r2,h2,hh⟩:=b;exact ⟨c1*c2,Polynomial.C c2*r1+Polynomial.C c1*r2,X7 h1 h2,by simp [hg,hh,Polynomial.C_mul];ring⟩
  | monomial n a =>
    obtain ⟨⟨x,y⟩,hy⟩:=IsLocalization.surj (nonZeroDivisors R) a;refine ⟨y,Polynomial.monomial n x,nonZeroDivisors.ne_zero y.2,?_⟩;rw [Polynomial.map_monomial,Polynomial.C_mul_monomial,XA (φ y)];exact Q9 _ hy.symm
 obtain ⟨a,q,ha,hq⟩:=cl h5;obtain ⟨b,p,hb,hp⟩:=cl h9;set P:=Polynomial.C a*p;set Q:=Polynomial.C b*q;have qm:Q.map φ=Polynomial.C (φ (a*b))*h5:=by simp [Q,hq,Polynomial.C_mul];ring
 have ab0:φ (a*b)≠0:=λ z => X7 ha hb (h6 (z.trans (map_zero φ).symm))
 have qd:Q.natDegree < d₁:=by
  have:=Polynomial.natDegree_mul h0 f10;rw [<- h3,fdL] at this;rw [<- Polynomial.natDegree_map_eq_of_injective h6 Q,qm,Polynomial.natDegree_C_mul ab0];omega
 have hm:F*e.symm P=G*e.symm Q:=e.injective <| by
  have cr:f*P=g*Q:=Polynomial.map_injective φ h6 <| by
   have m1:(f*P).map φ=fL*P.map φ:=Polynomial.map_mul φ;have m2:(g*Q).map φ=gL*Q.map φ:=Polynomial.map_mul φ;have pm:P.map φ=Polynomial.C (φ (a*b))*h9:=by simp [P,hp,Polynomial.C_mul,XB]
   rw [m1,m2,pm,qm,h3,h8];ring
  simp [e,f,g,cr]
 rcases hf.dvd_of_dvd_mul_left ⟨e.symm P,hm.symm⟩ with ⟨U,hU⟩
 have hu:Q=f*e U:=by rw [<- e.apply_symm_apply Q,hU,Xw]
 have u0:e U≠0:=fun z => X7 (Polynomial.C_ne_zero.mpr ab0) f10 (by rw [<- qm,hu,z,Xx,Polynomial.map_zero])
 have:=Polynomial.natDegree_mul f0 u0;rw [<- hu,fd] at this;omega
def jQ:Q6 (Fin 2) K →ₐ[K] Polynomial K:=
 aeval λ i:Fin 2 => match i with | ⟨0,_⟩ => Polynomial.X | ⟨1,_⟩ => 1
lemma q0y (c:K):jQ (C c:Q6 (Fin 2) K)=Polynomial.C c:=by simp [jQ]
lemma ky (R:Q6 (Fin 2) K) (u:K) :
 (jQ R).eval u=eval ![u,1] R:=by
 dsimp [jQ];induction R using MvPolynomial.induction_on with
 | C _ => simp | add _ _ a b => simp [a,b] | mul_X _ i a => rw [Xw,Xw,Polynomial.eval_mul,a];fin_cases i <;> simp
lemma jG {R:Q6 (Fin 2) K} {d:ℕ} (hR:R.IsHomogeneous d) :
 (jQ R).natDegree<=d:=by
 rw [R.as_sum,map_sum];refine Polynomial.natDegree_sum_le_of_forall_le _ _ λ m hm => ?_
 have hd:m 0+m 1=d:=Fin.sum_univ_two (⇑m)▸hdeg hR (mem_support_iff.mp hm);rw [monomial_eq,Xw,q0y,Finsupp.prod_fintype _ _ (λ _ => pow_zero _),map_prod,Fin.prod_univ_two]
 simp only [jQ,map_pow,aeval_X,one_pow,XG];exact ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow])).trans (by omega)
lemma q04 {R:Q6 (Fin 2) K} {d:ℕ} (hR:R.IsHomogeneous d) :
 (jQ R).coeff d=MvPolynomial.eval ![1,0] R:=by
 rw [R.as_sum,map_sum,map_sum,Polynomial.finsetSum_coeff];refine X1 rfl λ m hm => ?_
 have hd:m 0+m 1=d:=Fin.sum_univ_two (⇑m)▸hdeg hR (mem_support_iff.mp hm)
 rw [monomial_eq,Xw,Xw,q0y,eval_C,Finsupp.prod_fintype _ _ (λ _ => pow_zero _),
  map_prod,map_prod,Fin.prod_univ_two,Fin.prod_univ_two]
 simp only [jQ,map_pow,aeval_X,eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,one_pow,XG,
  Polynomial.coeff_C_mul_X_pow]
 by_cases h0:m 0=d
 · have h1:m 1=0:=by omega
   simp [h0,h1]
 · have h1:m 1≠0:=by omega
   simp [Qc h0,zero_pow h1]
lemma jp {l:Fin 3->K} (hl:l≠0):jC l≠0:=λ z => hl <| funext λ i => by
 simpa [jt,Pi.single_apply] using Q9 (eval (Pi.single i 1)) z
def zX (u v:Fin 3->K):Fin 3->K
 | ⟨0,_⟩ => u 1*v 2 - u 2*v 1 | ⟨1,_⟩ => u 2*v 0 - u 0*v 2 | ⟨2,_⟩ => u 0*v 1 - u 1*v 0
lemma kZ (u v:Fin 3->K) : ∑ i:Fin 3,zX u v i*u i=0:=by simp only [Qg,zX];ring
lemma kV (u v:Fin 3->K) : ∑ i:Fin 3,zX u v i*v i=0:=by simp only [Qg,zX];ring
lemma w6 {u v:Fin 3->K} (hu:u≠0)
 (h0:∀ c:K,v≠c•u):zX u v≠0:=λ z => by
 have ⟨i,hi⟩:∃ i,u i≠0:=by by_contra h;push Not at h;exact hu (funext h)
 have c0:u 1*v 2=u 2*v 1:=Xb.mp (Q8 z 0);have c1:u 2*v 0=u 0*v 2:=Xb.mp (Q8 z 1);have c2:u 0*v 1=u 1*v 0:=Xb.mp (Q8 z 2);exact h0 (v i / u i) <| funext λ j => by
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Qh,Xl] at hi ⊢ <;> grind
theorem kC [Infinite K]
 (F G:Q6 (Fin 3) K) (d₁ d₂:ℕ)
 (hF:F.IsHomogeneous d₁) (hG:G.IsHomogeneous d₂)
 (hd:F≠0) (hf:G≠0)
 (h4:IsRelPrime F G)
 (S:Q7 (Fin 3->K))
 (h8:∀ v∈S,v≠0)
 (h0:∀ u∈S,∀ v∈S,u≠v -> ∀ c:K,u≠c•v)
 (h9:∀ v∈S,eval v F=0)
 (hb:∀ v∈S,eval v G=0) :
 S.card<=d₁*d₂:=by
 obtain ⟨g,Fc,Gc,S2,hi⟩:∃ g:GL (Fin 3) K,
   eval (g.1.mulVec ![1,0,0]) F≠0/\eval (g.1.mulVec ![1,0,0]) G≠0 /\
   (∀ u∈S,(g⁻¹).1.mulVec u 2≠0)/\Set.InjOn (λ u => (g⁻¹).1.mulVec u 1 / (g⁻¹).1.mulVec u 2) (S:Set _):=by
  let P:Q6 (Fin 3) K:=X 0*F*G * ∏ p∈(S ×ˢ S).filter (λ p => p.1≠p.2),jC (zX p.1 p.2)
  obtain ⟨c,hc⟩:=zS (P:=P) <|
   X7 (X7 (X7 (X_ne_zero 0) hd) hf) <| prod_ne_zero_iff.mpr λ p hp => by
    rcases QG.mp hp with ⟨hg,h3⟩;rcases QU.mp hg with ⟨hu,hv⟩
    exact jp (w6 (h8 _ hu) λ c z => h0 _ hv _ hu h3.symm c z)
  have c0:c 0≠0:=fun z => hc (by simp [P,z]);have fc:eval c F≠0:=fun z => hc (by simp [P,z])
  have cp (u) (hu:u∈S) (v) (hv:v∈S) (h3:u≠v) (z : ∑ i:Fin 3,zX u v i*c i=0):False:=hc <| by
   simp only [P,Xw,map_prod];rw [prod_eq_zero (i:=(u,v)) (QG.mpr ⟨QU.mpr ⟨hu,hv⟩,h3⟩) (by simpa [jt] using z),Xx]
  let L1 (u:Fin 3->K):=c 0*u 1 - c 1*u 0;let L2 (u:Fin 3->K):=c 0*u 2 - c 2*u 0;let Q:Q6 (Fin 2) K:=X 0 * ∏ u∈S,(C (L1 u)*X 0+C (L2 u)*X 1);obtain ⟨ab,h7⟩:=zS (P:=Q) <| X7 (X_ne_zero 0) <| prod_ne_zero_iff.mpr λ u hu z => by
   have h1:L1 u=0:=by simpa using Q9 (eval ![1,0]) z
   have h2:L2 u=0:=by simpa using Q9 (eval ![0,1]) z
   have col:u=(u 0 / c 0)•c:=funext fun i => by fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Qh,Xl] <;> grind
   have u0:u 0≠0:=fun z => h8 u hu (by rw [col,z,zero_div,Xz])
   have fu:=h9 u hu;rw [col,k5 hF] at fu;exact X7 (Xd d₁ (X9 u0 c0)) fc fu
  set a:=ab 0;set b:=ab 1;have h5 (u) (hu:u∈S) (z:a*L1 u+b*L2 u=0):False:=h7 <| by
   simp only [Q,Xw,map_prod];rw [prod_eq_zero hu (by simp only [map_add,Xw,eval_C,eval_X];linear_combination z),Xx]
  let H:Matrix (Fin 3) (Fin 3) K:=!![(c 0)⁻¹,0,0;-c 2,0,c 0;-(a*c 1+b*c 2),a*c 0,b*c 0];have hH:H.det≠0:=by
   rw [show H.det = -(a*c 0) by rw [det_fin_three];simp only [H,of_apply,cons_val_zero,cons_val_one,Matrix.cons_val];field_simp [c0];ring]
   exact Xc.mpr (X7 (fun z => h7 (by simp [Q,a,z])) c0)
  let g:GL (Fin 3) K:=(GeneralLinearGroup.mkOfDetNeZero H hH)⁻¹;have gI:(g⁻¹).1=H:=by simp [g]
  have Hc:H.mulVec c=![1,0,0]:=funext fun i => by fin_cases i <;> simp [H,mulVec,dotProduct,Qg,Xh c0] <;> ring
  have g1:g.1.mulVec ![1,0,0]=c:=by rw [<- Hc,<- gI,mulVec_mulVec,g.mul_inv,one_mulVec]
  have r2 (u:Fin 3->K):H.mulVec u 2=a*L1 u+b*L2 u:=by simp only [H,L1,L2,mulVec,dotProduct,Qg,of_apply,Matrix.cons_val];ring
  refine ⟨g,by rwa [g1],by rw [g1];exact fun z => hc (by simp [P,z]),fun u hu z => h5 u hu (by rwa [gI,r2] at z),fun u hu v hv eq => ?_⟩
  by_contra h3;have hu':=QW.mp hu;have hv':=QW.mp hv;dsimp only at eq;rw [gI] at eq
  have u2:H.mulVec u 2≠0:=λ z => h5 u hu' (r2 u▸z)
  have v2:H.mulVec v 2≠0:=λ z => h5 v hv' (r2 v▸z)
  set l:=H.mulVec u 2 / H.mulVec v 2;set dv:=u - l•v;have h1:H.mulVec dv 1=0:=by rw [mulVec_sub,mulVec_smul];dsimp [l] at eq ⊢;grind
  have h2:H.mulVec dv 2=0:=by rw [mulVec_sub,mulVec_smul];dsimp [l];grind
  set μ:=H.mulVec dv 0;have h6:dv=μ•c:=by
   have he:H.mulVec dv=H.mulVec (μ•c):=by
    have z:H.mulVec dv=![μ,0,0]:=funext fun i => by fin_cases i <;> [rfl;exact h1;exact h2]
    rw [z,mulVec_smul,Hc];ext i;fin_cases i <;> simp
   have:=Q9 g.1.mulVec he;rwa [<- gI,mulVec_mulVec,mulVec_mulVec,g.mul_inv,one_mulVec,one_mulVec] at this
  have d0:μ * ∑ i:Fin 3,zX u v i*c i=0:=by
   have z : ∑ i:Fin 3,zX u v i*(μ•c) i=0:=by rw [<- h6];simp only [dv,Qg,Pi.sub_apply,Qh,Xl,zX];ring
   rw [<- z,X5];exact X1 rfl λ _ _ => mul_left_comm ..
  rw [(X8.mp d0).resolve_right (cp u hu' v hv' h3),Xz] at h6;exact h0 u hu' v hv' h3 l (Xb.mp h6)
 let e:=kM g;let F':=e F;let G':=e G;have hF':F'.IsHomogeneous d₁:=zT g.1 hF;have hG':G'.IsHomogeneous d₂:=zT g.1 hG;have F1:eval ![1,0,0] F'≠0:=by rwa [show F'=zD g.1 F from rfl,z6]
 have G1:eval ![1,0,0] G'≠0:=by rwa [show G'=zD g.1 G from rfl,z6]
 let R:=wN F' G' d₁ d₂;have Rh:R.IsHomogeneous (d₁*d₂):=wG hF' hG';have R0:R≠0:=j8 hF' hG' F1 G1 λ D ⟨Q1,h1⟩ ⟨Q2,h2⟩ => by
  have u:=h4 ⟨e.symm Q1,by have:=Q9 e.symm h1;rw [Xw,e.symm_apply_apply] at this;exact this⟩
   ⟨e.symm Q2,by have:=Q9 e.symm h2;rw [Xw,e.symm_apply_apply] at this;exact this⟩
  have u':IsUnit (e (e.symm D)):=u.map e.toRingHom;rwa [e.apply_symm_apply] at u'
 let r:=jQ R;have r0:r≠0:=by
  obtain ⟨v,hv⟩:=zS (X7 (X_ne_zero (1:Fin 2)) R0);have v1:v 1≠0:=fun z => hv (by simp [z])
  intro z;have:=Q9 (Polynomial.eval (v 0 / v 1)) z;rw [Polynomial.eval_zero,ky,show ![v 0 / v 1,1]=(v 1)⁻¹ • v by ext i;fin_cases i <;> simp [div_eq_inv_mul,Xh v1],k5 Rh] at this
  exact X7 (Xd _ (Xe v1)) (fun z => hv (by simp [z])) this
 let φ (u:Fin 3->K):K:=(g⁻¹).1.mulVec u 1 / (g⁻¹).1.mulVec u 2;have hr:S.image φ⊆r.roots.toFinset:=λ x hx => by
  rcases QH.mp hx with ⟨u,hu,rfl⟩
  rw [Qk,Polynomial.mem_roots r0,Polynomial.IsRoot];dsimp [r,R];rw [ky];unfold wN;rw [<- Polynomial.resultant_map_map];set w:=(g⁻¹).1.mulVec u;have w2:w 2≠0:=S2 u hu;set t:=w 0 / w 2;set y:=w 1 / w 2;have hv:![t,y,1]=(w 2)⁻¹ • w:=by ext i;fin_cases i <;> simp [t,y,div_eq_inv_mul,Xh w2]
  let mp (P:Q6 (Fin 3) K):=(finSuccEquiv K 2 P).map (eval ![y,1]);have ev:∀ {P:Q6 (Fin 3) K} {d},P.IsHomogeneous d->eval u P=0->(mp (e P)).eval t=0:=λ {P} _ hP z => by
   dsimp [mp];rw [<- eval_eq_eval_mv_eval',show Fin.cons t ![y,1]=![t,y,1] by ext i;fin_cases i <;> rfl,hv,
    show e P=zD g.1 P from rfl,k5 (zT g.1 hP),z6,
    show g.1.mulVec w=u by rw [mulVec_mulVec,g.mul_inv,one_mulVec],z,Xx]
  have dm:∀ {P:Q6 (Fin 3) K} {d},P.IsHomogeneous d->eval ![1,0,0] P≠0->(mp P).natDegree=d:=λ hP h1 =>
   le_antisymm (Polynomial.natDegree_map_le.trans (wH hP)) (Polynomial.le_natDegree_of_ne_zero <| by simp [mp,w5 hP,h1])
  change Polynomial.resultant (mp F') (mp G') d₁ d₂=0;rw [<- dm hF' F1,<- dm hG' G1,Polynomial.resultant_eq_zero_iff];refine ⟨Qa fun z => F1 <| by simpa [mp,w5 hF'] using Q9 (·.coeff d₁) z,?_⟩
  rintro ⟨p,q,ha⟩;have:=Q9 (Polynomial.eval t) ha;dsimp [F',G'] at this;simp [ev hF (h9 u hu),ev hG (hb u hu)] at this
 exact (Qm hi).symm.le.trans <| (Qn hr).trans <| (Multiset.toFinset_card_le _).trans <| (Polynomial.card_roots' r).trans (jG Rh)
end HomResultant
lemma wj
 (F G:Q6 (Fin 3) Q3) (d₁ d₂:ℕ)
 (hF:F.IsHomogeneous d₁) (hG:G.IsHomogeneous d₂)
 (h0:Irreducible F) (h4:G≠0) (h1:¬ (F ∣ G))
 (S:Q7 RP2)
 (h2:∀ p∈S,RP2.qf F p) (h3:∀ p∈S,RP2.qf G p) :
 S.card<=d₁*d₂:=by
 rw [<- Ql S fun p q h => by rw [<- RP2.qT p,<- RP2.qT q,RP2.qg];exact ⟨1,Xf,by simpa using h⟩]
 refine kC F G d₁ d₂ hF hG h0.ne_zero h4
  (fun H ⟨Q,hQ⟩ hHG => (h0.isUnit_or_isUnit hQ).resolve_right fun u => h1 <| by rcases u.exists_right_inv with ⟨i,hi⟩;exact dvd_trans ⟨i,by rw [hQ,XB,hi,XG]⟩ hHG)
  (S.image RP2.rep) (λ _ h => let ⟨p,_,h⟩:=QH.mp h;h▸p.rep_ne_zero)
  (λ _ hu _ hv hne c hc => by
   rcases QH.mp hu with ⟨p,_,rfl⟩;rcases QH.mp hv with ⟨q,_,rfl⟩
   exact hne <| Q9 RP2.rep <| by rw [<- RP2.qT p,<- RP2.qT q,RP2.qg];exact ⟨c,fun z => p.rep_ne_zero (by simpa [z] using hc),hc⟩)
  (λ _ h => let ⟨p,hp,h⟩:=QH.mp h;h▸h2 p hp) (λ _ h => let ⟨p,hp,h⟩:=QH.mp h;h▸h3 p hp)
lemma kT {K:Type*} [Field K] {n d:ℕ}
 {F:Q6 (Fin n) K} (hF:F.IsHomogeneous d) (h0:F≠0) (hd:1<=d) (hn:¬ Irreducible F) :
 ∃ A B a b,A.IsHomogeneous a/\B.IsHomogeneous b/\A≠0/\B≠0/\1<=a/\1<=b/\a+b=d/\F=A*B:=by
 have ⟨A,B,he,Au,Bu⟩:∃ A B,F=A*B/\¬ IsUnit A/\¬ IsUnit B:=by
  by_contra h;push Not at h
  exact hn ⟨fun u => by have:=(zL hF h0).mp u;omega,fun A B he => by_cases Qa fun hA => Qb (h A B he hA)⟩
 have A0:A≠0:=fun z => h0 (by rw [he,z,Xy]);have B0:B≠0:=fun z => h0 (by rw [he,z,Xx])
 obtain ⟨a,_,hA⟩:=zE hF h0 ⟨B,he⟩;obtain ⟨b,_,hB⟩:=zE hF h0 ⟨A,by rw [he,XA]⟩
 obtain ⟨m,hm⟩:=support_nonempty.mpr h0;have hs:a+b=d:=((hA.mul hB) (by rw [<- he];exact mem_support_iff.mp hm)).symm.trans (hF (mem_support_iff.mp hm))
 have:a≠0:=λ z => Au ((zL hA A0).mpr z);have:b≠0:=λ z => Bu ((zL hB B0).mpr z)
 exact ⟨A,B,a,b,hA,hB,A0,B0,by omega,by omega,hs,he⟩
lemma jM {K:Type*} [Field K] {n:ℕ}
 {L:Q6 (Fin n) K} (hL:L.IsHomogeneous 1) (h0:L≠0) :
 Irreducible L:=by
 by_contra hn;obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_⟩:=kT hL h0 le_rfl hn;omega
lemma wU {K:Type*} [Field K] {n:ℕ}
 {F:Q6 (Fin n) K} (hF:F.IsHomogeneous 3) (h0:F≠0) :
 Irreducible F \/
  (∃ L Q:Q6 (Fin n) K,
   L.IsHomogeneous 1/\Q.IsHomogeneous 2/\L≠0/\Irreducible Q/\F=L*Q) \/
  (∃ L₁ L₂ L₃:Q6 (Fin n) K,
   L₁.IsHomogeneous 1/\L₂.IsHomogeneous 1/\L₃.IsHomogeneous 1 /\
   L₁≠0/\L₂≠0/\L₃≠0/\F=L₁*L₂*L₃):=by
 by_cases hI:Irreducible F;· exact Qa hI
 right;obtain ⟨A,B,a,b,hA,hB,A0,B0,_,_,_,he⟩:=kT hF h0 (by omega) hI
 have hq:∀ {Q:Q6 (Fin n) K},Q.IsHomogeneous 2->Q≠0 ->
   Irreducible Q \/ ∃ X Y,X.IsHomogeneous 1/\Y.IsHomogeneous 1/\X≠0/\Y≠0/\Q=X*Y:=λ {Q} hQ Q0 => by
  by_cases hIq:Irreducible Q;· exact Qa hIq
  right;obtain ⟨X,Y,x,y,h1,h2,x0,y0,_,_,_,hX⟩:=kT hQ Q0 (by omega) hIq
  obtain ⟨rfl,rfl⟩:x=1/\y=1:=by omega
  exact ⟨X,Y,h1,h2,x0,y0,hX⟩
 rcases (by omega:(a=1/\b=2)\/(a=2/\b=1)) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · rcases hq hB B0 with i | ⟨X,Y,h1,h2,x0,y0,rfl⟩
   · exact Qa ⟨A,B,hA,hB,A0,i,he⟩
   · exact Qb ⟨A,X,Y,hA,h1,h2,A0,x0,y0,by rw [he,XB]⟩
 · rcases hq hA A0 with i | ⟨X,Y,h1,h2,x0,y0,rfl⟩
   · exact Qa ⟨B,A,hB,hA,B0,i,by rw [he,XA]⟩
   · exact Qb ⟨X,Y,B,h1,h2,hB,x0,y0,B0,he⟩
lemma k4 {L:Q6 (Fin 3) Q3}
 (hL:L.IsHomogeneous 1) (h1:L≠0) :
 ∃ l:RP2,∀ p:RP2,RP2.qf L p↔RP2.inc p l:=by
 let v:Vec3:=λ i => coeff (Finsupp.single i 1) L
 have hs:∀ m∈L.support,∃ k:Fin 3,m=Finsupp.single k 1:=λ m hm => by
  have hd:m 0+m 1+m 2=1:=Qg (⇑m)▸hdeg hL (mem_support_iff.mp hm);have hk (k:Fin 3) (h:m k=1):m=Finsupp.single k 1:=Finsupp.ext fun i => by fin_cases k <;> fin_cases i <;> simp at h ⊢ <;> omega
  rcases (by omega:m 0=1\/m 1=1\/m 2=1) with h | h | h <;> [exact ⟨0,hk 0 h⟩;exact ⟨1,hk 1 h⟩;exact ⟨2,hk 2 h⟩]
 have hE:L=jC v:=by
  rw [L.as_sum,sum_subset (s₂:=univ.image (Finsupp.single · 1))
   (fun m hm => by obtain ⟨k,rfl⟩:=hs m hm;exact QI _ (QX k))
   (fun m _ hm => by simp [notMem_support_iff.mp hm]),
   sum_image (fun a _ b _ h => by simpa [Finsupp.single_eq_single_iff] using h)]
  exact X1 rfl fun i _ => by simp [monomial_eq,v]
 have h0:v≠0:=fun h => h1 (by rw [hE,h];simp [jC])
 refine ⟨RP2.mk v h0,λ p => ?_⟩
 rw [RP2.qf,hE,jt];rcases RP2.zf h0 with ⟨t,h2,ht⟩
 unfold RP2.inc;rw [ht,zN,show ∑ i:Fin 3,v i*p.rep i=dot3 p.rep v by simp [dot3,Qg];ring];simp [h2]
lemma zY {K:Type*} [Field K] {n:ℕ}
  {F G:Q6 (Fin n) K} (hF:Irreducible F) (h0:¬ (F ∣ G)) :
  IsRelPrime F G:=λ _ ⟨Q,hQ⟩ hHG =>
 (hF.isUnit_or_isUnit hQ).resolve_right λ hUQ =>
  h0 (let ⟨Qinv,hQinv⟩:=hUQ.exists_right_inv;dvd_trans ⟨Qinv,by rw [hQ,XB,hQinv,XG]⟩ hHG)
end E_
end
section
open scoped BigOperators Classical
open Finset
namespace E_
lemma jP (v:Vec3):dot3 0 v=0:=by simp [dot3]
lemma kN (u v w:Vec3):dot3 (u - v) w=dot3 u w - dot3 v w:=by simp only [dot3,Pi.sub_apply];ring
lemma kb (u:Vec3):0<=dot3 u u:=by unfold dot3;nlinarith
lemma dpos {u:Vec3} (h:u≠0):0 < dot3 u u:=Xn (kb u) (Qc (mt za.mp h))
abbrev da:=ww
abbrev ds:=zJ
abbrev dsub:=kN
abbrev dz:=jP
lemma fp {α} {s:Q7 α} {p:α->Prop} [DecidablePred p] {a} (h:a∈s.filter p):a∈s/\p a:=QG.mp h
lemma fm {α} {s:Q7 α} {p:α->Prop} [DecidablePred p] {a} (h1:a∈s) (h2:p a):a∈s.filter p:=QG.mpr ⟨h1,h2⟩
def q6 (x:Q3):Q5:=if 0 < x then 1 else if x < 0 then -1 else 0
lemma qH {x:Q3} (hx:0 < x):q6 x=1:=by simp [q6,hx]
lemma qN {x:Q3} (hx:x < 0):q6 x = -1:=by simp [q6,show ¬ 0 < x by linarith,hx]
lemma j3:q6 0=0:=by simp [q6]
lemma wg (x:Q3):q6 x=0↔x=0:=by unfold q6;split_ifs <;> simp <;> linarith
lemma zn (x:Q3):q6 x=1↔0 < x:=by unfold q6;split_ifs <;> simp_all
lemma qY (x:Q3):q6 x = -1↔x < 0:=by unfold q6;split_ifs <;> simp_all;linarith
abbrev z0:=wg
abbrev sz:=j3
lemma sr_mul (a b:Q3):q6 (a*b)=q6 a*q6 b:=by
 rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb <;>
  simp [qN,qH,sz,mul_pos_of_neg_of_neg,mul_neg_of_neg_of_pos,mul_neg_of_pos_of_neg, *]
lemma z7 {c x:Q3} (hc:0 < c):q6 (c*x)=q6 x:=by rw [sr_mul,qH hc,XH]
lemma zV (x:Q3):q6 (-x) = -q6 x:=by rw [<- neg_one_mul,sr_mul,qN (by norm_num)];simp
def q7 (P:Q7 RP2) (x:Vec3):P->Q5:=λ p => q6 (dot3 x p.1.rep)
lemma zB (P:Q7 RP2) {c:Q3} (hc:0 < c) (x:Vec3):q7 P (c•x)=q7 P x:=by funext p;simp [q7,ds,z7 hc]
lemma jz (P:Q7 RP2) (x:Vec3):q7 P (-x) = -q7 P x:=by funext p;simp [q7,jw,zV]
def qX (P:Q7 RP2):Q7 (P->Q5):=Finset.univ.filter (fun σ => ∃ x:Vec3,x≠0/\q7 P x=σ)
lemma wv {P:Q7 RP2} {σ:P->Q5}:σ∈qX P ↔ ∃ x:Vec3,x≠0/\q7 P x=σ:=by simp [qX]
def q4 {P:Q7 RP2} (σ:P->Q5):Q7 RP2:=P.filter (λ p => ∃ hp:p∈P,σ ⟨p,hp⟩=0)
lemma z5 {P:Q7 RP2} {σ:P->Q5} {p:RP2}:p∈q4 σ ↔ ∃ hp:p∈P,σ ⟨p,hp⟩=0:=by
 simp only [q4,QG,and_iff_right_iff_imp];rintro ⟨hp,_⟩;exact hp
lemma wP {P:Q7 RP2} (σ:P->Q5):q4 σ⊆P:=QD _ _
def qk (P:Q7 RP2):Q7 (P->Q5):=(qX P).filter (fun σ => 2<=(q4 σ).card)
def qE (P:Q7 RP2):Q7 (P->Q5):=(qX P).filter (fun σ => (q4 σ).card=1)
def wo (P:Q7 RP2):Q7 (P->Q5):=(qX P).filter (fun σ => (q4 σ).card=0)
lemma wK {P:Q7 RP2} {σ:P->Q5}:σ∈qk P↔σ∈qX P/\2<=(q4 σ).card:=by simp [qk]
lemma jo {P:Q7 RP2} {σ:P->Q5}:σ∈qE P↔σ∈qX P/\(q4 σ).card=1:=by simp [qE]
lemma q01 {P:Q7 RP2} {σ:P->Q5}:σ∈wo P↔σ∈qX P/\(q4 σ).card=0:=by simp [wo]
abbrev m2c {P:Q7 RP2} {s:P->Q5}:=@wv P s
abbrev mz {P:Q7 RP2} {s:P->Q5} {p:RP2}:=@z5 P s p
abbrev cz {P:Q7 RP2} (s:P->Q5):=@wP P s
abbrev mv {P:Q7 RP2} {s:P->Q5}:=@wK P s
abbrev me {P:Q7 RP2} {s:P->Q5}:=@jo P s
abbrev m2f {P:Q7 RP2} {s:P->Q5}:=@q01 P s
def zj {P:Q7 RP2} (τ σ:P->Q5):Prop:=∀ p:P,τ p≠0->τ p=σ p
lemma kf {P:Q7 RP2} {a b c:P->Q5} (h0:zj a b) (h1:zj b c):zj a c:=
 λ p hp => (h0 p hp).trans (h1 p (h0 p hp▸hp))
lemma zm {P:Q7 RP2} {τ σ:P->Q5} (h:zj τ σ):q4 σ⊆q4 τ:=λ p hp => by
 rcases mz.mp hp with ⟨h0,hs⟩;exact mz.mpr ⟨h0,by_contra λ ht => ht ((h ⟨p,h0⟩ ht).trans hs)⟩
lemma qy {P:Q7 RP2} (h0:RP2.q5 P) {x:Vec3} (hx:x≠0):∃ p∈P,dot3 x p.rep≠0:=by
 by_contra h;push Not at h;obtain ⟨p,hp,hn⟩:=h0 (RP2.mk x hx)
 exact hn (by rw [<- RP2.qT p,RP2.qu,qG];exact h p hp)
lemma q0u {S:Q7 RP2} (hS:S.card<=2):∃ w:Vec3,w≠0 /\ ∀ p∈S,dot3 w p.rep=0:=by
 by_cases h2:1 < S.card
 · obtain ⟨a,ha,b,hb,h3⟩:=one_lt_card.mp h2
   have h1:S={a,b}:=(QC (fun p hp => by simp at hp;rcases hp with rfl | rfl <;> assumption) (by rw [Qv h3];omega)).symm
   refine ⟨q8 a.rep b.rep,RP2.qO h3,λ p hp => ?_⟩
   rw [h1] at hp;simp at hp;rcases hp with rfl | rfl <;> rw [qG]
   exact zU _ _;exact wC _ _
 · by_cases h0:S.Nonempty
   · obtain ⟨a,ha⟩:=h0
     have h1:S={a}:=eq_singleton_iff_unique_mem.mpr ⟨ha,λ p hp => by_contra λ hne => by
      have:=Qn (show ({p,a}:Q7 RP2)⊆S from fun q hq => by simp at hq;rcases hq with rfl | rfl <;> assumption)
      rw [Qv hne] at this;omega⟩
     by_cases ha0:a.rep 0=0
     · exact ⟨![1,0,0],by intro h;simpa using Q8 h 0,fun p hp => by rw [h1,QS] at hp;subst hp;simp [dot3,ha0]⟩
     · exact ⟨![a.rep 1,-a.rep 0,0],by intro h;exact ha0 (by simpa using Q8 h 1),fun p hp => by rw [h1,QS] at hp;subst hp;simp [dot3];ring⟩
   · exact ⟨![1,0,0],by intro h;simpa using Q8 h 0,fun p hp => (h0 ⟨p,hp⟩).elim⟩
lemma q0r {P:Q7 RP2} (h0:RP2.q5 P):3<=P.card:=by
 by_contra h;obtain ⟨w,hw,ho⟩:=q0u (by omega:P.card<=2);obtain ⟨p,hp,hn⟩:=h0 (RP2.mk w hw)
 exact hn (by rw [<- RP2.qT p,RP2.qu,qG];exact ho p hp)
lemma ex3 {P:Q7 RP2} (h0:RP2.q5 P) :
  ∃ a∈P,∃ b∈P,∃ c∈P,∃ hab:a≠b,a≠c/\b≠c/\¬ RP2.inc c (RP2.join a b hab):=by
 have:=q0r h0;obtain ⟨a,ha⟩:=QB.mp (by omega:0 < P.card)
 obtain ⟨b,hb⟩:=QB.mp (by rw [Qt ha];omega:0 < (P.erase a).card)
 rcases QO.mp hb with ⟨h1,h2⟩;obtain ⟨c,h3,hn⟩:=h0 (RP2.join a b h1.symm)
 exact ⟨a,ha,b,h2,c,h3,h1.symm,λ h => hn (h▸RP2.zx _),λ h => hn (h▸RP2.zw _),hn⟩
lemma q0a (S:Q7 RP2) (x y:Vec3) :
    ∃ e:Q3,0 < e /\ ∀ t,|t| < e -> ∀ p∈S,
      q6 (dot3 (x+t•y) p.rep)=if dot3 x p.rep=0 then q6 (t*dot3 y p.rep) else q6 (dot3 x p.rep):=by
 induction S using Finset.induction with
 | empty => exact ⟨1,one_pos,by simp⟩
 | @insert a s _ ih =>
  obtain ⟨e,he,hs⟩:=ih
  by_cases ha:dot3 x a.rep=0
  · refine ⟨e,he,λ t ht p hp => ?_⟩
    rcases QQ.mp hp with rfl | hp;rw [if_pos ha,da,ds,ha,XF];exact hs t ht p hp
  · refine ⟨min e (|dot3 x a.rep| / (|dot3 y a.rep| + 1)),lt_min he (div_pos (abs_pos.mpr ha) (by positivity)),fun t ht p hp => ?_⟩
    rcases QQ.mp hp with rfl | hp
    · rw [if_neg ha,da,ds]
      have h1:=(lt_div_iff₀ (by positivity:0 < |dot3 y p.rep| + 1)).mp (lt_of_lt_of_le ht (min_le_right _ _))
      have h2 : |t*dot3 y p.rep| < |dot3 x p.rep|:=by rw [abs_mul];nlinarith [abs_nonneg t]
      rcases Xp ha with h | h
      · rw [qN h,qN (by rw [abs_of_neg h] at h2;linarith [(abs_lt.mp h2).2])]
      · rw [qH h,qH (by rw [abs_of_pos h] at h2;linarith [(abs_lt.mp h2).1])]
    · exact hs t (lt_of_lt_of_le ht (min_le_left _ _)) p hp
lemma perp {p0:RP2} {x:Vec3} (hx:x≠0) (h6:dot3 x p0.rep=0) :
   let y:=q8 p0.rep x;dot3 y p0.rep=0/\dot3 y x=0/\0 < dot3 y y /\ ∀ z,dot3 z p0.rep=0->z=(dot3 z x / dot3 x x)•x+(dot3 z y / dot3 y y)•y:=by
 intro y;have h2:dot3 y p0.rep=0:=by rw [qG];exact zU _ _
 have h1:dot3 y x=0:=by rw [qG];exact wC _ _
 have h5:=dpos hx;have h0:0 < dot3 y y:=by
  have:dot3 y y=dot3 p0.rep p0.rep*dot3 x x - (dot3 x p0.rep)^2:=by dsimp [y,dot3,q8];ring
  nlinarith [dpos p0.rep_ne_zero]
 refine ⟨h2,h1,h0,λ z hzp => ?_⟩
 set w:=z - ((dot3 z x / dot3 x x)•x+(dot3 z y / dot3 y y)•y);have h7:dot3 p0.rep w=0:=by rw [qG];simp only [w,dsub,da,ds,hzp,h6,h2];ring
 have h4:dot3 x w=0:=by rw [qG];simp only [w,dsub,da,ds,h1,Xx,XE,Xj _ h5.ne',XI]
 obtain ⟨c,hc⟩:=qb (fun h => by dsimp [y] at h0;rw [h,dz] at h0;linarith) h7 h4
 have h3:dot3 w y=0:=by simp only [w,dsub,da,ds,qG x y,h1,Xx,XF,Xj _ h0.ne',XI]
 rw [hc,ds] at h3;rw [(X8.mp h3).resolve_right h0.ne',Xz] at hc;exact Xb.mp hc
lemma wl {P:Q7 RP2} (hg:RP2.q5 P)
  {v:P->Q5} (hv:v∈qk P) {x y:Vec3} (h1:x≠0) (hy0:y≠0)
  (hx:q7 P x=v) (hy:q7 P y=v):∃ c:Q3,0 < c/\y=c•x:=by
 obtain ⟨p,hp,q,hq,h9⟩:=one_lt_card.mp (by have:=(mv.mp hv).2;omega:1 < (q4 v).card)
 rcases mz.mp hp with ⟨h8,h6⟩;rcases mz.mp hq with ⟨h7,h5⟩
 have hd:∀ u (hu:q7 P u=v) r (hr:r∈P),v ⟨r,hr⟩=0->dot3 u r.rep=0:=λ u hu r hr h0 => (z0 _).mp ((Q8 hu ⟨r,hr⟩).trans h0)
 have h3:=RP2.qO h9;obtain ⟨a,ha⟩:=qb h3 (qG x _▸hd x hx p h8 h6) (qG x _▸hd x hx q h7 h5);obtain ⟨b,hb⟩:=qb h3 (qG y _▸hd y hy p h8 h6) (qG y _▸hd y hy q h7 h5);have h4:y=(b / a)•x:=by rw [hb,ha,smul_smul,Xj _ (fun h => h1 (by rw [ha,h,Xz]))]
 obtain ⟨r,h2,hf⟩:=qy hg h1;have hs:=(Q8 hy ⟨r,h2⟩).trans (Q8 hx ⟨r,h2⟩).symm;dsimp [q7] at hs;rw [h4,ds,sr_mul] at hs;have hc:∀ s t:Q5,t≠0->s*t=t->s=1:=by decide
 exact ⟨b / a,(zn _).mp (hc _ _ (mt (z0 _).mp hf) hs),h4⟩
lemma q13 {P:Q7 RP2} (hg:RP2.q5 P) (h3:P.card=3) :
    (qk P).card+(wo P).card=(qE P).card+2:=by
 obtain ⟨a,ha,b,hb,c,hc,h7,hf,h4,h8⟩:=ex3 hg
 have h9:P={a,b,c}:=(QC (fun p hp => by simp at hp;rcases hp with rfl | rfl | rfl <;> assumption)
  (by rw [Qs (by simp [h7,hf]),Qv h4];omega)).symm
 let eP:Fin 3 ≃ P:=
  ⟨λ i => if i=0 then ⟨a,ha⟩ else if i=1 then ⟨b,hb⟩ else ⟨c,hc⟩,
   λ p => if p.1=a then 0 else if p.1=b then 1 else 2,
   fun i => by fin_cases i <;> simp [h7.symm,hf.symm,h4.symm],
   fun ⟨p,hp⟩ => by rw [h9] at hp;simp at hp;rcases hp with rfl | rfl | rfl <;> simp [h7.symm,hf.symm,h4.symm]⟩
 let M:Matrix (Fin 3) (Fin 3) Q3:=λ i j => (eP i).1.rep j
 have h5:M.det≠0:=by
  have:M.det=dot3 (q8 a.rep b.rep) c.rep:=by rw [Matrix.det_fin_three];simp [M,eP,dot3,q8];ring
  rw [this];intro h0;apply h8;unfold RP2.join;rwa [<- RP2.qT c,RP2.qu,qG]
 let g:=Matrix.GeneralLinearGroup.mkOfDetNeZero M h5;have h1:qX P=univ.filter (λ s:P->Q5 => s≠0):=by
  ext s;simp only [m2c,QG,QX,true_and];constructor
  · rintro ⟨x,hl,rfl⟩ h0;obtain ⟨p,hp,hn⟩:=qy hg hl;exact hn ((z0 _).mp (Q8 h0 ⟨p,hp⟩))
  · intro ho
    let val:Q5->Q3:=fun | 0 => 0 | 1 => 1 | -1 => -1
    have h6:∀ t,q6 (val t)=t:=fun t => by cases t <;> simp [val,sz,qH,qN]
    let x:Vec3:=(g⁻¹).1.mulVec (λ i => val (s (eP i)))
    have hm:M.mulVec x=fun i => val (s (eP i)):=by change g.1.mulVec ((g⁻¹).1.mulVec _)=_;rw [Matrix.mulVec_mulVec,g.mul_inv,Matrix.one_mulVec]
    have hh:q7 P x=s:=funext λ p => by
     have hd:dot3 x p.1.rep=(M.mulVec x) (eP.symm p):=by simp only [dot3,Matrix.mulVec,dotProduct,Qg,M,Equiv.apply_symm_apply];ring
     simp [q7,hd,hm,h6]
    exact ⟨x,fun h0 => ho (by rw [<- hh,h0];funext p;simp [q7,dz,sz]),hh⟩
 let eS:(P->Q5) ≃ (Fin 3->Q5):=Equiv.arrowCongr eP.symm (Equiv.refl _);have hz:∀ s,(q4 s).card=(univ.filter λ i:Fin 3 => eS s i=0).card:=λ s =>
  card_bij (λ p hp => eP.symm ⟨p,cz s hp⟩)
   (fun p hp => fm (QX _) (by rcases mz.mp hp with ⟨_,h⟩;simpa [eS] using h))
   (λ _ _ _ _ h => Q9 Subtype.val (eP.symm.injective h))
   (fun i hi => ⟨(eP i).1,mz.mpr ⟨(eP i).2,by simpa [eS] using (fp hi).2⟩,by simp⟩)
 have h2:∀ (q:ℕ->Prop) [DecidablePred q],((qX P).filter λ s => q (q4 s).card).card =
     (univ.filter λ t:Fin 3->Q5 => t≠0/\q (univ.filter λ i:Fin 3 => t i=0).card).card:=λ q _ =>
  card_bij (λ s _ => eS s)
   (fun s hs => by rcases fp hs with ⟨hC,hq⟩;rw [h1,QG] at hC;exact fm (QX _) ⟨fun h0 => hC.2 (eS.injective (h0.trans (by funext i;rfl))),hz s▸hq⟩)
   (λ _ _ _ _ h => eS.injective h)
   (fun t ht => by rcases fp ht with ⟨_,h0,hq⟩;exact ⟨eS.symm t,fm (by rw [h1,QG];exact ⟨QX _,fun h => h0 (by rw [<- eS.apply_symm_apply t,h];rfl)⟩) (by rwa [hz,eS.apply_symm_apply]),eS.apply_symm_apply t⟩)
 unfold qk qE wo;rw [h2 (2 <= ·),h2 (· = 0),h2 (· = 1)];decide
lemma q11 {P:Q7 RP2} {p0:RP2} (h4:p0∈P) (hd:RP2.q5 (P.erase p0)) :
    (qk P).card+(wo P).card+(qE (P.erase p0)).card =
      (qE P).card+(qk (P.erase p0)).card+(wo (P.erase p0)).card:=by
 set P':=P.erase p0;let r:(P->Q5)->(P'->Q5):=λ s p => s ⟨p.1,QP p.2⟩
 let E (s':P'->Q5) (t:Q5):P->Q5:=λ p => if h:p.1=p0 then t else s' ⟨p.1,QO.mpr ⟨h,p.2⟩⟩
 have hR:∀ s' t,r (E s' t)=s':=λ _ _ => funext λ ⟨_,hp⟩ => dif_neg (QO.mp hp).1
 have hw:∀ s,E (r s) (s ⟨p0,h4⟩)=s:=fun _ => funext fun ⟨_,_⟩ => by dsimp [r,E];split_ifs with h;subst h;rfl;rfl
 have hA:∀ s∈qX P,r s∈qX P':=fun _ h => by rcases m2c.mp h with ⟨x,hx,rfl⟩;exact m2c.mpr ⟨x,hx,rfl⟩
 have hG:∀ s' t,(q4 (E s' t)).card=(q4 s').card+if t=0 then 1 else 0:=λ s' t => by
  have hD:p0∉q4 s':=λ h => (QO.mp (cz s' h)).1 rfl
  have hI:q4 (E s' t)=if t=0 then insert p0 (q4 s') else q4 s':=by
   ext p;by_cases hp:p=p0
   · subst hp;split_ifs with ht <;> simp [mz,E,h4,ht,hD]
   · split_ifs <;> simp only [mz,QQ,hp,false_or,E] <;> exact ⟨λ ⟨h1,h2⟩ => ⟨QO.mpr ⟨hp,h1⟩,h2⟩,λ ⟨h1,h2⟩ => ⟨QP h1,h2⟩⟩
  rw [hI];split_ifs;rw [Qs hD];rfl
 have h5:∀ s',E s' 1∈qX P->E s' (-1)∈qX P->E s' 0∈qX P:=λ s' h1 h2 => by
  rcases m2c.mp h1 with ⟨x1,hz,h7⟩;rcases m2c.mp h2 with ⟨x2,_,hn⟩
  have hd1:0 < dot3 x1 p0.rep:=(zn _).mp (by simpa [E,q7] using Q8 h7 ⟨p0,h4⟩)
  have hd2:dot3 x2 p0.rep < 0:=(qY _).mp (by simpa [E,q7] using Q8 hn ⟨p0,h4⟩)
  let z:=(-dot3 x2 p0.rep)•x1+(dot3 x1 p0.rep)•x2;have hH:q7 P z=E s' 0:=funext λ ⟨p,hp⟩ => by
   dsimp [q7,z,E];rw [da,ds,ds];split_ifs with h
   · rw [h,show (-dot3 x2 p0.rep)*dot3 x1 p0.rep+dot3 x1 p0.rep*dot3 x2 p0.rep=0 by ring,sz]
   · have h6:=QO.mpr ⟨h,hp⟩
     have ha:q6 (dot3 x1 p.rep)=s' ⟨p,h6⟩:=by have:=Q8 h7 ⟨p,hp⟩;dsimp [q7,E] at this;rwa [dif_neg h] at this
     have hb:q6 (dot3 x2 p.rep)=s' ⟨p,h6⟩:=by have:=Q8 hn ⟨p,hp⟩;dsimp [q7,E] at this;rwa [dif_neg h] at this
     cases hs:s' ⟨p,h6⟩ with
     | zero => rw [(z0 _).mp (ha.trans hs),(z0 _).mp (hb.trans hs)];simp [sz]
     | pos => exact qH (by nlinarith [(zn _).mp (ha.trans hs),(zn _).mp (hb.trans hs)])
     | neg => exact qN (by nlinarith [(qY _).mp (ha.trans hs),(qY _).mp (hb.trans hs)])
  refine m2c.mpr ⟨z,λ h0 => ?_,hH⟩
  obtain ⟨p,h6,hL⟩:=qy hd hz;have h1':=Q8 h7 ⟨p,QP h6⟩;have h2':=Q8 hH ⟨p,QP h6⟩;dsimp [q7,E] at h1' h2';rw [dif_neg (QO.mp h6).1] at h1' h2';rw [h0,dz,sz] at h2';exact hL ((z0 _).mp (h1'.trans h2'.symm))
 have h3:∀ s',E s' 0∈qX P->(∃ y:Vec3,0 < dot3 y p0.rep /\ ∀ p∈q4 s',dot3 y p.rep=0)->E s' 1∈qX P/\E s' (-1)∈qX P:=λ s' h0 ⟨y,hyp0,hyz⟩ => by
  rcases m2c.mp h0 with ⟨x0,_,hh⟩
  have hl:dot3 x0 p0.rep=0:=(z0 _).mp (by simpa [q7,E] using Q8 hh ⟨p0,h4⟩)
  obtain ⟨e,he,h9⟩:=q0a P x0 y;have hE:∀ u:Q3,u=1\/u = -1->E s' (q6 u)∈qX P:=λ u hu => by
   have ht : |u*(e / 2)| < e:=by rcases hu with rfl | rfl <;> simp [abs_of_pos (half_pos he)] <;> linarith
   refine m2c.mpr ⟨x0+(u*(e / 2))•y,λ h0' => ?_,funext λ ⟨p,hp⟩ => ?_⟩
   · have:=Q9 (dot3 · p0.rep) h0';rw [da,ds,hl,XF,dz] at this;rcases hu with rfl | rfl <;> nlinarith
   · rw [q7,h9 _ ht p hp];dsimp [E];by_cases h:p=p0
     · rw [XK h,if_pos (h▸hl),h,XB,sr_mul,qH (mul_pos (half_pos he) hyp0),XG]
     · rw [dif_neg h];have h1:=Q8 hh ⟨p,hp⟩;dsimp [q7,E] at h1;rw [dif_neg h] at h1
       split_ifs with h0'
       · rw [h0',sz] at h1;rw [hyz p (mz.mpr ⟨QO.mpr ⟨h,hp⟩,h1.symm⟩),Xx,sz,h1]
       · exact h1
  exact ⟨by simpa [qH one_pos] using hE 1 (Qa rfl),by simpa [qN (by norm_num:(-1:Q3) < 0)] using hE (-1) (Qb rfl)⟩
 have hB:∀ s'∈qX P',((qk P).filter (r · = s')).card+((wo P).filter (r · = s')).card+(if s'∈qE P' then 1 else 0) =
     ((qE P).filter (r · = s')).card+(if s'∈qk P' then 1 else 0)+(if s'∈wo P' then 1 else 0):=λ s' hs' => by
  have ho:∀ (q:ℕ->Prop) [DecidablePred q],(((qX P).filter λ s => q (q4 s).card).filter (r · = s')).card =
      (if E s' 0∈qX P/\q ((q4 s').card+1) then 1 else 0) +
      (if E s' 1∈qX P/\q (q4 s').card then 1 else 0) +
      (if E s' (-1)∈qX P/\q (q4 s').card then 1 else 0):=λ q _ => by
   have h1:(((qX P).filter λ s => q (q4 s).card).filter (r · = s')).card =
       (univ.filter λ t:Q5 => E s' t∈qX P/\q ((q4 s').card+if t=0 then 1 else 0)).card:=
    (card_bij (fun t _ => E s' t) (fun t ht => by rcases fp ht with ⟨_,hC,hq⟩;exact fm (fm hC (hG s' t▸hq)) (hR s' t))
      (fun _ _ _ _ h => by simpa [E] using Q8 h ⟨p0,h4⟩)
      (fun s hs => by rcases fp hs with ⟨hS,hr⟩;rcases fp hS with ⟨hC,hq⟩
                      exact ⟨s ⟨p0,h4⟩,fm (QX _) ⟨by rwa [<- hr,hw],by rw [<- hG,<- hr,hw];exact hq⟩,by rw [<- hr,hw]⟩)).symm
   rw [h1,Qy,show (univ:Q7 Q5)={0,1,-1} by decide,
       sum_insert (by decide:(0:Q5)∉({1,-1}:Q7 Q5)),
       sum_pair (by decide:(1:Q5) ≠ -1)]
   simp only [↓reduceIte,show (1:Q5)≠0 by decide,show (-1:Q5)≠0 by decide,XE,XD]
  have h8:E s' 0∈qX P\/E s' 1∈qX P\/E s' (-1)∈qX P:=by
   rcases m2c.mp hs' with ⟨x,hx,rfl⟩
   have hs:E (q7 P' x) (q6 (dot3 x p0.rep))∈qX P:=m2c.mpr ⟨x,hx,funext fun ⟨p,hp⟩ => by dsimp [q7,E];split_ifs with h;subst h;rfl;rfl⟩
   cases h:q6 (dot3 x p0.rep) <;> rw [h] at hs <;> simp_all
  have hf:(E s' 0∈qX P->E s' 1∈qX P/\E s' (-1)∈qX P)->(if E s' 1∈qX P then 1 else 0)+(if E s' (-1)∈qX P then 1 else 0)=(if E s' 0∈qX P then 1 else 0)+1:=λ hsp => by
   by_cases h0:E s' 0∈qX P
   · obtain ⟨h1,hm⟩:=hsp h0;simp [h0,h1,hm]
   · rcases h8 with h | h1 | hm
     · exact (h0 h).elim
     · simp [h0,h1,show E s' (-1)∉qX P from λ hm => h0 (h5 s' h1 hm)]
     · simp [h0,hm,show E s' 1∉qX P from λ h1 => h0 (h5 s' h1 hm)]
  unfold qk qE wo;rw [ho (2 <= ·),ho (· = 0),ho (· = 1)]
  simp only [QG,hs',true_and];rcases (show (q4 s').card=0\/(q4 s').card=1\/2<=(q4 s').card by omega) with hc | hc | hc
  · simp only [hc,show ¬(2<=0+1) by decide,show ¬(2<=0) by decide,show (0:ℕ)+1≠0 by decide,show (0:ℕ)+1=1 by decide,show (0:ℕ)≠1 by decide,and_true,and_false,↓reduceIte,XF,XE]
    exact hf fun h0 => h3 s' h0 ⟨p0.rep,dpos p0.rep_ne_zero,fun p hp => by rw [QA.mp hc] at hp;exact (QY _ hp).elim⟩
  · simp only [hc,show 2<=1+1 by decide,show ¬(2<=1) by decide,show (1:ℕ)+1≠0 by decide,show (1:ℕ)≠0 by decide,show (1:ℕ)+1≠1 by decide,and_true,and_false,↓reduceIte,XF,XE]
    exact (hf λ h0 => by
     obtain ⟨p1,hF⟩:=card_eq_one.mp hc;have hy:=cz s' (hF▸QT _);refine h3 s' h0 ⟨q8 p1.rep (q8 p0.rep p1.rep),?_,λ p hp => ?_⟩
     · rw [show dot3 (q8 p1.rep (q8 p0.rep p1.rep)) p0.rep=dot3 (q8 p0.rep p1.rep) (q8 p0.rep p1.rep) by dsimp [dot3,q8];ring]
       exact dpos (RP2.qO (QO.mp hy).1.symm)
     · rw [hF,QS] at hp;subst hp;rw [qG];exact zU _ _).symm
  · have hu:∀ t1 t2,E s' t1∈qX P->E s' t2∈qX P->t1=t2:=λ t1 t2 h1 h2 => by
     rcases m2c.mp h1 with ⟨x1,hz,h7⟩;rcases m2c.mp h2 with ⟨x2,hQ,hn⟩
     have hN:q7 P' x1=s':=funext fun ⟨p,hp⟩ => by have:=Q8 h7 ⟨p,QP hp⟩;dsimp [q7,E] at this;rwa [dif_neg (QO.mp hp).1] at this
     have hO:q7 P' x2=s':=funext fun ⟨p,hp⟩ => by have:=Q8 hn ⟨p,QP hp⟩;dsimp [q7,E] at this;rwa [dif_neg (QO.mp hp).1] at this
     obtain ⟨c,hK,hJ⟩:=wl hd (mv.mpr ⟨hs',hc⟩) hz hQ hN hO;have h1':=Q8 h7 ⟨p0,h4⟩;have h2':=Q8 hn ⟨p0,h4⟩;simp only [q7,E,↓reduceDIte] at h1' h2';rw [hJ,ds,z7 hK] at h2';exact h1'.symm.trans h2'
    simp only [hc,show 2<=(q4 s').card+1 by omega,show (q4 s').card+1≠0 by omega,show (q4 s').card≠0 by omega,show (q4 s').card+1≠1 by omega,show (q4 s').card≠1 by omega,and_true,and_false,↓reduceIte,XF,XE]
    rcases h8 with h0 | h1 | hm
    · simp [h0,(show E s' 1∉qX P from λ h => nomatch hu 0 1 h0 h),(show E s' (-1)∉qX P from λ h => nomatch hu 0 (-1) h0 h)]
    · simp [h1,(show E s' 0∉qX P from λ h => nomatch hu 0 1 h h1),(show E s' (-1)∉qX P from λ h => nomatch hu 1 (-1) h1 h)]
    · simp [hm,(show E s' 0∉qX P from λ h => nomatch hu 0 (-1) h hm),(show E s' 1∉qX P from λ h => nomatch hu 1 (-1) h hm)]
 have hg:=X1 rfl hB
 simp only [X3,sum_ite,X2,Xl,XG,
  show (qX P').filter (· ∈ qk P')=qk P' by ext;simp [mv],
  show (qX P').filter (· ∈ qE P')=qE P' by ext;simp [me],
  show (qX P').filter (· ∈ wo P')=wo P' by ext;simp [m2f],
  <- card_eq_sum_card_fiberwise (λ s h => hA s (mv.mp h).1),
  <- card_eq_sum_card_fiberwise (λ s h => hA s (me.mp h).1),
  <- card_eq_sum_card_fiberwise (λ s h => hA s (m2f.mp h).1)] at hg
 exact hg
theorem q1h {P:Q7 RP2} (h3:RP2.q5 P):(qk P).card+(wo P).card=(qE P).card+2:=by
 induction hn:P.card using Nat.strong_induction_on generalizing P with
 | h n ih =>
  have:=q0r h3
  by_cases h3e:P.card=3
  · exact q13 h3 h3e
  · obtain ⟨a,ha,b,hb,c,hc,h6,_,_,h2⟩:=ex3 h3
    have h4:({a,b,c}:Q7 RP2).card<=3:=(card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
    obtain ⟨p0,h5⟩:=QB.mp (by have:=card_sdiff_add_card_inter P ({a,b,c}:Q7 RP2);have:=(Qn (inter_subset_right (s₁:=P) (s₂:={a,b,c}))).trans h4;omega:0 < (P \ {a,b,c}).card)
    rcases QM.mp h5 with ⟨h1,h0⟩
    have hnc':RP2.q5 (P.erase p0):=λ l => by
     by_contra hall;push Not at hall
     exact h2 (RP2.qw h6 (hall a (QO.mpr ⟨fun h => h0 (by simp [h]),ha⟩)) (hall b (QO.mpr ⟨fun h => h0 (by simp [h]),hb⟩))▸hall c (QO.mpr ⟨fun h => h0 (by simp [h]),hc⟩))
    have:=ih (n - 1) (by omega) hnc' (by rw [Qt h1];omega);have:=q11 h1 hnc';omega
lemma kL {P:Q7 RP2} {s:P->Q5} : -s∈qX P↔s∈qX P:=by
 constructor <;> (intro h;rcases m2c.mp h with ⟨x,hx,h0⟩;exact m2c.mpr ⟨-x,Xc.mpr hx,by simp [jz,h0]⟩)
lemma jx {P:Q7 RP2} (σ:P->Q5):q4 (-σ)=q4 σ:=by
 have h:∀ s:Q5,-s=0↔s=0:=by decide
 ext p;simp only [mz,Pi.neg_apply,h]
lemma w3 {P:Q7 RP2} {σ:P->Q5} : -σ∈qk P↔σ∈qk P:=by simp [mv,kL,jx]
lemma w4 {P:Q7 RP2} {σ:P->Q5} : -σ∈qE P↔σ∈qE P:=by simp [me,kL,jx]
lemma jg {P:Q7 RP2} {τ σ:P->Q5}:zj (-τ) (-σ)↔zj τ σ:=
 ⟨fun h p hp => by simpa using h p (by simp [hp]),fun h p hp => by simp [h p (by simpa using hp)]⟩
lemma wW {P:Q7 RP2} (h3:RP2.q5 P) {σ:P->Q5} (h6:σ∈qX P) : -σ≠σ:=by
 rcases m2c.mp h6 with ⟨x,h2,rfl⟩;obtain ⟨p,h5,h4⟩:=qy h3 h2
 intro h0;have h1:=Q8 h0 ⟨p,h5⟩;simp only [Pi.neg_apply,q7] at h1;exact (by decide:∀ s:Q5,s≠0 -> -s≠s) _ (mt (z0 _).mp h4) h1
def z9 {P:Q7 RP2} (v:P->Q5) (hv:v∈qk P):RP2:=
 let h:=wv.mp (wK.mp hv).1;RP2.mk h.choose h.choose_spec.1
lemma zG {P:Q7 RP2} (h2:RP2.q5 P)
  {v:P->Q5} (hv:v∈qk P) {x:Vec3} (h0:x≠0) (hx:q7 P x=v):z9 v hv=RP2.mk x h0:=by
 have h:=m2c.mp (mv.mp hv).1;obtain ⟨c,hc,h1⟩:=wl h2 hv h0 h.choose_spec.1 hx h.choose_spec.2;exact RP2.qg.mpr ⟨c,hc.ne',h1⟩
lemma qo {P:Q7 RP2} {v:P->Q5} (hv:v∈qk P):q4 v=RP2.qJ P (z9 v hv):=by
 have h:=m2c.mp (mv.mp hv).1;ext p;simp only [mz,RP2.qJ,QG];refine ⟨λ ⟨hp,h0⟩ => ⟨hp,?_⟩,λ ⟨hp,hi⟩ => ⟨hp,?_⟩⟩
 · change RP2.inc p (RP2.mk h.choose h.choose_spec.1);rw [<- RP2.qT p,RP2.qu,qG];exact (z0 _).mp ((Q8 h.choose_spec.2 ⟨p,hp⟩).trans h0)
 · change RP2.inc p (RP2.mk h.choose h.choose_spec.1) at hi;rw [<- RP2.qT p,RP2.qu,qG] at hi;rw [<- Q8 h.choose_spec.2 ⟨p,hp⟩,q7,hi,sz]
lemma wS {P:Q7 RP2} {v:P->Q5} (hv:v∈qk P):z9 v hv∈RP2.qZ P:=by
 rw [RP2.qU,<- qo hv];exact (mv.mp hv).2
lemma wZ {P:Q7 RP2} (h6:RP2.q5 P) {v₁ v₂:P->Q5} (h0:v₁∈qk P) (h3:v₂∈qk P) :
    z9 v₁ h0=z9 v₂ h3↔v₁=v₂\/v₁ = -v₂:=by
 have h1:=m2c.mp (mv.mp h0).1;have h2:=m2c.mp (mv.mp h3).1;constructor
 · intro h5;obtain ⟨c,hc,h4⟩:=RP2.qg.mp h5
   rcases Xp hc with hn | hp
   · right;rw [<- h1.choose_spec.2,<- h2.choose_spec.2,h4,show c•h2.choose = -((-c)•h2.choose) by simp,jz,zB P (neg_pos.mpr hn)]
   · left;rw [<- h1.choose_spec.2,<- h2.choose_spec.2,h4,zB P hp]
 · rintro (rfl | rfl);rfl
   rw [zG h6 h0 (Xc.mpr h2.choose_spec.1) (by rw [jz,h2.choose_spec.2])];exact RP2.qg.mpr ⟨-1,by norm_num,by simp⟩
lemma jl {P:Q7 RP2} {l:RP2} (hl:l∈RP2.qZ P):q7 P l.rep∈qk P:=by
 refine mv.mpr ⟨m2c.mpr ⟨l.rep,l.rep_ne_zero,rfl⟩,?_⟩
 rw [show q4 (q7 P l.rep)=RP2.qJ P l by
  ext p;simp only [mz,RP2.qJ,QG,q7,z0];constructor <;> rintro ⟨hp,h⟩ <;> refine ⟨hp,?_⟩
  rwa [<- RP2.qT p,<- RP2.qT l,RP2.qu,qG];rwa [<- RP2.qT p,<- RP2.qT l,RP2.qu,qG] at h]
 exact RP2.qU.mp hl
lemma q1c {P:Q7 RP2} (h1:RP2.q5 P) (g:ℕ->ℕ) :
    ∑ v∈qk P,g (q4 v).card=2 * ∑ l∈RP2.qZ P,g (RP2.qJ P l).card:=by
 let f:(P->Q5)->RP2:=fun v => if hv:v∈qk P then z9 v hv else RP2.mk ![1,0,0] (by intro h;have:=Q8 h 0;norm_num at this)
 rw [<- sum_fiberwise_of_maps_to (g:=f) (fun v hv => by simp only [f,XK hv];exact wS hv),X5]
 refine X1 rfl λ l hl => ?_
 set v0:=q7 P l.rep;have h0:=jl hl;have h2:z9 v0 h0=l:=by rw [zG h1 h0 l.rep_ne_zero rfl,RP2.qT]
 have h3:(qk P).filter (f · = l)={v0,-v0}:=by
  ext v;simp only [QG,QQ,QS];constructor
  · rintro ⟨hv,h4⟩;simp only [f,XK hv] at h4;exact (wZ h1 hv h0).mp (h4.trans h2.symm)
  · rintro (rfl | rfl)
    · exact ⟨h0,by dsimp [f];rw [XK h0,h2]⟩
    · exact ⟨w3.mpr h0,by dsimp [f];rw [XK (w3.mpr h0)];exact ((wZ h1 _ h0).mpr (Qb rfl)).trans h2⟩
 rw [h3,sum_pair (wW h1 (mv.mp h0).1).symm,jx,qo h0,h2];omega
lemma q19 {P:Q7 RP2} (h0:RP2.q5 P) :
  ((qk P).filter λ v => (q4 v).card=2).card=2*(RP2.qK P).card:=by
 have h:=q1c h0 (λ k => if k=2 then 1 else 0)
 simp only [sum_ite,X2,Xl,XG,Xx,XE] at h;exact h
def qc {P:Q7 RP2} (e:P->Q5) (he:e∈qE P):RP2:=(card_eq_one.mp (jo.mp he).2).choose
lemma qL {P:Q7 RP2} {e:P->Q5} (he:e∈qE P):q4 e={qc e he}:=(card_eq_one.mp (me.mp he).2).choose_spec
lemma wO {P:Q7 RP2} {e:P->Q5} (he:e∈qE P):qc e he∈P:=cz e (by rw [qL he];simp)
lemma zt {P:Q7 RP2} {e:P->Q5} (he:e∈qE P):e ⟨qc e he,wO he⟩=0:=(mz.mp (by rw [qL he];simp)).2
lemma wB {P:Q7 RP2} {e:P->Q5} (he:e∈qE P) {p:RP2} (h1:p∈P) (h2:p≠qc e he):e ⟨p,h1⟩≠0:=
 λ h0 => h2 (QS.mp (qL he▸mz.mpr ⟨h1,h0⟩))
abbrev enz {P:Q7 RP2} {e:P->Q5} (he:e∈qE P) {p:RP2}:=@wB P e he p
def qQ (P:Q7 RP2) (f:P->Q5):Q7 (P->Q5):=(qE P).filter (λ e => zj e f)
def jc (P:Q7 RP2) (e:P->Q5):Q7 (P->Q5):=(wo P).filter (λ f => zj e f)
def qx (P:Q7 RP2) (e:P->Q5):Q7 (P->Q5):=(qk P).filter (λ v => zj v e)
def q9 (P:Q7 RP2) (v:P->Q5):Q7 (P->Q5):=(qE P).filter (λ e => zj v e)
lemma kz {P:Q7 RP2} (hnc:RP2.q5 P) {e:P->Q5} (he:e∈qE P):(jc P e).card=2:=by
 set p0:=qc e he;have h1:=wO he;rcases m2c.mp (me.mp he).1 with ⟨x0,_,h2⟩
 have h4:dot3 x0 p0.rep=0:=(z0 _).mp ((Q8 h2 ⟨p0,h1⟩).trans (zt he));obtain ⟨ep,h7,h3⟩:=q0a P x0 p0.rep;let fc (s:Q5):P->Q5:=λ p => if p.1=p0 then s else e p
 have h5:∀ s:Q3,s=1\/s = -1->fc (q6 s)∈jc P e:=λ s hs => by
  have ht : |s*(ep / 2)| < ep:=by rcases hs with rfl | rfl <;> simp [abs_of_pos (half_pos h7)] <;> linarith
  have h6:q6 s≠0:=by rcases hs with rfl | rfl <;> simp [qH,qN]
  refine fm (m2f.mpr ⟨m2c.mpr ⟨x0+(s*(ep / 2))•p0.rep,λ h0 => ?_,funext λ ⟨p,hp⟩ => ?_⟩,?_⟩) ?_
  · have:=Q9 (dot3 · p0.rep) h0;rw [da,ds,h4,XF,dz] at this;have:=dpos p0.rep_ne_zero;rcases hs with rfl | rfl <;> nlinarith
  · rw [q7,h3 _ ht p hp];dsimp [fc];by_cases h:p=p0
    · rw [if_pos h,if_pos (h▸h4),h,XB,sr_mul,qH (mul_pos (half_pos h7) (dpos p0.rep_ne_zero)),XG]
    · rw [if_neg h,if_neg (fun h0 => enz he hp h (by rw [<- Q8 h2 ⟨p,hp⟩,q7,h0,sz]))];exact Q8 h2 ⟨p,hp⟩
  · rw [QA,eq_empty_iff_forall_notMem];intro p hp;rcases mz.mp hp with ⟨ha,h0⟩
    dsimp [fc] at h0;split_ifs at h0 with h;exact h6 h0;exact enz he ha h h0
  · intro p hp;dsimp [fc];split_ifs with h
    · exact (hp (by rw [show p=⟨p0,h1⟩ from Qd h];exact zt he)).elim
    · rfl
 have h8:jc P e={fc 1,fc (-1)}:=by
  ext f;simp only [QQ,QS];constructor
  · intro hf;rcases fp hf with ⟨h9,hle⟩
    have h0:f ⟨p0,h1⟩≠0:=fun h => by have:p0∈q4 f:=mz.mpr ⟨h1,h⟩;rw [QA.mp (m2f.mp h9).2] at this;exact QY _ this
    cases hfp:f ⟨p0,h1⟩ with
    | zero => exact (h0 hfp).elim
    | pos => left;funext ⟨p,hp⟩;dsimp [fc];split_ifs with h;exact (show (⟨p,hp⟩:P)=⟨p0,h1⟩ from Qd h)▸hfp;exact (hle ⟨p,hp⟩ (enz he hp h)).symm
    | neg => right;funext ⟨p,hp⟩;dsimp [fc];split_ifs with h;exact (show (⟨p,hp⟩:P)=⟨p0,h1⟩ from Qd h)▸hfp;exact (hle ⟨p,hp⟩ (enz he hp h)).symm
  · rintro (rfl | rfl);simpa [qH one_pos] using h5 1 (Qa rfl);simpa [qN (by norm_num:(-1:Q3) < 0)] using h5 (-1) (Qb rfl)
 rw [h8,Qv (fun h => by have:=Q8 h ⟨p0,h1⟩;simp [fc] at this)]
lemma ji {P:Q7 RP2} (hF:RP2.q5 P) {e:P->Q5} (he:e∈qE P):(qx P e).card=2:=by
 set p0:=qc e he;have hn:=wO he;rcases m2c.mp (me.mp he).1 with ⟨x0,hN,h5⟩
 have hl:dot3 x0 p0.rep=0:=(z0 _).mp ((Q8 h5 ⟨p0,hn⟩).trans (zt he));set y0:=q8 p0.rep x0;obtain ⟨hD,h7,hU,hh⟩:=perp hN hl;set P':=P.erase p0;have hP':P'.Nonempty:=QB.mp (by rw [Qt hn];have:=q0r hF;omega)
 have hI:∀ q∈P',dot3 x0 q.rep≠0:=fun q hq hd => enz he (QP hq) (QO.mp hq).1 (by rw [<- Q8 h5 ⟨q,QP hq⟩,q7,hd,sz])
 let sgn (q:RP2):Q3:=if 0 < dot3 x0 q.rep then 1 else -1;let A (q:RP2):Q3:=sgn q*dot3 x0 q.rep;let B (q:RP2):Q3:=sgn q*dot3 y0 q.rep;have hA:∀ q∈P',0 < A q:=fun q hq => by dsimp [A,sgn];split_ifs with h;linarith;linarith [Xn (not_lt.mp h) (hI q hq)]
 have h9:∀ q (hq:q∈P') (z:Vec3),(q6 (dot3 z q.rep)=e ⟨q,QP hq⟩↔0 < sgn q*dot3 z q.rep)/\(q6 (dot3 z q.rep)=0↔sgn q*dot3 z q.rep=0):=λ q hq z => by
  rw [<- Q8 h5 ⟨q,QP hq⟩];dsimp [q7,sgn];split_ifs with h
  · rw [qH h,zn,z0];simp
  · rw [qN (Xn (not_lt.mp h) (hI q hq)),qY,z0];constructor <;> (constructor <;> intro h' <;> linarith)
 let tOf (s:Q3):Q3:=P'.sup' hP' (λ q => -s*B q / A q);let zOf (s:Q3):Vec3:=tOf s•x0+s•y0
 have ht:∀ s:Q3,s≠0->zOf s≠0:=λ s hs h => by
  have:=Q9 (dot3 · y0) h;rw [dz] at this;dsimp [zOf] at this;rw [da,ds,ds,qG x0 y0,h7,Xx,XF] at this;exact X7 hs hU.ne' this
 have h8:∀ s:Q3,s≠0->q7 P (zOf s)∈qx P e:=λ s hs => by
  obtain ⟨q0,ho,hr⟩:=exists_mem_eq_sup' hP' (λ q => -s*B q / A q)
  have hg:dot3 (zOf s) p0.rep=0:=by dsimp [zOf];rw [da,ds,ds,hl,hD];ring
  have hH:∀ q∈P',sgn q*dot3 (zOf s) q.rep=(tOf s - (-s*B q / A q))*A q:=λ q hq => by
   rw [sub_mul,Xj _ (hA q hq).ne'];dsimp [zOf,A,B];rw [da,ds,ds];ring
  have hle:zj (q7 P (zOf s)) e:=λ ⟨q,hqP⟩ hm => by
   by_cases hqp:q=p0
   · exact (hm (by simp [q7,hqp,hg,sz])).elim
   · have hq':=QO.mpr ⟨hqp,hqP⟩;have hnz':=mt (h9 q hq' (zOf s)).2.mpr hm
     exact (h9 q hq' (zOf s)).1.mpr (Xn (by rw [hH q hq'];exact mul_nonneg (sub_nonneg.mpr (le_sup' (f:=fun q => -s*B q / A q) hq')) (hA q hq').le) (Qc hnz'))
  refine fm (mv.mpr ⟨m2c.mpr ⟨zOf s,ht s hs,rfl⟩,?_⟩) hle;have hE:({p0,q0}:Q7 RP2)⊆q4 (q7 P (zOf s)):=λ q hq => by
   simp at hq;rcases hq with rfl | rfl
   · exact mz.mpr ⟨hn,by simp [q7,hg,sz]⟩
   · exact mz.mpr ⟨QP ho,(h9 q ho (zOf s)).2.mpr (by rw [hH q ho,<- hr,XI,Xy])⟩
  exact Qv (QO.mp ho).1.symm▸Qn hE
 have hm:q7 P (zOf 1)≠q7 P (zOf (-1)):=λ heq => by
  obtain ⟨c,hc,hL⟩:=wl hF (fp (h8 1 Xf)).1 (ht 1 Xf) (ht (-1) (by norm_num)) rfl heq.symm
  have:=Q9 (dot3 · y0) hL;dsimp [zOf] at this;rw [da,ds,ds,qG x0 y0,h7,ds,da,ds,ds,qG x0 y0,h7] at this;nlinarith
 have hQ:qx P e={q7 P (zOf 1),q7 P (zOf (-1))}:=by
  ext v;simp only [QQ,QS];constructor
  · intro hv;rcases fp hv with ⟨hx,hle⟩;rcases m2c.mp (mv.mp hx).1 with ⟨z,hz,hf⟩
    have hO:dot3 z p0.rep=0:=(z0 _).mp ((Q8 hf ⟨p0,hn⟩).trans (mz.mp (zm hle (by rw [qL he];simp [p0]))).2)
    set a:=dot3 z x0 / dot3 x0 x0;set b:=dot3 z y0 / dot3 y0 y0;have h1:z=a•x0+b•y0:=hh z hO;have hG:∀ q∈P',0<=a*A q+b*B q:=λ q hq => by
     rw [show a*A q+b*B q=sgn q*dot3 z q.rep by rw [h1,da,ds,ds];dsimp [A,B];ring]
     by_cases h0:v ⟨q,QP hq⟩=0
     · rw [(h9 q hq z).2.mp ((Q8 hf _).trans h0)]
     · exact ((h9 q hq z).1.mp ((Q8 hf _).trans (hle _ h0))).le
    have hJ:b≠0:=λ hb => by
     rw [hb,Xz,XE] at h1;obtain ⟨q,hq⟩:=hP';have hp:=hG q hq;rw [hb,Xy,XE] at hp;have hR:a≠0:=fun ha => hz (by rw [h1,ha,Xz])
     have hS:0 < a:=Xn (by nlinarith [hA q hq]) hR.symm
     have hve:v=e:=by rw [<- hf,h1,zB P hS,h5]
     have:=(mv.mp hx).2;have:=(me.mp he).2;rw [hve] at *;omega
    obtain ⟨q1,hV,q2,hK,hw⟩:=one_lt_card.mp (by have:=(mv.mp hx).2;omega:1 < (q4 v).card)
    obtain ⟨q0,h6,hB⟩:∃ q∈q4 v,q≠p0:=if h:q1=p0 then ⟨q2,hK,λ h2 => hw (h.trans h2.symm)⟩ else ⟨q1,hV,h⟩
    have hq0':q0∈P':=QO.mpr ⟨hB,cz v h6⟩;have hu:a*A q0+b*B q0=0:=by
     have:=(h9 q0 hq0' z).2.mp ((Q8 hf ⟨q0,cz v h6⟩).trans (mz.mp h6).2);rw [h1,da,ds,ds] at this;dsimp [A,B];linarith
    set s:Q3:=if 0 < b then 1 else -1;have h4:0 < |b|:=abs_pos.mpr hJ;have hy:b = |b| * s:=by dsimp [s];split_ifs with h;rw [abs_of_pos h,XG];rw [abs_of_neg (Xn (not_lt.mp h) hJ),mul_neg_one,XJ]
    have hT:a / |b| = tOf s:=le_antisymm
     (by rw [show a / |b| = -s*B q0 / A q0 by rw [hy] at hu;field_simp [h4.ne',(hA q0 hq0').ne'];linarith];exact le_sup' (f:=fun q => -s*B q / A q) hq0')
     (sup'_le _ _ fun q hq => by have:=hG q hq;rw [hy] at this;rw [div_le_div_iff₀ (hA q hq) h4];nlinarith)
    have h3:v=q7 P (zOf s):=by
     rw [<- hf,h1,show a•x0+b•y0 = |b| • zOf s by dsimp [zOf];rw [<- hT,smul_add,smul_smul,smul_smul,Xk _ h4.ne',<- hy],zB P h4]
    dsimp [s] at h3;split_ifs at h3 <;> simp [h3]
  · rintro (rfl | rfl);exact h8 1 Xf;exact h8 (-1) (by norm_num)
 rw [hQ,Qv hm]
lemma zA {P:Q7 RP2} (hnc:RP2.q5 P)
    {v:P->Q5} (hv:v∈qk P) {h3:RP2} (hg:h3∈q4 v) :
    ((q9 P v).filter (λ e => ∃ he:e∈qE P,qc e he=h3)).card=2:=by
 have h9:=cz v hg;have hu:=(mz.mp hg).2;rcases m2c.mp (mv.mp hv).1 with ⟨xv,hl,h6⟩
 have hm:dot3 xv h3.rep=0:=(z0 _).mp ((Q8 h6 ⟨h3,h9⟩).trans hu);set y0:=q8 h3.rep xv;obtain ⟨hB,hy,_,hq⟩:=perp hl hm;have hf:∀ q∈q4 v,q≠h3->dot3 y0 q.rep≠0:=λ q ha h5 hd0 => by
  have hN:dot3 xv q.rep=0:=(z0 _).mp ((Q8 h6 ⟨q,cz v ha⟩).trans (mz.mp ha).2);have hG:=RP2.qO h5.symm;obtain ⟨c,hc⟩:=qb hG (qG xv _▸hm) (qG xv _▸hN);have hO:c≠0:=fun h => hl (by rw [hc,h,Xz])
  have hL:dot3 y0 q.rep = -dot3 xv (q8 h3.rep q.rep):=by dsimp [y0,dot3,q8];ring
  rw [hL,hc,ds] at hd0;exact X7 hO (dpos hG).ne' (by linarith)
 let ec (s:Q5):P->Q5:=λ q => if q.1=h3 then 0 else if v q=0 then s*q6 (dot3 y0 q.1.rep) else v q
 obtain ⟨ep,hF,ho⟩:=q0a P xv y0;have hw:∀ s:Q3,s=1\/s = -1->ec (q6 s)∈(q9 P v).filter (λ e => ∃ he:e∈qE P,qc e he=h3):=λ s hs => by
  have ht : |s*(ep / 2)| < ep:=by rcases hs with rfl | rfl <;> simp [abs_of_pos (half_pos hF)] <;> linarith
  have hx:q6 s≠0:=by rcases hs with rfl | rfl <;> simp [qH,qN]
  have hr:ec (q6 s)∈qX P:=m2c.mpr ⟨xv+(s*(ep / 2))•y0,λ h0 => by
   have:=Q9 (dot3 · xv) h0;rw [da,ds,hy,Xx,XE,dz] at this;exact hl (za.mp this),
   funext λ ⟨q,h4⟩ => by
    rw [q7,ho _ ht q h4];dsimp [ec];by_cases h5:q=h3
    · rw [if_pos h5,if_pos (h5▸hm),h5,hB,Xx,sz]
    · rw [if_neg h5];by_cases h7:v ⟨q,h4⟩=0
      · rw [if_pos h7,if_pos ((z0 _).mp ((Q8 h6 ⟨q,h4⟩).trans h7)),XB,sr_mul,sr_mul,qH (half_pos hF),XH]
      · rw [if_neg h7,if_neg (fun h0 => h7 (by rw [<- Q8 h6 ⟨q,h4⟩,q7,h0,sz]))];exact Q8 h6 ⟨q,h4⟩⟩
  have hz:q4 (ec (q6 s))={h3}:=by
   ext q;simp only [mz,QS];constructor
   · rintro ⟨h4,h0⟩;by_contra h5;dsimp [ec] at h0;rw [if_neg h5] at h0;split_ifs at h0 with h7
     · rcases X8.mp h0 with h1 | h1;exact hx h1;exact hf q (mz.mpr ⟨h4,h7⟩) h5 ((z0 _).mp h1)
     · exact h7 h0
   · rintro rfl;exact ⟨h9,by simp [ec]⟩
  have heE:ec (q6 s)∈qE P:=me.mpr ⟨hr,by rw [hz,Qw]⟩
  refine fm (fm heE fun ⟨q,h4⟩ h7 => ?_) ⟨heE,(singleton_injective (by rw [<- qL heE,hz])).symm⟩
  have h5:q≠h3:=λ h => h7 ((show (⟨q,h4⟩:P)=⟨h3,h9⟩ from Qd h)▸hu)
  simp [ec,h5,h7]
 have hI:ec 1≠ec (-1):=λ heq => by
  obtain ⟨q1,hQ,q2,hH,hA⟩:=one_lt_card.mp (by have:=(mv.mp hv).2;omega:1 < (q4 v).card)
  obtain ⟨q,ha,h5⟩:∃ q∈q4 v,q≠h3:=if h:q1=h3 then ⟨q2,hH,λ h2 => hA (h.trans h2.symm)⟩ else ⟨q1,hQ,h⟩
  have h1:=Q8 heq ⟨q,cz v ha⟩;simp only [ec,if_neg h5,if_pos (mz.mp ha).2] at h1;exact (by decide:∀ s:Q5,s≠0->(1:Q5)*s≠(-1)*s) _ (mt (z0 _).mp (hf q ha h5)) h1
 have hK:(q9 P v).filter (λ e => ∃ he:e∈qE P,qc e he=h3)={ec 1,ec (-1)}:=by
  ext e;simp only [QG,q9,QQ,QS];constructor
  · rintro ⟨⟨heE,hle⟩,⟨_,hh⟩⟩;rcases m2c.mp (me.mp heE).1 with ⟨z,_,hE⟩
    have hJ:dot3 z h3.rep=0:=(z0 _).mp ((Q8 hE ⟨h3,h9⟩).trans (mz.mp (by rw [qL heE,hh];simp)).2)
    set a:=dot3 z xv / dot3 xv xv;set b:=dot3 z y0 / dot3 y0 y0;have h8:z=a•xv+b•y0:=hq z hJ;have hR:b≠0:=λ hb => by
     rw [hb,Xz,XE] at h8;have hD:q4 v⊆q4 e:=λ q ha => by
      rcases mz.mp ha with ⟨h4,h7⟩
      exact mz.mpr ⟨h4,by rw [<- Q8 hE ⟨q,h4⟩,q7,h8,ds,(z0 _).mp ((Q8 h6 ⟨q,h4⟩).trans h7),Xx,sz]⟩
     have:=Qn hD;have:=(me.mp heE).2;have:=(mv.mp hv).2;omega
    have hd:e=ec (q6 b):=funext λ ⟨q,h4⟩ => by
     dsimp [ec];split_ifs with h5 h7
     · exact (show (⟨q,h4⟩:P)=⟨qc e heE,wO heE⟩ from Qd (h5.trans hh.symm))▸zt heE
     · rw [<- Q8 hE ⟨q,h4⟩,q7,h8,da,ds,ds,(z0 _).mp ((Q8 h6 ⟨q,h4⟩).trans h7),Xx,XF,sr_mul]
     · exact (hle ⟨q,h4⟩ h7).symm
    rcases Xp hR with hn | hp;right;rwa [qN hn] at hd;left;rwa [qH hp] at hd
  · rintro (rfl | rfl);simpa [q9,qH one_pos] using hw 1 (Qa rfl);simpa [q9,qN (by norm_num:(-1:Q3) < 0)] using hw (-1) (Qb rfl)
 rw [hK,Qv hI]
lemma qS {P:Q7 RP2} (h2:RP2.q5 P) {v:P->Q5} (hv:v∈qk P) :
    (q9 P v).card=2*(q4 v).card:=by
 let f:(P->Q5)->RP2:=fun e => if he:e∈qE P then qc e he else RP2.mk ![1,0,0] (by intro h;have:=Q8 h 0;norm_num at this)
 rw [card_eq_sum_card_fiberwise (f:=f) (fun e he => by rcases fp he with ⟨heE,hle⟩;simp only [f,XK heE];exact zm hle (by rw [qL heE];simp))]
 have h0:∀ p∈q4 v,((q9 P v).filter (f · = p)).card=2:=λ p hp => by
  rw [<- zA h2 hv hp];congr 1;ext e;simp only [QG,q9];constructor
  · rintro ⟨⟨heE,hle⟩,h1⟩;simp only [f,XK heE] at h1;exact ⟨⟨heE,hle⟩,heE,h1⟩
  · rintro ⟨⟨heE,hle⟩,_,hl⟩;exact ⟨⟨heE,hle⟩,by dsimp [f];rw [XK heE,hl]⟩
 rw [X1 rfl h0,X2,Xl,XA]
lemma kx {P:Q7 RP2} (hJ:RP2.q5 P) {f:P->Q5} (hf:f∈wo P):3<=(qQ P f).card:=by
 by_contra hlt
 let Ff:Q7 RP2:=(qQ P f).attach.image λ e => qc e.1 (fp e.2).1
 obtain ⟨w0,hY,hx⟩:=q0u (show Ff.card<=2 from Qu.trans (by simpa using (show (qQ P f).card<=2 by omega)))
 rcases m2c.mp (m2f.mp hf).1 with ⟨x0,_,hb⟩
 have ho:∀ p∈P,dot3 x0 p.rep≠0:=λ p hp hd => by
  have:p∈q4 f:=mz.mpr ⟨hp,by rw [<- Q8 hb ⟨p,hp⟩,q7,hd,sz]⟩;rw [QA.mp (m2f.mp hf).2] at this;exact QY _ this
 obtain ⟨qh,h4,hF⟩:=qy hJ hY;set w:Vec3:=if dot3 x0 qh.rep*dot3 w0 qh.rep < 0 then w0 else -w0;have hQ:∀ p∈Ff,dot3 w p.rep=0:=fun p hp => by dsimp [w];split_ifs;exact hx p hp;simp [jw,hx p hp]
 have hI:dot3 x0 qh.rep*dot3 w qh.rep < 0:=by
  dsimp [w];split_ifs with h;exact h;rw [jw,mul_neg];linarith [Xn (not_lt.mp h) (X7 (ho qh h4) hF).symm]
 set Pw:=P.filter (dot3 w ·.rep≠0);let N:Q7 Vec3:=((Pw ×ˢ Pw).filter λ pq => pq.1≠pq.2).image λ pq => dot3 w pq.2.rep•pq.1.rep - dot3 w pq.1.rep•pq.2.rep
 have hN:∀ n∈N,n≠0:=λ n hn h0 => by
  rcases QH.mp hn with ⟨⟨q1,q2⟩,hL,rfl⟩;rcases fp hL with ⟨hm,h7⟩;rcases QU.mp hm with ⟨hZ,hO⟩
  have hG:=(fp hZ).2;have hB:=(fp hO).2;apply h7;rw [<- RP2.qT q1,<- RP2.qT q2,RP2.qg];refine ⟨dot3 w q1.rep / dot3 w q2.rep,X9 hG hB,?_⟩;have h1:=Q9 ((dot3 w q2.rep)⁻¹ • ·) (Xb.mp h0);rwa [smul_smul,Xh hB,one_smul,smul_smul,<- div_eq_inv_mul] at h1
 let poly (n:Vec3):Polynomial Q3:=Polynomial.C (n 0)+Polynomial.C (n 1)*Polynomial.X+Polynomial.C (n 2)*Polynomial.X^2;obtain ⟨t,ht⟩:=Infinite.exists_notMem_finset (N.biUnion λ n => (poly n).roots.toFinset)
 let u:Vec3:=![1,t,t^2]
 have hu:∀ n∈N,dot3 u n≠0:=λ n hn hd => ht (QV.mpr ⟨n,hn,Qk.mpr
  ((Polynomial.mem_roots λ h0 => hN n hn (by
    have hc (k:ℕ):=Q9 (Polynomial.coeff · k) h0;ext i;fin_cases i
    · simpa [poly] using hc 0
    · simpa [poly] using hc 1
    · simpa [poly] using hc 2)).mpr (by simp [poly,dot3,u] at hd ⊢;linarith))⟩)
 obtain ⟨ep,hU,hl⟩:=q0a P x0 u;obtain ⟨d,⟨hS,hT⟩,hz⟩:=((Set.Ioo_infinite hU).sdiff (N.image λ n => -(dot3 x0 n) / dot3 u n).finite_toSet).nonempty
 set x1:=x0+d•u;have ha:q7 P x1=f:=funext fun ⟨p,hp⟩ => by rw [q7,hl d (by rw [abs_of_pos hS];exact hT) p hp,if_neg (ho p hp)];exact Q8 hb ⟨p,hp⟩
 have h5:∀ p∈P,dot3 x1 p.rep≠0:=λ p hp hd => by
  have:p∈q4 f:=mz.mpr ⟨hp,by rw [<- Q8 ha ⟨p,hp⟩,q7,hd,sz]⟩;rw [QA.mp (m2f.mp hf).2] at this;exact QY _ this
 let h3 (q:RP2):Q3:=-(dot3 x1 q.rep) / dot3 w q.rep;have hD:∀ q1∈Pw,∀ q2∈Pw,q1≠q2->h3 q1≠h3 q2:=λ q1 h1 q2 h2 h7 heq => by
  have hG:=(fp h1).2;have hB:=(fp h2).2;have hn:dot3 w q2.rep•q1.rep - dot3 w q1.rep•q2.rep∈N:=QH.mpr ⟨(q1,q2),fm (QU.mpr ⟨h1,h2⟩) h7,rfl⟩;have hd:dot3 x1 (dot3 w q2.rep•q1.rep - dot3 w q1.rep•q2.rep)=0:=by
   rw [qG,dsub,ds,ds,qG q1.rep,qG q2.rep];dsimp [h3] at heq;field_simp [hG,hB] at heq;linarith
  dsimp [x1] at hd;rw [da,ds] at hd;exact hz (QH.mpr ⟨_,hn,by field_simp [hu _ hn];linarith⟩)
 set Phit:=Pw.filter (0 < h3 ·)
 have hW:Phit.Nonempty:=⟨qh,fm (fm h4 fun h0 => by rw [h0,Xx] at hI;linarith) (by
  have hneg:dot3 x1 qh.rep*dot3 w qh.rep < 0:=(qY _).mp (by
   rw [sr_mul,show q6 (dot3 x1 qh.rep)=q6 (dot3 x0 qh.rep) from (Q8 ha ⟨qh,h4⟩).trans (Q8 hb ⟨qh,h4⟩).symm,<- sr_mul,qN hI])
  dsimp [h3];rcases Xp (h5 qh h4) with h | h;exact div_pos (by linarith) (by nlinarith);exact div_pos_of_neg_of_neg (by linarith) (by nlinarith))⟩
 obtain ⟨q0,hr,h9⟩:=exists_min_image Phit h3 hW;have h6:=(fp hr).1;have hA:=(fp h6).1;have hh:=(fp h6).2;set t0:=h3 q0;have hR:0 < t0:=(fp hr).2;set z:=x1+t0•w;have hw:dot3 z q0.rep=0:=by dsimp [z,t0,h3];rw [da,ds,Xj _ hh];ring
 have hg:∀ q∈P,q≠q0->q6 (dot3 z q.rep)=q6 (dot3 x1 q.rep):=λ q h8 h7 => by
  dsimp [z];rw [da,ds];by_cases hwq:dot3 w q.rep=0
  · rw [hwq,Xx,XE]
  · have hy:q∈Pw:=fm h8 hwq
    have hE:dot3 x1 q.rep+t0*dot3 w q.rep=(1 - t0 / h3 q)*dot3 x1 q.rep:=by dsimp [h3];field_simp [hwq,h5 q h8];ring
    have hpos:0 < 1 - t0 / h3 q:=by
     by_cases h:0 < h3 q
     · rw [sub_pos,div_lt_one h];exact Xn (h9 q (fm hy h)) (hD q hy q0 h6 h7).symm
     · linarith [div_neg_of_pos_of_neg hR (Xn (not_lt.mp h) (X9 (Xc.mpr (h5 q h8)) hwq))]
    rw [hE,z7 hpos]
 have hV:z≠0:=λ h0 => by
  obtain ⟨q,hq⟩:=QB.mp (by rw [Qt hA];have:=q0r hJ;omega:0 < (P.erase q0).card)
  have hs:=hg q (QP hq) (QO.mp hq).1;rw [h0,dz,sz] at hs;exact h5 q (QP hq) ((z0 _).mp hs.symm)
 set e:=q7 P z;have hK:q4 e={q0}:=by
  ext q;simp only [mz,QS];constructor
  · rintro ⟨h8,h0⟩;by_contra h7;have hs:=hg q h8 h7;change q6 (dot3 z q.rep)=0 at h0;rw [h0] at hs;exact h5 q h8 ((z0 _).mp hs.symm)
  · rintro rfl;exact ⟨hA,by simp [e,q7,hw,sz]⟩
 have heE:e∈qE P:=me.mpr ⟨m2c.mpr ⟨z,hV,rfl⟩,by rw [hK,Qw]⟩
 have hH:zj e f:=fun ⟨q,h8⟩ h7 => (hg q h8 (by rintro rfl;exact h7 (by simp [e,q7,hw,sz]))).trans (Q8 ha ⟨q,h8⟩)
 exact hh (hQ q0 (QH.mpr ⟨⟨e,fm heE hH⟩,mem_attach _ _,(singleton_injective (by rw [<- qL heE,hK])).symm⟩))
theorem q05 {P:Q7 RP2} (h0:RP2.q5 P) :
   2*(RP2.qK P).card=6 + ∑ v∈qk P,((q4 v).card - 3) + ∑ f∈wo P,((qQ P f).card - 3):=by
 have heuler:=q1h h0;have hord:=q19 h0;have hVE : ∑ v∈qk P,(q4 v).card=(qE P).card:=by
  have h1 : ∑ v∈qk P,(q9 P v).card = ∑ e∈qE P,(qx P e).card:=by simp only [q9,qx,Qy];rw [X6]
  rw [X1 rfl λ v hv => qS h0 hv,<- X5,X1 rfl λ e he => ji h0 he,X2,Xl,XA] at h1;omega
 have hFE : ∑ f∈wo P,(qQ P f).card=2*(qE P).card:=by
  have h1 : ∑ f∈wo P,(qQ P f).card = ∑ e∈qE P,(jc P e).card:=by simp only [qQ,jc,Qy];rw [X6]
  rw [h1,X1 rfl λ e he => kz h0 he,X2,Xl,XA]
 have hV : ∑ v∈qk P,(q4 v).card+((qk P).filter λ v => (q4 v).card=2).card=3*(qk P).card + ∑ v∈qk P,((q4 v).card - 3):=by
  have hs:=X1 (s₁:=qk P) rfl fun v hv => (show (q4 v).card+(if (q4 v).card=2 then 1 else 0)=3+((q4 v).card - 3) by have:=(mv.mp hv).2;split_ifs <;> omega)
  simp only [X3,sum_ite,X2,Xl,XG,Xx,XE] at hs;linarith
 have hF : ∑ f∈wo P,(qQ P f).card=3*(wo P).card + ∑ f∈wo P,((qQ P f).card - 3):=by
  have hs:=X1 (s₁:=wo P) rfl fun f hf => (show (qQ P f).card=3+((qQ P f).card - 3) by have:=kx h0 hf;omega)
  simp only [X3,X2,Xl] at hs;linarith
 omega
theorem kH {P:Q7 RP2} (h0:RP2.q5 P) :
  3 + ∑ l∈RP2.qZ P,((RP2.qJ P l).card - 3)<=(RP2.qK P).card:=by
 have:=q05 h0;have:=q1c h0 (· - 3);omega
def z3 {P:Q7 RP2} (v:P->Q5):Prop:=(q4 v).card=3
def q0f (P:Q7 RP2) (f:P->Q5):Prop:=(qQ P f).card=3
def kR (P:Q7 RP2) (e:P->Q5):Prop:=(∀ v∈qx P e,z3 v)/\(∀ f∈jc P e,q0f P f)
def js (P:Q7 RP2):Q7 (P->Q5):=(qE P).filter (λ e => kR P e)
def wr (P:Q7 RP2):Q7 (P->Q5):=(qE P).filter (λ e => ¬ kR P e)
lemma q0t {P:Q7 RP2} (h1:RP2.q5 P):(wr P).card<=32*(RP2.qK P).card:=by
 set V2:=(qk P).filter λ v => (q4 v).card=2
 set V4:=(qk P).filter λ v => 4<=(q4 v).card
 set F4:=(wo P).filter λ f => 4<=(qQ P f).card
 have h5:wr P⊆V2.biUnion (q9 P)∪V4.biUnion (q9 P)∪F4.biUnion (qQ P):=λ e he => by
  rcases fp he with ⟨heE,hb⟩;unfold kR at hb;rw [not_and_or] at hb
  rcases hb with h8 | h6
  · push Not at h8;obtain ⟨v,hv,ha⟩:=h8;rcases fp hv with ⟨h0,hle⟩;have h2:=(mv.mp h0).2;unfold z3 at ha
    rcases (show (q4 v).card=2\/4<=(q4 v).card by omega) with h | h
    · exact QK _ (QK _ (QV.mpr ⟨v,fm h0 h,fm heE hle⟩))
    · exact QK _ (QL _ (QV.mpr ⟨v,fm h0 h,fm heE hle⟩))
  · push Not at h6;obtain ⟨f,hf,h9⟩:=h6;rcases fp hf with ⟨h7,hle⟩;have:=kx h1 h7;unfold q0f at h9
    exact QL _ (QV.mpr ⟨f,fm h7 (by omega),fm heE hle⟩)
 have hm:=q05 h1;have h3:=q19 h1;have hc1:(V2.biUnion (q9 P)).card<=8*(RP2.qK P).card:=
  Qp.trans (by rw [X1 rfl fun v hv => by rcases fp hv with ⟨h0,h2⟩;rw [qS h1 h0,h2],X2,Xl,h3];omega)
 have hc2:(V4.biUnion (q9 P)).card<=16*(RP2.qK P).card:=
  Qp.trans ((QZ (g:=fun v => 8*((q4 v).card - 3)) fun v hv => by rcases fp hv with ⟨h0,h4⟩;rw [qS h1 h0];omega).trans
   (by rw [<- X5];have : ∑ v∈V4,((q4 v).card - 3) <= ∑ v∈qk P,((q4 v).card - 3):=sum_le_sum_of_subset (QD _ _);omega))
 have hc3:(F4.biUnion (qQ P)).card<=8*(RP2.qK P).card:=
  Qp.trans ((QZ (g:=fun f => 4*((qQ P f).card - 3)) fun f hf => by have:=(fp hf).2;omega).trans
   (by rw [<- X5];have : ∑ f∈F4,((qQ P f).card - 3) <= ∑ f∈wo P,((qQ P f).card - 3):=sum_le_sum_of_subset (QD _ _);omega))
 have:=(Qn h5).trans ((Qo _ _).trans (Nat.add_le_add_right (Qo _ _) _));omega
end E_
end
section
open scoped BigOperators Classical
open Finset
namespace E_
namespace G2b
abbrev ST:=Q5
abbrev z0:=wg
abbrev s1:=zn
abbrev sn:=qY
abbrev sz:=j3
abbrev da:=ww
abbrev ds:=zJ
abbrev dar:=q0k
abbrev dsr:=zN
abbrev dc:=qG
lemma dpos {u:Vec3} (h:u≠0):0 < dot3 u u:=Xn (kb u) (Qc (mt za.mp h))
lemma sr_mul (a b:Q3):q6 (a*b)=q6 a*q6 b:=by
 rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb <;>
  simp [qN,qH,sz,mul_pos_of_neg_of_neg,mul_neg_of_neg_of_pos,mul_neg_of_pos_of_neg, *]
lemma kE {s:ST} (h:s≠0) : -s≠s:=by revert s;decide
lemma q0m {a b c:ST} (h:a≠0) (e:a*b=a*c):b=c:=by revert a b c;decide
lemma q1t {a b c d:ST} (ha:a≠0) (hb:b≠0) (h:a≠b) (e:a*c=b*d):d = -c:=by revert a b c d;decide
lemma q10 {a b c:ST} (ha:a≠0) (hb:b≠0) (hc:c≠0) (e:a*a = -(b*c)) : -b=c:=by revert a b c;decide
lemma q1k {a b c:ST} (ha:a≠0) (hb:b≠0) (hc:c≠0) (h1:¬(a=1/\b=1/\c=1)) (h2:¬(a = -1/\b = -1/\c = -1)) :
 (if b = -c then 1 else 0)+((if a = -c then 1 else 0)+(if a = -b then 1 else 0))=2:=by revert a b c;decide
lemma fp {α} {s:Q7 α} {p:α->Prop} [DecidablePred p] {a} (h:a∈s.filter p):a∈s/\p a:=QG.mp h
lemma fm {α} {s:Q7 α} {p:α->Prop} [DecidablePred p] {a} (h1:a∈s) (h2:p a):a∈s.filter p:=QG.mpr ⟨h1,h2⟩
lemma q0d {u x y:Vec3} (hu:u≠0) (hx:dot3 x u=0) (hy:dot3 y u=0):∃ t:Q3,q8 x y=t•u:=
 (qq hu).mp (by rw [j6,k6,hx,hy,Xz,Xz,XI,neg_zero])
section
variable {P:Q7 RP2}
abbrev em {e:P->ST} (he:e∈qE P):=wO he
abbrev cz (s:P->ST):=wP s
abbrev mz {s:P->ST} {p:RP2}:=@z5 P s p
abbrev enz {e:P->ST} (he:e∈qE P) {p:RP2}:=@wB P e he p
lemma eE {v e:P->ST} (h:e∈q9 P v):e∈qE P:=(fp h).1
lemma eL {v e:P->ST} (h:e∈q9 P v):zj v e:=(fp h).2
lemma vE {v e:P->ST} (hv:v∈qk P) (he:e∈q9 P v):v∈qx P e:=fm hv (eL he)
lemma vC {v:P->ST} (hv:v∈qk P):∃ x:Vec3,x≠0/\q7 P x=v:=wv.mp (wK.mp hv).1
lemma eC {e:P->ST} (he:e∈qE P):∃ x:Vec3,x≠0/\q7 P x=e:=wv.mp (jo.mp he).1
lemma fnz {f:P->ST} (hf:f∈wo P) (q:P):f q≠0:=λ h => by
 have:q.1∈q4 f:=mz.mpr ⟨q.2,h⟩;rw [QA.mp (q01.mp hf).2] at this;exact QY _ this
lemma ez {e:P->ST} (he:e∈qE P) {q:P} (h:q.1=qc e he):e q=0:=
 (Qd h:q=⟨_,em he⟩)▸zt he
lemma jU {v:P->ST} {x:Vec3} (hx:q7 P x=v) (p:RP2) (hp:p∈q4 v):dot3 x p.rep=0:=
 (z0 _).mp ((Q8 hx ⟨p,cz v hp⟩).trans (mz.mp hp).2)
lemma q14 {e:P->ST} {x:Vec3} (he:e∈qE P) (hx:q7 P x=e):dot3 x (qc e he).rep=0:=
 (z0 _).mp ((Q8 hx ⟨_,em he⟩).trans (zt he))
lemma el_z {v e:P->ST} (he:e∈qE P) (hle:zj v e):qc e he∈q4 v:=
 zm hle (by rw [qL he];simp)
lemma q0h {e f:P->ST} (he:e∈qE P) (hle:zj e f) (q:P):e q=if q.1=qc e he then 0 else f q:=by
 split_ifs with h;exact ez he h;exact hle q (enz he q.2 h)
lemma q0x {f e1 e2:P->ST} (h1:e1∈qQ P f) (h2:e2∈qQ P f)
 (hl:qc e1 (fp h1).1=qc e2 (fp h2).1):e1=e2:=
 funext fun q => by rw [q0h (fp h1).1 (fp h1).2,q0h (fp h2).1 (fp h2).2,hl]
variable (hnc:RP2.q5 P)
include hnc
lemma q17 {e v w:P->ST} (hv:v∈qx P e) (hw:w∈qx P e):v ≠ -w:=by
 rintro rfl;rcases fp hw with ⟨h4,h1⟩;rcases vC h4 with ⟨x,hx,h2⟩;obtain ⟨q,hq,h3⟩:=qy hnc hx
 have h0:w ⟨q,hq⟩≠0:=by rw [<- Q8 h2 ⟨q,hq⟩,q7];exact mt (z0 _).mp h3
 exact kE h0 (((fp hv).2 ⟨q,hq⟩ (by simp [h0])).trans (h1 ⟨q,hq⟩ h0).symm)
lemma q15 {e v w:P->ST} (hv:v∈qx P e) (hw:w∈qx P e)
 {p q:RP2} (h0:p≠q) (h5:p∈q4 v) (h1:q∈q4 v) (h4:p∈q4 w) (h2:q∈q4 w):v=w:=by
 have h3:=(fp hv).1;have h6:=(fp hw).1;rw [qo h3,RP2.qJ,QG] at h5 h1;rw [qo h6,RP2.qJ,QG] at h4 h2;exact ((wZ hnc h3 h6).mp ((RP2.qw h0 h5.2 h1.2).trans (RP2.qw h0 h4.2 h2.2).symm)).resolve_right (q17 hnc hv hw)
def zC {e v:P->Q5} (he:e∈qE P) (hv:v∈qx P e):P->Q5:=
 (card_eq_one.mp (by rw [Qt hv,ji hnc he]:((qx P e).erase v).card=1)).choose
lemma q1o {e v:P->ST} (he:e∈qE P) (hv:v∈qx P e) :
 (qx P e).erase v={zC hnc he hv}:=
 (card_eq_one.mp (by rw [Qt hv,ji hnc he]:((qx P e).erase v).card=1)).choose_spec
lemma qj {e v:P->Q5} (he:e∈qE P) (hv:v∈qx P e) :
 zC hnc he hv∈qx P e/\zC hnc he hv≠v:=by
 have hm:=q1o hnc he hv▸QT _;exact ⟨QP hm,(QO.mp hm).1⟩
lemma zK {e v w:P->Q5} (he:e∈qE P)
 (hv:v∈qx P e) (hw:w∈qx P e) (h0:w≠v):w=zC hnc he hv:=
 QS.mp (q1o hnc he hv▸QO.mpr ⟨h0,hw⟩)
lemma jD {e v:P->Q5} (he:e∈qE P) (hv:v∈qx P e) :
 zC hnc he (qj hnc he hv).1=v:=
 (zK hnc he (qj hnc he hv).1 hv (qj hnc he hv).2.symm).symm
abbrev ovM {e v:P->ST}:=@qj P hnc e v
def wJ {v e:P->Q5} (hv:v∈qk P) (he:e∈q9 P v):P->Q5:=
 (card_eq_one.mp (by rw [Qt (fm he ⟨eE he,rfl⟩),zA hnc hv (el_z (eE he) (eL he))] :
  (((q9 P v).filter (λ e' => ∃ he':e'∈qE P,qc e' he'=qc e (eE he))).erase e).card=1)).choose
lemma q1p {v e:P->ST} (hv:v∈qk P) (he:e∈q9 P v) :
 ((q9 P v).filter (λ e' => ∃ he':e'∈qE P,qc e' he'=qc e (eE he))).erase e={wJ hnc hv he}:=
 (card_eq_one.mp (by rw [Qt (fm he ⟨eE he,rfl⟩),zA hnc hv (el_z (eE he) (eL he))])).choose_spec
lemma zH {v e:P->Q5} (hv:v∈qk P) (he:e∈q9 P v) :
 let e':=wJ hnc hv he;e'∈q9 P v/\e'≠e /\ ∃ he':e'∈qE P,qc e' he'=qc e (QG.mp he).1:=by
 rcases QO.mp (q1p hnc hv he▸QT _) with ⟨h0,hf⟩;rcases fp hf with ⟨hve,hl⟩;exact ⟨hve,h0,hl⟩
lemma zI {v e e':P->Q5} (hv:v∈qk P) (he:e∈q9 P v)
 (h0:e'∈q9 P v) (h1:e'≠e) (hl:qc e' (QG.mp h0).1=qc e (QG.mp he).1):e'=wJ hnc hv he:=
 QS.mp (q1p hnc hv he▸QO.mpr ⟨h1,fm h0 ⟨eE h0,hl⟩⟩)
lemma jX {v e:P->Q5} (hv:v∈qk P) (he:e∈q9 P v) :
 wJ hnc hv (zH hnc hv he).1=e:=by
 obtain ⟨h1,h0,_,hl⟩:=zH hnc hv he;exact (zI hnc hv h1 he h0.symm hl.symm).symm
lemma q1s {e v w:P->ST} (he:e∈qE P) (hv:v∈qx P e) (hw:w∈qx P e)
 (h9:v≠w) {xv xw:Vec3} (h5:q7 P xv=v) (h6:q7 P xw=w):q7 P (xv+xw)=e:=by
 set p0:=qc e he;have h3:=(fp hv).2;have h4:=(fp hw).2;funext ⟨q,hqP⟩;dsimp [q7];rw [da]
 by_cases hqp:q=p0
 . rw [jU h5 q (hqp▸el_z he h3),jU h6 q (hqp▸el_z he h4),XE,sz];exact (ez he hqp).symm
 . have ha:¬ (dot3 xv q.rep=0/\dot3 xw q.rep=0):=λ ⟨h1,h2⟩ => h9 (q15 hnc hv hw (Qc hqp)
    (el_z he h3) ((z5 (σ:=v)).mpr ⟨hqP,by rw [<- Q8 h5 ⟨q,hqP⟩,q7,h1,sz]⟩)
    (el_z he h4) ((z5 (σ:=w)).mpr ⟨hqP,by rw [<- Q8 h6 ⟨q,hqP⟩,q7,h2,sz]⟩))
   let s:Q3:=if e ⟨q,hqP⟩=1 then 1 else -1;have hs:∀ x:Q3,q6 x=e ⟨q,hqP⟩ <-> 0 < s*x:=λ x => by
    dsimp [s];cases heq:e ⟨q,hqP⟩ with
    | zero => exact (enz he hqP hqp heq).elim | pos => simp [s1] | neg => simp [sn]
   have h7:∀ {u:P->ST} {xu:Vec3},zj u e->q7 P xu=u->0<=s*dot3 xu q.rep:=λ {u _} hlu hxu =>
    if h0:u ⟨q,hqP⟩=0 then by rw [(z0 _).mp ((Q8 hxu ⟨q,hqP⟩).trans h0),Xx] else ((hs _).mp ((Q8 hxu ⟨q,hqP⟩).trans (hlu ⟨q,hqP⟩ h0))).le
   have h1:=h7 h3 h5;have h2:=h7 h4 h6;have h8:s≠0:=by dsimp [s];split_ifs <;> norm_num
   exact (hs _).mpr (by by_contra h;rw [mul_add] at h;exact ha ⟨(X8.mp (by linarith)).resolve_left h8,(X8.mp (by linarith)).resolve_left h8⟩)
lemma q0v {v e:P->ST} (hv:v∈qk P) (he:e∈q9 P v)
 {q:RP2} (h9:q∈q4 v) (hqp:q≠qc e (eE he)):wJ hnc hv he ⟨q,cz v h9⟩ = -e ⟨q,cz v h9⟩:=by
 have heE:=eE he;set p0:=qc e heE;obtain ⟨hd,hl,h4,hm⟩:=zH hnc hv he;rcases vC hv with ⟨xv,h5,h0⟩;rcases eC heE with ⟨z,_,hf⟩;rcases eC h4 with ⟨z',_,h3⟩
 have h8:=jU h0 p0 (el_z heE (eL he));obtain ⟨b,hb⟩:=q0d p0.rep_ne_zero h8 (q14 heE hf);obtain ⟨b',hg⟩:=q0d p0.rep_ne_zero h8 (hm▸q14 h4 h3);have h7:∀ {e1:P->ST} {u:Vec3} {c:Q3},e1∈qE P->q7 P u=e1->q8 xv u=c•p0.rep->c≠0:=λ {e1 _ _} hE hus hc hc0 => by
  rw [hc0,Xz] at hc;obtain ⟨t,ht⟩:=(qq h5).mp hc;have:=Qn (show q4 v⊆q4 e1 from fun r hr => mz.mpr ⟨cz v hr,by rw [<- Q8 hus ⟨r,cz v hr⟩,q7,ht,ds,jU h0 r hr,Xx,sz]⟩)
  have:=(jo.mp hE).2;have:=(wK.mp hv).2;omega
 have hh:=mt (z0 _).mp (h7 heE hf hb);have hsb':=mt (z0 _).mp (h7 h4 h3 hg)
 obtain ⟨a,ha⟩:=(qq h5).mp (show q8 xv (b'•z - b•z')=0 by
  have:q8 xv (b'•z - b•z')=b'•q8 xv z - b•q8 xv z':=by ext i;fin_cases i <;> (dsimp [q8];ring)
  rw [this,hb,hg,smul_smul,smul_smul,XA b' b,XI])
 have h6:∀ r (hr:r∈q4 v),q6 b'*e ⟨r,cz v hr⟩=q6 b*wJ hnc hv he ⟨r,cz v hr⟩:=λ r hr => by
  have h1:=Q9 (dot3 · r.rep) ha;rw [kN,ds,ds,ds,jU h0 r hr,Xx] at h1;have h2:=Q9 q6 (show b'*dot3 z r.rep=b*dot3 z' r.rep by linarith)
  rw [sr_mul,sr_mul] at h2;rwa [<- Q8 hf ⟨r,cz v hr⟩,<- Q8 h3 ⟨r,cz v hr⟩]
 exact q1t hsb' hh (λ hEq => hl (funext λ ⟨r,hrP⟩ =>
  if hrv:v ⟨r,hrP⟩=0 then (q0m hh (by have hr:=h6 r (mz.mpr ⟨hrP,hrv⟩);rwa [hEq] at hr)).symm else (eL hd ⟨r,hrP⟩ hrv).symm.trans (eL he ⟨r,hrP⟩ hrv))) (h6 q h9)
def zW {v e:P->Q5} (hv:v∈qk P) (he:e∈q9 P v):Q5:=
 q6 (dot3 (q8 (vC hv).choose (vC (fp (ovM hnc (eE he) (vE hv he)).1).1).choose) (qc e (eE he)).rep)
lemma kW {v e:P->ST} (hv:v∈qk P) (he:e∈q9 P v)
 {xv xw:Vec3} (h0:xv≠0) (h5:xw≠0) (h8:q7 P xv=v) (ha:q7 P xw=zC hnc (eE he) (vE hv he)) :
 zW hnc hv he=q6 (dot3 (q8 xv xw) (qc e (eE he)).rep):=by
 have h6:zC hnc (eE he) (vE hv he)∈qk P:=(fp (ovM hnc (eE he) (vE hv he)).1).1;have h1:=(vC hv).choose_spec;have h2:=(vC h6).choose_spec;obtain ⟨c1,h9,h3⟩:=wl hnc hv h0 h1.1 h8 h1.2;obtain ⟨c2,h7,h4⟩:=wl hnc h6 h5 h2.1 ha h2.2;unfold zW;rw [h3,h4,jq,jj,ds,ds,<- XB,z7 (mul_pos h9 h7)]
lemma q18 {v e:P->ST} (hv:v∈qk P) (he:e∈q9 P v):zW hnc hv he≠0:=by
 have heE:=eE he;have hve:=vE hv he;have h5:=(ovM hnc heE hve).1;rcases vC hv with ⟨xv,h3,h2⟩;rcases vC (fp h5).1 with ⟨xw,h4,h1⟩
 rw [kW hnc hv he h3 h4 h2 h1];have h6:q8 xv xw≠0:=λ h0 => by
  obtain ⟨c,hc⟩:=(qq h3).mp h0;rcases Xp (show c≠0 from fun h => h4 (by rw [hc,h,Xz])) with hn | hp
  . exact q17 hnc h5 hve (by rw [<- h1,<- h2,hc,show c•xv = -((-c)•xv) by simp,jz,zB P (neg_pos.mpr hn)])
  . exact (ovM hnc heE hve).2 (by rw [<- h1,<- h2,hc,zB P hp])
 obtain ⟨t,ht⟩:=qb h6 (jU h2 _ (el_z heE (eL he))) (jU h1 _ (el_z heE (fp h5).2));exact mt (z0 _).mp (by rw [ht,dsr];exact X7 (fun h => (qc e heE).rep_ne_zero (by rw [ht,h,Xz])) (dpos h6).ne')
def zl {v e:P->Q5} (hv:v∈qk P) (he:e∈q9 P v):P->Q5:=
 λ q => if q.1=qc e (QG.mp he).1 then zW hnc hv he else e q
def rF {v e:P->ST} (hv:v∈qk P) (he:e∈q9 P v):P->ST:=
 λ q => if q.1=qc e (eE he) then -zW hnc hv he else e q
lemma kQ {v e:P->ST} (hv:v∈qk P) (he:e∈q9 P v):zl hnc hv he∈jc P e:=by
 have heE:=eE he;set p0:=qc e heE;have h0:=em heE;let fc (s:ST):P->ST:=λ q => if q.1=p0 then s else e q
 have h1:jc P e⊆{fc 1,fc (-1)}:=λ f hf => by
  rcases fp hf with ⟨h3,hle⟩
  have h2 (s:ST) (h:f ⟨p0,h0⟩=s):f=fc s:=funext fun ⟨q,hq⟩ => by dsimp [fc];split_ifs with hq0;subst hq0;exact h;exact (hle ⟨q,hq⟩ (enz heE hq hq0)).symm
  simp only [QQ,QS];cases hfp:f ⟨p0,h0⟩;exact (fnz h3 ⟨p0,h0⟩ hfp).elim;exact Qb (h2 _ hfp);exact Qa (h2 _ hfp)
 rw [QC h1 (by rw [Qv (fun h => by have:=Q8 h ⟨p0,h0⟩;simp [fc] at this),kz hnc heE])]
 have hs:=q18 hnc hv he;simp only [QQ,QS]
 cases h:zW hnc hv he;exact (hs h).elim;right;funext q;simp [zl,fc,h,p0];left;funext q;simp [zl,fc,h,p0]
lemma q0w {v e:P->ST} (hv:v∈qk P) (he:e∈q9 P v)
 {w:P->ST} (hw:w=zC hnc (eE he) (vE hv he)) (h4:w∈qk P) (h5:e∈q9 P w):zl hnc h4 h5=rF hnc hv he:=by
 subst hw;rcases vC hv with ⟨xv,h0,h3⟩;rcases vC h4 with ⟨xw,h2,h1⟩
 have hs:zW hnc h4 h5 = -zW hnc hv he:=by
  rw [kW hnc hv he h0 h2 h3 h1,kW hnc h4 h5 h2 h0 h1 (h3.trans (jD hnc (eE he) (vE hv he)).symm),j6,jw,zV]
 funext q;simp [zl,rF,hs]
lemma kh {v f:P->ST} (hv:v∈qk P) (hg:z3 v) (hf:f∈wo P) (hle:zj v f) :
 ((q9 P v).filter (zj · f)).card=2:=by
 obtain ⟨p,q,r,hb,hA,hw,hz⟩:=card_eq_three.mp hg;rcases wv.mp (q01.mp hf).1 with ⟨xf,_,hI⟩;rcases vC hv with ⟨xv,hc,h9⟩
 have hF:=jU h9 p (by rw [hz];simp);have hH:=jU h9 q (by rw [hz];simp);have hB:=jU h9 r (by rw [hz];simp)
 have hG:∀ u1 u2:RP2,u1≠u2->dot3 xv u1.rep=0->dot3 xv u2.rep=0->dot3 (q8 u1.rep u2.rep) xv≠0:=λ u1 u2 hn h1 h2 => by
  have hQ:=RP2.qO hn;obtain ⟨t,ht⟩:=qb hQ (dc xv _▸h1) (dc xv _▸h2);rw [ht,dsr];exact X7 (fun h => hc (by rw [ht,h,Xz])) (dpos hQ).ne'
 set a:=dot3 (q8 q.rep r.rep) xv;set b:=dot3 (q8 r.rep p.rep) xv;set c:=dot3 (q8 p.rep q.rep) xv;have hZ:=hG q r hw hH hB;have hV:=hG r p hA.symm hB hF;have hK:=hG p q hb hF hH;have h6:a•p.rep+b•q.rep+c•r.rep=0:=by
  have hO:dot3 (q8 p.rep q.rep) r.rep=0:=by
   obtain ⟨t,ht⟩:=qb (RP2.qO hb) (dc xv _▸hF) (dc xv _▸hH);have h1:dot3 (t•q8 p.rep q.rep) r.rep=0:=ht▸hB;rw [ds] at h1;exact (X8.mp h1).resolve_left (fun h => hc (by rw [ht,h,Xz]))
  ext i;have:(a•p.rep+b•q.rep+c•r.rep) i=dot3 (q8 p.rep q.rep) r.rep*xv i:=by fin_cases i <;> (dsimp [a,b,c,dot3,q8];ring)
  rw [this,hO,Xy];rfl
 set S:=(q9 P v).filter (zj · f);let fL (e:P->ST):RP2:=if he:e∈qE P then qc e he else p;have hm:∀ u,u∈S.image fL <-> ∃ e∈S,∃ he:e∈qE P,qc e he=u:=λ u => by
  simp only [QH,fL];exact ⟨fun ⟨e,hS,h⟩ => ⟨e,hS,eE (fp hS).1,by rwa [XK (eE (fp hS).1)] at h⟩,fun ⟨e,hS,hE,h⟩ => ⟨e,hS,by rw [XK hE,h]⟩⟩
 have h5:∀ u1 u2 u3:RP2,∀ c1 c2 c3:Q3,q4 v={u1,u2,u3}->u1≠u2->u1≠u3 ->
  c3≠0->c1•u1.rep+c2•u2.rep+c3•u3.rep=0 -> ∀ (h4:u2∈P) (h8:u3∈P),
  (u1∈S.image fL <-> q6 c2*f ⟨u2,h4⟩ = -(q6 c3*f ⟨u3,h8⟩)):=λ u1 u2 u3 c1 c2 c3 hset h12 h13 hc3 hdep h4 h8 => by
  have hU:∀ {e} (heE:e∈qE P),qc e heE=u1->q6 c2*e ⟨u2,h4⟩ = -(q6 c3*e ⟨u3,h8⟩):=λ {e} heE hl => by
   rcases eC heE with ⟨ze,_,hN⟩
   have h0:=Q9 (dot3 ze) hdep;rw [dc ze 0,jP,dar,dar,dsr,dsr,dsr,<- hl,q14 heE hN,Xx,XF] at h0;have h1:=Q9 q6 (show c2*dot3 ze u2.rep = -(c3*dot3 ze u3.rep) by linarith);rw [sr_mul,zV,sr_mul] at h1;rwa [<- Q8 hN ⟨u2,h4⟩,<- Q8 hN ⟨u3,h8⟩]
  rw [hm];constructor
  . rintro ⟨_,hx,heE,hl⟩;rw [<- (fp hx).2 ⟨u2,h4⟩ (enz heE h4 (hl.symm▸h12.symm)),<- (fp hx).2 ⟨u3,h8⟩ (enz heE h8 (hl.symm▸h13.symm))];exact hU heE hl
  . intro hs;obtain ⟨e1,v4⟩:=QB.mp (by rw [zA hnc hv (show u1∈q4 v by rw [hset];simp)];omega)
    rcases fp v4 with ⟨ha,hh,hy⟩
    have h7:∀ {e} (hL:e∈q9 P v) (heE:e∈qE P),qc e heE=u1->e ⟨u2,h4⟩=f ⟨u2,h4⟩ -> ∃ e∈S,∃ he:e∈qE P,qc e he=u1:=λ {e} hL heE hl h2 => by
     have h3:e ⟨u3,h8⟩=f ⟨u3,h8⟩:=q0m (mt (z0 _).mp hc3) (by have hr:=hU heE hl;rw [h2,hs] at hr;exact neg_inj.mp hr.symm)
     refine ⟨e,fm hL λ ⟨u,hu⟩ hne => ?_,heE,hl⟩
     by_cases huv:u∈q4 v
     . rw [hset] at huv;simp at huv;rcases huv with rfl | rfl | rfl;exact (hne (ez heE hl.symm)).elim;exact h2;exact h3
     . have ho:v ⟨u,hu⟩≠0:=λ h0 => huv (mz.mpr ⟨hu,h0⟩);exact (eL hL ⟨u,hu⟩ ho).symm.trans (hle ⟨u,hu⟩ ho)
    by_cases h2:e1 ⟨u2,h4⟩=f ⟨u2,h4⟩;exact h7 ha hh hy h2
    obtain ⟨hJ,_,hD,hY⟩:=zH hnc hv ha;exact h7 hJ hD (hY.trans hy) (by rw [q0v hnc hv ha (by rw [hset];simp) (hy.symm▸h12.symm)];exact (by decide:∀ x y:ST,x≠0->y≠0->x≠y -> -x=y) _ _ (enz hh h4 (hy.symm▸h12.symm)) (fnz hf ⟨u2,h4⟩) h2)
 have hq:p∈P:=cz v (by rw [hz];simp);have hp:q∈P:=cz v (by rw [hz];simp);have hd:r∈P:=cz v (by rw [hz];simp)
 rw [<- Qm (f:=fL) (fun e1 h1 e2 h2 hEq => by rcases fp (QW.mp h1) with ⟨hR,v3⟩;rcases fp (QW.mp h2) with ⟨hT,hW⟩;dsimp [fL] at hEq;rw [XK (eE hR),XK (eE hT)] at hEq;exact q0x (fm (eE hR) v3) (fm (eE hT) hW) hEq),
  show (S.image fL).card = ∑ u∈({p,q,r}:Q7 RP2),if u∈S.image fL then 1 else 0 by rw [<- Qy,filter_mem_eq_inter,inter_eq_right.mpr (fun u hu => by rcases (hm u).mp hu with ⟨_,hx,heE,rfl⟩;rw [<- hz];exact el_z heE (eL (fp hx).1))],
  sum_insert (by simp [hb,hA]),sum_pair hw]
 simp only [h5 p q r a b c hz hb hA hK h6 hp hd,
  h5 q p r b a c (hz.trans (by ext;simp;tauto)) hb.symm hw hK (by rw [XC (b•q.rep)];exact h6) hq hd,
  h5 r p q c a b (hz.trans (by ext;simp;tauto)) hA.symm hw.symm hV (by rw [XD,XC (c•r.rep)];exact h6) hq hp]
 have hsum:a*dot3 xf p.rep+b*dot3 xf q.rep+c*dot3 xf r.rep=0:=by have h0:=Q9 (dot3 xf) h6;rwa [dc xf 0,jP,dar,dar,dsr,dsr,dsr] at h0
 have ht:∀ (c':Q3) (u:RP2) (hu:u∈P),q6 c'*f ⟨u,hu⟩=q6 (c'*dot3 xf u.rep):=fun c' u hu => by rw [sr_mul,<- Q8 hI ⟨u,hu⟩];rfl
 exact q1k (X7 (mt (z0 _).mp hZ) (fnz hf ⟨p,hq⟩)) (X7 (mt (z0 _).mp hV) (fnz hf ⟨q,hp⟩)) (X7 (mt (z0 _).mp hK) (fnz hf ⟨r,hd⟩))
  (fun ⟨h1,h2,h3⟩ => by linarith [(s1 _).mp (ht a p hq▸h1),(s1 _).mp (ht b q hp▸h2),(s1 _).mp (ht c r hd▸h3)])
  (fun ⟨h1,h2,h3⟩ => by linarith [(sn _).mp (ht a p hq▸h1),(sn _).mp (ht b q hp▸h2),(sn _).mp (ht c r hd▸h3)])
def w7 {v e:P->Q5} (hv:v∈qk P) (h0:z3 v) (he:e∈q9 P v):P->Q5:=
 (card_eq_one.mp (by have hf:=kQ hnc hv he;rw [Qt (fm he (fp hf).2),kh hnc hv h0 (fp hf).1 (kf (eL he) (fp hf).2)] :
  (((q9 P v).filter (λ e' => zj e' (zl hnc hv he))).erase e).card=1)).choose
lemma q1n {v e:P->ST} (hv:v∈qk P) (hg:z3 v) (he:e∈q9 P v) :
 ((q9 P v).filter (zj · (zl hnc hv he))).erase e={w7 hnc hv hg he}:=
 (card_eq_one.mp (by have hf:=kQ hnc hv he;rw [Qt (fm he (fp hf).2),kh hnc hv hg (fp hf).1 (kf (eL he) (fp hf).2)])).choose_spec
lemma zZ {v e:P->Q5} (hv:v∈qk P) (h0:z3 v) (he:e∈q9 P v) :
 let e':=w7 hnc hv h0 he;e'∈q9 P v/\e'≠e/\zj e' (zl hnc hv he):=by
 rcases QO.mp (q1n hnc hv h0 he▸QT _) with ⟨h1,hf⟩;rcases fp hf with ⟨hve,hle⟩;exact ⟨hve,h1,hle⟩
abbrev rS {v e:P->ST}:=@zZ P hnc v e
lemma q1g {v e e':P->ST} (hv:v∈qk P) (hg:z3 v) (he:e∈q9 P v) (h0:e'∈q9 P v) (h1:e'≠e) (hle:zj e' (zl hnc hv he)) :
 e'=w7 hnc hv hg he:=QS.mp (q1n hnc hv hg he▸QO.mpr ⟨h1,fm h0 hle⟩)
lemma q00 {v e:P->ST} (hv:v∈qk P) (hg:z3 v) (he:e∈q9 P v) :
 rF hnc hv (rS hnc hv hg he).1=zl hnc hv he:=by
 set e':=w7 hnc hv hg he;obtain ⟨h8,hw,h5⟩:=rS hnc hv hg he;set f:=zl hnc hv he;have hh:=kQ hnc hv he;have heE:=eE he;have h0:=eE h8;set p:=qc e heE;set q:=qc e' h0;have ho:p≠q:=λ hl => hw (q0x (fm h0 h5) (fm heE (fp hh).2) hl.symm)
 have hve:=vE hv he;have hve':=vE hv h8;have hq:=(ovM hnc heE hve).1;have ha:=(ovM hnc h0 hve').1;rcases vC hv with ⟨xv,h9,h3⟩;rcases vC (fp hq).1 with ⟨xw,hf,h6⟩;rcases vC (fp ha).1 with ⟨xw',hc,h2⟩
 have hr:=jU h3 p (el_z heE (eL he));have ht:=jU h3 q (el_z h0 (eL h8));obtain ⟨l,hl⟩:=q0d p.rep_ne_zero hr (jU h6 p (el_z heE (fp hq).2));obtain ⟨m,hm⟩:=q0d q.rep_ne_zero ht (jU h2 q (el_z h0 (fp ha).2));have hy:l*dot3 xw' p.rep = -(m*dot3 xw q.rep):=by
  have h1:dot3 (q8 xv xw) xw' = -dot3 (q8 xv xw') xw:=by dsimp [dot3,q8];ring
  rw [hl,hm,ds,ds,dc p.rep,dc q.rep] at h1;linarith
 have hp:f ⟨p,em heE⟩=zW hnc hv he:=by simp [f,zl,p]
 have hA:q6 l=f ⟨p,em heE⟩:=by rw [hp,kW hnc hv he h9 hf h3 h6,hl,ds,XA,z7 (dpos p.rep_ne_zero)]
 have hB:q6 m=zW hnc hv h8:=by rw [kW hnc hv h8 h9 hc h3 h2,hm,ds,XA,z7 (dpos q.rep_ne_zero)]
 have hb {e1:P->ST} {x1:Vec3} (h7:e1∈qE P) (hd:v∈qx P e1) (hz:zj e1 f)
  (hD:q7 P x1=zC hnc h7 hd) {u:RP2} (hu:u∈P) (hE:dot3 xv u.rep=0) (hn:u≠qc e1 h7) :
  q6 (dot3 x1 u.rep)=f ⟨u,hu⟩:=by
  have h1:=Q8 (q1s hnc h7 hd (ovM hnc h7 hd).1 (ovM hnc h7 hd).2.symm h3 hD) ⟨u,hu⟩;dsimp [q7] at h1;rw [da,hE,XF] at h1;rw [h1,q0h h7 hz ⟨u,hu⟩,if_neg hn]
 have h4:=Q9 q6 hy;rw [sr_mul,zV,sr_mul,hA,hb h0 hve' h5 h2 (em heE) hr ho,hB,hb heE hve (fp hh).2 h6 (em h0) ht ho.symm] at h4;have hs:=q10 (hp.symm▸q18 hnc hv he) (q18 hnc hv h8) (fnz (fp hh).1 ⟨q,em h0⟩) h4;funext x;dsimp [rF];split_ifs with hx;exact (Qd hx:x=⟨q,em h0⟩).symm▸hs;exact h5 x (enz h0 x.2 hx)
lemma jn {v e₁ e₂:P->Q5} (hv:v∈qk P) (h0:z3 v) (h1:e₁∈q9 P v) (h2:e₂∈q9 P v)
 (h3:w7 hnc hv h0 h1=w7 hnc hv h0 h2):e₁=e₂:=
 by_contra λ hne => (rS hnc hv h0 h2).2.1 (h3▸(q1g hnc hv h0 h1 h2 (Qc hne)
  ((by rw [<- q00 hnc hv h0 h1,<- q00 hnc hv h0 h2];congr 1:zl hnc hv h1=zl hnc hv h2)▸(fp (kQ hnc hv h2)).2)).symm)
def zz {v:P->Q5} (hv:v∈qk P) (h0:z3 v) :
 ℕ->{e:P->Q5 // e∈q9 P v}->{e:P->Q5 // e∈q9 P v}
 | 0,e => e
 | k+1,e => let prev:=zz hv h0 k e;⟨w7 hnc hv h0 prev.2,(zZ hnc hv h0 prev.2).1⟩
lemma q16 {v:P->ST} (hv:v∈qk P) (hg:z3 v) (a b:ℕ) (e:{e // e∈q9 P v}) :
 zz hnc hv hg (a+b) e=zz hnc hv hg a (zz hnc hv hg b e):=by
 induction a with | zero => simp [zz] | succ n ih => rw [Nat.succ_add];exact Qd (by dsimp [zz];congr 1;exact Q9 Subtype.val ih)
lemma zi {v e:P->Q5} (hv:v∈qk P) (h0:z3 v) (he:e∈q9 P v) :
 (zz hnc hv h0 3 ⟨e,he⟩).1=wJ hnc hv he:=by
 let R:=zz hnc hv h0;let el (x:{e // e∈q9 P v}):=qc x.1 (eE x.2);let lf (x:{e // e∈q9 P v}):=zl hnc hv x.2;have hc:∀ x,zj x.1 (lf x):=λ x => (fp (kQ hnc hv x.2)).2
 have ha:∀ x,zj (R 1 x).1 (lf x):=λ x => (rS hnc hv h0 x.2).2.2
 have hg:∀ x,el (R 1 x)≠el x:=λ x hl => (rS hnc hv h0 x.2).2.1 (q0x (fm (eE (R 1 x).2) (ha x)) (fm (eE x.2) (hc x)) hl)
 have hb:∀ x,el x∈q4 v:=λ x => el_z (eE x.2) (eL x.2)
 have h4:∀ x {r:P},r.1≠el x->x.1 r≠0:=λ x _ h => enz _ _ h
 have hw:∀ x,el (R 2 x)≠el x:=λ x hl => by
  have h9:=hg x;have hD:(R 2 x).1≠x.1:=λ heq => by
   have hB:lf (R 1 x)=rF hnc hv x.2:=by dsimp [lf];rw [<- q00 hnc hv h0 (R 1 x).2];change rF hnc hv (R 2 x).2=_;congr 1
   have h1:(R 1 x).1 ⟨el x,em _⟩=zW hnc hv x.2:=by have:=q0h (eE (R 1 x).2) (ha x) ⟨el x,em _⟩;rw [if_neg h9.symm] at this;simpa [lf,zl,el] using this
   have h2:(R 1 x).1 ⟨el x,em _⟩ = -zW hnc hv x.2:=by have:=q0h (eE (R 1 x).2) (hc (R 1 x)) ⟨el x,em _⟩;rw [if_neg h9.symm,hB] at this;simpa [rF,el] using this
   exact kE (q18 hnc hv x.2) (h2.symm.trans h1)
  have ht:({el x,el (R 1 x)}:Q7 RP2)⊆q4 v:=fun u hu => by simp at hu;rcases hu with rfl | rfl;exact hb x;exact hb (R 1 x)
  obtain ⟨r,hr⟩:=QB.mp (by rw [card_sdiff_of_subset ht,h0,Qv h9.symm];omega:0 < (q4 v \ {el x,el (R 1 x)}).card)
  rcases QM.mp hr with ⟨hA,hy⟩;have hh:r≠el x:=fun h => hy (by simp [h]);have hx:r≠el (R 1 x):=fun h => hy (by simp [h])
  let rp:P:=⟨r,cz v hA⟩;have hd:(R 2 x).1 rp=x.1 rp:=(ha (R 1 x) rp (h4 (R 2 x) (hl.symm▸hh))).trans ((hc (R 1 x) rp (h4 (R 1 x) hx)).symm.trans ((ha x rp (h4 (R 1 x) hx)).trans (hc x rp (h4 x hh)).symm));have ho:(R 2 x).1 rp = -x.1 rp:=by rw [zI hnc hv x.2 (R 2 x).2 hD hl];exact q0v hnc hv x.2 hA hh
  exact kE (h4 x hh) (ho.symm.trans hd)
 set e0:{x // x∈q9 P v}:=⟨e,he⟩;set e1:=R 1 e0;set e2:=R 2 e0;set e3:=R 3 e0;have h7:el e1≠el e0:=hg e0;have h6:el e2≠el e1:=hg e1;have hp:el e3≠el e2:=hg e2;have hq:el e2≠el e0:=hw e0;have hf:el e3≠el e1:=hw e1;have hz:q4 v={el e0,el e1,el e2}:=(QC (fun u hu => by simp at hu;rcases hu with rfl | rfl | rfl;exact hb e0;exact hb e1;exact hb e2) (by rw [Qs (by simp [h7.symm,hq.symm]),Qv h6.symm,h0])).symm
 have hn:el e3=el e0:=by have hm:=hb e3;rw [hz] at hm;simp at hm;rcases hm with h | h | h;exact h;exact (hf h).elim;exact (hp h).elim
 have h8:e3.1≠e0.1:=λ heq => by
  let p1:P:=⟨el e1,em (eE e1.2)⟩;have h2:lf e0 p1 = -zW hnc hv e1.2:=by rw [show lf e0=rF hnc hv e1.2 from (q00 hnc hv h0 e0.2).symm];simp [rF,el,p1]
  have h3:lf e1 p1=zW hnc hv e1.2:=by simp [lf,zl,el,p1]
  have h5:e3.1 p1 = -e0.1 p1:=by
   change (R 1 e2).1 _=_;rw [ha e2 p1 (h4 e3 hf.symm),<- hc e2 p1 (h4 e2 h6.symm),show e2.1=(R 1 e1).1 from rfl,ha e1 p1 (h4 e2 h6.symm),h3,hc e0 p1 (h4 e0 h7),h2,XJ]
  exact kE (h4 e0 h7) (by rw [<- h5,heq])
 exact zI hnc hv he e3.2 h8 hn
lemma kO {v:P->Q5} (hv:v∈qk P) (h0:z3 v) (e:{e:P->Q5 // e∈q9 P v}) :
 zz hnc hv h0 6 e=e:=by
 ext1;rw [q16 hnc hv h0 3 3 e,zi]
 rw [show zz hnc hv h0 3 e=⟨wJ hnc hv e.2,(zH hnc hv e.2).1⟩ from Qd (zi hnc hv h0 e.2)];exact jX hnc hv e.2
lemma wA {v:P->Q5} (hv:v∈qk P) (h0:z3 v) (e₀ e:{e:P->Q5 // e∈q9 P v}) :
 ∃ k < 6,zz hnc hv h0 k e₀=e:=by
 let R:=zz hnc hv h0;have h3:∀ a b x,R (a+b) x=R a (R b x):=q16 hnc hv h0;have h5:∀ k,Function.Injective (R k):=λ k => by
  induction k with | zero => exact λ _ _ h => h | succ n ih => intro a b h;exact ih (Qd (jn hnc hv h0 (R n a).2 (R n b).2 (Q9 Subtype.val h)))
 have h1:(R 1 e₀).1≠e₀.1:=(rS hnc hv h0 e₀.2).2.1;have h2:R 2 e₀≠e₀:=λ heq => by
  have h9:=Q9 Subtype.val (show R 3 e₀=R 1 e₀ by rw [show (3:ℕ)=1+2 by rfl,h3,heq])
  rw [zi] at h9;rcases (zH hnc hv e₀.2).2.2 with ⟨_,ha⟩
  exact h1 (q0x (fm (eE (R 1 e₀).2) (rS hnc hv h0 e₀.2).2.2) (fm (eE e₀.2) (fp (kQ hnc hv e₀.2)).2)
   ((show qc (R 1 e₀).1 _=qc (wJ hnc hv e₀.2) _ by congr 1;exact h9.symm).trans ha))
 have h7:∀ k,0 < k->k < 6->R k e₀≠e₀:=λ k hk1 hk6 heq => by
  have h6:R 6 e₀=e₀:=kO hnc hv h0 e₀;interval_cases k
  . exact h1 (Q9 Subtype.val heq)
  . exact h2 heq
  . exact (zH hnc hv e₀.2).2.1 (by rw [<- zi hnc hv h0 e₀.2];exact Q9 Subtype.val heq)
  . rw [show (6:ℕ)=2+4 by rfl,h3,heq] at h6;exact h2 h6
  . rw [show (6:ℕ)=1+5 by rfl,h3,heq] at h6;exact h1 (Q9 Subtype.val h6)
 let f:Fin 6->(P->ST):=λ k => (R k.1 e₀).1
 have h4:Function.Injective f:=λ a b hab => by_contra λ hne => by
  rcases Xp (Fin.val_ne_of_ne hne) with hc | hb
  . exact h7 (b.1 - a.1) (by omega) (by omega) (h5 a.1 (by rw [<- h3,Nat.add_sub_cancel' hc.le];exact (Qd hab).symm))
  . exact h7 (a.1 - b.1) (by omega) (by omega) (h5 b.1 (by rw [<- h3,Nat.add_sub_cancel' hb.le];exact Qd hab))
 have h8:univ.image f=q9 P v:=QC (fun _ hx => by rcases QH.mp hx with ⟨k,_,rfl⟩;exact (R k.1 e₀).2)
  (by rw [Ql _ h4,card_fin,qS hnc hv,h0])
 have hm:e.1∈univ.image f:=h8.symm▸e.2;rcases QH.mp hm with ⟨k,_,hk⟩;exact ⟨k.1,k.2,Qd hk⟩
lemma jm {v e:P->Q5} (hv:v∈qk P) (he:e∈q9 P v) (h6:e∈js P)
 (h5:z3 v:=(QG.mp h6).2.1 v (QG.mpr ⟨hv,(QG.mp he).2⟩))
 (hc:w7 hnc hv h5 he∈js P) :
 let heE:=(QG.mp he).1;let hve:v∈qx P e:=QG.mpr ⟨hv,(QG.mp he).2⟩;let w:=zC hnc heE hve;let e1:=w7 hnc hv h5 he;let hz:=(zZ hnc hv h5 he).1;let h4:=(QG.mp hz).1;let h9:v∈qx P e1:=QG.mpr ⟨hv,(QG.mp hz).2⟩;let u:=zC hnc h4 h9;have hm:w∈qk P:=(QG.mp (qj hnc heE hve).1).1;have hb:u∈qk P:=(QG.mp (qj hnc h4 h9).1).1;have h3:z3 w:=(QG.mp h6).2.1 w (qj hnc heE hve).1;have h0:z3 u:=(QG.mp hc).2.1 u (qj hnc h4 h9).1;have _hwe:e∈q9 P w:=QG.mpr ⟨heE,(QG.mp (qj hnc heE hve).1).2⟩;have h7:e1∈q9 P u:=QG.mpr ⟨h4,(QG.mp (qj hnc h4 h9).1).2⟩;let e2:=w7 hnc hb h0 h7
 e2∈qQ P (zl hnc hv he)/\(∃ h8:e2∈q9 P w,w7 hnc hm h3 h8=e) /\
 zC hnc (QG.mp (zZ hnc hb h0 h7).1).1 (QG.mpr ⟨hb,(QG.mp (zZ hnc hb h0 h7).1).2⟩)=w:=by
 intro heE hve w e1 hz h4 h9 u hm hb h3 h0 hB h7 e2;set f:=zl hnc hv he;have hq:=kQ hnc hv he;have hA:=ovM hnc heE hve;have hF:=ovM hnc h4 h9;have hH:zl hnc hb h7=f:=by rw [q0w hnc hv hz rfl hb h7,q00 hnc hv h5 he]
 have hI:e∈qQ P f:=fm heE (fp hq).2;have hu:e1∈qQ P f:=fm h4 (rS hnc hv h5 he).2.2;have hd:=rS hnc hb h0 h7;have hn:=eE hd.1;have hp:=vE hb hd.1;have hw:e2∈qQ P f:=fm hn (hH▸hd.2.2);have hg:e1≠e:=(rS hnc hv h5 he).2.1;have ha:∀ x,x∈qx P e->x∈qx P e1->x=v:=λ x h1 h2 =>
  q15 hnc h1 hve (λ hl => hg (q0x hu hI hl.symm)) (el_z heE (fp h1).2) (el_z h4 (fp h2).2) (el_z heE (eL he)) (el_z h4 (eL hz))
 have hf:e2≠e:=λ hEq => hF.2 (ha u (hEq▸hp) hF.1)
 have hG:qQ P f={e,e1,e2}:=(QC (fun x hx => by simp at hx;rcases hx with rfl | rfl | rfl;exact hI;exact hu;exact hw)
  (by rw [Qs (by simp [hg.symm,hf.symm]),Qv hd.2.1.symm,(fp h6).2.2 f hq])).symm
 obtain ⟨ew,hJ⟩:=QB.mp (by rw [Qt (fm hB (fp hq).2),kh hnc hm h3 (fp hq).1 (kf (eL hB) (fp hq).2)];omega:0 < (((q9 P w).filter (zj · f)).erase e).card)
 rcases QO.mp hJ with ⟨hy,hE⟩;rcases fp hE with ⟨ho,hD⟩
 have hh:ew∈qQ P f:=fm (eE ho) hD;rw [hG,QQ,QQ,QS] at hh
 have h8:e2∈q9 P w:=((hh.resolve_left hy).resolve_left λ h => hA.2 (ha w hA.1 (h▸vE hm ho)))▸ho
 have ht:zC hnc hn hp=w:=(zK hnc hn hp (vE hm h8) (λ h => hA.2 (ha w hA.1 (h.symm▸hF.1)))).symm
 have hr:zl hnc hm h8=f:=by rw [q0w hnc hb hd.1 ht.symm hm h8,q00 hnc hb h0 h7,hH]
 exact ⟨hw,⟨h8,(q1g hnc hm h3 h8 hB hf.symm (hr.symm▸(fp hq).2)).symm⟩,ht⟩
end
end G2b
export G2b (zC qj zK jD wJ zH zI jX w7 zZ jn zz zi kO wA jm zW zl)
end E_
end
section
open scoped BigOperators Classical
namespace E_
open Finset RP2
lemma fL {α} {s:Q7 α} {p:α->Prop} [DecidablePred p] {a} (h:a∈s.filter p):a∈s:=(QG.mp h).1
lemma fR {α} {s:Q7 α} {p:α->Prop} [DecidablePred p] {a} (h:a∈s.filter p):p a:=(QG.mp h).2
lemma fI {α} {s:Q7 α} {p:α->Prop} [DecidablePred p] {a} (a1:a∈s) (a2:p a):a∈s.filter p:=QG.mpr ⟨a1,a2⟩
abbrev ST:=Q5
noncomputable section
abbrev GV {P:Q7 RP2}:=@z3 P
abbrev GE:=js
abbrev VE:=q9
abbrev EV:=qx
end
structure Dart (P:Finset RP2) where
 v:P->Q5
 e:P->Q5
 hv:v∈qk P
 he:e∈q9 P v
abbrev D:=Dart
section Darts
variable {P:Q7 RP2}
lemma Dart.ext_iff {d₁ d₂:Dart P}:d₁=d₂↔d₁.v=d₂.v/\d₁.e=d₂.e:=by cases d₁;cases d₂;simp
lemma Dart.heE (d:Dart P):d.e∈qE P:=fL d.he
lemma Dart.hle (d:Dart P):zj d.v d.e:=fR d.he
lemma Dart.hve (d:Dart P):d.v∈qx P d.e:=fI d.hv d.hle
noncomputable section
def Dart.line (d:Dart P):RP2:=qc d.e d.heE
lemma dExt {d1 d2:D P} (a:d1.v=d2.v) (b:d1.e=d2.e):d1=d2:=Dart.ext_iff.mpr ⟨a,b⟩
lemma e0 {e} (he:e∈qE P):qc e he∈q4 e:=by rw [qL he];exact QT _
def rv (h:q5 P) (d:D P):D P:=
 let q:=qj h d.heE d.hve;⟨zC h d.heE d.hve,d.e,fL q.1,fI d.heE (QG.mp q.1).2⟩
def op (h:q5 P) (d:D P):D P:=⟨d.v,wJ h d.hv d.he,d.hv,(zH h d.hv d.he).1⟩
def nx (h:q5 P) (d:D P):D P:=op h (rv h d)
def Dart.straight (h0:RP2.q5 P):ℕ->Dart P->Dart P | 0,d=>d | k+1,d=>nx h0 (d.straight h0 k)
lemma Dart.straight_add (h0:RP2.q5 P) (a b:ℕ) (d:Dart P) :
 d.straight h0 (a+b)=(d.straight h0 b).straight h0 a:=by induction a with | zero=>simp [Dart.straight] | succ _ ih=>rw [Nat.succ_add];dsimp [Dart.straight];rw [ih]
def Dart.rot (h0:RP2.q5 P) (d:Dart P):Dart P:=
 if g:GV d.v then ⟨d.v,w7 h0 d.hv g d.he,d.hv,(zZ h0 d.hv g d.he).1⟩ else d
def rk (h:q5 P):ℕ->D P->D P | 0,d=>d | k+1,d=>(rk h k d).rot h
section
variable {h:q5 P}
lemma kF (d:D P):rv h (rv h d)=d:=dExt (jD h d.heE d.hve) rfl
lemma q0b (d:D P):op h (op h d)=d:=dExt rfl (jX h d.hv d.he)
lemma jK (d:D P):(op h d).line=d.line:=(zH h d.hv d.he).2.2.choose_spec
lemma q0n (h:q5 P) (d:D P):(nx h d).line=d.line:=jK (rv h d)
lemma q1e (k:ℕ) (d:D P):d.straight h (k+1)=(nx h d).straight h k:=by rw [Dart.straight_add];rfl
lemma q0p (h:q5 P) (d:D P):∀ b k,k<=b->(op h ((op h d).straight h b)).straight h (b - k)=op h ((op h d).straight h k):=by
 intro b;induction b with
 | zero=>intro k hk;obtain rfl:k=0:=(by omega);rfl
 | succ n ih =>
  intro k hk;by_cases e:k=n+1;. subst e;simp [Dart.straight]
  rw [show n+1 - k=(n - k)+1 by omega,q1e,show nx h (op h ((op h d).straight h (n+1)))=op h ((op h d).straight h n) by dsimp [Dart.straight,nx];rw [q0b,kF]]
  exact ih k (by omega)
lemma q1f (d:D P) (b a:ℕ):(op h ((op h d).straight h b)).straight h (b+a)=d.straight h a:=by
 rw [Nat.add_comm,Dart.straight_add];have q:=q0p h d b 0 (Nat.zero_le b);simp only [Nat.sub_zero,Dart.straight,q0b] at q;rw [q]
lemma q0z (k:ℕ) (d:D P):(op h (d.straight h k)).straight h k=op h d:=by simpa [Dart.straight,q0b] using q0p h (op h d) k 0 (Nat.zero_le k)
lemma rV (d:D P):(d.rot h).v=d.v:=by unfold Dart.rot;split_ifs <;> rfl
lemma rEq {d:D P} (g:GV d.v):d.rot h=⟨d.v,w7 h d.hv g d.he,d.hv,(zZ h d.hv g d.he).1⟩:=XK g
lemma rKv (k:ℕ) (d:D P):(rk h k d).v=d.v:=by induction k with | zero=>rfl | succ _ ih=>dsimp [rk];rw [rV,ih]
lemma rKa (a b:ℕ) (d:D P):rk h (a+b) d=rk h a (rk h b d):=by induction a with | zero=>simp [rk] | succ _ ih=>rw [Nat.succ_add];dsimp [rk];rw [ih]
lemma rKi {d:D P} (g:GV d.v) (k:ℕ):(rk h k d).e=(zz h d.hv g k ⟨d.e,d.he⟩).1:=by
 induction k with
 | zero=>rfl
 | succ n ih =>
  dsimp [rk,zz];rw [rEq (rKv n d▸g)];dsimp only;have c:∀ {v1 v2 e1 e2:P->ST} (a:v1∈qk P) (b:v2∈qk P) (g1:GV v1) (g2:GV v2) (c1:e1∈VE P v1) (c2:e2∈VE P v2),v1=v2->e1=e2->w7 h a g1 c1=w7 h b g2 c2:=by rintro _ _ _ _ _ _ _ _ _ _ rfl rfl;rfl
  exact c _ _ _ _ _ _ (rKv n d) ih
lemma rK3 {d:D P} (g:GV d.v):rk h 3 d=op h d:=dExt (rKv 3 d) ((rKi g 3).trans (zi h d.hv g d.he))
lemma rK6 {d:D P} (g:GV d.v):rk h 6 d=d:=dExt (rKv 6 d) ((rKi g 6).trans (Q9 Subtype.val (kO h d.hv g ⟨d.e,d.he⟩)))
lemma rInj {d1 d2:D P} (g:GV d1.v) (q:d1.rot h=d2.rot h):d1=d2:=by
 have hv:d1.v=d2.v:=by rw [<- rV (h:=h) d1,<- rV (h:=h) d2,q]
 rw [rEq g,rEq (hv▸g),Dart.ext_iff] at q;rcases d1 with ⟨v1,e1,h1,h2⟩;rcases d2 with ⟨v2,e2,hv2,h0⟩
 dsimp only at hv q;subst hv;exact dExt rfl (jn h h1 g h2 h0 q.2)
lemma rKm {d:D P} (g:GV d.v) (k:ℕ):rk h (k+6) d=rk h k d:=by rw [rKa,rK6 g]
lemma exR (h:q5 P) {d d':D P} (g:GV d.v) (hv:d'.v=d.v):∃ k < 6,rk h k d=d':=by
 obtain ⟨k,hk,q⟩:=wA h d.hv g ⟨d.e,d.he⟩ ⟨d'.e,hv▸d'.he⟩;exact ⟨k,hk,dExt ((rKv k d).trans hv.symm) ((rKi g k).trans (Q9 Subtype.val q))⟩
lemma rvG (h:q5 P) {d:D P} (g:d.e∈GE P):GV (rv h d).v:=(fR g).1 _ (qj h d.heE d.hve).1
lemma triC (d:D P) (hd:d.e∈GE P) (h2:(d.rot h).e∈GE P) :
 let d2:=(rv h (d.rot h)).rot h;(rv h d2).v=(rv h d).v/\(rv h d2).rot h=rv h d:=by
 have g:GV d.v:=(fR hd).1 d.v d.hve;have h0:d.rot h=⟨d.v,w7 h d.hv g d.he,d.hv,(zZ h d.hv g d.he).1⟩:=rEq g;have hd1':w7 h d.hv g d.he∈GE P:=by rw [h0] at h2;exact h2
 have h6:=jm h d.hv d.he hd g hd1';dsimp only at h6;rcases h6 with ⟨_,⟨_,h4⟩,h3⟩
 have hc:∀ {v1 v2 e1 e2:P->ST} (a:v1∈qk P) (b:v2∈qk P) (g1:GV v1) (g2:GV v2) (c1:e1∈VE P v1) (c2:e2∈VE P v2),v1=v2->e1=e2->w7 h a g1 c1=w7 h b g2 c2:=by rintro _ _ _ _ _ _ _ _ _ _ rfl rfl;rfl
 have ho:∀ {e1 e2 v1 v2:P->ST} (a:e1∈qE P) (b:e2∈qE P) (c1:v1∈EV P e1) (c2:v2∈EV P e2),e1=e2->v1=v2->zC h a c1=zC h b c2:=by rintro _ _ _ _ _ _ _ _ rfl rfl;rfl
 set d1:=d.rot h;set d2:=(rv h d1).rot h;have h5:d2.e=w7 h (rv h d1).hv (rvG h h2) (rv h d1).he:=by dsimp [d2];rw [rEq (rvG h h2)]
 have h1:(rv h d2).v=(rv h d).v:=by
  dsimp [rv];rw [<- h3];apply ho
  . rw [h5];apply hc
    . dsimp [rv];apply ho;exact Q9 Dart.e h0;exact rV d
    . exact Q9 Dart.e h0
  . dsimp [d2];rw [rV];dsimp [rv];apply ho;exact Q9 Dart.e h0;exact rV d
 refine ⟨h1,?_⟩;rw [rEq (h1.symm▸rvG h hd)];refine dExt h1 ?_;dsimp only;refine Eq.trans ?_ h4;apply hc;exact h1;dsimp [rv];rw [h5];apply hc
 . dsimp [rv];apply ho;exact Q9 Dart.e h0;exact rV d
 . exact Q9 Dart.e h0
lemma triR (d:D P) (hd:d.e∈GE P) (h0:(rk h 5 d).e∈GE P) :
 let dc:=(rv h d).rot h;(rv h dc).v=(rv h (rk h 5 d)).v/\(rv h dc).rot h=rv h (rk h 5 d):=by
 have q:(rk h 5 d).rot h=d:=rK6 ((fR hd).1 d.v d.hve);simpa [q] using triC (rk h 5 d) h0 (by rwa [q])
end
lemma Dart.straight_line (h0:RP2.q5 P) (k:ℕ) (d:Dart P):(d.straight h0 k).line=d.line:=by
 induction k with | zero=>rfl | succ _ ih=>dsimp [Dart.straight];rw [q0n h0,ih]
lemma sL (h:q5 P) (k:ℕ) (d:D P):(d.straight h k).line=d.line:=Dart.straight_line h k d
end
end Darts
inductive GoodWalk (P:Finset RP2):ℕ->(P->SignType)->(P->SignType)->Prop
 | zero {v:P->Q5}:v∈qk P->GoodWalk P 0 v v
 | step {k:ℕ} {u v w e:P->Q5} :
  GoodWalk P k u v->e∈js P->v∈qx P e->w∈qx P e->GoodWalk P (k+1) u w
section Walks
variable {P:Q7 RP2}
lemma GoodWalk.trans {a b:ℕ} {u v w:P->Q5} (h1:GoodWalk P a u v) (h2:GoodWalk P b v w):GoodWalk P (a+b) u w:=by
 induction h2 with | zero _=>simpa using h1 | step _ he hv hw ih=>exact GoodWalk.step (ih h1) he hv hw
lemma GoodWalk.symm {k:ℕ} {u v:P->Q5} (h:GoodWalk P k u v):GoodWalk P k v u:=by
 induction h with
 | zero hv=>exact GoodWalk.zero hv
 | step _ he hv hw ih=>simpa [Nat.add_comm] using (GoodWalk.step (GoodWalk.zero (fL hw)) he hw hv).trans ih
def w8 (P:Q7 RP2) (R:ℕ) (u:P->Q5):Prop:=
 u∈qk P /\ ∀ k < R,∀ w,GoodWalk P k u w->∀ e∈q9 P w,e∈js P
def kw (P:Q7 RP2) (R:ℕ) (e:P->Q5):Prop:=
 e∈js P /\ ∀ u∈qx P e,w8 P R u
def wQ (P:Q7 RP2) (R:ℕ):Q7 (P->Q5):=(qE P).filter λ e=>¬ kw P R e
abbrev GC (P:Q7 RP2):=w8 P
lemma gwR {k:ℕ} {u v:P->ST} (h:GoodWalk P k u v):v∈qk P:=by induction h with | zero hv=>exact hv | step _ _ _ hw _=>exact fL hw
lemma rgM {R1 R2:ℕ} {u} (h:GC P R2 u) (l:R1<=R2:=by omega):GC P R1 u:=⟨h.1,fun k hk=>h.2 k (lt_of_lt_of_le hk l)⟩
lemma rgS {R a:ℕ} {u z} (h:GC P R u) (w:GoodWalk P a u z):GC P (R - a) z:=⟨gwR w,fun k hk x y=>h.2 (a+k) (by omega) x (w.trans y)⟩
lemma rgE {R:ℕ} {u} (h:GC P R u) {e} (he:e∈VE P u) (r:0 < R:=by omega):e∈GE P:=h.2 0 r u (GoodWalk.zero h.1) e he
lemma rgV (h:q5 P) {R:ℕ} {u} (c:GC P R u) (r:0 < R:=by omega):GV u:=by
 obtain ⟨e,he⟩:=QB.mp (by rw [qS h c.1];have:=(wK.mp c.1).2;omega:0 < (VE P u).card)
 exact (fR (rgE c he)).1 u (fI c.1 (fR he))
lemma gwD (h:q5 P) {d:D P} (g:d.e∈GE P):GoodWalk P 1 d.v (rv h d).v:=
 GoodWalk.step (GoodWalk.zero d.hv) g d.hve (qj h d.heE d.hve).1
lemma GoodWalk.straight (h0:RP2.q5 P) {R:ℕ} {d:Dart P} (hc:w8 P R d.v) :
 ∀ k ≤ R,GoodWalk P k d.v (d.straight h0 k).v:=λ k hk=>by
 induction k with | zero=>exact GoodWalk.zero hc.1 | succ n ih=>exact (ih (by omega)).trans (gwD h0 (hc.2 n (by omega) _ (ih (by omega)) _ (d.straight h0 n).he))
noncomputable section
def up (h:q5 P) (d:D P):D P:=rk h 2 (rv h (d.rot h))
def dn (h:q5 P) (d:D P):D P:=rk h 4 (rv h (rk h 5 d))
section
variable {h:q5 P}
lemma gwS (h:q5 P) {R:ℕ} {d:D P} (hc:GC P R d.v) (k:ℕ) (hk:k<=R:=by omega):GoodWalk P k d.v (d.straight h k).v:=GoodWalk.straight h hc k hk
lemma rgK (h:q5 P) {R:ℕ} {d:D P} (c:GC P R d.v) (k:ℕ) (r:0 < R:=by omega):(rk h k d).e∈GE P:=rgE c (rKv k d▸(rk h k d).he)
lemma upS (h:q5 P) {R:ℕ} {d:D P} (c:GC P (R+1) d.v):GC P R (up h d).v:=by rw [up,rKv];exact rgM (rgS c (rV d▸gwD h (rgK h c 1)))
lemma dnS (h:q5 P) {R:ℕ} {d:D P} (c:GC P (R+1) d.v):GC P R (dn h d).v:=by rw [dn,rKv];exact rgM (rgS c (rKv 5 d▸gwD h (rgK h c 5)))
lemma upN {d:D P} (c:GC P 2 d.v):nx h (up h d)=up h (nx h d):=by
 have dg:=rgK h c 0;have d1g:=rgK h c 1;have cw:=rgS c (gwD h dg);have gw:=rgV h cw;have q1:=triC d dg d1g;dsimp only at q1;set c1:=(rv h (d.rot h)).rot h;set dt:=(nx h d).rot h;have h0:dt=rk h 4 (rv h d):=by dsimp [dt,nx];rw [(rK3 gw).symm];rfl
 have dtR:dt.rot h=rv h c1:=rInj (by rw [rV];dsimp [dt];rw [rV,nx];exact gw) (by rw [q1.2,h0];exact rK6 gw)
 have dtg:=rgE cw ((by rw [h0,rKv]:dt.v=(rv h d).v)▸dt.he)
 have q2:=triC dt dtg (by rw [dtR];exact rgE (rgS c (rV d▸gwD h d1g)) (rV _▸c1.he));dsimp only at q2;rw [dtR,kF] at q2
 set d2:=up h d;have h1:c1.rot h=d2:=rfl;rw [h1] at q2;rw [nx,<- rK3 (q2.1▸rvG h dtg),show (3:ℕ)=2+1 by rfl,rKa];dsimp [rk,up];rw [q2.2]
lemma dnN {d:D P} (c:GC P 2 d.v):nx h (dn h d)=dn h (nx h d):=by
 have dg:=rgK h c 0;have d5g:=rgK h c 5;have cw:=rgS c (gwD h dg);have gw:=rgV h cw;have q1:=triR d dg d5g;dsimp only at q1;set d1:=rk h 5 d;set c1:=(rv h d).rot h;set dt:=rk h 5 (nx h d);have h0:c1.rot h=dt:=by dsimp [c1,dt,nx];rw [(rK3 gw).symm,<- rKa];exact (rKm gw 2).symm
 have dtg:=rgE cw ((by rw [<- h0,rV,rV]:dt.v=(rv h d).v)▸dt.he)
 have q2:=triC c1 (rgE cw (rV _▸c1.he)) (h0▸dtg);dsimp only at q2;rw [h0] at q2;set c2:=(rv h dt).rot h;set d2:=dn h d;have c2r:rv h c2=d2:=by
  have h2:rk h 2 (rv h c2)=rv h d1:=by change ((rv h c2).rot h).rot h=_;rw [q2.2,q1.2]
  rw [<- rK6 (q2.1.trans q1.1▸rvG h d5g:GV (rv h c2).v),show (6:ℕ)=4+2 by rfl,rKa,h2];rfl
 dsimp [nx];rw [<- c2r,kF,<- rK3 ((rV _).symm▸rvG h dtg)];rfl
lemma fStr {f:D P->D P} (hf:∀ {d},GC P 2 d.v->nx h (f d)=f (nx h d)) :
 ∀ r d,GC P (r+1) d.v->(f d).straight h r=f (d.straight h r):=λ r=>by
 induction r with
 | zero=>intro _ _;rfl
 | succ _ ih=>intro d c;rw [q1e,q1e,hf (rgM c)];exact ih _ (rgM (rgS c (gwD h (rgK h c 0))))
lemma q0q {d:D P} (r m:ℕ) (hc:GC P (r+1) d.v) (hr:1<=r:=by omega) (h2:2<=m:=by omega) (h4:m<=4:=by omega) :
 ∃ j ≤ r,GoodWalk P j d.v (rv h (rk h m (d.straight h r))).v:=by
 set de:=d.straight h r;have hw:=gwS h hc (r - 1);have cw:=rgS hc (gwS h hc r);have gw:=rgV h cw;have pv:(rv h (rk h 3 de)).v=(d.straight h (r - 1)).v:=by
  rw [rK3 gw,show Dart.straight h r d=nx h (d.straight h (r - 1)) by rw [<- Qj hr];rfl];dsimp [nx];rw [q0b,kF]
 have h0:=hc.2 (r - 1) (by omega) _ hw;have hm:m=2\/m=3\/m=4:=by omega
 rcases hm with rfl | rfl | rfl
 . set c:=(rv h (rk h 3 de)).rot h;have q1:(rv h c).v=(rv h (rk h 2 de)).v:=(triC (rk h 2 de) (rgK h cw 2) (rgK h cw 3)).1
   have a:=gwD h (h0 _ (((rV _).trans pv)▸c.he));rw [q1,(rV _).trans pv] at a;exact ⟨r,le_rfl,Qj hr▸hw.trans a⟩
 . exact ⟨r - 1,by omega,pv▸hw⟩
 . set c:=(rv h (rk h 4 de)).rot h;have q1:(rv h c).v=(rv h (rk h 3 de)).v:=(triC (rk h 3 de) (rgK h cw 3) (rgK h cw 4)).1
   have a:=gwD h (h0 _ ((q1.trans pv)▸(rv h c).he));rw [q1,pv,kF,rV _] at a;exact ⟨r,le_rfl,Qj hr▸hw.trans a⟩
theorem g2r:∀ k u v,GC P k u->GoodWalk P k u v->(∀ j < k,¬ GoodWalk P j u v) ->
  (k=0/\u=v)\/(∃ d1:D P,d1.v=u/\(d1.straight h k).v=v) \/
  (∃ (d1:D P) (r1 r2:ℕ) (t:Bool),d1.v=u/\1<=r1/\1<=r2/\r1+r2=k /\
    ((rk h (if t then 1 else 5) (d1.straight h r1)).straight h r2).v=v):=by
 let st:=Dart.straight h;intro k;induction k with
 | zero=>intro _ _ _ hw _;cases hw;exact Qa ⟨rfl,rfl⟩
 | succ n ih =>
   intro u v hc hw hm;have no {j} (w:GoodWalk P j u v) (hj:j < n+1:=by omega):False:=hm j hj w
   cases hw with
   | @step _ _ w _ e hwu eg we ve =>
     have wm:∀ j < n,¬ GoodWalk P j u w:=λ j hj z=>no (GoodWalk.step z eg we ve)
     have vw:v≠w:=by rintro rfl;exact no hwu
     set dl:D P:=⟨w,e,fL we,fI (fL eg) (QG.mp we).2⟩;have lv:(rv h dl).v=v:=(zK h (fL eg) we ve vw).symm;rcases ih u w (rgM hc) hwu wm with ⟨rfl,rfl⟩ | ⟨d1,d1u,d1w⟩ | ⟨d1,r1,r2,t,d1u,h2,h0,hrs,d2w⟩
     . exact Qb (Qa ⟨dl,rfl,lv⟩)
     . by_cases z:n=0;. subst z;exact Qb (Qa ⟨dl,d1w.symm.trans d1u,lv⟩)
       set de:=st n d1;obtain ⟨m,h1,dm⟩:=exR h (d1w.symm▸rgV h (rgS hc hwu)) (d':=dl) d1w.symm
       by_cases m0:m=0;. subst m0;exact Qb (Qa ⟨d1,d1u,by change (rv h de).v=v;rw [show de=dl from dm];exact lv⟩)
       by_cases m1:m=1;. subst m1;exact Qb (Qb ⟨d1,n,1,true,d1u,by omega,le_rfl,rfl,by change (rv h (rk h 1 de)).v=v;rw [dm];exact lv⟩)
       by_cases m5:m=5;. subst m5;exact Qb (Qb ⟨d1,n,1,false,d1u,by omega,le_rfl,rfl,by change (rv h (rk h 5 de)).v=v;rw [dm];exact lv⟩)
       obtain ⟨j,hj,q⟩:=q0q n m (d1u.symm▸hc);rw [dm,lv,d1u] at q;exact (no q).elim
     . set z:=(st r1 d1).v;have wz:GoodWalk P r1 u z:=d1u▸gwS h (d1u.symm▸hc) r1
       have cz:=rgS hc wz;have gz:=rgV h cz;set d2:=rk h (if t then 1 else 5) (st r1 d1);have d2z:d2.v=z:=rKv _ _;set de:=st r2 d2;obtain ⟨m,h1,dm⟩:=exR h (d2w.symm▸rgV h (rgS hc hwu)) (d':=dl) d2w.symm
       by_cases m0:m=0;. subst m0;exact Qb (Qb ⟨d1,r1,r2+1,t,d1u,h2,by omega,by omega,by change (rv h de).v=v;rw [show de=dl from dm];exact lv⟩)
       by_cases m1:m=1
       . subst m1;have sl:(st r2 (up h d2)).v=v:=by dsimp [st];rw [fStr upN r2 d2 (d2z.symm▸rgM cz),up,rKv,show de.rot h=dl from dm,lv]
         cases t with
         | false =>
          have nx1:up h d2=rk h 5 (st (r1+1) d1):=by
           dsimp [up];rw [show d2.rot h=st r1 d1 from rK6 gz];have g1:=rvG h (rgK h cz 0);rw [show st (r1+1) d1=rk h 3 (rv h (st r1 d1)) from (rK3 g1).symm,<- rKa];exact (rKm g1 2).symm
          exact Qb (Qb ⟨d1,r1+1,r2,false,d1u,by omega,h0,by omega,by simpa [nx1] using sl⟩)
         | true =>
          obtain ⟨j,hj,q⟩:=q0q r1 2 (rgM (d1u.symm▸hc));rw [d1u] at q;have w2:=gwS h (d:=up h d2) (by rw [up,rKv];exact rgS hc q) r2;rw [sl,up,rKv] at w2;exact (no (q.trans w2)).elim
       by_cases m5:m=5
       . subst m5;have sl:(st r2 (dn h d2)).v=v:=by dsimp [st];rw [fStr dnN r2 d2 (d2z.symm▸rgM cz),dn,rKv,dm,lv]
         cases t with
         | true =>
          have nx1:dn h d2=rk h 1 (st (r1+1) d1):=by
           dsimp [dn];rw [show rk h 5 d2=st r1 d1 by change rk h 5 (rk h 1 (st r1 d1))=_;rw [<- rKa];exact rK6 gz]
           rw [show st (r1+1) d1=rk h 3 (rv h (st r1 d1)) from (rK3 (rvG h (rgK h cz 0))).symm];rfl
          exact Qb (Qb ⟨d1,r1+1,r2,true,d1u,by omega,h0,by omega,by simpa [nx1] using sl⟩)
         | false =>
          obtain ⟨j,hj,q⟩:=q0q r1 4 (rgM (d1u.symm▸hc));rw [d1u] at q;have r5:rk h 5 d2=rk h 4 (st r1 d1):=by change rk h 5 (rk h 5 (st r1 d1))=_;rw [<- rKa];exact rKm gz 4
          have w2:=gwS h (d:=dn h d2) (by rw [dn,rKv,r5];exact rgS hc q) r2;rw [sl,dn,rKv,r5] at w2;exact (no (q.trans w2)).elim
       obtain ⟨j,hj,q⟩:=q0q r2 m (d2z.symm▸rgM cz);rw [dm,lv,d2z] at q;exact (no (wz.trans q)).elim
theorem q1l (h:q5 P) (R:ℕ):(wQ P R).card<=32*(1+432*(R+1)^2)*(qK P).card:=by
 let gv (v:P->ST):=if v∈qk P/\GV v then VE P v else ∅;have h4 (v):(gv v).card<=6:=by dsimp [gv];split_ifs with q <;> [rw [qS h q.1,q.2];simp]
 let wE (v e:P->ST) (r:ℕ):=if q:v∈qk P/\e∈VE P v then (Dart.straight h r ⟨v,e,q.1,q.2⟩).v else v;have wE_eq (d:D P) (r):wE d.v d.e r=(d.straight h r).v:=by dsimp [wE];rw [XK ⟨d.hv,d.he⟩]
 let T:=(wr P).biUnion λ b=>(EV P b).biUnion λ v=>(gv v).biUnion λ x =>
  (range (R+1)).biUnion λ a=>(gv (wE v x a)).biUnion λ y=>(range (R+1)).biUnion λ c=>gv (wE (wE v x a) y c)
 have h5:wQ P R⊆wr P∪T:=λ e he=>by
  rcases QG.mp he with ⟨eE,nR⟩
  have bg {x} (hx:x∈qE P):x∉GE P↔x∈wr P:=by simp [GE,js,wr,hx]
  by_cases hb:e∈wr P;. exact QK _ hb
  refine QL _ ?_;have eg:e∈GE P:=by by_contra z;exact hb ((bg eE).mp z)
  unfold kw w8 at nR;push Not at nR;obtain ⟨u,ue,nC⟩:=nR eg;have uV:=fL ue;obtain ⟨k0,h6,v0,w0,e0,h0,ng0⟩:=nC uV
  let Pm (k:ℕ):=∃ v,GoodWalk P k u v /\ ∃ b∈VE P v,b∈wr P;have h0':Pm k0:=⟨v0,w0,e0,h0,(bg (fL h0)).mp ng0⟩;have exk:∃ k,Pm k:=⟨k0,h0'⟩;set k:=Nat.find exk;have klt:k < R:=lt_of_le_of_lt (Nat.find_min' exk h0') h6;obtain ⟨v,wk,b,bv,bb⟩:=Nat.find_spec exk;have cu:GC P k u:=⟨uV,fun j hj w hw x xv=>by by_contra ng;exact Nat.find_min exk hj ⟨w,hw,x,xv,(bg (fL xv)).mp ng⟩⟩
  have mv:∀ j < k,¬ GoodWalk P j u v:=λ j hj q=>Nat.find_min exk hj ⟨v,q,b,bv,bb⟩
  have vV:=gwR wk;have gu:GV u:=(fR eg).1 u ue;have gvV:GV v:=by generalize hq:Nat.find exk=k' at wk;cases wk with | zero _=>exact gu | step _ g _ z=>exact (fR g).1 v z
  have hm {x} (hx:x∈qk P) (gx:GV x) {y} (yv:y∈VE P x):y∈gv x:=by dsimp [gv];rw [if_pos ⟨hx,gx⟩];exact yv
  have put (d1 d2:D P) (r1 r2) (h1:d1.v=v) (h2:d2.v=(d1.straight h r1).v) (g2:GV d2.v) (h3:(d2.straight h r2).v=u)
    (a:r1<=R:=by omega) (c:r2<=R:=by omega):e∈T:=by
   refine QV.mpr ⟨b,bb,QV.mpr ⟨v,fI vV (QG.mp bv).2,QV.mpr ⟨d1.e,hm vV gvV (h1▸d1.he),QV.mpr ⟨r1,mem_range.mpr (by omega),?_⟩⟩⟩⟩
   rw [<- h1,wE_eq,<- h2];exact QV.mpr ⟨d2.e,hm d2.hv g2 d2.he,QV.mpr ⟨r2,mem_range.mpr (by omega),by rw [wE_eq,h3];exact hm uV gu (fI eE (QG.mp ue).2)⟩⟩
  rcases g2r k u v cu wk mv with ⟨_,rfl⟩ | ⟨d1,d1u,d1v⟩ | ⟨d1,r1,r2,t,d1u,_,_,_,d2v⟩
  . exact put ⟨u,e,uV,fI eE (QG.mp ue).2⟩ ⟨u,e,uV,fI eE (QG.mp ue).2⟩ 0 0 rfl rfl gu rfl
  . set dr:=op h (d1.straight h k);have hr:(dr.straight h k).v=u:=by dsimp [dr];rw [q0z];exact d1u
    exact put dr (dr.straight h k) k 0 d1v rfl (hr▸gu) hr
  . set d2:=rk h (if t then 1 else 5) (d1.straight h r1);have gz:=rgV h (rgS cu (d1u▸gwS h (d1u.symm▸cu) r1))
    exact put (op h (d2.straight h r2)) (op h (d1.straight h r1)) r2 r1 d2v (by rw [q0z];dsimp [op];exact (rKv _ _).symm) gz (by rw [q0z];exact d1u)
 have b1 (z):((gv z).biUnion λ y=>(range (R+1)).biUnion λ c=>gv (wE z y c)).card<=36*(R+1):=
  Qp.trans <| (QZ fun _ _=>Qp.trans <| (QZ fun _ _=>h4 _).trans <| by rw [X2,card_range,Xl]).trans <| by rw [X2,Xl];nlinarith [h4 z]
 have b2 (v):((gv v).biUnion λ x=>(range (R+1)).biUnion λ a=>(gv (wE v x a)).biUnion λ y=>(range (R+1)).biUnion λ c=>gv (wE (wE v x a) y c)).card<=216*(R+1)^2:=
  Qp.trans <| (QZ fun _ _=>Qp.trans <| (QZ fun _ _=>b1 _).trans <| by rw [X2,card_range,Xl]).trans <| by rw [X2,Xl];nlinarith [h4 v]
 have hR:T.card<=432*(R+1)^2*(wr P).card:=
  Qp.trans <| (QZ fun b hb=>Qp.trans <| (QZ fun v _=>b2 v).trans <| by rw [X2,Xl,ji h (fL hb)]).trans <| by rw [X2,Xl];exact (by ring:_=_).le
 exact (Qn h5).trans <| (Qo _ _).trans <| (Nat.add_le_add_left hR _).trans <|
  (by ring:(wr P).card+432*(R+1)^2*(wr P).card=(1+432*(R+1)^2)*(wr P).card).le.trans <|
  (Xr _ (q0t h)).trans_eq (by ring)
end
end
end Walks
def kG (P:Q7 RP2) (p:RP2):ℕ:=((RP2.qZ P).filter λ l=>RP2.inc p l).card
def Dart.neg {P:Q7 RP2} (d:Dart P):Dart P:=⟨-d.v,-d.e,w3.mpr d.hv,fI (w4.mpr d.heE) (jg.mpr d.hle)⟩
section HalfCircle
variable {P:Q7 RP2}
lemma q02 {e} (he:e∈qE P):qc (-e) (w4.mpr he)=qc e he:=by
 have q:=qL (w4.mpr he);rw [jx,qL he] at q;exact (singleton_injective q).symm
lemma q1m {h:q5 P} (k:ℕ) (d:D P):d.neg.straight h k=(d.straight h k).neg:=by
 induction k with
 | zero=>rfl
 | succ n ih =>
  dsimp [Dart.straight];rw [ih];set x:=d.straight h n;have q:=qj h x.heE x.hve;have r:(rv h x.neg).v=-(rv h x).v:=
   (zK h x.neg.heE x.neg.hve (fI (w3.mpr (fL q.1)) (jg.mpr (QG.mp q.1).2)) λ z=>q.2 (neg_injective z)).symm
  refine dExt r (zI h (rv h x.neg).hv (rv h x.neg).he
   (r.symm▸fI (w4.mpr (nx h x).heE) (jg.mpr (nx h x).hle))
   (λ z=>(zH h (rv h x).hv (rv h x).he).2.1 (neg_injective z))
   (by dsimp [rv,Dart.neg];rw [q02,q02];exact q0n h x)).symm
lemma kI (h1:RP2.q5 P) {p:RP2} (hp:p∈P):∃ d:Dart P,d.line=p:=by
 obtain ⟨w,w0,wp⟩:∃ w:Vec3,w≠0/\dot3 w p.rep=0:=
  if h0:p.rep 0=0 then ⟨![1,0,0],fun z=>by simpa using Q8 z 0,by simp [dot3,h0]⟩
  else ⟨![p.rep 1,-p.rep 0,0],fun z=>h0 (by simpa using Q8 z 1),by simp [dot3];ring⟩
 obtain ⟨q,qP,qn⟩:=h1 (mk w w0);have qp:q≠p:=fun z=>qn (by rw [z,<- qT p,qu,qG];exact wp)
 set l:=join p q qp.symm;have sp:l∈qZ P:=qU.mpr <| (Qv qp.symm).symm.le.trans <|
  Qn fun x hx=>by simp only [QQ,QS] at hx;rcases hx with rfl | rfl <;> exact fI (by assumption) (by first | exact zx qp.symm | exact zw qp.symm)
 have hv:=jl sp;have h4:p∈q4 (q7 P l.rep):=by
  rw [qo hv,qJ,QG,zG h1 hv l.rep_ne_zero rfl,qT];exact ⟨hp,zx qp.symm⟩
 obtain ⟨e,he⟩:=QB.mp (by have:=zA h1 hv h4;omega:0 < ((q9 P (q7 P l.rep)).filter fun e=>∃ he':e∈qE P,qc e he'=p).card)
 rcases QG.mp he with ⟨h3,_,h2⟩;exact ⟨⟨q7 P l.rep,e,hv,h3⟩,h2⟩
lemma q0l {p u w x:Vec3} (h3:p≠0) (cr0:q8 u w≠0) (h0:dot3 u p=0) (h2:dot3 w p=0) (h1:dot3 x p=0) :
 ∃ c1 c2:Q3,x=c1•u+c2•w:=by
 set c:=q8 u w;obtain ⟨lam,hl⟩:=qb cr0 h0 h2;have hd:dot3 x c=0:=(X8.mp <| (show dot3 x p=lam*dot3 x c by rw [hl];simp [dot3];ring).symm.trans h1).resolve_left fun z=>h3 (by simp [hl,z])
 have ⟨i,hi⟩:∃ i,c i≠0:=by by_contra z;push Not at z;exact cr0 (funext z)
 fin_cases i <;> [refine ⟨(x 1*w 2 - x 2*w 1) / c 0,(u 1*x 2 - u 2*x 1) / c 0,?_⟩;
  refine ⟨(x 2*w 0 - x 0*w 2) / c 1,(u 2*x 0 - u 0*x 2) / c 1,?_⟩;
  refine ⟨(x 0*w 1 - x 1*w 0) / c 2,(u 0*x 1 - u 1*x 0) / c 2,?_⟩] <;>
  (ext j;fin_cases j <;> simp only [c,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Pi.add_apply,Qh,Xl,q8,dot3] at hd hi ⊢ <;> grind)
lemma sLin {a b s:Q3} (ha:a≠0) :
 (s < b / a->q6 (b - a*s)=q6 a)/\(b / a < s->q6 (b - a*s)=-q6 a):=
 ⟨fun h=>by rw [show b - a*s=(b / a - s)*a by field_simp [ha],z7 (sub_pos.mpr h)],
  fun h=>by rw [show b - a*s=-((s - b / a)*a) by field_simp [ha];ring,zV,z7 (sub_pos.mpr h)]⟩
theorem w9 (h4:RP2.q5 P) (h3:Dart P) :
 let p:=h3.line;let m:=kG P p;2<=m/\(h3.straight h4 m).v=-h3.v/\(h3.straight h4 m).e=-h3.e /\
 (∀ i < m,∀ j < m,z9 (h3.straight h4 i).v (h3.straight h4 i).hv =
   z9 (h3.straight h4 j).v (h3.straight h4 j).hv->i=j) /\
 (∀ l∈RP2.qZ P,RP2.inc p l->∃ i < m,z9 (h3.straight h4 i).v (h3.straight h4 i).hv=l) /\
 (∀ e∈qE P,∀ he:e∈qE P,qc e he=p->∃ t < 2*m,(h3.straight h4 t).e=e) /\
 (∀ t₁ < 2*m,∀ t₂ < 2*m,(h3.straight h4 t₁).e=(h3.straight h4 t₂).e->t₁=t₂):=by
 set p:=h3.line;let st k:=h3.straight h4 k;have pP:p∈P:=wO h3.heE;obtain ⟨u0,hx,su0⟩:=wv.mp (wK.mp h3.hv).1;obtain ⟨w0,hw0,sw0⟩:=wv.mp (jo.mp h3.heE).1;have sz {z:Q3}:q6 z=0↔z=0:=wg z;have zdot {v:Vec3} {c} (sc:q7 P v=c) {q} (qz:q∈q4 c):dot3 v q.rep=0:=sz.mp ((Q8 sc ⟨q,wP c qz⟩).trans (z5.mp qz).2);have pz:p∈q4 h3.e:=e0 h3.heE;have pzv:=zm h3.hle pz;have up:=zdot su0 pzv;have wp:=zdot sw0 pz;obtain ⟨q0,hr⟩:=QB.mp (by rw [Qt pzv];have:=(wK.mp h3.hv).2;omega:0 < ((q4 h3.v).erase p).card)
 have qz:=QP hr;have qn:=(QO.mp hr).1;have qP:=wP h3.v qz;have uq:=zdot su0 qz;have wq:dot3 w0 q0.rep≠0:=λ z=>qn <| by
  have hz:q0∈q4 h3.e:=z5.mpr ⟨qP,by rw [<- sw0,q7,z,j3]⟩;rwa [qL h3.heE,QS] at hz
 have nl (c:Q3) (z:w0=c•u0):False:=wq (by rw [z,zJ,uq,Xx])
 have cr:q8 u0 w0≠0:=λ z=>let ⟨c,hc⟩:=(qq hx).mp z;nl c hc
 let a (q:P):=dot3 u0 q.1.rep;let b (q:P):=dot3 w0 q.1.rep;have mp {z:Vec3} (z0:z≠0) (hu:dot3 u0 z=0) (hw:dot3 w0 z=0):mk z z0=mk (q8 u0 w0) cr:=by
  obtain ⟨c,hc⟩:=qb cr hu hw;exact qg.mpr ⟨c,fun h=>z0 (by simp [hc,h]),hc⟩
 have ab (q:P) (qp:q.1≠p) (ha:a q=0) (hb:b q=0):False:=qp <| by rw [<- qT q.1,<- qT p,mp q.1.rep_ne_zero ha hb,mp p.rep_ne_zero up wp]
 let ray (s:Q3):Vec3:=w0 - s•u0;let sR (s:Q3):=q7 P (ray s);have ry0 (s):ray s≠0:=λ z=>nl s (Xb.mp z)
 have rmk {c1 c2:Q3} (h2:c2≠0):c1•u0+c2•w0=c2•ray (-c1 / c2):=by ext i;simp [ray];field_simp [h2];ring
 have rd (s) (q:P):dot3 (ray s) q.1.rep=b q - a q*s:=by simp [ray,a,b,dot3];ring
 have zp (s):sR s ⟨p,pP⟩=0:=by dsimp [sR];rw [q7,rd];simp [a,b,up,wp,j3]
 have rq0 (s):sR s ⟨q0,qP⟩=q6 (b ⟨q0,qP⟩):=by dsimp [sR];rw [q7,rd];dsimp [a];rw [uq,Xy,sub_zero]
 set S:Q7 Q3:=(P.attach.filter λ q=>a q≠0).image λ q=>b q / a q
 have rS (q:P) (ha:a q≠0):b q / a q∈S:=QH.mpr ⟨q,fI (mem_attach _ _) ha,rfl⟩;have zr (s:Q3) (q:P) (qp:q.1≠p) (hz:sR s q=0):s∈S:=by
  have hd:b q - a q*s=0:=by dsimp [sR] at hz;rw [q7,rd,sz] at hz;exact hz
  have ha:a q≠0:=fun z=>ab q qp z (by rw [z,Xy,sub_zero] at hd;exact hd)
  exact (show s=b q / a q by field_simp [ha];linarith)▸rS q ha
 have Sne:S.Nonempty:=by
  obtain ⟨q,qP',qn'⟩:=h4 (z9 h3.v h3.hv);exact ⟨_,rS ⟨q,qP'⟩ fun z=>qn' (by have hz:q∈q4 h3.v:=z5.mpr ⟨qP',by rw [<- su0,q7];exact sz.mpr z⟩;rw [qo h3.hv,qJ] at hz;exact (QG.mp hz).2)⟩
 set L:=S.sort (· <= ·);set r:=S.card;have rp:0 < r:=QB.mpr Sne;have Ll:L.length=r:=length_sort (· <= ·);let x (k:ℕ):Q3:=if h:k < r then L[k]'(Ll▸h) else 0;have xm (k) (hk:k < r:=by omega):x k∈S:=by dsimp [x];rw [XK hk,<- mem_sort (· <= ·)];exact List.getElem_mem _
 have xlt (i j) (h6:i < j:=by omega) (hj:j < r:=by omega):x i < x j:=by
  dsimp [x];rw [XK (show i < r by omega),XK hj]
  exact Xn (List.pairwise_iff_getElem.mp (pairwise_sort S (· <= ·)) i j (Ll▸by omega) (Ll▸hj) h6)
   λ z=>ne_of_lt h6 ((List.Nodup.getElem_inj_iff (sort_nodup S (· <= ·))).mp z)
 have xle (i j) (h6:i<=j:=by omega) (hj:j < r:=by omega):x i<=x j:=h6.eq_or_lt.elim (· ▸ le_rfl) fun _=>Xq (xlt i j)
 have Sex {t} (ht:t∈S):∃ k < r,x k=t:=by obtain ⟨k,hk,he⟩:=List.mem_iff_getElem.mp ((mem_sort (· <= ·)).mpr ht);exact ⟨k,Ll▸hk,by dsimp [x];rw [XK (Ll▸hk)];exact he⟩
 have zq (k) (hk:k < r:=by omega):∃ q:P,q.1≠p/\a q≠0/\x k=b q / a q/\sR (x k) q=0:=by
  obtain ⟨q,qF,qe⟩:=QH.mp (xm k);have ha:=fR qF;exact ⟨q,fun z=>ha (by dsimp [a];rw [z];exact up),ha,qe.symm,by simp only [sR,q7,rd,sz];rw [<- qe,Xk _ ha,XI]⟩
 let mid (k:ℕ):Q3:=if k=0 then x 0 - 1 else if k < r then (x (k - 1)+x k) / 2 else x (r - 1)+1;have ml (k j) (hk:k<=r:=by omega) (hj:j < r:=by omega) (hjk:j < k:=by omega):x j < mid k:=by
  dsimp [mid];split_ifs with h0 hkr;. omega
  . linarith [xle j (k - 1),xlt (k - 1) k]
  . linarith [xle j (r - 1)]
 have mg (k j) (hk:k<=r:=by omega) (hj:j < r:=by omega) (hkj:k<=j:=by omega):mid k < x j:=by
  dsimp [mid];split_ifs with h0 hkr;. linarith [xle 0 j]
  . linarith [xle k j,xlt (k - 1) k]
  . omega
 have mn (k) (hm:mid k∈S) (hk:k<=r:=by omega):False:=by obtain ⟨j,hj,he⟩:=Sex hm;by_cases h:j < k <;> [exact ne_of_lt (ml k j) he;exact ne_of_gt (mg k j) he]
 have ns:∀ s:ST,s≠0->s ≠ -s:=by decide
 have n0:∀ s:ST,-s=0->s=0:=by decide
 have sn {z:Q3} (hz:z≠0):q6 z ≠ -q6 z:=ns _ (mt sz.mp hz);let V (k:ℕ):=if k=0 then h3.v else sR (x (k - 1));let E (k:ℕ):=sR (mid k);have Em (k) (hk:k<=r:=by omega):E k∈qE P:=by
  refine jo.mpr ⟨wv.mpr ⟨ray (mid k),ry0 _,rfl⟩,?_⟩;have cz:q4 (E k)={p}:=by ext q;simp only [z5,QS];exact ⟨fun ⟨qP',z⟩=>by by_contra qp;exact mn k (zr _ ⟨q,qP'⟩ qp z),fun z=>z▸⟨pP,zp _⟩⟩
  rw [cz,Qw]
 have El (k) (hk:k<=r:=by omega):qc (E k) (Em k)=p:=by
  have hz:p∈q4 (E k):=z5.mpr ⟨pP,zp _⟩;rw [qL (Em k),QS] at hz;exact hz.symm
 have E0:E 0=h3.e:=funext λ q=>by
  simp only [E,sR,q7,rd];by_cases ha:a q=0;. rw [ha,Xy,sub_zero,<- sw0];rfl
  obtain ⟨j,hj,he⟩:=Sex (rS q ha);rw [(sLin ha).1 (he▸mg 0 j),<- h3.hle q (by rw [<- su0,q7];exact mt sz.mp ha),<- su0,q7]
 have Vm (k) (hk:k<=r:=by omega):V k∈qk P:=by
  dsimp [V];split_ifs with h0;. exact h3.hv
  refine wK.mpr ⟨wv.mpr ⟨ray (x (k - 1)),ry0 _,rfl⟩,?_⟩;obtain ⟨q,qp,_,_,qz'⟩:=zq (k - 1);exact (Qv qp.symm).symm.le.trans <| Qn λ z hz=>by
   simp only [QQ,QS] at hz;rcases hz with rfl | rfl <;> [exact z5.mpr ⟨pP,zp _⟩;exact z5.mpr ⟨q.2,qz'⟩]
 have lePt (s:Q3) (k) (hs:∀ j < r,(x j < s->j < k)/\(s < x j->k<=j)) (hk:k<=r:=by omega):zj (sR s) (E k):=fun q q0'=>by
  simp only [E,sR,q7,rd] at q0' ⊢;by_cases ha:a q=0;. simp [ha]
  obtain ⟨j,hj,he⟩:=Sex (rS q ha);have ne:x j≠s:=fun z=>q0' <| sz.mpr (by rw [<- z,he,Xk _ ha,XI])
  rcases Xp ne with lt | gt
  . rw [(sLin ha).2 (he▸lt),(sLin ha).2 (he▸ml k j (hjk:=(hs j hj).1 lt))]
  . rw [(sLin ha).1 (he▸gt),(sLin ha).1 (he▸mg k j (hkj:=(hs j hj).2 gt))]
 have lL (k) (hk:k<=r:=by omega):zj (V k) (E k):=by
  by_cases h0:k=0;. subst h0;simp only [V,↓reduceIte,E0];exact h3.hle
  dsimp [V];rw [if_neg h0];exact lePt (x (k - 1)) k (fun j hj=>⟨fun lt=>by by_contra z;linarith [xlt (k - 1) j],fun gt=>by by_contra z;linarith [xle j (k - 1)]⟩)
 have lR (k) (hk:k < r:=by omega):zj (V (k+1)) (E k):=by
  dsimp [V];exact lePt (x k) k (fun j hj=>⟨fun lt=>by by_contra z;linarith [xle k j],fun gt=>by by_contra z;linarith [xlt j k]⟩)
 have lE:zj (-h3.v) (E r):=λ q q0'=>by
  have ha:a q≠0:=fun z=>q0' (by rw [Pi.neg_apply,<- su0,q7,sz.mpr z];rfl)
  obtain ⟨j,hj,he⟩:=Sex (rS q ha);simp only [E,sR,q7,rd,Pi.neg_apply,<- su0];exact ((sLin ha).2 (he▸ml r j)).symm
 have Ei (i j) (h6:E i=E j) (hi:i<=r:=by omega) (hj:j<=r:=by omega):i=j:=by
  by_contra ne;wlog lt:i < j generalizing i j;. exact this j i h6.symm hj hi (Qc ne) (by omega)
  obtain ⟨q,_,ha,qe,_⟩:=zq i;have hv:=Q8 h6 q;simp only [E,sR,q7,rd] at hv;rw [(sLin ha).1 (qe▸mg i i),(sLin ha).2 (qe▸ml j i)] at hv;exact sn ha hv
 have En (i j) (h:E i=-E j):False:=sn wq (by simpa [E,rq0] using Q8 h ⟨q0,qP⟩)
 have Vn (i j) (h:V i=-V j):False:=by
  have vq (t):V t ⟨q0,qP⟩=if t=0 then 0 else q6 (b ⟨q0,qP⟩):=by dsimp [V];split_ifs <;> [exact (z5.mp qz).2;exact rq0 _]
  have q:=Q8 h ⟨q0,qP⟩;simp only [Pi.neg_apply,vq] at q;split_ifs at q with h1 h2 h2
  . subst h1;subst h2;exact wW h4 (wK.mp h3.hv).1 h.symm
  . exact wq (sz.mp (n0 _ q.symm))
  . exact wq (sz.mp q)
  . exact sn wq q
 have Vi:∀ i (hi:i<=r) j (hj:j<=r),z9 (V i) (Vm i)=z9 (V j) (Vm j)->i=j:=λ i hi j hj heq=>by
  rw [wZ h4] at heq;rcases heq with h1 | h2;swap;. exact (Vn i j h2).elim
  by_contra ne;wlog lt:i < j generalizing i j;. exact this j hj i hi h1.symm (Qc ne) (by omega)
  obtain ⟨q,_,ha,qe,qz'⟩:=zq (j - 1);have h0:V i q=0:=h1.symm▸by simp [V,show j≠0 by omega,qz']
  by_cases i0:i=0;. subst i0;exact ha (sz.mp (by simpa [V,<- su0,q7] using h0))
  simp only [V,i0,↓reduceIte,sR,q7,rd,sz] at h0;exact ne_of_lt (xlt (i - 1) (j - 1)) (by apply Xi ha;rw [qe,Xk _ ha];linarith)
 have stp {n v' e'} (hB:v'∈qk P) (hg:e'∈qE P) (hA:zj v' (st n).e) (hy:zj v' e')
  (nv:v'≠(st n).v) (ne:e'≠(st n).e) (el:qc e' hg=p):(st (n+1)).v=v'/\(st (n+1)).e=e':=by
  have r1:(rv h4 (st n)).v=v':=(zK h4 (st n).heE (st n).hve (fI hB hA) nv).symm;exact ⟨r1,(zI h4 (rv h4 (st n)).hv (rv h4 (st n)).he (r1.symm▸fI hg hy) ne (el.trans (sL h4 n h3).symm)).symm⟩
 have wk (k) (hk:k<=r:=by omega):(st k).v=V k/\(st k).e=E k:=by
  induction k with
  | zero=>exact ⟨rfl,E0.symm⟩
  | succ n ih =>
    obtain ⟨vn,en⟩:=ih (by omega)
    exact stp (Vm (n+1)) (Em (n+1)) (en▸lR n) (lL (n+1)) (vn▸fun z=>by have:=Vi n (by omega) (n+1) hk (by congr 1;exact z.symm);omega) (en▸fun z=>by have:=Ei (n+1) n z;omega) (El (n+1))
 have hh:(st (r+1)).v=-h3.v/\(st (r+1)).e=-h3.e:=by
  obtain ⟨vr,er⟩:=wk r;exact stp (w3.mpr h3.hv) (w4.mpr h3.heE) (er▸lE) (jg.mpr h3.hle) (vr▸fun z=>Vn r 0 z.symm) (by rw [er,<- E0];exact fun z=>En r 0 z.symm) (q02 h3.heE)
 have Vs (l) (hl:l∈qZ P) (hi:inc p l):∃ i,∃ _:i<=r,z9 (V i) (Vm i)=l:=by
  obtain ⟨c1,c2,h7⟩:=q0l p.rep_ne_zero cr up wp (by rwa [<- qT p,<- qT l,qu,qG] at hi)
  by_cases h5:c2=0
  . have h9:c1≠0:=fun z=>l.rep_ne_zero (by simp [h7,z,h5])
    refine ⟨0,Nat.zero_le r,?_⟩;rw [zG h4 (Vm 0) hx su0,<- qT l,qg];exact ⟨c1⁻¹,Xe h9,by rw [h7,h5,Xz,XE,inv_smul_smul₀ h9]⟩
  . set s:=-c1 / c2;have hf:mk (ray s) (ry0 s)=l:=by rw [<- qT l,qg];exact ⟨c2⁻¹,Xe h5,by rw [h7,rmk h5,inv_smul_smul₀ h5]⟩
    obtain ⟨q,hq⟩:=QB.mp (by rw [Qt (show p∈qJ P l from fI pP hi)];have:=qU.mp hl;omega:0 < ((qJ P l).erase p).card)
    rcases QG.mp (QP hq) with ⟨qP',qinc⟩
    obtain ⟨k,hk,h8⟩:=Sex (zr s ⟨q,qP'⟩ (QO.mp hq).1 (sz.mpr <| by rwa [<- hf,<- qT q,qu,qG] at qinc))
    refine ⟨k+1,by omega,?_⟩;rw [zG h4 (Vm (k+1)) (ry0 s) (by simp [V,sR,h8])];exact hf
 have hm:kG P p=r+1:=(card_bij (fun i (hi:i∈range (r+1))=>z9 (V i) (Vm i (by have:=mem_range.mp hi;omega)))
  (fun i hi=>by have:=mem_range.mp hi;have hz:=zm (lL i) (El i▸e0 (Em i));rw [qo (Vm i),qJ] at hz;exact fI (wS _) (QG.mp hz).2)
  (fun i hi j hj q=>Vi i (by have:=mem_range.mp hi;omega) j (by have:=mem_range.mp hj;omega) q)
  (fun l hl=>let ⟨i,hi,he⟩:=Vs l (fL hl) (fR hl);⟨i,mem_range.mpr (by omega),he⟩)).symm.trans (card_range _)
 have h2 (k) (hk:k<=r:=by omega):(st (r+1+k)).e=-E k:=by
  change (h3.straight h4 (r+1+k)).e=_;rw [Nat.add_comm,Dart.straight_add,show h3.straight h4 (r+1)=h3.neg from dExt hh.1 hh.2,q1m];change -(st k).e=-E k;rw [(wk k).2]
 have wV (i) (hi:i<=r:=by omega):z9 (st i).v (st i).hv=z9 (V i) (Vm i):=by congr 1;exact (wk i).1
 dsimp only;rw [hm];refine ⟨by omega,hh.1,hh.2,fun i hi j hj he=>Vi i (by omega) j (by omega) ((wV i).symm.trans (he.trans (wV j))),
  fun l hl hi=>let ⟨i,_,he⟩:=Vs l hl hi;⟨i,by omega,(wV i).trans he⟩,?_,?_⟩
 . intro e _ heE hle;obtain ⟨y,_,sy⟩:=wv.mp (jo.mp heE).1
   obtain ⟨c1,c2,yl⟩:=q0l p.rep_ne_zero cr up wp (zdot sy (hle▸e0 heE));have ez {q} (qP':q∈P) (z:dot3 y q.rep=0):q=p:=by
    have hz:q∈q4 e:=z5.mpr ⟨qP',by rw [<- sy,q7,sz.mpr z]⟩;rwa [qL heE,hle,QS] at hz
   have h5:c2≠0:=fun z=>qn (ez qP (by rw [yl,z,Xz,XE,zJ,uq,Xx]))
   set s:=-c1 / c2;have yq:y=c2•ray s:=yl.trans (rmk h5);have sS:s∉S:=λ hs=>by
    obtain ⟨k,hk,h8⟩:=Sex hs;obtain ⟨q,qp,_,_,qz'⟩:=zq k;exact qp (ez q.2 (by rw [yq,zJ,sz.mp (show q6 (dot3 (ray s) q.1.rep)=0 from h8▸qz'),Xx]))
   let k:=if h:∃ j < r,s < x j then Nat.find h else r;have kl:k<=r:=by dsimp [k];split_ifs with h <;> [exact Xq (Nat.find_spec h).1;exact le_rfl]
   have ho:sR s=E k:=funext λ q=>by
    by_cases qp:q.1=p;. have:q=⟨p,pP⟩:=Qd qp;rw [this];exact (zp _).trans (zp _).symm
    refine lePt s k (fun j hj=>⟨fun lt=>?_,fun gt=>by dsimp [k];rw [XK ⟨j,hj,gt⟩];exact Nat.find_min' ⟨j,hj,gt⟩ ⟨hj,gt⟩⟩) kl q fun z=>sS (zr s q qp z)
    by_contra le;dsimp [k] at le;split_ifs at le with h;swap;. omega
    linarith [(Nat.find_spec h).2,xle (Nat.find h) j]
   rcases Xp h5 with hn | hp
   . exact ⟨r+1+k,by omega,by rw [h2 k,<- ho,<- sy,yq,show c2•ray s=-((-c2)•ray s) by simp,jz,zB P (neg_pos.mpr hn)]⟩
   . exact ⟨k,by omega,by rw [(wk k).2,<- ho,<- sy,yq,zB P hp]⟩
 . have Et (t) (ht:t < 2*(r+1):=by omega):(st t).e=if t<=r then E t else -E (t - (r+1)):=by
    split_ifs with h <;> [exact (wk t).2;rw [show (st t).e=(st (r+1+(t - (r+1)))).e by congr 2;omega,h2 (t - (r+1))]]
   intro t1 ht1 t2 ht2 he;rw [Et t1,Et t2] at he;split_ifs at he with h1 h2' h2'
   . exact Ei t1 t2 he
   . exact (En t1 _ he).elim
   . exact (En t2 _ he.symm).elim
   . have:=Ei (t1 - (r+1)) (t2 - (r+1)) (neg_injective he);omega
theorem jd (h4:RP2.q5 P) (R:ℕ)
 (h0:∀ p:P,Dart P) (h3:∀ p:P,(h0 p).line=p.1) :
 ∑ p∈P.attach,((range (kG P p.1)).filter (λ t=>((h0 p).straight h4 t).e∈wQ P R)).card <=
  32*(1+432*(R+1)^2)*(RP2.qK P).card:=by
 let g (p:P) t:=((h0 p).straight h4 t).e;let F (p:P):=(range (kG P p.1)).filter λ t=>g p t∈wQ P R
 let Sp (p:P):=(F p).image (g p);have cp (p:P):(Sp p).card=(F p).card:=Qm λ t1 h1 t2 h2 he=>by
  have hc:=w9 h4 (h0 p);dsimp only at hc;rw [h3 p] at hc;exact hc.2.2.2.2.2.2 t1 (by have:=mem_range.mp (fL h1);omega) t2 (by have:=mem_range.mp (fL h2);omega) he
 have dj:(P.attach:Set P).PairwiseDisjoint Sp:=λ p1 _ p2 _ ne=>disjoint_left.mpr λ _ h1 h2=>by
  obtain ⟨t1,_,rfl⟩:=QH.mp h1;obtain ⟨t2,_,he⟩:=QH.mp h2;apply ne;apply Qd;rw [<- (sL h4 t1 (h0 p1)).trans (h3 p1),<- (sL h4 t2 (h0 p2)).trans (h3 p2)];dsimp [Dart.line];have c:∀ {e1 e2:P->ST} (a:e1∈qE P) (b:e2∈qE P),e1=e2->qc e1 a=qc e2 b:=by rintro _ _ _ _ rfl;rfl
  exact c _ _ he.symm
 have sb:P.attach.biUnion Sp⊆wQ P R:=fun _ h=>by obtain ⟨_,_,q⟩:=QV.mp h;obtain ⟨_,ht,rfl⟩:=QH.mp q;exact (QG.mp ht).2
 exact (X1 rfl λ p _=>(cp p).symm).trans_le <| (card_biUnion dj).symm.trans_le <| (Qn sb).trans (q1l h4 R)
end HalfCircle
section Grid
variable {P:Q7 RP2}
noncomputable section
section
variable {h:q5 P}
lemma upR2 {d:D P} (c:GC P 2 d.v):rk h 2 (up h d)=nx h (rk h 2 (nx h d)):=by
 have dg:=rgK h c 0;have gw:=rgV h (rgS c (gwD h dg));have gu:=rgV h (rKv 2 _▸upS h (R:=1) c);have q:=triC d dg (rgK h c 1);dsimp only at q;set c1:=(rv h (d.rot h)).rot h;have c1r:rv h c1=rk h 2 (nx h d):=by rw [show nx h d=rk h 3 (rv h d) from (rK3 gw).symm,<- rKa];exact rInj (q.1▸gw) (by rw [q.2];exact (rK6 gw).symm)
 rw [<- c1r];dsimp [nx];rw [kF,(rK3 ((rV _).symm▸gu)).symm];rfl
lemma dnR4 {d:D P} (c:GC P 2 d.v):rk h 4 (dn h d)=nx h (rk h 4 (nx h d)):=by
 have dg:=rgK h c 0;have gw:=rgV h (rgS c (gwD h dg));have gu:=rgV h (rKv 4 _▸dnS h (R:=1) c);have q:=triR d dg (rgK h c 5);dsimp only at q;set c1:=(rv h d).rot h;have h0:c1=rk h 4 (nx h d):=by rw [show nx h d=rk h 3 (rv h d) from (rK3 gw).symm,<- rKa];exact (rKm gw 1).symm
 have c1r:rv h c1=(dn h d).rot h:=rInj (q.1▸gu) (by rw [q.2];dsimp [dn];exact (rK6 gu).symm)
 rw [<- h0,show rk h 4 (dn h d)=op h ((dn h d).rot h) by rw [show (4:ℕ)=3+1 by rfl,rKa];exact rK3 (by rw [rKv];exact (rKv 4 _).symm▸gu),<- c1r];rfl
lemma g3L {d:D P} (g:GV d.v):q4 d.v={d.line,(d.rot h).line,(rk h 2 d).line}/\d.line≠(d.rot h).line/\d.line≠(rk h 2 d).line/\(d.rot h).line≠(rk h 2 d).line:=by
 have h2:rk h 2 d≠d:=λ he=>by
  have sb:VE P d.v⊆{d.e,(d.rot h).e}:=λ e' he'=>by
   obtain ⟨k,hk,q⟩:=exR h g (d:=d) (d':=⟨d.v,e',d.hv,he'⟩) rfl;have qe:(rk h k d).e=e':=Q9 Dart.e q;rw [<- qe];dsimp [rk] at he;interval_cases k <;> simp [rk,he]
  have:=(Qn sb).trans card_le_two;rw [qS h d.hv,g] at this;omega
 have hm {m} (e:rk h m d=d) (q:m=1\/m=2:=by omega):False:=q.elim (fun z=>h2 (by subst z;change (rk h 1 d).rot h=d;rw [e];exact e)) (fun z=>h2 (z▸e))
 have can {a b} (q:rk h a d=rk h b d) (ha:a<=6:=by omega) (h6:a<=b:=by omega):rk h (b - a) d=d:=by
  have:=Q9 (rk h (6 - a)) q;rw [<- rKa,<- rKa,Qj ha,rK6 g,show 6 - a+b=b - a+6 by omega,rKm g] at this;exact this.symm
 have h0 (a b) (hl:(rk h a d).line=(rk h b d).line) (ha:a < 3:=by omega) (hb:b < 3:=by omega) (h6:a < b:=by omega):False:=by
  have h1:(rk h a d).e≠(rk h b d).e:=λ z=>hm (can (dExt ((rKv a d).trans (rKv b d).symm) z))
  have o:(rk h b d).e=(rk h (a+3) d).e:=by
   rw [zI h d.hv (rKv a d▸(rk h a d).he) (rKv b d▸(rk h b d).he) h1.symm hl.symm,show a+3=3+a by omega,rKa,rK3 ((rKv a d).symm▸g)]
   dsimp [op];have c:∀ {v1 v2:P->ST} (a1:v1∈qk P) (b1:v2∈qk P) (e1:(rk h a d).e∈VE P v1) (e2:(rk h a d).e∈VE P v2),v1=v2->wJ h a1 e1=wJ h b1 e2:=by rintro _ _ _ _ _ _ rfl;rfl
   exact c _ _ _ _ (rKv a d).symm
  exact hm (can (dExt ((rKv b d).trans (rKv (a+3) d).symm) o))
 have h4:d.line≠(d.rot h).line:=h0 0 1;have h5:d.line≠(rk h 2 d).line:=h0 0 2;have h3:(d.rot h).line≠(rk h 2 d).line:=h0 1 2;have mem (k):(rk h k d).line∈q4 d.v:=zm (rKv k d▸(rk h k d).hle) (e0 (rk h k d).heE)
 refine ⟨(QC (fun x hx=>by simp only [QQ,QS] at hx;rcases hx with rfl | rfl | rfl <;> [exact mem 0;exact mem 1;exact mem 2])
  (by rw [g,Qs (by simp [h4,h5]),Qv h3])).symm,h4,h5,h3⟩
def iD (f:D P->D P):ℕ->D P->D P | 0,d=>d | a+1,d=>f (iD f a d)
lemma q1q {f:D P->D P} {d0:D P} {H m k1 k2:ℕ}
 (hg:∀ t < m,GC P (H+1) (d0.straight h t).v) (hS:∀ {R d},GC P (R+1) d.v->GC P R (f d).v)
 (hN:∀ {d},GC P 2 d.v->nx h (f d)=f (nx h d)) (hA:∀ {d},GC P 2 d.v->rk h k1 (f d)=nx h (rk h k1 d))
 (hB:∀ {d},GC P 2 d.v->rk h k2 (f d)=nx h (rk h k2 (nx h d))) :
 ((a t:ℕ)->(_:a<=H:=by omega)->(_:t < m:=by omega)->GC P (H+1 - a) (iD f a (d0.straight h t)).v) /\
 ((a t:ℕ)->(_:a<=H:=by omega)->(_:t < m:=by omega)->iD f a (d0.straight h t)=(iD f a d0).straight h t) /\
 ((a t:ℕ)->(_:a<=H:=by omega)->(_:t < m:=by omega)->rk h k1 (iD f a (d0.straight h t))=(rk h k1 (d0.straight h t)).straight h a) /\
 ((a t:ℕ)->(_:a<=H:=by omega)->(_:t+a < m:=by omega)->rk h k2 (iD f a (d0.straight h t))=(rk h k2 (d0.straight h (t+a))).straight h a):=by
 let D a t:=iD f a (d0.straight h t);have c1:(a t:ℕ)->(_:a<=H:=by omega)->(_:t < m:=by omega)->GC P (H+1 - a) (D a t).v:=fun a=>by
  induction a with
  | zero=>intro t _ ht;exact hg t ht
  | succ a ih=>intro t _ _;have q:=ih t;rw [show H+1 - a=(H+1 - (a+1))+1 by omega] at q;exact hS q
 have cN:(a t:ℕ)->(_:a<=H:=by omega)->(_:t+1 < m:=by omega)->D a (t+1)=nx h (D a t):=fun a=>by
  induction a with
  | zero=>intro _ _ _;rfl
  | succ a ih=>intro t _ _;change f (D a (t+1))=nx h (f (D a t));rw [ih t,hN (rgM (c1 a t))]
 refine ⟨fun a t ha ht=>c1 a t ha ht,fun a t _ _=>by induction t with | zero=>rfl | succ n ih=>change D a (n+1)=_;rw [cN a n];dsimp [D];rw [ih (by omega)];rfl,fun a=>?_,fun a=>?_⟩
 . induction a with
   | zero=>intro _ _ _;rfl
   | succ a ih=>intro t _ _;change rk h k1 (f _)=_;rw [hA (rgM (c1 a t)),ih t];rfl
 . induction a with
   | zero=>intro _ _ _;rfl
   | succ a ih=>intro t _ _;change rk h k2 (f _)=_;rw [hB (rgM (c1 a t)),<- cN a t,ih (t+1),show t+1+a=t+(a+1) by omega];rfl
end
theorem q07 (h0:RP2.q5 P)
 (h1:Dart P) (H m:ℕ) (hH:1<=H) (hHm:H < m)
 (h2:∀ t < m,w8 P (H+1) (h1.straight h0 t).v) :
 ∃ (p q r:ℤ->RP2) (V:ℤ->ℤ->ℤ->(P->Q5)),
  p 0=h1.line/\(∀ t < m,V 0 (-(t:ℤ) - 1) ((t:ℤ)+1)=(h1.straight h0 t).v) /\
  (∀ i j k:ℤ,-(H:ℤ)<=i->i<=H->-(m:ℤ)<=j->j <= -1->1<=k->k<=m->i+j+k=0 ->
    V i j k∈qk P/\z3 (V i j k)/\q4 (V i j k)={p i,q j,r k}/\p i≠q j/\p i≠r k/\q j≠r k) /\
  (∀ i:ℤ,-(H:ℤ)<=i->i<=H->∃ d:Dart P,d.line=p i /\
    ∀ j k:ℤ,-(m:ℤ)<=j->j <= -1->1<=k->k<=m->i+j+k=0 ->
      let t:ℕ:=if 0<=i then (k - 1).toNat else (-j - 1).toNat;(d.straight h0 t).v=V i j k) /\
  (∀ k:ℤ,1<=k->k<=m->∃ d:Dart P,d.line=r k /\
    ∀ i j:ℤ,-(H:ℤ)<=i->i<=H->-(m:ℤ)<=j->j <= -1->i+j+k=0 ->
      let i_min:ℤ:=max (-(H:ℤ)) (1 - k);(d.straight h0 (i - i_min).toNat).v=V i j k) /\
  (∀ j:ℤ,-(m:ℤ)<=j->j <= -1->∃ d:Dart P,d.line=q j /\
    ∀ i k:ℤ,-(H:ℤ)<=i->i<=H->1<=k->k<=m->i+j+k=0 ->
      let i_min:ℤ:=max (-(H:ℤ)) (-(m:ℤ) - j);(d.straight h0 (i - i_min).toNat).v=V i j k):=by
 let st:=Dart.straight h0;let U a t:=iD (up h0) a (st t h1);let W b t:=iD (dn h0) b (st t h1);obtain ⟨ug,us,ur,u2⟩:=q1q (f:=up h0) (k1:=1) (k2:=2) h2 (upS h0) upN (λ c=>rK3 (rgV h0 (rKv 2 _▸upS h0 (R:=1) c))) upR2
 obtain ⟨dg,ds,d5,d4⟩:=q1q (f:=dn h0) (k1:=5) (k2:=4) h2 (dnS h0) dnN (fun c=>by have gu:=rgV h0 (rKv 4 _▸dnS h0 (R:=1) c);dsimp [dn];rw [<- rKa,rKm gu 3];exact rK3 gu) dnR4
 have gg (t) (ht:t < m:=by omega):=rgV h0 (h2 t ht)
 have r4 {d:D P} (g:GV d.v):op h0 (rk h0 1 d)=rk h0 4 d:=(rK3 ((rKv 1 d).symm▸g)).symm;have r5 {d:D P} (g:GV d.v):op h0 (rk h0 2 d)=rk h0 5 d:=(rK3 ((rKv 2 d).symm▸g)).symm;have l4 {d:D P} (g:GV d.v):(d.rot h0).line=(rk h0 4 d).line:=by change (rk h0 1 d).line=_;rw [<- jK (h:=h0) (rk h0 1 d),r4 g]
 have l5 {d:D P} (g:GV d.v):(rk h0 2 d).line=(rk h0 5 d).line:=by rw [<- jK (h:=h0) (rk h0 2 d),r5 g]
 let p (i:ℤ):=if 0<=i then (U i.toNat 0).line else (W (-i).toNat 0).line;let q (j:ℤ):=(rk h0 2 (st (-j - 1).toNat h1)).line;let r (k:ℤ):=((st (k - 1).toNat h1).rot h0).line;let V (i j k:ℤ):=if 0<=i then (U i.toNat (k - 1).toNat).v else (W (-i).toNat (-j - 1).toNat).v;refine ⟨p,q,r,V,by simp [p,U,iD,st,Dart.straight],fun t _=>by simp [V,U,iD,st],?_,?_,?_,?_⟩
 . intro i j k h6 h5 h7 h9 h8 ha h4
   have fin {d:D P} (gv:GV d.v) (hp:d.line=p i) (hb:(d.rot h0).line=r k) (hc:(rk h0 2 d).line=q j) :
    d.v∈qk P/\GV d.v/\q4 d.v={p i,q j,r k}/\p i≠q j/\p i≠r k/\q j≠r k:=by
    have h3:=g3L (h:=h0) gv;rw [hp,hb,hc] at h3;exact ⟨d.hv,gv,by rw [h3.1];ext z;simp [or_comm],h3.2.2.1,h3.2.1,h3.2.2.2.symm⟩
   by_cases i0:0<=i
   . dsimp [V];rw [if_pos i0];set a:=i.toNat;set t:=(k - 1).toNat
     exact fin (rgV h0 (ug a t)) (by dsimp [p,U,st];rw [if_pos i0,us a t,sL h0];rfl)
      (by dsimp [U,st,r];change (rk h0 1 _).line=_;rw [ur a t,sL h0];rfl)
      (by dsimp [U,st,q];rw [u2 a t,sL h0,show t+a=(-j - 1).toNat by omega])
   . dsimp [V];rw [if_neg i0];set b:=(-i).toNat;set t:=(-j - 1).toNat;have gv:=rgV h0 (dg b t)
     exact fin gv (by dsimp [p,W,st];rw [if_neg i0,ds b t,sL h0];rfl)
      (by rw [l4 gv];dsimp [W,st,r];rw [d4 b t,sL h0,<- l4 (gg (t+b)),show t+b=(k - 1).toNat by omega])
      (by rw [l5 gv];dsimp [W,st,q];rw [d5 b t,sL h0,<- l5 (gg t)])
 . intro i h6 h5;by_cases i0:0<=i
   . exact ⟨U i.toNat 0,by simp [p,i0],fun j k _ _ _ _ _=>by dsimp [V,U,st,Dart.straight];rw [if_pos i0,if_pos i0,<- us i.toNat (k - 1).toNat]⟩
   . exact ⟨W (-i).toNat 0,by simp [p,i0],fun j k _ _ _ _ _=>by dsimp [V,W,st,Dart.straight];rw [if_neg i0,if_neg i0,<- ds (-i).toNat (-j - 1).toNat]⟩
 . intro k h8 ha;set t0:=(k - 1).toNat;set dr:=rk h0 1 (st t0 h1);set bm:=min H t0
   refine ⟨op h0 (st bm (op h0 dr)),by rw [jK,sL h0,jK];rfl,fun i j h6 h5 h7 h9 h4=>?_⟩
   dsimp only;by_cases i0:0<=i
   . rw [show (i - max (-(H:ℤ)) (1 - k)).toNat=bm+i.toNat by omega,q1f];dsimp [V,U,dr,st];rw [if_pos i0,<- ur i.toNat t0,rKv]
   . rw [show (i - max (-(H:ℤ)) (1 - k)).toNat=bm - (-i).toNat by omega,q0p h0 dr bm (-i).toNat (by omega)]
     dsimp [V,W,st];rw [if_neg i0];change (Dart.straight h0 (-i).toNat (op h0 dr)).v=_;rw [r4 (gg t0),show t0=(-j - 1).toNat+(-i).toNat by omega,<- d4 (-i).toNat (-j - 1).toNat,rKv]
 . intro j h7 h9;set s:=(-j - 1).toNat;set dq:=rk h0 2 (st s h1);set bm:=min H (m - 1 - s)
   refine ⟨op h0 (st bm (op h0 dq)),by rw [jK,sL h0,jK],fun i k h6 h5 h8 ha h4=>?_⟩
   dsimp only;by_cases i0:0<=i
   . rw [show (i - max (-(H:ℤ)) (-(m:ℤ) - j)).toNat=bm+i.toNat by omega,q1f];dsimp [V,U,dq,st];rw [if_pos i0]
     rw [show s=(k - 1).toNat+i.toNat by omega,<- u2 i.toNat (k - 1).toNat,rKv]
   . rw [show (i - max (-(H:ℤ)) (-(m:ℤ) - j)).toNat=bm - (-i).toNat by omega,q0p h0 dq bm (-i).toNat (by omega)]
     dsimp [V,W,st];rw [if_neg i0];change (Dart.straight h0 (-i).toNat (op h0 dq)).v=_;rw [r5 (gg s),<- d5 (-i).toNat s,rKv]
end
end Grid
end E_
end
section
open scoped BigOperators Classical
open Finset
namespace E_
open RP2
structure IrredCurve where
 deg:ℕ
 poly:Q6 (Fin 3) Q3
 hdeg:deg=1\/deg=2\/deg=3
 hhom:poly.IsHomogeneous deg
 hirr:Irreducible poly
def IrredCurve.mem (C:IrredCurve) (p:RP2):Prop:=RP2.qf C.poly p
namespace M3i
abbrev F:=Q7
abbrev IC:=IrredCurve
abbrev NC:=q5
alias As:=Associated
abbrev VR:=qf
abbrev lD:=kG
abbrev lP:=qJ
alias fH:=k4
alias lI:=jM
alias eD:=kI
alias o1:=Or.inl
alias o2:=Or.inr
alias rl:=Or.resolve_left
alias e2:=mem_of_mem_erase
alias im:=mem_image_of_mem
alias clc:=card_le_card
alias m1s:=mem_singleton_self
alias mis:=mem_insert_self
alias mio:=mem_insert_of_mem
alias ma:=mem_attach
alias cfl:=card_filter_le
alias cul:=card_union_le
alias cil:=card_image_le
alias mr:=Nat.mul_le_mul_right
alias ml:=Nat.mul_le_mul_left
alias mm:=Nat.mul_le_mul
alias mc:=Nat.le_of_mul_le_mul_right
alias sls:=sum_le_sum
alias fs:=filter_subset
alias ala:=Nat.add_le_add
alias cbi:=card_biUnion_le
alias swH:=w9
alias feq:=filter_eq_empty_iff
alias cfa:=card_filter_add_card_filter_not
alias sfa:=sum_filter_add_sum_filter_not
alias nne:=nonempty_iff_ne_empty
alias dsl:=Dart.straight_line
alias msl:=qU
alias c3:=card_le_three
alias cem:=card_erase_of_mem
alias ⟨mf,_⟩:=mem_filter
alias ⟨mI,mIm⟩:=mem_image
alias ⟨mB,_⟩:=mem_biUnion
alias ⟨mu,_⟩:=mem_union
alias ⟨mi,_⟩:=mem_insert
alias ⟨m1,_⟩:=mem_singleton
alias ⟨cI,_⟩:=mem_Icc
alias ⟨iO,_⟩:=mem_Ico
alias ⟨mR,_⟩:=mem_range
alias ⟨cp1,cp2⟩:=card_pos
alias ⟨dl1,dl2⟩:=disjoint_left
alias ⟨mC,mCm⟩:=mem_coe
lemma o21 {a b c:Prop} (h:b):a\/b\/c:=o2 (o1 h)
lemma o22 {a b c:Prop} (h:c):a\/b\/c:=o2 (o2 h)
lemma f1 {a} {s:F a} {p:a->Prop} [DecidablePred p] {x} (h:x∈s.filter p):x∈s:=(mf h).1
lemma f2 {a} {s:F a} {p:a->Prop} [DecidablePred p] {x} (h:x∈s.filter p):p x:=(mf h).2
lemma fm {a} {s:F a} {p:a->Prop} [DecidablePred p] {x} (h1:x∈s) (h2:p x):x∈s.filter p:=QG.mpr ⟨h1,h2⟩
lemma e1 {a} [DecidableEq a] {s:F a} {u x:a} (h:x∈s.erase u):x≠u:=(QO.mp h).1
lemma em {a} [DecidableEq a] {s:F a} {u x:a} (h1:x≠u) (h2:x∈s):x∈s.erase u:=QO.mpr ⟨h1,h2⟩
lemma bu {a b} [DecidableEq b] {s:F a} {f:a->F b} {x y} (h1:x∈s) (h2:y∈f x):y∈s.biUnion f:=QV.mpr ⟨x,h1,h2⟩
lemma lp1 {P:F RP2} {l x:RP2} (h:x∈lP P l):x∈P:=(mf h).1
lemma lp2 {P:F RP2} {l x:RP2} (h:x∈lP P l):inc x l:=(mf h).2
lemma ul {a} [DecidableEq a] {s t:F a} {x} (h:x∈s):x∈s∪t:=QK t h
lemma ur {a} [DecidableEq a] {s t:F a} {x} (h:x∈t):x∈s∪t:=QL s h
lemma m2 {a} [DecidableEq a] {x u v:a} (h:x∈({u,v}:F a)):x=u\/x=v:=by simpa using h
lemma m3 {a} [DecidableEq a] {x u v w:a} (h:x∈({u,v,w}:F a)):x=u\/x=v\/x=w:=by simpa[or_assoc]using h
lemma cIm {a b x:Int} (h:a<=x/\x<=b:=by split_ands<;>omega):x∈Icc a b:=mem_Icc.mpr h
lemma iOm {a b x:Nat} (h:a<=x/\x<b:=by split_ands<;>omega):x∈Ico a b:=mem_Ico.mpr h
lemma mRm {n x:Nat} (h:x<n:=by omega):x∈range n:=mem_range.mpr h
lemma cia {a b} [DecidableEq b] {s:F a} {p:a->Prop} [DecidablePred p] {f:(s.filter p)->b}:#((s.filter p).attach.image f)<=#s:=cil.trans (by rw[card_attach];exact cfl _ _)
lemma q2 {K} (hK:1<=K) (a b p q:Nat) (h:a<=b:=by omega) (hp:p<=q:=by omega):2^a*K^p<=2^b*K^q:=mm (Nat.pow_le_pow_right (by omega) h) (Nat.pow_le_pow_right hK hp)
lemma sw3 {P:F RP2} {l a b c:RP2} (h:lP P l={a,b,c}):lP P l={a,c,b}:=by rw[h];ext x;simp[or_comm]
lemma buC {a b} [DecidableEq b] {s:F a} {t:F b} {f:a->F b} {k:Nat} (hs:t⊆s.biUnion f) (hk:∀x∈s,#(f x)<=k):#t<=#s*k:=
 (clc hs).trans (cbi.trans ((sls hk).trans (by rw[X2,Xl])))
lemma qmul {a b c d e:Nat} (h:a*b<=c*(b+d)*b+e*a) (h1:4*e<=b) (h2:4*c*d<=b) (hb:0<b):3*a<=(4*c+1)*b:=by
 have h4:=ml 4 h;have h2':=mr b h2;have h1':=mr a h1;have:b*a=a*b:=XA b a;have:4*(c*(b+d)*b+e*a)=4*c*b*b+(4*c*d)*b+(4*e)*a:=by ring
 have:4*(a*b)=(3*a)*b+a*b:=by ring
 have:4*c*b*b+b*b=((4*c+1)*b)*b:=by ring
 exact mc (by omega) hb
lemma leq {x y a b:RP2} (h:x≠y) (h1:inc x a) (h2:inc y a) (h3:inc x b) (h4:inc y b):a=b:=
 jv h ((wY _ _).mp h1) ((wY _ _).mp h2) ((wY _ _).mp h3) ((wY _ _).mp h4)
lemma lp3 {P:F RP2} {l a b c:RP2} (h:lP P l={a,b,c}):(a∈P/\b∈P/\c∈P)/\inc a l/\inc b l/\inc c l:=by
 have m:∀x∈({a,b,c}:F RP2),x∈P/\inc x l:=fun x hx=>by rw[<-h]at hx;exact mf hx
 exact⟨⟨(m a (by simp)).1,(m b (by simp)).1,(m c (by simp)).1⟩,(m a (by simp)).2,(m b (by simp)).2,(m c (by simp)).2⟩
lemma dinc {P:F RP2} (d:Dart P):inc d.line (z9 d.v d.hv):=by
 have h:d.line∈q4 d.v:=zm d.hle (by rw[qL d.heE,<-Dart.line];exact m1s _);rw[qo d.hv]at h;exact lp2 h
lemma dbnd (C:IC):1<=C.deg/\C.deg<=3:=by rcases C.hdeg with h|h|h<;>omega
def oL (l:RP2):IC:=⟨1,jf l,o1 rfl,zs l,lI (zs l) (ku l)⟩
lemma moL (l p:RP2):(oL l).mem p↔inc p l:=by simp[IrredCurve.mem,oL,jF]
lemma exL {C:IC} (h:C.deg=1):∃l:RP2,∀p,C.mem p↔inc p l:=fH (h▸C.hhom) C.hirr.ne_zero
lemma mAs {A B:IC} (ha:As A.poly B.poly) (p:RP2):A.mem p↔B.mem p:=by
 rcases ha with⟨u,hu⟩;have hn:MvPolynomial.eval p.rep (u:Q6 (Fin 3) Q3)≠0:=λ h0=>by
  have h1:=Q9 (MvPolynomial.eval p.rep) (Units.mul_inv u);simp only[Xw,map_one,h0,Xy]at h1;exact zero_ne_one h1
 simp only[IrredCurve.mem,qf,<-hu,Xw,X8,hn,or_false]
lemma dAs {A B:IC} (ha:As A.poly B.poly):A.deg=B.deg:=by
 rcases ha with⟨u,hu⟩;have h0:=(zE B.hhom B.hirr.ne_zero ⟨A.poly,by rw[<-hu,XA]⟩).choose_spec.2;have hm:=A.hhom.mul ((zL h0 u.ne_zero).mp u.isUnit▸h0);rw[hu,XE]at hm;have⟨m,hmS⟩:=MvPolynomial.support_nonempty.mpr B.hirr.ne_zero;exact (hm (MvPolynomial.mem_support_iff.mp hmS)).symm.trans (B.hhom (MvPolynomial.mem_support_iff.mp hmS))
lemma oLne {C:IC} {l:RP2} (h:C.deg≠1):¬As (oL l).poly C.poly:=λ ha=>h ((dAs ha).symm.trans rfl)
lemma bzI {A B:IC} (h0:¬As A.poly B.poly) (S:F RP2) (h1:∀p∈S,A.mem p) (h2:∀p∈S,B.mem p):#S<=A.deg*B.deg:=
 wj A.poly B.poly A.deg B.deg A.hhom B.hhom A.hirr B.hirr.ne_zero
  (fun⟨_,hq⟩=>h0 (B.hirr.isUnit_or_isUnit hq|>.elim (λ h=>(A.hirr.not_isUnit h).elim) λ h=>⟨h.unit,hq.symm⟩)) S h1 h2
lemma no3C {C:IC} (h2:C.deg=2) {l a b c:RP2} (h5:a≠b) (h4:a≠c) (h1:b≠c)
  (ha:inc a l) (hb:inc b l) (hc:inc c l) (hCa:C.mem a) (hCb:C.mem b) (hCc:C.mem c):False:=by
 have h3:=oLne (l:=l) (by omega:C.deg≠1);have h0:=bzI h3 {a,b,c} (fun x hx=>by rcases m3 hx with rfl|rfl|rfl<;>exact (moL l _).mpr (by assumption)) (fun x hx=>by rcases m3 hx with rfl|rfl|rfl<;>assumption);have hc:#({a,b,c}:F RP2)=3:=by rw[Qs,Qv h1];simp[h5,h4]
 simp only[oL,h2,hc]at h0;omega
lemma fac3 {P:Q6 (Fin 3) Q3} (hF:P.IsHomogeneous 3) (h5:P≠0):∃S:F IC,#S<=3/\∀p:RP2,VR P p↔∃C∈S,C.mem p:=by
 rcases wU hF h5 with hI|⟨L,Q,hL,hQ,h4,h6,rfl⟩|⟨L1,L2,L3,h1,h2,h3,h0,h8,h7,rfl⟩
 . exact⟨{⟨3,P,o22 rfl,hF,hI⟩},by simp,fun p=>by simp[IrredCurve.mem]⟩
 . exact⟨{⟨1,L,o1 rfl,hL,lI hL h4⟩,⟨2,Q,o21 rfl,hQ,h6⟩},card_le_two.trans (by decide),fun p=>by simp[IrredCurve.mem,qf]⟩
 . exact⟨{⟨1,L1,o1 rfl,h1,lI h1 h0⟩,⟨1,L2,o1 rfl,h2,lI h2 h8⟩,⟨1,L3,o1 rfl,h3,lI h3 h7⟩},c3,fun p=>by simp[IrredCurve.mem,qf,or_assoc]⟩
lemma q1r (S:F IC):∃D:F IC,D⊆S/\(∀A∈D,∀B∈D,A≠B->¬As A.poly B.poly)/\(∀C∈S,∃E∈D,As C.poly E.poly):=by
 induction S using Finset.induction_on with
 | empty=>exact⟨∅,subset_rfl,by simp,by simp⟩
 | insert C S _ ih=>
  have⟨D,hs,hp,hc⟩:=ih;by_cases h:∃E∈D,As C.poly E.poly
  . exact⟨D,hs.trans (subset_insert _ _),hp,λ x hx=>(mi hx).elim (·▸h) (hc x)⟩
  . push Not at h;refine⟨insert C D,insert_subset_insert C hs,λ A hA B hB hn=>?_,λ x hx=>?_⟩
    . rcases mi hA with rfl|h0<;>rcases mi hB with rfl|h1;exact (hn rfl).elim;exact h B h1;exact λ ha=>h A h0 ha.symm;exact hp A h0 B h1 hn
    . rcases mi hx with rfl|h2;exact⟨_,mis _ _,Associated.refl _⟩;have⟨E,hE,ha⟩:=hc x h2;exact⟨E,mio hE,ha⟩
lemma pSum {P:F RP2} {p:RP2} {S:F (F RP2)} (hp:p∈P) (hd:(S:Set (F RP2)).PairwiseDisjoint id)
  (hc:∀q∈P,q≠p->∃A∈S,q∈A) (hs:∀A∈S,A⊆P.erase p) (Q:RP2->Prop) [DecidablePred Q] (hQ:Q p):#(P.filter Q)=1+∑A∈S,#(A.filter Q):=by
 have h1:(P.filter Q).erase p=S.biUnion (·.filter Q):=by ext q;simp only[QO,QG,QV];exact⟨fun⟨n,a,b⟩=>let⟨A,hA,qA⟩:=hc q a n;⟨A,hA,qA,b⟩,fun⟨A,hA,qA,b⟩=>let⟨n,a⟩:=QO.mp (hs A hA qA);⟨n,a,b⟩⟩
 have h2:=cem (fm hp hQ);have h3:1<=#(P.filter Q):=cp2 ⟨p,fm hp hQ⟩;have h0:(S:Set (F RP2)).PairwiseDisjoint (·.filter Q):=λ A hA B hB h=>Disjoint.mono (fs _ _) (fs _ _) (hd hA hB h);rw[h1,card_biUnion h0]at h2;omega
abbrev TD (H m:Nat) (i j k:Int):Prop:=-(H:Int)<=i/\i<=H/\-(m:Int)<=j/\j<=-1/\1<=k/\k<=m/\i+j+k=0
structure TG (H m:Nat) where
 p:Int->RP2
 q:Int->RP2
 r:Int->RP2
 L:Int->Int->Int->RP2
 hinc:∀{i j k},TD H m i j k->inc (p i) (L i j k)/\inc (q j) (L i j k)/\inc (r k) (L i j k)/\p i≠q j/\p i≠r k/\q j≠r k
 hi:∀{i j k j' k'},TD H m i j k->TD H m i j' k'->j≠j'->-2<=j-j'/\j-j'<=2->L i j k≠L i j' k'
 hj:∀{i j k i' k'},TD H m i j k->TD H m i' j k'->i≠i'->-2<=i-i'/\i-i'<=2->L i j k≠L i' j k'
 hk:∀{i j k i' j'},TD H m i j k->TD H m i' j' k->i≠i'->-2<=i-i'/\i-i'<=2->L i j k≠L i' j' k
abbrev GPts {H m} (G:TG H m):F RP2:=((Icc (-(H:Int)) H).image G.p)∪((Icc (-(m:Int)) (-1)).image G.q)∪((Icc (1:Int) m).image G.r)
lemma TG.inc {H m} (G:TG H m) (i j k:Int) (h:TD H m i j k:=by split_ands<;>omega):
 inc (G.p i) (G.L i j k)/\inc (G.q j) (G.L i j k)/\inc (G.r k) (G.L i j k)/\G.p i≠G.q j/\G.p i≠G.r k/\G.q j≠G.r k:=G.hinc h
lemma TG.ni {H m} (G:TG H m) {i j k j' k'} (e:G.L i j k=G.L i j' k')
 (h:TD H m i j k/\TD H m i j' k'/\j≠j'/\-2<=j-j'/\j-j'<=2:=by split_ands<;>omega):False:=G.hi h.1 h.2.1 h.2.2.1 h.2.2.2 e
lemma TG.nj {H m} (G:TG H m) {i j k i' k'} (e:G.L i j k=G.L i' j k')
 (h:TD H m i j k/\TD H m i' j k'/\i≠i'/\-2<=i-i'/\i-i'<=2:=by split_ands<;>omega):False:=G.hj h.1 h.2.1 h.2.2.1 h.2.2.2 e
lemma TG.nk {H m} (G:TG H m) {i j k i' j'} (e:G.L i j k=G.L i' j' k)
 (h:TD H m i j k/\TD H m i' j' k/\i≠i'/\-2<=i-i'/\i-i'<=2:=by split_ands<;>omega):False:=G.hk h.1 h.2.1 h.2.2.1 h.2.2.2 e
abbrev hexP {H m} (G:TG H m) (i j k:Int):Fin 3->Fin 3->RP2:=λ a b=>match a,b with
 | 0,0=>G.p i | 0,1=>G.q (j-1) | 0,2=>G.r (k+1) | 1,0=>G.r (k-1) | 1,1=>G.p (i+1) | 1,2=>G.q j | 2,0=>G.q (j+1) | 2,1=>G.r k | 2,2=>G.p (i-1)
lemma hxC {H m:Nat} (G:TG H m) (i j k:Int) (C:Q6 (Fin 3) Q3) (hC:C.IsHomogeneous 3) (a0 b0:Fin 3)
  (h3:∀a b,¬(a=a0/\b=b0)->VR C (hexP G i j k a b))
  (hb:i+j+k=0/\-(H:Int)<=i-1/\i+1<=H/\-(m:Int)<=j-1/\j+1<=-1/\1<=k-1/\k+1<=m:=by split_ands<;>omega):VR C (hexP G i j k a0 b0):=by
 set P:=hexP G i j k;rcases hb with⟨_,_,_,_,_,_,_⟩;let L1:Fin 3->RP2:=![G.L i (j-1) (k+1),G.L (i+1) j (k-1),G.L (i-1) (j+1) k];let L2:Fin 3->RP2:=![G.L i (j+1) (k-1),G.L (i+1) (j-1) k,G.L (i-1) j (k+1)];have h1:∀a b,inc (P a b) (L1 a):=fun a b=>by fin_cases a<;>fin_cases b<;>dsimp[P,L1]<;>first|exact (G.inc _ _ _).1|exact (G.inc _ _ _).2.1|exact (G.inc _ _ _).2.2.1
 have h2:∀a b,inc (P a b) (L2 b):=fun a b=>by fin_cases a<;>fin_cases b<;>dsimp[P,L2]<;>first|exact (G.inc _ _ _).1|exact (G.inc _ _ _).2.1|exact (G.inc _ _ _).2.2.1
 have h0:∀a b,L1 a≠L2 b:=fun a b e=>by fin_cases a<;>fin_cases b<;>dsimp[L1,L2]at e<;>first|exact G.ni e|exact G.nj e|exact G.nk e
 let p1 {a b} (h:G.p a=G.p b) (hb:i-1<=a/\a<=i+1/\i-1<=b/\b<=i+1/\a≠b:=by split_ands<;>omega):False:=
  have⟨_,_,_,_,_⟩:=hb;have⟨a1,a2,_,a4,_,_⟩:=G.inc a j (-a-j);have⟨b1,b2,_⟩:=G.inc b j (-b-j);G.nj (leq a4 a1 a2 (h▸b1) b2)
 let q1 {a b} (h:G.q a=G.q b) (hb:j-1<=a/\a<=j+1/\j-1<=b/\b<=j+1/\a≠b:=by split_ands<;>omega):False:=
  have⟨_,_,_,_,_⟩:=hb;have⟨a1,a2,_,a4,_,_⟩:=G.inc i a (-i-a);have⟨b1,b2,_⟩:=G.inc i b (-i-b);G.ni (leq a4 a1 a2 b1 (h▸b2))
 let r1 {a b} (h:G.r a=G.r b) (hb:k-1<=a/\a<=k+1/\k-1<=b/\b<=k+1/\a≠b:=by split_ands<;>omega):False:=
  have⟨_,_,_,_,_⟩:=hb;have⟨a1,_,a3,_,a5,_⟩:=G.inc i (-i-a) a;have⟨b1,_,b3,_⟩:=G.inc i (-i-b) b;G.ni (leq a5 a1 a3 b1 (h▸b3))
 let pq {a b} (h:G.p a=G.q b) (hb:i-1<=a/\a<=i+1/\j-1<=b/\b<=j+1:=by split_ands<;>omega):False:=by
  rcases hb with⟨_,_,_,_⟩;by_cases hc:k-1<=-a-b/\-a-b<=k+1;exact (G.inc a b (-a-b)).2.2.2.1 h;have⟨a1,a2,a3,_,a5,_⟩:=G.inc (i+1) (j-1) k;have⟨b1,b2,b3,_,b5,_⟩:=G.inc (i-1) (j+1) k;rcases (by omega:(a=i+1/\b=j+1)\/(a=i-1/\b=j-1)) with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact G.nk (leq a5 a1 a3 (h▸b2) b3);exact G.nk (leq b5 b1 b3 (h▸a2) a3)
 let pr {a b} (h:G.p a=G.r b) (hb:i-1<=a/\a<=i+1/\k-1<=b/\b<=k+1:=by split_ands<;>omega):False:=by
  rcases hb with⟨_,_,_,_⟩;by_cases hc:j-1<=-a-b/\-a-b<=j+1;exact (G.inc a (-a-b) b).2.2.2.2.1 h;have⟨a1,a2,a3,a4,_⟩:=G.inc (i+1) j (k-1);have⟨b1,b2,b3,b4,_⟩:=G.inc (i-1) j (k+1);rcases (by omega:(a=i+1/\b=k+1)\/(a=i-1/\b=k-1)) with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact G.nj (leq a4 a1 a2 (h▸b3) b2);exact G.nj (leq b4 b1 b2 (h▸a3) a2)
 let qr {a b} (h:G.q a=G.r b) (hb:j-1<=a/\a<=j+1/\k-1<=b/\b<=k+1:=by split_ands<;>omega):False:=by
  rcases hb with⟨_,_,_,_⟩;by_cases hc:i-1<=-a-b/\-a-b<=i+1;exact (G.inc (-a-b) a b).2.2.2.2.2 h;have⟨a1,a2,a3,a4,_⟩:=G.inc i (j+1) (k-1);have⟨b1,b2,b3,b4,_⟩:=G.inc i (j-1) (k+1);rcases (by omega:(a=j+1/\b=k+1)\/(a=j-1/\b=k-1)) with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact G.ni (leq a4.symm a2 a1 (h▸b3) b1);exact G.ni (leq b4.symm b2 b1 (h▸a3) a1)
 have hd:∀a b c d,P a b=P c d->a=c/\b=d:=λ a b c d h=>by
  fin_cases a<;>fin_cases b<;>fin_cases c<;>fin_cases d<;>dsimp[P]at h<;>first|exact⟨rfl,rfl⟩|exact (p1 h).elim|exact (q1 h).elim|exact (r1 h).elim|exact (pq h).elim|exact (pq h.symm).elim|exact (pr h).elim|exact (pr h.symm).elim|exact (qr h).elim|exact (qr h.symm).elim
 let s:=Equiv.swap a0 (2:Fin 3);let t:=Equiv.swap b0 (2:Fin 3);simpa[s,t]using q09 (L1∘s) (L2∘t) (λ a b=>P (s a) (t b)) (λ _ _=>h0 _ _) (λ _ _=>h1 _ _) (λ _ _=>h2 _ _)
  (λ _ _ _ _ h=>let⟨u,v⟩:=hd _ _ _ _ h;⟨s.injective u,t.injective v⟩) C hC
  (fun a b hn=>h3 (s a) (t b) fun⟨u,v⟩=>hn ⟨by simpa[s]using Q9 s u,by simpa[t]using Q9 t v⟩)
lemma triC {H m:Nat} (hH:2<=H) (hHm:H+2<=m) (G:TG H m):
  ∃F:Q6 (Fin 3) Q3,F≠0/\F.IsHomogeneous 3/\(∀i:Int,-(H:Int)<=i->i<=H->VR F (G.p i))/\(∀j:Int,-(m:Int)<=j->j<=-1->VR F (G.q j))/\(∀k:Int,1<=k->k<=m->VR F (G.r k)):=by
 have⟨F,hF0,hFh,h9⟩:=jS ![G.p (-1),G.p 0,G.p 1,G.p 2,G.q (-3),G.q (-2),G.q (-1),G.r 1,G.r 2];have pm1:=h9 0;have p0:=h9 1;have p1:=h9 2;have p2:=h9 3;have qm3:=h9 4;have qm2:=h9 5;have qm1:=h9 6;have r1:=h9 7;have r2:=h9 8;have r3:VR F (G.r 3):=by
  apply hxC G 0 (-2) 2 F hFh 0 2;intro a b h;match a,b with
  | 0,0=>exact p0 | 0,1=>exact qm3 | 0,2=>exact (h ⟨rfl,rfl⟩).elim | 1,0=>exact r1 | 1,1=>exact p1 | 1,2=>exact qm2 | 2,0=>exact qm1 | 2,1=>exact r2 | 2,2=>exact pm1
 have h4:∀k:Nat,3<=k->k<=m->(∀t:Int,-(k:Int)<=t->t<=-1->VR F (G.q t))/\(∀t:Int,1<=t->t<=k->VR F (G.r t)):=by
  intro k hk hkm;induction k with
  | zero=>omega
  | succ n ih=>
   by_cases hn:n<3
   . have:n=2:=by omega
     subst this;exact⟨fun t _ _=>by interval_cases t<;>assumption,fun t _ _=>by interval_cases t<;>assumption⟩
   . have⟨iq,ir⟩:=ih (by omega) (by omega)
     let q' (t:Int) (h:-(n:Int)<=t/\t<=-1:=by split_ands<;>omega):=iq t h.1 h.2;let r' (t:Int) (h:1<=t/\t<=n:=by split_ands<;>omega):=ir t h.1 h.2;have h3:VR F (G.q (-(n:Int)-1)):=by
      apply hxC G 1 (-(n:Int)) ((n:Int)-1) F hFh 0 1;intro a b h;match a,b with
      | 0,0=>exact p1 | 0,1=>exact (h ⟨rfl,rfl⟩).elim | 0,2=>exact r' _ | 1,0=>exact r' _
      | 1,1=>exact p2 | 1,2=>exact q' _ | 2,0=>exact q' _ | 2,1=>exact r' _ | 2,2=>exact p0
     have h6:VR F (G.r ((n:Int)+1)):=by
      apply hxC G 0 (-(n:Int)) n F hFh 0 2;intro a b h;match a,b with
      | 0,0=>exact p0 | 0,1=>exact h3 | 0,2=>exact (h ⟨rfl,rfl⟩).elim | 1,0=>exact r' _
      | 1,1=>exact p1 | 1,2=>exact q' _ | 2,0=>exact q' _ | 2,1=>exact r' _ | 2,2=>exact pm1
     exact⟨λ t _ _=>if e:t=-(n:Int)-1 then e▸h3 else q' t,λ t _ _=>if e:t=(n:Int)+1 then e▸h6 else r' t⟩
 have⟨hq,hr⟩:=h4 m (by omega) le_rfl;let Q (t:Int) (h:-(m:Int)<=t/\t<=-1:=by split_ands<;>omega):=hq t h.1 h.2;let R (t:Int) (h:1<=t/\t<=m:=by split_ands<;>omega):=hr t h.1 h.2;have h7:∀a:Nat,a<=H->VR F (G.p a):=fun a ha=>by
  induction a using Nat.strong_induction_on with
  | h n ih=>
   by_cases hn:n<=2;interval_cases n<;>assumption;have h0:VR F (G.p ((n:Int)-1+1)):=by
    apply hxC G ((n:Int)-1) (-(n:Int)-1) 2 F hFh 1 1;intro a b h;match a,b with
    | 0,0=>convert ih (n-1) (by omega) (by omega) using 2;omega
    | 0,1=>exact Q _ | 0,2=>exact R _ | 1,0=>exact R _ | 1,1=>exact (h ⟨rfl,rfl⟩).elim | 1,2=>exact Q _ | 2,0=>exact Q _ | 2,1=>exact R _
    | 2,2=>convert ih (n-2) (by omega) (by omega) using 2;omega
   rwa[sub_add_cancel]at h0
 have h5:∀b:Nat,b<=H->VR F (G.p (-(b:Int))):=λ b hb=>by
  induction b using Nat.strong_induction_on with
  | h n ih=>
   by_cases hn:n<=1;interval_cases n<;>simpa using ‹_›;have h0:VR F (G.p (-(n:Int)+1-1)):=by
    apply hxC G (-(n:Int)+1) (-2) ((n:Int)+1) F hFh 2 2;intro a b h;match a,b with
    | 0,0=>convert ih (n-1) (by omega) (by omega) using 2;omega
    | 0,1=>exact Q _ | 0,2=>exact R _ | 1,0=>exact R _
    | 1,1=>convert ih (n-2) (by omega) (by omega) using 2;omega
    | 1,2=>exact Q _ | 2,0=>exact Q _ | 2,1=>exact R _ | 2,2=>exact (h ⟨rfl,rfl⟩).elim
   rwa[add_sub_cancel_right]at h0
 refine⟨F,hF0,hFh,fun i h1 h2=>?_,hq,hr⟩;by_cases hi:0<=i;convert h7 i.toNat (by omega) using 2;omega;convert h5 (-i).toNat (by omega) using 2;omega
lemma triD {L m:Nat} (hL:10<=L) (hm:10*L<=m) (G:TG (2*L) m)
 (hJ:∀a b:Int,-(2*L:Int)<=a->a<=2*L->-(2*L:Int)<=b->b<=2*L->G.p a=G.p b->a=b)
 (hN:∀a b:Int,-(m:Int)<=a->a<=-1->-(m:Int)<=b->b<=-1->G.q a=G.q b->a=b)
 (hh:∀a b:Int,1<=a->a<=m->1<=b->b<=m->G.r a=G.r b->a=b)
 (hz:∀j k:Int,-(m:Int)<=j->j<=-1->1<=k->k<=m->G.q j≠G.r k)
 (hD:∀{i1 j1 k1 i2 j2 k2},TD (2*L) m i1 j1 k1->TD (2*L) m i2 j2 k2->G.L i1 j1 k1=G.L i2 j2 k2->i1=i2/\j1=j2/\k1=k2):
 ∃S:F IC,1<=#S/\(∑C∈S,C.deg)<=3/\(∀x∈GPts G,∃C∈S,C.mem x)/\(∀C∈S,L<=#((GPts G).filter C.mem)):=by
 set G0:=GPts G;let M:Int:=2*L;let p:=G.p;let q:=G.q;let r:=G.r;have⟨F,hF0,hFh,hFp,hFq,hFr⟩:=triC (H:=2*L) (m:=m) (by omega) (by omega) G;have fG:∀x∈G0,VR F x:=fun x hx=>by simp only[G0,GPts,QJ,QH,mem_Icc]at hx;rcases hx with (⟨i,⟨a,b⟩,rfl⟩|⟨j,⟨a,b⟩,rfl⟩)|⟨k,⟨a,b⟩,rfl⟩;exact hFp i a b;exact hFq j a b;exact hFr k a b
 let pM (i:Int) (h:-M<=i/\i<=M:=by split_ands<;>omega):p i∈G0:=ul (ul (im p (cIm h)));let qM (j:Int) (h:-(m:Int)<=j/\j<=-1:=by split_ands<;>omega):q j∈G0:=ul (ur (im q (cIm h)));let rM (k:Int) (h:1<=k/\k<=m:=by split_ands<;>omega):r k∈G0:=ur (im r (cIm h));let pi {a b} (e:p a=p b) (h:-M<=a/\a<=M/\-M<=b/\b<=M:=by split_ands<;>omega):=hJ a b h.1 h.2.1 h.2.2.1 h.2.2.2 e;let qi {a b} (e:q a=q b) (h:-(m:Int)<=a/\a<=-1/\-(m:Int)<=b/\b<=-1:=by split_ands<;>omega):=hN a b h.1 h.2.1 h.2.2.1 h.2.2.2 e;let ri {a b} (e:r a=r b) (h:1<=a/\a<=m/\1<=b/\b<=m:=by split_ands<;>omega):=hh a b h.1 h.2.1 h.2.2.1 h.2.2.2 e;let qr {j k} (e:q j=r k) (h:-(m:Int)<=j/\j<=-1/\1<=k/\k<=m:=by split_ands<;>omega):False:=hz j k h.1 h.2.1 h.2.2.1 h.2.2.2 e;let li {i1 j1 k1 i2 j2 k2} (e:G.L i1 j1 k1=G.L i2 j2 k2) (d:TD (2*L) m i1 j1 k1/\TD (2*L) m i2 j2 k2:=by split_ands<;>omega):=hD d.1 d.2 e;let gL (P:RP2->Prop) (a b:Int) (f:Int->RP2) (hi:∀x y,a<=x->x<=b->a<=y->y<=b->f x=f y->x=y) (hf:∀t,a<=t->t<=b->f t∈G0/\P (f t)) (hab:b+1-a=L:=by omega):L<=#(G0.filter P):=
  (show L=#(Icc a b) by simp[Int.card_Icc];omega).trans_le<|(Qm fun x hx y hy=>hi x y (cI hx).1 (cI hx).2 (cI hy).1 (cI hy).2).symm.trans_le<|
  clc fun x hx=>by obtain⟨t,ht,rfl⟩:=mI hx;exact fm (hf t (cI ht).1 (cI ht).2).1 (hf t (cI ht).1 (cI ht).2).2
 let el (l:RP2) {i j k} (h:(inc (p i) l/\inc (q j) l)\/(inc (p i) l/\inc (r k) l)\/(inc (q j) l/\inc (r k) l)) (hd:TD (2*L) m i j k:=by split_ands<;>omega):G.L i j k=l:=by
  have⟨a1,a2,a3,a4,a5,a6⟩:=G.hinc hd;rcases h with⟨a,b⟩|⟨a,b⟩|⟨a,b⟩;exact leq a4 a1 a2 a b;exact leq a5 a1 a3 a b;exact leq a6 a2 a3 a b
 let O (i j k:Int):Prop:=-(L:Int)<=i/\i<=L/\-M<=j/\j< -L/\(L:Int)<k/\k<=M/\i+j+k=0;have nh:∀l {i j k i' j' k'},O i j k->O i' j' k'->i'≠i->j'≠j->k'≠k->G.L i j k=l->¬inc (p i') l/\¬inc (q j') l/\¬inc (r k') l:=λ l {i j k i' j' k'} ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ hi' hj' hk' h2=>by
  have ho:=G.inc i j k;rw[h2]at ho;exact⟨λ h=>hi' (li (i2:=i') (j2:=j) (k2:=-i'-j) (h2.trans (el l (o1 ⟨h,ho.2.1⟩)).symm)).1.symm,
   λ h=>hj' (li (i2:=i) (j2:=j') (k2:=-i-j') (h2.trans (el l (o1 ⟨ho.1,h⟩)).symm)).2.1.symm,
   λ h=>hk' (li (i2:=i) (j2:=-i-k') (k2:=k') (h2.trans (el l (o21 ⟨ho.1,h⟩)).symm)).2.2.symm⟩
 rcases wU hFh hF0 with hI|⟨Lf,Q,h7,hQ,h3,hE,rfl⟩|⟨L1,L2,L3,hG,hA,hH,hc,h8,h4,rfl⟩
 . set C:IC:=⟨3,F,o22 rfl,hFh,hI⟩;refine⟨{C},by simp,by simp[C],fun x hx=>⟨C,m1s _,fG x hx⟩,fun C' hC'=>?_⟩
   rw[m1 hC'];exact gL C.mem 1 L r (fun _ _ _ _ _ _ h=>ri h) (fun k _ _=>⟨rM k,hFr k (by omega) (by omega)⟩)
 . have⟨l,hl⟩:=fH h7 h3;set CL:IC:=⟨1,Lf,o1 rfl,h7,lI h7 h3⟩;set CQ:IC:=⟨2,Q,o21 rfl,hQ,hE⟩
   have cv:∀x∈G0,inc x l\/CQ.mem x:=fun x hx=>by have hv:=fG x hx;simp only[qf,Xw,X8]at hv;exact hv.imp (hl x).mp id
   let n3 {i j k} (h:CQ.mem (p i)/\CQ.mem (q j)/\CQ.mem (r k)) (hd:TD (2*L) m i j k:=by split_ands<;>omega):False:=
    have⟨a1,a2,a3,a4,a5,a6⟩:=G.hinc hd;no3C (C:=CQ) rfl a4 a5 a6 a1 a2 a3 h.1 h.2.1 h.2.2
   let nl {i j k} (h2:G.L i j k=l) (hO:O i j k:=by dsimp[O];split_ands<;>omega):False:=by
    rcases hO with⟨_,_,_,_,_,_,_⟩;set k':Int:=if k=L+1 then L+2 else L+1;set j':Int:=if -M≠j/\M-k'≠i then -M else if -M+1≠j/\M-1-k'≠i then -M+1 else -M+2;have hb:O (-j'-k') j' k'/\-j'-k'≠i/\j'≠j/\k'≠k:=by dsimp only[O,j',k',M];split_ifs<;>split_ands<;>omega
    have h0:=nh l ⟨‹_›,‹_›,‹_›,‹_›,‹_›,‹_›,‹_›⟩ hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 h2;rcases hb.1 with⟨_,_,_,_,_,_,_⟩;exact n3 ⟨rl (cv _ (pM _)) h0.1,rl (cv _ (qM _)) h0.2.1,rl (cv _ (rM _)) h0.2.2⟩
   let sp (i j k:Int) (hO:O i j k:=by dsimp[O];split_ands<;>omega):
     (inc (p i) l/\¬inc (q j) l/\¬inc (r k) l/\CQ.mem (q j)/\CQ.mem (r k))\/
     (inc (q j) l/\¬inc (p i) l/\¬inc (r k) l/\CQ.mem (p i)/\CQ.mem (r k))\/
     (inc (r k) l/\¬inc (p i) l/\¬inc (q j) l/\CQ.mem (p i)/\CQ.mem (q j)):=by
    rcases hO with⟨_,_,_,_,_,_,_⟩;have cp:=cv _ (pM i);have cq:=cv _ (qM j);have cr:=cv _ (rM k);by_cases hp:inc (p i) l
    . have hq':¬inc (q j) l:=λ h=>nl (el l (k:=k) (o1 ⟨hp,h⟩));have hr':¬inc (r k) l:=λ h=>nl (el l (j:=j) (o21 ⟨hp,h⟩))
      exact o1 ⟨hp,hq',hr',rl cq hq',rl cr hr'⟩
    by_cases hq:inc (q j) l
    . have hr':¬inc (r k) l:=λ h=>nl (el l (i:=i) (o22 ⟨hq,h⟩));exact o21 ⟨hq,hp,hr',rl cp hp,rl cr hr'⟩
    have hr:inc (r k) l:=by_contra λ hr'=>n3 ⟨rl cp hp,rl cq hq,rl cr hr'⟩;exact o22 ⟨hr,hp,hq,rl cp hp,rl cq hq⟩
   have ge:L<=#(G0.filter CL.mem)/\L<=#(G0.filter CQ.mem):=by
    by_cases hp0:inc (p 0) l
    . have h9:∀k:Int,(L:Int)<k->k<=M->CQ.mem (r k):=fun k _ _=>by rcases sp 0 (-k) k with⟨_,_,_,_,h⟩|⟨_,h,_⟩|⟨_,h,_⟩;exact h;exact (h hp0).elim;exact (h hp0).elim
      have hB:∀i:Int,0<=i->i<=L-1->inc (p i) l:=λ i _ _=>by
       rcases sp i (-M) (M-i) with⟨h,_⟩|⟨hq,_⟩|⟨hr,_⟩;exact h;exact (nl (i:=0) (j:=-M) (k:=M) (el l (o1 ⟨hp0,hq⟩))).elim;exact (nl (i:=0) (j:=-(M-i)) (k:=M-i) (el l (o21 ⟨hp0,hr⟩))).elim
      exact⟨gL CL.mem 0 (L-1) p (fun _ _ _ _ _ _ h=>pi h) (fun i _ _=>⟨pM i,(hl _).mpr (hB i (by omega) (by omega))⟩),
       gL CQ.mem ((L:Int)+1) M r (fun _ _ _ _ _ _ h=>ri h) (fun k _ _=>⟨rM k,h9 k (by omega) (by omega)⟩)⟩
    let fL (k:Int):=if inc (q (-k)) l then q (-k) else r k;let fQ (k:Int):=if inc (q (-k)) l then r k else q (-k);have hg:∀k:Int,(L:Int)+1<=k->k<=M->(fL k∈G0/\CL.mem (fL k))/\(fQ k∈G0/\CQ.mem (fQ k)):=λ k _ _=>by
     rcases sp 0 (-k) k with⟨h,_⟩|⟨hq,_,_,_,h9⟩|⟨hr,_,hnq,_,hqQ⟩
     . exact (hp0 h).elim
     . simp only[fL,fQ,hq,↓reduceIte];exact⟨⟨qM (-k),(hl _).mpr hq⟩,⟨rM k,h9⟩⟩
     simp only[fL,fQ,hnq,↓reduceIte];exact⟨⟨rM k,(hl _).mpr hr⟩,⟨qM (-k),hqQ⟩⟩
    have h1:∀(P:Int->Prop) (x y:Int),(L:Int)+1<=x->x<=M->(L:Int)+1<=y->y<=M->(if P x then q (-x) else r x)=(if P y then q (-y) else r y)->x=y:=λ _ x y _ _ _ _ he=>by
     split_ifs at he;have:=qi he;omega;exact (qr he).elim;exact (qr he.symm).elim;exact ri he
    exact⟨gL CL.mem ((L:Int)+1) M fL (h1 _) (λ k a b=>(hg k a b).1),
     gL CQ.mem ((L:Int)+1) M fQ (fun x y a b c d he=>h1 (fun k=>¬inc (q (-k)) l) x y a b c d (by dsimp[fQ]at he;split_ifs at he ⊢<;>tauto)) (fun k a b=>(hg k a b).2)⟩
   have hn:CL≠CQ:=fun h=>by have:=Q9 IrredCurve.deg h;norm_num[CL,CQ]at this
   refine⟨{CL,CQ},by simp,by rw[sum_pair hn];norm_num[CL,CQ],fun x hx=>(cv x hx).elim (fun h=>⟨CL,mis _ _,(hl x).mpr h⟩) (fun h=>⟨CQ,mio (m1s _),h⟩),fun C hC=>(m2 hC).elim (·▸ge.1) (·▸ge.2)⟩
 have⟨l1,hl1⟩:=fH hG hc;have⟨l2,hl2⟩:=fH hA h8;have⟨l3,hl3⟩:=fH hH h4;have c0:∀x∈G0,inc x l1\/inc x l2\/inc x l3:=λ x hx=>by
  have hv:=fG x hx;simp only[qf,Xw,X8,or_assoc]at hv;rcases hv with h|h|h;exact o1 ((hl1 x).mp h);exact o21 ((hl2 x).mp h);exact o22 ((hl3 x).mp h)
 have n1:∀u v w,(∀x∈G0,inc x u\/inc x v\/inc x w)->∀{i j k},O i j k->G.L i j k≠u:=λ u v w cu {i j k} hO hu=>by
  rcases hO with⟨_,_,_,_,_,_,_⟩;let j0 (k':Int):Int:=if -M≠j/\M-k'≠i then -M else if -M+1≠j/\M-1-k'≠i then -M+1 else -M+2;let ln (k':Int):RP2:=G.L (-j0 k'-k') (j0 k') k';let K:=(Icc ((L:Int)+1) (L+5)).erase k;have hK:4<=#K:=by
   have h5:#(Icc ((L:Int)+1) (L+5))=5:=by simp[Int.card_Icc]
   dsimp only[K];by_cases h:k∈Icc ((L:Int)+1) (L+5)<;>[rw[cem h,h5];rw[erase_eq_of_notMem h,h5]]<;>omega
  have h6:∀k'∈K,O (-j0 k'-k') (j0 k') k'/\-j0 k'-k'≠i/\j0 k'≠j/\k'≠k:=fun k' hk'=>by have:=cI (e2 hk');have:=e1 hk';dsimp only[O,j0,M];split_ifs<;>split_ands<;>omega
  have h1:Set.InjOn ln (K:Set Int):=fun a ha b hb h=>by rcases (h6 a ha).1 with⟨_,_,_,_,_,_,_⟩;rcases (h6 b hb).1 with⟨_,_,_,_,_,_,_⟩;exact (li h).2.2
  have⟨_,hm',hn'⟩:=not_subset.mp (show ¬K.image ln⊆{u,v,w} from fun hs=>by have:=(clc hs).trans c3;rw[Qm h1]at this;omega);obtain⟨k',hk',rfl⟩:=mI hm';have b:=h6 k' hk';have h0:=nh u ⟨‹_›,‹_›,‹_›,‹_›,‹_›,‹_›,‹_›⟩ b.1 b.2.1 b.2.2.1 b.2.2.2 hu;rcases b.1 with⟨_,_,_,_,_,_,_⟩;have cp:=rl (cu _ (pM _)) h0.1;have cq:=rl (cu _ (qM _)) h0.2.1;have cr:=rl (cu _ (rM _)) h0.2.2;have hv:=fun h=>(show ln k'≠v from fun e=>hn' (by simp[e])) (el v (i:=-j0 k'-k') (j:=j0 k') (k:=k') h);have hw:=fun h=>(show ln k'≠w from fun e=>hn' (by simp[e])) (el w (i:=-j0 k'-k') (j:=j0 k') (k:=k') h);rcases cp with p1|p1<;>rcases cq with q1|q1<;>rcases cr with r1|r1<;>first|exact hv (o1 ⟨p1,q1⟩)|exact hv (o21 ⟨p1,r1⟩)|exact hv (o22 ⟨q1,r1⟩)|exact hw (o1 ⟨p1,q1⟩)|exact hw (o21 ⟨p1,r1⟩)|exact hw (o22 ⟨q1,r1⟩)
 have n0:∀u v w,(∀x∈G0,inc x u\/inc x v\/inc x w)->∀{i j k},O i j k->G.L i j k≠u/\G.L i j k≠v/\G.L i j k≠w:=
  fun u v w h {i j k} hO=>⟨n1 u v w h hO,n1 v u w (fun x hx=>by rcases h x hx with a|a|a<;>simp[a]) hO,n1 w u v (fun x hx=>by rcases h x hx with a|a|a<;>simp[a]) hO⟩
 have hF:∃u v w,(∀x∈G0,inc x u\/inc x v\/inc x w)/\inc (p 0) u/\inc (q (-M)) v/\inc (r M) w:=by
  have h0:=n0 l1 l2 l3 c0 (i:=0) (j:=-M) (k:=M) (by dsimp[O];split_ands<;>omega);have hb:∀x,G.L 0 (-M) M≠x->¬(inc (p 0) x/\inc (q (-M)) x)/\¬(inc (p 0) x/\inc (r M) x)/\¬(inc (q (-M)) x/\inc (r M) x):=fun x hx=>⟨fun h=>hx (el x (o1 h)),fun h=>hx (el x (o21 h)),fun h=>hx (el x (o22 h))⟩;have b1:=hb l1 h0.1;have b2:=hb l2 h0.2.1;have b3:=hb l3 h0.2.2;rcases c0 _ (pM 0) with p1|p1|p1<;>rcases c0 _ (qM (-M)) with q1|q1|q1<;>rcases c0 _ (rM M) with r1|r1|r1
  all_goals first|exact (b1.1 ⟨p1,q1⟩).elim|exact (b1.2.1 ⟨p1,r1⟩).elim|exact (b1.2.2 ⟨q1,r1⟩).elim|exact (b2.1 ⟨p1,q1⟩).elim|exact (b2.2.1 ⟨p1,r1⟩).elim|exact (b2.2.2 ⟨q1,r1⟩).elim|exact (b3.1 ⟨p1,q1⟩).elim|exact (b3.2.1 ⟨p1,r1⟩).elim|exact (b3.2.2 ⟨q1,r1⟩).elim|exact⟨_,_,_,fun x hx=>by rcases c0 x hx with a|a|a<;>simp[a],p1,q1,r1⟩
 have⟨u,v,w,cu,hp0u,hq2v,hr2w⟩:=hF;let u1 {i j k} (e:G.L i j k=u) (hO:O i j k:=by dsimp[O];split_ands<;>omega):False:=(n0 u v w cu hO).1 e;let u2 {i j k} (e:G.L i j k=v) (hO:O i j k:=by dsimp[O];split_ands<;>omega):False:=(n0 u v w cu hO).2.1 e;let u3 {i j k} (e:G.L i j k=w) (hO:O i j k:=by dsimp[O];split_ands<;>omega):False:=(n0 u v w cu hO).2.2 e;have wk:∀t:Nat,t<L->inc (q (-M+t)) v/\inc (r (M-t)) w:=by
  intro t ht;induction t with
  | zero=>simpa using ⟨hq2v,hr2w⟩
  | succ n ih=>
   have⟨_,hrn⟩:=ih (by omega);have hq':inc (q (-M+(n+1:Nat))) v:=by rcases cu _ (qM (-M+(n+1:Nat))) with h|h|h;exact (u1 (el u (i:=0) (k:=M-(n+1:Nat)) (o1 ⟨hp0u,h⟩))).elim;exact h;exact (u3 (el w (i:=-1) (o22 ⟨h,hrn⟩))).elim
   have hr':inc (r (M-(n+1:Nat))) w:=by rcases cu _ (rM (M-(n+1:Nat))) with h|h|h;exact (u1 (el u (j:=-M+(n+1:Nat)) (o21 ⟨hp0u,h⟩))).elim;exact (u2 (el v (i:=0) (o22 ⟨hq',h⟩))).elim;exact h
   exact⟨hq',hr'⟩
 have pu:∀t:Nat,t<L->inc (p t) u:=fun t ht=>by rcases cu _ (pM t) with h|h|h;exact h;exact (u2 (el v (k:=M-t) (o1 ⟨h,hq2v⟩))).elim;exact (u3 (el w (j:=-M) (o21 ⟨h,(wk t ht).2⟩))).elim
 refine⟨{oL u,oL v,oL w},by simp,(X1 rfl (g:=fun _=>1) fun C hC=>by rcases m3 hC with rfl|rfl|rfl<;>rfl).trans_le (by simpa using c3 (a:=oL u) (b:=oL v) (c:=oL w)),
  fun x hx=>by rcases cu x hx with h|h|h<;>[exact⟨oL u,by simp,(moL _ _).mpr h⟩;exact⟨oL v,by simp,(moL _ _).mpr h⟩;exact⟨oL w,by simp,(moL _ _).mpr h⟩],
  λ C hC=>by
   rcases m3 hC with rfl|rfl|rfl
   . exact gL (oL u).mem 0 (L-1) p (fun _ _ _ _ _ _ h=>pi h) (fun t _ _=>⟨pM t,(moL _ _).mpr (by convert pu t.toNat (by omega) using 2;omega)⟩)
   . exact gL (oL v).mem 0 (L-1) (fun t=>q (-M+t)) (fun _ _ _ _ _ _ h=>by have:=qi h;omega) (fun t _ _=>⟨qM _,(moL _ _).mpr (by convert (wk t.toNat (by omega)).1 using 2;omega)⟩)
   exact gL (oL w).mem 0 (L-1) (fun t=>r (M-t)) (fun _ _ _ _ _ _ h=>by have:=ri h;omega) (fun t _ _=>⟨rM _,(moL _ _).mpr (by convert (wk t.toNat (by omega)).2 using 2;omega)⟩)⟩
lemma pRg (M:Nat) (hM:1<=M):∀(d:Nat) (B:F Nat),B⊆range d->
  ∃(I:F (Nat×Nat)) (R:F Nat),#I<=#B+1/\#R<=M*(#B+1)/\R⊆range d/\(∀ab∈I,M<=ab.2/\ab.1+ab.2<=d/\∀t∈Ico ab.1 (ab.1+ab.2),t∉B)/\
   (∀a∈I,∀b∈I,a≠b->Disjoint (Ico a.1 (a.1+a.2)) (Ico b.1 (b.1+b.2)))/\(∀t∈R,∀ab∈I,t∉Ico ab.1 (ab.1+ab.2))/\(∀t<d,t∈R\/∃ab∈I,t∈Ico ab.1 (ab.1+ab.2)):=by
 intro d B hB;generalize hk:#B=k
 induction k generalizing d B with
 | zero=>
  obtain rfl:B=∅:=QA.mp hk;by_cases hd:d<M
  . exact⟨∅,range d,by simp,by rw[card_range];omega,subset_rfl,by simp,by simp,by simp,fun t ht=>o1 (mRm ht)⟩
  . exact⟨{(0,d)},∅,by simp,by simp,empty_subset _,fun ab h=>by rcases m1 h with rfl;exact⟨by omega,by simp,by simp⟩,fun a ha b hb hn=>(hn (by rw[m1 ha,m1 hb])).elim,by simp,fun t ht=>o2 ⟨(0,d),m1s _,iOm⟩⟩
 | succ n ih=>
  have h6:B.Nonempty:=cp1 (by omega);set b:=B.max' h6;have h7:=max'_mem B h6;have h4:=mR (hB h7);have⟨I,R,hI,hR,hRs,hIv,hId,hRd,hcv⟩:=ih b (B.erase b) (fun x hx=>mRm (Xn (le_max' B x (e2 hx)) (e1 hx))) (by rw[cem h7,hk];omega);have vl:∀ab∈I,M<=ab.2/\ab.1+ab.2<=d/\∀t∈Ico ab.1 (ab.1+ab.2),t∉B:=fun ab hab=>let⟨h1,h2,h3⟩:=hIv ab hab;⟨h1,by omega,fun t ht hm=>h3 t ht (em (by have:=(iO ht).2;omega) hm)⟩;by_cases ht:M<=d-(b+1)
  . refine⟨insert (b+1,d-(b+1)) I,insert b R,(card_insert_le _ _).trans (by omega),(card_insert_le _ _).trans (by nlinarith),
     λ t h=>(mi h).elim (λ e=>e▸mRm h4) λ h'=>mRm (lt_trans (mR (hRs h')) h4),
     fun ab h=>(mi h).elim (fun e=>e▸⟨ht,by omega,fun t h1 hm=>by have:=le_max' B t hm;have:=(iO h1).1;omega⟩) (vl ab),
     λ x hx y hy hxy=>?_,λ t h ab hab=>?_,λ t h=>if h1:t<b then (hcv t h1).imp mio fun⟨ab,hab,h2⟩=>⟨ab,mio hab,h2⟩ else if h2:t=b then o1 (h2▸mis _ _) else o2 ⟨(b+1,d-(b+1)),mis _ _,iOm⟩⟩
    . rcases mi hx with rfl|h8<;>rcases mi hy with rfl|h5
      . exact (hxy rfl).elim
      . exact dl2 fun t h1 h2=>by have:=(iO h1).1;have:=(iO h2).2;have:=(hIv _ h5).2.1;omega
      . exact dl2 fun t h1 h2=>by have:=(iO h1).2;have:=(iO h2).1;have:=(hIv _ h8).2.1;omega
      exact hId x h8 y h5 hxy
    rcases mi h with rfl|h'<;>rcases mi hab with rfl|h0
    . simp[mem_Ico]
    . exact fun hm=>(by have:=(iO hm).2;have:=(hIv _ h0).2.1;omega)
    . exact fun hm=>(by have:=mR (hRs h');have:=(iO hm).1;omega)
    exact hRd t h' ab h0
  exact⟨I,R∪Ico b d,by omega,(cul _ _).trans (by rw[Nat.card_Ico];have:d-b<=M:=(by omega);nlinarith),
   λ t h=>(mu h).elim (λ h'=>mRm (lt_trans (mR (hRs h')) h4)) (λ h'=>mRm (iO h').2),
   vl,hId,fun t h ab hab=>(mu h).elim (fun h'=>hRd t h' ab hab) fun h' hm=>by have:=(iO h').1;have:=(iO hm).2;have:=(hIv ab hab).2.1;omega,
   λ t h=>if h1:t<b then (hcv t h1).imp ul id else o1 (ur iOm)⟩
abbrev vl {P} (h:NC P) (d:Dart P) (t:Nat):=z9 (d.straight h t).v (d.straight h t).hv
def mkD {P} (h:NC P) (p:P):Dart P:=(eD h p.2).choose
lemma mkDl {P} (h:NC P) (p:P):(mkD h p).line=p.1:=(eD h p.2).choose_spec
lemma stA {P} (h:NC P) (d:Dart P) {a s t:Nat} (e:s+a=t:=by omega):(d.straight h a).straight h s=d.straight h t:=by rw[<-Dart.straight_add,e]
lemma svI {P:F RP2} (h:NC P) (d:Dart P) {t1 t2:Nat} (h1:t1<lD P d.line) (h2:t2<lD P d.line) (he:vl h d t1=vl h d t2):t1=t2:=(swH h d).2.2.2.1 t1 h1 t2 h2 he
lemma vleq {P:F RP2} {v1 v2} (h1:v1∈qk P) (h2:v2∈qk P) (h:v1=v2):z9 v1 h1=z9 v2 h2:=by subst h;rfl
lemma svN {P:F RP2} (h:NC P) (d:Dart P) {t1 t2:Nat} (hn:t1≠t2) (hd:t1-t2<lD P d.line/\t2-t1<lD P d.line):vl h d t1≠vl h d t2:=by
 wlog hlt:t1<t2 generalizing t1 t2;exact (this hn.symm ⟨hd.2,hd.1⟩ (by omega)).symm
 intro he;set d':=d.straight h t1;have h0:=svI h d' (t1:=0) (t2:=t2-t1) (by rw[dsl];omega) (by rw[dsl];omega) (he.trans (vleq _ _ (Q9 Dart.v (stA h d).symm)));omega
lemma sGd {P:F RP2} (h:NC P) (d:Dart P) {R a m:Nat} (hle:a+m<=lD P d.line)
  (h0:∀t∈Ico a (a+m),t∉(range (lD P d.line)).filter λ t=>(d.straight h t).e∈wQ P R):
  ∀t < m,w8 P R ((d.straight h a).straight h t).v:=λ t ht=>by
 have he:(d.straight h (a+t)).e∉wQ P R:=λ hm=>h0 (a+t) iOm (fm mRm hm);have h1:kw P R (d.straight h (a+t)).e:=by_contra λ hn=>he (fm (d.straight h _).heE hn);rw[<-Dart.straight_add,Nat.add_comm];exact h1.2 _ (d.straight h _).hve
lemma mkG {P:F RP2} (nc:NC P) (d0:Dart P) (H m:Nat) (hH:1<=H) (h4:H < m)
 (hg:∀t < m,w8 P (H+1) (d0.straight nc t).v) (hd:∀q∈P,3<=lD P q):
 ∃G:TG H m,G.p 0=d0.line/\(∀t < m,G.L 0 (-(t:Int)-1) ((t:Int)+1)=vl nc d0 t)/\
  (∀{i j k},TD H m i j k->lP P (G.L i j k)={G.p i,G.q j,G.r k})/\GPts G⊆P/\
  (m<=lD P d0.line->(∀q∈P,2*H+1<=lD P q)->5*H<=m->
   (∀a b:Int,-(H:Int)<=a->a<=H->-(H:Int)<=b->b<=H->G.p a=G.p b->a=b)/\(∀a b:Int,-(m:Int)<=a->a<=-1->-(m:Int)<=b->b<=-1->G.q a=G.q b->a=b)/\
   (∀a b:Int,1<=a->a<=m->1<=b->b<=m->G.r a=G.r b->a=b)/\(∀j k:Int,-(m:Int)<=j->j<=-1->1<=k->k<=m->G.q j≠G.r k)/\
   (∀{i1 j1 k1 i2 j2 k2},TD H m i1 j1 k1->TD H m i2 j2 k2->G.L i1 j1 k1=G.L i2 j2 k2->i1=i2/\j1=j2/\k1=k2)):=by
 have⟨p,q,r,V,p0,v0,vp,rw0,cr,cq⟩:=q07 nc d0 H m hH h4 hg;let L i j k:=if h:V i j k∈qk P then z9 (V i j k) h else d0.line;have Le:∀i j k (h:V i j k∈qk P),L i j k=z9 (V i j k) h:=λ _ _ _ h=>XK h;have lp:∀{i j k},TD H m i j k->lP P (L i j k)={p i,q j,r k}:=λ {i j k} ⟨a1,a2,b1,b2,c1,c2,s⟩=>by
  have hv:=vp i j k a1 a2 b1 b2 c1 c2 s;rw[Le _ _ _ hv.1];exact (qo hv.1).symm.trans hv.2.2.1
 have pP:∀i:Int,-(H:Int)<=i->i<=H->p i∈P:=fun i _ _=>if h0:0<=i then (lp3 (lp (i:=i) (j:=-i-1) (k:=1) (by split_ands<;>omega))).1.1 else (lp3 (lp (i:=i) (j:=-1) (k:=1-i) (by split_ands<;>omega))).1.1;have qP:∀j:Int,-(m:Int)<=j->j<=-1->q j∈P:=fun j _ _=>(lp3 (lp (i:=0) (j:=j) (k:=-j) (by split_ands<;>omega))).1.2.1;have rP:∀k:Int,1<=k->k<=m->r k∈P:=fun k _ _=>(lp3 (lp (i:=0) (j:=-k) (k:=k) (by split_ands<;>omega))).1.2.2;have wL:∀{i1 j1 k1 i2 j2 k2 t1 t2} (d:Dart P),(d.straight nc t1).v=V i1 j1 k1->(d.straight nc t2).v=V i2 j2 k2->t1≠t2->t1-t2<lD P d.line->t2-t1<lD P d.line->L i1 j1 k1≠L i2 j2 k2:=fun d hv1 hv2 hn h1 h2=>by
  rw[Le _ _ _ (hv1▸(d.straight nc _).hv),Le _ _ _ (hv2▸(d.straight nc _).hv),<-vleq (d.straight nc _).hv _ hv1,<-vleq (d.straight nc _).hv _ hv2];exact svN nc d hn ⟨h1,h2⟩
 let Lr {i j k j' k'} (e:L i j k=L i j' k') (hd:(j-j').natAbs<lD P (p i)) (d:TD H m i j k/\TD H m i j' k'/\j≠j':=by split_ands<;>omega):False:=by
  rcases d with⟨⟨a1,a2,b1,b2,c1,c2,s1⟩,⟨_,_,b3,b4,c3,c4,s2⟩,hn⟩;have⟨d0,hdl,hw⟩:=rw0 i a1 a2;exact (wL d0 (hw j k b1 b2 c1 c2 s1) (hw j' k' b3 b4 c3 c4 s2) (by split_ifs<;>omega) (by rw[hdl];split_ifs<;>omega) (by rw[hdl];split_ifs<;>omega)) e
 let Cr {i j k i' j'} (e:L i j k=L i' j' k) (hd:(i-i').natAbs<lD P (r k)) (d:TD H m i j k/\TD H m i' j' k/\i≠i':=by split_ands<;>omega):False:=by
  rcases d with⟨⟨a1,a2,b1,b2,c1,c2,s1⟩,⟨a3,a4,b3,b4,_,_,s2⟩,hn⟩;have⟨d0,hdl,hw⟩:=cr k c1 c2;exact (wL d0 (hw i j a1 a2 b1 b2 s1) (hw i' j' a3 a4 b3 b4 s2) (by omega) (by rw[hdl];omega) (by rw[hdl];omega)) e
 let Cq {i j k i' k'} (e:L i j k=L i' j k') (hd:(i-i').natAbs<lD P (q j)) (d:TD H m i j k/\TD H m i' j k'/\i≠i':=by split_ands<;>omega):False:=by
  rcases d with⟨⟨a1,a2,b1,b2,c1,c2,s1⟩,⟨a3,a4,_,_,c3,c4,s2⟩,hn⟩;have⟨d0,hdl,hw⟩:=cq j b1 b2;exact (wL d0 (hw i k a1 a2 c1 c2 s1) (hw i' k' a3 a4 c3 c4 s2) (by omega) (by rw[hdl];omega) (by rw[hdl];omega)) e
 let G:TG H m:=⟨p,q,r,L,
  λ {i j k} d=>let⟨a1,a2,b1,b2,c1,c2,s⟩:=d;let hv:=vp i j k a1 a2 b1 b2 c1 c2 s;let h3:=(lp3 (lp d)).2;⟨h3.1,h3.2.1,h3.2.2,hv.2.2.2⟩,
  fun d1 d2 hn _ e=>Lr e (by have:=hd _ (pP _ d1.1 d1.2.1);omega) ⟨d1,d2,hn⟩,
  fun d1 d2 hn _ e=>Cq e (by have:=hd _ (qP _ d1.2.2.1 d1.2.2.2.1);omega) ⟨d1,d2,hn⟩,
  fun d1 d2 hn _ e=>Cr e (by have:=hd _ (rP _ d1.2.2.2.2.1 d1.2.2.2.2.2.1);omega) ⟨d1,d2,hn⟩⟩
 refine⟨G,p0,fun t ht=>by change L 0 (-(t:Int)-1) ((t:Int)+1)=_;rw[Le _ _ _ (v0 t ht▸(d0.straight nc t).hv)];exact vleq _ _ (v0 t ht),lp,
  fun x hx=>by simp only[GPts,QJ,QH,mem_Icc]at hx;rcases hx with (⟨i,⟨a,b⟩,rfl⟩|⟨j,⟨a,b⟩,rfl⟩)|⟨k,⟨a,b⟩,rfl⟩;exact pP i a b;exact qP j a b;exact rP k a b,
  λ md db h5=>?_⟩
 have pi:∀a b:Int,-(H:Int)<=a->a<=H->-(H:Int)<=b->b<=H->G.p a=G.p b->a=b:=λ a b _ _ _ _ he=>by_contra λ hn=>by
  set j0:Int:=-(2*H:Int)-1;have⟨a1,a2,_,a4,_⟩:=G.inc a j0 (-a-j0);have⟨b1,b2,_⟩:=G.inc b j0 (-b-j0);exact Cq (leq a4 a1 a2 (he▸b1) b2) (by have:=db _ (qP j0 (by omega) (by omega));omega)
 have qi:∀a b:Int,-(m:Int)<=a->a<=-1->-(m:Int)<=b->b<=-1->G.q a=G.q b->a=b:=λ a b _ _ _ _ he=>by_contra λ hn=>by
  have⟨a1,a2,_,a4,_⟩:=G.inc 0 a (-a);have⟨b1,b2,_⟩:=G.inc 0 b (-b);exact Lr (leq a4 a1 a2 b1 (he▸b2)) (by rw[p0];omega)
 have ri:∀a b:Int,1<=a->a<=m->1<=b->b<=m->G.r a=G.r b->a=b:=λ a b _ _ _ _ he=>by_contra λ hn=>by
  have⟨a1,_,a3,_,a5,_⟩:=G.inc 0 (-a) a;have⟨b1,_,b3,_⟩:=G.inc 0 (-b) b;exact Lr (leq a5 a1 a3 b1 (he▸b3)) (by rw[p0];omega)
 have pq:∀i j:Int,-(H:Int)<=i->i<=H->-(m:Int)<=j->j<=-1->G.p i≠G.q j:=λ i j _ _ _ _ he=>by
  by_cases hk:1<=-i-j/\-i-j<=m;exact (G.inc i j (-i-j)).2.2.2.1 he;have⟨a1,_,a3,_,a5,_⟩:=G.inc i (j-i) (-j);have⟨_,b2,b3,_⟩:=G.inc 0 j (-j);exact Cr (leq a5 a1 a3 (he▸b2) b3) (by have:=db _ (rP (-j) (by omega) (by omega));omega)
 have pr:∀i k:Int,-(H:Int)<=i->i<=H->1<=k->k<=m->G.p i≠G.r k:=λ i k _ _ _ _ he=>by
  by_cases hj:-(m:Int)<=-i-k/\-i-k<=-1;exact (G.inc i (-i-k) k).2.2.2.2.1 he;have⟨a1,a2,_,a4,_⟩:=G.inc i (-k) (k-i);have⟨_,b2,b3,_⟩:=G.inc 0 (-k) k;exact Cq (leq a4 a1 a2 (he▸b3) b2) (by have:=db _ (qP (-k) (by omega) (by omega));omega)
 have qr:∀j k:Int,-(m:Int)<=j->j<=-1->1<=k->k<=m->G.q j≠G.r k:=λ j k _ _ _ _ he=>by
  by_cases hjk:k=-j;exact (G.inc 0 j k).2.2.2.2.2 he;have⟨a1,a2,_,a4,_⟩:=G.inc 0 j (-j);have⟨b1,_,b3,_⟩:=G.inc 0 (-k) k;exact Lr (leq a4.symm a2 a1 (he▸b3) b1) (by rw[p0];omega)
 refine⟨pi,qi,ri,qr,fun {i1 j1 k1 i2 j2 k2} d1 d2 he=>?_⟩;change L i1 j1 k1=L i2 j2 k2 at he;have hs:({G.p i1,G.q j1,G.r k1}:F RP2)={G.p i2,G.q j2,G.r k2}:=(lp d1).symm.trans (he▸lp d2);rcases d1 with⟨a1,a2,b1,b2,c1,c2,_⟩;rcases d2 with⟨d1,d2,e1,e2,f1,f2,_⟩;exact⟨(m3 (show G.p i1∈_ by rw[<-hs];simp)).elim (pi _ _ a1 a2 d1 d2) (fun h=>h.elim (fun h=>(pq _ _ a1 a2 e1 e2 h).elim) (fun h=>(pr _ _ a1 a2 f1 f2 h).elim)),
  (m3 (show G.q j1∈_ by rw[<-hs];simp)).elim (fun h=>(pq _ _ d1 d2 b1 b2 h.symm).elim) (fun h=>h.elim (qi _ _ b1 b2 e1 e2) (fun h=>(qr _ _ b1 b2 f1 f2 h).elim)),
  (m3 (show G.r k1∈_ by rw[<-hs];simp)).elim (fun h=>(pr _ _ d1 d2 c1 c2 h.symm).elim) (fun h=>h.elim (fun h=>(qr _ _ e1 e2 c1 c2 h.symm).elim) (ri _ _ c1 c2 f1 f2))⟩
lemma cCv {P:F RP2} (h0:NC P) {p0:RP2} (h1:p0∈P):∀q∈P,∃l∈(qZ P).filter (inc p0),inc q l:=λ q hq=>by
 by_cases e:q=p0
 . subst e;have⟨d,hd⟩:=eD h0 h1;have⟨l,hl⟩:=cp1 (show 0<kG P q by have:=(swH h0 d).1;rw[hd]at this;omega);exact⟨l,hl,f2 hl⟩
 . set l:=join p0 q (Qc e)
   have hs:l∈qZ P:=msl.mpr<|(Qv (Qc e)).symm.trans_le<|clc fun x hx=>by rcases m2 hx with rfl|rfl<;>exact fm (by assumption) (by first|exact zx _|exact zw _)
   exact⟨l,fm hs (zx _),zw _⟩
lemma pWk {P:F RP2} (h0:NC P) {p0:RP2} (h2:p0∈P) (d:Dart P) (hd:d.line=p0) {q:RP2} (hq:q∈P):∃t<lD P p0,q∈lP P (vl h0 d t):=by
 have⟨l,hl,hql⟩:=cCv h0 h2 q hq;have h1:=swH h0 d;dsimp only at h1;rw[hd]at h1;have⟨t,ht,hv⟩:=h1.2.2.2.2.1 l (f1 hl) (f2 hl);exact⟨t,ht,fm hq (by rw[vl,hv];exact hql)⟩
lemma cov1 {P:F RP2} {K:Nat} (hK:1<=K) (h5:P.Nonempty) (nc:NC P) (ho:#(qK P)<=K*#P):
 ∃S:F IC,#S<=2^21*K/\(∀A∈S,∀B∈S,A≠B->¬As A.poly B.poly)/\(∀p∈P,∃C∈S,C.mem p):=by
 by_cases lw:∃p∈P,lD P p<=4
 . have⟨p0,hp0,hd⟩:=lw;have⟨D,ds,dp,dc⟩:=q1r (((qZ P).filter (inc p0)).image oL)
   refine⟨D,(clc ds).trans (cil.trans (hd.trans (by omega))),dp,fun q hq=>?_⟩;have⟨l,hl,hql⟩:=cCv nc hp0 q hq;have⟨E,hE,ha⟩:=dc _ (im oL hl);exact⟨E,hE,(mAs ha q).mp ((moL l q).mpr hql)⟩
 push Not at lw;let d0:=mkD nc;have h3:=mkDl nc;let bE (p:P):=(range (lD P p.1)).filter fun t=>((d0 p).straight nc t).e∈wQ P 3;have sm:∑p∈P.attach,#(bE p)<=221216*K*#P:=(jd nc 3 d0 h3).trans ((ml _ ho).trans_eq (by ring));have⟨p0,_,bp⟩:∃p0∈P.attach,#(bE p0)<=221216*K:=by_contra fun h=>by
  push Not at h;have:=(by rw[X2,card_attach,Xl,XA]:221216*K*#P=∑_p∈P.attach,221216*K).trans_lt (sum_lt_sum_of_nonempty (let⟨x,hx⟩:=h5;⟨⟨x,hx⟩,ma _ _⟩) h);omega
 have⟨I,R,cI,cR,_,vI,_,_,cv⟩:=pRg 4 (by omega) (lD P p0.1) (bE p0) (fs _ _);have ic:∀ab∈I,∃S:F IC,#S<=3/\∀t∈Ico ab.1 (ab.1+ab.2),∀q∈lP P (vl nc (d0 p0) t),∃C∈S,C.mem q:=fun ab h0=>by
  have⟨m4,le,nb⟩:=vI ab h0;set d':=(d0 p0).straight nc ab.1;have⟨G,_,g0,gl,_,_⟩:=mkG nc d' 2 ab.2 (by omega) (by omega) (sGd nc (d0 p0) (by rw[h3];exact le) (by rw[h3];exact nb)) (fun q hq=>by have:=lw q hq;omega);have⟨F,f0,fh,fp,fq,fr⟩:=triC (H:=2) (m:=ab.2) (by omega) (by omega) G;have⟨S,s3,fc⟩:=fac3 fh f0;refine⟨S,s3,fun t ht q hq=>?_⟩;rcases iO ht with⟨_,_⟩;set s:=t-ab.1;dsimp only[vl]at hq;rw[<-(g0 s (by omega)).trans (vleq _ ((d0 p0).straight nc t).hv (Q9 Dart.v (stA nc (d0 p0)))),gl (by split_ands<;>omega)]at hq;rcases m3 hq with rfl|rfl|rfl;exact (fc _).mp (fp 0 (by omega) (by omega));exact (fc _).mp (fq (-(s:Int)-1) (by omega) (by omega));exact (fc _).mp (fr ((s:Int)+1) (by omega) (by omega))
 let Si:=I.biUnion λ ab=>if h:ab∈I then (ic ab h).choose else ∅;let Sr:=R.image λ t=>oL (vl nc (d0 p0) t);have⟨D,ds,dp,dc⟩:=q1r (Si∪Sr);refine⟨D,?_,dp,λ q hq=>?_⟩
 . have h1:#Si<=#I*3:=buC subset_rfl fun ab h0=>by rw[XK h0];exact (ic ab h0).choose_spec.1
   have h2:#Sr<=4*(221216*K+1):=cil.trans (cR.trans (ml 4 (by omega)));exact (clc ds).trans ((cul _ _).trans (by omega))
 have⟨t,ht,hql⟩:=pWk nc p0.2 (d0 p0) (h3 p0) hq;rcases cv t ht with hR|⟨ab,h0,h4⟩
 . have⟨E,hE,ha⟩:=dc _ (ur (im _ hR));exact⟨E,hE,(mAs ha q).mp ((moL _ _).mpr (lp2 hql))⟩
 have⟨C,hC,hCq⟩:=(ic ab h0).choose_spec.2 t h4 q hql;have⟨E,hE,ha⟩:=dc C (ul (bu h0 (by rw[XK h0];exact hC)));exact⟨E,hE,(mAs ha q).mp hCq⟩
def GdP (P:F RP2) (L:Nat) (p:P) (S:F (F RP2)):Prop:=
 (S:Set (F RP2)).PairwiseDisjoint id/\(∀q∈P,q≠p.1->∃A∈S,q∈A)/\(∀A∈S,A⊆P.erase p.1)/\
  ∀A∈S,(∃l:RP2,inc p.1 l/\∀q∈A,inc q l)\/(∃g:F IC,1<=#g/\(∑C∈g,C.deg)<=3/\(∃C∈g,C.mem p.1)/\(∀q∈A,∃C∈g,C.mem q)/\(∀C∈g,L<=#(P.filter C.mem))/\(∀q∈A,∃r∈A,r≠q/\∃l:RP2,lP P l={p.1,q,r}))
lemma covT {P:F RP2} {K L:Nat} (hK:1<=K) (hL:10<=L) (ho:#(qK P)<=K*#P) (nc:NC P) (hd:∀p∈P,4*L+1<=lD P p):
 ∃Sp:P->F (F RP2),(∑p∈P.attach,#(Sp p))<=2^21*L^3*K*#P/\∀p:P,GdP P L p (Sp p):=by
 let d0:=mkD nc;have h0:=mkDl nc;let bE (p:P):=(range (lD P p.1)).filter fun t=>((d0 p).straight nc t).e∈wQ P (2*L+1);have sB:∑p∈P.attach,#(bE p)<=32*(1+432*(2*L+2)^2)*K*#P:=(jd nc (2*L+1) d0 h0).trans ((ml _ ho).trans_eq (by ring));have hp:∀p:P,∃S:F (F RP2),#S<=(10*L+1)*(#(bE p)+1)/\GdP P L p S:=fun p=>by
  have⟨I,R,cI,cR,sR,vI,dI,dR,cv⟩:=pRg (10*L) (by omega) (lD P p.1) (bE p) (fs _ _);let lT:=vl nc (d0 p);let pT (t:Nat):=(lP P (lT t)).erase p.1;have pn:∀t,inc p.1 (lT t):=fun t=>by have h:=dinc ((d0 p).straight nc t);rwa[dsl,h0]at h
  have pd:∀t1 t2,t1<lD P p.1->t2<lD P p.1->t1≠t2->Disjoint (pT t1) (pT t2):=λ t1 t2 h1 h2 hn=>
   dl2 fun q q1 q2=>hn (svI nc (d0 p) (by rw[h0];exact h1) (by rw[h0];exact h2) (leq (e1 q1) (lp2 (e2 q1)) (pn t1) (lp2 (e2 q2)) (pn t2)))
  let fI (ab:Nat×Nat):=(Ico ab.1 (ab.1+ab.2)).biUnion pT;refine⟨I.image fI∪R.image pT,(cul _ _).trans ((ala cil cil).trans (by nlinarith)),?_,?_,?_,?_⟩
  . intro A hA B hB h4;rw[QW,QJ]at hA hB
    have d1:∀a∈I,∀t∈R,Disjoint (fI a) (pT t):=λ a ha t ht=>dl2 λ q q1 q2=>by
     have⟨s,hs,qs⟩:=mB q1;exact dl1 (pd s t (lt_of_lt_of_le (iO hs).2 (vI a ha).2.1) (mR (sR ht)) (λ e=>dR t ht a ha (e▸hs))) qs q2
    rcases hA with hA|hA<;>rcases hB with hB|hB
    . obtain⟨a,ha,rfl⟩:=mI hA;obtain⟨b,hb,rfl⟩:=mI hB
      exact dl2 λ q q1 q2=>by
       have⟨s,hs,qs⟩:=mB q1;have⟨t,ht,qt⟩:=mB q2;exact dl1 (pd s t (lt_of_lt_of_le (iO hs).2 (vI a ha).2.1) (lt_of_lt_of_le (iO ht).2 (vI b hb).2.1) (λ e=>dl1 (dI a ha b hb λ h=>h4 (Q9 fI h)) hs (e▸ht))) qs qt
    . obtain⟨a,ha,rfl⟩:=mI hA;obtain⟨t,ht,rfl⟩:=mI hB;exact d1 a ha t ht
    . obtain⟨t,ht,rfl⟩:=mI hA;obtain⟨a,ha,rfl⟩:=mI hB;exact (d1 a ha t ht).symm
    obtain⟨t1,h1,rfl⟩:=mI hA;obtain⟨t2,h2,rfl⟩:=mI hB;exact pd t1 t2 (mR (sR h1)) (mR (sR h2)) λ e=>h4 (Q9 pT e)
  . intro q h7 h5;have⟨t,ht,hql⟩:=pWk nc p.2 (d0 p) (h0 p) h7
    rcases cv t ht with hR|⟨ab,h3,h6⟩;exact⟨pT t,ur (im pT hR),em h5 hql⟩;exact⟨fI ab,ul (im fI h3),bu h6 (em h5 hql)⟩
  . intro A hA q hq;rcases mu hA with h|h
    . obtain⟨a,_,rfl⟩:=mI h;have⟨s,_,hqt⟩:=mB hq;exact em (e1 hqt) (lp1 (e2 hqt))
    obtain⟨t,_,rfl⟩:=mI h;exact em (e1 hq) (lp1 (e2 hq))
  intro A hA;rcases mu hA with h|h
  swap;left;obtain⟨t,_,rfl⟩:=mI h;exact⟨lT t,pn t,λ q hq=>lp2 (e2 hq)⟩
  right;obtain⟨ab,h3,rfl⟩:=mI h;have⟨m10,le,nb⟩:=vI ab h3;set d':=(d0 p).straight nc ab.1;have dl':d'.line=p.1:=(dsl nc ab.1 (d0 p)).trans (h0 p);have⟨G,p0,g0,gl,gs,df⟩:=mkG nc d' (2*L) ab.2 (by omega) (by omega) (sGd nc (d0 p) (by rw[h0];exact le) (by rw[h0];exact nb)) (fun q hq=>by have:=hd q hq;omega);have⟨pi,qi,ri,qr,li⟩:=df (by rw[dl'];omega) (fun q hq=>by have:=hd q hq;omega) (by omega);have⟨g,g1,gd,Gc,gL⟩:=triD hL m10 G pi qi ri qr li;have p0e:G.p 0=p.1:=p0.trans dl';have pt:∀t∈Ico ab.1 (ab.1+ab.2),let s:=t-ab.1;lP P (lT t)={p.1,G.q (-(s:Int)-1),G.r ((s:Int)+1)}/\pT t={G.q (-(s:Int)-1),G.r ((s:Int)+1)}/\G.q (-(s:Int)-1)≠G.r ((s:Int)+1):=fun t ht=>by
   rcases iO ht with⟨_,_⟩;set s:=t-ab.1;have lp:lP P (lT t)={p.1,G.q (-(s:Int)-1),G.r ((s:Int)+1)}:=by dsimp only[lT,vl];rw[<-(g0 s (by omega)).trans (vleq _ ((d0 p).straight nc t).hv (Q9 Dart.v (stA nc (d0 p)))),<-p0e];exact gl (by split_ands<;>omega)
   have⟨npq,npr,nqr⟩:=(G.inc 0 (-(s:Int)-1) ((s:Int)+1)).2.2.2;rw[p0e]at npq npr;exact⟨lp,by dsimp[pT];rw[lp];ext x;simp only[QO,QQ,QS];grind,nqr⟩
  refine⟨g,g1,gd,Gc p.1 (p0e▸ul (ul (im G.p cIm))),λ q hq=>?_,λ C hC=>(gL C hC).trans (clc (filter_subset_filter _ gs)),λ q hq=>?_⟩
  . have⟨t,ht,hqt⟩:=mB hq;rcases iO ht with⟨_,_⟩;rw[(pt t ht).2.1]at hqt
    rcases m2 hqt with rfl|rfl;exact Gc _ (ul (ur (im G.q cIm)));exact Gc _ (ur (im G.r cIm))
  have⟨t,ht,hqt⟩:=mB hq;have⟨lp,pe,nqr⟩:=pt t ht;rw[pe]at hqt;rcases m2 hqt with rfl|rfl;exact⟨_,bu ht (by rw[pe];simp),nqr.symm,lT t,lp⟩;exact⟨_,bu ht (by rw[pe];simp),nqr,lT t,sw3 lp⟩
 refine⟨fun p=>(hp p).choose,?_,fun p=>(hp p).choose_spec.2⟩;have h1:∑p∈P.attach,#(hp p).choose<=(10*L+1)*((∑p∈P.attach,#(bE p))+#P):=(sls fun p _=>(hp p).choose_spec.1).trans_eq<|by rw[<-X5,X3,X2,card_attach,Xl,XG]
 have h2:(10*L+1)*(32*(1+432*(2*L+2)^2)*K+1)<=2^21*L^3*K:=by
  have:(2*L+2)^2<=9*L^2:=by nlinarith
  have:1<=L^2:=by nlinarith
  have:32*(1+432*(2*L+2)^2)*K+1<=129000*L^2*K:=by nlinarith
  nlinarith
 exact (h1.trans ((ml _ (Nat.add_le_add_right sB _)).trans_eq (by ring))).trans (mr _ h2)
end M3i
open M3i
set_option maxHeartbeats 800000 in
theorem q0s {P:Q7 RP2} {K:ℕ} (hK:1<=K)
    (h9:(RP2.qK P).card<=K*P.card) :
    (∃ C:IrredCurve,C.deg=3/\(P.filter (λ p => ¬ C.mem p)).card<=2^118*K^5) \/
    (∃ (C:IrredCurve) (ℒ : Q7 RP2),C.deg=2 /\ ℒ.card<=2^97*K^4 /\
      (∀ p∈P,C.mem p \/ ∃ l ∈ ℒ,RP2.inc p l) /\
      P.card<=2*(P.filter C.mem).card+2^119*K^5 /\
      2*(P.filter C.mem).card<=P.card+2^98*K^4 /\
      (RP2.qK (P.filter (λ p => ¬ C.mem p))).card<=2^95*K^4*P.card) \/
    (∃ ℒ : Q7 RP2,ℒ.card<=2^27*K /\
      (P.filter (λ p => ∀ l ∈ ℒ,¬ RP2.inc p l)).card<=2^141*K^6):=by
 by_cases hP0:P=∅;exact o22 ⟨∅,by simp,by simp[hP0]⟩;by_cases nc:¬NC P
 . right;right;simp only[NC,q5,not_forall,not_exists,not_and,Classical.not_not]at nc
   have⟨l,hl⟩:=nc;refine⟨{l},by simp;omega,?_⟩;rw[feq.mpr fun p h ha=>ha l (m1s _) (hl p h)];simp
 push Not at nc;have⟨G,hc,hp,hv⟩:=cov1 hK (nne.mpr hP0) nc h9;set m:=#G;set L:=10*m;have hm1:1<=m:=by have⟨p,h⟩:=nne.mpr hP0;have⟨C,hC,_⟩:=hv p h;exact cp2 ⟨C,hC⟩
 by_cases hco:∃p∈P,lD P p<=4*L
 . have⟨u,hu,hd⟩:=hco;refine o22 ⟨(qZ P).filter (inc u),by change lD P u<=_;omega,?_⟩
   rw[feq.mpr λ q hq ha=>let⟨l,hl,h⟩:=cCv nc hu q hq;ha l hl h];simp
 push Not at hco;set P':=P.filter λ p=>#(G.filter λ C=>C.mem p)=1;have hd:#(P.filter (·∉P'))<=2^46*K^2:=by
  have:=buC (s:=G) (k:=m*9)
   (show P.filter (·∉P')⊆G.biUnion λ A=>(G.erase A).biUnion λ B=>P.filter λ p=>A.mem p/\B.mem p from λ p h=>by
    have⟨C,hC,hCp⟩:=hv p (f1 h);have:1<=#(G.filter fun C=>C.mem p):=cp2 ⟨C,fm hC hCp⟩;have:#(G.filter fun C=>C.mem p)≠1:=fun e=>f2 h (fm (f1 h) e);have⟨A,hA,B,hB,hab⟩:=one_lt_card.mp (by omega:1<#(G.filter fun C=>C.mem p));exact bu (f1 hA) (bu (em hab.symm (f1 hB)) (fm (f1 h) ⟨(mf hA).2,(mf hB).2⟩)))
   λ A hA=>(buC subset_rfl λ B hB=>(bzI (hp A hA B (e2 hB) (e1 hB).symm) _ (λ _ h=>(f2 h).1) (λ _ h=>(f2 h).2)).trans (mm (dbnd A).2 (dbnd B).2)).trans (mr 9 Qz)
  nlinarith
 have hN:∀D:IC,(∀C∈G,¬As D.poly C.poly)->#(P.filter D.mem)<=3*D.deg*m:=λ D hf=>
  (buC (s:=G) (f:=λ C=>P.filter λ p=>D.mem p/\C.mem p) (k:=3*D.deg)
   (λ p h=>let⟨C,hC,hCp⟩:=hv p (f1 h);bu hC (fm (f1 h) ⟨f2 h,hCp⟩))
   fun C hC=>(bzI (hf C hC) _ (fun _ h=>(f2 h).1) (fun _ h=>(f2 h).2)).trans (by have:=(dbnd C).2;nlinarith)).trans_eq (by ring)
 have hI:∀D:IC,L<=#(P.filter D.mem)->∃C∈G,As D.poly C.poly:=fun D hD=>by_contra fun h=>by push Not at h;have:=hN D h;have:=(dbnd D).2;dsimp[L]at hD;nlinarith
 have hL:∀l:RP2,(∀C∈G,¬As (oL l).poly C.poly)->#(P.filter (inc · l))<=3*m:=fun l h=>by have h1:=hN (oL l) h;have e:(oL l).deg=1:=rfl;rw[e,XG]at h1;simpa only[moL]using h1
 have⟨Sp,hsc,ht⟩:=covT hK (by omega:10<=L) h9 nc hco;have hB:(∑p∈P.attach,#(Sp p))<=2^94*K^4*#P:=hsc.trans (mr _ ((mr _ (ml _ ((Nat.pow_le_pow_left (by omega:L<=10*(2^21*K)) 3).trans_eq (show (10*(2^21*K))^3=1000*(2^21*K)^3 by ring)))).trans<|by rw[show 2^21*(1000*(2^21*K)^3)*K=1000*2^84*K^4 by ring];exact mr _ (by norm_num)));have hu:∀p∈P',∀A∈G,A.mem p->∀B∈G,B.mem p->B=A:=fun p h A hA a B hB b=>card_le_one.mp (le_of_eq (mf h).2) B (fm hB b) A (fm hA a);have hG:∀C∈G,2^120*K^5<=#(P.filter C.mem)->let S:=P'.filter C.mem;#(P.filter C.mem)<=#S+2^46*K^2/\2^119*K^5<=#S/\0<#S/\
   ∃u:P,u.1∈S/\#(Sp u)*#S<=2^94*K^4*#P/\#(Sp u)*(3*m)*#S<=2^117*K^5*#P:=by
  intro C _ hw S;have ho:#(P.filter C.mem)<=#S+2^46*K^2:=(clc λ p h=>if a:p∈P' then ul (fm a (f2 h)) else ur (fm (f1 h) a)).trans ((cul _ _).trans (Nat.add_le_add_left hd _));have h6:2^119*K^5<=#S:=by
   have:=q2 hK 46 119 2 5;have:2^119*K^5+2^119*K^5=2^120*K^5:=by ring
   omega
  have h4:0<#S:=lt_of_lt_of_le (Nat.mul_pos (by positivity) (Nat.pow_pos (by omega))) h6;set SA:=P.attach.filter fun p=>p.1∈S;have sa:#SA=#S:=card_bij (fun p _=>p.1) (fun _ h=>(mf h).2) (fun _ _ _ _ h=>Qd h) (fun x h=>⟨⟨x,f1 (f1 h)⟩,fm (ma _ _) h,rfl⟩);have⟨u,huS,hcu⟩:∃u:P,u.1∈S/\#(Sp u)*#S<=2^94*K^4*#P:=by_contra fun hall=>by
   push Not at hall;have h1:=(by rw[X2,sa,Xl]:#S*_=_).trans_lt (sum_lt_sum_of_nonempty (cp1 (sa.symm▸h4)) fun p h=>hall p (mf h).2);rw[<-X4,XA]at h1;exact not_lt_of_ge (mr #S ((sum_le_sum_of_subset (fs (fun p:P=>p.1∈S) P.attach)).trans hB)) h1
  have h8:#(Sp u)*(3*m)*#S<=2^117*K^5*#P:=((show #(Sp u)*(3*m)*#S=3*m*(#(Sp u)*#S) by ring)▸mm (ml 3 hc) hcu).trans<|by rw[show 3*(2^21*K)*(2^94*K^4*#P)=3*2^115*K^5*#P by ring];exact mr _ (mr _ (by norm_num))
  exact⟨ho,h6,h4,u,huS,hcu,h8⟩
 by_cases hC3:∃C∈G,C.deg=3/\2^120*K^5<=#(P.filter C.mem)
 . left;have⟨C,hC,hCd,hw⟩:=hC3;have⟨ho,h6,h4,u,huS,_,h8⟩:=hG C hC hw;set n:=#(P'.filter C.mem);have⟨_,hcp,hsp,hpc⟩:=ht u
   have hr:#(P.filter (¬C.mem ·))<=#(Sp u)*(3*m):=buC (λ q hq=>let⟨A,hA,hqA⟩:=hcp q (f1 hq) (λ e=>(mf hq).2 (e▸f2 huS));bu hA (fm hqA (mf hq).2)) λ A hA=>by
    rcases hpc A hA with⟨l,hpl,hql⟩|⟨g,_,hd3,⟨D0,hD0,d0⟩,hci,hDL,_⟩
    . have hf:∀E∈G,¬As (oL l).poly E.poly:=fun E hE ha=>oLne (by rw[hu u.1 (f1 huS) C hC (f2 huS) E hE ((mAs ha _).mp ((moL l _).mpr hpl)),hCd];omega) ha
      exact (clc λ q hq=>fm (e2 (hsp A hA (f1 hq))) (hql q (f1 hq))).trans (hL l hf)
    have⟨E,hE,ha⟩:=hI D0 (hDL D0 hD0);have hg:=hu u.1 (f1 huS) C hC (f2 huS) E hE ((mAs ha _).mp d0);have dd0:D0.deg=3:=(dAs ha).trans (hg▸hCd);rw[feq.mpr λ q hq hn=>hn<|by
     have⟨D,hD,hDq⟩:=hci q hq;have v6:D=D0:=by_contra λ h=>by
      have hs:=sum_le_sum_of_subset (f:=IrredCurve.deg) (show ({D0,D}:F IC)⊆g from fun E hE=>by rcases m2 hE with rfl|rfl<;>assumption);rw[sum_pair (Qc h)]at hs;change D0.deg+D.deg<=∑X∈g,X.deg at hs;have:=(dbnd D).1;omega
     exact hg▸(mAs ha q).mp (v6▸hDq),card_empty];exact Nat.zero_le _
   have v5:#P<=2*n:=by
    have h1:#P*n<=1*(n+2^46*K^2)*n+2^117*K^5*#P:=by rw[XH];exact (mr n (cfa (s:=P) C.mem).symm.le).trans<|by rw[add_mul];exact ala (mr n ho) ((mr n hr).trans h8)
    have:=qmul h1 (by rw[show 4*(2^117*K^5)=2^119*K^5 by ring];exact h6) ((show 4*1*(2^46*K^2)=2^48*K^2 by ring)▸(q2 hK 48 119 2 5).trans h6) h4
    omega
   exact⟨C,hCd,mc (((mr n hr).trans h8).trans ((ml _ v5).trans_eq (by ring))) h4⟩
 set G1:=G.filter (·.deg=1);have lx:∀C∈G1,∃l,∀p,C.mem p↔inc p l:=λ C h=>exL (mf h).2;let L1:=G1.attach.image λ C=>(lx C.1 C.2).choose;by_cases hC2:¬∃C∈G,C.deg=2/\2^120*K^5<=#(P.filter C.mem)
 . right;right;push Not at hC3 hC2;refine⟨L1,cia.trans (by omega),?_⟩
   have hs:P.filter (λ p=>∀l∈L1,¬inc p l)⊆(G.filter (·.deg≠1)).biUnion (λ C=>P.filter C.mem):=λ p h=>by
    have⟨C,hC,hCp⟩:=hv p (f1 h);exact bu (fm hC λ h1=>f2 h _ (im _ (ma _ ⟨C,fm hC h1⟩)) ((lx C (fm hC h1)).choose_spec p|>.mp hCp)) (fm (f1 h) hCp)
   exact (buC (s:=G.filter (·.deg≠1)) (k:=2^120*K^5) hs fun C hC=>by rcases C.hdeg with h|h|h;exact (f2 hC h).elim;exact Xq (hC2 C (f1 hC) h);exact Xq (hC3 C (f1 hC) h)).trans ((mr _ ((cfl _ _).trans hc)).trans_eq (by ring))
 push Not at hC2;right;left;have⟨C,hC,hCd,hw⟩:=hC2;let cM:=C.mem;set S:=P'.filter cM;have⟨ho,h6,h4,u,huS,hcu,h8⟩:=hG C hC hw;set n:=#S;let iL (v:P) (A:F RP2):Prop:=∃l:RP2,inc v.1 l/\(∀q∈A,inc q l)/\#A<=3*m/\#(A.filter cM)<=1;have hE:∀(v:P),v.1∈S->∀A∈Sp v,iL v A\/∃l:RP2,¬inc v.1 l/\(∃E∈G,E.deg=1/\∀x,E.mem x↔inc x l)/\(∀q∈A,cM q\/inc q l)/\#A=2*#(A.filter cM)/\(∀q∈A,∀l':RP2,inc v.1 l'->inc q l'->∀r∈lP P l',r≠v.1->r≠q->¬(¬cM q/\¬cM r)):=λ v hvS A hA=>by
  have hvP':=f1 hvS;have hh:=f2 hvS;have⟨_,_,hsub,hpc⟩:=ht v;let sA:=hsub A hA;by_cases hemp:A=∅;exact o1 (let⟨d,hd⟩:=eD nc v.2;⟨z9 d.v d.hv,hd▸dinc d,by simp[hemp],by simp[hemp],by simp[hemp]⟩);rcases hpc A hA with⟨l,hpl,hql⟩|⟨g,_,hd3,⟨D0,hD0,d0⟩,hci,hDL,hpi⟩
  . left;have hf:∀E∈G,¬As (oL l).poly E.poly:=fun E hE ha=>oLne (by rw[hu v.1 hvP' C hC hh E hE ((mAs ha _).mp ((moL l _).mpr hpl)),hCd];omega) ha
    have hH:#(A.filter cM)<=1:=by
     have hR:=bzI (hf C hC) (insert v.1 (A.filter cM)) (λ q hq=>(moL l _).mpr ((mi hq).elim (·▸hpl) λ h=>hql q (f1 h))) (λ q hq=>(mi hq).elim (·▸hh) λ h=>f2 h);rw[Qs λ hm=>e1 (sA (f1 hm)) rfl]at hR;simp only[oL,hCd]at hR;omega
    exact⟨l,hpl,hql,(clc λ q hq=>fm (e2 (sA hq)) (hql q hq)).trans (hL l hf),hH⟩
  right;have⟨E,hE',ha0⟩:=hI D0 (hDL D0 hD0);have hg:=hu v.1 hvP' C hC hh E hE' ((mAs ha0 _).mp d0);have dd0:D0.deg=2:=(dAs ha0).trans (hg▸hCd);have n3:∀l' q r,q≠v.1->r≠v.1->r≠q->inc v.1 l'->inc q l'->inc r l'->¬(cM q/\cM r):=λ l' q r a b c h1 h2 h3 ⟨x,y⟩=>no3C hCd a.symm b.symm c.symm h1 h2 h3 hh x y;have rn:(g.erase D0).Nonempty:=by_contra λ h0=>by
   rw[not_nonempty_iff_eq_empty]at h0;have v4:∀D∈g,D=D0:=fun D hD=>by_contra fun h=>by have:=em h hD;rw[h0]at this;simp at this
   have⟨q,hq⟩:=nne.mpr hemp;have⟨r,hr,h5,l',hlp⟩:=hpi q hq;have hC':∀x∈A,C.mem x:=λ x hx=>let⟨D,hD,hDx⟩:=hci x hx;hg▸(mAs ha0 x).mp (v4 D hD▸hDx);have h3:=(lp3 hlp).2;exact n3 l' q r (e1 (sA hq)) (e1 (sA hr)) h5 h3.1 h3.2.1 h3.2.2 ⟨hC' q hq,hC' r hr⟩
  have rs:∑X∈g.erase D0,X.deg<=1:=by have:=add_sum_erase g IrredCurve.deg hD0;omega
  have⟨D1,d1⟩:=card_eq_one.mp (le_antisymm (by simpa using (sls fun X (_:X∈g.erase D0)=>(dbnd X).1).trans rs) (cp2 rn));have dd:D1.deg=1:=by rw[d1,sum_singleton]at rs;have:=(dbnd D1).1;omega
  have⟨C2,hC2,ha1⟩:=hI D1 (hDL D1 (e2 (d1▸m1s D1)));have c2:C2.deg=1:=(dAs ha1).symm.trans dd;have⟨l,hl⟩:=exL c2;have np:¬inc v.1 l:=fun hpl=>by have:=hu v.1 hvP' C hC hh C2 hC2 ((hl _).mpr hpl);rw[this,hCd]at c2;omega
  have cv:∀q∈A,C.mem q\/inc q l:=λ q hq=>let⟨D,hD,hDq⟩:=hci q hq;if e:D=D0 then o1 (hg▸(mAs ha0 q).mp (e▸hDq)) else o2 ((hl q).mp ((mAs ha1 q).mp (m1 (d1▸em e hD)▸hDq)));have sw:∀q∈A,∀r∈A,r≠q->∀l',lP P l'={v.1,q,r}->(cM q↔¬cM r):=λ q hq r hr h5 l' hlp=>by
   have h3:=(lp3 hlp).2;have nC:=n3 l' q r (e1 (sA hq)) (e1 (sA hr)) h5 h3.1 h3.2.1 h3.2.2;have nl:¬(inc q l/\inc r l):=fun⟨a,b⟩=>np (leq h5.symm h3.2.1 h3.2.2 a b▸h3.1);rcases cv q hq with a|a<;>rcases cv r hr with b|b;exact (nC ⟨a,b⟩).elim;exact⟨λ _ h=>nC ⟨a,h⟩,λ _=>a⟩;exact⟨λ h=>(nC ⟨h,b⟩).elim,λ h=>(h b).elim⟩;exact (nl ⟨a,b⟩).elim
  have u3:∀{l1 l2 a b c},lP P l1={v.1,a,b}->lP P l2={v.1,a,c}->a≠v.1->b≠v.1->b≠a->b=c:=λ {l1 l2 a b c} h1 h2 ha hb hba=>by
   have hQ:=(lp3 h1).2;have hS:=(lp3 h2).2;rcases m3 (show b∈({v.1,a,c}:F RP2) by rw[<-h2,<-leq ha hQ.2.1 hQ.1 hS.2.1 hS.1,h1];simp) with h|h|h;exact (hb h).elim;exact (hba h).elim;exact h
  have eq:#(A.filter cM)=#(A.filter (¬cM ·)):=by
   refine card_bij (λ q hq=>(hpi q (f1 hq)).choose) (λ q hq=>?_) (λ q1 hq1 q2 hq2 he=>?_) (λ r hr=>?_)
   . have⟨hr,h5,l',hlp⟩:=(hpi q (f1 hq)).choose_spec;exact fm hr ((sw q (f1 hq) _ hr h5 l' hlp).mp (f2 hq))
   . have⟨hr1,hrq1,l1,hlp1⟩:=(hpi q1 (f1 hq1)).choose_spec;have⟨hr2,hrq2,l2,hlp2⟩:=(hpi q2 (f1 hq2)).choose_spec
     rw[show (hpi q2 (f1 hq2)).choose=(hpi q1 (f1 hq1)).choose from he.symm]at hlp2;exact u3 (sw3 hlp1) (sw3 hlp2) (e1 (sA hr1)) (e1 (sA (f1 hq1))) hrq1.symm
   have⟨q,hq,hqr,l',hlp⟩:=hpi r (f1 hr);refine⟨q,fm hq ((sw q hq r (f1 hr) hqr.symm l' (sw3 hlp)).mpr (mf hr).2),?_⟩;have⟨hr',hr'q,l2,hlp2⟩:=(hpi q hq).choose_spec;exact u3 hlp2 (sw3 hlp) (e1 (sA hq)) (e1 (sA hr')) hr'q
  refine⟨l,np,⟨C2,hC2,c2,hl⟩,cv,by have:=cfa (s:=A) cM;omega,?_⟩;intro q hq l' hF hJ r hr hY h5 ⟨hy,hz⟩;have⟨r0,hr0,hr0q,l0,hlp0⟩:=hpi q hq;have hO:=(lp3 hlp0).2;rw[leq (e1 (sA hq)) hJ hF hO.2.1 hO.1,hlp0]at hr;rcases m3 hr with rfl|rfl|rfl;exact hY rfl;exact h5 rfl;exact hy ((sw q hq r hr0 hr0q l0 hlp0).mpr hz)
 have⟨hdj,hcp,hsp,_⟩:=ht u;have hU:=f2 huS;set I1:=(Sp u).filter (iL u);set I2:=(Sp u).filter (¬iL u ·);have eP:#P=1+∑A∈Sp u,#A:=by simpa using pSum u.2 hdj hcp hsp (fun _=>True) trivial
 have eC:=pSum u.2 hdj hcp hsp cM hU;have eI:∑A∈I2,#A=2*∑A∈I2,#(A.filter cM):=by rw[X5];exact X1 rfl fun A hA=>(rl (hE u huS A (f1 hA)) (mf hA).2).choose_spec.2.2.2.1
 have eL:∑A∈I1,#A<=#(Sp u)*(3*m):=(sls fun A hA=>(f2 hA).choose_spec.2.2.1).trans<|by rw[X2,Xl];exact mr _ (cfl _ _)
 have eQ:∑A∈I1,#(A.filter cM)<=#(Sp u):=(sls fun A hA=>(f2 hA).choose_spec.2.2.2).trans<|by simpa using cfl (Sp u) (iL u)
 have s1:∑A∈Sp u,#A=(∑A∈I1,#A)+∑A∈I2,#A:=(sfa (Sp u) (iL u) Finset.card).symm;have s2:∑A∈Sp u,#(A.filter cM)=(∑A∈I1,#(A.filter cM))+∑A∈I2,#(A.filter cM):=(sfa (Sp u) (iL u) fun A=>#(A.filter cM)).symm;have h2:#P<=2*#(P.filter cM)+#(Sp u)*(3*m):=by omega
 have hV:#P<=4*n:=by
  have h1:#P*n<=2*(n+2^46*K^2)*n+2^117*K^5*#P:=(mr n h2).trans<|by rw[add_mul];exact ala (mr n (ml 2 ho)) h8
  have:=qmul h1 (by rw[show 4*(2^117*K^5)=2^119*K^5 by ring];exact h6) ((show 4*2*(2^46*K^2)=2^49*K^2 by ring)▸(q2 hK 49 119 2 5).trans h6) h4
  omega
 have cu:#(Sp u)<=2^96*K^4:=mc (hcu.trans ((ml _ hV).trans_eq (by ring))) h4;let L2:=I1.attach.image fun A=>(f2 A.2).choose;refine⟨C,L1∪L2,hCd,?_,?_,?_,?_,?_⟩
 . have:#L1<=m:=cia;have:#L2<=#(Sp u):=cia
   have:m<=2^96*K^4:=hc.trans (by simpa only[pow_one]using q2 hK 21 96 1 4);have:2^96*K^4+2^96*K^4=2^97*K^4:=by ring
   exact (cul _ _).trans (by omega)
 . intro q hZ;by_cases hqC:cM q;exact o1 hqC
   right;have⟨A,hA,hqA⟩:=hcp q hZ (λ e=>hqC (e▸hU))
   by_cases h7:iL u A
   . exact⟨h7.choose,ur (im _ (ma _ ⟨A,fm hA h7⟩)),h7.choose_spec.2.1 q hqA⟩
   have⟨l,_,⟨C2,hC2,c2,hC2l⟩,hci,_,_⟩:=rl (hE u huS A hA) h7;exact⟨(lx C2 (fm hC2 c2)).choose,ul (im _ (ma _ ⟨C2,fm hC2 c2⟩)),(lx C2 (fm hC2 c2)).choose_spec q|>.mp ((hC2l q).mpr (rl (hci q hqA) hqC))⟩
 . change #P<=2*#(P.filter cM)+_;have:#(Sp u)*(3*m)<=2^119*K^5:=mc (h8.trans ((ml _ hV).trans_eq (by ring))) h4;omega
 . change 2*#(P.filter cM)<=_;have:1<=2^97*K^4:=Nat.mul_pos (by positivity) (Nat.pow_pos (by omega))
   have:2*(2^96*K^4)+2^97*K^4=2^98*K^4:=by ring
   omega
 set Q:=P.filter (¬cM ·);set O1:=(qK Q).filter (·∈qK P);set O2:=(qK Q).filter λ l=>∃x∈P.filter (·∉P'),inc x l;set O3:=(qK Q).filter λ l=>l∉qK P/\∀x∈P,x∉P'->¬inc x l;have o1':#O1<=K*#P:=(clc λ _ hl=>f2 hl).trans h9;have o2':#O2<=2^46*K^2*#P:=(buC (s:=P.filter (·∉P')) (k:=#P) (λ l hl=>let⟨x,hx,hxl⟩:=f2 hl;bu hx (fm hl hxl)) λ x _=>by
  have hp:∀l∈O2.filter (inc x),∃q∈lP Q l,q≠x:=λ l hl=>by
   have h2:#(lP Q l)=2:=(mf (f1 (f1 hl))).2;have⟨q,hq⟩:=cp1 (show 0<#((lP Q l).erase x) by by_cases hx:x∈lP Q l<;>[rw[cem hx];rw[erase_eq_of_notMem hx]]<;>omega);exact⟨q,e2 hq,e1 hq⟩
  exact card_le_card_of_injOn (λ l=>if h:l∈O2.filter (inc x) then (hp l h).choose else x)
   (fun l hl=>by dsimp;rw[XK (mC hl)];exact mCm (mf (lp1 (hp l (mC hl)).choose_spec.1)).1)
   (fun l1 h1 l2 h2 he=>by dsimp at he;rw[XK (mC h1),XK (mC h2)]at he;exact leq (hp l1 (mC h1)).choose_spec.2 (lp2 (hp l1 (mC h1)).choose_spec.1) (f2 (mC h1)) (he▸lp2 (hp l2 (mC h2)).choose_spec.1) (f2 (mC h2)))).trans (mr _ hd)
 have o3':#O3<=2^94*K^4*#P:=by
  let lOf (v:P):=if v.1∈S then (Sp v).image λ A=>if h:iL v A then h.choose else v.1 else ∅;have hs:O3⊆P.attach.biUnion lOf:=λ l hl=>by
   rcases mf hl with⟨hlQ,hnP,hnb⟩;have h2:#(lP Q l)=2:=(mf hlQ).2;have hge2:2<=#(lP P l):=h2▸clc (filter_subset_filter _ (fs _ _));have hne2:#(lP P l)≠2:=fun e=>hnP (fm (msl.mpr (by omega)) e);have⟨x,hxP,hxnQ⟩:=exists_mem_notMem_of_card_lt_card (by omega:#(lP Q l)<#(lP P l));rcases mf hxP with⟨hx,hxl⟩;have hxC:cM x:=by_contra fun h=>hxnQ (fm (fm hx h) hxl);have hT:x∈S:=fm (by_contra fun h=>hnb x hx h hxl) hxC;have⟨q,hq,r,hr,hqr⟩:=one_lt_card.mp (by omega:1<#(lP Q l));have hy:=(mf (lp1 hq)).2;have hz:=(mf (lp1 hr)).2;have hW:q≠x:=fun e=>hy (e▸hxC);have⟨A,hA,hqA⟩:=(ht ⟨x,hx⟩).2.1 q (f1 (lp1 hq)) hW;rcases hE ⟨x,hx⟩ hT A hA with h7|⟨_,_,_,_,_,v3⟩
   . exact bu (ma _ ⟨x,hx⟩) (by dsimp[lOf];rw[if_pos hT];exact mIm ⟨A,hA,by rw[XK h7];exact leq hW (h7.choose_spec.2.1 q hqA) h7.choose_spec.1 (lp2 hq) hxl⟩)
   exact (v3 q hqA l hxl (lp2 hq) r (fm (f1 (lp1 hr)) (lp2 hr)) (λ e=>hz (e▸hxC)) hqr.symm ⟨hy,hz⟩).elim
  exact ((clc hs).trans (cbi.trans (sls fun v _=>by dsimp[lOf];split_ifs<;>[exact cil;simp]))).trans hB
 have h1:#(qK Q)<=#O1+#O2+#O3:=(clc λ l hl=>if h1:l∈qK P then ul (ul (fm hl h1)) else if h2:∃x∈P.filter (·∉P'),inc x l then ul (ur (fm hl h2)) else ur (fm hl ⟨h1,λ x hx hn hxl=>h2 ⟨x,fm hx hn,hxl⟩⟩)).trans ((cul _ _).trans (Nat.add_le_add_right (cul _ _) _));have ks:K+2^46*K^2+2^94*K^4<=2^95*K^4:=by
  have:K<=2^93*K^4:=by simpa only[pow_zero,pow_one,XH]using q2 hK 0 93 1 4
  have:=q2 hK 46 93 2 4;have:2^93*K^4+2^93*K^4+2^94*K^4=2^95*K^4:=by ring
  omega
 exact (show #(qK Q)<=(K+2^46*K^2+2^94*K^4)*#P by rw[add_mul,add_mul];omega).trans (mr _ ks)
end E_
end
section
open scoped BigOperators Classical Pointwise
open Finset Real
namespace E_
namespace G4
abbrev R:=Q3
abbrev FS:=Q7
lemma mf {α}{s:FS α}{p}[DecidablePred p]{a}:a∈s.filter p↔a∈s/\p a:=QG
lemma mi {α β}[DecidableEq β]{s:FS α}{f:α->β}{b}:b∈s.image f↔∃a∈s,f a=b:=QH
lemma mp {α β}{s:FS α}{t:FS β}{p}:p∈s×ˢt↔p.1∈s/\p.2∈t:=QU
lemma ms {α}[DecidableEq α]{s t:FS α}{a}:a∈s\t↔a∈s/\a∉t:=QM
lemma mn {α}[DecidableEq α]{s t:FS α}{a}:a∈s∩t↔a∈s/\a∈t:=QN
lemma mc {α}{s:FS α}{a}:a∈(s:Set α)↔a∈s:=QW
lemma fs {α}{s:FS α}{p}[DecidablePred p]:s.filter p⊆s:=QD p s
lemma mio {α β}[DecidableEq β]{s:FS α}(f:α->β){a}(h:a∈s):f a∈s.image f:=QI f h
lemma ari {G}[AddCommGroup G](a:G):Function.Injective (a+·):=add_right_injective a
lemma dl {α}{s t:FS α}(h:∀a∈s,a∉t):Disjoint s t:=disjoint_left.2 h
lemma sn (a:R):0<=a^2:=sq_nonneg a
lemma sc {α β}[AddCommMonoid β]{s:FS α}{f g:α->β}(h:∀x∈s,f x=g x):∑x∈s,f x=∑x∈s,g x:=X1 rfl h
lemma cf {α}(p:α->Prop)[DecidablePred p](s:FS α):#(s.filter p)=∑a∈s,if p a then 1 else 0:=Qy p s
lemma nn (n:ℕ):(0:R)<=n:=Xt n
lemma nle {a b:ℕ}(h:a<=b):(a:R)<=b:=Nat.cast_le.2 h
lemma mll {a b c:R}(h:b<=c)(ha:0<=a):a*b<=a*c:=mul_le_mul_of_nonneg_left h ha
lemma mlr {a b c:R}(h:a<=b)(hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
lemma sls {α}{s t:FS α}{f:α->R}(h:s⊆t)(hf:∀x,0<=f x):∑x∈s,f x<=∑x∈t,f x:=sum_le_sum_of_subset_of_nonneg h λ x _ _=>hf x
lemma pl {a b:R}(ha:0<=a)(h:a<=b)(k:ℕ):a^k<=b^k:=pow_le_pow_left₀ ha h k
lemma cl {α}{s t:FS α}(h:s⊆t):#s<=#t:=Qn h
lemma ci {α β}{s:FS α}{t:FS β}(f:α->β)(h:Set.MapsTo f s t)(hi:Set.InjOn f s):#s<=#t:=card_le_card_of_injOn f h hi
lemma cg {α β}[DecidableEq β]{s:FS α}{f:α->β}(h:Function.Injective f):#(s.image f)=#s:=Ql s h
lemma elav {α}{s:FS α}(hs:s.Nonempty)(f:α->R)(c:R)(h:∑x∈s,f x<=#s*c):∃x∈s,f x<=c:=by by_contra! H;have:=sum_lt_sum_of_nonempty hs H;simp at this;linarith
lemma sbal {α}(A B:FS α):(#A:R)+#(B\A)=(#B:R)+#(A\B):=by have:=card_sdiff_add_card_inter A B;have:=card_sdiff_add_card_inter B A;rw[inter_comm] at this;exact_mod_cast (by omega:#A+#(B\A)=#B+#(A\B))
lemma dbal {α}{s t:FS α}(h:s⊆t):(#s:R)+#(t\s)=#t:=by have:=card_sdiff_add_card_eq_card h;exact_mod_cast (by omega:#s+#(t\s)=#t)
lemma slu {α}{s t1 t2:FS α}{f:α->R}(h0:∀x,0<=f x)(hs:s⊆t1∪t2):∑x∈s,f x<=∑x∈t1,f x+∑x∈t2,f x:=by
 have:=sls hs h0;have:=sum_union_inter (s₁:=t1) (s₂:=t2) (f:=f);have:0<=∑x∈t1∩t2,f x:=sum_nonneg λ x _=>h0 x;linarith
lemma sfm {α β γ}(s:FS α)(u:FS β)(t:FS γ)(f:α->γ)(g:β->γ)(h:∀a∈s,∀b∈u,f a=g b->f a∈t):
 ∑c∈t,#{x∈s|f x=c}*#{y∈u|g y=c}=#{q∈s×ˢu|f q.1=g q.2}:=by
 have h1:∀c,#{x∈s|f x=c}*#{y∈u|g y=c}=∑q∈s×ˢu,if f q.1=c/\g q.2=c then 1 else 0:=λ c=>by rw[<-Qx,<-cf];congr 1;ext ⟨a,b⟩;simp;tauto
 simp_rw[h1];rw[X6,cf];refine sc λ ⟨a,b⟩ hab=>?_
 rw[QU] at hab;by_cases he:f a=g b
 · have hf:=h a hab.1 b hab.2 he;rw[if_pos he,<-cf]
   have:{c∈t|f a=c/\g b=c}={f a}:=by ext c;simp only[QG,QS];exact ⟨λ ⟨_,h1,_⟩=>h1.symm,λ hc=>⟨hc▸hf,hc.symm,hc▸he.symm⟩⟩
   rw[this,Qw]
 · rw[if_neg he];exact sum_eq_zero λ c _=>if_neg λ ⟨h1,h2⟩=>he (h1.trans h2.symm)
theorem jy {G:Type*} [AddCommGroup G]
    (A B:Q7 G) (Γ : Q7 (G × G)) (hΓ : Γ ⊆ A ×ˢ B)
    (n:ℕ) (h7:A.card<=n) (h6:B.card<=n)
    (δ:Q3) (h8:0 < δ)
    (hΓcard:δ*(n:Q3)^2<=(Γ.card:Q3))
    (h0:((Γ.image (λ p => p.1+p.2)).card:Q3)<=(n:Q3)) :
    ∃ A'⊆A,(δ / 4)*(n:Q3)<=(A'.card:Q3) /\
      (((A' - A').card:Q3)<=(1024 / δ^5)*(n:Q3)):=by
 by_cases hn0:n=0;· subst hn0;exact ⟨∅,empty_subset _,by simp,by simp⟩
 have hn:(0:R) < n:=Xu.2 (Nat.pos_of_ne_zero hn0);let M b:={a∈A|(a,b)∈Γ};let N a:={b∈B|(a,b)∈Γ};have nM:∀{a b},a∈M b↔(a,b)∈Γ:=⟨λ h=>(mf.1 h).2,λ h=>mf.2 ⟨(mp.1 (hΓ h)).1,h⟩⟩
 have nN:∀{a b},b∈N a↔(a,b)∈Γ:=⟨λ h=>(mf.1 h).2,λ h=>mf.2 ⟨(mp.1 (hΓ h)).2,h⟩⟩
 have sM:∑b∈B,(#(M b):R)=#Γ:=by
  have:#Γ=∑b∈B,#(M b):=by rw[<-inter_eq_right.2 hΓ,<-filter_mem_eq_inter,cf,sum_product_right];simp_rw[M,cf]
  exact_mod_cast this.symm
 have hcs:δ^2*(n:R)^3<=∑b∈B,(#(M b):R)^2:=by
  have:(#Γ:R)^2<=#B*∑b∈B,(#(M b):R)^2:=by rw[<-sM];exact sq_sum_le_card_mul_sum_sq
  nlinarith[pl (by positivity) hΓcard 2,mlr (nle h6) (sum_nonneg (s:=B) λ b _=>sn (#(M b):R))]
 let D:={p∈A×ˢA|(#(N p.1∩N p.2):R) < δ^2/16*n};have dS:∀{x y},(x,y)∈D↔(y,x)∈D:=λ {x y}=>by simp only[D,QG,QU,inter_comm];tauto
 let bi (U:FS G):=#{p∈U×ˢU|p∈D};have sD:∑b∈B,(bi (M b):R)<=δ^2/16*(n:R)^3:=by
  have h1:∑b∈B,bi (M b)=∑p∈D,#(N p.1∩N p.2):=by
   have hL:∀b,bi (M b)=∑p∈D,if (p.1,b)∈Γ/\(p.2,b)∈Γ then 1 else 0:=λ b=>by dsimp[bi];rw[<-cf];congr 1;ext ⟨x,y⟩;simp[nM];tauto
   simp_rw[hL];rw[X6];refine sc λ p _=>?_;rw[<-cf];congr 1;ext b;simp[nN];exact λ h _=>(mp.1 (hΓ h)).2
  rw[show ∑b∈B,(bi (M b):R)=∑p∈D,(#(N p.1∩N p.2):R) by exact_mod_cast h1]
  have h2:∑p∈D,(#(N p.1∩N p.2):R)<=#D*(δ^2/16*n):=(QZ (s:=D) λ p hp=>Xq (mf.1 hp).2).trans_eq (by simp)
  have h3:(#D:R)<=(n:R)^2:=by have:(#D:R)<=#A*#A:=(by exact_mod_cast (cl fs).trans_eq (Qx A A));nlinarith[nle h7]
  nlinarith[mlr h3 (show 0<=δ^2/16*(n:R) by positivity)]
 obtain ⟨b0,_,hb0⟩:∃b0∈B,0 < (#(M b0):R)^2-8*bi (M b0)-δ^2/4*(n:R)^2:=by
  by_contra! h;have h1:=sum_nonpos h;simp only[sum_sub_distrib,<-X5,X2,nsmul_eq_mul] at h1
  have:0 < δ^2/4*(n:R)^3:=by positivity
  nlinarith[mlr (nle h6) (show 0<=δ^2/4*(n:R)^2 by positivity)]
 let U:=M b0;have uA:U⊆A:=fs;have uC:δ/2*n<=#U:=by nlinarith[nn (bi U),nn #U,show (0:R)<=δ/2*n by positivity]
 have uB:8*(bi U:R) < (#U:R)^2:=by nlinarith[show (0:R)<=δ^2/4*(n:R)^2 by positivity]
 let bd a:=#{a'∈U|(a,a')∈D};let A':={a∈U|(bd a:R)<=#U/4};have u':A'⊆U:=fs;have sB:∑a∈U,(bd a:R)=bi U:=by
  have:bi U=∑a∈U,bd a:=by dsimp[bi,bd];rw[cf,sum_product];simp_rw[cf]
  exact_mod_cast this.symm
 have aC:δ/4*n<=#A':=by
  have:(#(U\A'):R)*(#U/4)<=bi U:=by
   rw[<-sB];exact ((by simp:(#(U\A'):R)*(#U/4)=∑_a∈U\A',((#U:R)/4)).trans_le (QZ λ a ha=>by have ⟨h1,h2⟩:=ms.1 ha;simp only[A',QG,h1,true_and,not_le] at h2;linarith)).trans (sls QE λ _=>nn _)
  nlinarith[dbal u']
 refine ⟨A',u'.trans uA,aC,?_⟩;let S:=Γ.image λ p=>p.1+p.2
 have h5:∀d∈A'-A',∃p:G×G,p.1∈A'/\p.2∈A'/\p.1-p.2=d:=λ d hd=>by rcases mem_sub.1 hd with ⟨a,ha,b,hb,rfl⟩;exact ⟨(a,b),ha,hb,rfl⟩
 let w d:G×G:=if h:d∈A'-A' then (h5 d h).choose else (0,0);have hw:∀d∈A'-A',(w d).1∈A'/\(w d).2∈A'/\(w d).1-(w d).2=d:=λ d h=>by dsimp[w];rw[XK h];exact (h5 d h).choose_spec
 let Ug d:={a∈U|((w d).1,a)∉D/\(a,(w d).2)∉D};let Q:={q∈(A'-A')×ˢU×ˢB×ˢB|q.2.1∈Ug q.1/\q.2.2.1∈N (w q.1).1∩N q.2.1/\q.2.2.2∈N q.2.1∩N (w q.1).2};have q1:(#Q:R)<=(n:R)^4:=by
  have h1:#Q<=#(S×ˢS×ˢS×ˢS):=by
   refine ci (λ q=>((w q.1).1+q.2.2.1,q.2.1+q.2.2.1,q.2.1+q.2.2.2,(w q.1).2+q.2.2.2)) ?_ ?_
   · intro ⟨d,a,b1,b2⟩ hq;simp only[QW,Q,QG,QU,QN,nN] at hq
     have ⟨_,_,⟨h1,h2⟩,⟨h3,h4⟩⟩:=hq;simp only[QW,QU,S,QH];exact ⟨⟨(_,b1),h1,rfl⟩,⟨(a,b1),h2,rfl⟩,⟨(a,b2),h3,rfl⟩,⟨(_,b2),h4,rfl⟩⟩
   · intro ⟨c,a,b1,b2⟩ h1 ⟨d,x,y,z⟩ h2 hE;simp only[QW,Q,QG,QU] at h1 h2
     have hd:c=d:=by
      have hs:=Q9 (λ t:G×G×G×G=>t.1-t.2.1+t.2.2.1-t.2.2.2) hE;dsimp at hs
      rw[<-(hw c h1.1.1).2.2,<-(hw d h2.1.1).2.2];abel_nf at hs ⊢;exact hs
     simp only[Prod.mk.injEq] at hE;have ⟨e1,e3,e5,_⟩:=hE;subst hd;have:=add_left_cancel e1;subst this;have:=add_right_cancel e3;subst this;exact Qe rfl (Qe rfl (Qe rfl (add_left_cancel e5)))
  simp only[Qx] at h1;exact (by exact_mod_cast (by linarith[show #S*(#S*(#S*#S))=#S^4 by ring]:#Q<=#S^4):(#Q:R)<=(#S:R)^4).trans (pl (nn _) h0 4)
 have q2:#Q=∑d∈A'-A',∑a∈Ug d,#(N (w d).1∩N a)*#(N a∩N (w d).2):=by
  simp_rw[Q,cf,sum_product,Ug,sum_filter];refine sc λ d _=>sc λ a ha=>?_
  by_cases h:((w d).1,a)∉D/\(a,(w d).2)∉D
  · simp only[QG,ha,true_and,h]
    have h1:#{p∈B×ˢB|p.1∈N (w d).1∩N a/\p.2∈N a∩N (w d).2}=#(N (w d).1∩N a)*#(N a∩N (w d).2):=by
     rw[<-Qx];congr 1;ext ⟨b1,b2⟩;simp only[QG,QU,QN,nN];exact ⟨λ ⟨_,x,y⟩=>⟨x,y⟩,λ ⟨x,y⟩=>⟨⟨(mp.1 (hΓ x.1)).2,(mp.1 (hΓ y.1)).2⟩,x,y⟩⟩
    rw[<-h1,cf,sum_product];simp
  · simp only[QG,ha,true_and,h,false_and,↓reduceIte,sum_const_zero]
 have q3:(#(A'-A'):R)*(δ/4*n)*(δ^2/16*n)^2<=#Q:=by
  rw[show (#Q:R)=∑d∈A'-A',∑a∈Ug d,(#(N (w d).1∩N a):R)*#(N a∩N (w d).2) by exact_mod_cast q2]
  refine (by simp[XB]:(#(A'-A'):R)*(δ/4*n)*(δ^2/16*n)^2=∑_d∈A'-A',(δ/4*n)*(δ^2/16*n)^2).trans_le (QZ λ d hd=>?_)
  set a1:=(w d).1;set a2:=(w d).2;have ⟨ha1,ha2,_⟩:=hw d hd;have gC:δ/4*n<=#(Ug d):=by
   have hs:U\Ug d⊆{a∈U|(a1,a)∈D}∪{a∈U|(a2,a)∈D}:=λ a ha=>by simp only[QM,QJ,QG,Ug,dS (x:=a2)] at ha ⊢;tauto
   have:(#(U\Ug d):R)<=(bd a1:R)+bd a2:=by exact_mod_cast (cl hs).trans (Qo _ _)
   linarith[dbal (QD (λ a=>(a1,a)∉D/\(a,a2)∉D) U),(mf.1 ha1).2,(mf.1 ha2).2]
  calc (δ/4*n)*(δ^2/16*n)^2<=#(Ug d)*(δ^2/16*n)^2:=mlr gC (sn _)
   _=∑_a∈Ug d,(δ^2/16*n)^2:=by simp
   _<=_:=QZ λ a ha=>by
    have ⟨hUa,h1,h2⟩:=mf.1 ha;have c1:δ^2/16*n<=#(N a1∩N a):=by by_contra! h;exact h1 (mf.2 ⟨mp.2 ⟨uA (u' ha1),uA hUa⟩,h⟩)
    have c2:δ^2/16*n<=#(N a∩N a2):=by by_contra! h;exact h2 (mf.2 ⟨mp.2 ⟨uA hUa,uA (u' ha2)⟩,h⟩)
    rw[sq];exact mul_le_mul c1 c2 (by positivity) (nn _)
 rw[div_mul_eq_mul_div,le_div_iff₀ (pow_pos h8 5)];nlinarith[q3.trans q1,pow_pos hn 3,show (#(A'-A'):R)*(δ/4*n)*(δ^2/16*n)^2=(#(A'-A'):R)*(δ^5*(n:R)^3)/1024 by ring]
theorem kB {G:Type*} [AddCommGroup G]
    (A B:Q7 G) (Γ : Q7 (G × G)) (hΓ : Γ ⊆ A ×ˢ B)
    (n:ℕ) (h4:A.card<=n) (h3:B.card<=n)
    (δ:Q3) (h5:0 < δ)
    (hΓcard:δ*(n:Q3)^2<=(Γ.card:Q3))
    (h0:((Γ.image (λ p => p.1+p.2)).card:Q3)<=(n:Q3)) :
    ∃ B'⊆B,(δ / 4)*(n:Q3)<=(B'.card:Q3) /\
     (((B' - B').card:Q3)<=(1024 / δ^5)*(n:Q3)):=by
 let Γ':=Γ.image Prod.swap;have h1:Γ'⊆B×ˢA:=λ _ h=>by rcases QH.1 h with ⟨q,hq,rfl⟩;exact mp.2 (mp.1 (hΓ hq)).symm
 have h2:Γ'.image (λ p=>p.1+p.2)=Γ.image (λ p=>p.1+p.2):=by
  ext x;simp only[Γ',QH];constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩;exact ⟨q,hq,XC _ _⟩
  · rintro ⟨q,hq,rfl⟩;exact ⟨q.swap,⟨q,hq,rfl⟩,XC _ _⟩
 exact jy B A Γ' h1 n h3 h4 δ h5 (by simpa[Γ',Ql _ Prod.swap_injective] using hΓcard) (by simpa[h2] using h0)
section
variable {G:Type*}[AddCommGroup G]
def dr (A:FS G)(d:G):ℕ:=#{p∈A×ˢA|p.1-p.2=d}
lemma q03 (A:FS G)(d:G):dr A d=#{a∈A|a-d∈A}:=
 card_bij (λ p _=>p.1)
  (λ ⟨a,b⟩ hp=>by have ⟨hP,hs⟩:=mf.1 hp;have ⟨ha,hb⟩:=mp.1 hP;exact mf.2 ⟨ha,by convert hb using 1;rw[<-hs];abel⟩)
  (λ ⟨a1,b1⟩ h1 ⟨a2,b2⟩ h2 ha=>by
   have s1:=(mf.1 h1).2;have s2:=(mf.1 h2).2
   exact Qe ha (by dsimp at ha s1 s2;rw[show b1=a1-d by rw[<-s1];abel,show b2=a2-d by rw[<-s2];abel,ha]))
  λ a ha=>by have ⟨ha,hd⟩:=mf.1 ha;exact ⟨(a,a-d),mf.2 ⟨mp.2 ⟨ha,hd⟩,sub_sub_cancel a d⟩,rfl⟩
lemma q1j (A:FS G)(d:G):dr A d=#{a∈A|a+d∈A}:=by
 rw[q03];refine card_bij (λ a _=>a-d) (λ a ha=>by have ⟨ha,hd⟩:=mf.1 ha;exact mf.2 ⟨hd,by simpa using ha⟩)
  (λ _ _ _ _ h=>sub_left_inj.1 h) λ b hb=>by have ⟨hb,hd⟩:=mf.1 hb;exact ⟨b+d,mf.2 ⟨hd,by simpa using hb⟩,by abel⟩
lemma q1i (A:FS G)(d:G):dr A (-d)=dr A d:=by rw[q03,q1j];simp
lemma q0i (A:FS G)(d:G):dr A d<=#A:=by rw[q03];exact card_filter_le _ _
lemma q1d (A:FS G):∑d∈A-A,dr A d=#A^2:=by
 have h:=card_eq_sum_card_fiberwise (s:=A×ˢA) (t:=A-A) (f:=λ p:G×G=>p.1-p.2) λ p hp=>sub_mem_sub (mp.1 hp).1 (mp.1 hp).2
 rw[Qx,<-sq] at h;exact h.symm
lemma ecub (A:FS G):∑d∈A-A,(dr A d:R)^2<=(#A:R)^3:=by
 have:∑d∈A-A,(dr A d:R)^2<=(∑d∈A-A,(dr A d:R))*#A:=by rw[X4];exact QZ λ d _=>by rw[sq];exact mll (nle (q0i A d)) (nn _)
 have:∑d∈A-A,(dr A d:R)=(#A:R)^2:=by exact_mod_cast q1d A
 nlinarith
lemma q1b (A:FS G)(d1 d2:G):(dr A d1:R)+dr A d2-#A<=dr A (d1+d2):=by
 let S1:={a∈A|a-d1∈A};let S2:={a∈A|a+d2∈A};have h1:=card_inter_add_card_union S1 S2;have h2:=cl (QF (s:=S1) (t:=S2) fs fs);have h3:#(S1∩S2)<=dr A (d1+d2):=by
  rw[q03];refine ci (·+d2) (λ a ha=>?_) λ _ _ _ _ h=>add_right_cancel h
  have ⟨a1,a2⟩:=mn.1 (mc.1 ha);refine mc.2 (mf.2 ⟨(mf.1 a2).2,?_⟩);rw[show a+d2-(d1+d2)=a-d1 by abel];exact (mf.1 a1).2
 have:dr A d1+dr A d2<=dr A (d1+d2)+#A:=by rw[q03,q1j];dsimp[S1,S2] at h1 h2 h3;omega
 have:(dr A d1:R)+dr A d2<=dr A (d1+d2)+#A:=by exact_mod_cast this
 linarith
lemma e2g (A:FS G)(hA:A.Nonempty)(δ:R)(hδ0:0<=δ)(hδ:δ<=1/100000)(hE:(1-δ)*(#A:R)^3<=∑d∈A-A,(dr A d:R)^2):
  ∃(H:AddSubgroup G)(F:FS G)(x:G),(∀g,g∈F↔g∈H)/\(#(A\F.image (x+·)):R)<=100*δ*#A/\(#(F.image (x+·)\A):R)<=3/100*#A/\
   (1-100*δ)*#A<=#F/\(#F:R)<=102/100*#A/\∑d∈(A-A)\F,(dr A d:R)<=100*δ*(#A:R)^2:=by
 set m:R:=(#A:R);have hm:0 < m:=Xu.2 hA.card_pos;have h4:∑d∈A-A,(dr A d:R)=m^2:=by dsimp[m];exact_mod_cast q1d A
 let S (a:R):={d∈A-A|a*m<=dr A d};have h3:∀e:R,0 < e->∑d∈(A-A)\S (1-e),(dr A d:R)<=(δ/e)*m^2:=λ e he=>by
  have hq:∑d∈A-A,(dr A d:R)*(m-dr A d)<=δ*m^3:=by
   have:∑d∈A-A,(dr A d:R)*(m-dr A d)=m*∑d∈A-A,(dr A d:R)-∑d∈A-A,(dr A d:R)^2:=by rw[X5,<-sum_sub_distrib];exact sc λ _ _=>by ring
   rw[this,h4];nlinarith
  have:e*m*∑d∈(A-A)\S (1-e),(dr A d:R)<=δ*m^3:=by
   rw[X5];refine le_trans (QZ λ d hd=>?_) ((sum_le_sum_of_subset_of_nonneg QE λ d _ _=>?_).trans hq)
   · have ⟨hAA,hn⟩:=ms.1 hd;have:(dr A d:R) < (1-e)*m:=by by_contra! h;exact hn (mf.2 ⟨hAA,h⟩)
     nlinarith[nn (dr A d)]
   · have:(dr A d:R)<=m:=by dsimp[m];exact nle (q0i A d)
     nlinarith[nn (dr A d)]
  rw[div_mul_eq_mul_div,le_div_iff₀ he];nlinarith
 have h8:∀e:R,0 < e->(1-δ/e)*m<=#(S (1-e)):=λ e h0=>by
  have:∑d∈S (1-e),(dr A d:R)+∑d∈(A-A)\S (1-e),(dr A d:R)=m^2:=by rw[XC,sum_sdiff fs,h4]
  have:∑d∈S (1-e),(dr A d:R)<=#(S (1-e))*m:=(QZ λ d _=>(by dsimp[m];exact nle (q0i A d):(dr A d:R)<=m)).trans_eq (by simp)
  nlinarith[h3 e h0]
 have hl:∀a:R,0 < a->(#(S a):R)<=m/a:=λ a ha=>by
  have:(#(S a):R)*(a*m)<=m^2:=by rw[<-h4];exact ((by simp:(#(S a):R)*(a*m)=∑_d∈S a,(a*m)).trans_le (QZ λ _ h=>(mf.1 h).2)).trans (sls fs λ _=>nn _)
  rw[le_div_iff₀ ha];nlinarith
 have hc:∀b e:R,0 < b->0 < e->(#(S b\S (1-e)):R)<=(δ/(b*e))*m:=λ b e hb h0=>by
  have:(#(S b\S (1-e)):R)*(b*m)<=(δ/e)*m^2:=(((by simp:(#(S b\S (1-e)):R)*(b*m)=∑_d∈S b\S (1-e),(b*m)).trans_le (QZ λ _ h=>(mf.1 (ms.1 h).1).2)).trans (sls (sdiff_subset_sdiff fs Subset.rfl) λ _=>nn _)).trans (h3 e h0)
  rw[div_mul_eq_mul_div,le_div_iff₀ (mul_pos hb h0)];have:(δ/e)*m^2*e=δ*m^2:=by field_simp
  nlinarith
 have h5:∀{a b c:R}{d1 d2},0 < c->c<=a+b-1->d1∈S a->d2∈S b->d1+d2∈S c:=λ {a b c d1 d2} hp hle h1 h2=>by
  have hr:c*m<=dr A (d1+d2):=by nlinarith[q1b A d1 d2,(mf.1 h1).2,(mf.1 h2).2]
  have ⟨⟨x,y⟩,hxy⟩:=QB.1 (by exact_mod_cast lt_of_lt_of_le (mul_pos hp hm) hr:0 < dr A (d1+d2))
  have ⟨hP,hs⟩:=mf.1 hxy;exact mf.2 ⟨hs▸sub_mem_sub (mp.1 hP).1 (mp.1 hP).2,hr⟩
 have h7:∀{a d},d∈S a->-d∈S a:=λ hd=>by
  have ⟨hAA,hr⟩:=mf.1 hd;rcases mem_sub.1 hAA with ⟨x,hx,y,hy,rfl⟩
  exact mf.2 ⟨by convert sub_mem_sub hy hx using 1;abel,by rwa[q1i]⟩
 have hg:∀{a b},a<=b->S b⊆S a:=λ h _ hd=>mf.2 ⟨(mf.1 hd).1,by nlinarith[(mf.1 hd).2]⟩
 let F:=S (2/3);have hw:∀{d1 d2},d1∈F->d2∈F->d1+d2∈F:=λ {d1 d2} h1 h2=>by
  have hd:d1+d2∈S (1/3):=h5 (by norm_num) (by norm_num) h1 h2;set d:=d1+d2
  have hsh:(S (11/12)).image (d+·)⊆S (1/4):=λ x hx=>by rcases mi.1 hx with ⟨t,ht,rfl⟩;exact h5 (by norm_num) (by norm_num) hd ht
  have h1':=h8 (1/12) (by norm_num);have h2':=hc (1/4) (1/12) (by norm_num) (by norm_num)
  have hf:((S (11/12)).image (d+·)∩S (11/12)).Nonempty:=by
   by_contra hem;rw[not_nonempty_iff_eq_empty] at hem
   have hs:(S (11/12)).image (d+·)⊆S (1/4)\S (11/12):=λ x hx=>ms.2 ⟨hsh hx,λ h2=>QY x (hem▸mn.2 ⟨hx,h2⟩)⟩
   have:(#(S (11/12)):R)<=#(S (1/4)\S (11/12)):=by rw[<-cg (ari d)];exact nle (cl hs)
   norm_num at h1' h2';nlinarith
  have ⟨_,hx⟩:=hf;have ⟨hx1,hx2⟩:=mn.1 hx;rcases mi.1 hx1 with ⟨t,ht,rfl⟩
  have:=(h5 (c:=2/3) (by norm_num) (by norm_num) hx2 (h7 ht));rwa[add_neg_cancel_right] at this
 let H:AddSubgroup G:={carrier:=F,add_mem':=hw,neg_mem':=h7,zero_mem':=by have ⟨a,ha⟩:=hA;refine mf.2 ⟨by simpa using sub_mem_sub ha ha,?_⟩;rw[q03];simp;nlinarith}
 have h9:S (99/100)⊆F:=hg (by norm_num)
 have ho:(1-100*δ)*m<=#F:=by have h1:=h8 (1/100) (by norm_num);have:=nle (cl h9);norm_num at h1;nlinarith
 have hz:(#F:R)<=102/100*m:=by have:=dbal h9;have h1:=hl (99/100) (by norm_num);have h2:=hc (2/3) (1/100) (by norm_num) (by norm_num);norm_num at h1 h2;nlinarith
 have h6:∑d∈(A-A)\F,(dr A d:R)<=100*δ*m^2:=by
  have:=sls (sdiff_subset_sdiff (Subset.refl (A-A)) h9) λ d=>nn (dr A d);have h2:=h3 (1/100) (by norm_num);norm_num at h2;linarith
 have hsout:∑x∈A,(#(A\F.image (x+·)):R)<=100*δ*m^2:=by
  have hn:∑x∈A,#(A\F.image (x+·))=∑d∈(A-A)\F,dr A d:=by
   have h1:∀x,#(A\F.image (x+·))=#{a∈A|a-x∉F}:=λ x=>by
    congr 1;ext a;simp only[QM,QG,QH];exact ⟨λ ⟨ha,hn⟩=>⟨ha,λ hm=>hn ⟨a-x,hm,by abel⟩⟩,λ ⟨ha,hn⟩=>⟨ha,λ ⟨h,hh,e⟩=>hn (by convert hh using 1;rw[<-e];abel)⟩⟩
   have h2:#{p∈A×ˢA|p.1-p.2∉F}=∑x∈A,#(A\F.image (x+·)):=by rw[cf,sum_product_right];simp_rw[h1,cf]
   rw[<-h2,card_eq_sum_card_fiberwise (f:=λ p:G×G=>p.1-p.2) (t:=(A-A)\F)]
   · refine sc λ d hd=>by congr 1;ext p;simp only[QG];exact ⟨λ ⟨⟨a,_⟩,b⟩=>⟨a,b⟩,λ ⟨a,b⟩=>⟨⟨a,b▸(ms.1 hd).2⟩,b⟩⟩
   · intro p hp;have ⟨hP,hn⟩:=mf.1 hp;exact ms.2 ⟨sub_mem_sub (mp.1 hP).1 (mp.1 hP).2,hn⟩
  rw[show ∑x∈A,(#(A\F.image (x+·)):R)=∑d∈(A-A)\F,(dr A d:R) by exact_mod_cast hn];exact h6
 have ⟨x,_,hx⟩:=elav hA (λ x=>(#(A\F.image (x+·)):R)) (100*δ*m) (by nlinarith)
 have hu:(#(F.image (x+·)\A):R)<=3/100*m:=by have:=sbal A (F.image (x+·));rw[cg (ari x)] at this;nlinarith
 exact ⟨H,F,x,λ _=>Iff.rfl,hx,hu,ho,hz,h6⟩
lemma ssub (J K:AddSubgroup G)(P Q:FS G)(h1:∀g,g∈P↔g∈J)(h2:∀g,g∈Q↔g∈K)(hg:(#P:R)/2 < #(P∩Q)):P⊆Q:=λ h hh=>by
 have h0:((P∩Q).image (h+·)∩(P∩Q)).Nonempty:=by
  by_contra hem;rw[not_nonempty_iff_eq_empty] at hem
  have hle:=cl (QF (s:=(P∩Q).image (h+·)) (λ z hz=>by rcases mi.1 hz with ⟨t,ht,rfl⟩;exact (h1 _).2 (J.add_mem ((h1 _).1 hh) ((h1 _).1 (mn.1 ht).1))) (inter_subset_left (s₂:=Q)))
  rw[Qq (disjoint_iff_inter_eq_empty.2 hem),cg (ari h)] at hle;have:2*(#(P∩Q):R)<=#P:=by exact_mod_cast (by omega:2*#(P∩Q)<=#P)
  linarith
 have ⟨_,hz⟩:=h0;have ⟨z1,z2⟩:=mn.1 hz;rcases mi.1 z1 with ⟨t,ht,rfl⟩
 rw[show h=(h+t)-t by abel];exact (h2 _).2 (K.sub_mem ((h2 _).1 (mn.1 z2).2) ((h2 _).1 (mn.1 ht).2))
lemma seq (A B F F':FS G)(H H':AddSubgroup G)(n:ℕ)(e:R)(hH:∀g,g∈F↔g∈H)(h5:∀g,g∈F'↔g∈H')
  (hn:(0:R) < n)(h1:0<=e)(he:e<=1/10^8)(hA:(#A:R)<=(1+e)*n)(hB:(#B:R)<=(1+e)*n)(hF:(#F:R)<=102/100*#A)(h7:(#F':R)<=102/100*#B)
  (hE:(1-8*e)*(n:R)^3<=∑d∈(A-A)∩(B-B),(dr A d:R)*dr B d)(h6:∑d∈(A-A)\F,(dr A d:R)<=100*(30*e)*(#A:R)^2)
  (h8:∑d∈(B-B)\F',(dr B d:R)<=100*(30*e)*(#B:R)^2):F=F':=by
 set M:=101/100*(n:R);have h0:∀d,0<=(dr A d:R)*dr B d:=λ d=>mul_nonneg (nn _) (nn _)
 have sp1:=slu h0 (show (A-A)∩(B-B)⊆(F∩F')∪(((A-A)\F)∪((B-B)\F')) from λ d hd=>by simp only[QN,QJ,QM] at hd ⊢;tauto)
 have sp2:=slu h0 (Subset.refl (((A-A)\F)∪((B-B)\F')));have a1:(#A:R)<=M:=by dsimp[M];nlinarith only[hA,he,hn]
 have b1:(#B:R)<=M:=by dsimp[M];nlinarith only[hB,he,hn]
 have m0:0<=M:=by dsimp[M];linarith only[hn]
 have t1:∑d∈F∩F',(dr A d:R)*dr B d<=#(F∩F')*M^2:=(QZ (g:=λ _=>M^2) λ d _=>by rw[sq];exact mul_le_mul ((nle (q0i A d)).trans a1) ((nle (q0i B d)).trans b1) (nn _) m0).trans_eq (by simp)
 have t2:∑d∈(A-A)\F,(dr A d:R)*dr B d<=(∑d∈(A-A)\F,(dr A d:R))*M:=by rw[X4];exact QZ λ d _=>mll ((nle (q0i B d)).trans b1) (nn _)
 have t3:∑d∈(B-B)\F',(dr A d:R)*dr B d<=M*∑d∈(B-B)\F',(dr B d:R):=by rw[X5];exact QZ λ d _=>mlr ((nle (q0i A d)).trans a1) (nn _)
 have h2:=mlr (h6.trans (by have:=pl (nn _) a1 2;nlinarith only[this,h1]:_<=3000*e*M^2)) m0
 have h3:=mll (h8.trans (by have:=pl (nn _) b1 2;nlinarith only[this,h1]:_<=3000*e*M^2)) m0
 have ge:8/10*(n:R)<=#(F∩F'):=by
  have r1:M^2*M=(101/100)^3*(n:R)^3:=by dsimp[M];ring
  have r2:M^2=(101/100)^2*(n:R)^2:=by dsimp[M];ring
  have h4:9/10*(n:R)^3<=(#(F∩F'):R)*((101/100)^2*(n:R)^2):=by nlinarith only[hE,sp1,sp2,t1,t2,t3,h2,h3,he,hn,pow_pos hn 3,r1,r2]
  nlinarith only[h4,sq_pos_of_pos hn]
 exact Subset.antisymm (ssub H H' F F' hH h5 (by dsimp[M] at a1;nlinarith only[ge,hF,a1,hn])) (ssub H' H F' F h5 hH (by rw[inter_comm];dsimp[M] at b1;nlinarith only[ge,h7,b1,hn]))
lemma csid (A B C F:FS G)(H:AddSubgroup G)(x y:G)(n:ℕ)(K:R)(hH:∀g,g∈F↔g∈H)(hn:(0:R) < n)(bl:(n:R)-K<=#B)
  (bo:(#(B\F.image (y+·)):R)<=1/10*n)(co:(#(C\F.image (x+y+·)):R)<=1/10*n)(kn:K<=1/10*n)
  (hb:(#{p∈A×ˢB|p.1+p.2∉C}:R)<=K*n):(#(A\F.image (x+·)):R)<=2*K:=by
 let xF:=F.image (x+·);let yF:=F.image (y+·);let zF:=F.image (x+y+·);have hp:∀a∈A\xF,(n:R)/2<=#{b∈B|a+b∉C}:=λ a ha=>by
  have ⟨_,han⟩:=ms.1 ha;let gB:={b∈B∩yF|a+b∉C\zF};have hs:gB⊆{b∈B|a+b∉C}:=λ b hb=>by
   have ⟨hBy,hno⟩:=mf.1 hb;have ⟨hB,hy⟩:=mn.1 hBy;refine mf.2 ⟨hB,λ hC=>hno (ms.2 ⟨hC,λ hz=>han ?_⟩)⟩
   rcases mi.1 hy with ⟨h1,h3,rfl⟩;rcases mi.1 hz with ⟨h2,h4,he⟩
   rw[show a=x+(h2-h1) by apply add_right_cancel (b:=y+h1);rw[<-he];abel]
   exact mio _ ((hH _).2 (H.sub_mem ((hH _).1 h4) ((hH _).1 h3)))
  have hm:=ci (s:=(B∩yF)\gB) (t:=C\zF) (a+·) (λ b hb=>by have ⟨h1,hno⟩:=ms.1 (mc.1 hb);by_contra h;exact hno (mf.2 ⟨h1,h⟩)) λ _ _ _ _ h=>add_left_cancel h
  have:=dbal (QD (λ b=>a+b∉C\zF) (B∩yF))
  have:(#(B\yF):R)+#(B∩yF)=#B:=by exact_mod_cast card_sdiff_add_card_inter B yF
  linarith[nle hm,nle (cl hs)]
 have hsum:(#(A\xF):R)*(n/2)<=K*n:=by
  have h0:∑a∈A\xF,#{b∈B|a+b∉C}<=#{p∈A×ˢB|p.1+p.2∉C}:=by
   have:#{p∈(A\xF)×ˢB|p.1+p.2∉C}=∑a∈A\xF,#{b∈B|a+b∉C}:=by rw[cf,sum_product];simp_rw[cf]
   rw[<-this];exact cl (filter_subset_filter _ (product_subset_product QE Subset.rfl))
  exact ((by simp:(#(A\xF):R)*(n/2)=∑_a∈A\xF,((n:R)/2)).trans_le (QZ hp)).trans ((by exact_mod_cast h0:∑a∈A\xF,(#{b∈B|a+b∉C}:R)<=_).trans hb)
 nlinarith
end
set_option maxHeartbeats 400000 in
theorem kY {G:Type*} [AddCommGroup G]
    (A B C:Q7 G) (n:ℕ) (K:Q3)
    (ht:0<=K) (ho:10^8*K<=(n:Q3)) (hf:0 < n)
    (h7:(n:Q3) - K<=(A.card:Q3)) (h4:(A.card:Q3)<=(n:Q3)+K)
    (h8:(n:Q3) - K<=(B.card:Q3)) (h5:(B.card:Q3)<=(n:Q3)+K)
    (hl:(n:Q3) - K<=(C.card:Q3)) (h9:(C.card:Q3)<=(n:Q3)+K)
    (hd:(((A ×ˢ B).filter (λ p => p.1+p.2∉C)).card:Q3)<=K*(n:Q3)) :
    ∃ (H:AddSubgroup G) (Hfin:Q7 G) (x y:G),
      (∀ g,g∈Hfin↔g∈H) /\
      ((A \ Hfin.image (x + ·)).card:Q3)+((Hfin.image (x + ·) \ A).card:Q3)<=8*K /\
      ((B \ Hfin.image (y + ·)).card:Q3)+((Hfin.image (y + ·) \ B).card:Q3)<=8*K /\
      ((C \ Hfin.image (x+y + ·)).card:Q3)+((Hfin.image (x+y + ·) \ C).card:Q3)<=8*K:=by
 have hn:(0:R) < n:=Xu.2 hf;set e:R:=K/n;have e0:=div_nonneg ht hn.le;have hK:K=e*n:=by simp[e,Xj _ hn.ne']
 have he:e<=1/10^8:=by rw[div_le_div_iff₀ hn (by positivity)];linarith
 have hA:=QB.1 (by exact_mod_cast (by linarith:(0:R) < #A));have hB:=QB.1 (by exact_mod_cast (by linarith:(0:R) < #B))
 let E:={p∈A×ˢB|p.1+p.2∈C};have cE:(1-3*e)*(n:R)^2<=#E:=by
  have:(#E:R)+#{p∈A×ˢB|p.1+p.2∉C}=#A*#B:=by exact_mod_cast (Qr (s:=A×ˢB) (λ p=>p.1+p.2∈C)).trans (Qx A B)
  nlinarith[sn e,sq_pos_of_pos hn]
 set M:=(1+e)*(n:R);have eAB:(1-8*e)*(n:R)^3<=∑d∈(A-A)∩(B-B),(dr A d:R)*dr B d:=by
  let r c:=#{p∈E|p.1+p.2=c};have sr:∑c∈C,(r c:R)=#E:=by exact_mod_cast (card_eq_sum_card_fiberwise (s:=E) (t:=C) (f:=λ p:G×G=>p.1+p.2) λ _ h=>(mf.1 h).2).symm
  have c1:(#E:R)^2<=#C*∑c∈C,(r c:R)^2:=by rw[<-sr];exact sq_sum_le_card_mul_sum_sq
  have ql:∑c∈C,(r c:R)^2<=∑d∈(A-A)∩(B-B),(dr A d:R)*dr B d:=by
   have hL:∑c∈C,r c^2=#{q∈E×ˢE|q.1.1+q.1.2=q.2.1+q.2.2}:=by simp_rw[sq];exact sfm E E C (λ p=>p.1+p.2) (λ p=>p.1+p.2) λ _ ha _ _ _=>(mf.1 ha).2
   have hR:∑d∈(A-A)∩(B-B),dr A d*dr B d=#{q∈(A×ˢA)×ˢ(B×ˢB)|q.1.1-q.1.2=q.2.2-q.2.1}:=by
    have hg:∀d,dr B d=#{p∈B×ˢB|p.2-p.1=d}:=λ d=>by rw[<-q1i];unfold dr;congr 1;ext ⟨b1,b2⟩;simp only[QG];exact and_congr_right λ _=>by rw[<-neg_sub b2 b1,neg_inj]
    simp_rw[hg,dr];exact sfm (A×ˢA) (B×ˢB) ((A-A)∩(B-B)) (λ p=>p.1-p.2) (λ p=>p.2-p.1) λ _ ha _ hb h=>mn.2 ⟨sub_mem_sub (mp.1 ha).1 (mp.1 ha).2,h▸sub_mem_sub (mp.1 hb).2 (mp.1 hb).1⟩
   have h1:∑c∈C,r c^2<=∑d∈(A-A)∩(B-B),dr A d*dr B d:=by
    rw[hL,hR];refine ci (λ q:(G×G)×(G×G)=>((q.1.1,q.2.1),(q.1.2,q.2.2))) ?_ ?_
    · intro q hq;simp only[QW,E,QG,QU] at hq ⊢;have ⟨⟨⟨⟨a1,b1⟩,_⟩,⟨⟨a2,b2⟩,_⟩⟩,h⟩:=hq
      exact ⟨⟨⟨a1,a2⟩,⟨b1,b2⟩⟩,by rw[sub_eq_sub_iff_add_eq_add];simpa[XC] using h⟩
    · intro ⟨⟨_,_⟩,⟨_,_⟩⟩ _ ⟨⟨_,_⟩,⟨_,_⟩⟩ _ h;simp only[Prod.mk.injEq] at h ⊢;tauto
   exact_mod_cast h1
  have h1:((1-3*e)*(n:R)^2)^2<=M*∑c∈C,(r c:R)^2:=(pl (by nlinarith) cE 2).trans (c1.trans (mlr (by linarith) (sum_nonneg λ _ _=>sn _)))
  have h2:M*((1-8*e)*(n:R)^3)<=M*∑c∈C,(r c:R)^2:=by
   have:=mlr (show (1-8*e)*(1+e)<=(1-3*e)^2 by nlinarith) (pow_nonneg hn.le 4)
   linarith[show M*((1-8*e)*(n:R)^3)=(1-8*e)*(1+e)*(n:R)^4 by dsimp[M];ring,show ((1-3*e)*(n:R)^2)^2=(1-3*e)^2*(n:R)^4 by ring]
  exact (le_of_mul_le_mul_left h2 (mul_pos (by linarith) hn)).trans ql
 have cS:(∑d∈(A-A)∩(B-B),(dr A d:R)*dr B d)^2<=(∑d∈A-A,(dr A d:R)^2)*(∑d∈B-B,(dr B d:R)^2):=
  (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul (sls inter_subset_left λ _=>sn _) (sls inter_subset_right λ _=>sn _) (sum_nonneg λ _ _=>sn _) (sum_nonneg λ _ _=>sn _))
 have a3:=pl (nn #A) (by linarith:(#A:R)<=M) 3;have b3:=pl (nn #B) (by linarith:(#B:R)<=M) 3
 have es:∀{X Y:R},0<=X->Y<=M^3->((1-8*e)*(n:R)^3)^2<=X*Y->(1-30*e)*M^3<=X:=λ {X Y} hX hY hXY=>by
  have hp:(1-30*e)*(1+e)^6<=(1-8*e)^2:=by
   have h2:(1+e)^2<=1+3*e:=by nlinarith
   have h3:(1+e)^3<=1+4*e:=by nlinarith[show (1+e)^3=(1+e)^2*(1+e) by ring]
   have h6:(1+e)^6<=1+9*e:=by have:=pl (pow_nonneg (by linarith) 3) h3 2;nlinarith[show (1+e)^6=((1+e)^3)^2 by ring]
   nlinarith[mll h6 (show 0<=1-30*e by linarith)]
  have h1:((1-30*e)*M^3)*M^3<=X*M^3:=by
   have:=mlr hp (pow_nonneg hn.le 6);have:=hXY.trans (mll hY hX);linarith[show ((1-30*e)*M^3)*M^3=(1-30*e)*(1+e)^6*(n:R)^6 by dsimp[M];ring,show ((1-8*e)*(n:R)^3)^2=(1-8*e)^2*(n:R)^6 by ring]
  exact le_of_mul_le_mul_right h1 (pow_pos (mul_pos (by linarith) hn) 3)
 have e2:=(pl (by nlinarith[pow_pos hn 3]) eAB 2).trans cS
 have eA:=(mll a3 (by linarith:(0:R)<=1-30*e)).trans (es (sum_nonneg λ _ _=>sn _) ((ecub B).trans b3) e2)
 have eB:=(mll b3 (by linarith:(0:R)<=1-30*e)).trans (es (sum_nonneg λ _ _=>sn _) ((ecub A).trans a3) (e2.trans_eq (XA _ _)))
 have ⟨H,F,x,hm,ao,ai,fl,fh,ta⟩:=e2g A hA (30*e) (by linarith) (by linarith) eA
 have ⟨H',F',y,hm',bo,bi,_,fh',tb⟩:=e2g B hB (30*e) (by linarith) (by linarith) eB
 rw[<-seq A B F F' H H' n e hm hm' hn e0 he (by linarith) (by linarith) fh fh' eAB ta tb] at bo bi
 let xF:=F.image (x+·);let yF:=F.image (y+·);let zF:=F.image (x+y+·);have zc:=cg (s:=F) (ari (x+y));have fb:98/100*(n:R)<=#F:=by nlinarith only[fl,h7,hK,he,e0,hn]
 have hZ:(#(zF\C):R)<=2*K:=by
  have hr:∀c∈zF,(n:R)/2<=#{p∈A×ˢB|p.1+p.2=c}:=λ c hc=>by
   rcases mi.1 hc with ⟨h0,hw,rfl⟩;let gH:={h∈F|x+h∈A/\y+(h0-h)∈B}
   have hs:F\gH⊆{h∈F|x+h∉A}∪{h∈F|y+(h0-h)∉B}:=λ h hh=>by simp only[QM,QJ,QG,gH] at hh ⊢;tauto
   have c1:=ci (s:={h∈F|x+h∉A}) (t:=xF\A) (x+·) (λ h hh=>by have ⟨h1,h2⟩:=mf.1 (mc.1 hh);exact mc.2 (ms.2 ⟨mio _ h1,h2⟩)) λ _ _ _ _ h=>add_left_cancel h
   have c2:=ci (s:={h∈F|y+(h0-h)∉B}) (t:=yF\B) (λ h=>y+(h0-h)) (λ h hh=>by have ⟨h1,h2⟩:=mf.1 (mc.1 hh);exact mc.2 (ms.2 ⟨mio _ ((hm _).2 (H.sub_mem ((hm _).1 hw) ((hm _).1 h1))),h2⟩)) λ _ _ _ _ h=>sub_right_inj.1 (add_left_cancel h)
   have hm':=ci (s:=gH) (t:={p∈A×ˢB|p.1+p.2=x+y+h0}) (λ h=>(x+h,y+(h0-h))) (λ h hh=>by have ⟨_,ha,hb⟩:=mf.1 (mc.1 hh);exact mc.2 (mf.2 ⟨mp.2 ⟨ha,hb⟩,by dsimp;abel⟩)) λ _ _ _ _ h=>add_left_cancel (Prod.mk.inj h).1
   have hle:(#(F\gH):R)<=#(xF\A)+#(yF\B):=by exact_mod_cast ((cl hs).trans (Qo _ _)).trans (Nat.add_le_add c1 c2)
   linarith only[hle,dbal (QD (λ h=>x+h∈A/\y+(h0-h)∈B) F),nle hm',ai,bi,h4,h5,fb,ho,hn]
  have h1:∑c∈zF\C,#{p∈A×ˢB|p.1+p.2=c}<=#{p∈A×ˢB|p.1+p.2∉C}:=by
   rw[<-card_biUnion λ _ _ _ _ h=>dl λ _ h1 h2=>h ((mf.1 h1).2.symm.trans (mf.1 h2).2)]
   exact cl λ p hp=>by rcases QV.1 hp with ⟨c,hc,h⟩;rcases mf.1 h with ⟨hP,rfl⟩;exact mf.2 ⟨hP,(ms.1 hc).2⟩
  have hu:(#(zF\C):R)*(n/2)<=K*n:=((by simp:(#(zF\C):R)*(n/2)=∑_c∈zF\C,((n:R)/2)).trans_le (QZ λ c hc=>hr c (ms.1 hc).1)).trans ((by exact_mod_cast h1:∑c∈zF\C,(#{p∈A×ˢB|p.1+p.2=c}:R)<=_).trans hd)
  nlinarith only[hu,hn]
 have co:(#(C\zF):R)<=1/10*n:=by have h0:=sbal C zF;rw[zc] at h0;linarith only[h0,hZ,h9,fb,ho,hn]
 have x':=csid A B C F H x y n K hm hn h8 (by nlinarith only[bo,h5,hK,he,e0,hn]) co (by linarith only[ho,ht,hn]) hd
 have y':=csid B A C F H y x n K hm hn h7 (by nlinarith only[ao,h4,hK,he,e0,hn]) (by dsimp[zF] at co;rwa[XC y x]) (by linarith only[ho,ht,hn])
  ((nle (ci (s:={p∈B×ˢA|p.1+p.2∉C}) (t:={p∈A×ˢB|p.1+p.2∉C}) Prod.swap (λ ⟨b,a⟩ hp=>by simp only[QW,QG,QU] at hp ⊢;exact ⟨⟨hp.1.2,hp.1.1⟩,by simpa[XC] using hp.2⟩) λ _ _ _ _ h=>Prod.swap_injective h)).trans hd)
 have h1:=sbal A xF;rw[cg (ari x)] at h1;have h2:=sbal B yF;rw[cg (ari y)] at h2;have h3:=sbal C zF;rw[zc] at h3;refine ⟨H,F,x,y,hm,?_,?_,?_⟩<;>linarith only[h1,h2,h3,x',y',hZ,h7,h4,h8,h5,hl,h9,nn #(xF\A),nn #(yF\B),nn #(C\zF)]
lemma rsr (U V:FS R)(hU:U.Nonempty)(hV:V.Nonempty)(E:FS (R×R))(_:E⊆U×ˢV)(M:R)(m0:0<=M)(ms':(#((U×ˢV)\E):R)<=M)(ml:M<=(min #U #V:R)^2):
 (#U:R)+#V-2-4*sqrt M<=#(E.image λ p=>p.1+p.2):=by
 set r:=#U;set s:=#V;let u:=U.orderEmbOfFin rfl;let v:=V.orderEmbOfFin rfl;set q:=sqrt M;set k0:=max 1 (Nat.ceil q);have kp:0 < k0:=lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _);have km:k0<=min r s:=max_le (le_min hU.card_pos hV.card_pos) (by rw[Nat.ceil_le,Nat.cast_min];have h1:=sqrt_le_sqrt ml;rwa[sqrt_sq (le_min (nn _) (nn _))] at h1)
 have kr:∀k:Fin k0,k.1 < r:=λ k=>lt_of_lt_of_le k.2 (km.trans (min_le_left _ _))
 have ks:∀k:Fin k0,k.1 < s:=λ k=>lt_of_lt_of_le k.2 (km.trans (min_le_right _ _))
 let cL (k:Fin k0):=(univ:FS (Fin (r-k.1))).image λ i=>(u ⟨i.1,by omega⟩,v ⟨k.1,ks k⟩)
 let cR (k:Fin k0):=(univ:FS (Fin (s-1-k.1))).image λ j=>(u ⟨r-1-k.1,by have:=kr k;omega⟩,v ⟨j.1+k.1+1,by have:=ks k;omega⟩)
 let ch (k:Fin k0):=cL k∪cR k;let U0:FS (Fin k0):=univ;have sb:∀k,ch k⊆U×ˢV:=λ k p hp=>by rcases QJ.1 hp with h|h<;>rcases mi.1 h with ⟨_,_,rfl⟩<;>exact mp.2 ⟨orderEmbOfFin_mem U rfl _,orderEmbOfFin_mem V rfl _⟩
 have hl:∀k p1 p2,p1∈cL k->p2∈cR k->p1.1+p1.2 < p2.1+p2.2:=λ k _ _ h1 h2=>by
  rcases mi.1 h1 with ⟨i,_,rfl⟩;rcases mi.1 h2 with ⟨j,_,rfl⟩
  exact add_lt_add_of_le_of_lt (u.monotone (Fin.mk_le_mk.2 (by omega))) (v.strictMono (Fin.mk_lt_mk.2 (by omega)))
 have ij:∀k,Set.InjOn (λ p:R×R=>p.1+p.2) (ch k):=λ k p1 h1 p2 h2 hs=>by
  rcases QJ.1 (mc.1 h1) with a|a<;>rcases QJ.1 (mc.1 h2) with b|b
  · rcases mi.1 a with ⟨_,_,rfl⟩;rcases mi.1 b with ⟨_,_,rfl⟩;exact Qe (add_right_cancel hs) rfl
  · linarith[hl k p1 p2 a b]
  · linarith[hl k p2 p1 b a]
  · rcases mi.1 a with ⟨_,_,rfl⟩;rcases mi.1 b with ⟨_,_,rfl⟩;exact Qe rfl (add_left_cancel hs)
 have hc:∀k,#(ch k)=r+s-1-2*k.1:=λ k=>by
  have hL:#(cL k)=r-k.1:=by rw[Ql _ λ _ _ h=>Qf (by have:=Q9 Fin.val (u.injective (Prod.mk.inj h).1);simpa using this),card_univ,Fintype.card_fin]
  have hR:#(cR k)=s-1-k.1:=by rw[Ql _ λ _ _ h=>Qf (by have:=Q9 Fin.val (v.injective (Prod.mk.inj h).2);dsimp at this;omega),card_univ,Fintype.card_fin]
  rw[Qq (dl λ p h1 h2=>lt_irrefl _ (hl k p p h1 h2)),hL,hR];have:=kr k;have:=ks k;omega
 let D:=(U×ˢV)\E;have sm:∑k:Fin k0,#(ch k∩D)<=2*#D:=by
  have h1:∑k:Fin k0,#(ch k∩D)=∑p∈D,#{k∈U0|p∈ch k}:=by
   have hL:∀k,#(ch k∩D)=∑p∈D,if p∈ch k then 1 else 0:=λ k=>by rw[<-cf];congr 1;ext p;simp[and_comm]
   simp_rw[hL];rw[X6];exact sc λ _ _=>(cf _ _).symm
  rw[h1];refine (QZ λ p _=>?_).trans_eq (by rw[X2,Xl,XA])
  have hL1:#{k∈U0|p∈cL k}<=1:=card_le_one.2 λ k1 h1 k2 h2=>by
   rcases mi.1 (mf.1 h1).2 with ⟨_,_,e1⟩;rcases mi.1 (mf.1 h2).2 with ⟨_,_,e2⟩
   have hv:=Q9 Fin.val (v.injective (Prod.mk.inj (e1.trans e2.symm)).2);exact Qf hv
  have hR1:#{k∈U0|p∈cR k}<=1:=card_le_one.2 λ k1 h1 k2 h2=>by
   rcases mi.1 (mf.1 h1).2 with ⟨_,_,e1⟩;rcases mi.1 (mf.1 h2).2 with ⟨_,_,e2⟩
   have hv:=Q9 Fin.val (u.injective (Prod.mk.inj (e1.trans e2.symm)).1);have:=kr k1;have:=kr k2;exact Qf (by dsimp at hv;omega)
  have h0:{k∈U0|p∈ch k}⊆{k∈U0|p∈cL k}∪{k∈U0|p∈cR k}:=λ k hk=>by
   rcases QJ.1 (mf.1 hk).2 with h|h
   · exact QK _ (mf.2 ⟨QX _,h⟩)
   · exact QL _ (mf.2 ⟨QX _,h⟩)
  exact (cl h0).trans ((Qo _ _).trans (by omega))
 have av:∑k:Fin k0,(#(ch k∩D):R)<=#U0*((2*M)/k0):=by
  dsimp[U0];simp only[Fintype.card_fin];rw[Xk _ (Xv.2 kp.ne')];have:∑k:Fin k0,(#(ch k∩D):R)<=2*#D:=by exact_mod_cast sm
  linarith
 have ⟨k,_,kl⟩:=elav ⟨⟨0,kp⟩,QX _⟩ (λ k:Fin k0=>(#(ch k∩D):R)) ((2*M)/k0) av
 have sg:(#(ch k\D):R)<=#(E.image λ p=>p.1+p.2):=nle (by rw[<-Qm ((ij k).mono (by exact_mod_cast QE))];exact cl (image_subset_image λ p hp=>by have ⟨h1,h2⟩:=ms.1 hp;by_contra hn;exact h2 (ms.2 ⟨sb k h1,hn⟩)))
 have:(#(ch k\D):R)+#(ch k∩D)=#(ch k):=by exact_mod_cast card_sdiff_add_card_inter (ch k) D
 have hcg:(r:R)+s+1-2*k0<=#(ch k):=by
  rw[hc k];have:=kr k;have:=ks k;have:(r:R)+s+1<=((r+s-1-2*k.1:ℕ):R)+2*k0:=by exact_mod_cast (by omega:r+s+1<=(r+s-1-2*k.1)+2*k0)
  linarith
 have kg:q<=k0:=le_trans (Nat.le_ceil _) (nle (le_max_right 1 _));have k1:(k0:R)<=1+q:=by
  change ((max 1 (Nat.ceil q):ℕ):R)<=1+q;rcases le_total 1 (Nat.ceil q) with h|h
  · rw[max_eq_right h];linarith[Nat.ceil_lt_add_one (sqrt_nonneg M)]
  · rw[max_eq_left h,Nat.cast_one];linarith[sqrt_nonneg M]
 have dv:(2*M)/k0<=2*q:=by
  by_cases hM:M=0;· simp[hM,q]
  · rw[div_le_iff₀ (Xu.2 kp)];nlinarith[mul_self_sqrt m0,sqrt_pos.2 (Xn m0 (Qc hM))]
 linarith
lemma cpn (U:FS R)(h0:∀x∈U,x≠0):(#(U.filter (0<·)):R)+#(U.filter (·<0))=#U:=by
 have hd:Disjoint (U.filter (0<·)) (U.filter (·<0)):=dl λ _ h1 h2=>by linarith[(mf.1 h1).2,(mf.1 h2).2]
 have hu:U.filter (0<·)∪U.filter (·<0)=U:=by
  ext x;simp only[QJ,QG];exact ⟨λ h=>h.elim And.left And.left,λ hx=>(Xp (h0 x hx)).elim (λ h=>Qb ⟨hx,h⟩) (λ h=>Qa ⟨hx,h⟩)⟩
 exact_mod_cast (Qq hd).symm.trans (by rw[hu])
lemma ila (A:FS R)(h:(∀x∈A,0 < x)\/(∀x∈A,x < 0)):Set.InjOn (λ x=>log |x|) (A:Set R):=λ x1 h1 x2 h2 he=>by
 have ha:|x1|=|x2|:=by
  have:=Q9 exp he;rcases h with hp|hn
  · rwa[exp_log (abs_pos.2 (hp _ h1).ne'),exp_log (abs_pos.2 (hp _ h2).ne')] at this
  · rwa[exp_log (abs_pos.2 (hn _ h1).ne),exp_log (abs_pos.2 (hn _ h2).ne)] at this
 rcases h with hp|hn
 · rwa[abs_of_pos (hp _ h1),abs_of_pos (hp _ h2)] at ha
 · rw[abs_of_neg (hn _ h1),abs_of_neg (hn _ h2)] at ha;linarith
theorem wT
    (U V:Q7 Q3) (hU:U.Nonempty) (hV:V.Nonempty)
    (h4:∀ x∈U,x≠0) (h5:∀ y∈V,y≠0)
    (Γ : Q7 (Q3 × Q3)) (_hΓ : Γ ⊆ U ×ˢ V)
    (M:Q3) (h3:0<=M)
    (h0:(((U ×ˢ V) \ Γ).card:Q3)<=M)
    (hM_le:100*M<=(min U.card V.card:Q3)^2) :
    (U.card:Q3)+(V.card:Q3) - 4 - 8*Real.sqrt M <=
     ((Γ.image (λ p => p.1*p.2)).card:Q3):=by
 set T:=sqrt M;have t0:=sqrt_nonneg M;have hm:10*T<=(min #U #V:R):=by
  have:(10*T)^2<=(min #U #V:R)^2:=by have:(10*T)^2=100*M:=(by rw[mul_pow,sq_sqrt h3];ring);linarith
  nlinarith[le_min (nn #U) (nn #V)]
 let S:=Γ.image λ p=>p.1*p.2;let Sp:=S.filter (0<·);let Sn:=S.filter (·<0)
 have hSsp:(#Sp:R)+#Sn<=#S:=by
  have hd:Disjoint Sp Sn:=dl λ _ h1 h2=>by linarith[(mf.1 h1).2,(mf.1 h2).2]
  exact_mod_cast (Qq hd).symm.trans_le (cl (QF fs fs))
 have hq:∀(A B:FS R)(P:R->Prop),A⊆U->B⊆V->((∀x∈A,0 < x)\/(∀x∈A,x < 0))->((∀y∈B,0 < y)\/(∀y∈B,y < 0))->
   (∀x∈A,∀y∈B,P (x*y))->T < #A->T < #B->(#A:R)+#B-2-4*T<=#(S.filter P):=λ A B P aU bV aS bS hP aT bT=>by
  have hA:=QB.1 (by exact_mod_cast lt_of_le_of_lt t0 aT);have hB:=QB.1 (by exact_mod_cast lt_of_le_of_lt t0 bT)
  have hM:=(nle (cl (sdiff_subset_sdiff (product_subset_product aU bV) Subset.rfl))).trans h0;have m2:(#((A×ˢB)\Γ):R)<=(min #A #B:R)^2:=by have:=pl t0 (le_min aT.le bT.le) 2;rw[sq_sqrt h3] at this;exact hM.trans this
  have iA:=ila A aS;have iB:=ila B bS;let LA:=A.image λ x=>log |x|;let LB:=B.image λ y=>log |y|
  let E:={p∈Γ|p.1∈A/\p.2∈B};let EL:=E.image λ p=>(log |p.1|,log |p.2|)
  have lA:=Qm iA;have lB:=Qm iB;have es:EL⊆LA×ˢLB:=λ q hq=>by rcases mi.1 hq with ⟨p,hp,rfl⟩;have ⟨_,h1,h2⟩:=mf.1 hp;exact mp.2 ⟨mio _ h1,mio _ h2⟩
  have ec:=Qm (s:=E) (f:=λ p=>(log |p.1|,log |p.2|)) λ _ h1 _ h2 he=>by
   have ⟨_,a1,b1⟩:=mf.1 (mc.1 h1);have ⟨_,a2,b2⟩:=mf.1 (mc.1 h2);have ⟨e1,e2⟩:=Prod.mk.inj he;exact Qe (iA a1 a2 e1) (iB b1 b2 e2)
  have mq:#((LA×ˢLB)\EL)=#((A×ˢB)\Γ):=by
   have h1:(A×ˢB)\Γ=(A×ˢB)\E:=by ext p;simp[E];tauto
   have h2:E⊆A×ˢB:=λ p hp=>mp.2 (mf.1 hp).2
   rw[h1,card_sdiff,card_sdiff,inter_eq_left.2 es,inter_eq_left.2 h2,Qx,Qx,lA,lB,ec]
  have rb:=rsr LA LB (hA.image _) (hB.image _) EL es (#((A×ˢB)\Γ):R) (nn _) (by rw[mq]) (by rw[lA,lB];exact m2)
  rw[lA,lB] at rb
  have im:#(EL.image λ q=>q.1+q.2)<=#(S.filter P):=(cl (t:=(S.filter P).image λ z=>log |z|) λ t ht=>by
   rcases mi.1 ht with ⟨q,hq,rfl⟩;rcases mi.1 hq with ⟨p,hp,rfl⟩;have ⟨hpE,hpA,hpB⟩:=mf.1 hp
   exact mi.2 ⟨p.1*p.2,mf.2 ⟨mio _ hpE,hP _ hpA _ hpB⟩,by rw[abs_mul,log_mul (abs_ne_zero.2 (h4 _ (aU hpA))) (abs_ne_zero.2 (h5 _ (bV hpB)))]⟩).trans Qu
  linarith[sqrt_le_sqrt hM,nle im]
 let Up:=U.filter (0<·);let Un:=U.filter (·<0);let Vp:=V.filter (0<·);let Vn:=V.filter (·<0);have u1:∀x∈Up,0 < x:=λ _ h=>(mf.1 h).2;have u2:∀x∈Un,x < 0:=λ _ h=>(mf.1 h).2
 have v1:∀y∈Vp,0 < y:=λ _ h=>(mf.1 h).2;have v2:∀y∈Vn,y < 0:=λ _ h=>(mf.1 h).2
 have:=hq Up Vp (0<·) fs fs (Qa u1) (Qa v1) λ _ hx _ hy=>mul_pos (u1 _ hx) (v1 _ hy)
 have:=hq Un Vn (0<·) fs fs (Qb u2) (Qb v2) λ _ hx _ hy=>mul_pos_of_neg_of_neg (u2 _ hx) (v2 _ hy)
 have:=hq Up Vn (·<0) fs fs (Qa u1) (Qb v2) λ _ hx _ hy=>mul_neg_of_pos_of_neg (u1 _ hx) (v2 _ hy)
 have:=hq Un Vp (·<0) fs fs (Qb u2) (Qa v1) λ _ hx _ hy=>mul_neg_of_neg_of_pos (u2 _ hx) (v1 _ hy)
 have:(1:R)<=#U:=Nat.one_le_cast.2 hU.card_pos;have:(1:R)<=#V:=Nat.one_le_cast.2 hV.card_pos;have:=cpn U h4;have:=cpn V h5;have:=hm.trans (min_le_left _ _);have:=hm.trans (min_le_right _ _);have:=nn #Sp;have:=nn #Sn;grind
lemma pr3 {G:Type*}[AddCommGroup G](A:FS G)(hA:A.Nonempty):(#(A+A-A):R)*(#A:R)^2<=(#(A-A):R)^3:=by
 have h0:=pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add (A:=A) hA (-A) 1 2;rw[<-sub_eq_add_neg] at h0;have hle:#(A+A-A)<=#(1•(-A)-2•(-A)):=cl λ x hx=>by
  rcases mem_sub.1 hx with ⟨u,hu,c,hc,rfl⟩;rcases mem_add.1 hu with ⟨a,ha,b,hb,rfl⟩
  rw[one_nsmul,two_nsmul,show a+b-c=(-c)-((-a)+(-b)) by abel]
  exact sub_mem_sub (mem_neg.2 (by simpa using hc)) (add_mem_add (mem_neg.2 (by simpa using ha)) (mem_neg.2 (by simpa using hb)))
 have h3:(#(A+A-A):ℚ≥0)<=((#(A-A):ℚ≥0)/#A)^3*#A:=(by exact_mod_cast hle:(#(A+A-A):ℚ≥0)<=(#(1•(-A)-2•(-A)):ℚ≥0)).trans (by simpa using h0)
 have h2:(#A:ℚ≥0)≠0:=Xv.2 hA.card_pos.ne';have h1:(#(A+A-A):ℚ≥0)*(#A:ℚ≥0)^2<=(#(A-A):ℚ≥0)^3:=by
  have:=mul_le_mul_of_nonneg_right h3 (zero_le:(0:ℚ≥0)<=(#A:ℚ≥0)^2);rwa[div_pow,show (#(A-A):ℚ≥0)^3/(#A:ℚ≥0)^3*#A*(#A:ℚ≥0)^2=(#(A-A):ℚ≥0)^3 by field_simp[h2]] at this
 exact_mod_cast (by exact_mod_cast h1:#(A+A-A)*#A^2<=#(A-A)^3)
lemma mslt {α}[LinearOrder α](S:FS α):2*∑i∈S,#{j∈S|j < i}=#S*(#S-1):=by
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert x S hx ih=>
  rw[sum_insert hx,filter_insert,if_neg (lt_irrefl x),Qs hx];have h1:∑i∈S,#{j∈insert x S|j < i}=∑i∈S,(#{j∈S|j < i}+if x < i then 1 else 0):=sc λ i _=>by rw[filter_insert];split_ifs<;>simp[QG,hx]
  have h2:#{y∈S|y < x}+#{y∈S|x < y}=#S:=by
   rw[<-Qq (dl λ _ a b=>lt_asymm (mf.1 a).2 (mf.1 b).2)]
   congr 1;ext y;simp only[QJ,QG];exact ⟨λ h=>h.elim And.left And.left,λ hy=>(Xp λ h=>hx (by rwa[<-h])).elim (λ h=>Qa ⟨hy,h⟩) (λ h=>Qb ⟨hy,h⟩)⟩
  rw[h1,X3,<-cf]
  cases hc:#S with | zero=>simp[QA.1 hc] | succ k=>simp only[hc,Nat.add_sub_cancel] at ih h2 ⊢;nlinarith
lemma halg {N D L m K1 K2 D1 D2:R}(a:0<=N)(b:1<=D)(c:0<=m)(d:0<=L)(e:0<=K1)(f:0<=K2)(g:0<=D1)(h:0<=D2)
  (p:K1*N^2<=D1^3)(q:K2*N^2<=D2^3)(r:N<=4*D*(L*m))(s:L*m^2<=2*K1)(t:(L=1/\N<=D2)\/(2<=L/\m*L^2<=4*K2)):
  N^7<=512*D^3*D1^3*D2^3:=by
 rcases t with ⟨rfl,q2⟩|⟨_,q2⟩
 · rw[XH] at r s
   have n2:N^2<=32*D^2*K1:=by have:=pl a r 2;nlinarith[sn D,show (4*D*m)^2=16*D^2*m^2 by ring]
   have n4:N^4<=32*D^2*D1^3:=by have:=mlr n2 (sn N);have:=mll p (show 0<=32*D^2 by positivity);linarith[show N^4=N^2*N^2 by ring,show 32*D^2*K1*N^2=32*D^2*(K1*N^2) by ring]
   have:=mul_le_mul n4 (pl a q2 3) (by positivity) (by positivity);have:=mlr (show 32*D^2<=512*D^3 by nlinarith[sn D]) (show 0<=D1^3*D2^3 by positivity);linarith[show N^7=N^4*N^3 by ring]
 · have hp:(L*m)^3<=8*K1*K2:=by have:=mul_le_mul s q2 (by positivity) (by positivity);linarith[show (L*m)^3=(L*m^2)*(m*L^2) by ring]
   have n3:N^3<=512*D^3*K1*K2:=by have:=pl a r 3;have:=mll hp (show 0<=64*D^3 by positivity);linarith[show (4*D*(L*m))^3=64*D^3*(L*m)^3 by ring]
   have:=mlr n3 (pow_nonneg a 4);have:=mll (mul_le_mul p q (by positivity) (by positivity)) (show 0<=512*D^3 by positivity)
   linarith[show N^7=N^3*N^4 by ring,show 512*D^3*K1*K2*N^4=512*D^3*((K1*N^2)*(K2*N^2)) by ring]
lemma hsmc (A:FS R)(hN:4<=#A)(f:R->R)(hm:StrictMonoOn f (A:Set R))
  (hc:∀a b h:R,0 < h->a < b->a∈A->a+h∈A->b∈A->b+h∈A->f (a+h)-f a < f (b+h)-f b):
  (#A:R)^7<=512*((Nat.log 2 #A+1:ℕ):R)^3*(#(A-A):R)^3*(#(A.image f-A.image f):R)^3:=by
 set N:=#A;have hA:=QB.1 (by omega:0 < #A);let Af:=A.image f;have fC:#Af=N:=Qm hm.injOn
 let a:=A.orderEmbOfFin rfl;let U1:FS (Fin (N-1)):=univ;let x0 (i:Fin (N-1)):=a ⟨i.1,by omega⟩;let x1 (i:Fin (N-1)):=a ⟨i.1+1,by omega⟩
 have m0:∀i,x0 i∈A:=λ _=>orderEmbOfFin_mem A rfl _;have m1:∀i,x1 i∈A:=λ _=>orderEmbOfFin_mem A rfl _
 have xm:∀{i j:Fin (N-1)},i < j->x1 i<=x0 j:=λ {i j} h=>a.monotone (Fin.mk_le_mk.2 (by omega))
 let g (i:Fin (N-1)):=x1 i-x0 i;have gp:∀i,0 < g i:=λ i=>sub_pos.2 (a.strictMono (Fin.mk_lt_mk.2 (by omega)))
 let H:=U1.image g;let I h:={i∈U1|g i=h};have sI:∑h∈H,#(I h)=N-1:=by simpa[I,U1] using (card_eq_sum_card_fiberwise (s:=U1) (t:=H) (f:=g) λ _ _=>mio _ (QX _)).symm
 let rk h:=1+#{x∈H|x < h};have h6:∑h∈H,rk h*#(I h)<=#(A+A-A):=by
  let B (i:Fin (N-1)):=(insert 0 {x∈H|x < g i}).image (x0 i+·);have bs:∀i,B i⊆A+A-A:=λ i x hx=>by
   rcases mi.1 hx with ⟨h',h4,rfl⟩;rcases QQ.1 h4 with rfl|h4
   · rw[show x0 i+0=x0 i+x0 i-x0 i by ring];exact sub_mem_sub (add_mem_add (m0 i) (m0 i)) (m0 i)
   · rcases mi.1 (mf.1 h4).1 with ⟨j,_,rfl⟩;rw[show x0 i+g j=x0 i+x1 j-x0 j by dsimp[g];ring];exact sub_mem_sub (add_mem_add (m0 i) (m1 j)) (m0 j)
  have br:∀i x,x∈B i->x0 i<=x/\x < x1 i:=λ i x hx=>by
   rcases mi.1 hx with ⟨h',h4,rfl⟩;rcases QQ.1 h4 with rfl|h4
   · exact ⟨by linarith,by linarith[gp i]⟩
   · have ⟨hH,h3⟩:=mf.1 h4;rcases mi.1 hH with ⟨j,_,rfl⟩;exact ⟨by linarith[gp j],by dsimp[g] at h3;linarith⟩
  have bd:Set.PairwiseDisjoint U1 B:=λ i1 _ i2 _ hne=>dl λ x h1 h2=>by have r1:=br i1 x h1;have r2:=br i2 x h2;rcases Xp hne with h3|h3<;>linarith[xm h3]
  have bc:∀i,#(B i)=rk (g i):=λ i=>by
   dsimp[B,rk];rw[cg (ari _),Qs];· omega
   · intro h0;rcases mi.1 (mf.1 h0).1 with ⟨j,_,hj⟩;linarith[gp j]
  have h1:∑i:Fin (N-1),rk (g i)<=#(A+A-A):=by simp_rw[<-bc];rw[<-card_biUnion bd];exact cl (biUnion_subset.2 λ i _=>bs i)
  have h2:∑i:Fin (N-1),rk (g i)=∑h∈H,rk h*#(I h):=by
   rw[<-sum_fiberwise_of_maps_to (g:=g) (t:=H) λ _ _=>mio _ (QX _)]
   exact sc λ h _=>by rw[sc λ i hi=>by rw[(mf.1 hi).2],X2,Xl,XA]
  omega
 set D:=Nat.log 2 N+1;let Ht t:={h∈H|Nat.log 2 #(I h)=t};have ip:∀h∈H,0 < #(I h):=λ h hh=>by rcases mi.1 hh with ⟨i,_,rfl⟩;exact QB.2 ⟨i,mf.2 ⟨QX _,rfl⟩⟩
 have il:∀h,#(I h)<=N:=λ h=>by have:=card_filter_le U1 (g ·=h);dsimp[U1] at this;simp at this;dsimp[I,U1];omega
 have dy:N-1<=∑t∈range D,2^(t+1)*#(Ht t):=by
  rw[<-sI,<-sum_fiberwise_of_maps_to (g:=λ h=>Nat.log 2 #(I h)) (t:=range D) λ h _=>mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (il h)))]
  exact QZ λ t _=>(QZ (g:=λ _=>2^(t+1)) λ h hh=>by rcases mf.1 hh with ⟨_,rfl⟩;exact (Nat.lt_pow_succ_log_self (by norm_num:1 < 2) _).le).trans_eq (by rw[X2,Xl,XA])
 obtain ⟨t,_,ht⟩:∃t∈range D,N-1<=D*(2^(t+1)*#(Ht t)):=by
  by_contra! hall;have h3:=sum_lt_sum_of_nonempty (nonempty_range_iff.2 (Nat.succ_ne_zero _)) hall
  rw[<-X5,X2,card_range,Xl] at h3;have:=Xr D dy;dsimp[D] at h3 this;omega
 set L:=2^t;set m:=#(Ht t);have lm:N<=4*D*(L*m):=by
  rw[pow_succ,XA L 2] at ht;have:N<=2*(N-1):=by omega
  have:2*(D*(2*L*m))=4*D*(L*m):=by ring
  omega
 have ig:∀h∈Ht t,L<=#(I h):=λ h hh=>by rcases mf.1 hh with ⟨hH,rfl⟩;exact Nat.pow_log_le_self 2 (ip h hH).ne'
 have k1:L*m^2<=2*#(A+A-A):=by
  let e:=(Ht t).orderEmbOfFin rfl;have h1:∑j:Fin m,(j.1+1)*L<=∑h∈Ht t,rk h*#(I h):=by
   have he:Ht t=univ.image e:=by
    ext x;rw[QH];simp only[QX,true_and];exact ⟨λ hx=>(range_orderEmbOfFin (Ht t) rfl▸hx:x∈Set.range e),λ ⟨j,hj⟩=>hj▸orderEmbOfFin_mem (Ht t) rfl j⟩
   rw[he,sum_image λ _ _ _ _ h=>e.injective h]
   refine QZ λ j _=>Nat.mul_le_mul ?_ (ig _ (orderEmbOfFin_mem (Ht t) rfl j))
   have hs:(Iio j).image e⊆{x∈H|x < e j}:=λ x hx=>by rcases mi.1 hx with ⟨k,hk,rfl⟩;exact mf.2 ⟨(mf.1 (orderEmbOfFin_mem (Ht t) rfl k)).1,e.strictMono (mem_Iio.1 hk)⟩
   have:=cl hs;rw[cg e.injective,Fin.card_Iio] at this;unfold rk;omega
  have h7:2*∑j:Fin m,(j.1+1)=m*(m+1):=by rw[Fin.sum_univ_eq_sum_range (·+1) m];induction m with | zero=>simp | succ k ih=>rw[sum_range_succ,mul_add,ih];ring
  have:L*m^2<=2*∑j:Fin m,(j.1+1)*L:=by rw[<-X4,<-XB,h7];nlinarith
  have:∑j:Fin m,(j.1+1)*L<=#(A+A-A):=(h1.trans (sum_le_sum_of_subset fs)).trans h6;omega
 have k2:m*L*(L-1)<=2*#(Af+Af-Af):=by
  let C (i:Fin (N-1)):={j∈I (g i)|j < i}.image λ j=>f (x0 i)+f (x1 j)-f (x0 j)
  have cs:∀i,C i⊆Af+Af-Af:=λ i x hx=>by rcases mi.1 hx with ⟨j,_,rfl⟩;exact sub_mem_sub (add_mem_add (mio f (m0 i)) (mio f (m1 j))) (mio f (m0 j))
  have gi:∀i j:Fin (N-1),g j=g i->j < i->f (x1 j)-f (x0 j) < f (x1 i)-f (x0 i):=λ i j hg h3=>by
   have a1:x0 j+g i=x1 j:=by rw[<-hg];dsimp[g];ring
   have a2:x0 i+g i=x1 i:=by dsimp[g];ring
   have h1:=hc (x0 j) (x0 i) (g i) (gp i) (a.strictMono (Fin.mk_lt_mk.2 h3)) (m0 j) (a1▸m1 j) (m0 i) (a2▸m1 i);rwa[a1,a2] at h1
  have cr:∀i x,x∈C i->f (x0 i) < x/\x < f (x1 i):=λ i x hx=>by
   rcases mi.1 hx with ⟨j,hj,rfl⟩;have ⟨h1,hji⟩:=mf.1 hj
   have:=hm (m0 j) (m1 j) (a.strictMono (Fin.mk_lt_mk.2 (by omega)));have:=gi i j (mf.1 h1).2 hji;exact ⟨by linarith,by linarith⟩
  have cd:Set.PairwiseDisjoint U1 C:=λ i1 _ i2 _ hne=>dl λ x h1 h2=>by have r1:=cr i1 x h1;have r2:=cr i2 x h2;rcases Xp hne with h3|h3<;>linarith[hm.monotoneOn (m1 _) (m0 _) (xm h3)]
  have cc:∀i,#(C i)=#{j∈I (g i)|j < i}:=λ i=>Qm λ j1 h1 j2 h2 he=>by
   by_contra hne;have g1:=(mf.1 (mf.1 (mc.1 h1)).1).2;have g2:=(mf.1 (mf.1 (mc.1 h2)).1).2
   rcases Xp hne with h3|h3
   · linarith[gi j2 j1 (g1.trans g2.symm) h3]
   · linarith[gi j1 j2 (g2.trans g1.symm) h3]
  have sC:∑i:Fin (N-1),#{j∈I (g i)|j < i}<=#(Af+Af-Af):=by simp_rw[<-cc];rw[<-card_biUnion cd];exact cl (biUnion_subset.2 λ i _=>cs i)
  have fb:∑h∈Ht t,#(I h)*(#(I h)-1)<=2*∑i:Fin (N-1),#{j∈I (g i)|j < i}:=by
   have h1:∑i:Fin (N-1),#{j∈I (g i)|j < i}=∑h∈H,∑i∈I h,#{j∈I h|j < i}:=by
    rw[<-sum_fiberwise_of_maps_to (g:=g) (t:=H) λ _ _=>mio _ (QX _)];exact sc λ h _=>sc λ i hi=>by rw[(mf.1 hi).2]
   rw[h1,X5];exact (sc λ _ _=>(mslt _).symm).trans_le (sum_le_sum_of_subset fs)
  have lw:=(by rw[X2,Xl]:m*(L*(L-1))=∑_h∈Ht t,L*(L-1)).trans_le (QZ λ h hh=>Nat.mul_le_mul (ig h hh) (Nat.sub_le_sub_right (ig h hh) 1))
  have:=lw.trans (fb.trans (Xr 2 sC));linarith[show m*L*(L-1)=m*(L*(L-1)) by ring]
 refine halg (nn _) (Nat.one_le_cast.2 (Nat.succ_pos _)) (nn _) (nn _) (nn _) (nn _) (nn _) (nn _)
  (pr3 A hA) (by simpa[fC] using pr3 Af (hA.image f)) (by exact_mod_cast lm) (by exact_mod_cast k1) ?_
 by_cases l1:L=1
 · refine Qa ⟨by exact_mod_cast l1,?_⟩;have ⟨y,hy⟩:=hA.image f
   have h5:=ci (s:=Af) (t:=Af-Af) (·-y) (λ _ hx=>mc.2 (sub_mem_sub (mc.1 hx) hy)) λ _ _ _ _ h=>sub_left_inj.1 h
   rw[fC] at h5;exact nle h5
 · have l2:2<=L:=by have:=pow_pos (show 0 < 2 by norm_num) t;omega
   have l2R:(2:R)<=L:=by exact_mod_cast l2
   refine Qb ⟨l2R,?_⟩;have hc:((m*L*(L-1):ℕ):R)<=2*(#(Af+Af-Af):R):=by exact_mod_cast k2
   rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega:1<=L),Nat.cast_one] at hc
   nlinarith only[hc,mul_nonneg (nn m) (show (0:R)<=L*(L-2) by nlinarith only[l2R])]
lemma cnd (S:FS R):#(S.image (-·)-S.image (-·))=#(S-S):=by
 have:S.image (-·)-S.image (-·)=(S-S).image (-·):=by
  ext x;simp only[mem_sub,QH];exact ⟨λ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,h⟩=>⟨a-b,⟨a,ha,b,hb,rfl⟩,by linarith⟩,λ ⟨_,⟨a,ha,b,hb,rfl⟩,h⟩=>⟨-a,⟨a,ha,rfl⟩,-b,⟨b,hb,rfl⟩,by linarith⟩⟩
 rw[this,cg neg_injective]
theorem ka
    (A:Q7 Q3) (hN:4<=A.card) (f:Q3->Q3)
    (h0:StrictMonoOn f (A:Set Q3)\/StrictAntiOn f (A:Set Q3))
    (hf_conv :
     (∀ a b h:Q3,0 < h->a < b->a∈A->a+h∈A->b∈A->b+h∈A ->
      f (a+h) - f a < f (b+h) - f b) \/
     (∀ a b h:Q3,0 < h->a < b->a∈A->a+h∈A->b∈A->b+h∈A ->
      f (b+h) - f b < f (a+h) - f a)) :
    (A.card:Q3)^7 <=
     512*((Nat.log 2 A.card+1:ℕ):Q3)^3 *
      ((A - A).card:Q3)^3*((A.image f - A.image f).card:Q3)^3:=by
 wlog hc:∀a b h:R,0 < h->a < b->a∈A->a+h∈A->b∈A->b+h∈A->f (a+h)-f a < f (b+h)-f b generalizing f
 · rcases hf_conv with h|h4;· exact absurd h hc
   have hr:=this (λ x=>-f x) (h0.elim (λ h=>Qb λ _ hx _ hy hxy=>neg_lt_neg (h hx hy hxy)) (λ h=>Qa λ _ hx _ hy hxy=>neg_lt_neg (h hx hy hxy)))
    (Qa λ a b h hh hab ha hah hb hbh=>by linarith[h4 a b h hh hab ha hah hb hbh]) λ a b h hh hab ha hah hb hbh=>by linarith[h4 a b h hh hab ha hah hb hbh]
   have hi:A.image (λ x=>-f x)=(A.image f).image (-·):=by ext z;simp
   rwa[hi,cnd] at hr
 rcases h0 with hm|ha
 · exact hsmc A hN f hm hc
 · let B:=A.image (-·);have h5:=cg (s:=A) neg_injective
   have hm':StrictMonoOn (λ x=>f (-x)) (B:Set R):=λ _ hx _ hy hxy=>by rcases mi.1 (mc.1 hx) with ⟨_,h2,rfl⟩;rcases mi.1 (mc.1 hy) with ⟨_,h3,rfl⟩;simpa using ha h3 h2 (by linarith)
   have hc':∀a b h:R,0 < h->a < b->a∈B->a+h∈B->b∈B->b+h∈B->f (-(a+h))-f (-a) < f (-(b+h))-f (-b):=λ _ _ h hh hxy hx hxh hy hyh=>by
    rcases mi.1 hx with ⟨a',h2,rfl⟩;rcases mi.1 hy with ⟨b',h3,rfl⟩;rcases mi.1 hxh with ⟨c,h6,hce⟩;rcases mi.1 hyh with ⟨d,h7,hde⟩
    have h1:=hc (b'-h) (a'-h) h hh (by linarith) (by convert h7;linarith) (by simpa using h3) (by convert h6;linarith) (by simpa using h2)
    simp only[sub_add_cancel] at h1;rw[show -(-a'+h)=a'-h by ring,show -(-b'+h)=b'-h by ring,XJ,XJ];linarith
   have hr:=hsmc B (h5▸hN) (λ x=>f (-x)) hm' hc'
   have hi:B.image (λ x=>f (-x))=A.image f:=by ext z;simp[B]
   rwa[h5,cnd,hi] at hr
end G4
export G4 (jy kB kY wT ka)
end E_
end
section
open scoped Classical Pointwise
open Finset
open Real (log exp log_div log_mul)
namespace E_
namespace G5
noncomputable section
open RP2
abbrev R:=Q3
abbrev F:=Q7
abbrev C:=RP2
abbrev P:=qJ
abbrev U:=qK
abbrev S:=k9
abbrev Hm:=@Or.resolve_left
abbrev Hp:=@Or.resolve_right
abbrev N:=@Qn
abbrev Aa:=@Qz
abbrev Bk:=@Qu
abbrev Gt:=@Qp
abbrev Ia:=@filter_subset_filter
abbrev Bq:=@mul_le_mul_of_nonneg_left
abbrev Ax:=@mul_le_mul_of_nonneg_right
abbrev Hh:=@mul_le_mul
abbrev Gn:=@Xr
abbrev Hj:=@Nat.mul_le_mul_right
abbrev Ih:=@Nat.add_le_add_left
abbrev Ii:=@Nat.add_le_add_right
abbrev Dd:=@card_le_card_of_injOn
abbrev Gj:=@Qm
abbrev Z:=@jv
abbrev Gi:=@Qr
abbrev Ag:=@QS
abbrev Aj:=@QQ
abbrev Di:=@exists_max_image
abbrev Am:=@mul_nonneg
abbrev Da:=@Xp
abbrev Iv:=@exists_mem_notMem_of_card_lt_card
abbrev Hn:=@rep_ne_zero
abbrev Ge:=@X8
abbrev Gk:=@zJ
abbrev Bh:=@interior_subset
abbrev Dh:=@eq_div_iff
abbrev Bg:=@div_mul_eq_mul_div
abbrev Df:=@QB
abbrev Hw:=@card_le_one
abbrev Hy:=@card_sdiff_add_card_inter
abbrev Dq:=@QZ
abbrev Hq:=@X2
abbrev K:=@QP
abbrev Dw:=@zx
abbrev Dx:=@zw
abbrev Du:=@Qx
abbrev Gm:=@X7
abbrev Gy:=@X9
abbrev Ga:=@mul_pos
abbrev Hu:=@Q9
abbrev Gp:=@QE
abbrev Hg:=@qg
abbrev Bi:=@qT
abbrev Dy:=@qu
abbrev Gz:=@qw
abbrev Ic:=@inter_subset_left
abbrev Hd:=@inter_eq_right
abbrev Hx:=@qO
abbrev Hz:=@za
abbrev Aw:=@le_rfl
abbrev Jd:=@not_nonempty_iff_eq_empty
abbrev Hv:=@Qs
abbrev Ib:=@qD
abbrev Ie:=@Real.log_injOn_pos
abbrev Hc:=@Real.hasDerivAt_exp
abbrev Gx:=@hasDerivAt_id
abbrev Dz:=@wi
abbrev Gb:=@mem_range
abbrev Hi:=@nsmul_eq_mul
abbrev Hr:=@Xy
abbrev Db:=@Xz
abbrev Ix:=@image_subset_image
abbrev Iz:=@mul_lt_mul_of_pos_right
abbrev Ji:=@Qw
abbrev He:=@QG
abbrev Ab:=@Nat.ceil R _ _ _
abbrev Bd:=@Set.InjOn
abbrev B:=@Trans.trans
abbrev Bw:=@div_le_iff₀
abbrev Iy:=@Xi
abbrev Gw:=@ContinuousAt.continuousWithinAt
abbrev Ik:=@Xd
abbrev Bv:=@HasDerivAt
abbrev Dt:=@Q8
abbrev Gv:=@Qv
abbrev Dv:=@div_pos
abbrev Je:=@pow_pos
abbrev If:=@Nat.mul_le_mul
abbrev Ig:=@Nat.mul_pos
abbrev Gu:=@HasDerivAt.congr_deriv
lemma Dg{g:R->R}{x g':R}(a b:R)(h:Bv g g' x):Bv (λ t=>a*g t+b) (a*g') x:=(h.const_mul a).add_const b
abbrev Jg:=@sub_subset_sub
section
variable {a b} {s t:F a} {u:F b} {p:a->Prop} [DecidablePred p] {x y:a}
lemma A (h:x∈s.filter p):x∈s/\p x:=He.mp h
lemma D (h:x∈s.filter p):x∈s:=(He.mp h).1
lemma H (h1:x∈s)(h2:p x):x∈s.filter p:=He.mpr ⟨h1,h2⟩
lemma X{x:a×b}(h:x∈s×ˢu):x.1∈s/\x.2∈u:=QU.mp h
lemma Ak{x:a×b}(h1:x.1∈s)(h2:x.2∈u):x∈s×ˢu:=QU.mpr ⟨h1,h2⟩
lemma E (h:x∈(s:Set a)):x∈s:=QW.mp h
lemma Ad (h:x∈s):x∈(s:Set a):=QW.mpr h
lemma Im (h:(0:R)<#s):s.Nonempty:=Df.mp (Xu.mp h)
lemma Ac:s.filter p⊆s:=QD _ _
lemma Af:#(s.filter p)<=#s:=card_filter_le _ _
end
section
variable {a b} [DecidableEq b] {s:F a}
lemma W{f:a->b}{z}(h:z∈s.image f):∃ x∈s,f x=z:=QH.mp h
lemma Hf{f:a->b}{z}(x:a)(h1:x∈s)(h2:f x=z):z∈s.image f:=QH.mpr ⟨x,h1,h2⟩
lemma Ds{f:a->F b}{z}(h:z∈s.biUnion f):∃ x∈s,z∈f x:=QV.mp h
lemma Bp{f:a->F b}{z}(x:a)(h1:x∈s)(h2:z∈f x):z∈s.biUnion f:=QV.mpr ⟨x,h1,h2⟩
lemma Dc{t:F b}{f:a->F b}{k:Nat}(h:t⊆s.biUnion f)(hk:∀ x∈s,#(f x)<=k):#t<=#s*k:=B (B (N h) Gt) ((Dq hk).trans (by simp))
lemma Bm{f:a->b}{x:a}(h:x∈s):f x∈s.image f:=QI _ h
lemma Iw{f:a->b}(hi:Bd f (s:Set a)){w:F b}(hw:w⊆s.image f):#(s.filter (f ·∈w))=#w:=card_bij (λ x _=>f x) (λ _ h=>(A h).2) (λ _ hx _ hy h=>hi (Ad (D hx)) (Ad (D hy)) h) (λ u hu=>by rcases W (hw hu) with⟨x,hx,rfl⟩;exact⟨x,H hx hu,rfl⟩)
end
section
variable {a b c d} [DecidableEq c] [DecidableEq d] {g':F (a×b)} {s:F a} {t:F b} {f:a->c} {g:b->d}
lemma Hk (h:g'⊆s×ˢt):g'.image (Prod.map f g)⊆s.image f×ˢt.image g:=λ _ k=>by
 rcases W k with⟨_,q,rfl⟩;have⟨h1,h2⟩:=X (h q);exact Ak (Bm h1) (Bm h2)
lemma Ij (h:g'⊆s×ˢt)(hf:Bd f (s:Set a))(hg:Bd g (t:Set b)):#(g'.image (Prod.map f g))=#g':=Gj λ _ h1 _ h2 e=>let u:=X (h (E h1));let v:=X (h (E h2));Qe (hf (Ad u.1) (Ad v.1) (Hu Prod.fst e)) (hg (Ad u.2) (Ad v.2) (Hu Prod.snd e))
end
section
variable {a} [DecidableEq a] {s t:F a} {x y z:a}
lemma I (h:x∈s.erase y):x≠y:=(QO.mp h).1
lemma Bf (h1:x≠y)(h2:x∈s):x∈s.erase y:=QO.mpr ⟨h1,h2⟩
lemma T (h:x∈s\t):x∈s/\x∉t:=QM.mp h
lemma Gc (h1:x∈s)(h2:x∉t):x∈s\t:=QM.mpr ⟨h1,h2⟩
lemma An (h:x∈s∩t):x∈s/\x∈t:=QN.mp h
lemma Jb (h1:x∈s)(h2:x∈t):x∈s∩t:=QN.mpr ⟨h1,h2⟩
lemma Bb:s.erase x⊆s:=erase_subset _ _
lemma Ar:#(s∪t)<=#s+#t:=Qo _ _
lemma Ai (h:x∈s):x∈s∪t:=QK _ h
lemma Ay (h:x∈t):x∈s∪t:=QL _ h
lemma Ir:#({x,y,z}:F a)<=3:=(card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
lemma It (s t:F a):#s<=#(s\t)+#t:=by have:=Hy s t;have:=N (inter_subset_right (s₁:=s) (s₂:=t));omega
lemma Aq (s:F a)(x:a):#s<=#(s.erase x)+1:=by have:=pred_card_le_card_erase (s:=s) (a:=x);omega
end
lemma Bn{a b:α}[LinearOrder α]:a<=max a b:=le_max_left _ _
lemma Bz{a b:α}[LinearOrder α]:b<=max a b:=le_max_right _ _
lemma Jt{a b:α}[LinearOrder α]:min a b<=a:=min_le_left _ _
lemma Ja{a b:α}[LinearOrder α]:min a b<=b:=min_le_right _ _
lemma J{n:Nat}:(0:R)<=n:=Xt _
lemma Dp{x:R}:0<=x^2:=sq_nonneg _
lemma Dj{p q:C}:inc p q↔inc q p:=wY _ _
lemma V{m n:Nat}(h:m<=n):(m:R)<=n:=Nat.cast_le.mpr h
lemma Gf{a b:Nat}(h:a<=b+1):(a:R)<=b+1:=by exact_mod_cast h
lemma Jc{a b:Nat}(h:a<=b+2):(a:R)<=b+2:=by exact_mod_cast h
lemma Jy{a b c:Nat}(h:a<=b+c):(a:R)<=b+c:=by exact_mod_cast h
lemma Dk{a b c:Nat}(h:a<=b*c):(a:R)<=b*c:=by exact_mod_cast h
lemma Br{n:Nat}(h:0<n):(0:R)<n:=Xu.mpr h
lemma Au{p q l1 l2:C}(h:p≠q)(h1:inc p l1)(h2:inc q l1)(h3:inc p l2)(h4:inc q l2):l1=l2:=Z h (Dj.mp h1) (Dj.mp h2) (Dj.mp h3) (Dj.mp h4)
lemma Q{l1 l2:C}(h:l1≠l2):inc (join l1 l2 h) l1:=Dj.mp (Dw h)
lemma M{l1 l2:C}(h:l1≠l2):inc (join l1 l2 h) l2:=Dj.mp (Dx h)
lemma Js{p q:C}(h:p≠q):S p q=join p q h:=XK h
lemma Av{p q:C}(h:p≠q):inc p (S p q):=Js h▸Dw h
lemma Bc{p q:C}(h:p≠q):inc q (S p q):=Js h▸Dx h
lemma Jf (p:C)(h0:p.rep 0=0)(h1:p.rep 1=0)(h2:p.rep 2=0):False:=Hn p (funext λ i=>by fin_cases i<;>simp[*])
lemma Jk{x y z l:C}(h1:inc x l)(h2:inc y l)(h3:inc z l):dot3 x.rep (q8 y.rep z.rep)=0:=by
 by_cases e:y=z;. rw[e,kA];simp[dot3]
 rw[Gz e h2 h3]at h1;dsimp[join]at h1;rwa[<-Bi x,Dy]at h1
lemma De{a b:R}{n:Nat}(hb:0<b)(h:Ab (a/b)<=n):a<=b*n:=by rw[XA];exact(Bw hb).mp ((Nat.le_ceil _).trans (V h))
lemma Jh{a b:R}{n:Nat}(hb:0<b)(h:Ab (a/b)+1<=n):a<b*n:=by rw[XA];exact(div_lt_iff₀ hb).mp (lt_of_le_of_lt (Nat.le_ceil _) (by have:(Ab (a/b):R)+1<=n:=(by exact_mod_cast h);linarith))
lemma Jz{j b:F C}(o:b⊆j):#(U b)<=#(U j)+#(j\b)*#b:=by
 set k:=(U b).filter (·∉U j);refine(N (λ l a=>by by_cases h:l∈U j<;>simp[k,a,h]:U b⊆U j∪k)).trans (Ar.trans (Ih (Dc (f:=λ x=>k.filter (inc x)) ?_ ?_) _))
 . intro l a;rcases A (s:=(U b)) a with⟨c,d⟩
   have:=Dz.mp c;have:=N (Ia (inc · l) o);have:#(P j l)≠2:=λ h=>d (Dz.mpr h);have⟨x,g,p⟩:=Iv (by dsimp[P,qJ]at*;omega:#(P b l)<#(P j l));exact Bp x (Gc (D g) (λ h=>p (H h ((A g).2)))) (H a ((A g).2))
 . intro x g
   have i:∀ l∈k.filter (inc x),∃ q∈P b l,q≠x:=λ l a=>by
    have:=Dz.mp (A (s:=(U b)) (A a).1).1;have⟨q,m⟩:=Df.mp (by dsimp[P]at*;omega:0<#(P b l));exact⟨q,m,λ h=>(T g).2 (h▸D m)⟩
   refine Dd (λ l=>if h:l∈k.filter (inc x)then (i l h).choose else x) (λ l h=>by simp[E h];exact Ad (D (i l (E h)).choose_spec.1)) (λ r c t d e=>by
     dsimp at e;rw[XK (E c),XK (E d)]at e;have n:=(i r (E c)).choose_spec;have u:=(i t (E d)).choose_spec
     exact Au n.2 (A n.1).2 (A (E c)).2 (e▸(A u.1).2) (A (E d)).2)
lemma Kd{d:F C}{ah:Nat}{l:C}(aq:#(U d)<=ah*#d)(an:2*#d<=3*#(P d l)):#(d.filter λ p=>¬inc p l)<=3*ah:=by
 set j:=d.filter λ p=>¬inc p l;set n:=P d l;have ax:#n+#j=#d:=Gi (inc · l);by_cases am:#d=0;. omega
 let g (p:C):=n.filter λ q=>∀ r∈j.erase p,¬inc r (S p q)
 have ap:∀ p∈j,#n - #j<=#(g p):=λ p f=>by
  set aj:=n.filter λ q=>∃ r∈j.erase p,inc r (S p q)
  have z:#aj<=#j:=(Dc (λ q k=>by rcases A (s:=n) k with⟨a,r,b,c⟩;exact Bp r b (H a c)) λ r ar=>Hw.mpr λ a o b t=>by
    by_contra m;have ac:=(A (s:=d) (D o)).2;have ad:=(A (s:=d) (D t)).2;have a2:p≠a:=λ h=>(A (s:=d) f).2 (h▸ac);have a9:p≠b:=λ h=>(A (s:=d) f).2 (h▸ad)
    exact(A (s:=d) f).2 (Au m (Bc a2) (Au (I ar) (A o).2 (Av a2) (A t).2 (Av a9)▸Bc a9) ac ad▸Av a2)).trans (by simp[Aa])
  have v:=Gi (s:=n) (λ q=>∀ r∈j.erase p,¬inc r (S p q));rw[show n.filter (λ q=>¬∀ r∈j.erase p,¬inc r (S p q))=aj by ext q;simp[aj];tauto]at v;dsimp[g];omega
 set ak:=j.biUnion λ p=>(g p).image (p,·)
 have u:∀ i∈ak,P d (S i.1 i.2)={i.1,i.2}:=λ i h=>by
  have⟨p,f,a0⟩:=Ds h;rcases W a0 with⟨q,k,rfl⟩;have m:p≠q:=λ e=>(A (s:=d) f).2 (e▸(A (s:=d) (D k)).2);ext x;simp only[P,qJ,He,Aj,Ag];refine⟨?_,by rintro (rfl|rfl);exact⟨(A (s:=d) f).1,Av m⟩;exact⟨(A (s:=d) (D k)).1,Bc m⟩⟩
  rintro ⟨av,ae⟩;by_cases ag:x=p;. exact .inl ag
  right;by_cases af:inc x l
  . by_contra aw;exact(A (s:=d) f).2 (Au aw ae (Bc m) af (A (s:=d) (D k)).2▸Av m)
  . exact((A k).2 x (Bf ag (H av af)) ae).elim
 have z:#ak<=#(U d):=Dd (λ i=>S i.1 i.2) (λ i h=>by
   have⟨p,f,a0⟩:=Ds (E h);rcases W a0 with⟨q,k,rfl⟩;have:=u (p,q) (E h);dsimp[P]at this
   rw[QW,Dz,this,Gv (show p≠q from λ e=>(A (s:=d) f).2 (e▸(A (s:=d) (D k)).2))])
  (λ a o b t e=>by
   dsimp at e;have a1:({a.1,a.2}:F C)={b.1,b.2}:=by rw[<-u a (E o),<-u b (E t),e]
   have⟨as,a3,a5⟩:=Ds (E o);rcases W a5 with⟨au,a4,rfl⟩;have⟨aa,a6,a8⟩:=Ds (E t);rcases W a8 with⟨ab,a7,rfl⟩;dsimp at a1;have w:as∈({aa,ab}:F C):=a1▸by simp
   have y:au∈({aa,ab}:F C):=a1▸by simp
   simp at w y
   exact Qe (Hp w λ h=>(A (s:=d) a3).2 (h▸(A (s:=d) (D a7)).2)) (Hm y λ h=>(A (s:=d) a6).2 (h▸(A (s:=d) (D a4)).2)))
 have v:#j*(#n - #j)<=#ak:=by
  rw[card_biUnion λ a _ b _ h=>disjoint_left.mpr λ x z v=>by rcases W z with⟨_,_,rfl⟩;have⟨_,_,e⟩:=W v;exact h (Hu Prod.fst e).symm]
  exact B ((by simp:#j*(#n - #j)=∑ _∈j,(#n - #j)).trans_le (Dq ap)) (X1 rfl λ _ _=>(Ql _ λ _ _ h=>Hu Prod.snd h).symm).le
 have:#d<=3*(#n - #j):=by omega
 exact Nat.le_of_mul_le_mul_right (by nlinarith:#j*#d<=3*ah*#d) (Nat.pos_of_ne_zero am)
def L (p:C)(v:R×R):=p.rep 0*v.1+p.rep 1*v.2+p.rep 2=0
def O (p q:C):=p.rep 0*q.rep 1=p.rep 1*q.rep 0
def Bx (p:C):=p.rep 0≠0\/p.rep 1≠0
def Ap (p:C):WithTop R:=if p.rep 1=0 then ⊤ else ↑(-p.rep 0/p.rep 1)
lemma Dm{p q:C}(h:O p q):O q p:=by dsimp[O]at*;linarith
lemma Dr{p q:C}(c:Bx p)(d:Bx q):Ap p=Ap q↔O p q:=by dsimp[Ap,O,Bx]at*;split_ifs with b a a<;>simp_all [div_eq_div_iff];grind
lemma Dn{p q r:C}(a:Bx p)(b:Bx q)(c:Bx r)(d:O p q)(e:O q r):O p r:=(Dr a c).mp (((Dr a b).mpr d).trans ((Dr b c).mpr e))
def Ba (p q:C):R×R:=
 let d:=p.rep 0*q.rep 1-p.rep 1*q.rep 0;((p.rep 1*q.rep 2-p.rep 2*q.rep 1)/d,(p.rep 2*q.rep 0-p.rep 0*q.rep 2)/d)
lemma Hs{p q:C}(h:¬O p q):L p (Ba p q)/\L q (Ba p q):=by have a:=Xa.mpr h;constructor<;>(dsimp[L,Ba];rw[mul_div_assoc',mul_div_assoc',<-add_div,div_add' _ _ _ a,div_eq_zero_iff];left;ring)
lemma Ha{p q:C}{v:R×R}(h:¬O p q)(a:L p v)(b:L q v):v=Ba p q:=by
 have c:=Xa.mpr h;dsimp[L]at a b;dsimp[Ba];ext
 . rw[Dh c];linear_combination q.rep 1*a-p.rep 1*b
 . rw[Dh c];linear_combination p.rep 0*b-q.rep 0*a
lemma Ht{p q:C}{v:R×R}(a:O p q)(d:p≠q)(b:L p v)(c:L q v):False:=by
 apply d;rw[wy];dsimp[O,L]at*;ext i;fin_cases i<;>simp[q8]
 . linear_combination v.1*a+p.rep 1*c-q.rep 1*b
 . linear_combination v.2*a+q.rep 0*b-p.rep 0*c
 . linarith
abbrev Iq (b:F C):F (R×R):=((b×ˢb).filter λ a=>¬O a.1 a.2).image λ a=>Ba a.1 a.2
abbrev Y (a:F C):F (R×R):=(Iq a).filter λ v=>#(a.filter λ p=>L p v)=2
abbrev Gq (a:F C):F (R×R):=(Iq a).filter λ v=>3<=#(a.filter λ p=>L p v)
lemma Ip{b:F C}{p q:C}{v:R×R}(g:p∈b)(i:q∈b)(a:¬O p q) (c:L p v) (d:L q v) (f:v∉Gq b):v∈(Y b).filter (L p):=by
 have j:v∈Iq b:=Ha a c d▸Hf (p,q) (H (Ak g i) a) rfl;have e:p≠q:=λ h=>a (by rw[h];dsimp[O];ring);have:2<=#(b.filter λ r=>L r v):=(Gv e)▸N λ r k=>by rcases Aj.mp k with rfl|h;exact H g c;exact H (Ag.mp h▸i) (Ag.mp h▸d)
 have:#(b.filter λ r=>L r v)<3:=by by_contra h;exact f (H j (by omega))
 exact H (H j (by omega)) c
lemma Kc{i:F C}{t:Nat}(f:∀ p∈i,Bx p) (ay:∀ p∈i,t<=#((i.erase p).filter (O p))) (c1:∃ p∈i,∃ q∈i,¬O p q):∃ p∈i,t<=2*#((Y i).filter (L p)):=by
 have a7:∀ p∈i,∀ m∈i,¬O p m->∀ cb⊆i,(∀ q∈cb,O m q/\Ba p q∈(Y i).filter (L p))-> #cb<=#((Y i).filter (L p)):=λ p c2 m au ax cb b6 bd=>
  Dd (Ba p) (λ q az=>Ad (bd q (E az)).2) λ a an b ap e=>by
   have bg:=b6 (E an);have bj:=b6 (E ap);have bh:=(bd a (E an)).1;have bk:=(bd b (E ap)).1;by_contra c0;exact Ht (Dn (f _ bg) (f m au) (f _ bj) (Dm bh) bk) c0 (Hs λ h=>ax (Dn (f p c2) (f _ bg) (f m au) h (Dm bh))).2 (e▸(Hs λ h=>ax (Dn (f p c2) (f _ bj) (f m au) h (Dm bk))).2)
 by_cases be:(Gq i).Nonempty
 . have⟨ca,c8,bx⟩:=Di (Gq i) Prod.fst be
   have⟨v,cf,bz⟩:=Di ((Gq i).filter (·.1=ca.1)) Prod.snd ⟨ca,H c8 rfl⟩;have⟨c9,ch⟩:=A cf;have ab:∀ w:R×R,(v.1<w.1\/(w.1=v.1/\v.2<w.2))->w∉Gq i:=λ w af ba=>by
    rcases lt_or_eq_of_le (bx w ba) with cg|bt
    . rcases af with h|⟨h,_⟩<;>linarith
    . have:=bz w (H ba bt);rcases af with h|⟨_,h⟩<;>linarith
   set a4:=i.filter (L · v);have⟨ag,n,ah,x,aj,y,bn,bp,bq⟩:=two_lt_card.mp (by have:=(A c9).2;dsimp[a4];omega:2<#a4)
   have a9:∀{a b},a∈a4->b∈a4->a≠b->Ap a≠Ap b:=λ an ap h e=>
    Ht ((Dr (f _ (D an)) (f _ (D ap))).mp e) h (A an).2 (A ap).2
   obtain⟨l,m,j,bv,au,bu,ar,av⟩:∃ l m j,l∈a4/\m∈a4/\j∈a4/\Ap l<Ap m/\Ap m<Ap j:=by
    rcases Da (a9 n x bn) with a|a<;>rcases Da (a9 x y bq) with b|b<;>rcases Da (a9 n y bp) with c|c<;>
    first|exact⟨ag,ah,aj,n,x,y,a,b⟩|exact⟨ag,aj,ah,n,y,x,c,b⟩|exact⟨aj,ag,ah,y,n,x,c,a⟩|exact⟨ah,ag,aj,x,n,y,a,c⟩|exact⟨ah,aj,ag,x,y,n,b,c⟩|exact⟨aj,ah,ag,y,x,n,b,a⟩
   rcases A (s:=i) bv with⟨z,bf⟩;rcases A (s:=i) au with⟨o,bw⟩;rcases A (s:=i) bu with⟨u,a6⟩;have as:l.rep 1≠0:=λ h=>by simp[Ap,h]at ar
   have aa:m.rep 1≠0:=λ h=>by simp[Ap,h]at av
   set T:=-m.rep 0/m.rep 1;have b2:-l.rep 0/l.rep 1<T:=by simpa[Ap,as,aa]using ar
   have ac:¬O l m:=λ h=>ar.ne ((Dr (f _ z) (f _ o)).mpr h);have ad:¬O m j:=λ h=>av.ne ((Dr (f _ o) (f _ u)).mpr h);set PM:=(i.erase m).filter (O m)
   have aq:∀ p∈i,L p v->p.rep 1≠0->∀ q∈i,O m q->q.rep 1≠0->¬O p q-> -p.rep 0/p.rep 1≠T->0<(-(q.rep 0*v.1+q.rep 1*v.2+q.rep 2)/q.rep 1)/(-p.rep 0/p.rep 1-T)->Ba p q∈(Y i).filter (L p):=λ p a1 c3 n q g k a0 ae c6 ce=>by
    set b5:=-p.rep 0/p.rep 1;set d:=-(q.rep 0*v.1+q.rep 1*v.2+q.rep 2)/q.rep 1;have c7:-q.rep 0/q.rep 1=T:=by simpa[Ap,aa,a0]using((Dr (f _ o) (f _ g)).mpr k).symm
    set ak:=d/(b5-T);set w:R×R:=(v.1+ak,v.2+b5*ak);have b8:L p w:=by dsimp[L,w]at c3 ⊢;have:p.rep 1*(b5*ak)=-p.rep 0*ak:=(by dsimp[b5];field_simp[n]);linarith
    have a3:L q w:=by
     have af:w.2-v.2=T*(w.1-v.1)+d:=by dsimp[w,ak];field_simp[Xa.mpr c6];ring
     dsimp[L];rw[<-c7]at af;dsimp[d]at af;field_simp[a0]at af;linarith
    rw[<-Ha ae b8 a3];exact Ip a1 g ae b8 a3 (ab w (.inl (by dsimp[w];linarith)))
   have c4:∀ q∈PM,Ba l q∈(Y i).filter (L l)\/Ba j q∈(Y i).filter (L j):=λ q b0=>by
    have g:=K (A (s:=i.erase m) b0).1;have k:=(A (s:=i.erase m) b0).2;have a0:q.rep 1≠0:=λ h=>by have:=(Dr (f _ o) (f _ g)).mpr k;simp[Ap,aa,h]at this
    have c5:q.rep 0*v.1+q.rep 1*v.2+q.rep 2≠0:=λ cc=>Ht k (I (A (s:=i.erase m) b0).1).symm bw cc;set d:=-(q.rep 0*v.1+q.rep 1*v.2+q.rep 2)/q.rep 1;have b4:¬O l q:=λ h=>ac (Dn (f _ z) (f _ g) (f _ o) h (Dm k));have a2:¬O j q:=λ h=>ad (Dn (f _ o) (f _ g) (f _ u) k (Dm h));rcases Da (Gy (Xc.mpr c5) a0) with br|bs
    . exact .inl (aq l z bf as q g k a0 b4 b2.ne (div_pos_of_neg_of_neg br (sub_neg.mpr b2)))
    . right;by_cases a5:j.rep 1=0
      . set w:R×R:=(v.1,v.2+d)
        have b7:L j w:=by dsimp[L,w]at a6 ⊢;rw[a5]at a6 ⊢;linarith
        have a3:L q w:=by dsimp[L,w,d];field_simp[a0];ring
        rw[<-Ha a2 b7 a3];exact Ip u g a2 b7 a3 (ab w (.inr ⟨rfl,by dsimp[w];linarith⟩))
      . have b3:T< -j.rep 0/j.rep 1:=by simpa[Ap,aa,a5]using av
        exact aq j u a6 a5 q g k a0 a2 b3.ne' (Dv bs (sub_pos.mpr b3))
   let bc q:=Ba l q∈(Y i).filter (L l);let bb q:=Ba j q∈(Y i).filter (L j);have cj:=a7 l z m o ac (PM.filter bc) (λ _ h=>K (A (s:=i.erase m) (D h)).1) λ _ h=>⟨(A (s:=i.erase m) (D h)).2,(A h).2⟩;have ck:=a7 j u m o (λ h=>ad (Dm h)) (PM.filter bb) (λ _ h=>K (A (s:=i.erase m) (D h)).1) λ _ h=>⟨(A (s:=i.erase m) (D h)).2,(A h).2⟩;have:=B (ay m o) (B (N (λ q az=>by rcases c4 q az with h|h;exact Ai (H az h);exact Ay (H az h):PM⊆PM.filter bc∪PM.filter bb)) Ar)
   by_cases cd:#((Y i).filter (L l))<=#((Y i).filter (L j))
   . exact⟨j,u,by omega⟩
   . exact⟨l,z,by omega⟩
 . rw[Jd]at be;have⟨p,a1,q,g,aw⟩:=c1
   have:=a7 p a1 q g aw ((i.erase q).filter (O q)) (λ _ b1=>K (D b1)) λ r b1=>
    let b9:=K (D b1);let a8:¬O p r:=λ h=>aw (Dn (f p a1) (f r b9) (f q g) h (Dm (A b1).2))
    ⟨(A b1).2,Ip a1 b9 a8 (Hs a8).1 (Hs a8).2 (by simp[be])⟩
   exact⟨p,a1,by have:=ay q g;omega⟩
lemma Kb{d:F C}{t:Nat}(b:∀ p∈d,Bx p) (a1:∀ p∈d,t<=#((d.erase p).filter (O p))) (as:∃ p∈d,∃ q∈d,¬O p q):t^2<=32*#(Y d):=by
 by_cases b0:t=0;. subst b0;simp
 set r:=(t+3)/4;have ar:∀ k ≤ r,∃ l⊆d,#l=k/\∑ i∈range k,(t-3*i)<=2*∑ p∈l,#((Y d).filter (L p)):=λ k=>by
  induction k with
  | zero=>intro _;exact⟨∅,empty_subset _,card_empty,by simp⟩
  | succ k ah=>
   intro b6;have⟨l,o,an,bb⟩:=ah (by omega);set a:=d\l
   have a4:∀ p∈a,t-k<=#((a.erase p).filter (O p)):=λ p b7=>by
    have af:(d.erase p).filter (O p)⊆((a.erase p).filter (O p))∪l:=λ q b8=>by
     have⟨ab,ay⟩:=A b8;by_cases c:q∈l;exact Ay c;exact Ai (H (Bf (I ab) (Gc (K ab) c)) ay)
    have:=B (a1 p (T b7).1) (B (N af) Ar);omega
   have ad:∃ p∈a,∃ q∈a,¬O p q:=by
    have⟨aj,z,b2,aa,ae⟩:=as;have a7:∀ x∈d,∃ y∈a,O x y:=λ x a5=>by
     set am:=insert x ((d.erase x).filter (O x));have:t+1<=#am:=by rw[Hv (by simp)];have:=a1 x a5;omega
     have⟨y,ag,ac⟩:=Iv (by omega:#l<#am);rcases Aj.mp ag with rfl|h
     . exact⟨y,Gc a5 ac,by dsimp[O];ring⟩
     . exact⟨y,Gc (K (D h)) ac,(A h).2⟩
    have⟨b1,a0,av⟩:=a7 aj z;have⟨ak,g,ax⟩:=a7 b2 aa;exact⟨b1,a0,ak,g,λ h=>ae (Dn (b aj z) (b ak (T g).1) (b b2 aa) (Dn (b aj z) (b b1 (T a0).1) (b ak (T g).1) av h) (Dm ax))⟩
   have⟨p,au,b3⟩:=Kc (λ x a5=>b x (T a5).1) a4 ad;have⟨aw,f⟩:=T au;set a6:=(Y a).filter λ v=>L p v/\∃ q∈l,L q v
   have b4:#a6<=#l:=(Dc (λ v n=>by rcases (A (s:=Y a) n).2.2 with⟨q,c,az⟩;exact Bp q c (H n az)) λ q c=>Hw.mpr λ bc m bd a2=>by
     have w:¬O p q:=λ h=>Ht h (λ e=>f (e▸c)) (A (s:=Y a) (D m)).2.1 (A m).2
     rw[Ha w (A (s:=Y a) (D m)).2.1 (A m).2,Ha w (A (s:=Y a) (D a2)).2.1 (A a2).2]).trans (by simp)
   have a3:(Y a).filter (L p)⊆(Y d).filter (L p)∪a6:=λ v n=>by
    have⟨j,a9⟩:=A n;by_cases u:∃ q∈l,L q v;. exact Ay (H j ⟨a9,u⟩)
    push Not at u;refine Ai (H (H (?_) (?_)) a9)
    . rcases W (A j).1 with⟨ba,a8,rfl⟩;have⟨m,a2⟩:=X (D a8)
      exact Hf ba (H (Ak (T m).1 (T a2).1) (A a8).2) rfl
    . rw[show d.filter (L · v)=a.filter (L · v) by ext r;simp[a];grind];exact(A j).2
   have aq:=B (N a3) Ar;dsimp[a]at aq;refine⟨insert p l,insert_subset_iff.mpr ⟨aw,o⟩,by rw[Hv f,an],?_⟩
   rw[sum_range_succ,sum_insert f];omega
 have⟨l,o,_,b9⟩:=ar r Aw;have b5:∑ p∈l,#((Y d).filter (L p))<=2*#(Y d):=
  calc _=∑ v∈Y d,∑ p∈l,if L p v then 1 else 0:=by simp_rw[Qy];exact X6
   _<=∑ _∈Y d,2:=Dq λ v n=>by rw[<-Qy];exact B (N (Ia _ o)) (A n).2.le
   _=2*#(Y d):=by simp[XA]
 have ap:∀ k ≤ r,k*(2*t+3)<=2*∑ i∈range k,(t-3*i)+3*k^2:=λ k=>by
  induction k with
  | zero=>intro _;simp
  | succ k ah=>intro b6;rw[sum_range_succ];have:=ah (by omega);have:2*(t-3*k)+6*k=2*t:=(by omega);nlinarith
 have:=ap r Aw;have:3*r<=t+3:=(by omega);have:t<=4*r:=(by omega);nlinarith[sq t]
lemma Ka{av a7:F C}{r:C}{t:Nat} (b4:2<=#a7) (k:∀ l∈a7,inc r l) (ag:∀ p∈av,∃ l∈a7,inc p l) (a6:∀ l∈a7,t+2<=#(P av l)):t^2<=32*#(U av):=by
 let j:Vec3:=![0,0,1];have a8:j≠0:=λ h=>by simpa[j]using Dt h 2
 have⟨f,u⟩:∃ f:GL (Fin 3) R,qI f r=mk j a8:=by
  set v:=r.rep;suffices ∃(s:Matrix (Fin 3) (Fin 3) R) (c:R),s.det≠0/\c≠0/\s.mulVec v=c•j by
   have⟨s,c,b1,z,as⟩:=this;exact⟨Matrix.GeneralLinearGroup.mkOfDetNeZero s b1,by rw[<-Bi r,kD,Hg];exact⟨c,z,as⟩⟩
  have ay:v 0≠0\/v 1≠0\/v 2≠0:=by by_contra h;push Not at h;exact Jf r h.1 h.2.1 h.2.2
  rcases ay with h|h|h<;>[refine⟨Matrix.of ![![-v 2,0,v 0],![-v 1,v 0,0],![1,0,0]],v 0,?_⟩;refine⟨Matrix.of ![![v 1,-v 0,0],![0,-v 2,v 1],![0,1,0]],v 1,?_⟩;refine⟨Matrix.of ![![v 2,0,-v 0],![0,v 2,-v 1],![0,0,1]],v 2,?_⟩]<;>exact⟨by simp[Matrix.det_fin_three,h],h,funext λ i=>by fin_cases i<;>simp[Matrix.mulVec,dotProduct,Qg,j]<;>ring⟩
 set d:=av.image (qI f);set o:=mk j a8;set s:=d.erase o;rw[<-wc f av];have y:∀ p∈s,Bx p:=λ p w=>by
  by_contra h;dsimp[Bx]at h;push Not at h;exact I w (by rw[<-Bi p,Hg];exact⟨p.rep 2,λ af=>Jf p h.1 h.2 af,funext λ i=>by fin_cases i<;>simp[j,h.1,h.2]⟩)
 have a1:∀ a∈a7,(qR f a).rep 2=0:=λ a b=>by
  have a9:inc o (qR f a):=u▸(Ib f r a).mpr (k a b);rw[<-Bi (qR f a),Dy]at a9;simpa[dot3,j]using a9
 have n:∀ a∈a7,t+2<=#(P d (qR f a)):=λ a b=>by
  dsimp[d,P];rw[jZ,Ql _ (zh f)];exact a6 a b
 have a5:∀ p∈s,t<=#((s.erase p).filter (O p)):=λ p w=>by
  rcases W (K w) with⟨x,az,rfl⟩;have⟨a,b,an⟩:=ag x az;set l:=qR f a;have m:=a1 a b;have aw:l.rep 0≠0\/l.rep 1≠0:=by by_contra h;push Not at h;exact Jf l h.1 h.2 m
  have ac:=(Ib f x a).mpr an;have ar:((P d l).erase o).erase (qI f x)⊆(s.erase (qI f x)).filter (O (qI f x)):=λ q b0=>by
   have a3:=K b0;refine H (Bf (I b0) (Bf (I a3) (D (K a3)))) (?_);have ae:=(A (K a3)).2;dsimp[inc,dot3,O]at ac ae ⊢;rw[m]at ac ae;rcases aw with h|h<;>apply mul_right_cancel₀ h<;>grind
  have:t+2<=#(P d l):=n a b;have:=Aq (P d l) o;have:=Aq ((P d l).erase o) (qI f x);have:=N ar;omega
 have aj:∃ p∈s,∃ q∈s,¬O p q:=by
  have⟨a4,a0,au,m,ax⟩:=one_lt_card.mp (by omega:1<#a7)
  have ab:∀ a∈a7,∃ p∈s,inc p (qR f a):=λ a b=>by
   have:=n a b;have:=Aq (P d (qR f a)) o;have⟨p,w⟩:=Df.mp (by omega:0<#((P d (qR f a)).erase o));exact⟨p,Bf (I w) (D (K w)),(A (K w)).2⟩
  have⟨p,aa,a2⟩:=ab a4 a0;have⟨q,ad,aq⟩:=ab au m;refine⟨p,aa,q,ad,λ am=>ax ?_⟩
  have ah:=a1 a4 a0;have ap:inc q (qR f a4):=by dsimp[inc,dot3,O]at a2 am ⊢;rw[ah]at a2 ⊢;rcases y p aa with h|h<;>apply Iy h<;>grind
  exact jW f (Au (I ad) ap (u▸(Ib f r a4).mpr (k a4 a0)) aq (u▸(Ib f r au).mpr (k au m)))
 have:=Kb y a5 aj;let g (v:R×R):C:=mk ![v.1,v.2,1] (λ h=>by simpa using Dt h 2)
 have ak:#(Y s)<=#(U d):=Dd g (λ v as=>by
   rw[QW,Dz];have b5:¬inc o (g v):=by dsimp[o,g];rw[Dy];simp[dot3,j]
   have b3:∀ p,inc p (g v)↔L p v:=λ p=>by dsimp[g,L];conv_lhs=>rw[<-Bi p];rw[Dy];simp[dot3]
   rw[show qJ d (g v)=s.filter (L · v) by ext p;simp[qJ,s,b3];grind];exact(A (E as)).2)
  (λ b6 _ b7 _ e=>by have⟨c,_,z⟩:=Hg.mp e;have af:(1:R)=c:=(by simpa using Dt z 2);subst af;exact Qe (by simpa using Dt z 0) (by simpa using Dt z 1))
 dsimp[d,U]at ak;omega
def G (q a p:C):R:=
 let w:=q8 q.rep a.rep;dot3 (q8 q.rep p.rep) w/dot3 (q8 p.rep a.rep) w
lemma Bt{q c p:C}(h:q≠c){a b:R}(d:p.rep=a•q.rep+b•c.rep):G q c p=b/a:=by
 have f:q8 q.rep p.rep=b•q8 q.rep c.rep:=by rw[d];ext i;fin_cases i<;>simp[q8]<;>ring
 have g:q8 p.rep c.rep=a•q8 q.rep c.rep:=by rw[d];ext i;fin_cases i<;>simp[q8]<;>ring
 dsimp[G];rw[f,g,Gk,Gk,mul_div_mul_right _ _ (λ e=>Hx h (Hz.mp e))]
lemma Be{l q c p:C}(h:q≠c)(n:inc q l)(j:inc c l)(f:inc p l):∃ a b:R,p.rep=a•q.rep+b•c.rep:=by
 set w:=q8 q.rep c.rep;have g:dot3 p.rep w=0:=by rw[Gz h n j]at f;dsimp[join]at f;rwa[<-Bi p,Dy]at f
 have k:dot3 w w≠0:=λ e=>Hx h (Hz.mp e);refine⟨dot3 (q8 p.rep c.rep) w/dot3 w w,dot3 (q8 q.rep p.rep) w/dot3 w w,?_⟩
 have d:(dot3 w w)•p.rep=dot3 (q8 p.rep c.rep) w•q.rep+dot3 (q8 q.rep p.rep) w•c.rep+dot3 p.rep w•w:=by ext i;fin_cases i<;>dsimp[w]<;>simp[dot3,q8]<;>ring
 rw[g,Db,XE]at d;ext i;have m:=Dt d i;simp at m ⊢;rw[Bg,Bg,<-add_div,Dh k];linarith
lemma Ah{p q r:C}{a b:R}(c:p.rep=a•q.rep+b•r.rep):(p≠r->a≠0)/\(p≠q->b≠0):=⟨λ h d=>h<|by rw[d,Db,XF]at c;rw[<-Bi p,<-Bi r,Hg];exact⟨b,λ e=>Hn p (by rw[c,e,Db]),c⟩,λ h e=>h<|by rw[e,Db,XE]at c;rw[<-Bi p,<-Bi q,Hg];exact⟨a,λ d=>Hn p (by rw[c,d,Db]),c⟩⟩
lemma Kn{q r:C}(e:q≠r){a b:R}(h:a•q.rep+b•r.rep=0):a=0/\b=0:=by
 have f:=Hx e;have c:q8 (a•q.rep+b•r.rep) r.rep=a•q8 q.rep r.rep:=by ext i;fin_cases i<;>simp[q8]<;>ring
 have d:q8 q.rep (a•q.rep+b•r.rep)=b•q8 q.rep r.rep:=by ext i;fin_cases i<;>simp[q8]<;>ring
 rw[h,show q8 (0:Vec3) r.rep=0 by ext i;fin_cases i<;>simp[q8]]at c
 rw[h,show q8 q.rep (0:Vec3)=0 by ext i;fin_cases i<;>simp[q8]]at d
 exact⟨Hp (smul_eq_zero.mp c.symm) f,Hp (smul_eq_zero.mp d.symm) f⟩
lemma Bu{l q c p:C}(h:q≠c)(i:inc q l)(d:inc c l)(g:inc p l)(e:p≠q)(f:p≠c):G q c p≠0:=by have⟨a,b,r⟩:=Be h i d g;rw[Bt h r];exact Gy ((Ah r).2 e) ((Ah r).1 f)
lemma Gh{l q a b c:C}(h:q≠a)(r:inc q l)(d:inc a l)(s:inc b l)(t:inc c l)(o:b≠a)(p:c≠a)(e:G q a b=G q a c):b=c:=by have⟨j,m,f⟩:=Be h r d s;have⟨k,n,g⟩:=Be h r d t;rw[Bt h f,Bt h g]at e;have u:=(div_eq_div_iff ((Ah f).1 o) ((Ah g).1 p)).mp e;rw[wy,show q8 b.rep c.rep=(j*n-k*m)•q8 q.rep a.rep by rw[f,g];ext i;fin_cases i<;>simp[q8]<;>ring,show j*n-k*m=0 by linarith,Db]
lemma Jw{e f d k i m:C}(c:e≠f)(a:f≠d)(b:d≠e)(g:¬inc (join e f c) d) (a5:inc k e) (a6:inc i f) (a7:inc m d) (s:k≠join d e b) (t:i≠join e f c) (u:i≠join f d a) (v:m≠join d e b) (r:∃ l:C,inc k l/\inc i l/\inc m l):G (join e f c) (join d e b) k/G (join e f c) (join f d a) i=-G (join f d a) (join d e b) m:=by
 set y:=join e f c;set a8:=join f d a;set a9:=join d e b;have p:y≠a9:=λ h=>g (h▸Q b);have o:y≠a8:=λ h=>g (h▸M a);have j:a8≠a9:=λ h=>g (by dsimp[y];rw[<-Z c ((show join f d a=join d e b from h)▸M b) (Q a) (Q c) (M c)];exact M a);have⟨aa,ae,w⟩:=Be p (Q c) (M b) a5;have⟨ab,ac,n⟩:=Be o (M c) (Q a) a6;have⟨ad,af,x⟩:=Be j (M a) (Q b) a7;have z:=(Ah w).1 s;have a0:=(Ah n).1 u;have a3:=(Ah n).2 t;have a4:=(Ah x).1 v
 have q:dot3 y.rep (q8 a8.rep a9.rep)≠0:=λ am=>g<|by rw[Gz j (M a) (Q b)];dsimp[join];rwa[<-Bi y,Dy]
 have⟨l,ag,ah,aj⟩:=r;have ak:dot3 k.rep (q8 i.rep m.rep)=(aa*ac*af+ab*ad*ae)*dot3 y.rep (q8 a8.rep a9.rep):=by rw[w,n,x];simp[dot3,q8];ring
 have:=Hp (Ge.mp (ak.symm.trans (Jk ag ah aj))) q;rw[Bt p w,Bt o n,Bt j x];field_simp[z,a0,a3,a4];linarith
lemma Jx{l d c e f:C}(n:d≠c)(o:e≠f)(w:inc d l)(z:inc c l)(y:inc e l)(a0:inc f l):∃ ar as a1 a2:R,ar*a2-a1*as≠0/\(({d,c}:F C)≠{e,f}->¬(ar*a1=0/\as*a2=0))/\ ∀ x,inc x l->x≠c->x≠e->x≠f->ar*G d c x+as≠0/\a1*G d c x+a2≠0/\G e f x=(ar*G d c x+as)/(a1*G d c x+a2):=by
 have⟨g,k,a6⟩:=Be n w z y;have⟨j,m,a7⟩:=Be n w z a0;have s:g*m - -j*-k≠0:=λ ax=>Hx o<|by
  rw[show q8 e.rep f.rep=(g*m-j*k)•q8 d.rep c.rep by rw[a6,a7];ext i;fin_cases i<;>simp[q8]<;>ring,show g*m-j*k=0 by linarith,Db]
 refine⟨g,-k,-j,m,s,?_,?_⟩
 . rintro a3 ⟨ah,aj⟩;apply a3
   have a5:∀{p:C} {u v:R},p.rep=u•d.rep+v•c.rep->(v=0->p=d)/\(u=0->p=c):=λ r=>⟨λ aw=>not_not.mp λ h=>(Ah r).2 h aw,λ av=>not_not.mp λ h=>(Ah r).1 h av⟩;rcases Ge.mp ah with af|ag<;>rcases Ge.mp aj with au|a8
   . exact(s (by rw[af,au];ring)).elim
   . rw[(a5 a6).2 af,(a5 a7).1 a8];ext x;simp;tauto
   . rw[(a5 a6).1 (by linarith),(a5 a7).2 (by linarith)]
   . exact(s (by rw[ag,a8];ring)).elim
 . intro x a9 aq ac ad
   have⟨a,b,ae⟩:=Be n w z a9;have⟨aa,ab,q⟩:=Be o y a0 a9;have t:=(Ah ae).1 aq;have ak:=(Ah q).1 ad;have am:=(Ah q).2 ac;have a4:a-(aa*g+ab*j)=0/\b-(aa*k+ab*m)=0:=Kn n (by rw[sub_smul,sub_smul,<-add_sub_add_comm,Xb,<-ae,q,a6,a7];module);rw[Bt n ae,Bt o q];have ap:g*(b/a)+-k=(g*m - -j*-k)*(ab/a):=by field_simp[t];linear_combination g*a4.2-k*a4.1
   have an:-j*(b/a)+m=(g*m - -j*-k)*(aa/a):=by field_simp[t];linear_combination-j*a4.2+m*a4.1
   exact⟨by rw[ap];exact Gm s (Gy am t),by rw[an];exact Gm s (Gy ak t),by rw[ap,an,mul_div_mul_left _ _ s,div_div_div_cancel_right₀ t]⟩
def Ae (b:F R):F R:=((b.filter (·≠0))×ˢ(b.filter (·≠0))).image λ a=>a.1/a.2
def Az (n b:Nat)(c:R)(q d:C)(e:F C):=∃ s:F (F C),#s<=b/\(∀ a∈e,∃ t∈s,a∈t)/\∀ t∈s,(#(Ae (t.image (G q d))):R)<=c*n
abbrev Bj (n b:Nat)(c:R)(l:C)(d:F C):=∃ q a,q≠a/\inc q l/\inc a l/\Az n b c q a d
lemma Hb{n:Nat}{a:R}{q b:C}{c:F C}(h:(#(Ae (c.image (G q b))):R)<=a*n):Az n 1 a q b c:=⟨{c},by simp,λ _ d=>⟨c,QT _,d⟩,λ _ e=>by rwa[Ag.mp e]⟩
lemma Kg{n a:Nat}{c:R}{q d:C}{k l:F C}(h:l⊆k)(i:Az n a c q d k):Az n a c q d l:=
 let ⟨s,e,f,g⟩:=i;⟨s,e,λ b j=>f b (h j),g⟩
lemma Jn{n c a:Nat}{d b:R}{q e:C}{m:F C}(f:c<=a)(g:d<=b)(h:Az n c d q e m):Az n a b q e m:=
 let ⟨s,i,l,j⟩:=h;⟨s,i.trans f,l,λ t k=>(j t k).trans (Ax g (J))⟩
lemma Jq{n d:Nat}{e:R}{l:C}{j k:F C}(h:k⊆j)(f:Bj n d e l j):Bj n d e l k:=
 let ⟨q,i,a,b,c,g⟩:=f;⟨q,i,a,b,c,Kg h g⟩
lemma Jp{n f d:Nat}{h e:R}{l:C}{o:F C}(i:f<=d)(j:h<=e)(k:Bj n f h l o):Bj n d e l o:=
 let ⟨q,m,a,b,c,g⟩:=k;⟨q,m,a,b,c,Jn i j g⟩
lemma Kr{a b:F R}(h:a⊆b):Ae a⊆Ae b:=Ix (product_subset_product (Ia _ h) (Ia _ h))
lemma Is{i j:F C}(e:i⊆j)(f:C->R)(c:∀ x∈i,f x≠0):#(i.image (λ x=>log (f x))-i.image (λ x=>log (f x)))<=#(Ae (j.image f)):=by
 refine(N (t:=(Ae (j.image f)).image log) ?_).trans Bk;intro d m;rcases mem_sub.mp m with⟨_,k,_,l,rfl⟩;rcases W k with⟨g,a,rfl⟩;rcases W l with⟨h,b,rfl⟩;rw[<-log_div (c g a) (c h b)];exact Bm (Hf (f g,f h) (Ak (H (Bm (e a)) (c g a)) (H (Bm (e b)) (c h b))) rfl)
lemma Ke (au aw:F R)(aj:F (R×R))(ak:aj⊆au×ˢaw)(ac:∀ a∈au,a≠0)(ad:∀ b∈aw,b≠0) (n:Nat) (b0:#au<=n) (b4:#aw<=n) (d:R) (bg:0<d) (bp:d*(n:R)^2<=#aj) (bf:(#(aj.image λ p=>p.1/p.2):R)<=n):(∃ av⊆au,(d/16)*n<=#av/\(#(Ae av):R)<=(2^20/d^5)*n)/\(∃ ax⊆aw,(d/16)*n<=#ax/\(#(Ae ax):R)<=(2^20/d^5)*n):=by
 let c (b:Bool) (x:R):Prop:=if b then 0<x else x<0;let u (b:Bool×Bool):=aj.filter λ p=>c b.1 p.1/\c b.2 p.2
 have ap:aj⊆(univ:F (Bool×Bool)).biUnion u:=λ p r=>by
  have⟨am,an⟩:=X (ak r);exact Bp (decide (0<p.1),decide (0<p.2)) (QX _) (H r ⟨by rcases Da (ac _ am) with h|h<;>simp[c,h,h.le],by rcases Da (ad _ an) with h|h<;>simp[c,h,h.le]⟩)
 have⟨b,_,b8⟩:=Di (univ:F (Bool×Bool)) (λ b=>#(u b)) ⟨(true,true),QX _⟩
 have a3:(d/4)*(n:R)^2<=#(u b):=by have:(#aj:R)<=4*#(u b):=Dk (by simpa using Dc ap b8);linarith
 set As:=au.filter (c b.1);set Bs:=aw.filter (c b.2);set Gs:=u b;have a6:∀ s (ba:F R),(∀ x∈ba,c s x)->Bd log (ba:Set R):=λ s ba aa x j y t e=>by
  cases s;linarith[Ie (neg_pos.mpr (aa x (E j))) (neg_pos.mpr (aa y (E t))) (by simpa[Real.log_neg_eq_log]using e)]
  exact Ie (aa x (E j)) (aa y (E t)) e
 have l:Gs⊆As×ˢBs:=λ p r=>by have⟨am,an⟩:=X (ak (D r));exact Ak (H am (A r).2.1) (H an (A r).2.2)
 set ag:=As.image log;set ah:=Bs.image (-log ·);set GG:=Gs.image (Prod.map log (-log ·));have a0:=Ij l (a6 b.1 As λ _ h=>(A h).2) (λ _ f _ i e=>a6 b.2 Bs (λ _ h=>(A h).2) f i (neg_inj.mp e))
 have a4:(#(GG.image λ p=>p.1+p.2):R)<=n:=by
  have f:GG.image (λ p=>p.1+p.2)⊆(aj.image λ p=>p.1/p.2).image log:=λ z bh=>by
   rcases W bh with⟨_,k,rfl⟩;rcases W k with⟨a9,af,rfl⟩;have⟨j,t⟩:=X (ak (D af));dsimp;rw[show log a9.1+-log a9.2=log (a9.1/a9.2) by rw[<-sub_eq_add_neg,log_div (ac _ j) (ad _ t)]];exact Bm (Hf a9 (D af) rfl)
  exact B (V (B (N f) Bk)) bf
 have m:∀(s:Bool) (o:F R) (g:R->R),(g=log\/g=(-log ·))->(∀ x∈o,c s x)->∀{ab:F R},ab⊆o.image g->(d/4/4)*n<=#ab->(#(ab-ab):R)<=(1024/(d/4)^5)*n-> ∃ q⊆o,(d/16)*n<=#q/\(#(Ae q):R)<=(2^20/d^5)*n:=λ s o g aq a5 ab b6 bq ae=>by
  have b7:Bd g (o:Set R):=λ x j y t e=>a6 s o a5 j t (by rcases aq with rfl|rfl;exact e;exact neg_inj.mp e)
  set q:=o.filter (g ·∈ab);have a7:∀ x∈Ae q,0<x:=λ x j=>by
   rcases W j with⟨a8,k,rfl⟩;have⟨bb,bc⟩:=X k;have ar:=a5 _ (D (D bb));have as:=a5 _ (D (D bc))
   cases s<;>simp[c]at ar as;exact div_pos_of_neg_of_neg ar as;exact Dv ar as
  have b9:#(Ae q)<=#(ab-ab):=Dd g (λ x j=>by
   rcases W (E j) with⟨a8,k,rfl⟩;have⟨f,i⟩:=X k;rcases aq with rfl|rfl
   . rw[QW,log_div (A f).2 (A i).2];exact sub_mem_sub (A (s:=o) (D f)).2 (A (s:=o) (D i)).2
   . rw[QW];dsimp;rw[show-log (a8.1/a8.2)=-log a8.1 - -log a8.2 by rw[log_div (A f).2 (A i).2];ring]
     exact sub_mem_sub (A (s:=o) (D f)).2 (A (s:=o) (D i)).2)
   (λ bj f bk i e=>Ie (a7 bj (E f)) (a7 bk (E i)) (by rcases aq with rfl|rfl;exact e;exact neg_inj.mp e))
  rw[show 1024/(d/4)^5=2^20/d^5 by field_simp[bg.ne'];ring]at ae
  exact⟨q,Ac,by rw[Iw b7 b6];linarith,B (V b9) ae⟩
 have v:#ag<=n:=Bk.trans (Af.trans b0);have w:#ah<=n:=Bk.trans (Af.trans b4);have⟨bm,b1,ay,az⟩:=jy ag ah GG (Hk l) n v w (d/4) (by linarith) (by simpa[GG,a0]using a3) a4;have⟨bn,b5,b2,b3⟩:=kB ag ah GG (Hk l) n v w (d/4) (by linarith) (by simpa[GG,a0]using a3) a4;have⟨o,f,i⟩:=m b.1 As log (.inl rfl) (λ _ h=>(A h).2) b1 ay az;have⟨br,bd,be⟩:=m b.2 Bs (-log ·) (.inr rfl) (λ _ h=>(A h).2) b5 b2 b3
 exact⟨⟨o,B f Ac,i⟩,⟨br,B bd Ac,be⟩⟩
lemma Jr (av ay c d:R)(c9:0<=av)(ca:0<=ay)(c0:0<c):∃ bw:Nat,∀{n:Nat} {r ak:F R} {f a1 a2:R->R},bw<=n->#r<=n->c*n<=(#r:R)+d->(#(r-r):R)<=av*n->(#(r.image f-r.image f):R)<=ay*n-> #ak<=3->(∀ x,x∉ak->Bv f (a1 x) x)->(∀ x,x∉ak->Bv a1 (a2 x) x)->(∀ x,x∉ak->ContinuousAt a2 x)->(∀ x,x∉ak->a1 x≠0)->(∀ x,x∉ak->a2 x≠0)->False:=by
 have br:∀ k:Nat,16<=k->k^4<=2^k:=λ k bq=>by
  induction k,bq using Nat.le_induction with
  | base=>norm_num
  | succ k bq b8=>have:16*k^2<=k^3:=(by nlinarith);exact B (by nlinarith:(k+1)^4<=2*k^4) (B (Gn 2 b8) (pow_succ' 2 k).symm.le)
 set b9:R:=(10^7:R)*512*av^3*ay^3+1;set a0:R:=(c/2)^7;set m:=max 16 (Ab (8*b9/a0)+1);have bt:8*b9<a0*m:=Jh (show 0<a0 by positivity) (le_max_right 16 _);refine⟨max (2^m) (Ab ((2*max d 0+72)/c)),λ{n r ak f a1 a2} bu bj c6 bh bm bf aa a9 ae b4 af=>?_⟩
 have aq:=B Bn bu;have p:=B (Nat.pow_pos (by omega:0<2)) aq;have bk:=De c0 (B Bz bu);have bg:(c/2)*n<=#r:=by linarith[le_max_left d 0]
 have bz:36<=#r:=by exact_mod_cast (by linarith[le_max_right d 0]:(36:R)<=#r)
 have aj:∀ ba:F R,∃ q:Set R,Convex R q/\(∀ x∈q,x∉ba)/\#r+1<=2^#ba*(#(r.filter (·∈q))+1):=λ ba=>by
  induction ba using Finset.induction_on with
  | empty=>exact⟨Set.univ,convex_univ,by simp,by simp⟩
  | @insert s ba a5 b8=>
   have⟨q,o,j,v⟩:=b8;set bb:=q∩Set.Iio s;set bc:=q∩Set.Ioi s;set aw:=r.filter (·∈bb);set ax:=r.filter (·∈bc);have b6:(r.filter (·∈q)).erase s⊆aw∪ax:=λ x i=>by
    have⟨au,as⟩:=A (K i);rcases Da (I i) with h|h
    exact Ai (H au ⟨as,h⟩);exact Ay (H au ⟨as,h⟩)
   have:=B (N b6) Ar;have:=Aq (r.filter (·∈q)) s;rw[Hv a5,pow_succ];have ar:∀{k:Nat},#(r.filter (·∈q))+1<=2*(k+1)->#r+1<=2^#ba*2*(k+1):=λ h=>
    B (B v (Gn _ h)) (Nat.mul_assoc _ _ _).symm.le
   rcases le_total #aw #ax with h|h
   . exact⟨bc,o.inter (convex_Ioi s),λ x i b5=>by rcases Aj.mp b5 with rfl|b1;exact(Set.mem_Ioi.mp i.2).ne' rfl;exact j x i.1 b1,by convert ar (k:=#ax) (by omega)⟩
   . exact⟨bb,o.inter (convex_Iio s),λ x i b5=>by rcases Aj.mp b5 with rfl|b1;exact(Set.mem_Iio.mp i.2).ne rfl;exact j x i.1 b1,by convert ar (k:=#aw) (by omega)⟩
 have⟨q,o,j,v⟩:=aj ak;set w:=r.filter (·∈q);have:=B v (Hj _ (B (Nat.pow_le_pow_right (by omega) bf) (by norm_num:2^3<=8)));have be:4<=#w:=by omega
 have b2:(#r:R)<=10*#w:=by exact_mod_cast (by omega:#r<=10*#w)
 have t:(w:Set R)⊆q:=λ _ i=>(A (s:=r) (E i)).2;have b0:q.Nonempty:=let ⟨x,i⟩:=Df.mp (by omega:0<#w);⟨x,t (Ad i)⟩
 have ap:∀ g ad:R->R,(∀ x∈q,Bv g (ad x) x)->ContinuousOn ad q->(∀ x∈q,ad x≠0)->StrictMonoOn g q\/StrictAntiOn g q:=λ g ad az bd a7=>by
  have c:ContinuousOn g q:=λ x i=>Gw (az x i).continuousAt;have⟨c4,ac⟩:=b0;rcases Da (a7 c4 ac) with h|h
  . exact .inr (strictAntiOn_of_deriv_neg o c λ x i=>by rw[(az x (Bh i)).deriv];by_contra bx;have⟨z,b7,e⟩:=o.isPreconnected.intermediate_value ac (Bh i) bd ⟨h.le,(Xn (not_lt.mp bx) (a7 x (Bh i)).symm).le⟩;exact a7 z b7 e)
  . exact .inl (strictMonoOn_of_deriv_pos o c λ x i=>by rw[(az x (Bh i)).deriv];by_contra c3;have⟨z,b7,e⟩:=o.isPreconnected.intermediate_value (Bh i) ac bd ⟨(Xn (not_lt.mp c3) (a7 x (Bh i))).le,h.le⟩;exact a7 z b7 e)
 have bn:=(ap f a1 (λ x i=>aa x (j x i)) (λ x i=>Gw (a9 x (j x i)).continuousAt) (λ x i=>b4 x (j x i))).imp (·.mono t) (·.mono t);have b3:=ap a1 a2 (λ x i=>a9 x (j x i)) (λ x i=>Gw (ae x (j x i))) (λ x i=>af x (j x i))
 have am:∀ a b h:R,0<h->a<b->a∈w->b∈w->b+h∈w->Set.Icc a b⊆q/\(∀ x∈Set.Icc a b,x+h∈q)/\∀ x∈Set.Icc a b,Bv ((f∘(·+h))-f) (a1 (x+h)-a1 x) x:=λ a b h ag l a6 a8 a4=>
  let a5:Set.Icc a b⊆q:=λ _ i=>o.ordConnected.out (t (Ad a6)) (t (Ad a8)) i;let y:∀ x∈Set.Icc a b,x+h∈q:=λ _ i=>o.ordConnected.out (t (Ad a6)) (t (Ad a4)) ⟨by linarith[i.1],by linarith[i.2]⟩
  ⟨a5,y,λ x i=>(Gu (HasDerivAt.comp x (aa (x+h) (j _ (y x i))) ((Gx x).add_const h)) (by simp)).sub (aa x (j _ (a5 i)))⟩
 have bp:=ka w be f bn (b3.imp (λ c1 a b h ag l a6 _ a8 a4=>let ⟨a5,y,ab⟩:=am a b h ag l a6 a8 a4;strictMonoOn_of_deriv_pos (convex_Icc a b) (λ x i=>Gw (ab x i).continuousAt) (λ x i=>by rw[(ab x (Bh i)).deriv];linarith[c1 (a5 (Bh i)) (y x (Bh i)) (by linarith)]) ⟨Aw,l.le⟩ ⟨l.le,Aw⟩ l) (λ bk a b h ag l a6 _ a8 a4=>let ⟨a5,y,ab⟩:=am a b h ag l a6 a8 a4;strictAntiOn_of_deriv_neg (convex_Icc a b) (λ x i=>Gw (ab x i).continuousAt) (λ x i=>by rw[(ab x (Bh i)).deriv];linarith[bk (a5 (Bh i)) (y x (Bh i)) (by linarith)]) ⟨Aw,l.le⟩ ⟨l.le,Aw⟩ l))
 have a3:w⊆r:=Ac;have c2:=V (Ii (Nat.log_mono_right (b:=2) (B (N a3) bj)) 1);have c5:=B (V (N (Jg a3 a3))) bh;have c8:=B (V (N (Jg (Ix a3) (Ix a3)))) bm;have bv:a0*(n:R)^7<=(10^7:R)*(512*((Nat.log 2 n+1:Nat):R)^3*(av*n)^3*(ay*n)^3):=by
  rw[show a0*(n:R)^7=((c/2)*n)^7 by dsimp[a0];ring]
  exact((pow_le_pow_left₀ (by positivity) (bg.trans b2) 7).trans_eq (mul_pow 10 _ 7)).trans (Bq (bp.trans (by gcongr)) (by positivity))
 set k:=Nat.log 2 n;set u:R:=((k+1:Nat):R)^3;have an:=(Nat.le_log_iff_pow_le (by omega) p.ne').mpr aq;have ah:u*m<=8*n:=by dsimp[u];exact_mod_cast (B (If (Nat.pow_le_pow_left (by omega:k+1<=2*k) 3) an) (by rw[show(2*k)^3*k=8*k^4 by ring];exact Gn 8 (B (br k (B Bn an)) (Nat.pow_log_le_self 2 p.ne'))):(k+1)^3*m<=8*n)
 have bs:b9*u<a0*n:=by nlinarith only[bt,ah,show(0:R)<b9 by positivity,show(0:R)< m by positivity,Br p]
 linarith only[bv,Iz bs (Je (Br p) 6),show(0:R)<=u*(n:R)^6 by positivity,show a0*n*(n:R)^6=a0*(n:R)^7 by ring,show(10^7:R)*(512*u*(av*n)^3*(ay*n)^3)=((10^7:R)*512*av^3*ay^3)*(u*(n:R)^6) by ring,show b9*u*(n:R)^6=((10^7:R)*512*av^3*ay^3+1)*(u*(n:R)^6) by dsimp[b9];ring]
lemma Ki{ad a1:Nat}(c3:0<ad)(be:0<a1){bb ae c:R}(c4:0<=bb)(bf:0<=ae)(cf:0<c):∃ bc:Nat,∀{l d g q r:C},d≠g->q≠r->inc d l->inc g l->inc q l->inc r l-> ∀{n:Nat} {b4 ac:F C},bc<=n->(∀ x∈b4,inc x l)->#(b4∩ac)<=n->Az n ad bb d g b4->Az n a1 ae q r ac->c*n<=#(b4∩ac)->({d,g}:F C)={q,r}:=by
 have a9:(0:R)<2*(ad*a1:Nat):=by exact_mod_cast (by have:=Ig c3 be;omega:0<2*(ad*a1))
 have⟨bc,c5⟩:=Jr bb ae (c/(2*(ad*a1:Nat))) 2 c4 bf (Dv cf a9);refine⟨max bc 1,λ{l d g q r} a2 ap a4 a5 as au {n b4 ac} ck b5 c2 ⟨cy,c8,af,c9⟩ ⟨cs,bg,aa,bh⟩ b8=>?_⟩
 by_contra b2;have⟨cq,ba⟩:=Im (B (Ga cf (Br (by have:=B (Bz) ck;omega))) b8);have⟨ct,c7,_⟩:=af cq (An ba).1;have⟨bw,bj,_⟩:=aa cq (An ba).2;have⟨b3,b9,cj⟩:=Di (cy×ˢcs) (λ p=>#(b4∩ac∩(p.1∩p.2))) ⟨(ct,bw),Ak c7 bj⟩;set bx:=b4∩ac∩(b3.1∩b3.2);set ah:=bx\({d,g,q,r}:F C)
 have cb:#(b4∩ac)<=(ad*a1)*#bx:=B (Dc (λ x j=>by have⟨cz,cv,cn⟩:=af x (An j).1;have⟨cu,ca,bt⟩:=aa x (An j).2;exact Bp (cz,cu) (Ak cv ca) (Jb j (Jb cn bt))) cj) (Hj _ (by rw[Du];exact If c8 bg))
 set ak:=ah.filter (0<G d g ·);set aj:=ah.filter (G d g ·<0);have a3:#bx<=#ak+#aj+4:=by
  have:=(card_insert_le d _).trans (Nat.succ_le_succ (Ir (x:=g) (y:=q) (z:=r)));have:=It bx {d,g,q,r};have:=B (N (λ x j=>by have⟨cp,ax⟩:=T j;simp[not_or]at ax;rcases Da (Bu a2 a4 a5 (b5 x (An (An cp).1).1) ax.1 ax.2.1) with h|h;exact Ay (H j h);exact Ai (H j h):ah⊆ak∪aj)) Ar
  dsimp[ah]at*;omega
 have⟨u,t,m,k,b1,cm,bq⟩:=Jx a2 ap a4 a5 as au;have br:=cm b2;have av:∀(s:R),(s=1\/s=-1)->∀ Xs⊆ah,(∀ x∈Xs,0<s*G d g x)->(c/(2*(ad*a1:Nat)))*n<=(#Xs:R)+2->False:=λ s bs Xs a0 a3 cw=>by
  have v:s≠0:=by rcases bs with rfl|rfl<;>norm_num
  have aw:s^2=1:=by rcases bs with rfl|rfl<;>norm_num
  have ab:∀ x∈Xs,inc x l/\x≠d/\x≠g/\x≠q/\x≠r:=λ x j=>by
   have h:=T (a0 j);simp only[Aj,Ag,not_or]at h;exact⟨b5 _ (An (An h.1).1).1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  set w:=s*u;set o:=s*m;let f y:=log (w*exp y+t)-log (o*exp y+k);let b0 y:=s*(u*k-m*t)*exp y/((w*exp y+t)*(o*exp y+k));let am y:=s*(u*k-m*t)*exp y*(t*k-u*m*exp (2*y))/((w*exp y+t)^2*(o*exp y+k)^2);set a8:F R:={log (-t/w),log (-k/o),log ((t*k)/(u*m))/2};have b6:∀ a b:R,(a=0->b=0->False)->∀ y,y≠log (-b/a)->a*exp y+b≠0:=λ a b ce y i an=>
   have ar:a≠0:=λ h=>ce h (by rw[h,Hr,XF]at an;exact an)
   i (by rw[<-(by rw[Dh ar];linarith:exp y=-b/a),Real.log_exp])
  have a6 y (i:y∉a8):=b6 w t (λ ar bk=>b1 (by rw[Hm (Ge.mp ar) v,bk];ring)) y λ h=>i (by simp[a8,h]);have a7 y (i:y∉a8):=b6 o k (λ ar bk=>b1 (by rw[Hm (Ge.mp ar) v,bk];ring)) y λ h=>i (by simp[a8,h])
  have c6:∀ y,y∉a8->t*k-u*m*exp (2*y)≠0:=λ y i an=>i<|by
   have bd:u*m≠0:=λ h=>br ⟨h,by rw[h,Hr,sub_zero]at an;exact an⟩
   simp[a8,<-(by rw[Dh bd];linarith:exp (2*y)=(t*k)/(u*m))]
  have ch:∀ y,y∉a8->Bv f (b0 y) y:=λ y i=>
   Gu (((Dg w t (Hc y)).log (a6 y i)).sub ((Dg o k (Hc y)).log (a7 y i))) (by dsimp[b0];rw[div_sub_div _ _ (a6 y i) (a7 y i)];congr 1;dsimp[w,o];ring)
  have bn:∀ y,y∉a8->Bv b0 (am y) y:=λ y i=>
   Gu (((Hc y).const_mul _).div ((Dg w t (Hc y)).mul (Dg o k (Hc y))) (Gm (a6 y i) (a7 y i))) (by
    dsimp[am];rw[show exp (2*y)=exp y*exp y by rw[two_mul,Real.exp_add],mul_pow];congr 1
    have c1:w*o=u*m:=by dsimp[w,o];linear_combination u*m*aw
    linear_combination-(s*(u*k-m*t)*exp y^3)*c1)
  set cr:=Xs.image λ x=>log (G d g x)
  have b7:#cr=#Xs:=Gj λ bu bz bv c0 e=>by
   have ay:=ab bu (E bz);have az:=ab bv (E c0);have cx:log (s*G d g bu)=log (s*G d g bv):=by rw[log_mul v (Bu a2 a4 a5 ay.1 ay.2.1 ay.2.2.1),log_mul v (Bu a2 a4 a5 az.1 az.2.1 az.2.2.1)];linarith
   exact Gh a2 a4 a5 ay.1 az.1 ay.2.2.1 az.2.2.1 (Iy v (Ie (a3 bu (E bz)) (a3 bv (E c0)) cx))
  have cc:=B (V (Is (λ _ j=>(An (An (T (a0 j)).1).2).1) (G d g) λ x j=>let p:=ab x j;Bu a2 a4 a5 p.1 p.2.1 p.2.2.1)) (c9 b3.1 (X b9).1)
  have cd:cr.image f=Xs.image λ x=>log (G q r x):=by
   rw[image_image];refine image_congr λ x j=>?_
   have p:=ab x j;have bp:=bq x p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2;have bm:exp (log (G d g x))=s*G d g x:=by rw[show log (G d g x)=log (s*G d g x) by rw[log_mul v (Bu a2 a4 a5 p.1 p.2.1 p.2.2.1)];rcases bs with rfl|rfl<;>simp,Real.exp_log (a3 x j)]
   dsimp[f];rw[bm,show w*(s*G d g x)=u*G d g x by dsimp[w];linear_combination u*G d g x*aw,show o*(s*G d g x)=m*G d g x by dsimp[o];linear_combination m*G d g x*aw,<-log_div bp.1 bp.2.1,<-bp.2.2]
  have cg:(#(cr.image f-cr.image f):R)<=ae*n:=by rw[cd];exact B (V (Is (λ _ j=>(An (An (T (a0 j)).1).2).2) (G q r) λ x j=>let p:=ab x j;Bu ap as au p.1 p.2.2.2.1 p.2.2.2.2)) (bh b3.2 (X b9).2)
  exact c5 (B Bn ck) (by rw[b7];exact B (N (B a0 (B Gp Ic))) c2) (by rwa[b7]) cc cg Ir ch bn (λ y i=>by have:=Gm (Ik 2 (a6 y i)) (Ik 2 (a7 y i));fun_prop (disch:=assumption)) (λ y i=>by simp[b0,v,b1,a6 y i,a7 y i,(Real.exp_pos y).ne']) (λ y i=>by simp[am,v,b1,a6 y i,a7 y i,c6 y i,(Real.exp_pos y).ne'])
 have aq:=B b8 (Dk cb);have ag:(#bx:R)<=#ak+#aj+4:=by exact_mod_cast a3
 rcases le_total #ak #aj with h|h
 . exact av (-1) (.inr rfl) aj Ac (λ x j=>by linarith[(A j).2]) (by rw[Bg,Bw a9];nlinarith only[aq,ag,V h,a9])
 . exact av 1 (.inl rfl) ak Ac (λ x j=>by simpa using(A j).2) (by rw[Bg,Bw a9];nlinarith only[aq,ag,V h,a9])
lemma Iu{b c:C}(a:b≠c){p q j:C}(d:inc p b)(f:p≠join b c a)(g:inc q c)(i:inc j (S p q)):∃ l:C,inc p l/\inc q l/\inc j l:=
 let h:p≠q:=λ e=>f (Z a d (e▸g) (Q a) (M a));⟨S p q,Av h,Bc h,i⟩
lemma Kj{f g:C}(a:f≠g){c d i m:C}(j:inc c f)(o:inc i f)(l:inc d g)(p:inc m g) (k:c≠join f g a) (t:d≠join f g a) (s:i≠join f g a) (e:S c d=S i m):c=i/\d=m:=by
 have b:c≠d:=λ h=>k (Z a j (h▸l) (Q a) (M a));have n:i≠m:=λ h=>s (Z a o (h▸p) (Q a) (M a));have u:join c d b=join i m n:=by simpa[S,k9,b,n]using e
 have q:join c d b≠f:=λ h=>t (Z a (h▸Dx b) l (Q a) (M a));have r:join c d b≠g:=λ h=>k (Z a j (h▸Dw b) (Q a) (M a));exact⟨Z q (Dw b) j (u▸Dw n) o,Z r (Dx b) l (u▸Dx n) p⟩
lemma Jj{o af q r:F C}{v w:C}(d:v≠w)(a2:∀ p∈o,∃ l∈af,inc p l) (g:q⊆(P o v).erase (join v w d)) (n:r⊆(P o w).erase (join v w d)):#((q×ˢr).filter λ c=>S c.1 c.2∈U o)<=#(U o)/\q×ˢr⊆((q×ˢr).filter λ c=>S c.1 c.2∈U o)∪((af.erase v).erase w).biUnion λ a3=>(q×ˢr).filter λ c=>∃ a1∈P o a3,inc a1 (S c.1 c.2):=by
 constructor
 . refine Dd (λ c=>S c.1 c.2) (λ _ h=>Ad (A (E h)).2) λ a a9 b aa e=>?_
   have a0:=X (D (E a9));have a4:=X (D (E aa));have h:=Kj d (A (K (g a0.1))).2 (A (K (g a4.1))).2 (A (K (n a0.2))).2 (A (K (n a4.2))).2 (I (g a0.1)) (I (n a0.2)) (I (g a4.1)) e;exact Qe h.1 h.2
 . intro c t;by_cases a6:S c.1 c.2∈U o;. exact Ai (H t a6)
   refine Ay ?_;have⟨ad,ae⟩:=X t;have m:=g ad;have s:=n ae;have a7:=D (K m);have y:=(A (K m)).2;have a8:=D (K s);have z:=(A (K s)).2;have f:c.1≠c.2:=λ h=>I m (Z d y (h▸z) (Q d) (M d));set j:=S c.1 c.2;have ab:2<=#(P o j):=(Gv f)▸N λ x ac=>by rcases Aj.mp ac with rfl|h;exact H a7 (Av f);exact H (Ag.mp h▸a8) (Ag.mp h▸Bc f)
   have:#(P o j)≠2:=λ h=>a6 (Dz.mpr h);have⟨a1,i,u⟩:=Iv (by rw[Gv f];omega:#({c.1,c.2}:F C)<#(P o j));simp only[Aj,Ag,not_or]at u;have⟨a3,a5,k⟩:=a2 a1 (D i);exact Bp a3 (Bf (λ h=>I m (Z d y (Au u.2 (A i).2 (Bc f) (h▸k) z▸Av f) (Q d) (M d))) (Bf (λ h=>I s (Z d (Au u.1 (A i).2 (Av f) (h▸k) y▸Bc f) z (Q d) (M d))) a5)) (H t ⟨a1,H (D i) k,(A i).2⟩)
lemma Jv{i j k:C}(a:i≠j)(g:j≠k)(f:k≠i)(a1:¬inc (join i j a) k) {n:Nat} {r s a3:F C} (ah:#r<=n) (aj:#s<=n) (ak:#a3<=n) (c:∀ x∈r,inc x i/\x≠join i j a/\x≠join k i f) (b:∀ x∈s,inc x j/\x≠join i j a/\x≠join j k g) (aw:∀ x∈a3,inc x k) (b0:F (C×C)) (ag:b0⊆r×ˢs) (am:∀ p∈b0,∃ w∈a3,∃ l,inc p.1 l/\inc p.2 l/\inc w l) {d:R} (bb:0<d) (ar:d*(n:R)^2<=#b0):
  let a0:=join i j a;let af:=join j k g;let a5:=join k i f;(∃ X1'⊆r,(d/16)*n<=#X1'/\(#(Ae (X1'.image (G a0 a5))):R)<=(2^20/d^5)*n)/\
  (∃ X2'⊆s,(d/16)*n<=#X2'/\(#(Ae (X2'.image (G a0 af))):R)<=(2^20/d^5)*n):=by
 set a0:=join i j a;set af:=join j k g;set a5:=join k i f;have a7:a0≠a5:=λ h=>a1 (h▸Q f);have a6:a0≠af:=λ h=>a1 (h▸M g);set be:=r.image (G a0 a5);set bf:=s.image (G a0 af);set Gr:=b0.image (Prod.map (G a0 a5) (G a0 af));have a8:Bd (G a0 a5) (r:Set C):=λ x e y a2 h=>Gh a7 (Q a) (M f) (c x (E e)).1 (c y (E a2)).1 (c x (E e)).2.2 (c y (E a2)).2.2 h;have a9:Bd (G a0 af) (s:Set C):=λ x e y a2 h=>Gh a6 (M a) (Q g) (b x (E e)).1 (b y (E a2)).1 (b x (E e)).2.2 (b y (E a2)).2.2 h
 have as:∀ u∈be,u≠0:=λ u an=>by rcases W an with⟨x,e,rfl⟩;exact Bu a7 (Q a) (M f) (c x e).1 (c x e).2.1 (c x e).2.2
 have au:∀ v∈bf,v≠0:=λ v bc=>by rcases W bc with⟨x,e,rfl⟩;exact Bu a6 (M a) (Q g) (b x e).1 (b x e).2.1 (b x e).2.2
 have b9:(#(Gr.image λ p=>p.1/p.2):R)<=n:=by
  refine V (B (B (N (t:=a3.image λ w=>-G af a5 w) ?_) Bk) ak)
  intro z bd;rcases W bd with⟨_,az,rfl⟩;rcases W az with⟨p,ay,rfl⟩;have⟨o,m⟩:=X (ag ay);have⟨w,ad,l,aa,ab,ac⟩:=am p ay;have ap:w≠a5:=λ h=>(b p.2 m).2.1 (Z a (Au (c p.1 o).2.2 aa (h▸ac) (c p.1 o).1 (M f)▸ab) (b p.2 m).1 (Q a) (M a))
  dsimp;rw[Jw a g f a1 (c p.1 o).1 (b p.2 m).1 (aw w ad) (c p.1 o).2.2 (b p.2 m).2.1 (b p.2 m).2.2 ap ⟨l,aa,ab,ac⟩];exact Bm ad
 have ae:∀{b2:F C} {q a4:C} (ax:Bd (G q a4) (b2:Set C)) {b1:F R},b1⊆b2.image (G q a4)->(d/16)*n<=#b1->(#(Ae b1):R)<=(2^20/d^5)*n-> ∃ aq⊆b2,(d/16)*n<=#aq/\(#(Ae (aq.image (G q a4))):R)<=(2^20/d^5)*n:=λ{b2 q a4} ax {b1} ba bg av=>
  ⟨_,Ac,by rwa[Iw ax ba],B (V (N (Kr λ u an=>by rcases W an with⟨x,e,rfl⟩;exact(A e).2))) av⟩
 obtain⟨⟨bh,b3,b4,b5⟩,⟨bj,b6,b7,b8⟩⟩:=Ke be bf Gr (Hk ag) as au n (B Bk ah) (B Bk aj) d bb (by simpa[Gr,Ij ag a8 a9]using ar) b9;exact⟨ae a8 b3 b4 b5,ae a9 b6 b7 b8⟩
lemma Jm{f g j:C}(e:f≠g)(t:g≠j)(u:j≠f)(ad:¬inc (join f g e) j) {n:Nat} {k l a1:F C} (a4:#k<=n) (a5:#l<=n) (a6:#a1<=n) (q:∀ x∈k,inc x f/\x≠join f g e) (v:∀ x∈l,inc x g/\x≠join f g e) (ab:∀ x∈a1,inc x j) {y:F (C×C)} (a2:y⊆k×ˢl) (aj:∀ p∈y,∃ a7∈a1,inc a7 (S p.1 p.2)) {d:R} (aw:0<d) (as:d*(n:R)^2<=#y) (ah:4<=d*n):
  let ar:=join f g e;let a9:=join g j t;let a8:=join j f u;(∃ z⊆k.erase a8,(d/32)*n<=#z/\Az n 1 (2^20/(d/2)^5) ar a8 z)/\
  (∃ a0⊆l.erase a9,(d/32)*n<=#a0/\Az n 1 (2^20/(d/2)^5) ar a9 a0):=by
 set a9:=join g j t;set a8:=join j f u;set i:=y.filter λ o=>o.1≠a8/\o.2≠a9
 have ac:#y<=#i+#k+#l:=by
  have af:=B (N (λ o ae=>by
   have⟨a,b⟩:=T ae;have⟨r,w⟩:=X (a2 a);by_cases aa:o.1=a8
   exact Ai (Ak (Ag.mpr aa) w);exact Ay (Ak r (Ag.mpr (by by_contra h;exact b (H a ⟨aa,h⟩)))):y\i⊆({a8}:F C)×ˢl∪k×ˢ({a9}:F C))) Ar
  simp at af;have:=It y i;omega
 have a3:(d/2)*(n:R)^2<=#i:=by
  have:(#y:R)<=#i+2*n:=by exact_mod_cast B ac (by omega:#i+#k+#l<=#i+2*n)
  nlinarith[Ax ah (J (n:=n))]
 obtain⟨⟨z,ap,au,am⟩,⟨a0,aq,av,an⟩⟩:=Jv e t u ad (B Aa a4) (B Aa a5) a6 (λ _ m=>⟨(q _ (K m)).1,(q _ (K m)).2,I m⟩) (λ _ m=>⟨(v _ (K m)).1,(v _ (K m)).2,I m⟩) ab i (λ o h=>by rcases A (s:=y) h with⟨a,b,c⟩;have⟨r,w⟩:=X (a2 a);exact Ak (Bf b r) (Bf c w)) (λ o h=>by have a:=(A (s:=y) h).1;have⟨a7,ag,ak⟩:=aj o a;have⟨r,w⟩:=X (a2 a);exact⟨a7,ag,Iu e (q _ r).1 (q _ r).2 (v _ w).1 ak⟩) (by positivity) a3
 exact⟨⟨z,ap,by linarith,Hb am⟩,⟨a0,aq,by linarith,Hb an⟩⟩
lemma Kk{f v:F C}{m:Nat}{e:R}(b3:2<=m)(b2:0<e)(af:#v=m)(ah:q5 v) (a8:∀ p∈f,∃ l∈v,inc p l) (u:∀ l∈v,e*#f<=#(P f l)) (b0:(8:R)<=e*#f) (b1:32*(m:R)<=e^2*#f):(e^2/8)*(#f:R)^2<=#(U f)\/ ∃ b∈v,∃ c∈v,b≠c/\(∃ n⊆P f b,(e^2/(256*m))*#f<=#n/\Bj #f 1 (2^20/(e^2/(16*m))^5) b n)/\(∃ o⊆P f c,(e^2/(256*m))*#f<=#o/\Bj #f 1 (2^20/(e^2/(16*m))^5) c o):=by
 by_cases y:(e^2/8)*(#f:R)^2<=#(U f);. exact .inl y
 right;push Not at y;have:=kH ah;have⟨a5,ad⟩:=Df.mp (by omega:0<#(qK v));have:=Dz.mp ad;have⟨b,q,c,r,a⟩:=one_lt_card.mp (by omega:1<#(qJ v a5));have a3:=D q;have a4:=D r;have i:=Gz a (A q).2 (A r).2
 have ak:∀ l∈v,l≠b->l≠c->¬inc a5 l:=λ l au ar as ac=>by
  have:=N (λ x am=>by simp only[Aj,Ag]at am;rcases am with rfl|rfl|rfl;exact q;exact r;exact H au (Dj.mpr ac):({b,c,l}:F C)⊆qJ v a5)
  rw[Hv (by simp[a,ar.symm]),Gv as.symm]at this;omega
 set n:=(P f b).erase a5;set o:=(P f c).erase a5;have a6:(e/2)*#f<=#n:=by linarith[Gf (Aq (P f b) a5),u b a3]
 have a7:(e/2)*#f<=#o:=by linarith[Gf (Aq (P f c) a5),u c a4]
 set Lr:=(v.erase b).erase c;let g (d:C):=(n×ˢo).filter λ an=>∃ ax∈P f d,inc ax (S an.1 an.2);obtain⟨w,z⟩:=Jj a a8 (by rw[<-i]) (by rw[<-i])
 have a9:(e^2/8)*(#f:R)^2<=∑ d∈Lr,(#(g d):R):=by
  have b4:(#n:R)*#o<=#(U f)+∑ d∈Lr,(#(g d):R):=by exact_mod_cast (by have:=B (N z) (B Ar (Nat.add_le_add w Gt));rwa[Du]at this:#n*#o<=#(U f)+∑ d∈Lr,#(g d))
  nlinarith[Hh a6 a7 (by positivity) J]
 have aj:Lr.Nonempty:=by by_contra h;rw[Jd]at h;rw[h,sum_empty]at a9;have:(0:R)<#f:=(by nlinarith);linarith[show(0:R)<e^2/8*(#f:R)^2 by positivity]
 have⟨d,s,a0⟩:=Di Lr (λ l=>(#(g l):R)) aj;have ag:=K (K s);have k:=I s;have j:=I (K s);have az:=Br (by omega:0< m)
 have ae:(e^2/(8*m))*(#f:R)^2<=#(g d):=by have ay:∑ l∈Lr,(#(g l):R)<=m*#(g d):=B (Dq a0) (by rw[Hq,Hi];exact Ax (V (B Aa (B Aa af.le))) J);rw[Bg,Bw (by positivity)];linarith
 have t:¬inc (join b c a) d:=i▸ak d ag j k;obtain⟨⟨ap,av,aa,a1⟩,⟨aq,aw,ab,a2⟩⟩:=Jm a k.symm j t (B Aa Af) (B Aa Af) Af (λ _ h=>⟨(A (K h)).2,i▸I h⟩) (λ _ h=>⟨(A (K h)).2,i▸I h⟩) (λ _ h=>(A h).2) Ac (λ _ h=>(A h).2) (by positivity) ae (by rw[Bg,le_div_iff₀ (by positivity)];linarith);rw[show e^2/(8*(m:R))/32=e^2/(256*m) by ring]at aa ab
 rw[show e^2/(8*(m:R))/2=e^2/(16*m) by ring]at a1 a2
 exact⟨b,a3,c,a4,a,⟨ap,B av (B Bb Bb),aa,join b c a,join d b j,λ h=>t (h▸Q j),Q a,M j,a1⟩,⟨aq,B aw (B Bb Bb),ab,join b c a,join c d k.symm,λ h=>t (h▸M k.symm),M a,Q k.symm,a2⟩⟩
lemma Kf{b7:Nat}(ec:0<b7){bs d:R}(d5:0<=bs)(dn:0<d):∃ ca:Nat,∀{a9 ak b6:C} (o:a9≠ak),ak≠b6->b6≠a9->inc (join a9 ak o) b6-> ∀{am an:C},am≠an->inc am a9->inc an a9->∀{n:Nat} {a4 b5 ba:F C},ca<=n->#a4<=n->#b5<=n->#ba<=n->(∀ x∈a4,inc x a9/\x≠join a9 ak o)->(∀ x∈b5,inc x ak/\x≠join a9 ak o)->(∀ x∈ba,inc x b6)->Az n b7 bs am an a4->∀{cx:F (C×C)},cx⊆a4×ˢb5->(∀ p∈cx,∃ as∈ba,∃ l,inc p.1 l/\inc p.2 l/\inc as l)->d*(n:R)^2<=#cx->False:=by
 have be:(0:R)<4*b7:=by exact_mod_cast (by omega:0<4*b7)
 have⟨ca,d7⟩:=Jr (1024/d^5) bs (d/(4*b7)) 2 (by positivity) d5 (Dv dn be);refine⟨max ca 1,λ{a9 ak b6} o d2 d3 a0 {am an} bn c6 c7 {n a4 b5 ba} ds bh ch cj k w dd ⟨ee,da,ax,db⟩ {cx} cc cm d6=>?_⟩
 set ae:=join a9 ak o;have m:=Q o;have q:=M o;have bm:∀ l:C,inc ae l->∃ p:C,inc p l/\p≠ae:=λ l h=>
  let n:l≠ae:=λ e=>Hn ae (Hz.mp (e▸h))
  ⟨join l ae n,Q n,λ e=>Hn ae (Hz.mp (by have h:=M n;rwa[e]at h))⟩
 have⟨aa,v,a6⟩:=bm a9 m;have⟨ac,a7,ah⟩:=bm ak q;have⟨ad,av,aj⟩:=bm b6 a0;have bk:dot3 aa.rep (q8 ac.rep ae.rep)≠0:=λ ab=>a6 (Z o v (by rw[Gz ah a7 q];dsimp[join];rwa[<-Bi aa,Dy]) m q)
 have⟨bb,au,bc,aw⟩:∃ bb au bc:R,ad.rep=bb•ae.rep+au•aa.rep+bc•ac.rep:=by
  set cw:=dot3 aa.rep (q8 ac.rep ae.rep);refine⟨dot3 ad.rep (q8 aa.rep ac.rep)/cw,dot3 ad.rep (q8 ac.rep ae.rep)/cw,dot3 ad.rep (q8 ae.rep aa.rep)/cw,?_⟩;have dr:cw•ad.rep=dot3 ad.rep (q8 aa.rep ac.rep)•ae.rep+dot3 ad.rep (q8 ac.rep ae.rep)•aa.rep+dot3 ad.rep (q8 ae.rep aa.rep)•ac.rep:=by ext i;fin_cases i<;>dsimp[cw]<;>simp[dot3,q8]<;>ring
  ext i;have e9:=Dt dr i;simp only[Qh,Pi.add_apply,Xl]at e9 ⊢;rw[Bg,Bg,Bg,<-add_div,<-add_div,Dh bk];linarith
 have bz:au≠0:=λ ab=>d2 (Au aj av a0 (by dsimp[inc]at q a7 ⊢;rw[aw,ab,Db,XE,ww,Gk,Gk,q,a7];ring) q).symm;have dm:bc≠0:=λ ab=>d3 (Au aj av a0 (by dsimp[inc]at m v ⊢;rw[aw,ab,Db,XE,ww,Gk,Gk,m,v];ring) m);set c9:=bc/au;have bv:=Gy dm bz;let ar:=G aa ae;let br:=λ x=>c9*G ac ae x;have bp:Bd ar (a4:Set C):=λ x g y bq h=>Gh a6 v m (k x (E g)).1 (k y (E bq)).1 (k x (E g)).2 (k y (E bq)).2 h
 have dv:Bd br (b5:Set C):=λ x g y bq h=>Gh ah a7 q (w x (E g)).1 (w y (E bq)).1 (w x (E g)).2 (w y (E bq)).2 (Iy bv h);set ef:=a4.image ar;set eg:=b5.image br;set Guv:=cx.image (Prod.map ar br)
 have cd:(#(Guv.image λ p=>p.1+p.2):R)<=n:=by
  refine V (B (B (N (t:=ba.image λ as=>(bb+G ad ae as)/au) ?_) Bk) cj)
  intro z ea;rcases W ea with⟨_,du,rfl⟩;rcases W du with⟨p,dt,rfl⟩;have⟨az,b0⟩:=X (cc dt);have⟨as,c8,l,c3,c4,c5⟩:=cm p dt;have cr:as≠ae:=λ h=>(w p.2 b0).2 (Z o (Au (k p.1 az).2 c3 (h▸c5) (k p.1 az).1 m▸c4) (w p.2 b0).1 m q);have⟨cz,e3,cs⟩:=Be a6 v m (k p.1 az).1;have⟨d1,e4,ct⟩:=Be ah a7 q (w p.2 b0).1;have⟨cb,e5,cu⟩:=Be aj av a0 (dd as c8);have dg:=(Ah cs).1 (k p.1 az).2;have dh:=(Ah ct).1 (w p.2 b0).2;have dj:=(Ah cu).1 cr;have e8:dot3 p.1.rep (q8 p.2.rep as.rep)=(cz*d1*(cb*bb+e5)-cz*e4*(cb*bc)-e3*d1*(cb*au))*dot3 aa.rep (q8 ac.rep ae.rep):=by rw[cs,ct,cu,aw];simp[dot3,q8];ring
  have:=Hp (Ge.mp (e8.symm.trans (Jk c3 c4 c5))) bk;dsimp;rw[show ar p.1+br p.2=(bb+G ad ae as)/au by dsimp[ar,br,c9];rw[Bt a6 cs,Bt ah ct,Bt aj cu];field_simp[dg,dh,dj,bz];linarith]
  exact Bm c8
 have⟨e0,cg,e7,cf⟩:=jy ef eg Guv (Hk cc) n (B Bk bh) (B Bk ch) d dn (by simpa[Guv,Ij cc bp dv]using d6) cd;set b9:=a4.filter (ar ·∈e0);have ay:(d/4)*n<=#b9:=by rwa[Iw bp cg]
 have ed:=Br (by have:=B (Bz) ds;omega:0<n);have⟨eb,dw⟩:=Im (B (by positivity:(0:R)<d/4*n) ay);have⟨dy,d9,_⟩:=ax eb (D dw);have⟨cy,dc,ce⟩:=Di ee (λ dz=>#(b9∩dz)) ⟨dy,d9⟩;set b8:=b9∩cy;have bu:=B ay (Dk (B (Dc (λ x g=>by have⟨dz,e6,dx⟩:=ax x (D g);exact Bp dz e6 (Jb g dx)) ce) (Hj _ da)))
 have⟨ap,b4,j,r,bf,_,cq⟩:=Jx a6 bn v m c6 c7;let f u:=log (ap*u+b4)-log (j*u+r);let bt u:=(ap*r-j*b4)/((ap*u+b4)*(j*u+r));let bd u:=-(ap*r-j*b4)*(2*ap*j*u+ap*r+j*b4)/((ap*u+b4)^2*(j*u+r)^2);set aq:F R:={-b4/ap,-r/j,-(ap*r+j*b4)/(2*ap*j)};have bw:∀ a b:R,(a=0->b=0->False)->∀ u,u≠-b/a->a*u+b≠0:=λ a b dk u c ab=>
  have bj:a≠0:=λ h=>dk h (by rw[h,Hr,XF]at ab;exact ab)
  c (by rw[Dh bj];linarith)
 have af u (c:u∉aq):=bw ap b4 (λ bj ck=>bf (by rw[bj,ck];ring)) u λ h=>c (by simp[aq,h]);have ag u (c:u∉aq):=bw j r (λ bj ck=>bf (by rw[bj,ck];ring)) u λ h=>c (by simp[aq,h])
 have d8:∀ u,u∉aq->2*ap*j*u+ap*r+j*b4≠0:=λ u c ab=>c<|by
  have d4:2*ap*j≠0:=λ h=>by rw[h,Hr,XF]at ab;rcases Ge.mp (by linarith:ap*j=0) with h|h<;>(rw[h]at ab;exact bf (by rw[h];linarith))
  simp[aq,Dh d4];right;right;linarith
 have dq:∀ u,u∉aq->Bv f (bt u) u:=λ u c=>
  Gu (((Dg ap b4 (Gx u)).log (af u c)).sub ((Dg j r (Gx u)).log (ag u c))) (by dsimp[bt];rw[div_sub_div _ _ (af u c) (ag u c)];congr 1;ring)
 have cn:∀ u,u∉aq->Bv bt (bd u) u:=λ u c=>
  Gu ((hasDerivAt_const u (ap*r-j*b4)).div ((Dg ap b4 (Gx u)).mul (Dg j r (Gx u))) (Gm (af u c) (ag u c))) (by dsimp[bd];rw[mul_pow];congr 1;ring)
 set X0:=b8\({am,an}:F C);set cv:=X0.image ar;have a5:X0⊆a4:=B Gp (B Ic Ac);have bx:=Gj (bp.mono λ _ g=>Ad (a5 (E g)));have de:(#(cv-cv):R)<=(1024/d^5)*n:=B (V (N (Jg (λ u c=>by rcases W c with⟨x,g,rfl⟩;exact(A (s:=a4) (An (T g).1).1).2) (λ u c=>by rcases W c with⟨x,g,rfl⟩;exact(A (s:=a4) (An (T g).1).1).2)))) cf
 have df:cv.image f=X0.image λ x=>log (G am an x):=by
  rw[image_image];refine image_congr λ x g=>?_
  have a8:=(T g).2;simp only[Aj,Ag,not_or]at a8;have cp:=cq x (k x (a5 g)).1 (k x (a5 g)).2 a8.1 a8.2;dsimp[f,ar];rw[<-log_div cp.1 cp.2.1,<-cp.2.2]
 have dp:(#(cv.image f-cv.image f):R)<=bs*n:=by rw[df];exact B (V (Is (λ _ g=>(An (T g).1).2) (G am an) λ x g=>by have a8:=(T g).2;simp only[Aj,Ag,not_or]at a8;exact Bu bn c6 c7 (k x (a5 g)).1 a8.1 a8.2)) (db cy dc)
 have bg:(#b8:R)<=#cv+2:=by have:=It b8 {am,an};have:#({am,an}:F C)<=2:=card_le_two;rw[bx];exact Jy (by dsimp[X0]at*;omega)
 exact d7 (B Bn ds) (by rw[bx];exact B (N a5) bh) (by rw[Bg,Bw be];nlinarith only[bu,bg,be]) de dp Ir dq cn (λ u c=>by have:=Gm (Ik 2 (af u c)) (Ik 2 (ag u c));fun_prop (disch:=assumption)) (λ u c=>by simp[bt,bf,af u c,ag u c]) (λ u c=>by simp[bd,af u c,ag u c,d8 u c];exact λ h=>bf (by linarith))
lemma Kh{n:Nat}{ad ac:C}{a b v:R}(ap:0<a)(ag:0<b){e:F C}(w:#e<=n)(ah:0<n) (p:∀ f⊆e,a*n<=#f->∃ Y'⊆f,b*n<=#Y'/\(#(Ae (Y'.image (G ad ac))):R)<=v*n):∃ j⊆e,Az n (Ab (1/b)+1) v ad ac j/\(#(e\j):R)<a*n:=by
 have am:=Br ah;have aa:∀(k:Nat) (f:F C),#f<=k->f⊆e-> ∃ g:F (F C),(∀ d∈g,d⊆f/\b*n<=#d/\(#(Ae (d.image (G ad ac))):R)<=v*n)/\(g:Set (F C)).PairwiseDisjoint id/\(#(f\g.biUnion id):R)<a*n:=λ k=>by
  induction k with
  | zero=>intro f an _;refine⟨∅,by simp,by simp,?_⟩;rw[QA.mp (by omega:#f=0)];simp;positivity
  | succ k aj=>
   intro f ak t;by_cases a1:(#f:R)<a*n;. exact⟨∅,by simp,by simp,by simpa using a1⟩
   push Not at a1;have⟨Y',m,o,a0⟩:=p f t a1;have:=Xu.mp (B (by positivity:(0:R)<b*n) o);have a9:#(f\Y')<=k:=by have:=Hy f Y';rw[Hd.mpr m]at this;omega
   have⟨g,c,l,s⟩:=aj (f\Y') a9 (B Gp t)
   refine⟨insert Y' g,λ d h=>by rcases Aj.mp h with rfl|a8;exact⟨m,o,a0⟩;have⟨x,y,z⟩:=c d a8;exact⟨B x Gp,y,z⟩,λ ae a5 af a6 u=>by
    rcases Aj.mp (E a5) with rfl|q<;>rcases Aj.mp (E a6) with rfl|r
    exact(u rfl).elim;exact disjoint_left.mpr λ x a3 a4=>(T ((c af r).1 a4)).2 a3
    exact disjoint_left.mpr λ x a3 a4=>(T ((c ae q).1 a3)).2 a4;exact l (Ad q) (Ad r) u,?_⟩
   rwa[show f\(insert Y' g).biUnion id=(f\Y')\g.biUnion id by ext x;simp;tauto]
 have⟨g,c,l,s⟩:=aa #e e Aw Subset.rfl;set j:=g.biUnion id;have i:j⊆e:=λ _ a2=>by have⟨d,h,ab⟩:=Ds a2;exact(c d h).1 ab
 have a7:#g<=Ab (1/b)+1:=by
  have a5:(#g:R)*(b*n)<=∑ d∈g,(#d:R):=by rw[<-Hi,<-Hq];exact Dq λ d h=>(c d h).2.1
  have a6:∑ d∈g,(#d:R)<=n:=by rw[show ∑ d∈g,(#d:R)=#j by rw[card_biUnion l];push_cast;rfl];exact V (B (N i) w)
  have:#g<=Ab (1/b):=Nat.cast_le.mp (B ((le_div_iff₀ ag).mpr (by nlinarith)) (Nat.le_ceil _));omega
 exact⟨j,i,⟨g,a7,λ _ a2=>Ds a2,λ d h=>(c d h).2.2⟩,s⟩
lemma Km (m:Nat)(d5:2<=m)(q:R)(aj:0<q)(cy:Nat)(bk:0<cy)(bz:R)(cg:0<=bz):
  let h:=q/1000;let ab:=h^2*q^3;let b2:=Ab (32/ab)+1;let be:=max bz (2^20/(ab/2)^5);∃ et:Nat,∀{am dj:F C},et<=#am->#dj=m->(∀ p∈am,∃ l∈dj,inc p l)-> ∀{a1 a0:C} (r:a1≠a0) {g i:F C},g⊆(P am a1).erase (join a1 a0 r)->i⊆(P am a0).erase (join a1 a0 r)->q*#am<=#g->q*#am<=#i->Bj #am cy bz a1 g->Bj #am cy bz a0 i->(h*q^2)*(#am:R)^2<=#(U am)\/ ∃ c∈dj,∃(k:a0≠c) (j:c≠a1),¬inc (join a1 a0 r) c/\ ∃ aa⊆((P am c).erase (join a0 c k)).erase (join c a1 j),Bj #am b2 be c aa/\(#((g×ˢi).filter λ w=>¬∃ a8∈aa,inc a8 (S w.1 w.2)):R)<=5*h*#g*#i:=by
 intro h ab b2 be;have ah:0<h:=by positivity
 have cm:0<ab:=by positivity
 have av:=Br (by omega:0< m);set d:=h*q^2/m;have c8:0<d:=by positivity
 have⟨eu,dz⟩:=Kf bk cg c8;have⟨ev,cj⟩:=Ki bk Nat.one_pos cg (by positivity:0<=2^20/(d/2)^5) (by positivity:0<d/32);set ew:=Ab (4/d)+Ab (4/(h*q))+10;refine⟨max (max eu ev) ew,λ{am dj} bm dw d4 {a1 a0} r {g i} b4 b5 c4 c5 ⟨f5,en,bv,cv,bu,Hb⟩ ⟨f6,ep,de,ed,dd,ez⟩=>?_⟩
 by_cases b1:(h*q^2)*(#am:R)^2<=#(U am);. exact .inl b1
 right;push Not at b1;set n:=#am;have eb:=B (B Bn Bn) bm;have cp:=B (B Bz Bn) bm;have cq:=B Bz bm;have b8:=Br (by omega:0<n)
 set ak:=join a1 a0 r;have ac:=Q r;have ad:=M r;have a9:∀ x∈g,inc x a1/\x≠ak:=λ _ u=>⟨(A (K (b4 u))).2,I (b4 u)⟩;have af:∀ x∈i,inc x a0/\x≠ak:=λ _ u=>⟨(A (K (b5 u))).2,I (b5 u)⟩;have bx:=B (N b4) (B Aa Af);have cb:=B (N b5) (B Aa Af);set Lr:=(dj.erase a1).erase a0
 let t (c:C):=(g×ˢi).filter λ w=>∃ a8∈P am c,inc a8 (S w.1 w.2);set c0:=(g×ˢi).filter λ w=>S w.1 w.2∈U am;have⟨e0,ch⟩:=Jj r d4 b4 b5;have ay:h*q^2*(n:R)^2<=h*#g*#i:=by linarith only[Bq (Hh c4 c5 (Am aj.le (J (n:=n))) J) ah.le,show h*(q*n*(q*n))=h*q^2*(n:R)^2 by ring,show h*((#g:R)*#i)=h*#g*#i by ring]
 have ck:=B (B (V e0) b1) ay;have br:∀ c∈Lr,inc ak c->(#(t c):R)<d*(n:R)^2:=λ c a2 cz=>by
  by_contra b6;push Not at b6;exact dz r (I a2).symm (I (K a2)) cz bv cv bu eb bx cb Af a9 af (λ _ u=>(A u).2) Hb Ac (λ w a3=>by have⟨a8,eg,f0⟩:=(A a3).2;have⟨a,b⟩:=X (A a3).1;exact⟨a8,eg,Iu r (a9 _ a).1 (a9 _ a).2 (af _ b).1 f0⟩) b6
 have cn:∀ c∈Lr,¬inc ak c->d*(n:R)^2<=#(t c)->∀(k:a0≠c) (j:c≠a1),({ak,join c a1 j}:F C)={f5,en}/\({ak,join a0 c k}:F C)={f6,ep}:=λ c _ a4 b6 k j=>by
  obtain⟨⟨fg,f8,fe,eq⟩,⟨fh,f9,ff,er⟩⟩:=Jm r k j a4 bx cb Af a9 af (λ _ u=>(A u).2) Ac (λ _ h=>(A h).2) c8 b6 (De c8 (by omega));exact⟨(cj bv (λ h=>a4 (by dsimp[ak];rw[h];exact Q j)) cv bu ac (M j) cp (λ x u=>(a9 x u).1) (B (N Ic) bx) Hb eq (by rw[Hd.mpr (B f8 Bb)];linarith)).symm,(cj de (λ h=>a4 (by dsimp[ak];rw[h];exact M k)) ed dd ad (Q k) cp (λ x u=>(af x u).1) (B (N Ic) cb) ez er (by rw[Hd.mpr (B f9 Bb)];linarith)).symm⟩
 set Big:=Lr.filter λ c=>(h/m)*#g*#i<=#(t c)
 have as:∀ c∈Big,d*(n:R)^2<=#(t c):=λ c a2=>by
  dsimp[d];rw[Bg,Bw av];linarith only[(Bw av).mp (by linarith only[(A (s:=Lr) a2).2,show h*(#g:R)*#i/m=h/m*#g*#i by ring]:h*#g*#i/m<=#(t c)),ay]
 have ds:#Big<=1:=Hw.mpr λ c a2 aw b0=>by
  have c9:=(A (s:=Lr) a2).1;have ca:=(A (s:=Lr) b0).1;have b9:¬inc ak c:=λ o=>not_le_of_gt (br c c9 o) (as c a2);have em:¬inc ak aw:=λ o=>not_le_of_gt (br aw ca o) (as aw b0);have k:=(I c9).symm;have j:=I (K c9);have bg:=(I ca).symm;have bh:=I (K ca);have ce:=cn c c9 b9 (as c a2) k j;have cf:=cn aw ca em (as aw b0) bg bh
  have bq:∀{x y:C},({ak,x}:F C)={ak,y}->x≠ak->x=y:=λ{x y} e u=>by have d5:x∈({ak,y}:F C):=e▸(by simp);simp only[Aj,Ag]at d5;exact Hm d5 u
  have d2:=bq (B ce.1 cf.1.symm) λ o=>b9 (o▸Q j);have an:=bq (B ce.2 cf.2.symm) λ o=>b9 (o▸M k);have bj:join a0 c k≠join c a1 j:=λ o=>b9 (by dsimp[ak];rw[<-Z r (o.symm▸M j) (Q k) ac ad];exact M k);exact Z bj (Dx k) (Dw j) (an▸Dx bg) (d2▸Dw bh)
 have bn:∀ ex⊆Lr,(∀ l∈ex,l∉Big)->∑ l∈ex,(#(t l):R)<=h*#g*#i:=λ ex bn ec=>
  B (Dq λ l bc=>(not_le.mp λ o=>ec l bc (H (bn bc) o)).le) (by
   rw[Hq,Hi];exact B (Ax (V (B (N bn) (B Aa (B Aa dw.le)))) (Am (Am (div_nonneg ah.le av.le) J) J)) (by field_simp[av.ne'];exact Aw))
 have d1:Big.Nonempty:=by
  by_contra e9;rw[Jd]at e9;have ag:=bn Lr Subset.rfl (λ _ _=>by simp[e9])
  have bw:(#g:R)*#i<=#c0+∑ l∈Lr,(#(t l):R):=by exact_mod_cast (by have:=B (N ch) (B Ar (Ih Gt _));rwa[Du]at this:#g*#i<=#c0+∑ l∈Lr,#(t l))
  have fc:q<=1:=le_of_mul_le_mul_right (by simpa using B c4 (V bx)) b8;have db:=Ga (B (Ga aj b8) c4) (B (Ga aj b8) c5);linarith only[bw,ck,ag,Iz (by dsimp[h];linarith:2*h<1) db,show 2*h*((#g:R)*#i)=2*h*#g*#i by ring]
 have⟨c,an⟩:=card_eq_one.mp (le_antisymm ds (Df.mpr d1));have bt:c∈Big:=an▸QT c;have ap:=(A (s:=Lr) bt).1;have a2:=K (K ap);have k:=(I ap).symm;have j:=I (K ap);have a4:¬inc ak c:=λ o=>not_le_of_gt (br c ap o) (as c bt)
 have d6:(#((g×ˢi)\t c):R)<=2*h*#g*#i:=by
  have df:(g×ˢi)\t c⊆c0∪(Lr.erase c).biUnion t:=λ w a3=>by
   have⟨db,cq⟩:=T a3;rcases QJ.mp (ch db) with f2|az;exact Ai f2
   have⟨l,bc,cs⟩:=Ds az;exact Ay (Bp l (Bf (λ o=>cq (o▸cs)) bc) cs)
  have ag:=bn (Lr.erase c) Bb λ l bc=>by rw[an,Ag];exact I bc
  have bw:(#((g×ˢi)\t c):R)<=#c0+∑ l∈Lr.erase c,(#(t l):R):=by exact_mod_cast B (N df) (B Ar (Ih Gt _))
  linarith only[bw,ck,ag]
 set bd:=join a0 c k;set ar:=join c a1 j;set L3:=((P am c).erase bd).erase ar;let v (y:C):=(t c).filter λ w=>inc y (S w.1 w.2);set a6:=L3.filter λ y=>h*q^2*n<=#(v y);have b7:∀{x y},x∈g->y∈i->x≠y:=λ u z h=>(a9 _ u).2 (Z r (a9 _ u).1 (h▸(af _ z).1) ac ad)
 have cr:∀ y∈L3,Bd Prod.fst (v y:Set (C×C)):=λ y z a bb b az bs=>by
  have es:=(A (K (K z))).2;have fa:¬inc y a1:=λ o=>I z (Z j es o (Q j) (M j));have fb:¬inc y a0:=λ o=>I (K z) (Z k o es (Q k) (M k));have cc:=X (D (D (E bb)));have dh:=X (D (D (E az)));have ej:=b7 cc.1 cc.2;have ek:=b7 dh.1 dh.2
  have f3:=Au (show a.1≠y from λ o=>fa (o▸(a9 _ cc.1).1)) (Av ej) (A (E bb)).2 (by rw[bs];exact Av ek) (A (E az)).2;exact Qe bs (Z (show S a.1 a.2≠a0 from λ o=>fb (o▸(A (E bb)).2)) (Bc ej) (af _ cc.2).1 (f3▸Bc ek) (af _ dh.2).1)
 have e7:∀ y∈a6,h*q^2*n-1<=(#((g.erase ar).filter λ aq=>∃ a7∈i,inc y (S aq a7)):R):=λ y z=>by
  have ea:=cr y (A (s:=L3) z).1;have ag:#((v y).filter λ w=>¬w.1=ar)<=#((g.erase ar).filter λ aq=>∃ a7∈i,inc y (S aq a7)):=Dd Prod.fst (λ w a3=>by have⟨cu,da⟩:=A (E a3);have⟨a,b⟩:=X (D (D cu));exact Ad (H (Bf da a) ⟨w.2,b,(A cu).2⟩)) (ea.mono λ _ u=>Ad (D (E u)))
  have bk:#((v y).filter (·.1=ar))<=1:=Hw.mpr λ a bb b az=>ea (Ad (D bb)) (Ad (D az)) (B (A bb).2 (A az).2.symm);have fd:=Gi (s:=v y) (·.1=ar);linarith only[Gf (by omega:#(v y)<=#((g.erase ar).filter λ aq=>∃ a7∈i,inc y (S aq a7))+1),(A (s:=L3) z).2]
 have ee:∀ c3⊆a6,h*q*n<=#c3->∃ Y'⊆c3,(ab/32)*n<=#Y'/\(#(Ae (Y'.image (G ar bd))):R)<=(2^20/(ab/2)^5)*n:=λ c3 au e6=>by
  set X1c:=g.erase ar;set ba:=(c3×ˢX1c).filter λ cd=>∃ a7∈i,inc cd.1 (S cd.2 a7)
  have dv:(ab/2)*(n:R)^2<=#ba:=by
   have d8:∑ y∈c3,#(X1c.filter λ aq=>∃ a7∈i,inc y (S aq a7))=#ba:=by simp only[ba,Qy,sum_product]
   have ag:(#c3:R)*(h*q^2*n-1)<=#ba:=by rw[<-(by exact_mod_cast d8:∑ y∈c3,(#(X1c.filter λ aq=>∃ a7∈i,inc y (S aq a7)):R)=#ba),<-Hi,<-Hq];exact Dq λ y z=>e7 y (au z)
   have dq:=De c8 (by omega:Ab (4/d)<=n);have e8:d<=h*q^2:=by dsimp[d];rw[Bw av];nlinarith[Ga ah (Je aj 2),(Nat.one_le_cast (α:=R)).mpr (by omega:1<=m)]
   have dn:(1:R)<=(h*q^2/2)*n:=by nlinarith only[dq,e8,b8]
   have bf:=Hh e6 (by linarith only[dn]:(h*q^2/2)*n<=h*q^2*n-1) (Am (div_nonneg (Am ah.le (Dp)) (by norm_num)) (J)) J;nlinarith only[ag,bf,show(h*q*n)*((h*q^2/2)*n)=(ab/2)*(n:R)^2 by dsimp[ab];ring]
  have d9:¬inc (join c a1 j) a0:=λ o=>a4 (by dsimp[ak];rw[<-Z r (M j) o ac ad];exact Q j);obtain⟨⟨Y',f7,ey,f4⟩,_⟩:=Jv j r k d9 (B (N (B au Ac)) (B Aa (B Aa Af))) (B Aa bx) cb (λ _ z=>⟨(A (K (K (A (s:=L3) (au z)).1))).2,I (A (s:=L3) (au z)).1,I (K (A (s:=L3) (au z)).1)⟩) (λ _ u=>⟨(a9 _ (K u)).1,I u,(a9 _ (K u)).2⟩) (λ x u=>(af x u).1) ba Ac (λ cd cx=>by have⟨a7,cw,eh⟩:=(A (s:=(c3×ˢX1c)) cx).2;rcases X (A (s:=(c3×ˢX1c)) cx).1 with⟨_,ef⟩;have a5:=b7 (K ef) cw;exact⟨a7,cw,S cd.2 a7,eh,Av a5,Bc a5⟩) (Dv cm (by norm_num)) dv
  exact⟨Y',f7,by linarith only[ey],f4⟩
 have⟨aa,c6,c7,e5⟩:=Kh (Ga ah aj) (Dv cm (by norm_num)) (B Af (B Aa (B Aa Af))) (by omega) ee;have d3:Az n b2 be ar bd aa:=Jn (by dsimp[b2];rw[show(1:R)/(ab/32)=32/ab by ring]) Bz c7;set ax:=(g×ˢi).filter λ w=>¬∃ a8∈aa,inc a8 (S w.1 w.2)
 have dy:ax⊆((g×ˢi)\t c)∪((L3\a6).biUnion v)∪((a6\aa).biUnion v)∪(({ar}:F C)×ˢi∪g×ˢ({bd}:F C)):=λ w a3=>by
  rcases A (s:=(g×ˢi)) a3 with⟨ct,d7⟩
  by_cases b3:w∈t c
  . have⟨a8,dg,ae⟩:=(A b3).2;have⟨a,b⟩:=X ct;have a5:=b7 a b
    by_cases dt:a8=ar
    . subst dt;exact Ay (Ai (Ak (Ag.mpr (by by_contra o;exact(af _ b).2 (Z r (Au o (Av a5) ae (a9 _ a).1 (M j)▸Bc a5) (af _ b).1 ac ad))) b))
    by_cases dr:a8=bd
    . subst dr;exact Ay (Ay (Ak a (Ag.mpr (by by_contra o;exact(a9 _ a).2 (Z r (a9 _ a).1 (Au o (Bc a5) ae (af _ b).1 (Q k)▸Av a5) ac ad)))))
    by_cases bp:a8∈a6
    . exact Ai (Ay (Bp a8 (Gc bp (λ o=>d7 ⟨a8,o,ae⟩)) (H b3 ae)))
    . exact Ai (Ai (Ay (Bp a8 (Gc (Bf dt (Bf dr dg)) bp) (H b3 ae))))
  . exact Ai (Ai (Ai (Gc ct b3)))
 have e3:(#((L3\a6).biUnion v):R)<=h*#g*#i:=by
  have ag:(#((L3\a6).biUnion v):R)<=∑ y∈L3\a6,(#(v y):R):=by exact_mod_cast Gt
  have bf:∑ y∈L3\a6,(#(v y):R)<=n*(h*q^2*n):=B (Dq λ y z=>(not_le.mp λ o=>(T z).2 (H (T z).1 o)).le) (by rw[Hq,Hi];exact Ax (V (B (N Gp) (B Aa (B Aa Af)))) (Am (Am ah.le (Dp)) (J)));linarith only[ag,bf,ay,show(n:R)*(h*q^2*n)=h*q^2*(n:R)^2 by ring]
 have e4:(#((a6\aa).biUnion v):R)+(#(({ar}:F C)×ˢi∪g×ˢ({bd}:F C)):R)<=2*h*#g*#i:=by
  have ag:=Dk (Dc (f:=v) (s:=a6\aa) Subset.rfl λ y z=>Dd Prod.fst (λ _ a3=>Ad (X (D (D (E a3)))).1) (cr y (A (s:=L3) (T z).1).1));have bf:(#(a6\aa):R)*#g<=h*#g*#i:=B (Ax e5.le (J)) (by rw[show h*q*n*#g=h*#g*(q*n) by ring];exact Bq c5 (Am ah.le J));have bj:=Jy ((Qo ({ar}×ˢi) (g×ˢ{bd})).trans (by rw[Du,Du,Ji,Ji,XH,XG]));have dp:=De (Ga ah aj) (by omega:Ab (4/(h*q))<=n)
  have dk:2<=h*#g:=by nlinarith only[dp,Bq c4 ah.le]
  have dm:2<=h*#i:=by nlinarith only[dp,Bq c5 ah.le]
  nlinarith only[ag,bf,bj,dk,dm,J (n:=#g),J (n:=#i)]
 have dx:(#ax:R)<=5*h*#g*#i:=by
  have bw:(#ax:R)<=(#((g×ˢi)\t c):R)+(#((L3\a6).biUnion v):R)+(#((a6\aa).biUnion v):R)+(#(({ar}:F C)×ˢi∪g×ˢ({bd}:F C)):R):=by exact_mod_cast B (N dy) (B Ar (Ii (B Ar (Ii Ar _)) _))
  linarith only[bw,d6,e3,e4]
 have du:ar≠bd:=λ o=>a4 (by have e:bd=ak:=Z r (by rw[<-o];exact M j) (Q k) ac ad;dsimp[ak]at e ⊢;rw[<-e];exact M k);exact⟨c,a2,k,j,a4,aa,B c6 Ac,⟨ar,bd,du,Q j,M k,d3⟩,dx⟩
lemma Kq (m:Nat)(cy:2<=m)(e:R)(ca:0<e):∃ c>0,∃ d6:Nat,∀(ae ap:F C),d6<=#ae->#ap=m->q5 ap->(∀ p∈ae,∃ l∈ap,inc p l)->(∀ l∈ap,e*#ae<=#(P ae l))->c*(#ae:R)^2<=#(U ae):=by
 have dk:=Br (by omega:0< m);set b5:=e^2/(256*m);set d:=b5/2;set h:=d/1000;set cp:=h^2*d^3;have a6:0<d:=by positivity
 have cw:0<h:=by positivity
 set an:=Ab (32/cp)+1;set bc:=max (2^20/(e^2/(16*m))^5) (2^20/(cp/2)^5);have⟨d8,cs⟩:=Km m cy d a6 an (Nat.succ_pos _) bc (B (by positivity:(0:R)<=2^20/(e^2/(16*m))^5) Bn);set d7:=Ab (8/e)+Ab (32*(m:R)/e^2)+Ab (100/d)+100;refine⟨min (e^2/8) (h*d^2),lt_min (by positivity) (by positivity),max d8 d7,λ ae ap bj bh cz ax b9=>?_⟩
 set n:=#ae;have d1:=B Bn bj;have dm:=B Bz bj;rcases Kk cy ca bh cz ax b9 (De ca (by omega)) (De (Je ca 2) (by omega)) with ac|⟨b2,bn,d5,bp,cq,bz,c0⟩
 . exact B (Ax (Jt) Dp) ac
 set bu:=(ap×ˢae.powerset).filter λ p=>p.2⊆P ae p.1/\Bj n an bc p.1 p.2
 have bt:∀ l∈ap,(∃ bv⊆P ae l,b5*n<=#bv/\Bj n 1 (2^20/(e^2/(16*m))^5) l bv)-> ∃ bv,(l,bv)∈bu/\b5*n<=#bv:=λ l db ⟨bv,d3,d9,da⟩=>
  ⟨bv,H (Ak db (mem_powerset.mpr (B d3 Ac))) ⟨d3,Jp (by dsimp[an];omega) Bn da⟩,d9⟩
 have⟨aq,a9,as⟩:=bt b2 bn bz;have⟨cn,bx,bw⟩:=bt d5 bp c0;obtain⟨⟨bb,Xm⟩,bq,ay⟩:=Di bu (·.2.card) ⟨(b2,aq),a9⟩;have dh:=(X (A (s:=ap×ˢae.powerset) bq).1).1;have⟨g,c6⟩:=(A (s:=ap×ˢae.powerset) bq).2;obtain⟨ak,Xo,dj,k,d2,bs⟩:∃ ak Xo,ak∈ap/\bb≠ak/\(ak,Xo)∈bu/\b5*n<=#Xo:=by by_cases d:bb=b2;exact⟨d5,cn,bp,d▸cq,bx,bw⟩;exact⟨b2,aq,bn,d,a9,as⟩
 have⟨i,c7⟩:=(A (s:=ap×ˢae.powerset) d2).2;set a0:=join bb ak k;set a1:=Xm.erase a0;set a2:=Xo.erase a0;have a:=De a6 (by omega:Ab (100/d)<=n);have af:=B as (V (ay (b2,aq) a9));have c3:d*n<=#a1:=by dsimp[d]at a ⊢;linarith only[Gf (Aq Xm a0),af,a]
 have c4:d*n<=#a2:=by dsimp[d]at a ⊢;linarith only[Gf (Aq Xo a0),bs,a]
 rcases cs d1 bh ax k (erase_subset_erase a0 g) (erase_subset_erase a0 i) c3 c4 (Jq Bb c6) (Jq Bb c7) with
  ac|⟨ch,cx,a4,a5,ab,ar,y,c5,b6⟩
 . exact B (Ax (Ja) Dp) ac
 exfalso;set b3:=join ak ch a4;set b4:=join ch bb a5;have bg:a0≠b4:=λ o=>ab (by dsimp[a0,b4]at o;rw[o];exact Q a5);have bf:a0≠b3:=λ o=>ab (by dsimp[a0,b3]at o;rw[o];exact M a4);have b8:=ay (ch,ar) (H (Ak cx (mem_powerset.mpr (B y (B Bb (B Bb Ac))))) ⟨B y (B Bb Bb),Jp Aw (max_le Aw Bz) c5⟩);set f:=a1.erase b4;set b:=a2.erase b3
 have av:#Xm<=#f+2:=by have:=Aq Xm a0;have:=Aq a1 b4;dsimp[a1,f]at*;omega
 have c8:#Xo<=#b+2:=by have:=Aq Xo a0;have:=Aq a2 b3;dsimp[a2,b]at*;omega
 have aw:#f<=n:=(Aa.trans (Aa.trans (N g))).trans Af;have c9:#b<=n:=(Aa.trans (Aa.trans (N i))).trans Af;have aa:(3/4)*d*n<=#f:=by dsimp[d]at a ⊢;linarith only[Jc av,af,a]
 have w:(3/4)*d*n<=#b:=by dsimp[d]at a ⊢;linarith only[Jc c8,bs,a]
 have bk:Bd (G a0 b4) (f:Set C):=λ _ j _ b1 o=>Gh bg (Q k) (M a5) (A (g (K (K (E j))))).2 (A (g (K (K (E b1))))).2 (I (E j)) (I (E b1)) o;have bm:Bd (λ x=>(G a0 b3 x)⁻¹) (b:Set C):=λ _ j _ b1 o=>Gh bf (M k) (Q a4) (A (i (K (K (E j))))).2 (A (i (K (K (E b1))))).2 (I (E j)) (I (E b1)) (inv_injective o);set a7:=f.image (G a0 b4);set a8:=b.image λ x=>(G a0 b3 x)⁻¹
 have q:#a7=#f:=Gj bk;have r:#a8=#b:=Gj bm;have ct:∀ u∈a7,u≠0:=λ u de=>by rcases W de with⟨x,j,rfl⟩;exact Bu bg (Q k) (M a5) (A (g (K (K j)))).2 (I (K j)) (I j)
 have cu:∀ v∈a8,v≠0:=λ v df=>by rcases W df with⟨x,j,rfl⟩;exact Xe (Bu bf (M k) (Q a4) (A (i (K (K j)))).2 (I (K j)) (I j))
 set Gg:=(f×ˢb).filter λ ad=>∃ am∈ar,inc am (S ad.1 ad.2);set Gr:=Gg.image (Prod.map (G a0 b4) (λ x=>(G a0 b3 x)⁻¹));have au:Gr⊆a7×ˢa8:=Hk Ac;have c1:#Gr=#Gg:=Ij Ac bk bm
 have b7:#(Gr.image λ p=>p.1*p.2)<=#ar:=by
  refine B (N (t:=ar.image λ am=>-G b3 b4 am) ?_) Bk
  intro z dg;rcases W dg with⟨_,d4,rfl⟩;rcases W d4 with⟨ad,az,rfl⟩;rcases A (s:=(f×ˢb)) az with⟨ag,am,b0,cg⟩;have⟨cj,ck⟩:=X ag;have bd:=(A (g (K (K cj)))).2;have be:=(A (i (K (K ck)))).2;dsimp;rw[<-div_eq_mul_inv,Jw k a4 a5 ab bd be (A (K (K (y b0)))).2 (I cj) (I (K ck)) (I ck) (I (y b0)) (Iu k bd (I (K cj)) be cg)];exact Bm b0
 have aj:(#((a7×ˢa8)\Gr):R)<=6*h*#a7*#a8:=by
  have cv:#((a7×ˢa8)\Gr)=#((f×ˢb)\Gg):=by have ah:=Hy (a7×ˢa8) Gr;have a3:=Hy (f×ˢb) Gg;rw[Hd.mpr au,Du,q,r,c1]at ah;rw[Hd.mpr Ac,Du]at a3;exact Nat.add_right_cancel (ah.trans a3.symm)
  have cb:#((f×ˢb)\Gg)<=#((a1×ˢa2).filter λ ad=>¬∃ am∈ar,inc am (S ad.1 ad.2)):=N λ ad az=>by have⟨ag,dd⟩:=T az;have⟨ah,a3⟩:=X ag;exact H (Ak (K ah) (K a3)) (λ o=>dd (H ag o))
  have cc:(#((a7×ˢa8)\Gr):R)<=5*h*#a1*#a2:=B (by rw[cv];exact V cb:(#((a7×ˢa8)\Gr):R)<=_) b6;rw[q,r];have cr:5*(#a1:R)*#a2<=6*#f*#b:=by nlinarith only[Gf (Aq a1 b4),Gf (Aq a2 b3),show(75:R)<=#f by linarith only[a,aa],show(75:R)<=#b by linarith only[a,w]]
  linarith only[cc,Bq cr cw.le]
 set cm:=6*h*#a7*#a8;have c2:100*cm<=(min #a7 #a8:R)^2:=by
  rw[q,r];dsimp[cm,h];rw[q,r];have br:=le_min aa w;have ce:100*(6*(d/1000)*#f*#b)=(3/5)*d*max (#f:R) #b*min (#f:R) #b:=by linear_combination (3/5)*d*(min_mul_max (#f:R) #b).symm
  have cf:(3/5)*d*max (#f:R) #b<=min (#f:R) #b:=by linarith only[br,Bq (max_le (V aw) (V c9)) a6.le,Am a6.le (J (n:=n))]
  rw[ce,sq];exact Ax cf (by linarith only[a,br])
 have cd:=wT a7 a8 (Im (by rw[q];linarith only[a,aa])) (Im (by rw[r];linarith only[a,w])) ct cu Gr au cm (Am (Am (Am (by norm_num) cw.le) J) J) aj c2
 have ba:8*Real.sqrt cm<=(4/5)*#a8:=by
  have ah:64*cm<=((4/5)*#a8)^2:=by
   dsimp[cm,h];rw[q,r];have h0:d*#f<=(4/3)*#b:=by linarith only[Bq (V aw) a6.le,w]
   nlinarith only[Ax h0 (J (n:=#b)),mul_self_nonneg (#b:R)]
  have a3:=Real.sqrt_le_iff.mpr ⟨Am (by norm_num) J,ah⟩;rw[Real.sqrt_mul (by norm_num)]at a3;norm_num at a3;linarith only[a3]
 linarith only[cd,ba,show(#Xm:R)<=#a7+2 by rw[q];exact Jc av,show(75:R)<=#a8 by rw[r];linarith only[a,w],V b7,V b8]
lemma Kp (m:Nat)(v:2<=m)(e:R)(o:0<e):∃ c>0,∃ r:Nat,∀(a i:F C),r<=#a->#i=m->(∀ p∈a,∃ l∈i,inc p l)->(∀ l∈i,e*#a<=#(P a l))->c*(#a:R)^2<=#(U a):=by
 have⟨u,n,s,k⟩:=Kq m v e o;refine⟨min u (e^2/512),lt_min n (by positivity),max s (Ab (6/e)+4),λ a i g j d b=>?_⟩
 by_cases f:q5 i
 . exact B (Ax (Jt) Dp) (k a i (B Bn g) j f d b)
 . simp[q5]at f;have⟨y,q⟩:=f
   set t:=Nat.floor (e*#a/2);have:6<=e*#a:=De o (by have:=B (Bz) g;omega);have x:(t:R)^2<=32*#(U a):=by exact_mod_cast Ka (by omega) (λ l h=>Dj.mp (q l h)) d λ l h=>by exact_mod_cast (by linarith[Nat.floor_le (show 0<=e*#a/2 by positivity),b l h]:(t:R)+2<=#(P a l))
   have w:(e*#a/4)^2<=(t:R)^2:=by gcongr;linarith[Nat.lt_floor_add_one (e*#a/2)]
   exact(Ax (Ja) Dp).trans (by linarith[show(e*#a/4)^2=(e^2/16)*(#a:R)^2 by ring])
lemma Ju (m au:Nat)(c9:1<=m)(cm:1<=au):∃ a9:Nat,∀(q a7:F C),a9<=#q->#a7<=m->(∀ p∈q,∃ l∈a7,inc p l)->#(U q)<=au*#q-> ∃ l∈a7,#(q.filter λ p=>¬inc p l)<=3*au:=by
 have v:=Br (by omega:0< m)
 have ak:∀ k,1<=k->∃(d c:Nat->R) (an:Nat->Nat),d 2=1/(3*m)/\(∀ j,2<=j->j<k->2*(m:R)^3*d (j+1)<=c j)/\(∀ j,2<=j->j<=k->0<d j/\0<c j/\∀(u b2:F C),an j<=#u->#b2=j->(∀ p∈u,∃ l∈b2,inc p l)->(∀ l∈b2,d j*#u<=#(P u l))->c j*(#u:R)^2<=#(U u)):=λ k bw=>by
  induction k,bw using Nat.le_induction with
  | base=>exact⟨λ _=>1/(3*m),λ _=>1,λ _=>0,rfl,λ _ _ _=>by omega,λ _ _ _=>by omega⟩
  | succ k bw cd=>
   have⟨d,c,an,ae,am,a2⟩:=cd;set a4:R:=if k=1 then 1/(3*m) else min (d k) (c k/(2*(m:R)^3));have af:0<a4:=by dsimp[a4];split_ifs;positivity;exact lt_min (a2 k (by omega) Aw).1 (Dv (a2 k (by omega) Aw).2.1 (by positivity))
   have⟨c5,b9,c3,bp⟩:=Kp (k+1) (by omega) a4 af
   refine⟨λ j=>if j=k+1 then a4 else d j,λ j=>if j=k+1 then c5 else c j,λ j=>if j=k+1 then c3 else an j,by dsimp;split_ifs with h;simp[a4,show k=1 by omega];exact ae,λ j ar a6=>by
     dsimp;by_cases e:j=k
     . subst e;simp[a4,show j≠1 by omega]
       exact B (Bq (Ja) (by positivity:(0:R)<=2*(m:R)^3)) (Xk _ (by positivity)).le
     . simp[e,show j≠k+1 by omega];exact am j ar (by omega),
    λ j ar a6=>by dsimp;split_ifs with e;subst e;exact⟨af,b9,bp⟩;exact a2 j ar (by omega)⟩
 have⟨d,c,an,ae,am,a2⟩:=ak m c9;set a9:=(range (m+1)).sup (λ j=>m*an j+if 2<=j then Ab (4*(m:R)^2*au/c j)+1 else 0)+2;refine⟨a9,λ q a7 av c7 a0 aj=>?_⟩
 set n:=#q;have ab:a7.Nonempty:=let ⟨p,o⟩:=Df.mp (by omega:0<n);let ⟨l,w,_⟩:=a0 p o;⟨l,w⟩;let z (bg bh:C):=decide (#(P q bh)<=#(P q bg));set a8:=List.mergeSort a7.toList z;have ac:=List.mergeSort_perm a7.toList z;have bk:=B ac.length_eq (length_toList a7)
 have bm:=ac.nodup_iff.mpr (nodup_toList a7);have a3:∀ l,l∈a8↔l∈a7:=λ _=>ac.mem_iff.trans mem_toList;have bn:a8.Pairwise λ bg bh=>#(P q bh)<=#(P q bg):=(List.pairwise_mergeSort (l:=a7.toList) (le:=z) (λ _ _ _ aq ar=>by simp[z]at*;omega) (λ _ _=>by simp[z];omega)).imp λ h=>by simpa[z]using h
 set r:=a8.length;have ch:1<=r:=bk▸Df.mpr ab;have c2:r<=m:=by omega
 let g (i:Nat):=a8.getD i ab.choose;have t:∀ i (hi:i<r),g i=a8[i]'hi:=λ i hi=>List.getD_eq_getElem _ _ hi;have ay:∀ i<r,g i∈a7:=λ i hi=>(a3 _).mp (t i hi▸List.getElem_mem hi);have bu:∀ i<r,∀ j<r,g i=g j->i=j:=λ i hi j a6 e=>by rw[t i hi,t j a6]at e;exact(List.Nodup.getElem_inj_iff bm).mp e
 have az:∀ i j,i<=j->j<r->#(P q (g j))<=#(P q (g i)):=λ i j bv a6=>by
  rw[t i (by omega),t j a6];rcases eq_or_lt_of_le bv with rfl|bx;exact Aw;exact List.pairwise_iff_getElem.mp bn i j (by omega) a6 bx
 by_cases cb:r=1
 . refine⟨g 0,ay 0 (by omega),?_⟩
   have:q.filter (λ p=>¬inc p (g 0))=∅:=filter_eq_empty_iff.mpr λ p o ca=>by
    have⟨l,w,y⟩:=a0 p o;have⟨i,hi,a5⟩:=List.mem_iff_getElem.mp ((a3 l).mpr w);have b3:i=0:=(by omega);subst b3;exact ca (B (t 0 hi) a5▸y)
   rw[this,card_empty];omega
 have a1:∀ a<r,∀ c4⊆q,(∀ p∈c4,∀ i<a,¬inc p (g i))->#c4<=(r-a)*#(P q (g a)):=λ a bt c4 aw c0=>by
  simpa[Nat.card_Ico]using Dc (s:=Ico a r) (f:=P q∘g) (k:=#(P q (g a))) (λ p o=>by
   have⟨l,w,y⟩:=a0 p (aw o);have⟨i,hi,a5⟩:=List.mem_iff_getElem.mp ((a3 l).mpr w)
   exact Bp i (mem_Ico.mpr ⟨by by_contra h;exact c0 p o i (by omega) (B (t i hi) a5▸y),hi⟩) (H (aw o) (B (t i hi) a5▸y))) λ i hi=>az a i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
 by_cases aa:(#(P q (g 1)):R)<d 2*n
 . refine⟨g 0,ay 0 (by omega),Kd aj ?_⟩
   have ck:=Dk (a1 1 (by omega) _ Ac λ _ o i hi=>by have b3:i=0:=(by omega);subst b3;exact(A o).2)
   have aq:=Hh (V (by omega:r-1<=m)) aa.le J v.le;rw[ae,show(m:R)*(1/(3*m)*n)=n/3 by field_simp[v.ne']]at aq
   have cj:(#(P q (g 0)):R)+#(q.filter λ p=>¬inc p (g 0))=n:=by exact_mod_cast Gi (s:=q) (inc · (g 0))
   exact_mod_cast (by linarith:(2:R)*n<=(3:R)*#(P q (g 0)))
 exfalso;push Not at aa;set bj:=(Icc 2 r).filter λ j=>d j*n<=#(P q (g (j-1)));have⟨j,ah,bc⟩:=Di bj id ⟨2,H (mem_Icc.mpr ⟨Aw,by omega⟩) aa⟩;have ag:=(mem_Icc.mp (A (s:=Icc 2 r) ah).1).1;have cg:=(mem_Icc.mp (A (s:=Icc 2 r) ah).1).2;have bd:=(A (s:=Icc 2 r) ah).2
 have⟨ba,ax,be⟩:=a2 j ag (by omega);set ap:F C:=(range j).image g;have b6:#ap=j:=by rw[Gj λ a bt b c8 e=>bu a (by have:=Gb.mp (E bt);omega) b (by have:=Gb.mp (E c8);omega) e,card_range]
 set u:=q.filter λ p=>∃ l∈ap,inc p l
 have ad:(n:R)/m<=#u:=by
  have aq:n<=m*#u:=B (by simpa using a1 0 (by omega) q Subset.rfl (λ _ _ _ hi=>by omega):n<=r*#(P q (g 0))) (If c2 (N λ _ o=>H (D o) ⟨g 0,Bm (Gb.mpr (by omega)),(A o).2⟩))
  rw[Bw v,XA];exact Dk aq
 have bf:=le_sup (f:=λ i=>m*an i+if 2<=i then Ab (4*(m:R)^2*au/c i)+1 else 0) (Gb.mpr (by omega:j< m+1));have br:an j<=#u:=Nat.le_of_mul_le_mul_left (by exact_mod_cast (by linarith[(Bw v).mp ad,show(m*an j:R)<=n by exact_mod_cast (by dsimp[a9]at av;omega:m*an j<=n)]:(m:R)*an j<=m*#u)) (by omega)
 have bs:∀ l∈ap,d j*#u<=#(P u l):=λ l w=>by
  rcases W w with⟨i,hi,rfl⟩;have:=Gb.mp hi;rw[show P u (g i)=P q (g i) by ext p;simp only[P,qJ,He,u];exact⟨λ⟨⟨a,_⟩,b⟩=>⟨a,b⟩,λ⟨a,b⟩=>⟨⟨a,_,w,b⟩,b⟩⟩]
  exact B (Bq (V Af) ba.le) (B bd (V (az i (j-1) (by omega) (by omega))))
 have ce:=be u ap br b6 (λ _ o=>(A (s:=q) o).2) bs;have as:(#(U u):R)<=#(U q)+#(q\u)*n:=by exact_mod_cast B (Jz (Ac:u⊆q)) (Ih (Gn _ Af) _)
 have bq:(#(q\u):R)*n<=(c j/(2*(m:R)^2))*(n:R)^2:=by
  by_cases cf:j=r
  . have:q\u=∅:=eq_empty_iff_forall_notMem.mpr λ p o=>by have⟨b1,bz⟩:=T o;have⟨l,w,y⟩:=a0 p b1;have⟨i,hi,a5⟩:=List.mem_iff_getElem.mp ((a3 l).mpr w);exact bz (H b1 ⟨l,Hf i (Gb.mpr (by omega)) (B (t i hi) a5),y⟩)
    rw[this,card_empty,Nat.cast_zero,Hr];positivity
  . have c1:(#(P q (g j)):R)<d (j+1)*n:=not_le.mp λ c6=>by have:=bc (j+1) (H (mem_Icc.mpr ⟨by omega,by omega⟩) (by simpa using c6));simp at this
    have cc:=a1 j (by omega) (q\u) Gp λ _ o i hi bb=>(T o).2 (H (T o).1 ⟨g i,Bm (Gb.mpr hi),bb⟩);have b7:=B (Dk cc) (Hh (V (by omega:r-j<=m)) c1.le J v.le);exact((Ax b7 J).trans_eq (by field_simp[v.ne']:m*(d (j+1)*n)*n=(2*(m:R)^3*d (j+1))/(2*(m:R)^2)*(n:R)^2)).trans (Ax (div_le_div_of_nonneg_right (am j ag (by omega)) (by positivity)) Dp)
 have b8:(c j/(m:R)^2)*(n:R)^2<=#(U u):=by have:=Bq (pow_le_pow_left₀ (div_nonneg J v.le) ad 2) ax.le;linarith[show c j*((n:R)/m)^2=(c j/(m:R)^2)*(n:R)^2 by ring]
 rw[if_pos ag]at bf;have b4:=Jh ax (by dsimp[a9]at av;omega:Ab (4*(m:R)^2*au/c j)+1<=n);have b5:(au:R)*n<(c j/(2*(m:R)^2))*(n:R)^2:=by rw[Bg,lt_div_iff₀ (by positivity)];have b0:=Br (by omega:0<n);nlinarith only[Iz b4 b0,Am (J (n:=au)) (Am b0.le (Dp (x:=m)))]
 linarith only[as,bq,b8,b5,Dk aj,show(c j/(m:R)^2)*(n:R)^2=(c j/(2*(m:R)^2))*(n:R)^2+(c j/(2*(m:R)^2))*(n:R)^2 by ring]
theorem q0e (K:ℕ) (hK:1<=K) :
    ∃ (N₀ E:ℕ),∀ P:Q7 RP2,N₀<=P.card->(RP2.qK P).card<=K*P.card->(∃ C:IrredCurve,C.deg=3/\(P.filter (λ p => ¬ C.mem p)).card<=E)\/(∃ (C:IrredCurve) (l:RP2),C.deg=2/\(P.filter (λ p => ¬ (C.mem p\/RP2.inc p l))).card<=E/\P.card<=2*(P.filter C.mem).card+E/\2*(P.filter C.mem).card<=P.card+E)\/(∃ l:RP2,(P.filter (λ p => ¬ RP2.inc p l)).card<=E):=by
 set z:=2^97*K^4;set g:=2^97*K^4;set a4:=2^27*K;set h:=2*K+2^141*K^6;have⟨N2,hN2⟩:=Ju z g (Ig (by positivity) (Nat.pow_pos (by omega))) (Ig (by positivity) (Nat.pow_pos (by omega)));have⟨N3,hN3⟩:=Ju (2^27*K) h (Ig (by positivity) (by omega)) (by omega);set E:=2^119*K^5+3*g+3*h+2^141*K^6;set f:=4*N2+4*N3+2*2^98*K^4+4*2^141*K^6+10
 refine⟨f,E,λ P i n=>?_⟩
 rcases q0s hK n with⟨C,r,y⟩|⟨C,b,q,j,t,a1,a3,k⟩|⟨b,j,x⟩
 . exact .inl ⟨C,r,y.trans (by have:=Hj (K^5) (show 2^118<=2^119 by norm_num);dsimp[E];omega)⟩
 . right;left;set a:=P.filter λ p=>¬C.mem p
   have a0:#(P.filter C.mem)+#a=#P:=Gi C.mem;have w:#(U a)<=g*#a:=k.trans ((Gn _ (by dsimp[f]at i;omega:#P<=4*#a)).trans (by dsimp[g];exact(by ring:_=_).le));have⟨l,_,hlr⟩:=hN2 a b (by dsimp[f]at i;omega) j (λ p c=>by rcases A (s:=P) c with⟨e,o⟩;exact Hm (t p e) o) w
   exact⟨C,l,q,(show P.filter (λ p=>¬(C.mem p\/inc p l))=a.filter (λ p=>¬inc p l) by ext p;simp[a];tauto)▸hlr.trans (by dsimp[E];omega),by dsimp[E];omega,by have:=If (show 2^98<=2^119 by norm_num) (Nat.pow_le_pow_right hK (by omega:4<=5));dsimp[E];omega⟩
 . right;right;set a:=P.filter λ p=>∃ l∈b,inc p l;set d:=P.filter λ p=>∀ l∈b,¬inc p l
   have a2:#a+#d=#P:=by have e:=Gi (s:=P) λ p=>∃ l∈b,inc p l;rwa[show P.filter (λ p=>¬∃ l∈b,inc p l)=d by ext p;simp[d]]at e
   have k:#(U a)<=h*#a:=by
    have e:=Jz (Ac:a⊆P);rw[show P\a=d by ext p;simp[a,d];tauto]at e
    exact(e.trans (Ii n _)).trans ((Nat.add_le_add (Gn K (by dsimp[f]at i;omega:#P<=2*#a)) (Hj _ x)).trans (by dsimp[h];exact(by ring:_=_).le))
   have⟨l,_,hlr⟩:=hN3 a b (by dsimp[f]at i;omega) j (λ _ c=>(A (s:=P) c).2) k;have:=B (N (λ p c=>by by_cases m:p∈a;exact Ai (H m (A c).2);exact Ay (H (D c) (λ l' v u=>m (H (D c) ⟨l',v,u⟩))):P.filter (λ p=>¬inc p l)⊆a.filter (λ p=>¬inc p l)∪d)) Ar
   exact⟨l,by dsimp[E];omega⟩
end
end G5
export G5 (q0e)
end E_
end
section
open scoped BigOperators Classical
open Finset MvPolynomial
open Real (sin cos sqrt sq_sqrt sqrt_pos pi_ne_zero sin_eq_zero_iff cos_sq_add_sin_sq sin_sub cos_sub)
open Complex (ofReal_injective conj_eq_iff_re arg cos_arg sin_arg)
open Matrix (cons_val_zero cons_val_one mulVec_mulVec det_fin_three transpose_apply map_apply mul_apply of_apply det_mul det_transpose)
open WeierstrassCurve
open WeierstrassCurve.Affine (Point negY slope_of_X_ne slope_of_Y_ne addX negAddY)
open WeierstrassCurve.Projective (eval_polynomialX eval_polynomialY eval_polynomialZ)
open Polynomial (IsRoot natDegree le_natDegree_of_ne_zero natDegree_map_le natDegree_zero card_roots' mem_roots resultant_eq_zero_iff resultant_map_map degree_map isUnit_iff_degree_eq_zero)
open EuclideanDomain (gcd gcd_dvd_left gcd_dvd_right gcdA gcdB gcd_eq_gcd_ab)
open Additive (toMul ofMul)
open Set (ncard_le_ncard ncard_insert_le finite_singleton toFinite infinite_range_of_injective)
namespace E_
namespace G6
open RP2 (inc join qI qR qf zv qg qu qT qw qD zh)
abbrev R:=Q3
abbrev Z:=Q4
abbrev P3:=Q6 (Fin 3) R
abbrev P2:=Q6 (Fin 2) R
abbrev C3:=Q6 (Fin 3) Z
abbrev M3:=Matrix (Fin 3) (Fin 3) R
abbrev G3:=GL (Fin 3) R
abbrev R1:=Polynomial R
abbrev AC:=AddCircle (1:R)
abbrev ls (M:M3):=zD M
abbrev fC:R→+*Z:=algebraMap R Z
abbrev jb:Z→+*Z:=starRingEnd Z
abbrev pm:=@RP2.mk
lemma d3 (a b c d e f g j k:R):Matrix.det (![![a,b,c],![d,e,f],![g,j,k]]:M3)=a*(e*k-f*j)-b*(d*k-f*g)+c*(d*j-e*g):=by
 let M:M3:=![![a,b,c],![d,e,f],![g,j,k]];change M.det=_;rw [det_fin_three];simp [M];ring
def g3 (a b c d e f g j k:R) (hd:a*(e*k-f*j)-b*(d*k-f*g)+c*(d*j-e*g)≠0:=by norm_num):G3:=
 Matrix.GeneralLinearGroup.mkOfDetNeZero ![![a,b,c],![d,e,f],![g,j,k]] (d3 ..▸hd)
lemma gv {a b c d e f g j k:R} {hd}:(g3 a b c d e f g j k hd).1=![![a,b,c],![d,e,f],![g,j,k]]:=rfl
lemma gm {a b c d e f g j k:R} {hd} (v:Vec3):(g3 a b c d e f g j k hd).1.mulVec v=![a*v 0+b*v 1+c*v 2,d*v 0+e*v 1+f*v 2,g*v 0+j*v 1+k*v 2]:=by
 change Matrix.mulVec (![![a,b,c],![d,e,f],![g,j,k]]:M3) v=_;ext i;fin_cases i<;>simp [Matrix.mulVec,dotProduct,Qg]
lemma gt {a b c d e f g j k:R} {hd} (v:Vec3):(g3 a b c d e f g j k hd).1.transpose.mulVec v=![a*v 0+d*v 1+g*v 2,b*v 0+e*v 1+j*v 2,c*v 0+f*v 1+k*v 2]:=by
 let M:M3:=![![a,b,c],![d,e,f],![g,j,k]];change M.transpose.mulVec v=_;ext i;fin_cases i<;>(simp only [Matrix.mulVec,dotProduct,Qg,transpose_apply];simp [M])
lemma pe {P Q:P3} (h:∀ x y z:R,eval ![x,y,z] P=eval ![x,y,z] Q):P=Q:=by
 by_contra e;obtain ⟨v,hv⟩:=zS (Xa.mpr e);exact hv (by rw [map_sub,Xb,show v=![v 0,v 1,v 2] by ext i;fin_cases i<;>rfl];exact h (v 0) (v 1) (v 2))
lemma l3 {a b c d e f g j k:R} {hd} {P Q:P3} (h:∀ x y z:R,eval ![a*x+b*y+c*z,d*x+e*y+f*z,g*x+j*y+k*z] P=eval ![x,y,z] Q):
 ls (g3 a b c d e f g j k hd).1 P=Q:=pe fun x y z => by rw [z6,gm];simpa using h x y z
lemma lm (g h:G3) (F:P3):ls h.1 (ls g.1 F)=ls (g*h).1 F:=by simpa using Q9 (· F) (k3 h.1 g.1)
lemma lsh {F:P3} {d:ℕ} (g:G3) (h:F.IsHomogeneous d):(ls g.1 F).IsHomogeneous d:=zT g.1 h
lemma li (g:G3) {F:P3} (hF:Irreducible F):Irreducible (ls g.1 F):=by
 let e:=kM g;have ui:∀ x,IsUnit (e x)↔IsUnit x:=λ x => ⟨λ h => e.symm_apply_apply x▸h.map e.symm.toRingHom,λ h => h.map e.toRingHom⟩
 refine ⟨λ h => hF.not_isUnit ((ui F).mp h),λ a b hab => ?_⟩
 have h1:F=e.symm a*e.symm b:=by have:=Q9 e.symm hab;rw [Xw,show e.symm (ls g.1 F)=F from e.symm_apply_apply F] at this;exact this
 exact (hF.isUnit_or_isUnit h1).imp (λ u => e.apply_symm_apply a▸u.map e.toRingHom) (λ u => e.apply_symm_apply b▸u.map e.toRingHom)
lemma iC {F Q:P3} (g:G3) {c:R} (hc:c≠0) (hI:Irreducible F) (h:ls g.1 F=C c*Q):Irreducible Q:=
 (associated_unit_mul_left _ _ (isUnit_iff_exists_inv.mpr ⟨C c⁻¹,by rw [<- Xw,mul_inv_cancel₀ hc,map_one]⟩)).irreducible_iff.mp (h▸li g hI)
lemma vl {F:P3} {d:ℕ} (hF:F.IsHomogeneous d) (g:G3) (p:RP2):qf (ls g.1 F) (qI g⁻¹ p)↔qf F p:=by
 rw [RP2.qI,zv (lsh g hF),z6,mulVec_mulVec,show g.1*g⁻¹.1=1 from g.mul_inv,Matrix.one_mulVec];rfl
lemma vC {F Q:P3} {d:ℕ} (hF:F.IsHomogeneous d) (g:G3) {c:R} (hc:c≠0) (h:ls g.1 F=C c*Q) (p:RP2):qf F p↔qf Q (qI g⁻¹ p):=by
 rw [<- vl hF g p,h,qf,Xw,eval_C,X8];simp [hc,qf]
lemma wt {n:ℕ} (m:Fin n→₀ℕ):Finsupp.weight (1:Fin n->ℕ) m=∑ i:Fin n,m i:=by rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp)];simp
lemma hX {n:ℕ} {K:Type*} [CommSemiring K] (i:Fin n):(X i:Q6 (Fin n) K).IsHomogeneous 1:=isHomogeneous_X K i
lemma hC {n:ℕ} {K:Type*} [CommSemiring K] (c:K) {P:Q6 (Fin n) K} {d:ℕ} (h:P.IsHomogeneous d):(C c*P).IsHomogeneous d:=by simpa [XF] using (isHomogeneous_C (Fin n) c).mul h
lemma hP {n:ℕ} {K:Type*} [CommSemiring K] (i:Fin n) (k:ℕ):(X i^k:Q6 (Fin n) K).IsHomogeneous k:=by simpa [XG] using (hX i).pow k
lemma hM {n:ℕ} {K:Type*} [CommSemiring K] (c:K) {P Q:Q6 (Fin n) K} {d1 d2:ℕ} (hP:P.IsHomogeneous d1) (hQ:Q.IsHomogeneous d2):(C c*P*Q).IsHomogeneous (d1+d2):=(hC c hP).mul hQ
lemma h3b {n:ℕ} {K:Type*} [CommSemiring K] (a b c d:K) (i j:Fin n):
  (C a*X i^3+C b*X i^2*X j+C c*X i*X j^2+C d*X j^3:Q6 (Fin n) K).IsHomogeneous 3:=
 (((hC a (hP i 3)).add (hM b (hP i 2) (hX j))).add (hM c (hX i) (hP j 2))).add (hC d (hP j 3))
lemma dm {K:Type*} [Field K] {n:ℕ} {P A B:Q6 (Fin n) K} {d da:ℕ} (hP:P.IsHomogeneous d) (h0:P≠0) (hA:A.IsHomogeneous da) (h:P=A*B):∃ db,B.IsHomogeneous db/\da+db=d:=by
 obtain ⟨db,_,hB⟩:=zE hP h0 ⟨A,h.trans (XA _ _)⟩;obtain ⟨m,hm⟩:=support_nonempty.mpr h0;exact ⟨db,hB,(hA.mul hB (h▸mem_support_iff.mp hm)).symm.trans (hP (mem_support_iff.mp hm))⟩
lemma ndi {K:Type*} [Field K] {n:ℕ} {F A:Q6 (Fin n) K} {d da:ℕ} (hF:F.IsHomogeneous d) (hI:Irreducible F) (hA:A.IsHomogeneous da) (h1:0<da) (h2:da<d):¬A∣F:=by
 rintro ⟨B,hB⟩;obtain ⟨db,h0,_⟩:=dm hF hI.ne_zero hA hB;rcases hI.isUnit_or_isUnit hB with u|u
 · have:=(zL hA fun e => hI.ne_zero (by rw [hB,e,Xy])).mp u;omega
 · have:=(zL h0 fun e => hI.ne_zero (by rw [hB,e,Xx])).mp u;omega
lemma nd1 {K:Type*} [Field K] {n:ℕ} {F A:Q6 (Fin n) K} {d:ℕ} (hF:F.IsHomogeneous (d+2)) (hI:Irreducible F) (hA:A.IsHomogeneous 1):¬A∣F:=ndi hF hI hA (by omega) (by omega)
lemma sn {x:R} (h:0<x):sqrt x≠0:=ne_of_gt (sqrt_pos.mpr h)
def m3 (a b c:ℕ):Fin 3→₀ℕ:=Finsupp.single 0 a+Finsupp.single 1 b+Finsupp.single 2 c
lemma m3e {a b c a' b' c':ℕ}:m3 a b c=m3 a' b' c'↔a=a'/\b=b'/\c=c':=
 ⟨fun h => ⟨by simpa [m3] using Q9 (· 0) h,by simpa [m3] using Q9 (· 1) h,by simpa [m3] using Q9 (· 2) h⟩,by rintro ⟨rfl,rfl,rfl⟩;rfl⟩
lemma mm3 (a b c:ℕ) (r:R):monomial (m3 a b c) r=C r*X (0:Fin 3)^a*X 1^b*X 2^c:=by rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_three];simp [m3,XB]
lemma sh {G:P3} {d:ℕ} (hG:G.IsHomogeneous d) {S:Q7 (Fin 3→₀ℕ)} (h:∀ a b c,a+b+c=d->m3 a b c∈S):G=∑ m∈S,monomial m (coeff m G):=by
 conv_lhs => rw [G.as_sum]
 exact sum_subset (fun s hs => by rw [show s=m3 (s 0) (s 1) (s 2) by ext i;fin_cases i<;>simp [m3]];exact h _ _ _ (by simpa [wt,Qg] using hG (mem_support_iff.mp hs))) fun _ _ hm => by rw [notMem_support_iff.mp hm,monomial_zero]
lemma h3e (G:P3) (hG:G.IsHomogeneous 3):
  ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9:R,G=C c0*X 0^3+C c1*X 0^2*X 1+C c2*X 0^2*X 2+C c3*X 0*X 1^2+C c4*X 0*X 1*X 2+C c5*X 0*X 2^2+C c6*X 1^3+C c7*X 1^2*X 2+C c8*X 1*X 2^2+C c9*X 2^3:=by
 refine ⟨coeff (m3 3 0 0) G,coeff (m3 2 1 0) G,coeff (m3 2 0 1) G,coeff (m3 1 2 0) G,coeff (m3 1 1 1) G,coeff (m3 1 0 2) G,coeff (m3 0 3 0) G,coeff (m3 0 2 1) G,coeff (m3 0 1 2) G,coeff (m3 0 0 3) G,?_⟩;let S:Q7 (Fin 3→₀ℕ):={m3 3 0 0,m3 2 1 0,m3 2 0 1,m3 1 2 0,m3 1 1 1,m3 1 0 2,m3 0 3 0,m3 0 2 1,m3 0 1 2,m3 0 0 3}
 conv_lhs => rw [sh hG (S:=S) λ a b c hd => by
  have:a<=3:=by omega
  have:b<=3:=by omega
  have:c<=3:=by omega
  interval_cases a<;>interval_cases b<;>interval_cases c<;>first|omega|simp [S,m3e]]
 dsimp only [S];repeat rw [sum_insert (by simp [m3e])]
 rw [sum_singleton];simp only [mm3,pow_zero,pow_one,XG,<- XD]
lemma v0 (x y:R):(![1,x,y]:Vec3)≠0:=λ h => Xf (Q8 h 0)
lemma v1 (x y:R):(![x,1,y]:Vec3)≠0:=λ h => Xf (Q8 h 1)
lemma v2 (x y:R):(![x,y,1]:Vec3)≠0:=λ h => Xf (Q8 h 2)
lemma ve {v:Vec3} (h0:v 0=0) (h1:v 1=0) (h2:v 2=0):v=0:=funext fun i => by fin_cases i<;>assumption
lemma mq (q:RP2) {u:Vec3} {hu:u≠0} {c:R} (hc:c≠0) (h0:u 0=c*q.rep 0) (h1:u 1=c*q.rep 1) (h2:u 2=c*q.rep 2):pm u hu=q:=by
 conv_rhs => rw [<- qT q]
 exact qg.mpr ⟨c,hc,funext fun i => by fin_cases i;exact h0;exact h1;exact h2⟩
lemma ma {p:RP2} (hz:p.rep 2≠0):p=pm ![p.rep 0/p.rep 2,p.rep 1/p.rep 2,1] (v2 _ _):=(mq p (Xe hz) (by simp [div_eq_inv_mul]) (by simp [div_eq_inv_mul]) (by simp [Xh hz])).symm
lemma ma' {p:RP2} (hz:p.rep 2≠0) {x y:R} (hx:p.rep 0/p.rep 2=x) (hy:p.rep 1/p.rep 2=y):p=pm ![x,y,1] (v2 x y):=by subst hx;subst hy;exact ma hz
lemma mc {u v:Vec3} {hu:u≠0} {hv:v≠0} (i j:Fin 3) (h:pm u hu=pm v hv) (h1:u i=1) (h2:v i=1):u j=v j:=by
 rcases qg.mp h with ⟨k,_,e⟩;have hk:k=1:=by simpa [h1,h2] using (Q8 e i).symm
 simpa [hk] using Q8 e j
lemma dc (r:Vec3) (a b c d e f:R):dot3 r (q8 ![a,b,c] ![d,e,f])=r 0*(b*f-c*e)+r 1*(c*d-a*f)+r 2*(a*e-b*d):=by simp [dot3,q8]
lemma ij {u v w:Vec3} {hu:u≠0} {hv:v≠0} {hw:w≠0} (h1:pm u hu≠pm v hv):inc (pm w hw) (join (pm u hu) (pm v hv) h1)↔dot3 w (q8 u v)=0:=by
 have h3:q8 u v≠0:=fun h0 => h1<|by obtain ⟨c,hc⟩:=(qq hu).mp h0;have h2:c≠0:=fun e => hv (by rw [hc,e,Xz]);exact qg.mpr ⟨c⁻¹,Xe h2,by rw [hc,smul_smul,Xh h2,one_smul]⟩
 rw [(qw h1 ((qu hu h3).mpr (zU u v)) ((qu hv h3).mpr (wC u v))).symm,qu]
lemma cm {u v w:Vec3} {hu:u≠0} {hv:v≠0} {hw:w≠0} (h0:pm u hu≠pm v hv):(∃ m,inc (pm u hu) m/\inc (pm v hv) m/\inc (pm w hw) m)↔dot3 w (q8 u v)=0:=
 ⟨λ ⟨_,h1,h2,h3⟩ => (ij h0).mp (qw h0 h1 h2▸h3),λ h => ⟨_,RP2.zx h0,RP2.zw h0,(ij h0).mpr h⟩⟩
lemma ca (g:G3) (u v w:RP2):(∃ m,inc (qI g u) m/\inc (qI g v) m/\inc (qI g w) m)↔∃ m,inc u m/\inc v m/\inc w m:=
 ⟨fun ⟨m,h1,h2,h3⟩ => ⟨qR g⁻¹ m,by rwa [<- qD g,RP2.zM],by rwa [<- qD g,RP2.zM],by rwa [<- qD g,RP2.zM]⟩,
  λ ⟨m,h1,h2,h3⟩ => ⟨qR g m,(qD g _ _).mpr h1,(qD g _ _).mpr h2,(qD g _ _).mpr h3⟩⟩
lemma am (g h:G3) (p:RP2):qI (g*h) p=qI g (qI h p):=by
 conv_rhs => rw [show qI h p=pm (h.1.mulVec p.rep) (RP2.jL h p.rep_ne_zero) from rfl,RP2.kD]
 simp only [RP2.qI,Units.val_mul,mulVec_mulVec]
lemma al (g h:G3) (l:RP2):qR (g*h) l=qR g (qR h l):=by
 conv_rhs => rw [show qR h l=pm (h⁻¹.1.transpose.mulVec l.rep) (RP2.zR h l.rep_ne_zero) from rfl,RP2.kU]
 simp only [RP2.qR,mul_inv_rev,Units.val_mul,Matrix.transpose_mul,mulVec_mulVec]
lemma ak (g:G3) {u w:Vec3} {hu:u≠0} (hw:w≠0) {c:R} (hc:c≠0) (h:g.1.transpose.mulVec w=c•u):qR g (pm u hu)=pm w hw:=by
 rw [RP2.kU,qg];have h1:=Q9 (g⁻¹.1.transpose.mulVec ·) h;rw [mulVec_mulVec,<- Matrix.transpose_mul,g.mul_inv,Matrix.transpose_one,Matrix.one_mulVec,Matrix.mulVec_smul] at h1;exact ⟨c⁻¹,Xe hc,by rw [h1,smul_smul,Xh hc,one_smul]⟩
lemma ap (g h:G3) (p:RP2):qI (g⁻¹*h) (qI (h⁻¹*g) p)=p/\qI g p=qI h (qI (h⁻¹*g) p):=by
 have h1:qI (g⁻¹*h) (qI (h⁻¹*g) p)=p:=by rw [<- am,show (g⁻¹*h)*(h⁻¹*g)=1 by group];simp [RP2.qI,qT]
 exact ⟨h1,by conv_lhs => rw [<- h1];rw [<- am,show g*(g⁻¹*h)=h by group]⟩
lemma e0 {a b:R} (h:a=b):a=0↔b=0:=by rw [h]
lemma es {a b c:R} (h:a=b-c):a=0↔b=c:=by rw [h,Xb]
lemma me {S T:Type*} [CommRing S] [CommRing T] (f:S→+*T) (v:Fin 3->S) (P:Q6 (Fin 3) S):f (eval v P)=eval (f∘v) (map f P):=by
 induction P using MvPolynomial.induction_on with | C _ => simp | add _ _ a b => simp [a,b] | mul_X _ _ h => simp [h]
lemma ph {P:P3} {d:ℕ} (hP:P.IsHomogeneous (d+1)) (i:Fin 3):(pderiv i P).IsHomogeneous d:=λ m hm => by
 rw [coeff_pderiv] at hm;have h1:=hP fun h => hm (by rw [h,Xy]);rw [wt,Qg] at h1⊢;simp only [Finsupp.add_apply] at h1;fin_cases i<;>simp at h1<;>omega
def qv (a₂ a₄ a₆:Q3):WeierstrassCurve.Affine Q3:=⟨0,a₂,0,a₄,a₆⟩
abbrev sP (a b c:R):=(qv a b c).toProjective.polynomial
lemma swp (a b c:R):sP a b c=X 1^2*X 2-(X 0^3+C a*X 0^2*X 2+C b*X 0*X 2^2+C c*X 2^3):=by rw [sP,Projective.polynomial];simp [qv]
lemma swh (a b c:R):(sP a b c).IsHomogeneous 3:=by rw [swp];exact ((hP 1 2).mul (hX 2)).sub ((((hP 0 3).add (hM a (hP 0 2) (hX 2))).add (hM b (hX 0) (hP 2 2))).add (hC c (hP 2 3)))
lemma swe (a b c:R) (v:Vec3):eval v (sP a b c)=v 1^2*v 2-(v 0^3+a*v 0^2*v 2+b*v 0*v 2^2+c*v 2^3):=by rw [swp];simp
lemma zd (a₂ a₄ a₆ x y:Q3):(qv a₂ a₄ a₆).Equation x y↔y^2=x^3+a₂*x^2+a₄*x+a₆:=by rw [Affine.equation_iff];simp [qv]
lemma swn (a b c x y:R):(qv a b c).Nonsingular x y↔y^2=x^3+a*x^2+b*x+c/\(3*x^2+2*a*x+b≠0\/y≠0):=by
 rw [Affine.nonsingular_iff,zd];simp only [qv,Xy,sub_zero,ne_eq];exact and_congr_right fun _ => or_congr ⟨fun h e => h (by linarith),fun h e => h (by linarith)⟩ ⟨fun h e => h (by linarith),fun h e => h (by linarith)⟩
def qW {a₂ a₄ a₆:Q3}:(qv a₂ a₄ a₆).Point->RP2
 | .zero => RP2.mk ![0,1,0] (v1 0 0)
 | .some x y _ => RP2.mk ![x,y,1] (v2 x y)
@[local simp] private lemma wz {a b c:R}:qW (0:(qv a b c).Point)=pm ![0,1,0] (v1 0 0):=rfl
@[local simp] private lemma ws {a b c x y:R} (h:(qv a b c).Nonsingular x y):qW (Point.some x y h)=pm ![x,y,1] (v2 x y):=rfl
lemma zO {a₂ a₄ a₆:Q3}:Function.Injective (@qW a₂ a₄ a₆):=by
 rintro (_|⟨x,y,_⟩) (_|⟨u,v,_⟩) h
 · rfl
 · rcases qg.mp h with ⟨c,hc,e⟩;exact (hc (by simpa using (Q8 e 2).symm)).elim
 · rcases qg.mp h with ⟨_,_,e⟩;exact ((Xf:(1:R)≠0) (by simpa using Q8 e 2)).elim
 · have h1:x=u:=mc 2 0 h rfl rfl;have h2:y=v:=mc 2 1 h rfl rfl;subst h1;subst h2;rfl
lemma jJ {a₂ a₄ a₆:Q3} (P:(qv a₂ a₄ a₆).Point) :
  RP2.qf (qv a₂ a₄ a₆).toProjective.polynomial (qW P):=by
 cases P with
 | zero => rw [qW,zv (swh ..),swe];simp
 | some x y h => rw [qW,zv (swh ..),swe];have:=(zd ..).mp h.1;simp;linarith
lemma wrz {a b c:R} {r:RP2} (hr:qf (sP a b c) r) (hz:r.rep 2=0):r=qW (0:(qv a b c).Point):=by
 set v:=r.rep;have he:v 1^2*v 2-(v 0^3+a*v 0^2*v 2+b*v 0*v 2^2+c*v 2^3)=0:=by simpa [qf,swe] using hr
 have hx:v 0=0:=eq_zero_of_pow_eq_zero (n:=3) (by rw [hz] at he;linarith);have hy:v 1≠0:=fun e => r.rep_ne_zero (ve hx e hz)
 exact (mq r (Xe hy) (by simp [v,hx]) (by simp [v,Xh hy]) (by simp [v,hz])).symm
lemma wea {a b c:R} {r:RP2} (hr:qf (sP a b c) r) (hz:r.rep 2≠0):(r.rep 1/r.rep 2)^2=(r.rep 0/r.rep 2)^3+a*(r.rep 0/r.rep 2)^2+b*(r.rep 0/r.rep 2)+c:=by
 set v:=r.rep;have he:v 1^2*v 2-(v 0^3+a*v 0^2*v 2+b*v 0*v 2^2+c*v 2^3)=0:=(by simpa [qf,swe] using hr);dsimp [v] at he;field_simp [hz];linarith
lemma jT (a₂ a₄ a₆:Q3) {p₁ p₂:RP2}
   (h0:RP2.qf (qv a₂ a₄ a₆).toProjective.polynomial p₁)
   (h1:RP2.qf (qv a₂ a₄ a₆).toProjective.polynomial p₂)
   (h3:∀ P:(qv a₂ a₄ a₆).Point,qW P≠p₁)
   (h5:∀ P:(qv a₂ a₄ a₆).Point,qW P≠p₂):p₁=p₂:=by
 let W:=qv a₂ a₄ a₆;have hs:∀ p:RP2,qf (sP a₂ a₄ a₆) p->(∀ P:W.Point,qW P≠p)->∃ x:R,p=pm ![x,0,1] (v2 x 0)/\x^3+a₂*x^2+a₄*x+a₆=0/\3*x^2+2*a₂*x+a₄=0:=λ p hm h => by
  have hz:p.rep 2≠0:=λ e => h 0 (wrz hm e).symm;set x:=p.rep 0/p.rep 2;set y:=p.rep 1/p.rep 2;have he:y^2=x^3+a₂*x^2+a₄*x+a₆:=wea hm hz
  have hn:¬W.Nonsingular x y:=λ h' => h (.some x y h') (ma hz).symm;rw [swn] at hn;push Not at hn;obtain ⟨d1,hy⟩:=hn he
  exact ⟨x,ma' hz rfl hy,by rw [hy] at he;linarith,d1⟩
 obtain ⟨x,h2,f1,d1⟩:=hs p₁ h0 h3;obtain ⟨u,h4,f2,d2⟩:=hs p₂ h1 h5;suffices x=u by rw [h2,h4,this]
 by_contra hne;have:(x-u)^3=(x-u)*((3*x^2+2*a₂*x+a₄)+(3*u^2+2*a₂*u+a₄))-2*((x^3+a₂*x^2+a₄*x+a₆)-(u^3+a₂*u^2+a₄*u+a₆)):=by ring
 rw [f1,f2,d1,d2] at this;exact Xd 3 (Xa.mpr hne) (by linarith)
lemma wns {a b c x y:R} (h:(qv a b c).Nonsingular x y):(qv a b c).Nonsingular x (-y):=by rw [swn] at h⊢;exact ⟨by linear_combination h.1,h.2.imp id Xc.mpr⟩
lemma wu {a₂ a₄ a₆ x y:Q3} (h:(qv a₂ a₄ a₆).Nonsingular x y) :
 -(WeierstrassCurve.Affine.Point.some x y h)=WeierstrassCurve.Affine.Point.some x (-y) (wns h):=by rw [Point.neg_some];congr 1;simp [negY,qv]
lemma wf {a₂ a₄ a₆:Q3} {P Q:(qv a₂ a₄ a₆).Point} (h3:P≠Q) {r:RP2}
    (hr:RP2.qf (qv a₂ a₄ a₆).toProjective.polynomial r)
    (hinc:RP2.inc r (RP2.join (qW P) (qW Q) (λ h => h3 (zO h)))) :
    r=qW P\/r=qW Q\/r=qW (-(P+Q)):=by
 let W:=qv a₂ a₄ a₆;have h5:qW P≠qW Q:=λ h => h3 (zO h)
 have hv:∀ (x y:R) (h:W.Nonsingular x y),dot3 r.rep (q8 ![0,1,0] ![x,y,1])=0->r=qW (0:W.Point)\/r=qW (.some x y h)\/r=qW (-(.some x y h)):=λ x y h hd => by
  by_cases hz:r.rep 2=0
  · exact Qa (wrz hr hz)
  · rw [dc] at hd;set xr:=r.rep 0/r.rep 2;set yr:=r.rep 1/r.rep 2;have hx:xr=x:=by dsimp [xr];rw [div_eq_iff hz];linarith
    have hyr:=wea hr hz;have hb:=(zd ..).mp h.1;rw [<- hx] at hb;rcases X8.mp (by nlinarith:(yr-y)*(yr+y)=0) with e|e
    · exact Qb (Qa (ma' hz hx (by linarith)))
    · right;right;rw [wu];exact ma' hz hx (by linarith)
 rw [<- qT r] at hinc;rcases P with _|⟨x,y,h1⟩<;>rcases Q with _|⟨u,v,h2⟩
 · exact (h3 rfl).elim
 · exact (hv u v h2 ((ij h5).mp hinc)).imp id fun e => e.imp id fun e => by simpa only [<- Point.zero_def,XF] using e
 · have hd:=(ij h5).mp hinc;rw [j6,q0j,neg_eq_zero] at hd
   rcases hv x y h1 hd with e|e|e
   · exact Qb (Qa e)
   · exact Qa e
   · exact Qb (Qb (by simpa only [<- Point.zero_def,XE] using e))
 · have hd:=(ij h5).mp hinc
   by_cases hx:x=u
   · have hy:y=-v:=by
      have e1:=(zd ..).mp h1.1;have e2:=(zd ..).mp h2.1;rw [hx] at e1;rcases X8.mp (by nlinarith:(y-v)*(y+v)=0) with e|e
      · exfalso;apply h3;subst hx;congr 1;linarith
      · linarith
     have ha:Point.some x y h1+.some u v h2=0:=Point.add_of_Y_eq hx (by simp [negY,qv,hy])
     by_cases hz:r.rep 2=0
     · right;right;rw [ha,neg_zero];exact wrz hr hz
     · have hd':dot3 r.rep (q8 ![0,1,0] ![x,y,1])=0:=by
        rw [dc] at hd⊢;have h8:y-v≠0:=fun e => h3 (by subst hx;congr 1;linarith)
        linarith [(X8.mp (by rw [hx] at hd⊢;linear_combination hd:(y-v)*(r.rep 0-x*r.rep 2)=0)).resolve_left h8]
       rcases hv x y h1 hd' with e|e|e
       · right;right;rw [ha,neg_zero];exact e
       · exact Qa e
       · right;left;rw [wu] at e;rwa [show Point.some u v h2=.some x (-y) (wns h1) by subst hx;congr 1;linarith]
   · by_cases hz:r.rep 2=0
     · exfalso;rw [qT,wrz hr hz] at hinc;have h9:=(ij h5).mp hinc;rw [dc] at h9;simp at h9;exact hx (by linarith)
     · set xr:=r.rep 0/r.rep 2;set yr:=r.rep 1/r.rep 2;set l:=W.slope x u y v
       have hl:l=(y-v)/(x-u):=slope_of_X_ne hx;have h4:=Xa.mpr hx;have h6:yr=l*(xr-x)+y:=by rw [dc] at hd;rw [hl];dsimp [xr,yr];field_simp [hz,h4];linear_combination -hd
       have h7:(W.addPolynomial x y l).eval xr=0:=by rw [Affine.addPolynomial,Affine.polynomial,Affine.linePolynomial];simp [W,qv];rw [<- h6];linarith [wea hr hz]
       rw [Affine.addPolynomial_slope h1.1 h2.1 (λ h => hx h.1)] at h7
       simp only [Polynomial.eval_neg,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,neg_eq_zero,X8,Xb] at h7;rcases h7 with (h0|h0)|h0
       · left;exact ma' hz h0 (by change yr=y;rw [h6,h0];ring)
       · right;left;exact ma' hz h0 (by change yr=v;rw [h6,h0,hl];field_simp [h4];ring)
       · right;right;rw [Point.add_of_X_ne' hx,XJ];exact ma' hz h0 (by change yr=_;rw [h6,h0];rfl)
lemma ja (a₂ a₄ a₆:Q3) (S:Q7 (qv a₂ a₄ a₆).Point)
    (hS:∀ P∈S,3•P=0):S.card<=9:=by
 let W:=qv a₂ a₄ a₆;let p:R1:=Polynomial.C 3*Polynomial.X^4+Polynomial.C (4*a₂)*Polynomial.X^3+Polynomial.C (6*a₄)*Polynomial.X^2+Polynomial.C (12*a₆)*Polynomial.X+Polynomial.C (4*a₂*a₆-a₄^2);have h4:p.coeff 4=3:=by simp only [p,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_C,Polynomial.coeff_X];norm_num
 have hd:p.natDegree=4:=le_antisymm (by dsimp only [p];compute_degree!) (le_natDegree_of_ne_zero (by rw [h4];norm_num))
 have h0:p≠0:=fun h => by simp [h] at h4
 let xC:W.Point->R|.zero=>0|.some x _ _=>x
 have h9:∀ P∈S.erase 0,xC P∈p.roots.toFinset:=by
  rintro (_|⟨x,y,h⟩) hP
  · exact ((QO.mp hP).1 rfl).elim
  · have h3:Point.some x y h+.some x y h=-(.some x y h):=eq_neg_of_add_eq_zero_left (by simpa [three_nsmul,XD] using hS _ (QO.mp hP).2)
    have h5:y≠0:=fun hy => (QO.mp hP).1 (neg_eq_zero.mp<|by rw [<- h3];exact Point.add_self_of_Y_eq (by simp [negY,qv,hy]))
    have h7:y≠W.negY x y:=fun e => h5 (by simp [negY,W,qv] at e;linarith)
    rw [Point.add_self_of_Y_ne h7,wu] at h3;injection h3 with hxe _
    rw [addX,slope_of_Y_ne rfl h7] at hxe;simp [W,qv,negY] at hxe;rw [Qk,mem_roots h0,IsRoot];simp [xC,p];have ha:(3*x^2+2*a₂*x+a₄)^2=(3*x+a₂)*(4*y^2):=by have:=Q9 (·*(2*y)^2) hxe;field_simp [X7 Xg h5] at this;linarith
    linear_combination -4*(3*x+a₂)*((zd ..).mp h.1)-ha
 have h2:∀ x∈p.roots.toFinset,((S.erase 0).filter (λ P => xC P=x)).card<=2:=λ x _ => by
  rcases ((S.erase 0).filter (λ P => xC P=x)).eq_empty_or_nonempty with he|⟨_|⟨x0,y0,h0⟩,h6⟩
  · simp [he]
  · exact ((QO.mp (QG.mp h6).1).1 rfl).elim
  · refine (Qn (t:={Point.some x0 y0 h0,-Point.some x0 y0 h0}) ?_).trans card_le_two
    rintro (_|⟨x1,y1,h1⟩) h8
    · exact ((QO.mp (QG.mp h8).1).1 rfl).elim
    · have hx:x1=x0:=(QG.mp h8).2.trans (QG.mp h6).2.symm;subst hx
      have e0:=(zd ..).mp h0.1;have e1:=(zd ..).mp h1.1;rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show y1^2=y0^2 by linarith) with rfl|rfl
      · simp
      · exact QQ.mpr (Qb (QS.mpr (wu h0).symm))
 have hS_er:(S.erase 0).card<=8:=
  calc (S.erase 0).card<=∑ x∈p.roots.toFinset,((S.erase 0).filter (λ P => xC P=x)).card:=
    (Qn λ P hP => QV.mpr ⟨xC P,h9 P hP,QG.mpr ⟨hP,(rfl:xC P=xC P)⟩⟩).trans Qp
   _<=∑ _∈p.roots.toFinset,2:=QZ h2
   _<=p.natDegree*2:=by rw [X2,Xl];exact Nat.mul_le_mul_right 2 ((Multiset.toFinset_card_le _).trans (card_roots' p))
   _=8:=by rw [hd]
 have:=pred_card_le_card_erase (s:=S) (a:=0);omega
def zy {a₂ a₄ a₆:Q3} (P:(qv a₂ a₄ a₆).Point):RP2:=
 let Wp:=(qv a₂ a₄ a₆).toProjective
 match P with
 | .zero => RP2.mk ![0,0,1] (v2 0 0)
 | .some x y h =>
  RP2.mk ![eval ![x,y,1] Wp.polynomialX,eval ![x,y,1] Wp.polynomialY,eval ![x,y,1] Wp.polynomialZ] λ h0 => by
   have h3:eval ![x,y,1] Wp.polynomialX=0:=Q8 h0 0;have h2:eval ![x,y,1] Wp.polynomialY=0:=Q8 h0 1;rw [eval_polynomialX] at h3;rw [eval_polynomialY] at h2;simp [Wp,qv] at h3 h2;exact ((swn a₂ a₄ a₆ x y).mp h).2.elim (fun h1 => h1 (by linarith)) (· h2)
lemma zP {a₂ a₄ a₆:Q3} {P Q:(qv a₂ a₄ a₆).Point}
    (h1:P≠Q) (h2:2•P+Q=0) :
    RP2.join (qW P) (qW Q) (λ h => h1 (zO h))=zy P:=by
 symm;apply qw (λ h => h1 (zO h))
 · cases P with
   | zero => rw [qW,zy,qu];simp [dot3]
   | some x y h => rw [qW,zy,qu];simp [dot3,eval_polynomialX,eval_polynomialY,eval_polynomialZ,qv];linear_combination 3*((zd ..).mp h.1)
 · have hQ:Q=-(P+P):=eq_neg_of_add_eq_zero_right (by simpa [two_nsmul] using h2);subst hQ;cases P with
   | zero => exact (h1 (by change (0:(qv a₂ a₄ a₆).Point)=-(0+0);simp)).elim
   | some x y h =>
    by_cases hy:y=0
    · rw [Point.add_self_of_Y_eq (by simp [negY,qv,hy]),neg_zero,wz,zy,qu];simp [dot3,eval_polynomialY,qv,hy]
    · have h3:y≠(qv a₂ a₄ a₆).negY x y:=fun h0 => hy (by simp [negY,qv] at h0;linarith)
      have h4:(qv a₂ a₄ a₆).slope x x y y=(3*x^2+2*a₂*x+a₄)/(2*y):=by rw [slope_of_Y_ne rfl h3];simp [negY,qv];ring
      rw [Point.add_self_of_Y_ne' h3,XJ,ws,zy,qu,negAddY,addX,h4];simp only [dot3,eval_polynomialX,eval_polynomialY,eval_polynomialZ,qv,cons_val_zero,cons_val_one,Matrix.cons_val];field_simp [X7 Xg hy];linear_combination 24*y^3*((zd ..).mp h.1)
lemma wR {a₂ a₄ a₆:Q3}
   (hirr:Irreducible (qv a₂ a₄ a₆).toProjective.polynomial)
   (q:RP2) (S:Q7 (qv a₂ a₄ a₆).Point)
   (hS:∀ P∈S,RP2.inc q (zy P)):S.card<=6:=by
 set Wp:=(qv a₂ a₄ a₆).toProjective;let G:P3:=C (q.rep 0)*Wp.polynomialX+C (q.rep 1)*Wp.polynomialY+C (q.rep 2)*Wp.polynomialZ;have h1:G.IsHomogeneous 2:=((hC _ (ph (swh a₂ a₄ a₆) 0)).add (hC _ (ph (swh a₂ a₄ a₆) 1))).add (hC _ (ph (swh a₂ a₄ a₆) 2));have h2:G≠0:=λ h0 => by
  have q2:q.rep 2=0:=by have:=Q9 (eval ![0,1,0]) h0;simp [G,eval_polynomialX,eval_polynomialY,eval_polynomialZ,Wp,qv] at this;linarith
  have q0:q.rep 0=0:=by have:=Q9 (eval ![1,0,0]) h0;simp [G,eval_polynomialX,eval_polynomialY,Wp,qv,q2] at this;linarith
  have q1:q.rep 1=0:=by have:=Q9 (eval ![0,1,1]) h0;simp [G,eval_polynomialY,Wp,qv,q2,q0] at this;linarith
  exact q.rep_ne_zero (ve q0 q1 q2)
 have h3:¬Wp.polynomial∣G:=fun ⟨_,hQ⟩ => by obtain ⟨_,_,h⟩:=dm h1 h2 (swh a₂ a₄ a₆) hQ;omega
 rw [<- Ql S zO];refine wj Wp.polynomial G 3 2 (swh a₂ a₄ a₆) h1 hirr h2 h3 (S.image qW) (fun _ hp => by rcases QH.mp hp with ⟨P,_,rfl⟩;exact jJ P) fun _ hp => ?_
 rcases QH.mp hp with ⟨P,h4,rfl⟩;have hi:=hS P h4;cases P with
 | zero => rw [qW,zv h1];rw [zy,<- qT q,qu] at hi;simp [dot3] at hi;simp [G,eval_polynomialX,eval_polynomialY,Wp,qv,hi]
 | some x y h => rw [qW,zv h1];rw [zy,<- qT q,qu] at hi;simpa only [dot3,G,map_add,Xw,eval_C,cons_val_zero,cons_val_one,Matrix.cons_val] using hi
lemma pdl (M:M3) (i:Fin 3) (P:P3):pderiv i (ls M P)=∑ k:Fin 3,C (M k i)*ls M (pderiv k P):=by
 induction P using MvPolynomial.induction_on with
 | C _ => simp
 | add _ _ a b => simp only [map_add,a,b,mul_add,X3]
 | mul_X p j hp =>
  rw [Xw,Derivation.leibniz,hp,j7,map_sum,Fintype.sum_eq_single i fun l hl => by simp [pderiv_X_of_ne hl]]
  have h1:∀ k:Fin 3,C (M k i)*ls M (pderiv k (p*X j))=C (M k i)*ls M (pderiv k p)*ls M (X j)+(if k=j then C (M k i)*ls M p else 0):=λ k => by
   rw [Derivation.leibniz,Xl,Xl,map_add,Xw,Xw,pderiv_X];split_ifs with h
   · subst h;simp;ring
   · simp [h];ring
  simp_rw [h1,X3,<- X4,sum_ite_eq',QX,ite_true,j7];simp;ring
lemma eu {P:P3} {d:ℕ} (hP:P.IsHomogeneous d):∑ i:Fin 3,X i*pderiv i P=C (d:R)*P:=by
 ext m;rw [coeff_sum,coeff_C_mul];have ht:∀ i:Fin 3,coeff m (X i*pderiv i P)=(m i:R)*coeff m P:=λ i => by
  have hX:(X i:P3)=monomial (Finsupp.single i 1) 1:=rfl
  by_cases h0:m i=0
  · rw [h0,Nat.cast_zero,Xy,XA,hX,coeff_mul_monomial',if_neg fun h => by have:=h i;simp [h0] at this]
  · have hle:Finsupp.single i 1<=m:=λ j => by
     by_cases hj:j=i
     · subst hj;simp;omega
     · simp [hj]
    rw [XA,hX,coeff_mul_monomial',if_pos hle,coeff_pderiv];have ha:=tsub_add_cancel_of_le hle;rw [ha,show ((m-Finsupp.single i 1:Fin 3→₀ℕ) i:R)+1=(m i:R) by simpa using Q9 (fun f:Fin 3→₀ℕ => (f i:R)) ha,XG,XA]
 simp_rw [ht,<- X4]
 by_cases hc:coeff m P=0
 · simp [hc]
 · rw [<- Nat.cast_sum,<- wt,hP hc]
lemma pdc (i j:Fin 3) (P:P3):pderiv i (pderiv j P)=pderiv j (pderiv i P):=by
 ext m;simp only [coeff_pderiv];by_cases h:i=j
 · subst h;rfl
 · simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne h,Finsupp.single_eq_of_ne (Qc h),XE];rw [add_right_comm m (Finsupp.single i 1) (Finsupp.single j 1)];ring
def hs (F:P3):P3:=Matrix.det (Matrix.of λ i j:Fin 3 => pderiv i (pderiv j F))
lemma hsh {F:P3} (hF:F.IsHomogeneous 3):(hs F).IsHomogeneous 3:=by
 rw [hs,Matrix.det_apply];refine IsHomogeneous.sum _ _ _ λ s _ => ?_
 have h1:∀ i j:Fin 3,(pderiv i (pderiv j F)).IsHomogeneous 1:=λ i j => ph (ph hF j) i
 simpa [Units.smul_def,zsmul_eq_mul] using hC ((Equiv.Perm.sign s:ℤ):R) (by rw [Fin.prod_univ_three];simpa using ((h1 _ 0).mul (h1 _ 1)).mul (h1 _ 2))
lemma ehl (M:M3) (F:P3) (v:Vec3):eval v (hs (ls M F))=M.det^2*eval (M.mulVec v) (hs F):=by
 have h0:∀ (A:Matrix (Fin 3) (Fin 3) P3) (w:Vec3),eval w A.det=(A.map (eval w)).det:=λ A w => RingHom.map_det (eval w) A
 rw [hs,hs,h0,h0];have hm:(Matrix.of λ i j => pderiv i (pderiv j (ls M F))).map (eval v)=M.transpose*((Matrix.of λ i j => pderiv i (pderiv j F)).map (eval (M.mulVec v)))*M:=by
  ext i j;simp only [map_apply,of_apply,mul_apply,transpose_apply];have h1:pderiv i (pderiv j (ls M F))=∑ k:Fin 3,∑ l:Fin 3,C (M k j)*C (M l i)*ls M (pderiv l (pderiv k F)):=by
   rw [pdl M j F,map_sum];refine X1 rfl fun k _ => ?_;rw [pderiv_C_mul,pdl M i (pderiv k F),X5];exact X1 rfl fun _ _ => by ring
  rw [h1,map_sum];simp_rw [map_sum,Xw,eval_C,z6];refine X1 rfl fun _ _ => ?_;rw [X4];exact X1 rfl fun _ _ => by rw [pdc];ring
 rw [hm,det_mul,det_mul,det_transpose];ring
lemma rro (p:R1) (ho:Odd p.natDegree):∃ x:R,p.IsRoot x:=by
 by_contra h;push Not at h
 wlog hl:0<=p.leadingCoeff generalizing p
 · exact this (-p) (by rwa [Polynomial.natDegree_neg]) (fun y hy => h y (by simpa [IsRoot] using hy)) (by rw [Polynomial.leadingCoeff_neg];linarith)
 have h1:=Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (x:=0) (λ y hy => (h y hy).elim) hl
 have h2:=Polynomial.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg (x:=0) (λ y hy => (h y hy).elim) hl
 rw [Int.negOnePow_odd _ (by simpa)] at h2;norm_num at h2;linarith
lemma rh2 {U:P2} {d:ℕ} (hR:U.IsHomogeneous d) (ho:Odd d):∃ y z:R,(y≠0\/z≠0)/\eval ![y,z] U=0:=by
 by_cases h10:eval ![1,0] U=0
 · exact ⟨1,0,Qa Xf,h10⟩
 · have hd:(jQ U).natDegree=d:=le_antisymm (jG hR) (le_natDegree_of_ne_zero (q04 hR▸h10))
   obtain ⟨y,hy⟩:=rro (jQ U) (hd.symm▸ho);exact ⟨y,1,Qb Xf,by rwa [<- ky]⟩
lemma dC (P:C3) (hP:map jb P=P):∃ Q:P3,map fC Q=P:=by
 refine ⟨∑ m∈P.support,monomial m (coeff m P).re,?_⟩;ext m;rw [coeff_map,coeff_sum]
 by_cases hm:m∈P.support
 · rw [sum_eq_single m (fun _ _ h => by rw [coeff_monomial,if_neg h]) fun h => (h hm).elim,coeff_monomial,if_pos rfl]
   exact conj_eq_iff_re.mp (by simpa [coeff_map] using Q9 (coeff m) hP)
 · rw [sum_eq_zero fun _ hb => by rw [coeff_monomial,if_neg fun (e:_=m) => hm (e▸hb)],map_zero,notMem_support_iff.mp hm]
lemma dvC {A B:P3} (hB:B≠0) (h:map fC A∣map fC B):A∣B:=by
 have h1:∀ P:P3,map jb (map fC P)=map fC P:=fun P => by ext m;simp [coeff_map,fC,jb]
 rcases h with ⟨U,hU⟩;have h2:map fC A≠0:=fun e => hB (map_injective fC ofReal_injective (by simpa [fC,e] using hU))
 have h0:map jb U=U:=Xi h2 (by calc map fC A*map jb U=map jb (map fC A*U):=by rw [Xw,h1]
  _=map jb (map fC B):=by rw [<- hU]
  _=map fC B:=h1 B
  _=map fC A*U:=hU)
 obtain ⟨V,hV⟩:=dC U h0;exact ⟨V,map_injective fC ofReal_injective (by rw [Xw,hV];exact hU)⟩
lemma imC {F:P3} (hF:F.IsHomogeneous 3) (hirr:Irreducible F):Irreducible (map fC F):=by
 set FC:=map fC F;let cj:C3→+*C3:=map jb;have h8:FC≠0:=fun h => hirr.ne_zero (map_injective fC ofReal_injective (by simpa [FC] using h))
 have hd:∀ {Q:P3} {P:C3} {d:ℕ},map fC Q=P->P.IsHomogeneous d->Q.IsHomogeneous d:=fun hQ hP m hm => hP (by rw [<- hQ,coeff_map];exact fun e => hm (ofReal_injective (by simpa using e)))
 suffices hno:¬∃ L:C3,L.IsHomogeneous 1/\L≠0/\L∣FC by
  rcases wU (hF.map fC) h8 with h|⟨L,Q,h1,_,h0,_,hE⟩|⟨L,A,B,h1,_,_,h0,_,_,hE⟩
  · exact h
  · exact (hno ⟨L,h1,h0,Q,hE⟩).elim
  · exact (hno ⟨L,h1,h0,A*B,by dsimp only [FC];rw [hE,XB]⟩).elim
 rintro ⟨L,h2,h5,h6⟩;have h7:cj L∣FC:=by rcases h6 with ⟨U,hU⟩;exact ⟨cj U,by rw [<- Xw,<- hU];ext m;simp [cj,FC,coeff_map,fC,jb]⟩
 have h3:=h2.map jb;have h4:cj L≠0:=fun h => h5 (by ext m;simpa [cj,coeff_map,jb] using Q9 (coeff m) h)
 by_cases ha:L∣cj L
 · obtain ⟨m,hm⟩:=support_nonempty.mpr h5;set c:=coeff m L;have hc:c≠0:=mem_support_iff.mp hm;set L':=C c⁻¹*L
   have hcjL':cj L'=L':=by
    rcases ha with ⟨U,hU⟩;obtain ⟨dU,hl,_⟩:=dm h3 h4 h2 hU;have hn:dU=0:=by omega
    obtain ⟨a,hh⟩:=wd (hn▸hl);have hf:∀ s,coeff s (cj L)=a*coeff s L:=fun s => by simpa [cj,hh,XA L (C a),coeff_map,coeff_C_mul] using Q9 (coeff s) hU
    ext s;rw [show cj L'=C (jb c⁻¹)*cj L by simp [cj,L'],coeff_C_mul,coeff_C_mul,hf s,map_inv₀,
     show a=jb c/c by field_simp [hc];have:=hf m;simp only [cj,coeff_map] at this;linear_combination this.symm]
    field_simp [hc,show jb c≠0 by simpa [jb] using hc]
   obtain ⟨LR,hb⟩:=dC L' hcjL';exact nd1 hF hirr (hd hb (hC _ h2)) <|
    dvC hirr.ne_zero (by rw [hb];rcases h6 with ⟨U,hU⟩;exact ⟨C c*U,by change FC=_;rw [hU];dsimp [L'];rw [show C c⁻¹*L*(C c*U)=(C c⁻¹*C c)*(L*U) by ring,<- Xw,Xh hc,map_one,XH]⟩)
 · have h9:=zY (jM h2 h5) ha
   obtain ⟨QR,hg⟩:=dC (L*cj L) (by rw [Xw,show cj (cj L)=L by ext m;simp [cj,coeff_map,jb],XA])
   exact ndi hF hirr (hd hg (h2.mul h3)) (by omega) (by omega) (dvC hirr.ne_zero (hg.symm▸h9.mul_dvd h6 h7))
set_option maxHeartbeats 400000 in
lemma exi {F:P3} (hF:F.IsHomogeneous 3) (hirr:Irreducible F):∃ v:Vec3,v≠0/\eval v F=0/\eval v (hs F)=0:=by
 set H:=hs F;have hl:=hsh hF
 by_cases hdvd:F∣H
 · obtain ⟨a,b,_,c,_,_,d,_,_,_,v5⟩:=h3e F hF;obtain ⟨y,z,ha,h0⟩:=rh2 (h3b a b c d (0:Fin 2) 1) (by decide:Odd 3);rcases hdvd with ⟨Q,hQ⟩
   have hv:eval ![y,z,0] F=0:=by simpa [v5] using h0
   exact ⟨![y,z,0],fun h => ha.elim (· (Q8 h 0)) (· (Q8 h 1)),hv,by rw [hQ,Xw,hv,Xy]⟩
 · set FC:=map fC F;set HC:=map fC H;have hn:=imC hF hirr;have ho:H≠0:=λ h => hdvd (h▸dvd_zero F)
   have ht:¬FC∣HC:=λ h => hdvd (dvC ho h);have hcp':=zY hn ht
   let P:ℕ->Prop:=λ k => ∃ S:Q7 (Fin 3->Z),S.card=k/\(∀ v∈S,v≠0/\eval v FC=0/\eval v HC=0)/\∀ u∈S,∀ v∈S,u≠v->∀ c:Z,u≠c•v
   set km:=Nat.findGreatest P 9;obtain ⟨S,hK,h1,hi⟩:=Nat.findGreatest_spec (P:=P) (m:=0) (Nat.zero_le _) ⟨∅,rfl,by simp,by simp⟩
   have hm:∀ w:Fin 3->Z,w≠0->eval w FC=0->eval w HC=0->∃ u∈S,∃ c:Z,w=c•u:=λ w h5 h6 h7 => by
    by_contra hno;push Not at hno
    have t1:∀ v∈insert w S,v≠0/\eval v FC=0/\eval v HC=0:=λ v hv => (QQ.mp hv).elim (·▸⟨h5,h6,h7⟩) (h1 v)
    have t2:∀ u∈insert w S,∀ v∈insert w S,u≠v->∀ c:Z,u≠c•v:=λ u hu v hv h3 c hc => by
     rcases QQ.mp hu with rfl|h2<;>rcases QQ.mp hv with rfl|h4
     · exact h3 rfl
     · exact hno v h4 c hc
     · have h8:c≠0:=fun e => (h1 u h2).1 (by rw [hc,e,Xz]);exact hno u h2 c⁻¹ (by rw [hc,smul_smul,Xh h8,one_smul])
     · exact hi u h2 v h4 h3 c hc
    have hw:(insert w S).card=km+1:=by rw [Qs fun h => hno w h 1 (by simp),hK]
    have hle:km+1<=9:=hw▸kC FC HC 3 3 (hF.map fC) (hl.map fC) hn.ne_zero (λ h => ht (h▸dvd_zero FC)) hcp' _ (λ v hv => (t1 v hv).1) t2 (λ v hv => (t1 v hv).2.1) (λ v hv => (t1 v hv).2.2)
    have:=Nat.le_findGreatest (P:=P) hle ⟨insert w S,hw,t1,t2⟩;omega
   let ps:=(S×ˢS).filter λ p => p.1≠p.2
   let la:(Fin 3->Z)×(Fin 3->Z)->P3:=λ p => let w:=zX p.1 p.2;if (λ i => (w i).re)≠0 then jC (λ i => (w i).re) else jC (λ i => (w i).im)
   let Q:P3:=X 0*F*H*∏ p∈ps,la p;have hI:Q≠0:=X7 (X7 (X7 (X_ne_zero 0) hirr.ne_zero) ho) <|
    prod_ne_zero_iff.mpr λ p hp => by
     rcases QG.mp hp with ⟨hY,h3⟩;rcases QU.mp hY with ⟨hu,hv⟩
     have hO:=w6 (h1 _ hu).1 (λ c hc => hi _ hv _ hu h3.symm c hc)
     dsimp only [la];split_ifs with hre
     · exact jp hre
     · exact jp fun him => hO (funext fun i => Complex.ext (by simpa using Q8 (not_not.mp hre) i) (by simpa using Q8 him i))
   obtain ⟨c,hc⟩:=zS hI;have h8:c 0≠0:=fun h => hc (by simp [Q,h])
   have hS:∀ u∈S,∀ v∈S,u≠v->∑ i:Fin 3,zX u v i*fC (c i)≠0:=λ u hu v hv h3 h0 => by
    apply hc;simp only [Q,Xw,map_prod];have hL:eval c (la (u,v))=0:=by
     dsimp only [la];split_ifs<;>rw [jt]
     · simpa [fC] using Q9 Complex.re h0
     · simpa [fC] using Q9 Complex.im h0
    rw [prod_eq_zero (QG.mpr ⟨QU.mpr ⟨hu,hv⟩,h3⟩) hL,Xx]
   let g:=g3 (c 0) 0 0 (c 1) 1 0 (c 2) 0 1 (by simpa using h8)
   have hh:g.1.mulVec ![1,0,0]=c:=by rw [gm];ext i;fin_cases i<;>simp
   set F':=ls g.1 F;set H':=ls g.1 H;have hF':=lsh g hF;have hH':=lsh g hl;obtain ⟨y0,z0,ha,hR⟩:=rh2 (wG hF' hH') (by decide:Odd 9)
   let p1:R1:=(finSuccEquiv R 2 F').map (eval ![y0,z0]);let p2:R1:=(finSuccEquiv R 2 H').map (eval ![y0,z0]);have hA:∀ {U:P3},U.IsHomogeneous 3->eval ![1,0,0] U≠0->((finSuccEquiv R 2 U).map (eval ![y0,z0])).natDegree=3:=λ hUh hU1 =>
    le_antisymm (natDegree_map_le.trans (wH hUh)) (le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map,w5 hUh];simpa using hU1))
   have v6:=hA hF' fun h => hc (by rw [z6,hh] at h;simp [Q,h])
   have hN:=hA hH' fun h => hc (by rw [z6,hh] at h;simp [Q,H,h])
   have hG:¬IsCoprime p1 p2:=(resultant_eq_zero_iff.mp<|by rw [v6,hN];dsimp [p1,p2];rw [resultant_map_map];exact hR).2
   let d:=EuclideanDomain.gcd p1 p2;have hZ:=EuclideanDomain.gcd_dvd_left p1 p2;have hJ:=EuclideanDomain.gcd_dvd_right p1 p2;have v3:¬IsUnit d:=fun hU => hG<|by rcases hU.exists_right_inv with ⟨u,hu⟩;exact ⟨u*gcdA p1 p2,u*gcdB p1 p2,by linear_combination u*(gcd_eq_gcd_ab p1 p2).symm+hu⟩
   obtain ⟨x0,hD⟩:=IsAlgClosed.exists_root (d.map fC) (by rw [degree_map];exact mt isUnit_iff_degree_eq_zero.mpr v3)
   have hV:∀ U:P3,map fC (ls g.1 U)=zD (g.1.map fC) (map fC U):=λ U => by
    induction U using MvPolynomial.induction_on with | C _ => simp | add _ _ a b => simp [a,b] | mul_X _ _ a => simp [a,j7]
   have v4:∀ (U:P3) (z:Z),Polynomial.eval z (((finSuccEquiv R 2 (ls g.1 U)).map (eval ![y0,z0])).map fC)=eval ((g.1.map fC).mulVec ![z,fC y0,fC z0]) (map fC U):=λ U z => by
    rw [<- z6,<- hV];generalize ls g.1 U=V
    induction V using MvPolynomial.induction_on with
    | C a => rw [show finSuccEquiv R 2 (C a)=Polynomial.C (C a) by simpa using (finSuccEquiv R 2).commutes a];simp
    | add _ _ a b => simp [a,b]
    | mul_X _ i a =>
     simp only [Xw,Polynomial.map_mul,Polynomial.eval_mul,a];congr 1;fin_cases i
     · simp [finSuccEquiv_X_zero]
     · rw [show (⟨1,by omega⟩:Fin 3)=Fin.succ 0 from rfl,finSuccEquiv_X_succ];simp
     · rw [show (⟨2,by omega⟩:Fin 3)=Fin.succ 1 from rfl,finSuccEquiv_X_succ];simp
   let w:Fin 3->Z:=![fC (c 0)*x0,fC (c 1)*x0+fC y0,fC (c 2)*x0+fC z0];let wb:Fin 3->Z:=jb∘w;have hW:(g.1.map fC).mulVec ![x0,fC y0,fC z0]=w:=by
    let M:M3:=![![c 0,0,0],![c 1,1,0],![c 2,0,1]];change (M.map fC).mulVec ![x0,fC y0,fC z0]=_;ext i;fin_cases i<;>(simp only [Matrix.mulVec,dotProduct,Qg,map_apply];simp [M,w])
   have hr:∀ {U:P3},d∣(finSuccEquiv R 2 (ls g.1 U)).map (eval ![y0,z0])->eval w (map fC U)=0:=fun ⟨_,hq⟩ => by rw [<- hW,<- v4 _ x0,hq,Polynomial.map_mul,Polynomial.eval_mul,hD,Xy]
   have h6:=hr hZ;have h7:=hr hJ;have hf:∀ U:P3,eval wb (map fC U)=jb (eval w (map fC U)):=fun U => by rw [me jb w (map fC U),MvPolynomial.map_map];congr 1;ext m;simp [coeff_map,fC,jb]
   have hb:wb=![fC (c 0)*jb x0,fC (c 1)*jb x0+fC y0,fC (c 2)*jb x0+fC z0]:=by ext i;fin_cases i<;>simp [wb,w,fC,jb]
   have h5:w≠0:=λ h0 => by
    have hx:x0=0:=(by simpa [w,fC] using Q8 h0 0:c 0=0\/x0=0).resolve_left h8
    exact ha.elim (fun h => h (ofReal_injective (by simpa [w,hx,fC] using Q8 h0 1))) (fun h => h (ofReal_injective (by simpa [w,hx,fC] using Q8 h0 2)))
   have hB:wb≠0:=λ h0 => h5 (funext λ i => (map_eq_zero jb).mp (Q8 h0 i))
   have hE:x0=jb x0:=by
    by_contra hnx;obtain ⟨u,uS,cu,h2⟩:=hm w h5 h6 h7;obtain ⟨v,vS,cv,h4⟩:=hm wb hB (by rw [hf F,h6,map_zero]) (by rw [hf H,h7,map_zero])
    have cu0:cu≠0:=fun e => h5 (by rw [h2,e,Xz]);have cv0:cv≠0:=fun e => hB (by rw [h4,e,Xz])
    have hT:u≠v:=λ heq => by
     subst heq;set k:=cu*cv⁻¹;have hd:w=k•wb:=by rw [h2,h4,smul_smul,XB,Xh cv0,XG]
     have e0:x0=k*jb x0:=Xi (show fC (c 0)≠0 by simpa [fC] using h8) (by have:=Q8 hd 0;rw [hb] at this;simpa [w,mul_left_comm] using this)
     have hk:k=1:=by
      rcases ha with hy|hz
      · have:=Q8 hd 1;rw [hb] at this;simp only [w,cons_val_one,cons_val_zero,Qh,Xl] at this
        exact mul_right_cancel₀ (show fC y0≠0 by simpa [fC] using hy) (by linear_combination fC (c 1)*e0-this)
      · have:=Q8 hd 2;rw [hb] at this;simp only [w,Matrix.cons_val,Qh,Xl] at this
        exact mul_right_cancel₀ (show fC z0≠0 by simpa [fC] using hz) (by linear_combination fC (c 2)*e0-this)
     rw [hk,XH] at e0;exact hnx e0
    have hc0':∑ i:Fin 3,zX w wb i*fC (c i)=0:=(X8.mp<|by
     rw [X5];have:∀ i:Fin 3,(x0-jb x0)*(zX w wb i*fC (c i))=zX w wb i*(w i-wb i):=fun i => by fin_cases i<;>(simp [w,wb,jb,fC];ring)
     simp_rw [this,mul_sub,sum_sub_distrib,kZ,kV,XI]).resolve_left (Xa.mpr hnx)
    rw [show zX w wb=(cu*cv)•zX u v by rw [h2,h4];ext i;fin_cases i<;>(simp [zX];ring)] at hc0'
    exact hS u uS v vS hT<|(X8.mp (by rw [X5];simpa [XB] using hc0')).resolve_left (X7 cu0 cv0)
   have hH:x0=fC x0.re:=(conj_eq_iff_re.mp hE.symm).symm;let v0:Vec3:=![c 0*x0.re,c 1*x0.re+y0,c 2*x0.re+z0];have hg:w=fC∘v0:=by ext i;fin_cases i<;>(simp [w,v0];exact Qa hH)
   have h9:∀ U:P3,eval w (map fC U)=0->eval v0 U=0:=fun U h => ofReal_injective (by change fC (eval v0 U)=fC 0;rw [me,<- hg,h,map_zero])
   exact ⟨v0,fun h0 => h5 (by rw [hg,h0];ext i;simp [fC]),h9 F h6,h9 H h7⟩
lemma eg2 (v:Vec3) (hv:v≠0):∃ g:G3,g.1.mulVec ![0,0,1]=v:=by
 have:v 0≠0\/v 1≠0\/v 2≠0:=by by_contra h;push Not at h;exact hv (ve h.1 h.2.1 h.2.2)
 rcases this with h|h|h
 · exact ⟨g3 0 0 (v 0) 1 0 (v 1) 0 1 (v 2) (by simpa using h),by rw [gm];ext i;fin_cases i<;>simp⟩
 · exact ⟨g3 1 0 (v 0) 0 0 (v 1) 0 1 (v 2) (by simpa using h),by rw [gm];ext i;fin_cases i<;>simp⟩
 · exact ⟨g3 1 0 (v 0) 0 1 (v 1) 0 0 (v 2) (by simpa using h),by rw [gm];ext i;fin_cases i<;>simp⟩
lemma fw {F:P3} (hF:F.IsHomogeneous 3) (hirr:Irreducible F) (g:G3) (a b c k:R) (hk:k≠0) (h0:ls g.1 F=C k*sP a b c):
 ∃ (g':G3) (a' b' c':R),Irreducible (sP a' b' c')/\∀ p:RP2,qf F p↔qf (sP a' b' c') (qI g' p):=⟨g⁻¹,a,b,c,iC g hk hirr h0,vC hF g hk h0⟩
lemma nb3 (c0 c1 c2 c3:R):¬Irreducible (C c0*X (0:Fin 3)^3+C c1*X 0^2*X 1+C c2*X 0*X 1^2+C c3*X 1^3):=λ hi => by
 have hh:=h3b c0 c1 c2 c3 (0:Fin 3) 1
 by_cases hc0:c0=0
 · exact nd1 hh hi (hX 1) ⟨C c1*X 0^2+C c2*X 0*X 1+C c3*X 1^2,by subst hc0;simp;ring⟩
 · let p:R1:=Polynomial.C c0*Polynomial.X^3+Polynomial.C c1*Polynomial.X^2+Polynomial.C c2*Polynomial.X+Polynomial.C c3
   have hd:p.natDegree=3:=le_antisymm (by dsimp only [p];compute_degree!) (le_natDegree_of_ne_zero (by simp [p,Polynomial.coeff_X_pow,hc0]))
   obtain ⟨r,hr⟩:=rro p (hd.symm▸(by decide:Odd 3));simp [IsRoot,p] at hr
   exact nd1 hh hi ((hX 0).sub (hC r (hX 1))) ⟨C c0*X 0^2+C (c0*r+c1)*X 0*X 1+C (c0*r^2+c1*r+c2)*X 1^2,pe fun x y z => by simp;linear_combination hr*y^3⟩
set_option maxHeartbeats 800000 in
theorem wF (C_crv:IrredCurve) (h3:C_crv.deg=3) :
    ∃ (g:GL (Fin 3) Q3) (a₂ a₄ a₆:Q3),
      Irreducible (qv a₂ a₄ a₆).toProjective.polynomial /\
      ∀ p:RP2,C_crv.mem p↔RP2.qf (qv a₂ a₄ a₆).toProjective.polynomial (RP2.qI g p):=by
 set F:=C_crv.poly;have hF:F.IsHomogeneous 3:=by simpa [F,h3] using C_crv.hhom
 have hirr:=C_crv.hirr
 by_cases hsing:∃ v:Vec3,v≠0/\eval v (pderiv 0 F)=0/\eval v (pderiv 1 F)=0/\eval v (pderiv 2 F)=0
 · obtain ⟨v0,hb,p0,p1,p2⟩:=hsing;obtain ⟨g1,hO⟩:=eg2 v0 hb
   set G:=ls g1.1 F;have h8:G.IsHomogeneous 3:=lsh g1 hF;have hd:Irreducible G:=li g1 hirr;have hy:∀ i:Fin 3,eval ![0,0,1] (pderiv i G)=0:=fun i => by rw [pdl,map_sum];exact sum_eq_zero fun k _ => by rw [Xw,eval_C,z6,hO];fin_cases k<;>simp [p0,p1,p2]
   have hl:eval ![0,0,1] G=0:=by have he:=Q9 (eval ![0,0,1]) (eu h8);rw [Qg] at he;simp only [map_add,Xw,eval_X,eval_C,hy,Xx,XE] at he;norm_num at he;linarith
   obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,h5⟩:=h3e G h8;have v4:a9=0:=by simpa [h5] using hl
   have hS:a5=0:=by have:=hy 0;rw [h5] at this;simpa using this
   have hN:a8=0:=by have:=hy 1;rw [h5] at this;simpa using this
   rw [v4,hS,hN] at h5;have hQn:a2≠0\/a4≠0\/a7≠0:=by by_contra h0;push Not at h0;rw [h0.1,h0.2.1,h0.2.2] at h5;simp only [map_zero,Xy,XE] at h5;exact nb3 a0 a1 a3 a6 (h5▸hd)
   have v8:∃ gA:G3,∃ q0 q1 q2 b0 b1 b2 b3:R,q2≠0/\ls gA.1 G=(C q0*X 0^2+C q1*X 0*X 1+C q2*X 1^2)*X 2+C b0*X 0^3+C b1*X 0^2*X 1+C b2*X 0*X 1^2+C b3*X 1^3:=by
    by_cases h7:a7≠0
    · exact ⟨1,a2,a4,a7,a0,a1,a3,a6,h7,by rw [show (1:G3).1=1 from rfl,ls,jI,AlgHom.id_apply,h5];simp;ring⟩
    · push Not at h7;by_cases h2:a2≠0
      · exact ⟨g3 0 1 0 1 0 0 0 0 1,a7,a4,a2,a6,a3,a1,a0,h2,l3 fun x y z => by simp [h5];ring⟩
      · push Not at h2;have h4:a4≠0:=by tauto
        exact ⟨g3 1 1 0 0 1 0 0 0 1,0,a4,a4,a0,3*a0+a1,3*a0+2*a1+a3,a0+a1+a3+a6,h4,l3 fun x y z => by simp [h5,h2,h7];ring⟩
   obtain ⟨gA,q0,q1,q2,b0,b1,b2,b3,hg,hZ⟩:=v8;set a:=q1/(2*q2);let g2:=gA*g3 1 0 0 (-a) 1 0 0 0 1;set D:=(q0-q1^2/(4*q2))/q2;set c0:=(b0-b1*a+b2*a^2-b3*a^3)/q2;set c1:=(b1-2*b2*a+3*b3*a^2)/q2;set c2:=(b2-3*b3*a)/q2;set c3:=b3/q2;set G2:P3:=(X 1^2+C D*X 0^2)*X 2+C c0*X 0^3+C c1*X 0^2*X 1+C c2*X 0*X 1^2+C c3*X 1^3;have hx:ls g2.1 G=C q2*G2:=by rw [<- lm,hZ];exact l3 fun x y z => by simp [G2,a,D,c0,c1,c2,c3];field_simp [hg];ring
   have hu:=iC g2 hg hd hx;have hp:G2.IsHomogeneous 3:=fun m hm => (hx▸lsh g2 h8) (by rw [coeff_C_mul];exact X7 hg hm)
   let fw2 (g':G3) (a b c k:R) (hk:k≠0) (he:ls g'.1 G2=C k*sP a b c):=
    fw hF hirr (g1*g2*g') a b c (q2*k) (X7 hg hk) (by rw [<- lm,<- lm];change ls g'.1 (ls g2.1 G)=_;rw [hx,Xw,kP,he,Xw,XB])
   rcases lt_trichotomy D 0 with hDn|hD|hG
   · set s:=sqrt (-D);have hV:0<s:=sqrt_pos.mpr (by linarith);have hs:=ne_of_gt hV;have hK:D=-s^2:=by linarith [sq_sqrt (show 0<=-D by linarith)]
     set u:=1/(2*s);let ga:=g3 u u 0 (1/2) (-(1/2)) 0 0 0 (-1) (by ring_nf;dsimp [u];positivity)
     set d0:=c0*u^3+c1*u^2/2+c2*u/4+c3/8;set d1:=3*c0*u^3+c1*u^2/2-c2*u/4-3*c3/8;set d2:=3*c0*u^3-c1*u^2/2-c2*u/4+3*c3/8;set d3:=c0*u^3-c1*u^2/2+c2*u/4-c3/8;have h9:ls ga.1 G2=X 0*X 1*X 2+C d0*X 0^3+C d1*X 0^2*X 1+C d2*X 0*X 1^2+C d3*X 1^3:=l3 fun x y z => by simp [G2,u,d0,d1,d2,d3,hK];field_simp [hs];ring
     let gb:=g3 1 0 0 0 1 0 (-d1) (-d2) 1;set G4:P3:=X 0*X 1*X 2+C d0*X 0^3+C d3*X 1^3;have hr:ls gb.1 (ls ga.1 G2)=G4:=by rw [h9];exact l3 fun x y z => by simp [G4];ring
     have hI:Irreducible G4:=hr▸li gb (li ga hu);have hJ:G4.IsHomogeneous 3:=hr▸lsh gb (lsh ga hp);have hh:d0≠0:=fun h => nd1 hJ hI (hX 1) ⟨X 0*X 2+C d3*X 1^2,by dsimp [G4];rw [h];simp;ring⟩
     have hq:d3≠0:=fun h => nd1 hJ hI (hX 0) ⟨X 1*X 2+C d0*X 0^2,by dsimp [G4];rw [h];simp;ring⟩
     obtain ⟨t,ht⟩:=rro (Polynomial.X^3-Polynomial.C (d3/d0):R1) (by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]<;>simp;decide)
     simp [IsRoot,Xb] at ht;have h6:t≠0:=fun h => X9 hq hh (by rw [<- ht,h];norm_num)
     have hd3':d3=d0*t^3:=by rw [ht,Xk _ hh]
     let gc:=g3 (-t/2) t 0 ((-1:R)/2) (-1) 0 (-3*d3/t) 0 (-d3/t) (fun h => X7 h6 hq (by field_simp [h6] at h;linear_combination -h/2))
     exact fw2 (ga*gb*gc) (1/4) 0 0 d3 hq (by rw [<- lm,<- lm,hr];exact l3 fun x y z => by simp [G4,swe,hd3'];field_simp [h6,hh];ring)
   · have ha:c0≠0:=fun h => nd1 hp hu (hX 1) ⟨X 1*X 2+C c1*X 0^2+C c2*X 0*X 1+C c3*X 1^2,by dsimp [G2];rw [h,hD];simp;ring⟩
     set t:=c1/(3*c0);exact fw2 (g3 1 (-t) 0 0 1 0 (3*c0*t^2-c2) (-2*c0*t^3+c2*t-c3) (-c0) (by simpa using ha)) 0 0 0 (-c0) (Xc.mpr ha) (l3 fun x y z => by simp [G2,swe,t,hD];field_simp [ha];ring)
   · set s:=sqrt D;have hs:s≠0:=sn hG;have v5:D=s^2:=(sq_sqrt hG.le).symm;set d0:=c0/s^3;set d1:=c1/s^2;set d2:=c2/s;set d3:=c3
     let ga:=g3 (1/s) 0 0 0 1 0 (-d2) (-d3) 1 (by simpa using hs);set a':=d0-d2;set b':=d1-d3
     have h9:ls ga.1 G2=(X 0^2+X 1^2)*X 2+C a'*X 0^3+C b'*X 0^2*X 1:=l3 fun x y z => by simp [G2,d0,d1,d2,d3,a',b',v5];field_simp [hs];ring
     have v6:a'≠0\/b'≠0:=by by_contra h0;push Not at h0;exact nd1 (h9▸lsh ga hp) (h9▸li ga hu) (hX 2) ⟨X 0^2+X 1^2,by rw [h0.1,h0.2];simp;ring⟩
     obtain ⟨u,v,v3,hW⟩:=rh2 (h3b b' (-(3*a')) (-(3*b')) a' (0:Fin 2) 1) (by decide:Odd 3)
     simp only [map_add,Xw,map_pow,eval_C,eval_X,cons_val_zero,cons_val_one] at hW;have hz:0<u^2+v^2:=v3.elim (fun _ => by positivity) (fun _ => by positivity)
     set r:=sqrt (u^2+v^2);have hA:r≠0:=sn hz;have hr2:r^2=u^2+v^2:=sq_sqrt hz.le;set cc:=u/r;set ss:=v/r;have h1:cc^2+ss^2=1:=by dsimp [cc,ss];field_simp [hA];linarith
     have h0:b'*(cc^3-3*cc*ss^2)+a'*(ss^3-3*cc^2*ss)=0:=by dsimp [cc,ss];field_simp [hA];linarith
     set rr:=a'*(cc^3-3*cc*ss^2)-b'*(ss^3-3*cc^2*ss);have hr':rr≠0:=fun e => by have hQ:rr^2+(b'*(cc^3-3*cc*ss^2)+a'*(ss^3-3*cc^2*ss))^2=(a'^2+b'^2)*(cc^2+ss^2)^3:=(by ring);rw [e,h0,h1] at hQ;have:0<a'^2+b'^2:=v6.elim (fun _ => by positivity) (fun _ => by positivity);linarith
     set uu:=3*a'*cc*ss^2+b'*ss*(ss^2-2*cc^2);set vv:=-a'*ss^3+b'*ss^2*cc;let gb:=g3 (-cc) (-ss) 0 (-ss) cc 0 uu (-vv) rr (fun h => hr' (by linear_combination -h-rr*h1))
     exact fw2 (ga*gb) (-1) 0 0 rr hr' (by rw [<- lm,h9];exact l3 fun x y z => by simp [swe];linear_combination (rr*(x^2*z+y^2*z)+(uu*x-vv*y)*(x^2+y^2))*h1+x^2*y*h0)
 · push Not at hsing;obtain ⟨v0,hb,hB,hY⟩:=exi hF hirr
   set t:Vec3:=λ i => eval v0 (pderiv i F);have h6:t≠0:=λ h => hsing v0 hb (Q8 h 0) (Q8 h 1) (Q8 h 2)
   have hL:dot3 t v0=0:=by have he:=Q9 (eval v0) (eu hF);rw [Qg] at he;simp only [map_add,Xw,eval_X,eval_C,hB,Xx] at he;dsimp only [dot3,t];linarith
   set w0:=q8 t v0;have hT:w0≠0:=fun h0 => by obtain ⟨c,hc⟩:=(qq h6).mp h0;have ha:c=0:=(X8.mp (by rw [<- zN,<- hc];exact hL)).resolve_right (fun h => h6 (za.mp h));exact hb (by rw [hc,ha,Xz])
   let g1:=g3 (w0 0) (v0 0) (t 0) (w0 1) (v0 1) (t 1) (w0 2) (v0 2) (t 2) (fun h => hT (za.mp (by simp [dot3,w0,q8] at h⊢;linear_combination -h)))
   have hf:g1.1.mulVec ![0,1,0]=v0:=by rw [gm];ext i;fin_cases i<;>simp
   set G:=ls g1.1 F;have h8:G.IsHomogeneous 3:=lsh g1 hF;have hd:Irreducible G:=li g1 hirr;have hl:eval ![0,1,0] G=0:=by rw [z6,hf];exact hB
   have hU:eval ![0,1,0] (pderiv 0 G)=0:=by rw [pdl,map_sum,Qg];simp only [Xw,eval_C,z6,hf];have:=zU t v0;simp [dot3,t,g1,gv] at this⊢;linear_combination this
   have v7:eval ![0,1,0] (pderiv 2 G)≠0:=fun h => by rw [pdl,map_sum,Qg] at h;simp only [Xw,eval_C,z6,hf] at h;exact h6 (za.mp (by simp [dot3,t,g1,gv] at h⊢;linear_combination h))
   have ho:eval ![0,1,0] (hs G)=0:=by rw [ehl,hf,hY,Xx]
   obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,h5⟩:=h3e G h8;have hH:a6=0:=by simpa [h5] using hl
   have hE:a3=0:=by have:=hU;rw [h5] at this;simpa using this
   have hw:a7≠0:=fun h0 => v7 (by rw [h5];simp [h0])
   have hR:a1=0:=by simp only [hs,det_fin_three,of_apply,map_add,map_sub,Xw] at ho;rw [h5,hH,hE] at ho;simp [hw] at ho;linarith
   rw [hH,hE,hR] at h5;have hn:a0≠0:=fun h0 => nd1 h8 hd (hX 2) ⟨C a2*X 0^2+C a4*X 0*X 1+C a5*X 0*X 2+C a7*X 1^2+C a8*X 1*X 2+C a9*X 2^2,by rw [h5,h0];simp;ring⟩
   set b1:=a4/(2*a7);set b2:=a8/(2*a7);set sc:=-a0/a7;let g2:=g3 1 0 0 (-b1) 1 (-b2*sc) 0 0 sc (by simpa [sc] using X9 (Xc.mpr hn) hw)
   refine fw hF hirr (g1*g2) ((a2-a4^2/(4*a7))*sc/a0) ((a5-a4*a8/(2*a7))*sc^2/a0) ((a9-a8^2/(4*a7))*sc^3/a0) (-a0) (Xc.mpr hn) ?_
   rw [<- lm];change ls g2.1 G=_;exact l3 fun x y z => by simp [h5,swe,b1,b2,sc];field_simp [hw,hn];ring
abbrev P:=Real.pi
def qV:Q6 (Fin 3) Q3:=X 0^2+X 1^2 - X 2^2
lemma wD:qV.IsHomogeneous 2:=((hP 0 2).add (hP 1 2)).sub (hP 2 2)
def z8:RP2:=RP2.mk ![0,0,1] (v2 0 0)
lemma ci (q:RP2):qf qV q↔q.rep 0^2+q.rep 1^2-q.rep 2^2=0:=by simp [qf,qV]
lemma cg {a b c d e f g j k:R} {hd} (q:RP2):
  qf qV (qI (g3 a b c d e f g j k hd) q)↔(a*q.rep 0+b*q.rep 1+c*q.rep 2)^2+(d*q.rep 0+e*q.rep 1+f*q.rep 2)^2-(g*q.rep 0+j*q.rep 1+k*q.rep 2)^2=0:=by
 rw [RP2.qI,zv wD,gm];simp [qV]
lemma ir {a b c d e f g j k r t:R} {hd hr} (q:RP2):
  inc (qI (g3 a b c d e f g j k hd) q) (pm ![r,0,t] hr)↔(a*q.rep 0+b*q.rep 1+c*q.rep 2)*r+(g*q.rep 0+j*q.rep 1+k*q.rep 2)*t=0:=by
 rw [RP2.qI,qu,gm];simp [dot3]
lemma ar {s t:R} (h:QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1:R)) s t):∃ k:ℤ,t=s+k:=by
 rw [QuotientAddGroup.leftRel_apply] at h;rcases AddSubgroup.mem_zmultiples_iff.mp h with ⟨k,hk⟩;exact ⟨k,by linarith [show (-s+t:R)=k*1 by simpa [zsmul_eq_mul] using hk.symm]⟩
lemma as {s t:R} {k:ℤ} (h:s-t=k):(s:AC)=(t:AC):=by rw [QuotientAddGroup.eq,AddSubgroup.mem_zmultiples_iff];exact ⟨-k,by simp [zsmul_eq_mul];linarith⟩
lemma vs (t:R):(![sin (P*t),cos (P*t),0]:Vec3)≠0:=fun h => by have:=Real.sin_sq_add_cos_sq (P*t);rw [show sin (P*t)=0 from Q8 h 0,show cos (P*t)=0 from Q8 h 1] at this;norm_num at this
def jk:AddCircle (1:Q3)->RP2:=
 Quotient.lift (λ t:R => pm ![cos (2*P*t),sin (2*P*t),1] (v2 _ _)) λ s t h => by
  obtain ⟨k,rfl⟩:=ar h;have h1:2*P*(s+k)=2*P*s+k*(2*P):=(by ring);simp [h1,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
def q0g:AddCircle (1:Q3)->RP2:=
 Quotient.lift (λ t:R => pm ![sin (P*t),cos (P*t),0] (vs t)) λ s t h => by
  obtain ⟨k,rfl⟩:=ar h;rw [qg];refine ⟨(-1:R)^k,zpow_ne_zero k (by norm_num),?_⟩
  have h0:((-1:R)^k)^2=1:=by rw [<- zpow_natCast,<- zpow_mul,XA,zpow_mul,zpow_natCast];norm_num
  have h1:P*(s+k)=P*s+k*P:=by ring
  ext i;fin_cases i
  · simp [h1,Real.sin_add_int_mul_pi];linear_combination sin (P*s)*h0.symm
  · simp [h1,Real.cos_add_int_mul_pi];linear_combination cos (P*s)*h0.symm
  · simp
lemma z4 (t:Q3):jk (t:AddCircle (1:Q3))=RP2.mk ![Real.cos (2*Real.pi*t),Real.sin (2*Real.pi*t),1] (v2 _ _):=rfl
lemma wM (t:Q3):q0g (t:AddCircle (1:Q3))=RP2.mk ![Real.sin (Real.pi*t),Real.cos (Real.pi*t),0] (vs t):=rfl
lemma j9:Function.Injective jk:=by
 intro a b h0;induction a using Qi with | H s => induction b using Qi with | H t =>
 rw [z4,z4] at h0;have hc:cos (2*P*s)=cos (2*P*t):=mc 2 0 h0 rfl rfl;have hs:sin (2*P*s)=sin (2*P*t):=mc 2 1 h0 rfl rfl;have h1:2*P*(s-t)=2*P*s-2*P*t:=by ring
 obtain ⟨k,hk⟩:=sin_eq_zero_iff.mp (show sin (2*P*(s-t))=0 by rw [h1,sin_sub,hc,hs];ring)
 have h2:cos (2*P*(s-t))=1:=by rw [h1,cos_sub,hc,hs];simpa [sq] using cos_sq_add_sin_sq (2*P*t)
 rcases Int.even_or_odd k with ⟨m,rfl⟩|ho
 · exact as (k:=m) (Xi (X7 Xg pi_ne_zero) (by push_cast at hk;linarith))
 · rw [<- hk,Real.cos_int_mul_pi,Odd.neg_one_zpow ho] at h2;norm_num at h2
lemma kv:Function.Injective q0g:=by
 intro a b h2;induction a using Qi with | H s => induction b using Qi with | H t =>
 rw [wM,wM,qg] at h2;rcases h2 with ⟨c,_,e⟩
 have h0:sin (P*s)=c*sin (P*t):=Q8 e 0;have h1:cos (P*s)=c*cos (P*t):=Q8 e 1;obtain ⟨k,hk⟩:=sin_eq_zero_iff.mp (show sin (P*(s-t))=0 by rw [show P*(s-t)=P*s-P*t by ring,sin_sub,h0,h1];ring)
 exact as (k:=k) (Xi pi_ne_zero (by linarith))
lemma kq (θ:AddCircle (1:Q3)):RP2.qf qV (jk θ):=by
 induction θ using Qi with | H t => rw [z4,zv wD];simp [qV,cos_sq_add_sin_sq]
lemma q0o (β:AddCircle (1:Q3)):RP2.inc (q0g β) z8:=by
 induction β using Qi with | H t => rw [wM,z8,qu];simp [dot3]
lemma kc (θ:AddCircle (1:Q3)):¬ RP2.inc (jk θ) z8:=by
 induction θ using Qi with | H t => rw [z4,z8,qu];simp [dot3]
lemma k7 {p:RP2} (hp:RP2.qf qV p):∃ θ:AddCircle (1:Q3),jk θ=p:=by
 have he:=(ci p).mp hp;have hz:p.rep 2≠0:=fun h => p.rep_ne_zero (ve (by nlinarith) (by nlinarith) h)
 set x:=p.rep 0/p.rep 2;set y:=p.rep 1/p.rep 2;set z:Z:=⟨x,y⟩;have hn:‖z‖=1:=by rw [Complex.norm_def,Complex.normSq_apply];simp [z,<- sq,show x^2+y^2=1 by dsimp [x,y];field_simp [hz];linarith]
 set t:=arg z/(2*P);have h0:2*P*t=arg z:=Xk _ (X7 Xg pi_ne_zero);refine ⟨t,?_⟩;rw [z4,ma hz];congr 1;ext i;fin_cases i
 · simpa [h0,hn] using cos_arg (x:=z) (by intro h;simp [h] at hn)
 · simpa [h0,hn] using sin_arg z
 · rfl
lemma kS {p:RP2} (hp:RP2.inc p z8):∃ β:AddCircle (1:Q3),q0g β=p:=by
 rw [<- qT p,z8,qu] at hp;simp [dot3] at hp;set v:=p.rep;have h0:0<v 0^2+v 1^2:=Xn (by positivity) fun h => p.rep_ne_zero (ve (by nlinarith) (by nlinarith) hp)
 set r:=sqrt (v 0^2+v 1^2);have h1:r≠0:=sn h0;set z:Z:=⟨v 1/r,v 0/r⟩;have hn:‖z‖=1:=by rw [Complex.norm_def,Complex.normSq_apply];simp [z,<- sq,show (v 1/r)^2+(v 0/r)^2=1 by field_simp [h1];linarith [sq_sqrt h0.le]]
 set t:=arg z/P;have h2:P*t=arg z:=Xk _ pi_ne_zero;refine ⟨t,?_⟩;rw [wM];exact mq p (Xe h1) (by rw [cons_val_zero,h2,sin_arg,hn,div_one];simp [z,v,div_eq_inv_mul])
  (by rw [cons_val_one,h2,cos_arg (x:=z) (by intro h;simp [h] at hn),hn,div_one];simp [z,v,div_eq_inv_mul]) (by simp [v,hp])
lemma wn {α₁ α₂ β:AddCircle (1:Q3)} (h5:α₁≠α₂) :
    (∃ l:RP2,RP2.inc (jk α₁) l/\RP2.inc (jk α₂) l/\RP2.inc (q0g β) l)↔α₁+α₂+β=0:=by
 induction α₁ using Qi with | H u => induction α₂ using Qi with | H v => induction β using Qi with | H s =>
  rw [z4,z4,wM,cm (λ h => h5 (j9 h))]
  have h4:dot3 ![sin (P*s),cos (P*s),0] (q8 ![cos (2*P*u),sin (2*P*u),1] ![cos (2*P*v),sin (2*P*v),1])=2*sin (P*(u-v))*sin (P*(u+v+s)):=by
   rw [dc];simp only [cons_val_zero,cons_val_one,Matrix.cons_val];have h1:sin (2*P*u)-sin (2*P*v)=2*sin (P*(u-v))*cos (P*(u+v)):=by rw [Real.sin_sub_sin];congr 2<;>ring
   have h2:cos (2*P*u)-cos (2*P*v)=-2*sin (P*(u-v))*sin (P*(u+v)):=by rw [Real.cos_sub_cos];ring_nf
   have h3:sin (P*(u+v+s))=sin (P*(u+v))*cos (P*s)+cos (P*(u+v))*sin (P*s):=by rw [show P*(u+v+s)=P*(u+v)+P*s by ring,Real.sin_add]
   linear_combination sin (P*s)*h1-cos (P*s)*h2-2*sin (P*(u-v))*h3
  have h6:sin (P*(u-v))≠0:=fun h0 => by obtain ⟨k,hk⟩:=sin_eq_zero_iff.mp h0;exact h5 (as (k:=k) (Xi pi_ne_zero (by linarith)))
  rw [h4,X8,X8];simp only [Xg,h6,or_self,false_or,sin_eq_zero_iff];change (∃ k:ℤ,(k:R)*P=P*(u+v+s))↔((u+v+s:R):AC)=0;rw [QuotientAddGroup.eq_zero_iff,AddSubgroup.mem_zmultiples_iff];exact ⟨fun ⟨k,hk⟩ => ⟨k,by simpa [zsmul_eq_mul] using Xi pi_ne_zero (by linarith)⟩,fun ⟨k,hk⟩ => ⟨k,by have:(k:R)=u+v+s:=(by simpa [zsmul_eq_mul] using hk);rw [this];ring⟩⟩
lemma qts (C_crv:IrredCurve) (h2:C_crv.deg=2) (hp:∃ p q:RP2,p≠q/\C_crv.mem p/\C_crv.mem q):∃ (g:G3) (c:R),c≠0/\ls g.1 C_crv.poly=C c*qV:=by
 set Q:=C_crv.poly;have hQ:Q.IsHomogeneous 2:=h2▸C_crv.hhom;have hH:∃ a b c d e f:R,Q=C a*X 0^2+C b*X 1^2+C c*X 2^2+C d*X 0*X 1+C e*X 0*X 2+C f*X 1*X 2:=by
  refine ⟨coeff (m3 2 0 0) Q,coeff (m3 0 2 0) Q,coeff (m3 0 0 2) Q,coeff (m3 1 1 0) Q,coeff (m3 1 0 1) Q,coeff (m3 0 1 1) Q,?_⟩;let S:Q7 (Fin 3→₀ℕ):={m3 2 0 0,m3 0 2 0,m3 0 0 2,m3 1 1 0,m3 1 0 1,m3 0 1 1}
  conv_lhs => rw [sh hQ (S:=S) λ a b c hd => by
   have:a<=2:=by omega
   have:b<=2:=by omega
   have:c<=2:=by omega
   interval_cases a<;>interval_cases b<;>interval_cases c<;>first|omega|simp [S,m3e]]
  dsimp only [S];repeat rw [sum_insert (by simp [m3e])]
  rw [sum_singleton];simp only [mm3,pow_zero,pow_one,XG,<- XD]
 obtain ⟨a,b,c,d,e,f,h4⟩:=hH;have h1:∃ g1:G3,∃ a1 b1 c1 d1 e1 f1:R,a1≠0/\ls g1.1 Q=C a1*X 0^2+C b1*X 1^2+C c1*X 2^2+C d1*X 0*X 1+C e1*X 0*X 2+C f1*X 1*X 2:=by
  by_cases ha:a≠0
  · exact ⟨1,a,b,c,d,e,f,ha,by rw [show (1:G3).1=1 from rfl,ls,jI,AlgHom.id_apply];exact h4⟩
  · by_cases hb:b≠0
    · exact ⟨g3 0 1 0 1 0 0 0 0 1,b,a,c,d,f,e,hb,l3 fun x y z => by simp [h4];ring⟩
    · by_cases hc:c≠0
      · exact ⟨g3 0 0 1 0 1 0 1 0 0,c,b,a,f,e,d,hc,l3 fun x y z => by simp [h4];ring⟩
      · push Not at ha hb hc;by_cases hd:d≠0
        · exact ⟨g3 1 0 0 1 1 0 0 0 1,d,0,0,d,e+f,f,hd,l3 fun x y z => by simp [h4,ha,hb,hc];ring⟩
        · push Not at hd;by_cases he:e≠0
          · exact ⟨g3 1 0 0 0 1 0 1 0 1,e,0,0,f,e,f,he,l3 fun x y z => by simp [h4,ha,hb,hc,hd];ring⟩
          · push Not at he;have hf:f≠0:=fun h => C_crv.hirr.ne_zero (by change Q=0;rw [h4,ha,hb,hc,hd,he,h];simp)
            exact ⟨g3 0 0 1 1 0 0 1 1 0,f,0,0,f,0,0,hf,l3 fun x y z => by simp [h4,ha,hb,hc,hd,he];ring⟩
 obtain ⟨g1,a1,b1,c1,d1,e1,f1,hL,hJ⟩:=h1;let g2:=g3 1 (-d1/(2*a1)) (-e1/(2*a1)) 0 1 0 0 0 1;set b2:=b1-d1^2/(4*a1);set c2:=c1-e1^2/(4*a1);set f2:=f1-d1*e1/(2*a1);have hg:ls g2.1 (ls g1.1 Q)=C a1*X 0^2+C b2*X 1^2+C c2*X 2^2+C f2*X 1*X 2:=by rw [hJ];exact l3 fun x y z => by simp [b2,c2,f2];field_simp [hL];ring
 have hN:∃ g:G3,∃ l0 l1 l2:R,ls g.1 Q=C l0*X 0^2+C l1*X 1^2+C l2*X 2^2:=by
  by_cases hb2:b2≠0
  · refine ⟨g1*g2*g3 1 0 0 0 1 (-f2/(2*b2)) 0 0 1,a1,b2,c2-f2^2/(4*b2),?_⟩;rw [<- lm,<- lm,hg];exact l3 fun x y z => by simp;field_simp [hb2];ring
  · push Not at hb2;by_cases hc2:c2≠0
    · refine ⟨g1*g2*g3 1 0 0 0 1 0 0 (-f2/(2*c2)) 1,a1,-f2^2/(4*c2),c2,?_⟩;rw [<- lm,<- lm,hg,hb2];exact l3 fun x y z => by simp;field_simp [hc2];ring
    · push Not at hc2;refine ⟨g1*g2*g3 1 0 0 0 1 1 0 1 (-1),a1,f2,-f2,?_⟩;rw [<- lm,<- lm,hg,hb2,hc2];exact l3 fun x y z => by simp;ring
 obtain ⟨gd,l0,l1,l2,h8⟩:=hN;have h9:∀ (x y z:R) {u v w:R},0<u->0<v->0<w->u*x^2+v*y^2+w*z^2=0->x=0:=fun x y z {_ _ _} h0 h1 h2' he => by by_contra hx;nlinarith [sq_pos_of_ne_zero hx,sq_nonneg y,sq_nonneg z]
 have ho:∀ (gp:G3) (u v:R),ls gp.1 Q=C u*X 0^2+C v*X 1^2->False:=λ gp u v h6 => by
  have hi:Irreducible (C u*X (0:Fin 3)^2+C v*X 1^2):=h6▸li gp C_crv.hirr;have hh:(C u*X (0:Fin 3)^2+C v*X 1^2).IsHomogeneous 2:=h6▸lsh gp hQ;obtain ⟨p1,p2,hE,m1,m2⟩:=hp
  by_cases huv:u*v<0
  · have h3:u≠0:=fun h => by rw [h,Xy] at huv;linarith
    set r:=sqrt (-v/u);have hI:u*r^2=-v:=by rw [sq_sqrt (by rw [div_nonneg_iff];rcases Xp h3 with h|h<;>[right;left]<;>constructor<;>nlinarith),Xk _ h3]
    exact nd1 hh hi ((hX 0).add (hC r (hX 1))) ⟨C u*X 0-C (u*r)*X 1,pe fun x y z => by simp;linear_combination y^2*hI⟩
  · push Not at huv
    have h3:u≠0:=fun h => nd1 hh hi (hX 1) ⟨C v*X 1,by rw [h];simp;ring⟩
    have hD:v≠0:=fun h => nd1 hh hi (hX 0) ⟨C u*X 0,by rw [h];simp;ring⟩
    have hw:0<u*v:=Xn huv (X7 h3 hD).symm;have h7:∀ p:RP2,C_crv.mem p->qI gp⁻¹ p=pm ![0,0,1] (v2 0 0):=λ p hm => by
     set q:=qI gp⁻¹ p;set x:=q.rep;have hq:u*x 0^2+v*x 1^2=0:=by simpa [qf,h6] using (vl hQ gp p).mpr hm
     have q0:=h9 (x 0) (x 1) 0 (sq_pos_of_ne_zero h3) hw one_pos (by linear_combination u*hq)
     have q1:=h9 (x 1) (x 0) 0 hw (sq_pos_of_ne_zero h3) one_pos (by linear_combination u*hq)
     have q2:x 2≠0:=λ h => q.rep_ne_zero (ve q0 q1 h)
     exact (mq q (Xe q2) (by simp [x,q0]) (by simp [x,q1]) (by simp [x,Xh q2])).symm
    exact hE (zh gp⁻¹ ((h7 p1 m1).trans (h7 p2 m2).symm))
 let g12:=g3 1 0 0 0 0 1 0 1 0;let g02:=g3 0 0 1 0 1 0 1 0 0;have s12:ls (gd*g12).1 Q=C l0*X 0^2+C l2*X 1^2+C l1*X 2^2:=by rw [<- lm,h8];exact l3 fun x y z => by simp;ring
 have s02:ls (gd*g02).1 Q=C l2*X 0^2+C l1*X 1^2+C l0*X 2^2:=by rw [<- lm,h8];exact l3 fun x y z => by simp;ring
 have hA:l2≠0:=fun h => ho gd l0 l1 (by simpa [h] using h8)
 have hz:l1≠0:=fun h => ho (gd*g12) l0 l2 (by simpa [h] using s12)
 have h5:l0≠0:=fun h => ho (gd*g02) l2 l1 (by simpa [h] using s02)
 obtain ⟨p1,_,_,m1,_⟩:=hp;set q1:=qI gd⁻¹ p1;set x:=q1.rep;have hF:l0*x 0^2+l1*x 1^2+l2*x 2^2=0:=by simpa [qf,h8] using (vl hQ gd p1).mpr m1
 let hl (gp:G3) (u0 u1 u2:R) (h6:ls gp.1 Q=C u0*X 0^2+C u1*X 1^2+C u2*X 2^2) (hu:0<u0*u1) (hG:u0*u2<0):∃ (g:G3) (c':R),c'≠0/\ls g.1 Q=C c'*qV:=by
  have h3:=left_ne_zero_of_mul (ne_of_gt hu);have hr:=right_ne_zero_of_mul (ne_of_gt hu);have hn:=right_ne_zero_of_mul (ne_of_lt hG);have hy:0<u0/u1:=by rw [show u0/u1=u0*u1/u1^2 by field_simp [hr]];positivity
  have ht:0 < -u0/u2:=by rw [show -u0/u2=-(u0*u2)/u2^2 by field_simp [hn]];exact div_pos (by linarith) (sq_pos_of_ne_zero hn)
  set s1:=sqrt (u0/u1);set s2:=sqrt (-u0/u2);have hK:s1≠0:=sn hy;have hO:s2≠0:=sn ht;have e1:s1^2=u0/u1:=sq_sqrt hy.le;have e2:s2^2=-u0/u2:=sq_sqrt ht.le;refine ⟨gp*g3 1 0 0 0 s1 0 0 0 s2 (by simp [hK,hO]),u0,h3,?_⟩;rw [<- lm,h6];exact l3 fun x y z => by simp [qV,mul_pow,e1,e2];field_simp [hr,hn];ring
 by_cases a:0<l0*l1
 · by_cases b:0<l0*l2
   · have h0:=sq_pos_of_ne_zero h5;have he:l0^2*x 0^2+(l0*l1)*x 1^2+(l0*l2)*x 2^2=0:=by linear_combination l0*hF
     exact (q1.rep_ne_zero (ve (h9 (x 0) (x 1) (x 2) h0 a b he) (h9 (x 1) (x 0) (x 2) a h0 b (by linarith)) (h9 (x 2) (x 0) (x 1) b h0 a (by linarith)))).elim
   · exact hl gd l0 l1 l2 h8 a (Xn (not_lt.mp b) (X7 h5 hA))
 · by_cases b:0<l0*l2
   · exact hl (gd*g12) l0 l2 l1 s12 b (Xn (not_lt.mp a) (X7 h5 hz))
   · have ha:=Xn (not_lt.mp a) (X7 h5 hz);have hb:=Xn (not_lt.mp b) (X7 h5 hA)
     have hB:0<l2*l1:=by have:=mul_pos_of_neg_of_neg ha hb;nlinarith [sq_pos_of_ne_zero h5]
     exact hl (gd*g02) l2 l1 l0 s02 hB (by linarith)
lemma ft {G:Type*} [AddCommGroup G] {H:AddSubgroup G} (hH:(H:Set G).Finite) {x:G} (hx:x∈H):∃ k:ℕ,0<k/\k•x=0:=by
 have ⟨m,n,hmn,hne⟩:∃ m n:ℕ,m•x=n•x/\m≠n:=by by_contra h;push Not at h;exact infinite_range_of_injective (fun m n e => h m n e) (hH.subset fun _ ⟨n,e⟩ => e▸H.nsmul_mem hx n)
 wlog hlt:m<n generalizing m n
 · exact this n m hmn.symm hne.symm (by omega)
 exact ⟨n-m,by omega,add_right_cancel (b:=m•x) (by rw [<- add_nsmul,Qj hlt.le,XF,hmn])⟩
theorem jH (C_crv:IrredCurve) (h2:C_crv.deg=2) (l:RP2)
    (hp:∃ p₁ p₂:RP2,p₁≠p₂/\C_crv.mem p₁/\C_crv.mem p₂) :
    (∃ g:GL (Fin 3) Q3,
      (∀ p:RP2,C_crv.mem p↔RP2.qf qV (RP2.qI g p)) /\
      RP2.qR g l=z8) \/
    (∃ (G:Type) (_:AddCommGroup G) (ψ_σ ψ_l:G->RP2),
      (∀ H:AddSubgroup G,(H:Set G).Finite->H.carrier.ncard<=2) /\
      Function.Injective ψ_σ/\Function.Injective ψ_l /\
      (∀ p:RP2,C_crv.mem p->¬ RP2.inc p l -> ∃ a:G,ψ_σ a=p) /\
      (∀ p:RP2,RP2.inc p l->¬ C_crv.mem p -> ∃ b:G,ψ_l b=p) /\
      (∀ a₁ a₂ b:G,a₁≠a₂ ->
        ((∃ m:RP2,RP2.inc (ψ_σ a₁) m/\RP2.inc (ψ_σ a₂) m/\RP2.inc (ψ_l b) m)↔a₁+a₂+b=0))):=by
 obtain ⟨g0,c0,hf,h8⟩:=qts C_crv h2 hp;have m0:∀ p,C_crv.mem p↔qf qV (qI g0⁻¹ p):=vC (h2▸C_crv.hhom) g0 hf h8;set l0:=qR g0⁻¹ l;set a:=l0.rep 0;set b:=l0.rep 1;set c:=l0.rep 2
 by_cases hr0:a^2+b^2=0
 · left;refine ⟨g0⁻¹,m0,?_⟩
   have ha:a=0:=by nlinarith
   have hb:b=0:=by nlinarith
   have hc:c≠0:=λ h => l0.rep_ne_zero (ve ha hb h)
   exact (mq l0 (Xe hc) (by simp [show l0.rep 0=0 from ha]) (by simp [show l0.rep 1=0 from hb]) (by simp [c,Xh hc])).symm
 · have h7:0<a^2+b^2:=Xn (by positivity) (Qc hr0)
   set r:=sqrt (a^2+b^2);have hr:r≠0:=sn h7;have hr2:r^2=a^2+b^2:=sq_sqrt h7.le;let gr:=g3 (a/r) (b/r) 0 (-b/r) (a/r) 0 0 0 1 (fun h => hr0 (by field_simp [hr] at h;linarith))
   have h9:∀ p,qf qV (qI gr p)↔qf qV p:=fun p => by rw [cg,ci];exact e0 (by field_simp [hr];nlinarith)
   set g1:=gr*g0⁻¹;have m1:∀ p,C_crv.mem p↔qf qV (qI g1 p):=fun p => by rw [m0,<- h9,<- am]
   have l1:qR g1 l=pm ![r,0,c] (fun h => hr (Q8 h 0)):=by rw [al];change qR gr l0=_;rw [<- qT l0];exact ak gr (fun h => hr (Q8 h 0)) Xf (by rw [gt];ext i;fin_cases i<;>simp [a,b,c,Xj _ hr])
   rcases lt_trichotomy (r^2) (c^2) with hd|ht|hs
   · left;set s:=sqrt (c^2-r^2);have s0:s≠0:=sn (show 0<c^2-r^2 by linarith);have s2:s^2=c^2-r^2:=sq_sqrt (show 0<=c^2-r^2 by linarith)
     set ch:=c/s;set sh:=r/s;have hy:ch^2-sh^2=1:=by dsimp [ch,sh];field_simp [s0];linarith
     let gb:=g3 ch 0 sh 0 1 0 sh 0 ch (by linarith [hy])
     have cb:∀ q,qf qV (qI gb q)↔qf qV q:=fun q => by rw [cg,ci];exact e0 (by linear_combination (q.rep 0^2-q.rep 2^2)*hy)
     refine ⟨gb*g1,fun p => (m1 p).trans (by rw [am gb g1 p];exact (cb _).symm),?_⟩
     rw [al,l1,z8];exact ak gb (v2 0 0) (Xe s0) (by rw [gt];ext i;fin_cases i<;>simp [ch,sh,div_eq_inv_mul])
   · right
     have ⟨sg,s2,hsg⟩:∃ sg:R,sg^2=1/\c=-(sg*r):=by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht.symm with h|h
      · exact ⟨-1,by norm_num,by linarith⟩
      · exact ⟨1,by norm_num,by linarith⟩
     have s0:sg≠0:=fun e => by rw [e] at s2;norm_num at s2
     let gp:=g3 0 (sg/2) (-sg/2) 1 0 0 0 (1/2) (1/2) (fun h0 => s0 (by linarith))
     let f:=qI (g1⁻¹*gp);let ps:R->RP2:=λ t => f (pm ![t,t^2,1] (v2 _ _));let pl:R->RP2:=λ s => f (pm ![1,-s,0] (v0 _ _))
     have C1:∀ q,qf qV (qI gp q)↔q.rep 0^2=q.rep 1*q.rep 2:=fun q => by rw [cg];exact es (by linear_combination ((q.rep 1-q.rep 2)^2/4)*s2)
     have L1:∀ q,inc (qI gp q) (qR g1 l)↔q.rep 2=0:=fun q => by rw [l1,ir,hsg];exact (e0 (b:=-(r*sg*q.rep 2)) (by ring)).trans (by simp [hr,s0])
     refine ⟨R,inferInstance,ps,pl,?_,λ _ _ h => mc 2 0 (zh _ h) rfl rfl,λ _ _ h => neg_inj.mp (mc 0 1 (zh _ h) rfl rfl),?_,?_,?_⟩
     · intro H hH;exact (ncard_le_ncard (t:={0}) (fun x hx => by obtain ⟨k,hk,h0⟩:=ft hH hx;simp [nsmul_eq_mul,Xv.mpr hk.ne'] at h0;exact h0) (finite_singleton 0)).trans (by simp)
     · intro p h3 h4;set q:=qI (gp⁻¹*g1) p;obtain ⟨h5,h1⟩:=ap g1 gp p;set x:=q.rep
       have qC:=(C1 q).mp (h1▸(m1 p).mp h3);have q2:x 2≠0:=λ h0 => h4 ((qD g1 p l).mp (h1.symm▸(L1 q).mpr h0))
       refine ⟨x 0/x 2,?_⟩;dsimp [ps];rw [<- h5];congr 1;exact mq q (Xe q2) (by simp [x,div_eq_inv_mul]) (by simp only [cons_val_one,cons_val_zero];field_simp [q2];linarith) (by simp [x,Xh q2])
     · intro p h4 h3;set q:=qI (gp⁻¹*g1) p;obtain ⟨h5,h1⟩:=ap g1 gp p;set x:=q.rep
       have q2:=(L1 q).mp (h1▸(qD g1 p l).mpr h4);have q0:x 0≠0:=fun h0 => h3 ((m1 p).mpr (h1.symm▸(C1 q).mpr (by simp [x,h0,q2])))
       refine ⟨-(x 1/x 0),?_⟩;dsimp [pl];rw [<- h5];congr 1;exact mq q (Xe q0) (by simp [x,Xh q0]) (by simp [x,div_eq_inv_mul]) (by simp [x,q2])
     · intro u v s h6;rw [ca,cm λ h => h6 (mc 2 0 h rfl rfl),dc];simp only [cons_val_zero,cons_val_one,Matrix.cons_val]
       exact (e0 (b:=(u-v)*(u+v+s)) (by ring)).trans (by rw [X8,or_iff_right (Xa.mpr h6)])
   · right;set s:=sqrt (r^2-c^2);have s0:s≠0:=sn (show 0<r^2-c^2 by linarith);have s2:s^2=r^2-c^2:=sq_sqrt (show 0<=r^2-c^2 by linarith)
     set ch:=r/s;set sh:=c/s;have hy:ch^2-sh^2=1:=by dsimp [ch,sh];field_simp [s0];linarith
     let gs:=g3 ch (-sh/2) (-sh/2) 0 (1/2) (-1/2) (-sh) (ch/2) (ch/2) (fun h => (Xf:(1:R)≠0) (by linear_combination 2*h-hy))
     let f:=qI (g1⁻¹*gs);let vf:Additive Q3ˣ->R:=λ x => (toMul x:Q3ˣ);have vi:Function.Injective vf:=λ _ _ h => toMul.injective (Units.ext h)
     let ps:Additive Q3ˣ->RP2:=λ t => f (pm ![1,vf t,(vf t)⁻¹] (v0 _ _));let pl:Additive Q3ˣ->RP2:=λ b => f (pm ![0,1,-vf b] (v1 _ _))
     have C1:∀ q,qf qV (qI gs q)↔q.rep 0^2=q.rep 1*q.rep 2:=fun q => by rw [cg];exact es (by linear_combination (q.rep 0^2-(q.rep 1+q.rep 2)^2/4)*hy)
     have L1:∀ q,inc (qI gs q) (qR g1 l)↔q.rep 0=0:=fun q => by rw [l1,ir];exact (e0 (b:=s*q.rep 0) (by dsimp [ch,sh];field_simp [s0];rw [s2];ring)).trans (by simp [s0])
     refine ⟨Additive Q3ˣ,inferInstance,ps,pl,?_,λ _ _ h => vi (mc 0 1 (zh _ h) rfl rfl),λ _ _ h => vi (neg_inj.mp (mc 1 2 (zh _ h) rfl rfl)),?_,?_,?_⟩
     · intro H hH
       refine (ncard_le_ncard (t:={ofMul 1,ofMul (-1)}) (fun x hx => ?_) (toFinite _)).trans ((ncard_insert_le _ _).trans (by simp))
       obtain ⟨k,hk,h0⟩:=ft hH hx;exact ((pow_eq_one_iff_of_ne_zero hk.ne').mp (show vf x^k=1 by simpa [vf,toMul_nsmul] using Q9 vf h0)).imp (fun e => vi e) (fun e => vi e.1)
     · intro p h3 h4;set q:=qI (gs⁻¹*g1) p;obtain ⟨h5,h1⟩:=ap g1 gs p;set x:=q.rep
       have qC:=(C1 q).mp (h1▸(m1 p).mp h3);have q0:x 0≠0:=λ h0 => h4 ((qD g1 p l).mp (h1.symm▸(L1 q).mpr h0))
       have q1:x 1≠0:=fun h0 => q0 (by dsimp [x] at h0;rw [h0,Xy] at qC;exact eq_zero_of_pow_eq_zero qC)
       refine ⟨ofMul (Units.mk0 (x 1/x 0) (X9 q1 q0)),?_⟩;dsimp [ps];rw [<- h5];congr 1;exact mq q (Xe q0) (by simp [x,Xh q0]) (by simp [x,vf,div_eq_inv_mul]) (by change (x 1/x 0)⁻¹=(x 0)⁻¹*x 2;field_simp [q0,q1];linarith)
     · intro p h4 h3;set q:=qI (gs⁻¹*g1) p;obtain ⟨h5,h1⟩:=ap g1 gs p;set x:=q.rep
       have q0:=(L1 q).mp (h1▸(qD g1 p l).mpr h4);have q12:x 1*x 2≠0:=fun h0 => h3 ((m1 p).mpr (h1.symm▸(C1 q).mpr (by simp [x,q0,h0])))
       refine ⟨ofMul (Units.mk0 (-(x 2/x 1)) (Xc.mpr (X9 (right_ne_zero_of_mul q12) (left_ne_zero_of_mul q12)))),?_⟩;dsimp [pl];rw [<- h5];congr 1;exact mq q (Xe (left_ne_zero_of_mul q12)) (by simp [x,q0]) (by simp [x,Xh (left_ne_zero_of_mul q12)]) (by simp [x,vf,div_eq_inv_mul])
     · intro a1 a2 b h6
       have u1:vf a1≠0:=(toMul a1).ne_zero;have u2:vf a2≠0:=(toMul a2).ne_zero;have u12:vf a1≠vf a2:=λ h => h6 (vi h)
       rw [ca,cm λ h => u12 (mc 0 1 h rfl rfl),dc];simp only [cons_val_zero,cons_val_one,Matrix.cons_val]
       rw [(e0 (b:=(vf a1-vf a2)*(vf b-(vf a1*vf a2)⁻¹)) (by field_simp [u1,u2];ring)),X8,or_iff_right (Xa.mpr u12),Xb]
       exact ⟨fun hv => vi (by rw [show vf (a1+a2+b)=vf a1*vf a2*vf b by simp [vf],hv,mul_inv_cancel₀ (X7 u1 u2)];simp [vf]),
        fun hs => by have h1:vf a1*vf a2*vf b=1:=(by simpa [vf] using Q9 vf hs);field_simp [X7 u1 u2];linarith⟩
end G6
export G6 (qv zd qW zO jJ jT wu wf ja zy zP wR wF qV wD z8 jk q0g z4 wM j9 kv kq q0o kc k7 kS wn jH)
end E_
end
section
open scoped BigOperators Classical
open Finset hiding pi
open Real (pi sin cos arctan arccos pi_pos sin_pos_of_pos_of_lt_pi sin_two_pi_sub cos_two_pi_sub strictAntiOn_cos rpow_natCast)
open Complex (I exp mul_conj normSq_eq_norm_sq exp_ne_zero exp_add exp_sub conj_ofReal ofReal_ne_zero norm_exp_ofReal_mul_I ofReal_re ofReal_im exp_ofReal_mul_I_re exp_ofReal_mul_I_im mul_re mul_im sub_re sub_im)
open Polynomial
namespace E_
namespace G7
noncomputable section
def E (x:Q3):Q4:=exp ((x:Q4)*I)
lemma Ea (x y:Q3):E (x+y)=E x*E y:=by dsimp [E];rw [<- exp_add];congr 1;push_cast;ring
lemma Es (x y:Q3):E (x - y)=E x / E y:=by dsimp [E];rw [<- exp_sub];congr 1;push_cast;ring
lemma le2 (p ω l:Q4) (h7:p≠0) (hp1 : ‖p‖ ≠ 1) (hω : ‖ω‖ = 1) (h6:ω≠1) (hl : ‖l‖ = 1)
  (S:Q7 Q4) (hS:∀ z∈S,‖z‖ = 1/\z≠p /\ ∃ t:Q3,(ω*z - p) / (z - p)=l*(t:Q4)):S.card<=2:=by
 let cj:=starRingEnd Q4;have hm (u:Q4) (hu : ‖u‖ = 1):u*cj u=1:=by rw [mul_conj,normSq_eq_norm_sq,hu];norm_num
 let h3:=(l - cj l*ω)*cj p;let h4:=cj l*(ω+p*cj p) - l*(cj ω+p*cj p);let h5:=(l*cj ω - cj l)*p;let P:Polynomial Q4:=C h3*X^2+C h4*X+C h5;have hP:P≠0:=λ h0 => by
  have ha:h3=0:=by simpa [P,coeff_X_pow] using Q9 (·.coeff 2) h0
  have hb:h4=0:=by simpa [P,coeff_X] using Q9 (·.coeff 1) h0
  have h1:l=cj l*ω:=Xb.mp ((X8.mp ha).resolve_right ((map_ne_zero cj).mpr h7));have h2:l*cj ω=cj l:=by linear_combination cj ω*h1+cj l*hm ω hω
  rcases X8.mp (show (l - cj l)*(1 - p*cj p)=0 by linear_combination hb+h1+h2) with a | b
  · exact h6 (by linear_combination -l*h1+l*Xb.mp a+(1 - ω)*hm l hl)
  · have hp:p*cj p=1:=(Xb.mp b).symm
    rw [mul_conj,normSq_eq_norm_sq] at hp;have : ‖p‖ ^ 2=1:=by exact_mod_cast hp
    exact hp1 (by nlinarith [norm_nonneg p])
 have hs:S⊆P.roots.toFinset:=λ z hz => by
  obtain ⟨h9,h8,t,ht⟩:=hS z hz;rw [Qk,mem_roots hP,IsRoot];have e1:ω*z - p=l*(t:Q4)*(z - p):=(div_eq_iff (Xa.mpr h8)).mp ht;have e2:cj ω - cj p*z=cj l*(t:Q4)*(1 - cj p*z):=by
   have h1:=Q9 (λ u => cj u*z) e1
   simp only [cj,map_sub,Xw,conj_ofReal] at h1;linear_combination h1 - (cj ω - cj l*(t:Q4))*hm z h9
  simp only [P,eval_add,eval_mul,eval_C,eval_pow,eval_X,h3,h4,h5];linear_combination -l*(z - p)*e2+cj l*(1 - cj p*z)*e1
 exact (Qn hs).trans ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans
  ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le ((natDegree_C_mul_le _ _).trans (by simp)) ((natDegree_C_mul_le _ _).trans (by simp)))) (by simp)))))
lemma sqS {α:Type*} :
  ∀ (M:ℕ) (D:Q7 α) (x:α->ℕ),∑ i∈D,x i=M ->
   (∀ i∈D,1<=x i)->(∀ k,(D.filter (λ i => x i=k)).card<=2)->D.card^2<=4*M:=by
 intro M;induction M using Nat.strong_induction_on with
 | h M ih =>
  intro D x hM hp hm
  by_cases hD:D = ∅
  · simp [hD]
  · have hDn:0 < D.card:=QB.mpr (nonempty_iff_ne_empty.mpr hD)
    let B:=D.filter (λ i => x i≠1)
    have hsp:(D.filter (λ i => x i=1)).card+B.card=D.card:=Qr _
    have hsum : ∑ i∈B,(x i - 1)+D.card=M:=by
     have h0 : ∑ i∈D,(x i - 1)+D.card=M:=by
      rw [<- hM,card_eq_sum_ones,<- X3];exact X1 rfl λ i hi => Qj (hp i hi)
     have h1 : ∑ i∈D,(x i - 1) = ∑ i∈B,(x i - 1):=by
      rw [<- sum_filter_add_sum_filter_not D (λ i => x i≠1)]
      have hz : ∑ i∈D.filter (fun i => ¬ x i≠1),(x i - 1)=0:=sum_eq_zero fun i hi => by have:=(QG.mp hi).2;omega
      rw [hz,XE]
     omega
    have hih:=ih _ (by omega) B (fun i => x i - 1) rfl
     (fun i hi => by have:=hp i (QG.mp hi).1;have:=(QG.mp hi).2;omega)
     fun k => (Qn fun i hi => by simp only [B,QG] at hi ⊢;have:=hp i hi.1.1;exact ⟨hi.1.1,by omega⟩).trans (hm (k+1))
    have:=hm 1;nlinarith
lemma p4 (m:ℕ) (hm:0 < m) (J:Q7 (Fin m)) (θ:Fin m->Q3)
  (hh:StrictMonoOn θ (J:Set (Fin m))) (hr:∀ i∈J,∀ j∈J,θ i - θ j<=1)
  (hg:∀ i∈J,∀ j∈J,∃ k:ℤ,(m:Q3)*(θ i - θ j)=(k:Q3))
  (hc:∀ a,0 < a->a < m -> ∀ k:ℤ,(J.filter (λ j => ∃ h:j.1+a < m,
   (⟨j.1+a,h⟩:Fin m)∈J/\(m:Q3)*(θ ⟨j.1+a,h⟩ - θ j)=(k:Q3))).card<=2):J.card^4<=256*m^3:=by
 obtain ⟨N,hN⟩:∃ N,J.card=N:=⟨_,rfl⟩;rw [hN]
 by_cases hN2:N < 2
 · have:N^4<=1:=(Nat.pow_le_pow_left (by omega:N<=1) 4).trans (by norm_num)
   nlinarith [Nat.one_le_pow 3 m hm]
 have hNm:N<=m:=hN▸(card_le_univ J).trans (by simp)
 let e:Fin N ↪o Fin m:=J.orderEmbOfFin hN;let e0 (i:Fin (N - 1)):=e ⟨i.1,by omega⟩;let e1 (i:Fin (N - 1)):=e ⟨i.1+1,by omega⟩
 let g (i:Fin (N - 1)):ℕ:=(e1 i).1 - (e0 i).1;have h5 (i:Fin (N - 1)):(e0 i).1 < (e1 i).1:=e.strictMono (Fin.mk_lt_mk.mpr (by omega))
 have tel:∀ {G:Type} [AddCommGroup G] (f:Fin N->G),
   ∑ i:Fin (N - 1),(f ⟨i.1+1,by omega⟩ - f ⟨i.1,by omega⟩)=f ⟨N - 1,by omega⟩ - f ⟨0,by omega⟩:=by
  intro G _ f;let F (k:ℕ):G:=if h:k < N then f ⟨k,h⟩ else 0
  rw [show ∑ i:Fin (N - 1),(f ⟨i.1+1,by omega⟩ - f ⟨i.1,by omega⟩) = ∑ i∈range (N - 1),(F (i+1) - F i) by
   rw [<- Fin.sum_univ_eq_sum_range];exact X1 rfl fun i _ => by simp [F,show i.1+1 < N by omega,show i.1 < N by omega],
   sum_range_sub F (N - 1)];simp [F,show N - 1 < N by omega,show 0 < N by omega]
 have h8 : ∑ i:Fin (N - 1),g i < m:=by
  have:((∑ i:Fin (N - 1),g i:ℕ):ℤ)=(e ⟨N - 1,by omega⟩).1 - (e ⟨0,by omega⟩).1:=by
   rw [Nat.cast_sum,<- tel (λ k => ((e k).1:ℤ))]
   exact X1 rfl fun i _ => by have:=h5 i;dsimp only [g,e0,e1] at this ⊢;omega
  have:=(e ⟨N - 1,by omega⟩).2;omega
 set W:=2*m / N+1;let S:=univ.filter (λ i:Fin (N - 1) => g i < W);let L:=univ.filter (λ i:Fin (N - 1) => W<=g i)
 have hS:N - 1<=2*S.card:=by
  have h1:S.card+L.card=N - 1:=by simpa [S,L,not_lt] using Qr (s:=(univ:Q7 (Fin (N - 1)))) (p:=fun i => g i < W)
  have h2:W*L.card < m:=(show W*L.card <= ∑ i∈L,g i by simpa [XA] using QZ (s:=L) fun i hi => (QG.mp hi).2).trans_lt
   ((sum_le_univ_sum_of_nonneg λ _ => Nat.zero_le _).trans_lt h8)
  have:=Nat.div_add_mod (2*m) N;have:=Nat.mod_lt (2*m) (by omega:0 < N)
  have:2*L.card < N:=by dsimp [W] at h2;nlinarith
  omega
 have hq:0 < 2*m / N:=Nat.div_pos (by omega) (by omega)
 obtain ⟨a,ha,ht⟩:∃ a∈Ioo 0 W,S.card<=(2*m / N)*(S.filter (λ i => g i=a)).card:=by
  by_contra h;push Not at h
  have hl:=sum_lt_sum_of_nonempty ⟨1,mem_Ioo.mpr ⟨by omega,by omega⟩⟩ h
  rw [<- X5,<- card_eq_sum_card_fiberwise (f:=g) (t:=Ioo 0 W)
   λ i hi => mem_Ioo.mpr ⟨Nat.sub_pos_of_lt (h5 i),(QG.mp hi).2⟩,
   X2,Nat.card_Ioo,Xl,show W - 0 - 1=2*m / N by omega] at hl;dsimp only [S] at hl;omega
 let D:=S.filter (λ i => g i=a)
 have hNd:(N - 1)*N<=4*m*D.card:=by
  have:=Nat.div_mul_le_self (2*m) N;have:S.card*N<=(2*m / N)*N*D.card:=by dsimp only [D];nlinarith [Nat.mul_le_mul_right N ht]
  nlinarith
 obtain ⟨h3,h4⟩:D.Nonempty:=QB.mp (by have:1<=N - 1:=(by omega);nlinarith)
 have hb:0 < a:=(mem_Ioo.mp ha).1;have hd:a < m:=by have h6:g h3=a:=(QG.mp h4).2;have:=(e1 h3).2;dsimp [g] at h6;omega
 have h0 (k:Fin N):e k∈J:=orderEmbOfFin_mem J hN k;have h7 (i:Fin (N - 1)):∃ k:ℕ,0 < k/\(m:Q3)*(θ (e1 i) - θ (e0 i))=(k:Q3):=by
  obtain ⟨k,hk⟩:=hg (e1 i) (h0 _) (e0 i) (h0 _);have hk0:(0:ℤ) < k:=by exact_mod_cast (hk▸mul_pos (Xu.mpr hm) (sub_pos.mpr (hh (h0 _) (h0 _) (Fin.lt_def.mpr (h5 i)))))
  exact ⟨k.toNat,by omega,by rw [hk,<- Int.cast_natCast,Int.toNat_of_nonneg (by omega)]⟩
 choose x hxp hxq using h7
 have hf : ∑ i∈D,x i<=m:=by
  have:(∑ i∈D,(x i:Q3))<=(m:Q3):=calc
   ∑ i∈D,(x i:Q3) <= ∑ i:Fin (N - 1),(x i:Q3):=sum_le_univ_sum_of_nonneg λ _ => Xt _
   _=(m:Q3) * ∑ i:Fin (N - 1),(θ (e1 i) - θ (e0 i)):=by rw [X5];exact X1 rfl fun i _ => (hxq i).symm
   _=(m:Q3)*(θ (e ⟨N - 1,by omega⟩) - θ (e ⟨0,by omega⟩)):=by dsimp only [e0,e1];rw [tel (fun k => θ (e k))]
   _<=(m:Q3)*1:=mul_le_mul_of_nonneg_left (hr _ (h0 _) _ (h0 _)) (Xt _)
   _=m:=XG _
  exact_mod_cast this
 have h9 (k:ℕ):(D.filter (λ i => x i=k)).card<=2:=by
  rw [<- Ql _ (fun _ _ h => Qf (by simpa using Q9 Fin.val (e.injective h)):Function.Injective e0)]
  refine (Qn λ j hj => ?_).trans (hc a hb hd k)
  obtain ⟨i,hi,rfl⟩:=QH.mp hj;obtain ⟨hp,hu⟩:=QG.mp hi;have h6:g i=a:=(QG.mp hp).2;have:=h5 i;have:=(e1 i).2;dsimp [g] at h6;have hl:(e0 i).1+a < m:=by omega
  have he:(⟨(e0 i).1+a,hl⟩:Fin m)=e1 i:=Qf (by dsimp;omega)
  exact QG.mpr ⟨h0 _,hl,he▸h0 _,by rw [he,hxq i,hu];simp⟩
 have hn:D.card^2<=4*m:=(sqS _ D x rfl (λ i _ => hxp i) h9).trans (Xr 4 hf)
 have ho:N^2<=8*m*D.card:=by have:N<=2*(N - 1):=(by omega);nlinarith
 calc N^4<=(8*m*D.card)^2:=by rw [show N^4=(N^2)^2 by ring];exact Nat.pow_le_pow_left ho 2
  _=64*m^2*D.card^2:=by ring
  _<=256*m^3:=by linarith [Xr (64*m^2) hn]
def zb (m j:ℕ):Q4:=exp (2*pi*I*(j:Q4) / (m:Q4))
lemma zQ (m j:ℕ) :
 zb m j=exp (((2*pi*(j:Q3) / (m:Q3):Q3):Q4)*I):=by unfold zb;congr 1;push_cast;ring
lemma rE (m j:ℕ):zb m j=E (2*pi*j / m):=zQ m j
lemma nR (m j:ℕ) : ‖zb m j‖ = 1:=by rw [rE];exact norm_exp_ofReal_mul_I _
lemma zk (m:ℕ):Function.Injective (λ j:Fin m => zb m j.1):=λ a b h => by
 dsimp only at h
 obtain ⟨n,hn⟩:=Complex.exp_eq_one_iff.mp (show E (2*pi*((a.1:Q3) - b.1) / m)=1 by
  rw [show 2*pi*((a.1:Q3) - b.1) / m=2*pi*a.1 / m - 2*pi*b.1 / m by ring,Es,<- rE,<- rE,h,div_self (by rw [rE];exact exp_ne_zero _)])
 have hi:2*pi*((a.1:Q3) - b.1) / m=(n:Q3)*(2*pi):=by have:=Q9 Complex.im hn;simp at this;linarith
 have hm:(0:Q3) < m:=Xu.mpr (lt_of_le_of_lt (Nat.zero_le _) a.2);have hZ:(a.1:ℤ) - b.1=n*m:=by
  exact_mod_cast (show ((a.1:Q3) - b.1)=(n:Q3)*m by have:(2*pi:Q3)≠0:=(by positivity);field_simp at hi;nlinarith)
 have:(a.1:ℤ) < m:=by exact_mod_cast a.2
 have:(b.1:ℤ) < m:=by exact_mod_cast b.2
 have h0:n=0:=by by_contra hne;rcases Xp hne with h | h <;> nlinarith
 rw [h0,Xy] at hZ;exact Qf (by omega)
theorem q06 (m:ℕ) (hm:0 < m) (p:Q4) (hN:p≠0) (hp1 : ‖p‖ ≠ 1) :
  ((Finset.univ:Q7 (Fin m)).filter (λ j =>
   ∃ k:Fin m,k≠j /\ ∃ t:Q3,
    p=zb m j.1+(t:Q4)*(zb m k.1 - zb m j.1))).card <=
   Nat.ceil (200*(m:Q3)^(5 / 6:Q3)):=by
 set r:Q3:=‖p‖;set β:Q3:=Complex.arg p;have h9:0 < r:=norm_pos_iff.mpr hN;have ho:(0:Q3) < m:=Xu.mpr hm;have hf:0 < 2*pi:=by positivity
 have hJ:E (-β)≠0:=exp_ne_zero _;have hT:E (-β)*p=r:=by
  conv_lhs => rw [<- Complex.norm_mul_exp_arg_mul_I p]
  rw [show exp ((β:Q4)*I)=E β from rfl,<- XB,XA (E (-β)),XB,<- Ea];simp [E,r]
 let ζ k:=zb m k;let w (j:Fin m):Q4:=E (-β)*ζ j.1;let H:=(univ:Q7 (Fin m)).filter (λ j => ∃ k:Fin m,k≠j /\ ∃ t:Q3,p=ζ j.1+(t:Q4)*(ζ k.1 - ζ j.1))
 let raw (j:Fin m):Q3:=2*pi*j.1 / m - β;let sh (j:Fin m):ℤ:=Int.floor (raw j / (2*pi));let ang (j:Fin m):Q3:=raw j - 2*pi*sh j;have vh (j:Fin m):0<=ang j/\ang j < 2*pi:=by
  have:=(le_div_iff₀ hf).mp (Int.floor_le (raw j / (2*pi)));have:=(div_lt_iff₀ hf).mp (Int.lt_floor_add_one (raw j / (2*pi)));dsimp [ang,sh];constructor <;> linarith
 have hd (j:Fin m):w j=E (ang j):=by
  have h1:E (-(2*pi*sh j))=1:=by
   dsimp [E];rw [show ((-(2*pi*sh j):Q3):Q4)*I=((-sh j:ℤ):Q4)*(2*pi*I) by push_cast;ring]
   exact Complex.exp_int_mul_two_pi_mul_I _
  dsimp [w,ζ,ang,raw];rw [rE,<- Ea,<- XG (E _),<- h1,<- Ea];congr 1;ring
 have vb:Function.Injective ang:=fun a b h => zk m (Xi hJ (by change w a=w b;rw [hd,hd,h]))
 set h4:=sh ⟨0,hm⟩;have hsh (j:Fin m):sh j=h4\/sh j=h4+1:=by
  have h0:raw ⟨0,hm⟩<=raw j:=by dsimp [raw];simp;positivity
  have hj:(j.1:Q3) < m:=by exact_mod_cast j.2
  have h1:raw j < raw ⟨0,hm⟩+2*pi:=by dsimp [raw];simp;rw [div_lt_iff₀ ho];nlinarith [pi_pos]
  have hlo:h4<=sh j:=Int.floor_mono (div_le_div_of_nonneg_right h0 hf.le);have:sh j < h4+2:=by
   exact_mod_cast (show (sh j:Q3) < h4+2 by
    have:=Int.floor_le (raw j / (2*pi));have:=Int.lt_floor_add_one (raw ⟨0,hm⟩ / (2*pi))
    have:=div_lt_div_of_pos_right h1 hf;rw [add_div,div_self hf.ne'] at this;linarith)
  omega
 let ψ (x:Q3):Q3:=pi / 2 - arctan ((cos x - r) / sin x);have h5 (x:Q3):0 < ψ x/\ψ x < pi:=by
  dsimp [ψ];exact ⟨by linarith [Real.arctan_lt_pi_div_two ((cos x - r) / sin x)],by linarith [Real.neg_pi_div_two_lt_arctan ((cos x - r) / sin x)]⟩
 have h7 (x:Q3):0 < sin (ψ x):=sin_pos_of_pos_of_lt_pi (h5 x).1 (h5 x).2;have h8 (x:Q3) (hx:sin x≠0):E x - r=((sin x / sin (ψ x):Q3):Q4)*E (ψ x):=by
  have hs:=(h7 x).ne';have hc:cos (ψ x)=(cos x - r) / sin x*sin (ψ x):=by
   rw [<- div_eq_iff hs,show cos (ψ x)=sin (arctan _) from Real.cos_pi_div_two_sub _,
    show sin (ψ x)=cos (arctan _) from Real.sin_pi_div_two_sub _,<- Real.tan_eq_sin_div_cos,Real.tan_arctan]
  apply Complex.ext <;> simp only [E,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im,Xy,sub_zero,XE,hc] <;> field_simp [hx,hs]
 have hψ' (x:Q3) (hx:sin x≠0):HasDerivAt ψ ((1 - r*cos x) / (sin x^2*(1+((cos x - r) / sin x)^2))) x:=by
  refine ((hasDerivAt_const x (pi / 2)).sub ((Real.hasDerivAt_arctan _).comp x (((Real.hasDerivAt_cos x).sub_const r).div (Real.hasDerivAt_sin x) hx))).congr_deriv ?_
  simp only [Pi.div_apply];have h1:1+((cos x - r) / sin x)^2≠0:=by positivity
  have h2:sin x^2≠0:=Xd 2 hx;have:=Real.sin_sq_add_cos_sq x;field_simp [h1,h2];nlinarith
 have hg (j:Fin m) (hj:j∈H) (hl:sin (ang j)≠0) :
   ∃ k:Fin m,∃ n:ℤ,ψ (ang j)=pi*((j.1+k.1:ℕ):Q3) / m+pi / 2 - β+n*pi:=by
  obtain ⟨k,_,t,ht⟩:=(QG.mp hj).2;set a:=pi*((j.1+k.1:ℕ):Q3) / m;set b:=pi*((k.1:Q3) - j.1) / m;set φ:=a+pi / 2 - β;have v7:w k - w j=E φ*((2*sin b:Q3):Q4):=by
   dsimp [w,ζ];rw [rE,rE,<- Ea,<- Ea,
    show -β+2*pi*k.1 / m=(a - β)+b by dsimp [a,b];push_cast;ring,
    show -β+2*pi*j.1 / m=(a - β) + -b by dsimp [a,b];push_cast;ring,Ea,Ea,<- mul_sub,
    show E b - E (-b)=I*((2*sin b:Q3):Q4) by
     apply Complex.ext <;> simp only [E,sub_re,sub_im,mul_re,mul_im,Complex.I_re,Complex.I_im,
      ofReal_re,ofReal_im,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg] <;> ring,
    show E φ=E (a - β)*I by rw [show φ=(a - β)+pi / 2 by dsimp [φ];ring,Ea];simp [E,Complex.exp_pi_div_two_mul_I]];ring
  have vg:w j - r=((-t*(2*sin b):Q3):Q4)*E φ:=by
   have h1:=Q9 (E (-β) * ·) ht;rw [hT,mul_add,mul_left_comm,mul_sub] at h1;rw [show w j - r = -(t:Q4)*(w k - w j) by dsimp [w];linear_combination -h1,v7];push_cast;ring
  have hU:=Q9 (· * E (-φ)) ((hd j▸h8 (ang j) hl).symm.trans vg);rw [XB,XB,<- Ea,<- Ea,add_neg_cancel,show E 0=1 by simp [E],XG] at hU
  have hR:=Q9 Complex.im hU;simp only [E,mul_im,ofReal_re,ofReal_im,exp_ofReal_mul_I_im,Xy,XE] at hR;obtain ⟨n,hn⟩:=Real.sin_eq_zero_iff.mp ((X8.mp hR).resolve_left (X9 hl (h7 _).ne'));exact ⟨k,n,by dsimp [φ,a] at hn;linarith⟩
 have vm (s:ℤ) (u v:Q3) (sg:ℤ) (hL:sg=1\/sg = -1)
   (hh:∀ x∈Set.Ioo u v,sin x≠0) (hp:StrictMonoOn (λ x => (sg:Q3)*ψ x) (Set.Ioo u v)) :
   ((H.filter (λ j => sh j=s/\u < ang j/\ang j < v)).card:Q3)<=4*(m:Q3)^(5 / 6:Q3):=by
  let J:=H.filter (λ j => sh j=s/\u < ang j/\ang j < v)
  let θ (j:Fin m):Q3:=(sg:Q3)*ψ (ang j) / pi;have v8:J.card^4<=256*m^3:=by
   refine p4 m hm J θ ?_ ?_ ?_ ?_
   · intro i hi j hj vd
     obtain ⟨_,hW,hq,hD⟩:=QG.mp (QW.mp hi);obtain ⟨_,hl,hF,hA⟩:=QG.mp (QW.mp hj);have hu:ang i < ang j:=by
      dsimp [ang,raw];rw [hW,hl];have:(i.1:Q3) < j.1:=by exact_mod_cast vd
      have:2*pi*i.1 / m < 2*pi*j.1 / m:=by gcongr
      linarith
     exact div_lt_div_of_pos_right (hp ⟨hq,hD⟩ ⟨hF,hA⟩ hu) pi_pos
   · intro i _ j _
     have:=h5 (ang i);have:=h5 (ang j);rcases hL with rfl | rfl <;> (dsimp [θ];simp only [Int.cast_one,Int.cast_neg,XH,neg_mul,<- sub_div];rw [div_le_one pi_pos];linarith)
   · intro i hi j hj
     obtain ⟨hY,_,hq,hD⟩:=QG.mp hi;obtain ⟨vk,_,hF,hA⟩:=QG.mp hj;obtain ⟨ki,ni,hw⟩:=hg i hY (hh _ ⟨hq,hD⟩);obtain ⟨kj,nj,hy⟩:=hg j vk (hh _ ⟨hF,hA⟩);refine ⟨sg*((i.1+ki.1:ℤ) - (j.1+kj.1:ℤ)+m*(ni - nj)),?_⟩;dsimp [θ];rw [hw,hy];have:=pi_pos.ne';push_cast;field_simp [ho.ne',this];ring
   · intro a ha0 hV k
     let F:=J.filter (λ j => ∃ h:j.1+a < m,(⟨j.1+a,h⟩:Fin m)∈J/\(m:Q3)*(θ ⟨j.1+a,h⟩ - θ j)=(k:Q3))
     have vc:ζ a≠1:=λ h1 => by
      have:a=0:=Q9 Fin.val (zk m (a₁:=⟨a,hV⟩) (a₂:=⟨0,hm⟩) (h1.trans (by simp [zb])))
      omega
     rw [<- Ql F (zk m)];refine le2 p (ζ a) (E ((sg:Q3)*k*pi / m)) hN hp1 (nR m a) vc (norm_exp_ofReal_mul_I _) _ λ z hz => ?_
     obtain ⟨j,v3,rfl⟩:=QH.mp hz;obtain ⟨v9,hu,hE,hθ⟩:=QG.mp v3;let j':Fin m:=⟨j.1+a,hu⟩;refine ⟨nR m j.1,fun h => hp1 (by rw [show r = ‖p‖ from rfl,<- h];exact nR m j.1),?_⟩
     have hQ:sin (ang j)≠0:=hh _ (by have:=(QG.mp v9).2;exact ⟨this.2.1,this.2.2⟩)
     have vf:sin (ang j')≠0:=hh _ (by have:=(QG.mp hE).2;exact ⟨this.2.1,this.2.2⟩)
     have ha:ψ (ang j') - ψ (ang j)=(sg:Q3)*k*pi / m:=by
      have hs:(sg:Q3)*sg=1:=by rcases hL with rfl | rfl <;> norm_num
      dsimp [θ,j'] at hθ ⊢;have:=pi_pos.ne';field_simp [ho.ne',this] at hθ ⊢;linear_combination (sg:Q3)*hθ - (ψ (ang j') - ψ (ang j))*m*hs
     have va:ζ a*ζ j.1=ζ j'.1:=by dsimp [ζ];rw [rE,rE,rE,<- Ea];congr 1;dsimp [j'];push_cast;ring
     have v6:(ζ a*ζ j.1 - p) / (ζ j.1 - p)=(w j' - r) / (w j - r):=by rw [va,<- mul_div_mul_left _ _ hJ,mul_sub,mul_sub,hT]
     refine ⟨(sin (ang j') / sin (ψ (ang j'))) / (sin (ang j) / sin (ψ (ang j))),?_⟩;rw [v6,hd j',hd j,h8 (ang j') vf,h8 (ang j) hQ,show E ((sg:Q3)*k*pi / m)=E (ψ (ang j')) / E (ψ (ang j)) by rw [<- Es,ha]]
     have v4:((sin (ang j) / sin (ψ (ang j)):Q3):Q4)≠0:=ofReal_ne_zero.mpr (X9 hQ (h7 _).ne');have he:E (ψ (ang j))≠0:=exp_ne_zero _;push_cast;field_simp [v4,he]
  refine le_of_pow_le_pow_left₀ (by norm_num:4≠0) (by positivity) ?_
  have h1:(J.card:Q3)^4<=256*(m:Q3)^3:=by exact_mod_cast v8
  have h2:(m:Q3)^3<=((m:Q3)^(5 / 6:Q3))^4:=by
   rw [<- rpow_natCast ((m:Q3)^_),<- Real.rpow_mul ho.le,<- rpow_natCast (m:Q3)];exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by norm_num)
  linarith [show (4*(m:Q3)^(5 / 6:Q3))^4=256*((m:Q3)^(5 / 6:Q3))^4 by ring]
 let α:Q3:=if r < 1 then 0 else arccos (1 / r);have h6:0<=α/\α < pi:=by
  dsimp [α];split_ifs
  · exact ⟨le_rfl,pi_pos⟩
  · exact ⟨Real.arccos_nonneg _,lt_trans (Real.arccos_lt_pi_div_two.mpr (by positivity)) (by linarith [pi_pos])⟩
 have hK (hr:¬ r < 1):cos α=1 / r:=by
  dsimp [α];rw [if_neg hr];exact Real.cos_arccos (by linarith [show (0:Q3) < 1 / r by positivity]) ((div_lt_one h9).mpr (Xn (not_lt.mp hr) hp1.symm)).le
 have vi (u v:Q3) (sg:ℤ) (h:∀ x∈Set.Ioo u v,sin x≠0/\0 < (sg:Q3)*(1 - r*cos x)) :
   StrictMonoOn (λ x => (sg:Q3)*ψ x) (Set.Ioo u v):=
  strictMonoOn_of_deriv_pos (convex_Ioo u v)
   (λ x hx => ((hψ' x (h x hx).1).const_mul _).differentiableAt.continuousAt.continuousWithinAt)
   fun x hx => by rw [interior_Ioo] at hx;rw [((hψ' x (h x hx).1).const_mul _).deriv,<- mul_div_assoc];exact div_pos (h x hx).2 (mul_pos (sq_pos_of_ne_zero (h x hx).1) (by positivity))
 have hG (x:Q3) (hx:x∈Set.Ioo 0 α):sin x≠0/\0 < (-1:ℤ)*(1 - r*cos x):=by
  have vj:¬ r < 1:=fun hr => by dsimp [α] at hx;rw [if_pos hr] at hx;linarith [hx.1,hx.2]
  refine ⟨(sin_pos_of_pos_of_lt_pi hx.1 (lt_trans hx.2 h6.2)).ne',?_⟩;have hc:=strictAntiOn_cos ⟨hx.1.le,(lt_trans hx.2 h6.2).le⟩ ⟨h6.1,h6.2.le⟩ hx.2;rw [hK vj] at hc;have:=mul_lt_mul_of_pos_left hc h9;rw [mul_one_div_cancel h9.ne'] at this;simp;linarith
 have hO (x:Q3) (hx:x∈Set.Ioo α pi):sin x≠0/\0 < (1:ℤ)*(1 - r*cos x):=by
  refine ⟨(sin_pos_of_pos_of_lt_pi (lt_of_le_of_lt h6.1 hx.1) hx.2).ne',?_⟩
  by_cases hr:r < 1
  · simp;nlinarith [Real.cos_le_one x]
  · have hc:=strictAntiOn_cos ⟨h6.1,h6.2.le⟩ ⟨(lt_of_le_of_lt h6.1 hx.1).le,hx.2.le⟩ hx.1;rw [hK hr] at hc
    have:=mul_lt_mul_of_pos_left hc h9;rw [mul_one_div_cancel h9.ne'] at this;simp;linarith
 let Iv:Fin 4->Q3 × Q3:=![(0,α),(α,pi),(pi,2*pi - α),(2*pi - α,2*pi)];let sg:Fin 4->ℤ:=![-1,1,1,-1];have hI (k:Fin 4) (x:Q3) (hx:x∈Set.Ioo (Iv k).1 (Iv k).2):sin x≠0/\0 < (sg k:Q3)*(1 - r*cos x):=by
  fin_cases k
  · exact hG x hx
  · exact hO x hx
  · simp [Iv] at hx;have h:=hO (2*pi - x) ⟨by linarith [hx.2],by linarith [hx.1]⟩;rw [sin_two_pi_sub,cos_two_pi_sub] at h;exact ⟨Xc.mp h.1,h.2⟩
  · simp [Iv] at hx;have h:=hG (2*pi - x) ⟨by linarith [hx.2],by linarith [hx.1]⟩;rw [sin_two_pi_sub,cos_two_pi_sub] at h;exact ⟨Xc.mp h.1,h.2⟩
 let bs:Q7 Q3:=univ.image ![0,α,pi,2*pi - α];let B:=H.filter (λ j => ang j∈bs)
 let Pc (q:Fin 2 × Fin 4):=H.filter (λ j => sh j=h4+q.1.1/\(Iv q.2).1 < ang j/\ang j < (Iv q.2).2)
 have hB:B.card<=4:=by
  rw [<- Ql B vb];exact (Qn fun x hx => by obtain ⟨j,hj,rfl⟩:=QH.mp hx;exact (QG.mp hj).2).trans (Qu.trans (by simp))
 have hZ:H⊆B∪univ.biUnion Pc:=λ j hj => by
  by_cases hH:ang j∈bs
  · exact QK _ (QG.mpr ⟨hj,hH⟩)
  · have hbd':∀ k:Fin 4,ang j≠![0,α,pi,2*pi - α] k:=λ k e => hH (QH.mpr ⟨k,QX _,e.symm⟩)
    have hb:=vh j;obtain ⟨k,hk⟩:∃ k:Fin 4,(Iv k).1 < ang j/\ang j < (Iv k).2:=by
     rcases Xp (hbd' 1) with h1 | h1
     · exact ⟨0,Xn hb.1 (hbd' 0).symm,h1⟩
     · rcases Xp (hbd' 2) with h2 | h2
       · exact ⟨1,h1,h2⟩
       · rcases Xp (hbd' 3) with h3 | h3
         · exact ⟨2,h2,h3⟩
         · exact ⟨3,h3,hb.2⟩
    obtain ⟨b,v5⟩:∃ b:Fin 2,sh j=h4+b.1:=(hsh j).elim (fun h => ⟨0,by simpa using h⟩) fun h => ⟨1,by simpa using h⟩
    exact QL _ (QV.mpr ⟨(b,k),QX _,QG.mpr ⟨hj,v5,hk⟩⟩)
 have hc:(H.card:Q3)<=B.card + ∑ q:Fin 2 × Fin 4,((Pc q).card:Q3):=by
  exact_mod_cast (Qn hZ).trans ((Qo _ _).trans (Nat.add_le_add_left Qp _))
 have hS : ∑ q:Fin 2 × Fin 4,((Pc q).card:Q3)<=32*(m:Q3)^(5 / 6:Q3):=by
  calc ∑ q:Fin 2 × Fin 4,((Pc q).card:Q3)
    <= ∑ _:Fin 2 × Fin 4,(4*(m:Q3)^(5 / 6:Q3)):=QZ fun ⟨_,k⟩ _ => vm _ _ _ (sg k) (by fin_cases k <;> simp [sg]) (fun x hx => (hI k x hx).1) (vi _ _ _ (hI k))
   _=32*(m:Q3)^(5 / 6:Q3):=by simp;ring
 have:(1:Q3)<=(m:Q3)^(5 / 6:Q3):=Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)
 have:(B.card:Q3)<=4:=by exact_mod_cast hB
 exact_mod_cast (show (H.card:Q3)<=200*(m:Q3)^(5 / 6:Q3) by linarith).trans (Nat.le_ceil _)
end
end G7
export G7 (zb zQ zk q06)
end E_
end
section
open scoped BigOperators Classical
open Finset hiding pi
open Real (cos sin pi pi_ne_zero cos_sq_add_sin_sq cos_sub sin_sub sin_add cos_add cos_eq_one_iff sin_eq_zero_iff cos_eq_zero_iff)
namespace E_
namespace G8
open RP2 hiding mk
abbrev M:=AddCircle (1:Q3)
abbrev d6:=Q7
abbrev DE:=DecidableEq
abbrev DP {u}:=@DecidablePred u
abbrev NE {u} {s:d6 u}:=@not_nonempty_iff_eq_empty u s
abbrev UD {u} [DE u] {s t:d6 u} (h:Disjoint s t):=Qq h
abbrev cA {u v} (f:u->v) {a b}:=@Q9 u v a b f
abbrev IJ:=@Function.Injective
abbrev V:=jk
abbrev J:=q0g
abbrev Y:=qK
abbrev cI:=j9
abbrev iI:=kv
lemma cN (a:M):¬inc (V a) z8:=kc a
lemma iN (b:M):inc (J b) z8:=q0o b
abbrev wI {a2 a4 a6}:=@zO a2 a4 a6
abbrev aI:=zh
lemma d1 (x y:Q3):![x,y,(1:Q3)]≠0:=λ h=>by simpa using Q8 h 2
def d4:RP2:=RP2.mk ![0,0,1] (d1 0 0)
abbrev aR (a:M):=Quotient.exists_rep a
abbrev N {u} {s:d6 u} {p} [DP p] {a} (h:a∈s.filter p):=QG.1 h
abbrev F2 {u} {s:d6 u} {p} [DP p] {a} (h:a∈s/\p a):=QG.2 h
abbrev W {u v} [DE v] {s:d6 u} {f:u->v} {b} (h:b∈s.image f):=QH.1 h
abbrev I2 {u v} [DE v] {s:d6 u} {f:u->v} {b} (h:∃ a∈s,f a=b):=QH.2 h
abbrev IM {u v} [DE v] (f:u->v) {s:d6 u} {a} (h:a∈s):=QI f h
abbrev S1 {u} [DE u] {s t:d6 u} {a} (h:a∈s\t):=QM.1 h
abbrev S2 {u} [DE u] {s t:d6 u} {a} (h:a∈s/\a∉t):=QM.2 h
abbrev U1 {u} [DE u] {s t:d6 u} {a} (h:a∈s∪t):=QJ.1 h
abbrev E1 {u} [DE u] {s:d6 u} {a b} (h:a∈s.erase b):=QO.1 h
abbrev d2 {u} {s:d6 u} {p} [DP p]:=QD p s
abbrev CD {u} [DE u] {s t:d6 u} (h:s⊆t):=card_sdiff_add_card_eq_card h
abbrev U {p q}:=@zx p q
abbrev jr {p q}:=@zw p q
abbrev ej {p q l}:=@qw p q l
abbrev d9 {u v} [DE v] (s:d6 u) {f:u->v} (h:IJ f):=Ql s h
abbrev CL {u} {s t:d6 u}:=@Qn u s t
abbrev SC {a b c}:=@wn a b c
lemma AE (s t:Q3):(s:M)=(t:M)↔∃ k:ℤ,t-s=k:=by rw[QuotientAddGroup.eq,AddSubgroup.mem_zmultiples_iff];simp[zsmul_eq_mul,sub_eq_neg_add,eq_comm]
lemma A0 (t:Q3):(t:M)=0↔∃ k:ℤ,t=k:=by rw[show (0:M)=((0:Q3):M) from rfl,AE];exact⟨λ⟨k,_⟩=>⟨-k,by push_cast;linarith⟩,λ⟨k,_⟩=>⟨-k,by push_cast;linarith⟩⟩
lemma IV {a b c x y z:Q3} {d e}:inc (RP2.mk ![a,b,c] d) (RP2.mk ![x,y,z] e)↔a*x+b*y+c*z=0:=by rw[qu];rfl
lemma IR {a b c:Q3} {h} {l:RP2}:inc (RP2.mk ![a,b,c] h) l↔a*l.rep 0+b*l.rep 1+c*l.rep 2=0:=by
 conv_lhs=>rw[<-qT l]
 rw[qu];rfl
lemma d7 {t a b c:Q3} {h}:inc (V t) (RP2.mk ![a,b,c] h)↔cos (2*pi*t)*a+sin (2*pi*t)*b+c=0:=by rw[V,z4,IV,XH]
lemma NV {t a b c:Q3} {h}:inc (J t) (RP2.mk ![a,b,c] h)↔sin (pi*t)*a+cos (pi*t)*b=0:=by rw[J,wM,IV,Xy,XE]
lemma u2 {u} [DE u] {S A B:d6 u} (h:∀ x∈S,x∈A\/x∈B) : #S<=#A+#B:=(CL λ x a=>QJ.2 (h x a)).trans (Qo _ _)
lemma u3 {u} [DE u] {S A B C:d6 u} (h:∀ x∈S,x∈A\/x∈B\/x∈C) : #S<=#A+#B+#C:=(u2 λ x a=>(h x a).imp_right QJ.2).trans (by linarith[Qo B C])
lemma K2 {u} [DE u] {S G:d6 u} {P Q:u->Prop} {a b} (h:∀ x∈S,P x->Q x->x∈G) (d:∀ A⊆S,(∀ x∈A,¬P x)->#A<=a) (e:∀ A⊆S,(∀ x∈A,¬Q x)->#A<=b) : #S<=#G+a+b:=(u3 λ x c=>if p:P x then if q:Q x then .inl (h x c p q) else .inr (.inr (F2 ⟨c,q⟩)) else .inr (.inl (F2 ⟨c,p⟩))).trans (by linarith[d _ d2 λ _ h=>(N h).2,e _ d2 λ _ h=>(N h).2])
lemma K3 {u} [DE u] {S G:d6 u} {P Q R:u->Prop} {a b c} (h:∀ x∈S,P x->Q x->R x->x∈G) (e:∀ A⊆S,(∀ x∈A,¬P x)->#A<=a) (f:∀ A⊆S,(∀ x∈A,¬Q x)->#A<=b) (g:∀ A⊆S,(∀ x∈A,¬R x)->#A<=c) : #S<=#G+a+b+c:=(K2 (G:=G∪S.filter (¬R ·)) (λ x d p q=>if r:R x then QK _ (h x d p q r) else QL _ (F2 ⟨d,r⟩)) e f).trans (by linarith[Qo G (S.filter (¬R ·)),g _ d2 λ _ h=>(N h).2])
lemma EL {u v} [DE u] {A:d6 u} {Q:d6 v} {R:u->v->Prop} {k} (d:∀ a∈A,∃ q∈Q,R a q) (e:∀ q∈Q,∀ B⊆A,(∀ a∈B,R a q)->#B<=k) : #A<=k*#Q:=(CL (t:=Q.biUnion λ q=>A.filter (R · q)) λ a c=>by rcases d a c with⟨q,b,f⟩;exact QV.2 ⟨q,b,F2 ⟨c,f⟩⟩).trans (Qp.trans ((QZ λ q b=>e q b _ d2 λ _ h=>(N h).2).trans (by simp[XA])))
lemma IL {u v} [DE v] {S:d6 u} {T:d6 v} (f:u->v) (b:IJ f) (h:∀ a∈S,f a∈T) : #S<=#T:=by rw[<-d9 S b];exact CL λ _ c=>by rcases W c with⟨a,d,rfl⟩;exact h a d
lemma I0 {u v} [DE v] {S:d6 u} {T:d6 v} (f:u->v) (b:Set.InjOn f S) (h:∀ a∈S,f a∈T) : #S<=#T:=by rw[<-Qm b];exact CL λ _ c=>by rcases W c with⟨a,d,rfl⟩;exact h a d
lemma IF {u v} [DE v] {f:u->v} (a:IJ f) (P:d6 u) (Q:v->Prop) [DP Q] [DP λ x=>Q (f x)] : #((P.image f).filter Q) = #(P.filter (Q <| f ·)):=by rw[show (P.image f).filter Q=(P.filter (Q <| f ·)).image f by ext q;simp only [QG,QH];grind,d9 _ a]
lemma OP {P:d6 RP2} {p q l:RP2} (g:p∈P) (i:q∈P) (c:p≠q) (d:inc p l) (f:inc q l) (h:∀ r∈P,inc r l->r=p\/r=q):l∈Y P:=by rw[wi,show qJ P l={p,q} by ext r;simp only [qJ,QG,QQ,QS];exact⟨λ⟨a,b⟩=>h r a b,λ | .inl e=>e▸⟨g,d⟩ | .inr e=>e▸⟨i,f⟩⟩,Qv c]
lemma SD {u v} [DE u] [DE v] (f:u->v) (a:IJ f) (A B:d6 u) : #(A.image f\B.image f) = #(A\B):=by rw[show A.image f\B.image f=(A\B).image f by ext;simp;grind,d9 _ a]
lemma FL {u v} [DE v] (S:d6 u) (f:u->v) (k:ℕ) (h:∀ b∈S.image f,#(S.filter (f · = b))<=k) : #S<=k*#(S.image f):=(card_eq_sum_card_fiberwise λ _ a=>IM f a).symm▸(QZ h).trans (by simp[XA])
lemma CS {G:Type*} [AddCommGroup G] (H:AddSubgroup G) (c:d6 G) (j:∀ g,g∈c↔g∈H) (A:d6 G) (u v:G) (D:ℕ) (hu : #(A\c.image (u+·))+#(c.image (u+·)\A)<=D) (hv : #(A\c.image (v+·))+#(c.image (v+·)\A)<=D) (k:2*D<#A):v-u∈H:=by
 have h:(c.image (u+·)∩c.image (v+·)).Nonempty:=by by_contra d;rw[NE] at d;have:=u2 (S:=A) (A:=A\c.image (u+·)) (B:=A\c.image (v+·)) λ a e=>if f:a∈c.image (u+·) then .inr (S2 ⟨e,λ i=>QY a (d▸QN.2 ⟨f,i⟩)⟩) else .inl (S2 ⟨e,f⟩);omega
 rcases h with⟨_,l⟩;rcases QN.1 l with⟨f,i⟩;rcases W f with⟨a,e,rfl⟩;rcases W i with⟨b,n,d⟩;exact (show v-u=a-b from sub_eq_sub_iff_add_eq_add.2 (by rw[d,XC]))▸H.sub_mem ((j a).1 e) ((j b).1 n)
def PR {u v} (f:u->v) (S:d6 v):d6 u:=S.biUnion λ q=>if h:∃ a,f a=q then {h.choose} else ∅
lemma MP {u v} {f:u->v} (g:IJ f) {S:d6 v} {a:u}:a∈PR f S↔f a∈S:=by
 simp only [PR,QV];constructor
 · rintro⟨q,c,d⟩;split_ifs at d with h;exact (QS.1 d▸h.choose_spec)▸c;simp at d
 · intro c;have e:∃ b,f b=f a:=⟨a,rfl⟩;exact⟨f a,c,by rw[XK e,QS];exact g e.choose_spec.symm⟩
lemma IP {u v} {f:u->v} (d:IJ f) {S:d6 v} (g:∀ q∈S,∃ a,f a=q):(PR f S).image f=S:=by ext q;simp only [QH,MP d];exact⟨λ⟨_,h,e⟩=>e▸h,λ b=>let ⟨a,c⟩:=g q b;⟨a,c▸b,c⟩⟩
lemma BA {G:Type*} [AddCommGroup G] (P:d6 RP2) (A B:d6 G) (f1 f2:G->RP2) (d:IJ f1) (s:A.image f1⊆P) (n K:ℕ) (ad:10^8*K<=n) (ae:0<n) (I:n<=#A+K) (L : #A<=n+K) (af:n<=#B+K) (ag : #B<=n+K) (ar : #A+4*#(Y P)+2*#(P\(A.image f1∪B.image f2))*#A<=K*n) (h3:∀ a1∈A,∀ a2∈A,∀ h:a1≠a2,∀ q∈A.image f1∪B.image f2,inc q (join (f1 a1) (f1 a2) (d.ne h))->q=f1 a1\/q=f1 a2\/ -(a1+a2)∈B) (ah:∀ l,∀ a∈A,inc (f1 a) l->∀ T⊆A,(∀ b∈T,b≠a/\inc (f1 b) l)->#T<=2):∃(H:AddSubgroup G) (i:d6 G) (x:G),(∀ g,g∈i↔g∈H)/\ #(A\i.image (x+·))+#(i.image (x+·)\A)<=8*K/\ #(B\i.image (-(2•x)+·))+#(i.image (-(2•x)+·)\B)<=8*K/\#A<=#i+8*K:=by
 set O1:=P\(A.image f1∪B.image f2);set O:=B.image (-·);have X : #O = #B:=d9 B neg_injective;set a0:=(A×ˢA).filter λ p=>p.1+p.2∉O
 have a3 : #a0<=K*n:=by
  have:=K3 (S:=a0) (G:=∅) (P:=λ p=>p.1≠p.2) (Q:=λ p=>∀ h:p.1≠p.2,join (f1 p.1) (f1 p.2) (d.ne h)∉Y P) (R:=λ p=>∀ h:p.1≠p.2,∀ q∈O1,¬inc q (join (f1 p.1) (f1 p.2) (d.ne h))) (c:=2*#O1*#A)
   (λ p k he ho aj=>by
    exfalso;have hn:=d.ne he;set m:=join (f1 p.1) (f1 p.2) hn;rcases QU.1 (N k).1 with⟨v,z⟩;have a4:({f1 p.1,f1 p.2}:d6 RP2)⊆qJ P m:=by simp[insert_subset_iff,qJ,m,s (IM _ v),s (IM _ z),U,jr]
    obtain⟨q,hq⟩:=QB.1 (show 0<#(qJ P m\{f1 p.1,f1 p.2}) by have:=card_sdiff_of_subset a4;have:=CL a4;rw[Qv hn] at *;have : #(qJ P m)≠2:=λ h=>ho he (wi.2 h);omega);rcases S1 hq with⟨ak,a5⟩;rcases N ak with⟨al,a6⟩;have am:q∈A.image f1∪B.image f2:=by by_contra h;exact aj he q (S2 ⟨al,h⟩) a6
    rcases h3 p.1 v p.2 z he q am a6 with rfl | rfl | hB
    · exact a5 (mem_insert_self _ _)
    · exact a5 (mem_insert_of_mem (QT _))
    · exact (N k).2 (I2 ⟨-(p.1+p.2),hB,XJ _⟩))
   (λ _ hS hD=>I0 Prod.fst (λ _ v _ z e=>Qe e ((not_not.1 (hD _ v)).symm.trans (e.trans (not_not.1 (hD _ z))))) λ _ h=>(QU.1 (N (hS h)).1).1)
   (λ T t hO=>by
    let j:G × G->RP2:=λ p=>if h:p.1≠p.2 then join (f1 p.1) (f1 p.2) (d.ne h) else d4;have hO':∀ p∈T,∃ h:p.1≠p.2,join (f1 p.1) (f1 p.2) (d.ne h)∈Y P:=λ p k=>by have:=hO p k;push Not at this;exact this
    have a7:T.image j⊆Y P:=λ _ hm=>by rcases W hm with⟨p,k,rfl⟩;rcases hO' p k with⟨h,ho⟩;rwa[show j p=_ from XK h]
    refine (FL T j 4 λ m hm=>?_).trans (Xr 4 (CL a7))
    refine (IL (T:=qJ P m×ˢqJ P m) (λ p:G × G=>(f1 p.1,f1 p.2)) (λ _ _ h=>Qe (d (Prod.ext_iff.1 h).1) (d (Prod.ext_iff.1 h).2)) λ p k=>?_).trans (by rw[Qx,wi.1 (a7 hm)])
    rcases N k with⟨a8,D⟩;rcases hO' p a8 with⟨h,_⟩;rw[show j p=_ from XK h] at D;rcases QU.1 (N (t a8)).1 with⟨v,z⟩
    exact QU.2 ⟨F2 ⟨s (IM _ v),D▸U _⟩,F2 ⟨s (IM _ z),D▸jr _⟩⟩)
   (λ T t hF=>by
    have h : #T<=2*#(O1×ˢA):=EL (Q:=O1×ˢA) (R:=λ p qa=>p.1=qa.2/\p.2≠qa.2/\∃ h:qa.1≠f1 qa.2,inc (f1 p.2) (join qa.1 (f1 qa.2) h))
     (λ p k=>by
      have:=hF p k;push Not at this;rcases this with⟨an,q,u,hi⟩;rcases QU.1 (N (t k)).1 with⟨r,_⟩;have o:q≠f1 p.1:=λ e=>(S1 u).2 (QK _ (I2 ⟨p.1,r,e.symm⟩))
      exact⟨(q,p.1),QU.2 ⟨u,r⟩,rfl,an.symm,o,ej o hi (U _)▸jr _⟩)
     (λ qa o B hB hR=>by
      rcases QU.1 o with⟨u,r⟩;have o':qa.1≠f1 qa.2:=λ e=>(S1 u).2 (QK _ (I2 ⟨qa.2,r,e.symm⟩))
      rw[<-Qm (f:=Prod.snd) λ _ v _ z e=>Qe ((hR _ v).1.trans (hR _ z).1.symm) e]
      exact ah _ qa.2 r (jr o') (B.image Prod.snd) (λ _ h=>by rcases W h with⟨p,k,rfl⟩;exact (QU.1 (N (t (hB k))).1).2)
       λ _ h=>by rcases W h with⟨p,k,rfl⟩;exact⟨(hR p k).2.1,(hR p k).2.2.2⟩)
    rw[Qx] at h;linarith)
  simp at this;omega
 have lr:∀ a:ℕ,n<=a+K->(n:Q3)-K<=a:=λ a h=>by linarith[show (n:Q3)<=a+K by exact_mod_cast h]
 obtain⟨H,i,x,y,hH,a9,aa,E⟩:=kY A A O n (K:Q3) (by positivity) (by exact_mod_cast ad) ae (lr _ I) (by exact_mod_cast L) (lr _ I) (by exact_mod_cast L) (X▸lr _ af) (by rw[X];exact_mod_cast ag) (by exact_mod_cast a3);have c8:∀{a b:ℕ},(a:Q3)+b<=8*(K:Q3)->a+b<=8*K:=λ h=>by exact_mod_cast (by push_cast;linarith:((_+_:ℕ):Q3)<=((8*K:ℕ):Q3))
 have ab:=c8 a9;have ap:=c8 aa;have C:=c8 E;have ac:=CS H i hH A x y (8*K) ab ap (by omega)
 rw[show i.image (x+y+·)=i.image (2•x+·) by
  ext w;simp only [QH,hH];constructor<;>rintro⟨a,r,rfl⟩
  · exact⟨y-x+a,H.add_mem ac r,by rw[two_nsmul];abel⟩
  · exact⟨-(y-x)+a,H.add_mem (H.neg_mem ac) r,by rw[two_nsmul];abel⟩] at C
 have aq:=u2 (S:=A) (A:=A\i.image (x+·)) (B:=i.image (x+·)) λ a r=>if h:a∈i.image (x+·) then .inr h else .inl (S2 ⟨r,h⟩);rw[d9 i (add_right_injective x)] at aq;refine⟨H,i,x,hH,ab,?_,by omega⟩
 rw[show i.image (-(2•x)+·)=(i.image (2•x+·)).image (-·) by
  ext w;simp only [image_image,QH,Function.comp_apply,hH];constructor<;>rintro⟨a,r,rfl⟩<;>exact⟨-a,H.neg_mem r,by abel⟩,
  show B=O.image (-·) by ext b;simp[O],SD (-·) neg_injective,SD (-·) neg_injective];exact C
lemma SL (E:ℕ) (P:d6 RP2) (y:q5 P) (l:RP2) (n : #(P.filter λ p=>¬inc p l)<=E) (C:4*E+2<=#P) : #P<=2*#(Y P):=by
 set O:=P.filter λ p=>¬inc p l;set L:=P.filter (inc · l);have S : #L+#O = #P:=Qr _;obtain⟨p0,o,b⟩:=y l;set O':=O.erase p0;have hO' : #O'<=E:=Qz.trans n;have c:∀ x∈L,p0≠x:=λ _ A e=>b (e▸(N A).2);have B:∀ x1∈L,∀ x2∈L,∀ m,inc p0 m->inc x1 m->inc x2 m->x1=x2:=λ _ g _ i _ T i1 i2=>by by_contra r;exact b (((ej r i1 i2).trans (ej r (N g).2 (N i).2).symm)▸T)
 set s:=L.filter λ x=>∀ q∈O',∀ h:p0≠q,¬inc x (join p0 q h);have X : #(L\s)+#s = #L:=CD d2;have a0 : #(L\s)<=1*#O':=EL (Q:=O') (R:=λ x q=>∃ h:p0≠q,inc x (join p0 q h)) (λ a D=>by have:=(S1 D).2;simp only [s,QG,(S1 D).1,true_and] at this;push Not at this;exact this) (λ q hq _ G H=>card_le_one.2 λ x1 g x2 i=>B x1 (S1 (G g)).1 x2 (S1 (G i)).1 (join p0 q (E1 hq).1.symm) (U _) (H x1 g).2 (H x2 i).2);let f:RP2->RP2:=λ x=>if h:p0≠x then join p0 x h else l
 have I : #s<=#(Y P):=I0 f
  (λ x1 g x2 i K=>by
   have n1:=c x1 (N g).1;have n2:=c x2 (N i).1
   simp only [f,XK n1,XK n2] at K;exact B x1 (N g).1 x2 (N i).1 _ (U n1) (jr n1) (K▸jr n2))
  λ x A=>by
   rcases N A with⟨j,t⟩;have d:=c x j;rw[show f x=join p0 x d from XK d];refine OP o (N j).1 d (U d) (jr d) λ z u v=>?_
   by_cases w:inc z l;exact .inr (B z (F2 ⟨u,w⟩) x j _ (U d) v (jr d))
   left;by_contra k;exact t z (QO.2 ⟨k,F2 ⟨u,w⟩⟩) (Qc k) (ej (Qc k) (U d) v▸jr d)
 omega
lemma W2 (a2 a4 a6:Q3) (S:d6 (qv a2 a4 a6).Point) (l:∀ P∈S,2•P=0) : #S<=4:=by
 let f:Polynomial Q3:=Polynomial.X^3+Polynomial.C a2*Polynomial.X^2+Polynomial.C a4*Polynomial.X+Polynomial.C a6;have k:f.natDegree=3:=by dsimp[f];compute_degree!
 have e:f≠0:=λ h=>by simp[h] at k
 let b:(qv a2 a4 a6).Point->Q3:=λ | .zero=>0 | .some x _ _=>x;have c:∀ x y h,(.some x y h:(qv a2 a4 a6).Point)∈S->y=0:=λ _ _ _ n=>by have d:=eq_neg_of_add_eq_zero_left (by simpa[two_nsmul] using l _ n);rw[wu] at d;linarith[(WeierstrassCurve.Affine.Point.some.inj d).2]
 have o : #(S.erase 0)<=3:=(I0 (T:=f.roots.toFinset) b
  (fun x g y i d => by cases x with | zero => exact ((E1 g).1 rfl).elim | some _ _ _ => cases y with | zero => exact ((E1 i).1 rfl).elim | some _ _ _ => have:=c _ _ _ (E1 g).2;have:=c _ _ _ (E1 i).2;dsimp [b] at d;subst_vars;rfl)
  (fun x j => by cases x with | zero => exact ((E1 j).1 rfl).elim | some x y h => have d:=(zd a2 a4 a6 x y).1 h.1;rw [c _ _ _ (E1 j).2] at d;rw [Qk,Polynomial.mem_roots e];simp [Polynomial.IsRoot,f,b];linarith)).trans
  ((Multiset.toFinset_card_le _).trans (k▸Polynomial.card_roots' f))
 have:=pred_card_le_card_erase (s:=S) (a:=0);omega
lemma CU (E:ℕ):∃ N1:ℕ,∀ P:d6 RP2,N1<=#P->#(Y P)<=#P->(∃ C:IrredCurve,C.deg=3/\#(P.filter λ p=>¬C.mem p)<=E)->#P<=2*#(Y P):=by
 set K':ℕ:=2*E+11;refine⟨100000000*K'+400*K'+20*E+200,λ P ah Q ⟨C,aj,R⟩=>?_⟩;obtain⟨g,a2,a4,a6,z,X⟩:=wF C aj;set P':=P.image (qI g);have o : #P' = #P:=d9 P (aI g);have v : #(Y P') = #(Y P):=wc g P;rw[<-o,<-v];rw[<-o] at ah;rw[<-o,<-v] at Q;set Wp:=(qv a2 a4 a6).toProjective;set A:d6 (qv a2 a4 a6).Point:=PR qW P';have u:∀ a,a∈A↔qW a∈P':=λ _=>MP wI;have a3:A.image qW⊆P':=λ _ h=>by rcases W h with⟨a,j,rfl⟩;exact (u a).1 j
 set r:=P'\A.image qW;have b5 : #r<=E+1:=by
  have k : #(P'.filter λ q=>¬qf Wp.polynomial q)<=E:=by dsimp[P'];rw[IF (aI g)];convert R using 2;ext p;simp[X]
  have a5:∀ q∈r,∀ a,qW a≠q:=λ _ s a j=>(S1 s).2 (I2 ⟨a,(u a).2 (j.symm▸(S1 s).1),j⟩);have d : #(r.filter (qf Wp.polynomial))<=1:=card_le_one.2 λ _ k _ d=>jT a2 a4 a6 (N k).2 (N d).2 (a5 _ (N k).1) (a5 _ (N d).1);have:=u2 (S:=r) (A:=P'.filter λ q=>¬qf Wp.polynomial q) (B:=r.filter (qf Wp.polynomial)) λ q s=>if hv:qf Wp.polynomial q then .inr (F2 ⟨s,hv⟩) else .inl (F2 ⟨(S1 s).1,hv⟩);omega
 have w:=CD a3;rw[d9 A wI] at w;change #r+#A = #P' at w;obtain⟨H,Hf,x,hH,D,a7,_⟩:=BA P' A A qW qW wI a3 #A K' (by rw[show (10:ℕ)^8=100000000 by norm_num];linarith) (by omega) (by omega) (by omega) (by omega) (by omega)
  (by rw[show P'\(A.image qW∪A.image qW)=r by simp[r]]
      have:2*#r*#A<=(2*E+2)*#A:=Nat.mul_le_mul_right #A (by omega)
      have:K'=2*E+11:=rfl;nlinarith)
  (λ a1 _ a2 _ ak q s hi=>by
   simp only [union_idempotent,QH] at s;rcases s with⟨c,al,rfl⟩
   rcases wf ak (jJ c) hi with k | d | i;exact .inl k;exact .inr (.inl d);exact .inr (.inr (wI i▸al)))
  (λ l a _ am T _ hT=>by
   by_cases a8:T.Nonempty
   · rcases a8 with⟨b1,an⟩;rcases hT b1 an with⟨a9,ap⟩
     refine (CL (t:={b1,-(a+b1)}) λ b hb=>?_).trans card_le_two;rcases hT b hb with⟨aq,ar⟩
     rcases wf a9.symm (jJ b) (ej (wI.ne a9.symm) am ap▸ar) with k | d | i
     · exact (aq (wI k)).elim
     · simp[wI d]
     · simp[wI i]
   · simp[NE.1 a8])
 have aa:3•x∈H:=by have h:=CS H Hf hH A (-(2•x)) x (8*K') a7 D (by omega);rwa[show x - -(2•x)=3•x by rw[sub_neg_eq_add,XC,<-succ_nsmul]] at h
 set y:=Hf.image (x+·);set n:=A∩y;set O:=P'\n.image qW;have D' : #(A\y)+#(y\A)<=8*K':=by convert D
 have b6:=CL (show y\n⊆y\A by intro;simp[n]);have b7:=CL (show A\n⊆A\y by intro;simp[n]);have ab:=CD (inter_subset_left (s₁:=A) (s₂:=y));change #(A\n)+#n = #A at ab;have au:=u2 (S:=O) (A:=r) (B:=(A\n).image qW) λ q s=>by simp only [O,r,QM,QH] at s ⊢;grind
 rw[d9 _ wI] at au;set G:=n.filter λ a=>3•a≠0/\-(2•a)∈n/\∀ q∈O,¬inc q (zy a)
 have b8:=K3 (S:=n) (G:=G) (λ _ h k d i=>F2 ⟨h,k,d,i⟩) (λ _ _ h=>ja a2 a4 a6 _ λ _ j=>not_not.1 (h _ j))
  (λ T av hT=>by
   have aw:T.image (λ a=>-(2•a))⊆y\n:=λ _ hc=>by
    rcases W hc with⟨a,j,rfl⟩;refine S2 ⟨?_,hT a j⟩;rcases W (QN.1 (av j)).2 with⟨h,hh,rfl⟩;refine I2 ⟨-(3•x)-2•h,(hH _).2 (H.sub_mem (H.neg_mem aa) (H.nsmul_mem ((hH h).1 hh) 2)),?_⟩;simp only [succ_nsmul,zero_nsmul,XF];abel
   refine (FL T (λ a=>-(2•a)) 4 λ c _=>?_).trans (Xr 4 (CL aw))
   set F0:=T.filter λ a=>-(2•a)=c;by_cases ac:F0.Nonempty
   · rcases ac with⟨a0,ax⟩;rw[<-d9 F0 (f:=(· - a0)) λ _ _ h=>sub_left_inj.1 h]
     refine W2 a2 a4 a6 _ λ _ hd=>?_;rcases W hd with⟨a,ay,rfl⟩
     have d:=neg_injective ((N ay).2.trans (N ax).2.symm);rw[two_nsmul,two_nsmul] at d;rw[two_nsmul,sub_add_sub_comm,d,XI]
   · simp[NE.1 ac])
  (λ _ _ h=>EL (λ a j=>by have:=h a j;push Not at this;exact this) λ q _ _ _ hR=>wR z q _ hR)
 have I:∀ a:(qv a2 a4 a6).Point,3•a≠0->a≠-(2•a):=λ a i h=>i (by rw[succ_nsmul,XC];exact add_eq_zero_iff_eq_neg.2 h);have e:∀ a,3•a≠0->∀ c,inc (qW c) (zy a)->c=a\/c=-(2•a):=λ a i c hc=>by have hn:=I a i;rw[<-zP hn (by simp)] at hc;rcases wf hn (jJ c) hc with k | d | i';exact .inl (wI k);exact .inr (wI d);left;rw[wI i',two_nsmul];abel
 have az : #G<=#(Y P'):=I0 zy
  (λ a1 k a2 d he=>by
   have L:=(N k).2.1;have ad:=I a2 (N d).2.1;have ae:=zP ad (by simp);rcases e a1 L a2 (he▸ae▸U _) with h | h;exact h.symm;rcases e a1 L (-(2•a2)) (he▸ae▸jr _) with h' | h'
   · exact (L (add_right_cancel (show 3•a1+a1=0+a1 by rw[h] at h';rw[XF,<-succ_nsmul];convert h' using 1;simp[<-mul_nsmul]))).elim
   · exact (ad (h.trans h'.symm)).elim)
  λ a j=>by
   rcases N j with⟨b0,i,b2,af⟩;have hn:=I a i;have hj:=zP hn (by simp)
   refine OP ((u a).1 (QN.1 b0).1) ((u _).1 (QN.1 b2).1) (wI.ne hn) (hj▸U _) (hj▸jr _) λ q b3 ag=>?_
   have b4:q∈n.image qW:=by by_contra hm;exact af q (S2 ⟨b3,hm⟩) ag
   rcases W b4 with⟨b,_,rfl⟩;rcases e a i b ag with rfl | rfl;exact .inl rfl;exact .inr rfl
 omega
def CT:M->RP2:=
 Quotient.lift (λ t:Q3=>RP2.mk ![cos (2*pi*t),sin (2*pi*t),-1] (λ h=>by simpa using Q8 h 2))
  (λ t1 t2 h=>by
   rcases (AE t1 t2).1 (Quotient.sound h) with⟨k,a⟩
   rw[show 2*pi*t2=2*pi*t1+k*(2*pi) by linear_combination 2*pi*a,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi])
lemma IT (a g:M):inc (V g) (CT a)↔g=a:=by
 rcases aR a with⟨t,rfl⟩;rcases aR g with⟨s,rfl⟩;change inc (V s) (RP2.mk ![cos (2*pi*t),sin (2*pi*t),-1] _)↔_;rw[d7,show cos (2*pi*s)*cos (2*pi*t)+sin (2*pi*s)*sin (2*pi*t)=cos (2*pi*(s-t)) by rw[mul_sub,cos_sub],add_neg_eq_zero,cos_eq_one_iff,AE]
 exact⟨λ⟨k,h⟩=>⟨-k,Xi (X7 Xg pi_ne_zero) (by push_cast;linear_combination h)⟩,
  λ⟨k,h⟩=>⟨-k,by push_cast;linear_combination 2*pi*h⟩⟩
lemma NT (a b:M):inc (J b) (CT a)↔b=-(2•a):=by
 rcases aR a with⟨t,rfl⟩;rcases aR b with⟨s,rfl⟩;change inc (J s) (RP2.mk ![cos (2*pi*t),sin (2*pi*t),-1] _)↔_
 rw[NV,show sin (pi*s)*cos (2*pi*t)+cos (pi*s)*sin (2*pi*t)=sin (pi*(s+2*t)) by rw[show pi*(s+2*t)=pi*s+2*pi*t by ring,sin_add],
  sin_eq_zero_iff,show -(2•(t:M))=((-2*t:Q3):M) by rw[<-QuotientAddGroup.mk_nsmul,<-QuotientAddGroup.mk_neg,nsmul_eq_mul];congr 1;ring,AE]
 exact⟨λ⟨k,c⟩=>⟨-k,Xi pi_ne_zero (by push_cast;linear_combination c)⟩,
  λ⟨k,c⟩=>⟨-k,by push_cast;linear_combination pi*c⟩⟩
lemma OT (a:M):¬inc d4 (CT a):=by rcases aR a with⟨t,rfl⟩;change ¬inc (RP2.mk ![0,0,1] _) (RP2.mk ![_,_,-1] _);rw[IV];norm_num
lemma TI:IJ CT:=λ _ _ h=>(IT _ _).1 (h▸(IT _ _).2 rfl)
lemma C2 (l:RP2) (S:d6 M) (d:∀ a∈S,inc (V a) l) : #S<=2:=by
 by_contra h;obtain⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩:=Finset.two_lt_card.1 (show 2<#S by omega)
 rcases aR a with⟨t1,rfl⟩;rcases aR b with⟨t2,rfl⟩;rcases aR c with⟨t3,rfl⟩;set u:=l.rep 0;set v:=l.rep 1;set w:=l.rep 2;have hi:∀ t:Q3,inc (V t) l->cos (2*pi*t)*u+sin (2*pi*t)*v+w=0:=λ t e=>by rw[V,z4,IR] at e;linarith
 have e1:=hi t1 (d _ ha);have e2:=hi t2 (d _ hb);have e3:=hi t3 (d _ hc);set x1:=cos (2*pi*t1);set y1:=sin (2*pi*t1);set x2:=cos (2*pi*t2);set y2:=sin (2*pi*t2);set x3:=cos (2*pi*t3);set y3:=sin (2*pi*t3);have q1:=cos_sq_add_sin_sq (2*pi*t1);have q2:=cos_sq_add_sin_sq (2*pi*t2);have q3:=cos_sq_add_sin_sq (2*pi*t3);have h1:0<u^2+v^2:=by
  by_contra h0;have hu:u=0:=by nlinarith
  have hv:v=0:=by nlinarith
  have hw:w=0:=by rw[hu,hv] at e1;linarith
  exact l.rep_ne_zero (funext λ i=>by fin_cases i<;>[exact hu;exact hv;exact hw])
 set s2:=(x2-x1)*v-(y2-y1)*u;set s3:=(x3-x1)*v-(y3-y1)*u;have h2:s2*(s2+2*(v*x1-u*y1))=0:=by linear_combination (u^2+v^2)*q2-(u^2+v^2)*q1-((x1+x2)*u+(y1+y2)*v)*(e2-e1)
 have h3:s3*(s3+2*(v*x1-u*y1))=0:=by linear_combination (u^2+v^2)*q3-(u^2+v^2)*q1-((x1+x3)*u+(y1+y3)*v)*(e3-e1)
 have eqxy:∀{r1 r2:Q3},cos (2*pi*r1)=cos (2*pi*r2)->sin (2*pi*r1)=sin (2*pi*r2)->(r1:M)=(r2:M):=λ hc' hs'=>cI (by rw[z4,z4,hc',hs'])
 have h6:s2≠0:=λ h0=>hab (eqxy (Xb.1 ((X8.1 (show (u^2+v^2)*(x2-x1)=0 by linear_combination u*(e2-e1)+v*h0)).resolve_left h1.ne')) (Xb.1 ((X8.1 (show (u^2+v^2)*(y2-y1)=0 by linear_combination v*(e2-e1)-u*h0)).resolve_left h1.ne'))).symm
 have h5:s3≠0:=λ h0=>hac (eqxy (Xb.1 ((X8.1 (show (u^2+v^2)*(x3-x1)=0 by linear_combination u*(e3-e1)+v*h0)).resolve_left h1.ne')) (Xb.1 ((X8.1 (show (u^2+v^2)*(y3-y1)=0 by linear_combination v*(e3-e1)-u*h0)).resolve_left h1.ne'))).symm
 have h4:s2-s3=0:=by have:=(X8.1 h2).resolve_left h6;have:=(X8.1 h3).resolve_left h5;linarith
 exact hbc (eqxy (Xb.1 ((X8.1 (show (u^2+v^2)*(x2-x3)=0 by linear_combination u*(e2-e3)+v*h4)).resolve_left h1.ne')) (Xb.1 ((X8.1 (show (u^2+v^2)*(y2-y3)=0 by linear_combination v*(e2-e3)-u*h4)).resolve_left h1.ne')))
lemma d8 {l:RP2} {a b c:M} (d:a≠b) (e:inc (V a) l) (f:inc (V b) l) (g:inc (V c) l):c=a\/c=b:=by by_contra h;push Not at h;have i:=C2 l {a,b,c} (by simp[e,f,g]);rw[Qs (by simp[d,h.1.symm]),Qv h.2.symm] at i;omega
lemma d5 {l:RP2} {a b1 b2:M} (c:inc (V a) l) (d:inc (J b1) l) (e:inc (J b2) l):b1=b2:=by by_contra b;exact cN a (((ej (iI.ne b) d e).trans (ej (iI.ne b) (iN b1) (iN b2)).symm)▸c)
lemma T2 (p:RP2) (S:d6 M) (c:∀ a∈S,inc p (CT a)) : #S<=2:=by let l:RP2:=RP2.mk ![p.rep 0,p.rep 1,-p.rep 2] (λ h=>p.rep_ne_zero (funext λ i=>by have:=Q8 h i;fin_cases i<;>simpa using this));refine C2 l S λ a d=>?_;rcases aR a with⟨t,rfl⟩;have b:=c _ d;rw[wY] at b;change inc (RP2.mk ![cos (2*pi*t),sin (2*pi*t),-1] _) p at b;rw[IR] at b;rw[d7];linarith
lemma DF (S:d6 M) (c:M) : #(S.filter λ a=>2•a=c)<=2:=by
 set d:=S.filter λ a=>2•a=c;by_cases h:d.Nonempty
 · obtain⟨a0,b⟩:=h;rcases aR a0 with⟨t0,rfl⟩;refine (CL (t:={(t0:M),((t0+1/2:Q3):M)}) λ a e=>?_).trans card_le_two;rcases aR a with⟨t,rfl⟩;simp only [QQ,QS]
   have f:((2*(t-t0):Q3):M)=0:=by
    have:2•((t:M)-(t0:M))=0:=by rw[smul_sub,(N e).2,(N b).2,XI]
    rwa[show (t:M)-(t0:M)=((t-t0:Q3):M) from rfl,two_nsmul,<-QuotientAddGroup.mk_add,<-two_mul] at this
   rcases (A0 _).1 f with⟨k,g⟩;rcases Int.even_or_odd k with⟨m,rfl⟩ | ⟨m,rfl⟩<;>[left;right]<;>(rw[AE];exact⟨-m,by push_cast at g ⊢;linarith⟩)
 · simp[NE.1 h]
lemma AR (H:AddSubgroup M) (b:d6 M) (n:∀ g,g∈b↔g∈H) {m:ℕ} (r:0 < m) (s : #b=m):b=(univ:d6 (Fin m)).image (λ k=>(((k.1:Q3)/m:Q3):M))/\(∀ t:Q3,(t:M)∈b↔∃ k:ℤ,(m:Q3)*t=k):=by
 have d:(m:Q3)≠0:=Xv.2 (ne_of_gt r);let f:Fin m->M:=λ k=>(((k.1:Q3)/m:Q3):M);let u:=univ.image f;let _:Fintype H:=Fintype.ofFinset b n;have o:Fintype.card H=m:=(Fintype.card_ofFinset b n).trans s
 have c:∀ t:Q3,(∃ k:ℤ,(m:Q3)*t=k)->(t:M)∈u:=λ t ⟨k,v⟩=>by
  have e:(0:ℤ) < m:=by exact_mod_cast r
  have p:=Int.emod_nonneg k (ne_of_gt e);have y:=Int.emod_lt_of_pos k e;refine I2 ⟨⟨(k % m).toNat,by omega⟩,QX _,?_⟩;rw[AE];have hd:(m:Q3)*(k/m:ℤ)+(k % m:ℤ)=k:=by exact_mod_cast Int.mul_ediv_add_emod k m
  exact⟨k/m,by rw[show (((k % m).toNat:ℕ):Q3)=(k % m:ℤ) by rw[<-Int.cast_natCast,Int.toNat_of_nonneg p]];field_simp [d];linarith⟩
 have i:∀ t:Q3,(t:M)∈b->∃ k:ℤ,(m:Q3)*t=k:=λ t z=>by have w:=addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_card (x:=(⟨(t:M),(n _).1 z⟩:H)));rw[o] at w;have h2:m•(t:M)=0:=cA Subtype.val w;exact (A0 _).1 (by rwa[<-nsmul_eq_mul,QuotientAddGroup.mk_nsmul])
 have j:IJ f:=λ j1 j2 A=>by
  rcases (AE _ _).1 A with⟨k,v⟩;have B:(j2.1:ℤ)-j1.1=k*m:=by exact_mod_cast (by field_simp [d] at v;linarith:(j2.1:Q3)-j1.1=k*m)
  have q:k=0:=by nlinarith[show (j1.1:ℤ) < m by exact_mod_cast j1.2,show (j2.1:ℤ) < m by exact_mod_cast j2.2]
  simp[q] at B;exact Qf (by omega)
 have l:b=u:=QC (λ a C=>by rcases aR a with⟨t,rfl⟩;exact c t (i t C)) (by rw[d9 _ j,card_fin,s]);exact⟨l,λ t=>⟨i t,λ h=>l▸c t h⟩⟩
lemma RS (x:M):∃ g:GL (Fin 3) Q3,(∀ a:M,qI g (V a)=V (a-x))/\(∀ b:M,qI g (J b)=J (b+2•x)):=by
 rcases aR x with⟨t0,rfl⟩;set c:=cos (2*pi*t0);set s:=sin (2*pi*t0);let d:Matrix (Fin 3) (Fin 3) Q3:=![![c,s,0],![-s,c,0],![0,0,1]];let g:GL (Fin 3) Q3:=Matrix.GeneralLinearGroup.mkOfDetNeZero d λ h=>by rw[Matrix.det_fin_three] at h;simp only [d,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at h;linarith[cos_sq_add_sin_sq (2*pi*t0)]
 have e:g.1=d:=rfl;refine⟨g,λ a=>?_,λ b=>?_⟩
 · rcases aR a with⟨t,rfl⟩;rw[show (t:M)-(t0:M)=((t-t0:Q3):M) from rfl,V,z4,z4,kD]
   congr 1;ext i;fin_cases i<;>simp[e,d,Matrix.mulVec,dotProduct,Qg,c,s,mul_sub,cos_sub,sin_sub]<;>try ring
 · rcases aR b with⟨u,rfl⟩
   rw[show (u:M)+2•(t0:M)=((u+2*t0:Q3):M) by rw[<-QuotientAddGroup.mk_nsmul,<-QuotientAddGroup.mk_add,nsmul_eq_mul];simp,J,wM,wM,kD];congr 1;ext i;fin_cases i<;>simp[e,d,Matrix.mulVec,dotProduct,Qg,c,s,show pi*(u+2*t0)=pi*u+2*pi*t0 by ring,sin_add,cos_add]<;>ring
def CP (z:Q4):RP2:=RP2.mk ![z.re,z.im,1] (d1 _ _)
lemma CF (m:ℕ) (j:Fin m):V (((j.1:Q3)/m:Q3):M)=CP (zb m j.1):=by
 rw[V,z4,CP];congr 1;ext i;fin_cases i
 · rw[zQ,Complex.exp_ofReal_mul_I_re];simp[mul_div_assoc]
 · rw[zQ,Complex.exp_ofReal_mul_I_im];simp[mul_div_assoc]
 · rfl
lemma CA {l:RP2} {z w1 w2:Q4} (g:w1≠w2) (k:inc (CP z) l) (p:inc (CP w1) l) (q:inc (CP w2) l):∃ t:Q3,z=w1+(t:Q4)*(w2-w1):=by
 set a:=l.rep 0;set b:=l.rep 1;set c:=l.rep 2;have ev:∀ w:Q4,inc (CP w) l->w.re*a+w.im*b+c=0:=λ _ h=>by rwa[CP,IR,XH] at h
 have e0:=ev z k;have e1:=ev w1 p;have e2:=ev w2 q;have j:a≠0\/b≠0:=by by_contra h;push Not at h;exact l.rep_ne_zero (funext λ i=>by fin_cases i<;>[exact h.1;exact h.2;(rw[h.1,h.2] at e1;change c=0;linarith)])
 have n:(z.im-w1.im)*(w2.re-w1.re)=(z.re-w1.re)*(w2.im-w1.im):=by
  rcases j with r | s
  · exact Xi r (by linear_combination (z.im-w1.im)*(e2-e1)-(w2.im-w1.im)*(e0-e1))
  · exact Xi s (by linear_combination -(z.re-w1.re)*(e2-e1)+(w2.re-w1.re)*(e0-e1))
 have d:∀ t:Q3,z.re=w1.re+t*(w2.re-w1.re)->z.im=w1.im+t*(w2.im-w1.im)->∃ t:Q3,z=w1+(t:Q4)*(w2-w1):=λ t u v=>⟨t,Complex.ext (by simp[u]) (by simp[v])⟩;by_cases f:w2.re-w1.re≠0
 · exact d ((z.re-w1.re)/(w2.re-w1.re)) (by field_simp [f];ring) (by field_simp [f];linarith)
 · push Not at f;have o:w2.im-w1.im≠0:=λ e=>g (Complex.ext (by linarith) (by linarith));have k':z.re-w1.re=0:=(X8.1 (by rw[f,Xx] at n;exact n.symm)).resolve_right o;exact d ((z.im-w1.im)/(w2.im-w1.im)) (by rw[f];linarith) (by field_simp [o];ring)
lemma RB (m:ℕ) (a:400^6<=m):Nat.ceil (200*(m:Q3)^(5/6:Q3))<=m/2+1:=by
 have b:(400*(m:Q3)^(5/6:Q3))^6<=(m:Q3)^6:=by
  rw[mul_pow,<-Real.rpow_natCast (_^_),<-Real.rpow_mul (by positivity),show (5/6:Q3)*(6:ℕ)=(5:ℕ) by norm_num,Real.rpow_natCast];have:(400:Q3)^6<=m:=by exact_mod_cast a
  nlinarith[pow_nonneg (Xt (α:=Q3) m) 5]
 have h2:=le_of_pow_le_pow_left₀ (by norm_num:6≠0) (by positivity) b;exact Nat.ceil_le.2 (by linarith[show (m:Q3)<=2*((m/2+1:ℕ):Q3) by exact_mod_cast (show m<=2*(m/2+1) by omega)])
lemma BS (K m:ℕ) (br:400^6+20*K+100<=m) (P:d6 RP2) (H:AddSubgroup M) (u:d6 M) (hH:∀ g,g∈u↔g∈H) (ae : #u=m) (bs : #(P\(u.image V∪u.image J))+#((u.image V∪u.image J)\P)<=K) : #P<=2*#(Y P):=by
 have ap:0 < m:=by omega
 set X:=u.image V∪u.image J;set O:=P\X;set D:=X\P;have o:∀ a b,V a≠J b:=λ a b e=>cN a (e▸iN b);have a8:∀{a b},a∈u->b∈u->-(a+b)∈u:=λ d hb=>(hH _).2 (H.neg_mem (H.add_mem ((hH _).1 d) ((hH _).1 hb)));have aq:∀{a b c},a≠b->a+b+c=0->inc (V b) (join (V a) (J c) (o a c)):=λ y hs=>by obtain⟨l,v,C,h3⟩:=(SC y).2 hs;exact (ej (o _ _) v h3).symm▸C
 have hX : #X=2*m:=by rw[UD (disjoint_left.2 λ _ v C=>by rcases W v with⟨a,_,rfl⟩;rcases W C with⟨b,_,e⟩;exact o a b e.symm),d9 _ cI,d9 _ iI,ae];ring
 have c9:=u2 (S:=P) (A:=X) (B:=O) λ x hx=>if h:x∈X then .inl h else .inr (S2 ⟨hx,h⟩)
 have E:∀{p q l},p∈P->q∈P->p≠q->inc p l->inc q l->(∀ a∈u,V a∈P->inc (V a) l->V a=p\/V a=q)->(∀ b∈u,J b∈P->inc (J b) l->J b=p\/J b=q)->(∀ r∈O,inc r l->r=p\/r=q)->l∈Y P:=λ hp hq y v C hc n ho=> OP hp hq y v C λ r ar au=>by
    by_cases b7:r∈X
    · rcases U1 b7 with h | h<;>[rcases W h with⟨a,d,rfl⟩;rcases W h with⟨b,hb,rfl⟩]
      exacts [hc a d ar au,n b hb ar au]
    · exact ho r (S2 ⟨ar,b7⟩) au
 set Hp:=u.filter (V ·∈P);have c8 : #(u\Hp)+#Hp=m:=ae▸CD d2;have b8 : #(u\Hp)<=#D:=IL V cI λ a d=>S2 ⟨QK _ (IM _ (S1 d).1),λ hp=>(S1 d).2 (F2 ⟨(S1 d).1,hp⟩)⟩;set T:=Hp.filter λ a=>J (-(2•a))∈P/\∀ q∈O,¬inc q (CT a)
 have hT:=K2 (S:=Hp) (G:=T) (λ _ h a b=>F2 ⟨h,a,b⟩) (λ Fi b9 bt=>(FL Fi (2•·) 2 λ _ _=>DF Fi _).trans (Xr 2 (IL (T:=D) (λ c=>J (-c)) (iI.comp neg_injective) λ _ h=>by rcases W h with⟨a,d,rfl⟩;exact S2 ⟨QL _ (IM _ (two_nsmul a▸a8 (N (b9 d)).1 (N (b9 d)).1)),bt a d⟩)))
  (λ _ _ h=>EL (Q:=O.erase d4) (R:=λ a q=>inc q (CT a)) (λ a d=>by have:=h a d;push Not at this;rcases this with⟨q,hq,n⟩;exact⟨q,QO.2 ⟨λ e=>OT a (e▸n),hq⟩,n⟩)
   (λ q _ _ _ hR=>T2 q _ hR))
 have a5:T.image CT⊆Y P:=λ _ h=>by
  rcases W h with⟨a,d,rfl⟩;rcases N d with⟨I,av,ba⟩;exact E (N I).2 av (o a _) ((IT a a).2 rfl) ((NT a _).2 rfl) (λ g _ _ n=>.inl (cA V ((IT a g).1 n))) (λ b _ _ n=>.inr (cA J ((NT a b).1 n))) λ q hq n=>(ba q hq n).elim
 have aa:∀ L⊆Y P,Disjoint (T.image CT) L->#T+#L<=#(Y P):=λ L hL hd=>by rw[<-d9 T TI,<-UD hd];exact CL (QF a5 hL)
 have ab:∀ b:M,d4≠J b:=λ b h=>by have:=h▸iN b;rw[d4,z8,IV] at this;norm_num at this
 obtain⟨bu,bb⟩:=AR H u hH ap ae;by_cases a3:∃ p∈O,p≠d4
 · obtain⟨p,aw,bv⟩:=a3;have ah:=(S1 aw).2;have ca : #(O.erase d4)<=#O:=Qz;set G0:=Hp.filter λ a=>∀ q∈O.erase p,∀ h:p≠q,¬inc (V a) (join p q h);have w:∀{a},a∈G0->a∈u:=λ h=>(N (N h).1).1;have cb : #(Hp\G0)+#G0 = #Hp:=CD d2;have cc : #(Hp\G0)<=2*#(O.erase p):=EL (Q:=O.erase p) (R:=λ a q=>∃ h:p≠q,inc (V a) (join p q h)) (λ a d=>by have:=(S1 d).2;simp only [G0,QG,(S1 d).1,true_and] at this;push Not at this;exact this) (λ q hq _ _ hR=>C2 (join p q (E1 hq).1.symm) _ λ _ hb=>(hR _ hb).2);have cd : #(O.erase p)<=#O:=Qz
   have ax:∀ G⊆G0,(∀ a∈G,p≠V a)->(∀ a∈G,∀ h:p≠V a,∀ g∈u,inc (V g) (join p (V a) h)->g=a)->(∀ a∈G,∀ h:p≠V a,∀ b∈u,¬inc (J b) (join p (V a) h))->#T+#G<=#(Y P):=λ G hG a4 v C=>by
    let f:M->RP2:=λ a=>if h:p≠V a then join p (V a) h else z8;have bc:Set.InjOn f G:=λ a1 v' a2 C' he=>by simp only [f,XK (a4 a1 v'),XK (a4 a2 C')] at he;exact (v a1 v' _ a2 (w (hG C')) (he▸jr (a4 a2 C'))).symm
    rw[<-Qm bc];refine aa (G.image f) (λ _ hl=>?_) (disjoint_left.2 λ _ bw bx=>by rcases W bw with⟨a,d,rfl⟩;rcases W bx with⟨g,hg,he⟩;exact (N d).2.2 p aw (he▸(show f g=_ from XK (a4 g hg))▸U _));rcases W hl with⟨a,d,rfl⟩;have na:=a4 a d;rw[show f a=join p (V a) na from XK na];exact E (S1 aw).1 (N (N (hG d)).1).2 na (U na) (jr na) (λ g hg _ n=>.inr (cA V (v a d na g hg n))) (λ b hb _ n=>(C a d na b hb n).elim) λ q hq n=>by left;by_contra ay;exact (N (hG d)).2 q (QO.2 ⟨ay,hq⟩) (Qc ay) (ej (Qc ay) (U na) n▸jr na)
   by_cases bd:inc p z8
   · obtain⟨b0,rfl⟩:=kS bd;have be:b0∉u:=λ h=>ah (QL _ (IM _ h));have:=ax G0 Subset.rfl (λ a _=>(o a b0).symm) (λ a d na g hg n=>by by_contra a9;exact be (eq_neg_of_add_eq_zero_right ((SC a9).1 ⟨_,n,jr na,U na⟩)▸a8 hg (w d))) (λ _ _ na _ hb n=>be (d5 (jr na) n (U na)▸hb));omega
   · by_cases az:qf qV p
     · obtain⟨a0,rfl⟩:=k7 az;have b1:a0∉u:=λ h=>ah (QK _ (IM _ h))
       have:=ax G0 Subset.rfl (λ _ d e=>b1 (cI e▸w d)) (λ _ _ na _ hg n=>(d8 (λ e=>na (cA V e)) (U na) (jr na) n).resolve_left λ e=>b1 (e▸hg))
        (λ a d na b hb n=>by
         have he:a0=-(a+b):=eq_neg_of_add_eq_zero_left (by rw[<-XD];exact (SC (λ e=>na (cA V e))).1 ⟨_,U na,jr na,n⟩)
         exact b1 (he▸a8 (w d) hb))
       omega
     · have bf:p.rep 2≠0:=λ h=>bd (by rw[<-qT p,z8,qu];simp[dot3,h]);set z:Q4:=⟨p.rep 0/p.rep 2,p.rep 1/p.rep 2⟩;have a6:p=CP z:=by rw[<-qT p,CP,qg];exact⟨p.rep 2,bf,funext λ i=>by fin_cases i<;>simp[z,Xk _ bf]⟩
       have bz:z≠0:=λ h=>bv (by simp[a6,CP,d4,h]);have c0 : ‖z‖≠1:=λ h=>az (by rw[a6,CP,zv wD];have:=cA (· ^ 2) h;rw[Complex.sq_norm,Complex.normSq_apply] at this;simp[qV];nlinarith);let b2:Fin m->M:=λ j=>(((j.1:Q3)/m:Q3):M);set b3:=(univ.filter λ j:Fin m=>∃ k:Fin m,k≠j/\∃ t:Q3,z=zb m j.1+(t:Q4)*(zb m k.1-zb m j.1)).image b2;set G:=G0.filter λ a=>a∉b3/\¬inc p (CT a);have bg:=K2 (S:=G0) (G:=G) (λ _ h a b=>F2 ⟨h,a,b⟩) (λ _ _ h=>(CL λ a d=>not_not.1 (h a d)).trans (Qu.trans ((q06 m ap z bz c0).trans (RB m (by omega))))) (λ _ _ h=>T2 p _ λ _ d=>not_not.1 (h _ d));have v:∀ a∈G,∀ h:p≠V a,∀ g∈u,inc (V g) (join p (V a) h)->g=a:=λ a d na g hg n=>by by_contra a9;apply (N d).2.1;have af:=w (N d).1;rw[bu] at af hg;rcases W af with⟨j,_,rfl⟩;rcases W hg with⟨k,_,rfl⟩;have bh:k≠j:=λ e=>a9 (cA b2 e);exact IM b2 (F2 ⟨QX j,k,bh,CA (λ e=>bh (zk m e).symm) (a6▸U na) (CF m j▸jr na) (CF m k▸n)⟩)
       have:=ax G d2 (λ a _ e=>az (e▸kq a)) v
        (λ a d na b hb n=>by
         by_cases ht:b=-(2•a)
         · exact (N d).2.2 (((ej (o a b) (jr na) n).trans (ej (o a b) ((IT _ _).2 rfl) ((NT _ _).2 ht)).symm)▸U na)
         · set g:=-(a+b);have a9:a≠g:=λ e=>ht (eq_neg_of_add_eq_zero_right (by rw[two_nsmul,XD,add_eq_zero_iff_eq_neg];exact e))
           exact a9 (v a d na g (a8 (w (N d).1) hb) (ej (o a b) (jr na) n▸aq a9 (by dsimp[g];abel))).symm)
       omega
 · push Not at a3;have ce : #O<=1:=(CL (t:={d4}) λ p hp=>QS.2 (a3 p hp)).trans (by simp);have bj : #(O.erase d4)=0:=QA.2 (eq_empty_iff_forall_notMem.2 λ q hq=>(E1 hq).1 (a3 q (E1 hq).2));have aj:∀{l a b},a≠b->inc (V a) l->inc (V b) l->l∉T.image CT:=λ y v C hm=>by rcases W hm with⟨g,_,rfl⟩;exact y (((IT g _).1 v).trans ((IT g _).1 C).symm)
   by_cases ac:D.Nonempty
   · obtain⟨d0,bk⟩:=ac;have ak:=(S1 bk).2;rcases U1 (S1 bk).1 with c1 | c2
     · rcases W c1 with⟨a0,bl,rfl⟩
       let f:M->RP2:=λ a=>join (V a) (J (-(a0+a))) (o a _);have a7:∀ a,a≠a0->inc (V a0) (f a):=λ a y=>aq y (by abel);have al:d4≠V a0:=λ h=>by have:qf qV d4:=h▸kq a0;rw[d4,zv wD] at this;simp[qV] at this
       set G:=Hp.filter λ a=>a≠a0/\J (-(a0+a))∈P/\(a≠a0->¬inc d4 (f a));have bg:=K3 (S:=Hp) (G:=G) (λ _ h a b c=>F2 ⟨h,a,b,c⟩) (λ _ _ h=>card_le_one.2 λ _ v _ C=>(not_not.1 (h _ v)).trans (not_not.1 (h _ C)).symm) (λ _ hS h=>IL (T:=D) (λ a=>J (-(a0+a))) (λ _ _ e=>add_left_cancel (neg_injective (iI e))) λ a d=>S2 ⟨QL _ (IM _ (a8 bl (N (hS d)).1)),h a d⟩) (λ _ _ h=>C2 (join d4 (V a0) al) _ λ a d=>by have hp:=h a d;push Not at hp;exact (ej al hp.2 (a7 a hp.1))▸U (o a _))
       have am:=aa (G.image f) (λ _ hl=>by
        rcases W hl with⟨a,d,rfl⟩;rcases N d with⟨I,y,av,b4⟩;exact E (N I).2 av (o a _) (U _) (jr _) (λ g _ c3 n=>.inl (cA V ((d8 y.symm (a7 a y) (U _) n).resolve_left λ e=>ak (e▸c3))))
         (λ b _ _ n=>.inr (cA J (d5 (U _) n (jr _)))) λ r hr n=>(b4 y (a3 r hr▸n)).elim)
        (disjoint_right.2 λ _ hl=>by rcases W hl with⟨a,d,rfl⟩;exact aj (N d).2.1 (U _) (a7 a (N d).2.1))
       rw[Qm (s:=G) (f:=f) λ a1 v a2 C he=>(d8 (N v).2.1.symm (a7 a1 (N v).2.1) (U _) (he▸U _)).resolve_left (N C).2.1 |>.symm] at am;omega
     · rcases W c2 with⟨b0,bm,rfl⟩
       let f:M->RP2:=λ a=>join (V a) (J b0) (o a b0);have b5:∀ a,a≠-(a+b0)->inc (V (-(a+b0))) (f a):=λ a y=>aq y (by abel);set G:=Hp.filter λ a=>a≠-(a+b0)/\V (-(a+b0))∈P/\¬inc d4 (f a);have bg:=K3 (S:=Hp) (G:=G) (λ _ h a b c=>F2 ⟨h,a,b,c⟩) (λ _ hS h=>(CL (t:=u.filter λ a=>2•a=-b0) λ a d=>F2 ⟨(N (hS d)).1,by rw[two_nsmul,eq_neg_iff_add_eq_zero,XD,add_eq_zero_iff_eq_neg];exact not_not.1 (h a d)⟩).trans (DF u _)) (λ _ hS h=>IL (T:=D) (λ a=>V (-(a+b0))) (λ _ _ e=>add_right_cancel (neg_injective (cI e))) λ a d=>S2 ⟨QK _ (IM _ (a8 (N (hS d)).1 bm)),h a d⟩) (λ _ _ h=>C2 (join d4 (J b0) (ab b0)) _ λ a d=>(ej (ab b0) (not_not.1 (h a d)) (jr (o a b0)))▸U (o a b0));have cf : #G<=2*#(G.image f):=FL G f 2 λ l _=>C2 l _ λ a h=>(N h).2▸U _
       have am:=aa (G.image f) (λ _ hl=>by
        rcases W hl with⟨a,d,rfl⟩;rcases N d with⟨I,y,c4,b4⟩;exact E (N I).2 c4 (cI.ne y) (U _) (b5 a y) (λ g _ _ n=>(d8 y (U _) (b5 a y) n).imp (cA V) (cA V))
         (λ b _ c5 n=>(ak (d5 (U _) n (jr _)▸c5)).elim) λ r hr n=>(b4 (a3 r hr▸n)).elim)
        (disjoint_right.2 λ _ hl=>by rcases W hl with⟨a,d,rfl⟩;exact aj (N d).2.1 (U _) (b5 a (N d).2.1))
       omega
   · rw[NE] at ac;have c6:X⊆P:=sdiff_eq_empty_iff_subset.1 ac;have bn : #T=m:=le_antisymm (ae▸CL (d2.trans d2)) (by rw[ac,bj,card_empty] at hT;rw[ac,card_empty] at b8;omega);by_cases ad:d4∈P
     · set c:ℤ:=if m % 4=0 then 1 else 0;set t1:Q3:=(c:Q3)/m;have bp:(m:Q3)*t1=c:=by dsimp[t1];field_simp [Xv.2 (ne_of_gt ap)]
       let l0:RP2:=RP2.mk ![cos (pi*t1),-sin (pi*t1),0] (λ h=>by have h0:=Q8 h 0;have v:=Q8 h 1;simp at h0 v;nlinarith[cos_sq_add_sin_sq (pi*t1)]);have an:inc d4 l0:=by rw[d4,IV];norm_num
       have ag:=E ad (c6 (QL _ (IM _ ((bb t1).2 ⟨c,bp⟩)))) (ab _) an (by rw[NV];ring)
        (λ a af _ b6=>by
         exfalso;rcases aR a with⟨t,rfl⟩;rw[d7] at b6;obtain⟨k,hk⟩:=cos_eq_zero_iff.1 (show cos (2*pi*t+pi*t1)=0 by rw[cos_add];linarith);obtain⟨j,hj⟩:=(bb t).1 af;have h4:4*t+2*t1=2*k+1:=Xi pi_ne_zero (by linarith);have hZ:4*j+2*c=(m:ℤ)*(2*k+1):=by exact_mod_cast (by linear_combination (m:Q3)*h4-4*hj-2*bp:4*(j:Q3)+2*c=m*(2*k+1))
         have hm:=cA (· % 4) hZ;rw[Int.mul_emod] at hm
         rcases (show (2*k+1) % 4=1\/(2*k+1) % 4=3 by omega) with bq | bq<;>(rw[bq] at hm;dsimp[c] at hm;split_ifs at hm<;>omega))
        (λ b _ _ b6=>by
         right;rcases aR b with⟨t,rfl⟩;rw[NV] at b6;obtain⟨k,hk⟩:=sin_eq_zero_iff.1 (show sin (pi*(t-t1))=0 by rw[mul_sub,sin_sub];linarith)
         congr 1;rw[AE];exact⟨-k,Xi pi_ne_zero (by push_cast;linarith)⟩)
        λ r hr _=>.inl (a3 r hr)
       have c7:l0∉T.image CT:=λ h=>by rcases W h with⟨a,_,he⟩;exact OT a (he▸an)
       have hc:=CL (insert_subset ag a5);rw[Qs c7,d9 T TI,bn] at hc;omega
     · have cg : #O=0:=QA.2 (eq_empty_iff_forall_notMem.2 λ _ hp=>ad (a3 _ hp▸(S1 hp).1));have hc:=CL a5;rw[d9 T TI,bn] at hc;omega
lemma L2 (C:IrredCurve) (d:C.deg=2) (l:RP2) (S:d6 RP2) (e:∀ p∈S,C.mem p) (f:∀ p∈S,inc p l) : #S<=2:=by
 have a:=zs l;have b:=ku l;have c:¬C.poly ∣ jf l:=by rintro⟨Q,h⟩;obtain⟨dQ,_,g⟩:=zE a b ⟨C.poly,h.trans (XA _ _)⟩;obtain⟨m,i⟩:=MvPolynomial.support_nonempty.2 b;have h1:=a (MvPolynomial.mem_support_iff.1 i);have d':=((d▸C.hhom).mul g) (h▸MvPolynomial.mem_support_iff.1 i);omega
 exact wj C.poly (jf l) 2 1 (d▸C.hhom) a C.hirr b c S e λ p j=>(jF l p).2 (f p j)
lemma CG {G:Type*} [AddCommGroup G] (P:d6 RP2) (A B:d6 G) (f1 f2:G->RP2) (i:IJ f1) (k:A.image f1⊆P) (E:ℕ) (L:200000000*(3*E+20)<=#P) (y : #(Y P)<=#P) (O : #(P\(A.image f1∪B.image f2))<=E+2) (z : #P<=2*#A+E+4) (C:2*#A<=#P+E) (D : #A+#B+#(P\(A.image f1∪B.image f2)) = #P) (d:∀ l:RP2,∀ S⊆A,(∀ a∈S,inc (f1 a) l)->#S<=2) (j:∀ a1 a2 b:G,a1≠a2->(∃ m:RP2,inc (f1 a1) m/\inc (f1 a2) m/\inc (f2 b) m)->a1+a2+b=0):let K:=3*E+20
 ∃(H:AddSubgroup G) (h:d6 G) (x:G),(∀ g,g∈h↔g∈H)/\
  #(A\h.image (x+·))+#(h.image (x+·)\A)<=8*K/\
  #(B\h.image (-(2•x)+·))+#(h.image (-(2•x)+·)\B)<=8*K/\#A<=#h+8*K:=by
 set K:=3*E+20;set n:=#P/2;have Q:100000000*K<=n:=(Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith)
 refine BA P A B f1 f2 i k n K (by rw[show (10:ℕ)^8=100000000 by norm_num];linarith) (by omega) (by omega) (by omega) (by omega) (by omega)
  (by have:2*#(P\(A.image f1∪B.image f2))*#A<=2*(E+2)*(n+E+4):=Nat.mul_le_mul (by omega) (by omega)
      have : #A<=n+E+4:=by omega
      have : #(Y P)<=2*n+1:=by omega
      have:K=3*E+20:=rfl;nlinarith)
  (λ a1 o a2 p f q R I=>by
   rcases U1 R with X | h2
   · rcases W X with⟨c,r,rfl⟩;by_contra s;push Not at s
     have t:a1≠c:=λ e=>s.1 (cA f1 e.symm);have u:a2≠c:=λ e=>s.2.1 (cA f1 e.symm);have h3:=d (join (f1 a1) (f1 a2) (i.ne f)) {a1,a2,c} (by simp[insert_subset_iff,o,p,r]) (by simp[U,jr,I]);rw[Qs (by simp[f,t]),Qv u] at h3;omega
   · rcases W h2 with⟨b,v,rfl⟩;exact .inr (.inr ((eq_neg_of_add_eq_zero_right (j a1 a2 b f ⟨_,U _,jr _,I⟩))▸v)))
  (λ l _ _ _ T w hT=>d l T w λ _ hb=>(hT _ hb).2)
lemma CN (E:ℕ):∃ N2:ℕ,∀ P:d6 RP2,N2<=#P->#(Y P)<=#P->(∃(C:IrredCurve) (l:RP2),C.deg=2/\#(P.filter λ p=>¬(C.mem p\/inc p l))<=E/\#P<=2*#(P.filter C.mem)+E/\2*#(P.filter C.mem)<=#P+E)->#P<=2*#(Y P):=by
 set K:ℕ:=3*E+20;set K3:ℕ:=E+16*K;refine⟨2*(100000000*K+4096000000000000+30*K3+200*K+1000),λ P a8 n ⟨C,l,y,a0,aj,ak⟩=>?_⟩;have z:∃ p1 p2:RP2,p1≠p2/\C.mem p1/\C.mem p2:=by obtain⟨p1,a9,p2,z,aa⟩:=one_lt_card.1 (show 1<#(P.filter C.mem) by omega);exact⟨p1,p2,aa,(N a9).2,(N z).2⟩
 rcases jH C y l z with⟨g,u,D⟩ | ⟨G,_,f1,f2,I,o,a3,ab,ac,a4⟩
 · set f:=P.image (qI g);have r : #f = #P:=d9 P (aI g);have v : #(Y f) = #(Y P):=wc g P;rw[<-r,<-v];rw[<-r] at a8;rw[<-r,<-v] at n;set A:d6 M:=PR V (f.filter (qf qV));set B:d6 M:=PR J (f.filter (inc · z8));have d:A.image V=f.filter (qf qV):=IP cI λ _ h=>k7 (N h).2;have j:B.image J=f.filter (inc · z8):=IP iI λ _ h=>kS (N h).2;have a5 : #A = #(P.filter C.mem):=by rw[<-d9 A cI,d];dsimp[f];rw[IF (aI g)];congr 1;ext p;simp[u]
   set k:=f\(A.image V∪B.image J);have ad : #k<=E:=by rw[show k=f.filter λ q=>¬(qf qV q\/inc q z8) by ext;simp[k,d,j];tauto];dsimp[f];rw[IF (aI g)];convert a0 using 2;ext p;simp[u,<-D,qD]
   have i:=CD (QF (d▸d2) (j▸d2));rw[UD (disjoint_left.2 λ _ L h2=>by rcases W L with⟨a,_,rfl⟩;rcases W h2 with⟨b,_,e⟩;exact cN a (e▸iN b)),d9 _ cI,d9 _ iI] at i;change #k+(#A+#B) = #f at i;obtain⟨H,t,x,hH,a6,w,ae⟩:=CG f A B V J cI (d▸d2) E (by linarith[show K=3*E+20 from rfl]) n (by change #k<=E+2;omega) (by omega) (by omega) (by change #A+#B+#k = #f;omega) (λ m _ _ h=>C2 m _ h) (λ _ _ _ T hc=>(SC T).1 hc);obtain⟨c,O,Q⟩:=RS x;set P2:=f.image (qI c);rw[<-d9 f (aI c),<-wc c f];set X:=t.image (x+·);set C2':=t.image (-(2•x)+·);set Xs:=X.image V∪C2'.image J;have R:Xs.image (qI c)=t.image V∪t.image J:=by simp only [Xs,X,C2',image_union,image_image];congr 1<;>apply image_congr<;>intro a _<;>simp[O,Q,neg_add_cancel_comm]
   refine BS K3 #t (by rw[show (400^6:ℕ)=4096000000000000 by norm_num];linarith[show K=3*E+20 from rfl,show K3=E+16*K from rfl]) P2 H t hH rfl ?_
   rw[<-R,SD (qI c) (aI c),SD (qI c) (aI c)];have al:∀ a∈A,V a∈f:=λ _ h=>(N (d▸IM _ h)).1;have am:∀ b∈B,J b∈f:=λ _ h=>(N (j▸IM _ h)).1;have af:=u3 (S:=f\Xs) (A:=k) (B:=(A\X).image V) (C:=(B\C2').image J) λ q hq=>by simp only [k,Xs,QM,QJ,QH] at hq ⊢;grind
   have ag:=u2 (S:=Xs\f) (A:=(X\A).image V) (B:=(C2'\B).image J) λ q hq=>by simp only [Xs,QM,QJ,QH] at hq ⊢;grind
   have a6' : #(A\X)+#(X\A)<=8*K:=by convert a6
   have w' : #(B\C2')+#(C2'\B)<=8*K:=by convert w
   rw[d9 _ cI,d9 _ iI] at af ag;omega
 · exfalso;set A:d6 G:=PR f1 (P.filter λ p=>C.mem p/\¬inc p l);set B:d6 G:=PR f2 (P.filter λ p=>inc p l/\¬C.mem p);have d:A.image f1=P.filter λ p=>C.mem p/\¬inc p l:=IP o λ p s=>ab p (N s).2.1 (N s).2.2;have j:B.image f2=P.filter λ p=>inc p l/\¬C.mem p:=IP a3 λ p s=>ac p (N s).2.1 (N s).2.2;have an : #(P.filter λ p=>C.mem p/\inc p l)<=2:=L2 C y l _ (λ _ h=>(N h).2.1) (λ _ h=>(N h).2.2);have a5 : #A+#(P.filter λ p=>C.mem p/\inc p l) = #(P.filter C.mem):=by rw[<-d9 A o,d,<-UD (disjoint_filter.2 λ _ _ L h2=>L.2 h2.2)];congr 1;ext;simp;tauto
   set k:=P\(A.image f1∪B.image f2);have ad:=u2 (S:=k) (A:=P.filter λ p=>¬(C.mem p\/inc p l)) (B:=P.filter λ p=>C.mem p/\inc p l) λ p s=>by rcases S1 s with⟨_,T⟩;rw[d,j] at T;simp only [QJ,QG] at T ⊢;tauto
   have i:=CD (QF (d▸d2) (j▸d2));rw[UD (by rw[d,j];exact disjoint_filter.2 λ _ _ L h2=>h2.2 L.1),d9 A o,d9 B a3] at i;change #k+(#A+#B) = #P at i
   obtain⟨H,t,_,hH,_,_,ae⟩:=CG P A B f1 f2 o (d▸d2) E (by linarith[show K=3*E+20 from rfl]) n (by change #k<=E+2;omega) (by omega) (by omega) (by change #A+#B+#k = #P;omega)
    (λ m S ah hS=>d9 S o▸L2 C y m _ (λ _ s=>by rcases W s with⟨a,ha,rfl⟩;exact (N (d▸IM _ (ah ha))).2.1)
     (λ _ s=>by rcases W s with⟨a,ha,rfl⟩;exact hS a ha))
    (λ a1 a2 b T hc=>(a4 a1 a2 b T).1 hc)
   have a7:(H:Set G)=(t:Set G):=Set.ext λ g=>(hH g).symm;have ap : #t<=2:=by have L:=I H (a7▸t.finite_toSet);rwa[show H.carrier=(H:Set G) from rfl,a7,Set.ncard_coe_finset] at L
   omega
theorem green_tao_main:∀ᶠ n:ℕ in Filter.atTop,n<=2*Erdos210.f n:=by
 rw[Erdos210.green_tao_iff];obtain⟨N0,E,b⟩:=q0e 1 (le_refl 1);obtain⟨N1,c⟩:=CU E;obtain⟨N2,d⟩:=CN E;refine⟨max (max N0 N1) (max N2 (4*E+3)),le_trans (by omega) (le_max_right _ _),λ s hs e=>?_⟩;set P:=s.image jB;have g : #P = #s:=d9 s j5;have h : #(Y P) = #(EuclideanGeometry.ordinaryLines s):=kK s;rw[<-g,<-h];by_cases a : #P<#(Y P);omega;push Not at a;rcases b P (by omega) (by simpa using a) with i | j | ⟨l,k⟩
 · exact c P (by omega) a i
 · exact d P (by omega) a j
 · exact SL E P ((ke s).1 e) l k (by omega)
end G8
end E_
end
theorem OMA.solution : type_of% @Erdos210.erdos_210.variants.green_tao := E_.G8.green_tao_main
