-- Credit: @longvvy
import OMAReductions.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H1_R1
open Metric Set Topology
open scoped Manifold ContDiff ContinuousMap
namespace HeliumPoincareH3
noncomputable section
alias iy:=ContinuousMap.id
open Finsupp (single single_eq_same induction_linear linearCombination_single smul_single sum_single mapDomain mapDomain_apply lmapDomain linearCombination support_single_subset support_smul support_finsetSum support_add mem_support_iff)
open Finset (mem_filter sum_congr induction_on mem_insert_self sum_eq_zero sum_subset sum_image sum_singleton card_le_univ sup'_le sum_le_sum sum_add_distrib sum_neg_distrib sum_sub_distrib mem_erase card_univ le_sup' inf'_le mem_sigma exists_mem_eq_sup' mul_sum sum_mul sum_union le_inf' sum_range_succ sum_bij sum_const sum_comm abs_sum_le_sum_abs)
open Function (update_self update_of_ne comp_apply Bijective Injective Surjective leftInverse_invFun update_idem iterate_succ_apply' invFun_eq iterate_add_apply)
open ContinuousMap (coe_mk comp_assoc Homotopic)
open Fin (succAbove cons insertNth snoc succAbove_ne succAbove_of_castSucc_lt succAbove_of_le_castSucc val_succ val_castSucc sum_univ_succAbove eq_zero sum_univ_succ sum_univ_two sum_univ_castSucc cons_zero cons_succ insertNth_apply_same insertNth_apply_succAbove snoc_last succAbove_right_injective val_zero exists_succAbove_eq lastCases val_one succAbove_last val_two succ_injective val_last succ_ne_zero eq_succ_of_ne_zero le_def)
open Real (sqrt norm_of_nonneg norm_eq_abs dist_eq sqrt_sq sq_sqrt sqrt_pos cos sin)
open Nat (succ_pos succ_le_of_lt le_of_succ_le lt_succ_self sub_lt cast_add cast_one cast_zero cast_ofNat zero_le)
open Submodule (mem_sup mem_comap coe_subtype span_le mem_top)
open LinearEquiv (coe_toLinearMap ofBijective)
open LinearMap (congr_fun id_apply)
open EuclideanSpace (norm_sq_eq norm_eq)
open stdSimplex (vertex map_comp_apply)
open Set (inclusion)
open Equiv (apply_symm_apply)
open Filter (mem_of_superset)
open Metric (isOpen_iff)
private abbrev g5:=TopologicalSpace
private abbrev g6:=EuclideanSpace ℝ
private abbrev g7:=OpenPartialHomeomorph
private abbrev g8:=ChartedSpace
alias g9:=Finset.mem_univ
alias hh:=ContinuousMap.const
alias hI:=Subsingleton.elim
alias hJ:=Subtype.val_injective
alias hQ:=Nat.div_lt_of_lt_mul
alias hX:=Set.range
alias hZ:=continuous_subtype_val
alias h6:=continuous_const
alias h7:=continuous_apply
alias h8:=continuous_fst
alias h9:=continuous_snd
alias ia:=continuous_pi
alias ib:=continuous_inclusion
alias ic:=continuous_id
alias ie:=continuousOn_iff_continuous_domRestrict
alias ig:=Continuous.if_le
alias ii:=Continuous.subtype_mk
alias ij:=ball_subset_closedBall
alias ik:=closedBall_subset_ball
alias il:=inter_subset_left
alias im:=inter_subset_right
alias io:=dist_zero_right
alias ip:=Subtype.ext
alias iq:=Prod.ext
alias ir:=LinearMap.ext
alias is:=DFunLike.congr_fun
alias it:=ContinuousMap.ext
alias iu:=Finset.mem_powerset
alias iv:=Finset.mem_union
alias iw:=Finset.mem_inter
alias ix:=Finset.mem_image
alias iA:=Fin.ext
alias iB:=PiLp.continuous_apply
alias iD:=norm_nonneg
alias iE:=norm_smul
alias iF:=le_antisymm
alias iG:=sq_abs
alias iH:=sq_nonneg
alias iI:=mem_singleton_iff
alias iJ:=mem_univ
alias iK:=mem_iUnion
alias iL:=mem_iUnion₂
alias iN:=mem_ball_self
alias iO:=mem_closedBall_self
alias iP:=isOpen_ball
alias iQ:=isOpen_univ
alias iS:=isOpen_lt
alias iT:=isClosed_eq
alias iV:=isCompact_singleton
alias iW:=isCompact_closedBall
alias iX:=isCompact_univ
alias iY:=convex_closedBall
alias iZ:=singleton_subset_iff
alias i6:=sub_nonneg
alias i7:=sub_eq_zero
alias i9:=mul_comm
alias jc:=mul_zero
alias je:=mul_one
alias jg:=mul_nonneg
alias jh:=div_nonneg
alias jm:=smul_eq_mul
alias jn:=one_smul
alias jp:=map_sub
alias jq:=map_smul
alias jt:=ne_of_gt
alias ju:=congrArg
alias jv:=congrFun
alias jw:=le_of_lt
alias jx:=le_trans
alias jy:=lt_of_lt_of_le
alias jz:=lt_of_le_of_lt
alias jB:=abs_nonneg
alias jD:=Nat.one_pos
alias jF:=Nat.sub_add_cancel
alias jH:=Or.inl
alias jI:=Or.inr
alias jJ:=induction_linear
alias jN:=sum_congr
alias jO:=sum_eq_zero
alias jP:=mem_biUnion
alias jT:=Fin.snoc_castSucc
alias jZ:=abs_sum_le_sum_abs
alias j8:=eq_succ_of_ne_zero
alias j9:=exists_mem_eq_sup'
alias ka:=exists_succAbove_eq
alias kb:=induction_on
alias kc:=insertNth_apply_succAbove
alias kd:=invFun_eq
alias ke:=isOpen_iff
alias kf:=le_of_succ_le
alias kg:=lt_succ_self
alias kh:=mapDomain_apply
alias kj:=mem_filter
alias kk:=mem_insert_self
alias kl:=mem_of_superset
alias km:=mem_sigma
alias kn:=mem_support_iff
alias kq:=norm_eq_abs
alias kr:=norm_of_nonneg
alias ks:=ofBijective
alias kw:=succAbove_ne
alias kx:=succAbove_of_castSucc_lt
alias ky:=succAbove_of_le_castSucc
alias kA:=succ_injective
alias kB:=succ_le_of_lt
alias kC:=succ_ne_zero
alias kD:=sum_image
alias kE:=sum_le_sum
alias kJ:=support_finsetSum
alias kK:=support_single_subset
alias kL:=support_smul
alias kM:=update_of_ne
abbrev UI:=↥unitInterval
abbrev aq (k:ℕ):=Fin k->UI
def ar (k:ℕ):Set (aq k):={t | ∃ i:Fin k,(t i:ℝ)=0∨(t i:ℝ)=1}
lemma d1 (k:ℕ):IsClosed (ar k):=by
 have:ar k=⋃ i:Fin k,{t:aq k | (t i:ℝ)=0∨(t i:ℝ)=1}:=by ext t;simp[ar]
 rw[this]
 refine isClosed_iUnion_of_finite fun i=>?_
 have hc:Continuous (fun t:aq k=>(t i:ℝ)):=hZ.comp (h7 i)
 exact (iT hc h6).union (iT hc h6)
def ae (r:ℝ):UI:=⟨max 0 (min 1 r),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
lemma ad:Continuous ae:=(h6.max (h6.min ic)).subtype_mk _
@[simp] lemma clampI_val (r:ℝ):(ae r:ℝ)=max 0 (min 1 r):=rfl
lemma clampI_of_mem {r:ℝ} (h0:0<=r) (h1:r<=1):(ae r:ℝ)=r:=by simp[ae,min_eq_right h1,max_eq_right h0]
alias i3:=clampI_of_mem
@[simp] lemma clampI_coe (x:UI):ae (x:ℝ)=x:=ip (i3 x.2.1 x.2.2)
lemma aX {r:ℝ} (h:r<=0):ae r=0:=
 ip (by simp[ae,max_eq_left (le_trans (min_le_right _ _) h)])
lemma a8 {r:ℝ} (h:1<=r):ae r=1:=
 ip (by simp[ae,min_eq_left h])
lemma aw {r:ℝ} (h:r<=0):(ae r:ℝ)=0:=ju Subtype.val (aX h)
lemma aA {r:ℝ} (h:1<=r):(ae r:ℝ)=1:=ju Subtype.val (a8 h)
structure ax (X:Type) [g5 X] (k:ℕ) (x0:X) where
 toFun:C(aq k,X)
 map_bdry:∀ t∈ar k,toFun t=x0
lemma ax.ext {X:Type} [g5 X] {k:ℕ} {x0:X} {f g:ax X k x0} (h:∀ t,f.toFun t=g.toFun t):f=g:=by
 cases f;cases g;congr 1;exact it h
def ax.const {X:Type} [g5 X] (k:ℕ) (x0:X):ax X k x0:=⟨hh _ x0,fun _ _ =>rfl⟩
def ax.map {X Y:Type} [g5 X] [g5 Y] {k:ℕ} {x0:X} (φ:C(X,Y)) (f:ax X k x0):ax Y k (φ x0):=
 ⟨φ.comp f.toFun,fun t ht=>by simp[f.map_bdry t ht]⟩
def aC {X:Type} [g5 X] {k:ℕ} {x0:X} (f g:ax X k x0):Prop:=
 ∃ H:C(aq k×UI,X),
  (∀ t,H (t,0)=f.toFun t) ∧
  (∀ t,H (t,1)=g.toFun t) ∧
  (∀ t s,t∈ar k->H (t,s)=x0)
lemma fo {X:Type} [g5 X] {k:ℕ} {x0:X} (f:ax X k x0):aC f f:=
 ⟨⟨fun p=>f.toFun p.1,f.toFun.continuous.comp h8⟩,
  fun _ =>rfl,fun _ =>rfl,fun t _ ht=>f.map_bdry t ht⟩
lemma bz {X:Type} [g5 X] {k:ℕ} {x0:X} {f g:ax X k x0} (h:aC f g):aC g f:=by
 obtain⟨H,h0,h1,hb⟩:=h
 refine⟨⟨fun p=>H (p.1,unitInterval.symm p.2),
  H.continuous.comp (h8.prodMk (unitInterval.continuous_symm.comp h9))⟩,
  fun t=>by simpa using h1 t,fun t=>by simpa using h0 t,fun t _ ht=>hb t _ ht⟩
lemma bg {X:Type} [g5 X] {k:ℕ} {x0:X} {f g h:ax X k x0} (h1:aC f g) (h2:aC g h):aC f h:=by
 classical
 obtain⟨H1,h10,h11,h₁b⟩:=h1;obtain⟨H2,h20,h21,h₂b⟩:=h2
 let F:aq k×UI->X:=fun p =>
  if (p.2:ℝ)<=1/2 then H1 (p.1,ae (2*(p.2:ℝ)))
  else H2 (p.1,ae (2*(p.2:ℝ)-1))
 have hFc:Continuous F:=by
  refine ig ?_ ?_ (hZ.comp h9) h6 ?_
  . exact H1.continuous.comp (h8.prodMk
     (ad.comp (h6.mul (hZ.comp h9))))
  . exact H2.continuous.comp (h8.prodMk
     (ad.comp ((h6.mul (hZ.comp h9)).sub h6)))
  . intro p hp
    have hp':(p.2:ℝ)=1/2:=hp
    rw[a8 (by linarith),aX (by linarith),h11,h20]
 refine⟨⟨F,hFc⟩,?_,?_,?_⟩
 . intro t;show F (t,0)=f.toFun t;dsimp only[F]
   rw[if_pos (by norm_num:((0:UI):ℝ)<=1/2)]
   rw[aX (by norm_num:2*((0:UI):ℝ)<=0),h10]
 . intro t;show F (t,1)=h.toFun t;dsimp only[F]
   rw[if_neg (by norm_num:¬((1:UI):ℝ)<=1/2)]
   rw[a8 (by norm_num:1<=2*((1:UI):ℝ)-1),h21]
 . intro t s ht;show F (t,s)=x0;dsimp only[F];split_ifs <;> [exact h₁b t _ ht;exact h₂b t _ ht]
def fP (X:Type) [g5 X] (k:ℕ) (x0:X):Setoid (ax X k x0) where
 r:=aC
 iseqv:=⟨fo,bz,bg⟩
def bI (X:Type) [g5 X] (k:ℕ) (x0:X):Type:=Quotient (fP X k x0)
def bI.mk {X:Type} [g5 X] {k:ℕ} {x0:X} (f:ax X k x0):bI X k x0:=Quotient.mk (fP X k x0) f
lemma bI.sound {X:Type} [g5 X] {k:ℕ} {x0:X} {f g:ax X k x0} (h:aC f g):bI.mk f=bI.mk g:=Quotient.sound h
lemma bI.exact {X:Type} [g5 X] {k:ℕ} {x0:X} {f g:ax X k x0} (h:bI.mk f=bI.mk g):aC f g:=Quotient.exact h
def o {k:ℕ} (j:Fin k) (φ:UI->UI) (t:aq k):aq k:=Function.update t j (φ (t j))
lemma aD {k:ℕ} (j:Fin k) {φ:UI->UI} (hφ:Continuous φ) :
 Continuous (o j φ):=
 ia fun i=>by
  by_cases h:i=j
  . subst h;exact (hφ.comp (h7 i)).congr fun t=>by simp[o]
  . exact (h7 i).congr fun t=>by simp[o,h]
lemma bC {k:ℕ} (j:Fin k) (φ:UI->UI) (h0:(φ 0:ℝ)=0∨(φ 0:ℝ)=1) (h1:(φ 1:ℝ)=0∨(φ 1:ℝ)=1) {t:aq k} (ht:t∈ar k):o j φ t∈ar k:=by
 obtain⟨i,hi⟩:=ht
 by_cases h:i=j
 . subst h;refine⟨i,?_⟩;simp only[o,update_self]
   rcases hi with h' | h'
   . rw[show t i=0 from Subtype.ext h'];exact h0
   . rw[show t i=1 from Subtype.ext h'];exact h1
 . exact⟨i,by simpa[o,h] using hi⟩
lemma bM {X:Type} [g5 X] {k:ℕ} {x0:X} (j:Fin k) (f:ax X k x0) (φ₀ φ₁:UI->UI) (h0:Continuous φ₀) (h1:Continuous φ₁) (hb:∀ x:UI,(x:ℝ)=0∨(x:ℝ)=1 -> (φ₀ x:ℝ)=(φ₁ x:ℝ)∧((φ₀ x:ℝ)=0∨(φ₀ x:ℝ)=1)) :
 aC
  ⟨f.toFun.comp ⟨o j φ₀,aD j h0⟩,
   fun t ⟨i,hi⟩=>f.map_bdry _ ⟨i,by
    by_cases hij:i=j
    . subst hij;simpa[o] using (hb (t i) hi).2
    . simpa[o,hij] using hi⟩⟩
  ⟨f.toFun.comp ⟨o j φ₁,aD j h1⟩,
   fun t ⟨i,hi⟩=>f.map_bdry _ ⟨i,by
    by_cases hij:i=j
    . subst hij;simpa[o,<- (hb (t i) hi).1] using (hb (t i) hi).2
    . simpa[o,hij] using hi⟩⟩:=by
 let ψ:UI×UI->UI:=fun p =>ae ((1-(p.2:ℝ))*(φ₀ p.1:ℝ)+(p.2:ℝ)*(φ₁ p.1:ℝ))
 have hψc:Continuous ψ:=
  ad.comp
   (((h6.sub (hZ.comp h9)).mul
    (hZ.comp (h0.comp h8))).add
    ((hZ.comp h9).mul
     (hZ.comp (h1.comp h8))))
 let H:aq k×UI->X:=fun p=>f.toFun (Function.update p.1 j (ψ (p.1 j,p.2)))
 have hHc:Continuous H:=
  f.toFun.continuous.comp (ia fun i=>by
   by_cases hij:i=j
   . subst hij;exact (hψc.comp (((h7 i).comp h8).prodMk h9)).congr
      fun p=>by simp
   . exact ((h7 i).comp h8).congr fun p=>by simp[hij])
 refine⟨⟨H,hHc⟩,?_,?_,?_⟩
 . intro t;show f.toFun _ =f.toFun _;congr 1;funext i
   by_cases hij:i=j
   . subst hij;exact ip (by simp[ψ,o])
   . simp[o,hij]
 . intro t;show f.toFun _ =f.toFun _;congr 1;funext i
   by_cases hij:i=j
   . subst hij;exact ip (by simp[ψ,o])
   . simp[o,hij]
 . intro t s ⟨i,hi⟩;refine f.map_bdry _ ⟨i,?_⟩
   by_cases hij:i=j
   . subst hij;obtain⟨heq,hbd⟩:=hb (t i) hi;simp only[update_self,ψ,clampI_val,heq]
     rw[show (1-(s:ℝ))*(φ₁ (t i):ℝ)+(s:ℝ)*(φ₁ (t i):ℝ)=(φ₁ (t i):ℝ) by ring,min_eq_right (φ₁ (t i)).2.2,max_eq_right (φ₁ (t i)).2.1,<- heq]
     exact hbd
   . simpa[hij] using hi
def aW {X:Type} [g5 X] {k:ℕ} {x0:X} (j:Fin k) (f g:ax X k x0):ax X k x0 where
 toFun:=
  ⟨fun t =>
   if (t j:ℝ)<=1/2 then f.toFun (o j (fun x=>ae (2*(x:ℝ))) t)
   else g.toFun (o j (fun x=>ae (2*(x:ℝ)-1)) t),
   by
    refine ig ?_ ?_ (hZ.comp (h7 j)) h6 ?_
    . exact f.toFun.continuous.comp (aD j
       (ad.comp (h6.mul hZ)))
    . exact g.toFun.continuous.comp (aD j
       (ad.comp ((h6.mul hZ).sub h6)))
    . intro t ht
      have ht':(t j:ℝ)=1/2:=ht
      rw[f.map_bdry _ ⟨j,Or.inr (by simp[o,ht'])⟩,g.map_bdry _ ⟨j,jH (by simp[o,ht'])⟩]⟩
 map_bdry t ht:=by
  obtain⟨i,hi⟩:=ht;change (if (t j:ℝ)<=1/2 then _ else _)=x0
  by_cases hij:i=j
  . subst hij;rcases hi with h0 | h1
    . rw[if_pos (by linarith)]
      exact f.map_bdry _ ⟨i,jH (by simp[o,h0])⟩
    . rw[if_neg (by linarith)]
      exact g.map_bdry _ ⟨i,jI (by simp only[o,update_self,h1];norm_num)⟩
  . split_ifs
    . exact f.map_bdry _ ⟨i,by simpa[o,hij] using hi⟩
    . exact g.map_bdry _ ⟨i,by simpa[o,hij] using hi⟩
def cB {X:Type} [g5 X] {k:ℕ} {x0:X} (j:Fin k) (f:ax X k x0):ax X k x0:=
 ⟨f.toFun.comp ⟨o j unitInterval.symm,aD j unitInterval.continuous_symm⟩,
  fun _ ht=>f.map_bdry _ (bC j unitInterval.symm (jI (by simp)) (jH (by simp)) ht)⟩
lemma b5 {X:Type} [g5 X] {k:ℕ} {x0:X} (j:Fin k) {f1 f2 g1 g2:ax X k x0} (hf:aC f1 f2) (hg:aC g1 g2) :
 aC (aW j f1 g1) (aW j f2 g2):=by
 classical
 obtain⟨Hf,hf0,hf1,hfb⟩:=hf;obtain⟨Hg,hg0,hg1,hgb⟩:=hg
 let F:aq k×UI->X:=fun p =>
  if (p.1 j:ℝ)<=1/2 then Hf (o j (fun x=>ae (2*(x:ℝ))) p.1,p.2)
  else Hg (o j (fun x=>ae (2*(x:ℝ)-1)) p.1,p.2)
 have hFc:Continuous F:=by
  refine ig ?_ ?_ (hZ.comp ((h7 j).comp h8)) h6 ?_
  . exact Hf.continuous.comp ((aD j
     (ad.comp (h6.mul hZ))).comp h8 |>.prodMk h9)
  . exact Hg.continuous.comp ((aD j
     (ad.comp ((h6.mul hZ).sub h6))).comp h8 |>.prodMk h9)
  . intro p hp;have hp':(p.1 j:ℝ)=(1/2:ℝ):=hp
    rw[hfb _ _ ⟨j,Or.inr (by simp only[o,update_self,hp',clampI_val];norm_num)⟩,hgb _ _ ⟨j,jH (by simp only[o,update_self,hp',clampI_val];norm_num)⟩]
 refine⟨⟨F,hFc⟩,
  fun t=>by show F (t,0)=_;dsimp only[F,aW,coe_mk];split_ifs <;> [exact hf0 _;exact hg0 _],
  fun t=>by show F (t,1)=_;dsimp only[F,aW,coe_mk];split_ifs <;> [exact hf1 _;exact hg1 _],
  fun t s ⟨i,hi⟩=>by
   show F (t,s)=x0;dsimp only[F];by_cases hij:i=j
   . subst hij;rcases hi with h0 | h1
     . rw[if_pos (by linarith:(t i:ℝ)<=1/2)];exact hfb _ _ ⟨i,jH (by simp only[o,update_self,h0,clampI_val];norm_num)⟩
     . rw[if_neg (by linarith:¬(t i:ℝ)<=1/2)];exact hgb _ _ ⟨i,jI (by simp only[o,update_self,h1,clampI_val];norm_num)⟩
   . split_ifs
     . exact hfb _ _ ⟨i,by simpa[o,hij] using hi⟩
     . exact hgb _ _ ⟨i,by simpa[o,hij] using hi⟩⟩
lemma fu {X:Type} [g5 X] {k:ℕ} {x0:X} (j:Fin k) {f g:ax X k x0} (h:aC f g) :
 aC (cB j f) (cB j g):=by
 obtain⟨H,h0,h1,hb⟩:=h
 refine⟨⟨fun p=>H (o j unitInterval.symm p.1,p.2),
  H.continuous.comp ((aD j unitInterval.continuous_symm).comp h8 |>.prodMk h9)⟩,
  fun _ =>h0 _,fun _ =>h1 _,
  fun _ s ht=>hb _ s (bC j unitInterval.symm (jI (by simp)) (jH (by simp)) ht)⟩
lemma b3 {X:Type} [g5 X] {k:ℕ} {x0:X} (j:Fin k) (f:ax X k x0):aC (aW j (ax.const k x0) f) f:=by
 let φ₀:UI->UI:=fun x=>ae (2*(x:ℝ)-1)
 have hφ₀c:Continuous φ₀:=ad.comp ((h6.mul hZ).sub h6)
 have c:∀ t,(aW j (ax.const k x0) f).toFun t=f.toFun (o j φ₀ t):=fun t=>by
  change (if (t j:ℝ)<=1/2 then x0 else f.toFun (o j φ₀ t))=f.toFun (o j φ₀ t)
  split_ifs with h
  . exact (f.map_bdry _ ⟨j,jH (by simp only[o,φ₀,update_self,clampI_val];exact max_eq_left (jx (min_le_right _ _) (by linarith)))⟩).symm
  . rfl
 obtain⟨H,h0,h1,hb⟩:=bM j f φ₀ id hφ₀c ic fun x hx=>by
  rcases hx with h0 | h1
  . have:(φ₀ x:ℝ)=0:=by simp only[φ₀,clampI_val,h0];norm_num
    exact⟨by simpa[this] using h0.symm,jH this⟩
  . have:(φ₀ x:ℝ)=1:=by simp only[φ₀,clampI_val,h1];norm_num
    exact⟨by simpa[this] using h1.symm,jI this⟩
 exact⟨H,fun t=>(h0 t).trans (c t).symm,fun t=>(h1 t).trans (ju f.toFun (funext fun i=>by by_cases hij:i=j <;> simp[o,hij])),hb⟩
lemma cb {X:Type} [g5 X] {k:ℕ} {x0:X} (j:Fin k) (f:ax X k x0):aC (aW j f (ax.const k x0)) f:=by
 let φ₀:UI->UI:=fun x=>ae (2*(x:ℝ))
 have hφ₀c:Continuous φ₀:=ad.comp (h6.mul hZ)
 have c:∀ t,(aW j f (ax.const k x0)).toFun t=f.toFun (o j φ₀ t):=fun t=>by
  change (if (t j:ℝ)<=1/2 then f.toFun (o j φ₀ t) else x0)=f.toFun (o j φ₀ t)
  split_ifs with h
  . rfl
  . exact (f.map_bdry _ ⟨j,jI (by simp only[o,φ₀,update_self,clampI_val];rw[min_eq_left (by linarith),max_eq_right zero_le_one])⟩).symm
 obtain⟨H,h0,h1,hb⟩:=bM j f φ₀ id hφ₀c ic fun x hx=>by
  rcases hx with h0 | h1
  . have:(φ₀ x:ℝ)=0:=by simp only[φ₀,clampI_val,h0];norm_num
    exact⟨by simpa[this] using h0.symm,jH this⟩
  . have:(φ₀ x:ℝ)=1:=by simp only[φ₀,clampI_val,h1];norm_num
    exact⟨by simpa[this] using h1.symm,jI this⟩
 exact⟨H,fun t=>(h0 t).trans (c t).symm,fun t=>(h1 t).trans (ju f.toFun (funext fun i=>by by_cases hij:i=j <;> simp[o,hij])),hb⟩
lemma fA {X:Type} [g5 X] {k:ℕ} {x0:X} (j:Fin k) (f g h:ax X k x0) :
 aC (aW j (aW j f g) h) (aW j f (aW j g h)):=by
 classical
 let H:aq k×UI->X:=fun p =>
  let a:=(1+(p.2:ℝ))/4
  let b:=(2+(p.2:ℝ))/4
  if (p.1 j:ℝ)<=a then f.toFun (o j (fun x=>ae ((x:ℝ)/a)) p.1)
  else if (p.1 j:ℝ)<=b then g.toFun (o j (fun x=>ae (((x:ℝ)-a)/(b-a))) p.1)
  else h.toFun (o j (fun x=>ae (((x:ℝ)-b)/(1-b))) p.1)
 have d:∀ s:UI,0 < (1+(s:ℝ))/4:=fun s=>by linarith [s.2.1]
 have c:∀ s:UI,0 < 1-(2+(s:ℝ))/4:=fun s=>by linarith [s.2.2]
 have q:Continuous (fun p:aq k×UI=>(1+(p.2:ℝ))/4):=(h6.add (hZ.comp h9)).div_const 4
 have n:Continuous (fun p:aq k×UI=>(2+(p.2:ℝ))/4):=(h6.add (hZ.comp h9)).div_const 4
 have l:Continuous (fun p:aq k×UI=>(p.1 j:ℝ)):=hZ.comp ((h7 j).comp h8)
 have hHc:Continuous H:=by
  refine ig ?_ ?_ l q ?_
  . exact f.toFun.continuous.comp (ia fun i=>by
     by_cases hij:i=j
     . subst hij;exact (ad.comp (l.div q fun p=>jt (d p.2))).congr fun _ =>by simp[o]
     . exact ((h7 i).comp h8).congr fun _ =>by simp[o,hij])
  . refine ig ?_ ?_ l n ?_
    . exact g.toFun.continuous.comp (ia fun i=>by
       by_cases hij:i=j
       . subst hij;exact (ad.comp ((l.sub q).div (n.sub q) fun p=>by change (2+(p.2:ℝ))/4-(1+(p.2:ℝ))/4 ≠ 0;ring_nf;norm_num)).congr fun _ =>by simp[o]
       . exact ((h7 i).comp h8).congr fun _ =>by simp[o,hij])
    . exact h.toFun.continuous.comp (ia fun i=>by
       by_cases hij:i=j
       . subst hij;exact (ad.comp ((l.sub n).div (h6.sub n) fun p=>jt (c p.2))).congr fun _ =>by simp[o]
       . exact ((h7 i).comp h8).congr fun _ =>by simp[o,hij])
    . intro p hp;have hp':(p.1 j:ℝ)=(2+(p.2:ℝ))/4:=hp
      have hdiv:((2+(p.2:ℝ))/4-(1+(p.2:ℝ))/4)/((2+(p.2:ℝ))/4-(1+(p.2:ℝ))/4)=1:=div_self (by ring_nf;norm_num)
      rw[g.map_bdry _ ⟨j,Or.inr (by simp only[o,update_self,hp',clampI_val,hdiv];norm_num)⟩,h.map_bdry _ ⟨j,jH (by simp only[o,update_self,hp',clampI_val,sub_self,zero_div];norm_num)⟩]
  . intro p hp;have hp':(p.1 j:ℝ)=(1+(p.2:ℝ))/4:=hp
    rw[if_pos (by linarith:(p.1 j:ℝ)<=(2+(p.2:ℝ))/4)]
    rw[f.map_bdry _ ⟨j,Or.inr (by simp only[o,update_self,hp',clampI_val];rw[div_self (ne_of_gt (d p.2))];norm_num)⟩,g.map_bdry _ ⟨j,jH (by simp only[o,update_self,hp',clampI_val,sub_self,zero_div];norm_num)⟩]
 refine⟨⟨H,hHc⟩,?_,?_,?_⟩
 . intro t;show H (t,0)=_;dsimp only[H,aW,coe_mk]
   have ha0:(1+((0:UI):ℝ))/4=1/4:=by norm_num
   have hb0:(2+((0:UI):ℝ))/4=1/2:=by norm_num
   rw[ha0,hb0]
   by_cases h1:(t j:ℝ)<=1/4
   . rw[if_pos h1,if_pos (by linarith:(t j:ℝ)<=1/2)]
     have h3:(ae (2*(t j:ℝ)):ℝ)<=1/2:=by rw[i3 (by linarith [(t j).2.1]) (by linarith)];linarith
     simp only[o,update_self,h3,↓reduceIte,update_idem]
     congr 1;funext i;by_cases hij:i=j
     . subst hij;exact ip (by simp only[update_self,clampI_of_mem (by linarith [(t i).2.1]) (by linarith:2*(t i:ℝ)<=1)];congr 1;ring)
     . simp[hij]
   . rw[if_neg h1]
     by_cases h2:(t j:ℝ)<=1/2
     . rw[if_pos h2,if_pos h2]
       have h3:¬(ae (2*(t j:ℝ)):ℝ)<=1/2:=by rw[i3 (by linarith [(t j).2.1]) (by linarith)];linarith
       simp only[o,update_self,h3,↓reduceIte,update_idem]
       congr 1;funext i;by_cases hij:i=j
       . subst hij;exact ip (by simp only[update_self,clampI_of_mem (by linarith [(t i).2.1]) (by linarith:2*(t i:ℝ)<=1)];congr 1;ring)
       . simp[hij]
     . rw[if_neg h2,if_neg h2]
       congr 1;funext i;by_cases hij:i=j
       . subst hij;exact ip (by simp only[o,update_self];congr 1;ring)
       . simp[o,hij]
 . intro t;show H (t,1)=_;dsimp only[H,aW,coe_mk]
   have ha1:(1+((1:UI):ℝ))/4=1/2:=by norm_num
   have hb1:(2+((1:UI):ℝ))/4=3/4:=by norm_num
   rw[ha1,hb1]
   by_cases h1:(t j:ℝ)<=1/2
   . rw[if_pos h1,if_pos h1]
     congr 1;funext i;by_cases hij:i=j
     . subst hij;exact ip (by simp only[o,update_self];congr 1;ring)
     . simp[o,hij]
   . rw[if_neg h1,if_neg h1]
     by_cases h2:(t j:ℝ)<=3/4
     . rw[if_pos h2]
       have h3:(ae (2*(t j:ℝ)-1):ℝ)<=1/2:=by rw[i3 (by linarith) (by linarith [(t j).2.2])];linarith
       simp only[o,update_self,h3,↓reduceIte,update_idem]
       congr 1;funext i;by_cases hij:i=j
       . subst hij;exact ip (by simp only[update_self,clampI_of_mem (by linarith:(0:ℝ)<=2*(t i:ℝ)-1) (by linarith [(t i).2.2])];congr 1;ring)
       . simp[hij]
     . rw[if_neg h2]
       have h3:¬(ae (2*(t j:ℝ)-1):ℝ)<=1/2:=by rw[i3 (by linarith) (by linarith [(t j).2.2])];linarith
       simp only[o,update_self,h3,↓reduceIte,update_idem]
       congr 1;funext i;by_cases hij:i=j
       . subst hij;exact ip (by simp only[update_self,clampI_of_mem (by linarith:(0:ℝ)<=2*(t i:ℝ)-1) (by linarith [(t i).2.2])];congr 1;ring)
       . simp[hij]
 . intro t s ⟨i,hi⟩;show H (t,s)=x0;dsimp only[H]
   by_cases hij:i=j
   . subst hij;rcases hi with h0 | h1
     . rw[if_pos (by linarith [s.2.1]:(t i:ℝ)<=(1+(s:ℝ))/4)]
       exact f.map_bdry _ ⟨i,jH (by simp only[o,update_self,h0,zero_div,clampI_val];norm_num)⟩
     . rw[if_neg (by linarith [s.2.2]:¬(t i:ℝ)<=(1+(s:ℝ))/4),if_neg (by linarith [s.2.2]:¬(t i:ℝ)<=(2+(s:ℝ))/4)]
       exact h.map_bdry _ ⟨i,jI (by simp only[o,update_self,h1,clampI_val];rw[div_self (ne_of_gt (c s))];norm_num)⟩
   . split_ifs
     . exact f.map_bdry _ ⟨i,by simpa[o,hij] using hi⟩
     . exact g.map_bdry _ ⟨i,by simpa[o,hij] using hi⟩
     . exact h.map_bdry _ ⟨i,by simpa[o,hij] using hi⟩
lemma dM {X:Type} [g5 X] {k:ℕ} {x0:X} (j:Fin k) (f:ax X k x0):aC (aW j f (cB j f)) (ax.const k x0):=by
 let H:aq k×UI->X:=fun p =>f.toFun (o j (fun x=>ae ((1-(p.2:ℝ))*(1 - |2*(x:ℝ)-1|))) p.1)
 have hHc:Continuous H:=
  f.toFun.continuous.comp (ia fun i=>by
   by_cases hij:i=j
   . subst hij
     have c:Continuous (fun p:aq k×UI=>(1-(p.2:ℝ))*(1 - |2*(p.1 i:ℝ)-1|)):=
      (h6.sub (hZ.comp h9)).mul
       (h6.sub (((h6.mul (hZ.comp ((h7 i).comp h8))).sub h6).abs))
     exact (ad.comp c).congr fun _ =>by simp[o]
   . exact ((h7 i).comp h8).congr fun _ =>by simp[o,hij])
 refine⟨⟨H,hHc⟩,?_,?_,?_⟩
 . intro t;show H (t,0)=_;dsimp only[H,aW,cB,coe_mk,ContinuousMap.comp_apply]
   have hs0:((0:UI):ℝ)=0:=rfl;split_ifs with h
   . congr 1;funext i;by_cases hij:i=j
     . subst hij;exact ip (by
        simp only[o,update_self,hs0,sub_zero,one_mul]
        rw[abs_of_nonpos (by linarith:2*(t i:ℝ)-1<=0)];congr 1;ring)
     . simp[o,hij]
   . congr 1;funext i;by_cases hij:i=j
     . subst hij;exact ip (by
        simp only[o,update_self,hs0,sub_zero,one_mul,unitInterval.coe_symm_eq]
        rw[abs_of_pos (by linarith:0 < 2*(t i:ℝ)-1)]
        have h1:1-(2*(t i:ℝ)-1)=2-2*(t i:ℝ):=by ring
        have h2:1-(ae (2*(t i:ℝ)-1):ℝ)=2-2*(t i:ℝ):=by rw[i3 (by linarith:(0:ℝ)<=2*(t i:ℝ)-1) (by linarith [(t i).2.2])];ring
        rw[h1,h2,i3 (by linarith [(t i).2.2]) (by linarith)])
     . simp[o,hij]
 . intro t;show H (t,1)=x0;refine f.map_bdry _ ⟨j,jH ?_⟩;simp only[o,update_self,clampI_val]
   have hs1:((1:UI):ℝ)=1:=rfl;rw[hs1];norm_num
 . intro t s ⟨i,hi⟩;show H (t,s)=x0;refine f.map_bdry _ ⟨i,?_⟩
   by_cases hij:i=j
   . subst hij;left;rcases hi with h0 | h1
     . simp only[o,update_self,h0,clampI_val];norm_num
     . simp only[o,update_self,h1,clampI_val];norm_num
   . simpa[o,hij] using hi
lemma dt {X:Type} [g5 X] {k:ℕ} {x0:X} {i j:Fin k} (hij:i ≠ j) (a b c d:ax X k x0) :
 aW j (aW i a b) (aW i c d) =
 aW i (aW j a c) (aW j b d):=by
 apply ax.ext;intro t;change (if _ then if _ then _ else _ else if _ then _ else _)=(if _ then if _ then _ else _ else if _ then _ else _)
 have n (φ ψ:UI->UI):o i φ (o j ψ t)=o j ψ (o i φ t):=by
  funext l;by_cases hli:l=i
  . subst hli;simp[o,hij]
  . by_cases hlj:l=j
    . subst hlj;simp[o,hli]
    . simp[o,hli,hlj]
 have h1 (φ:UI->UI):(o j φ t i:ℝ)=(t i:ℝ):=by simp[o,hij]
 have h2 (φ:UI->UI):(o i φ t j:ℝ)=(t j:ℝ):=by simp[o,hij.symm]
 by_cases hj:(t j:ℝ)<=1/2 <;> by_cases hi:(t i:ℝ)<=1/2 <;>
  simp only[hj,hi,h1,h2,↓reduceIte,n]
lemma dN {X:Type} [g5 X] {k:ℕ} {x0:X} {i j:Fin k} (hij:i ≠ j) (f g:ax X k x0) :
 aC (aW i f g) (aW j f g):=by
 let c:=ax.const k x0;refine bg (b5 i (bz (cb j f))
  (bz (b3 j g))) ?_
 rw[<- dt hij f c c g];exact b5 j (cb i f) (b3 i g)
lemma eA {X:Type} [g5 X] {k:ℕ} {x0:X} {i j:Fin k} (hij:i ≠ j) (f g:ax X k x0) :
 aC (aW i f g) (aW i g f):=by
 let c:=ax.const k x0;refine bg (b5 i (bz (b3 j f))
  (bz (cb j g))) ?_
 rw[<- dt hij c g f c];exact bg (b5 j (b3 i g) (cb i f))
  (bz (dN hij g f))
def ga {X:Type} [g5 X] (k:ℕ) (x0:X):bI X (k+2) x0:=bI.mk (ax.const (k+2) x0)
def gf {X:Type} [g5 X] (k:ℕ) (x0:X) :
 bI X (k+2) x0->bI X (k+2) x0->bI X (k+2) x0:=
 Quotient.lift₂ (fun f g=>bI.mk (aW 0 f g)) fun _ _ _ _ hf hg =>bI.sound (b5 0 hf hg)
def gg {X:Type} [g5 X] (k:ℕ) (x0:X) :
 bI X (k+2) x0->bI X (k+2) x0:=
 Quotient.lift (fun f=>bI.mk (cB 0 f)) fun _ _ h =>bI.sound (fu 0 h)
lemma fT {X:Type} [g5 X] (k:ℕ) (x0:X) (a:bI X (k+2) x0):gf k x0 (gg k x0 a) a=ga k x0:=
 Quotient.inductionOn a fun f=>bI.sound <| by
  have c:cB 0 (cB 0 f)=f:=by
   apply ax.ext;intro t;change f.toFun (o 0 unitInterval.symm (o 0 unitInterval.symm t))=f.toFun t
   congr 1;funext i;by_cases hi:i=0
   . subst hi;simp[o]
   . simp[o,hi]
  have h:=dM 0 (cB 0 f);rwa[c] at h
instance instZeroPiN {X:Type} [g5 X] (k:ℕ) (x0:X) :
 Zero (bI X (k+2) x0):=⟨ga k x0⟩
instance instAddPiN {X:Type} [g5 X] (k:ℕ) (x0:X) :
 Add (bI X (k+2) x0):=⟨gf k x0⟩
instance instNegPiN {X:Type} [g5 X] (k:ℕ) (x0:X) :
 Neg (bI X (k+2) x0):=⟨gg k x0⟩
lemma fH {X:Type} [g5 X] (k:ℕ) (x0:X) (a b c:bI X (k+2) x0):(a+b)+c=a+(b+c):=Quotient.inductionOn₃ a b c fun f g h=>bI.sound (fA 0 f g h)
lemma fU {X:Type} [g5 X] (k:ℕ) (x0:X) (a:bI X (k+2) x0):0+a=a:=Quotient.inductionOn a fun f=>bI.sound (b3 0 f)
lemma e6 {X:Type} [g5 X] (k:ℕ) (x0:X) (a:bI X (k+2) x0):(-a)+a=0:=fT k x0 a
lemma fV {X:Type} [g5 X] (k:ℕ) (x0:X) (a b:bI X (k+2) x0):a+b=b+a:=
 Quotient.inductionOn₂ a b fun f g=>bI.sound (eA (i:=0) (j:=1) Fin.zero_ne_one f g)
instance instAddCommGroupPiN {X:Type} [g5 X] (k:ℕ) (x0:X) :
 AddCommGroup (bI X (k+2) x0):=
 { AddGroup.ofLeftAxioms (fH k x0) (fU k x0) (e6 k x0) with
   add_comm:=fV k x0 }
lemma dB {X:Type} [g5 X] {k:ℕ} {x0:X} (j:Fin (k+2)) (f g:ax X (k+2) x0) :
 bI.mk (aW j f g)=bI.mk f+bI.mk g:=by
 by_cases h:j=0
 . subst h;rfl
 . exact bI.sound (bz (dN (Ne.symm h) f g))
lemma e3 {X:Type} [g5 X] {k:ℕ} {x0:X} (j:Fin (k+2)) (f:ax X (k+2) x0) :
 bI.mk (cB j f)=- bI.mk f:=by
 symm;exact (eq_neg_of_add_eq_zero_right (a:=bI.mk f) (b:=bI.mk (cB j f)) <| by
  rw[<- dB j f (cB j f)];exact bI.sound (dM j f)).symm
lemma eB {X:Type} [g5 X] {k:ℕ} {x0:X} (f:ax X (k+2) x0) (hf:∀ t,f.toFun t=x0):bI.mk f=0:=by
 have heq:f=ax.const (k+2) x0:=ax.ext hf;rw[heq];rfl
def fz {X:Type} [g5 X] {k:ℕ} {x0:X} (j:Fin k) (f g h:ax X k x0):ax X k x0 where
 toFun:=
  ⟨fun t =>
   if (t j:ℝ)<=1/3 then f.toFun (o j (fun x=>ae (3*(x:ℝ))) t)
   else if (t j:ℝ)<=2/3 then g.toFun (o j (fun x=>ae (3*(x:ℝ)-1)) t)
   else h.toFun (o j (fun x=>ae (3*(x:ℝ)-2)) t),
   by
    have c:Continuous (fun t:aq k=>(t j:ℝ)):=hZ.comp (h7 j)
    refine ig ?_ ?_ c h6 ?_
    . exact f.toFun.continuous.comp (aD j (ad.comp (h6.mul hZ)))
    . refine ig ?_ ?_ c h6 ?_
      . exact g.toFun.continuous.comp (aD j (ad.comp ((h6.mul hZ).sub h6)))
      . exact h.toFun.continuous.comp (aD j (ad.comp ((h6.mul hZ).sub h6)))
      . intro t ht;have ht':(t j:ℝ)=2/3:=ht
        rw[g.map_bdry _ ⟨j,Or.inr (by simp only[o,update_self,ht',clampI_val];norm_num)⟩,h.map_bdry _ ⟨j,jH (by simp only[o,update_self,ht',clampI_val];norm_num)⟩]
    . intro t ht;have ht':(t j:ℝ)=1/3:=ht
      rw[if_pos (by linarith:(t j:ℝ)<=2/3)]
      rw[f.map_bdry _ ⟨j,Or.inr (by simp only[o,update_self,ht',clampI_val];norm_num)⟩,g.map_bdry _ ⟨j,jH (by simp only[o,update_self,ht',clampI_val];norm_num)⟩]⟩
 map_bdry t ht:=by
  obtain⟨i,hi⟩:=ht;change (if _ then _ else if _ then _ else _)=x0
  by_cases hij:i=j
  . subst hij;rcases hi with h0 | h1
    . rw[if_pos (by linarith:(t i:ℝ)<=1/3)];exact f.map_bdry _ ⟨i,jH (by simp only[o,update_self,h0,clampI_val];norm_num)⟩
    . rw[if_neg (by linarith:¬(t i:ℝ)<=1/3),if_neg (by linarith:¬(t i:ℝ)<=2/3)]
      exact h.map_bdry _ ⟨i,jI (by simp only[o,update_self,h1,clampI_val];norm_num)⟩
  . split_ifs
    . exact f.map_bdry _ ⟨i,by simpa[o,hij] using hi⟩
    . exact g.map_bdry _ ⟨i,by simpa[o,hij] using hi⟩
    . exact h.map_bdry _ ⟨i,by simpa[o,hij] using hi⟩
lemma fB {X:Type} [g5 X] {k:ℕ} {x0:X} (j:Fin (k+2)) (f g h:ax X (k+2) x0) :
 bI.mk (fz j f g h)=bI.mk f+bI.mk g+bI.mk h:=by
 classical
 let H:aq (k+2)×UI->X:=fun p =>
  let a:=(2+(p.2:ℝ))/6
  if (p.1 j:ℝ)<=a then f.toFun (o j (fun x=>ae ((x:ℝ)/a)) p.1)
  else (aW j g h).toFun (o j (fun x=>ae (((x:ℝ)-a)/(1-a))) p.1)
 have n:∀ s:UI,0 < (2+(s:ℝ))/6:=fun s=>by linarith [s.2.1]
 have d:∀ s:UI,0 < 1-(2+(s:ℝ))/6:=fun s=>by linarith [s.2.2]
 have v:Continuous (fun p:aq (k+2)×UI=>(2+(p.2:ℝ))/6):=(h6.add (hZ.comp h9)).div_const 6
 have A:Continuous (fun p:aq (k+2)×UI=>(p.1 j:ℝ)):=hZ.comp ((h7 j).comp h8)
 have hHc:Continuous H:=by
  refine ig ?_ ?_ A v ?_
  . exact f.toFun.continuous.comp (ia fun i=>by
     by_cases hij:i=j
     . subst hij;exact (ad.comp (A.div v fun p=>jt (n p.2))).congr fun _ =>by simp[o]
     . exact ((h7 i).comp h8).congr fun _ =>by simp[o,hij])
  . exact (aW j g h).toFun.continuous.comp (ia fun i=>by
     by_cases hij:i=j
     . subst hij;exact (ad.comp ((A.sub v).div (h6.sub v) fun p=>jt (d p.2))).congr fun _ =>by simp[o]
     . exact ((h7 i).comp h8).congr fun _ =>by simp[o,hij])
  . intro p hp;have hp':(p.1 j:ℝ)=(2+(p.2:ℝ))/6:=hp
    rw[f.map_bdry _ ⟨j,Or.inr (by simp only[o,update_self,hp',clampI_val];rw[div_self (ne_of_gt (n p.2))];norm_num)⟩,(aW j g h).map_bdry _ ⟨j,jH (by simp only[o,update_self,hp',clampI_val,sub_self,zero_div];norm_num)⟩]
 have E:aC (fz j f g h) (aW j f (aW j g h)):=by
  refine⟨⟨H,hHc⟩,?_,?_,?_⟩
  . intro t;show H (t,0)=_;dsimp only[H,fz,aW,coe_mk]
    have ha0:(2+((0:UI):ℝ))/6=1/3:=by norm_num
    rw[ha0]
    by_cases h1:(t j:ℝ)<=1/3
    . rw[if_pos h1,if_pos h1];congr 1;funext i;by_cases hij:i=j
      . subst hij;exact ip (by simp only[o,update_self];congr 1;ring)
      . simp[o,hij]
    . rw[if_neg h1,if_neg h1]
      have h1':(1:ℝ)/3 < (t j:ℝ):=lt_of_not_ge h1
      have l:(0:ℝ) < 1-1/3:=by norm_num
      by_cases h2:(t j:ℝ)<=2/3
      . rw[if_pos h2]
        have c:(0:ℝ)<=((t j:ℝ)-1/3)/(1-1/3)∧((t j:ℝ)-1/3)/(1-1/3)<=1:=
         ⟨jh (by linarith) (jw l),(div_le_one l).mpr (by linarith)⟩
        have h2':(ae (((t j:ℝ)-1/3)/(1-1/3)):ℝ)<=1/2:=by rw[i3 c.1 c.2,div_le_iff₀ l];linarith
        simp only[o,update_self,h2',↓reduceIte,update_idem]
        apply ju g.toFun;funext i;by_cases hij:i=j
        . subst hij;exact ip (by simp only[update_self,clampI_of_mem c.1 c.2];congr 1;ring)
        . simp[hij]
      . rw[if_neg h2]
        have h2'':(2:ℝ)/3 < (t j:ℝ):=lt_of_not_ge h2
        have c:(0:ℝ)<=((t j:ℝ)-1/3)/(1-1/3)∧((t j:ℝ)-1/3)/(1-1/3)<=1:=
         ⟨jh (by linarith) (jw l),(div_le_one l).mpr (by linarith [(t j).2.2])⟩
        have h2':¬(ae (((t j:ℝ)-1/3)/(1-1/3)):ℝ)<=1/2:=by rw[i3 c.1 c.2,not_le,lt_div_iff₀ l];linarith
        simp only[o,update_self,h2',↓reduceIte,update_idem]
        apply ju h.toFun;funext i;by_cases hij:i=j
        . subst hij;exact ip (by simp only[update_self,clampI_of_mem c.1 c.2];congr 1;ring)
        . simp[hij]
  . intro t;show H (t,1)=_;dsimp only[H,aW,coe_mk]
    have ha1:(2+((1:UI):ℝ))/6=1/2:=by norm_num
    rw[ha1]
    have q:((t j:ℝ)-1/2)/(1-1/2)=2*(t j:ℝ)-1:=by ring
    have r:(t j:ℝ)/(1/2)=2*(t j:ℝ):=by ring
    have B:o j (fun x=>ae (((x:ℝ)-1/2)/(1-1/2))) t =
     o j (fun x=>ae (2*(x:ℝ)-1)) t:=by
     funext i;by_cases hij:i=j
     . subst hij;simp only[o,update_self,q]
     . simp[o,hij]
    have D:o j (fun x=>ae ((x:ℝ)/(1/2))) t =
     o j (fun x=>ae (2*(x:ℝ))) t:=by
     funext i;by_cases hij:i=j
     . subst hij;simp only[o,update_self,r]
     . simp[o,hij]
    simp only[B,D]
  . intro t s ⟨i,hi⟩;show H (t,s)=x0;dsimp only[H];by_cases hij:i=j
    . subst hij;rcases hi with h0 | h1
      . rw[if_pos (by linarith [s.2.1]:(t i:ℝ)<=(2+(s:ℝ))/6)]
        exact f.map_bdry _ ⟨i,jH (by simp only[o,update_self,h0,zero_div,clampI_val];norm_num)⟩
      . rw[if_neg (by linarith [s.2.2]:¬(t i:ℝ)<=(2+(s:ℝ))/6)]
        exact (aW i g h).map_bdry _ ⟨i,jI (by
         simp only[o,update_self,h1,clampI_val];rw[div_self (ne_of_gt (d s))];norm_num)⟩
    . split_ifs
      . exact f.map_bdry _ ⟨i,by simpa[o,hij] using hi⟩
      . exact (aW j g h).map_bdry _ ⟨i,by simpa[o,hij] using hi⟩
 rw[bI.sound E,dB,dB,add_assoc]
def eC {X:Type} [g5 X] {k:ℕ} {x0:X} (a b:Fin k) (f:ax X k x0):ax X k x0:=
 ⟨f.toFun.comp ⟨fun t=>t∘Equiv.swap a b,ia fun _ =>h7 _⟩,
  fun _ ⟨i,hi⟩=>f.map_bdry _ ⟨Equiv.swap a b i,by simpa using hi⟩⟩
lemma fI (θ x y:ℝ) (h:|x|=1∨|y|=1) : (1:ℝ)/2<=max |cos θ*x-sin θ*y| |sin θ*x+cos θ*y|:=by
 have hsq:1<=x^2+y^2:=by
  rcases h with hx | hy
  . have :=iG x;rw[hx] at this;nlinarith [sq_nonneg y]
  . have :=iG y;rw[hy] at this;nlinarith [sq_nonneg x]
 have hrot:(cos θ*x-sin θ*y)^2+(sin θ*x+cos θ*y)^2=x^2+y^2:=by have :=Real.sin_sq_add_cos_sq θ;nlinarith
 by_contra hlt;push Not at hlt
 have h1:=jz (le_max_left _ _) hlt
 have h2:=jz (le_max_right _ _) hlt;nlinarith [iG (cos θ*x-sin θ*y),iG (sin θ*x+cos θ*y),jB (cos θ*x-sin θ*y),jB (sin θ*x+cos θ*y)]
lemma fJ {X:Type} [g5 X] {k:ℕ} {x0:X} {a b:Fin (k+2)} (hab:a ≠ b) (f:ax X (k+2) x0) :
 bI.mk (eC a b f)=- bI.mk f:=by
 let d (θ:ℝ) (t:aq (k+2)):aq (k+2):=
  let x:=2*(t a:ℝ)-1;let y:=2*(t b:ℝ)-1
  Function.update (Function.update t a (ae (cos θ*x-sin θ*y+1/2)))
   b (ae (sin θ*x+cos θ*y+1/2))
 have E:Continuous (fun p:aq (k+2)×UI=>d ((p.2:ℝ)*(Real.pi/2)) p.1):=by
  refine ia fun i=>?_
  have hθ:Continuous (fun p:aq (k+2)×UI=>(p.2:ℝ)*(Real.pi/2)):=(hZ.comp h9).mul h6
  have hx:Continuous (fun p:aq (k+2)×UI=>2*(p.1 a:ℝ)-1):=(h6.mul (hZ.comp ((h7 a).comp h8))).sub h6
  have hy:Continuous (fun p:aq (k+2)×UI=>2*(p.1 b:ℝ)-1):=(h6.mul (hZ.comp ((h7 b).comp h8))).sub h6
  by_cases hib:i=b
  . subst hib
    have v:Continuous (fun p:aq (k+2)×UI=>sin ((p.2:ℝ)*(Real.pi/2))*(2*(p.1 a:ℝ)-1)+cos ((p.2:ℝ)*(Real.pi/2))*(2*(p.1 i:ℝ)-1)+1/2):=(((Real.continuous_sin.comp hθ).mul hx).add ((Real.continuous_cos.comp hθ).mul hy)).add h6
    exact (ad.comp v).congr fun _ =>by simp[d]
  . by_cases hia:i=a
    . subst hia
      have v:Continuous (fun p:aq (k+2)×UI=>cos ((p.2:ℝ)*(Real.pi/2))*(2*(p.1 i:ℝ)-1)-sin ((p.2:ℝ)*(Real.pi/2))*(2*(p.1 b:ℝ)-1)+1/2):=(((Real.continuous_cos.comp hθ).mul hx).sub ((Real.continuous_sin.comp hθ).mul hy)).add h6
      exact (ad.comp v).congr fun _ =>by simp[d,hib]
    . exact ((h7 i).comp h8).congr fun _ =>by simp[d,hia,hib]
 have F (θ:ℝ) (t:aq (k+2)) (ht:t∈ar (k+2)):d θ t∈ar (k+2):=by
  obtain⟨i,hi⟩:=ht
  have q (hxy:|2*(t a:ℝ)-1|=1∨|2*(t b:ℝ)-1|=1):d θ t∈ar (k+2):=by
   rcases le_max_iff.mp (fI θ _ _ hxy) with ha' | hb'
   . refine⟨a,?_⟩;simp only[d,update_of_ne hab,update_self]
     rcases le_abs.mp ha' with h1 | h0
     . right;exact aA (by linarith)
     . left;exact aw (by linarith)
   . refine⟨b,?_⟩;simp only[d,update_self]
     rcases le_abs.mp hb' with h1 | h0
     . right;exact aA (by linarith)
     . left;exact aw (by linarith)
  by_cases hia:i=a
  . subst hia;exact q (jH (by rcases hi with h | h <;> rw[h] <;> norm_num))
  . by_cases hib:i=b
    . subst hib;exact q (jI (by rcases hi with h | h <;> rw[h] <;> norm_num))
    . exact⟨i,by simpa[d,hia,hib] using hi⟩
 let c:UI->UI:=fun x=>ae (2*(x:ℝ)-1/2)
 have hzc:Continuous c:=ad.comp ((h6.mul hZ).sub h6)
 have n:∀ x:UI,(x:ℝ)=0∨(x:ℝ)=1->(c x:ℝ)=(x:ℝ)∧((c x:ℝ)=0∨(c x:ℝ)=1):=by
  intro x hx;rcases hx with h0 | h1
  . have:(c x:ℝ)=0:=by simp only[c,h0,clampI_val];norm_num
    exact⟨by rw[this,h0],jH this⟩
  . have:(c x:ℝ)=1:=by simp only[c,h1,clampI_val];norm_num
    exact⟨by rw[this,h1],jI this⟩
 have hz0:(c 0:ℝ)=0:=(n 0 (jH rfl)).1
 have A:(c 1:ℝ)=1:=(n 1 (jI rfl)).1
 have l (f0:ax X (k+2) x0) :
  aC ⟨f0.toFun.comp ⟨fun t=>o b c (o a c t),
   (aD b hzc).comp (aD a hzc)⟩,
   fun _ ht=>f0.map_bdry _ (bC b c (jH hz0) (jI A)
    (bC a c (jH hz0) (jI A) ht))⟩ f0:=by
  let gb:ax X (k+2) x0:=
   ⟨f0.toFun.comp ⟨o b c,aD b hzc⟩,
    fun _ ht=>f0.map_bdry _ (bC b c (jH hz0) (jI A) ht)⟩
  obtain⟨H1,h10,h11,h1b⟩:=bM a gb c id hzc ic n;obtain⟨H2,h20,h21,h2b⟩:=bM b f0 c id hzc ic n
  have h1':aC ⟨f0.toFun.comp ⟨fun t=>o b c (o a c t),
   (aD b hzc).comp (aD a hzc)⟩,
   fun _ ht=>f0.map_bdry _ (bC b c (jH hz0) (jI A)
    (bC a c (jH hz0) (jI A) ht))⟩ gb:=
   ⟨H1,h10,fun t=>(h11 t).trans (ju gb.toFun (funext fun i=>by by_cases hij:i=a <;> simp[o,hij])),h1b⟩
  have h2':aC gb f0:=
   ⟨H2,h20,fun t=>(h21 t).trans (ju f0.toFun (funext fun i=>by by_cases hij:i=b <;> simp[o,hij])),h2b⟩
  exact bg h1' h2'
 let r0:ax X (k+2) x0:=
  ⟨f.toFun.comp ⟨d 0,(E.comp (ic.prodMk (h6 (y:=(0:UI))))).congr fun t=>by simp⟩,
   fun t ht=>f.map_bdry _ (F 0 t ht)⟩
 let r1:ax X (k+2) x0:=
  ⟨f.toFun.comp ⟨d (Real.pi/2),(E.comp (ic.prodMk (h6 (y:=(1:UI))))).congr fun t=>by simp⟩,
   fun t ht=>f.map_bdry _ (F (Real.pi/2) t ht)⟩
 have I:aC r0 r1:=
  ⟨⟨fun p=>f.toFun (d ((p.2:ℝ)*(Real.pi/2)) p.1),f.toFun.continuous.comp E⟩,
   fun _ =>by change f.toFun _ =f.toFun _;simp,
   fun _ =>by change f.toFun _ =f.toFun _;simp,
   fun t _ ht=>f.map_bdry _ (F _ t ht)⟩
 have r:∀ t,r0.toFun t=f.toFun (o b c (o a c t)):=fun t=>by
  dsimp only[r0,ContinuousMap.comp_apply,coe_mk]
  apply ju f.toFun;funext i;by_cases hib:i=b
  . subst hib;exact ip (by
     simp only[d,Real.cos_zero,Real.sin_zero,zero_mul,one_mul,zero_add,update_self,o,c,clampI_val,kM hab.symm];congr 2;ring)
  . by_cases hia:i=a
    . subst hia;exact ip (by
       simp only[d,Real.cos_zero,Real.sin_zero,one_mul,zero_mul,sub_zero,update_of_ne hib,update_self,o,c,clampI_val];congr 2;ring)
    . simp[d,o,hia,hib]
 have s:∀ t,r1.toFun t=(cB b (eC a b f)).toFun (o b c (o a c t)):=fun t=>by
  dsimp only[r1,cB,eC,ContinuousMap.comp_apply,coe_mk]
  apply ju f.toFun;funext i;by_cases hib:i=b
  . subst hib;exact ip (by
     simp only[d,Real.cos_pi_div_two,Real.sin_pi_div_two,one_mul,zero_mul,add_zero,update_self,
      comp_apply,Equiv.swap_apply_right,o,c,clampI_val,kM hab.symm,
      kM hab]
     congr 2;ring)
  . by_cases hia:i=a
    . subst hia;exact ip (by
       simp only[d,Real.cos_pi_div_two,Real.sin_pi_div_two,update_of_ne hab,update_self,
        zero_mul,one_mul,zero_sub,comp_apply,Equiv.swap_apply_left,o,c,
        unitInterval.coe_symm_eq,clampI_val]
       have B:∀ x:ℝ,max 0 (min 1 (1-x))=1-max 0 (min 1 x):=fun x=>by
        by_cases h0:x<=0
        . rw[min_eq_left (show 1<=1-x by linarith),max_eq_right (by norm_num:(0:ℝ)<=1),
           min_eq_right (show x<=1 by linarith),max_eq_left h0];norm_num
        . by_cases h1:1<=x
          . rw[min_eq_right (show 1-x<=1 by linarith),max_eq_left (show 1-x<=0 by linarith),min_eq_left h1,max_eq_right (by norm_num:(0:ℝ)<=1)];norm_num
          . rw[min_eq_right (show 1-x<=1 by linarith),max_eq_right (show 0<=1-x by linarith),
             min_eq_right (show x<=1 by linarith),max_eq_right (show 0<=x by linarith)]
       rw[show (-(2*(t b:ℝ)-1)+1/2)=1-(2*(t b:ℝ)-1/2) by ring,B,kM hab.symm])
    . simp[d,o,hia,hib,Equiv.swap_apply_of_ne_of_ne hia hib]
 have D:bI.mk f=bI.mk (cB b (eC a b f)):=
  bI.sound <| bg (bz (by
   obtain⟨H,h0,h1,hb⟩:=l f;exact⟨H,fun t=>(h0 t).trans (r t).symm,h1,hb⟩))
   (bg I (by
    obtain⟨H,h0,h1,hb⟩:=l (cB b (eC a b f));exact⟨H,fun t=>(h0 t).trans (s t).symm,h1,hb⟩))
 rw[e3] at D;rw[D,neg_neg]
def a6:∀ {n:ℕ},Fin (n+1)->Equiv.Perm (Fin (n+1))
 | _,⟨0,_⟩=>1
 | _,⟨k+1,hk⟩=>a6 ⟨k,by omega⟩*Equiv.swap ⟨k,by omega⟩ ⟨k+1,hk⟩
lemma cd:∀ {n:ℕ} (j i:Fin (n+1)), (a6 j i).val=if i=j then 0 else if i.val < j.val then i.val+1 else i.val
 | _,⟨0,_⟩,i=>by
  simp only[a6,Equiv.Perm.coe_one,id_eq]
  by_cases h:i=⟨0,by omega⟩
  . subst h;simp
  . have hv:i.val ≠ 0:=fun hv=>h (iA hv);simp
 | n,⟨k+1,hk⟩,i=>by
  simp only[a6,Equiv.Perm.mul_apply]
  by_cases h1:i=⟨k+1,hk⟩
  . subst h1;rw[Equiv.swap_apply_right,cd ⟨k,by omega⟩ ⟨k,by omega⟩];simp
  . by_cases h2:i=⟨k,by omega⟩
    . subst h2;rw[Equiv.swap_apply_left,cd ⟨k,by omega⟩ ⟨k+1,hk⟩]
      simp[show (⟨k+1,hk⟩:Fin (n+1)) ≠ ⟨k,by omega⟩ by intro h;simp[Fin.ext_iff] at h,h1]
    . rw[Equiv.swap_apply_of_ne_of_ne h2 h1,cd ⟨k,by omega⟩ i]
      have:i.val < k↔i.val < k+1:=by have:i.val ≠ k:=fun h=>h2 (iA h);omega
      simp[h1,h2,this]
lemma du {n:ℕ} (j:Fin (n+1)):(a6 j).symm 0=j:=by apply (a6 j).injective;simp only[apply_symm_apply];apply iA;rw[cd];simp
lemma eD {n:ℕ} (j:Fin (n+1)) (l:Fin n) : (a6 j).symm l.succ=j.succAbove l:=by
 apply (a6 j).injective;simp only[apply_symm_apply];apply iA;rw[cd,if_neg (succAbove_ne j l)]
 by_cases h:l.castSucc < j
 . rw[succAbove_of_castSucc_lt j l h];simp[show l.val < j.val from h]
 . rw[succAbove_of_le_castSucc j l (le_of_not_gt h)];simp[show ¬ l.val+1 < j.val by have:j.val<=l.val:=not_lt.mp h;omega]
lemma dC:∀ {n:ℕ} (j:Fin (n+1)), (Equiv.Perm.sign (a6 j):ℤ)=(-1:ℤ)^j.val
 | n,⟨0,hk⟩=>by
  rw[show a6 (⟨0,hk⟩:Fin (n+1))=1 from by unfold a6;rfl]
  simp
 | n,⟨k+1,hk⟩=>by
  have hne:(⟨k,by omega⟩:Fin (n+1)) ≠ ⟨k+1,hk⟩:=by intro h;simp[Fin.ext_iff] at h
  have c:a6 (⟨k+1,hk⟩:Fin (n+1))=a6 ⟨k,by omega⟩*Equiv.swap ⟨k,by omega⟩ ⟨k+1,hk⟩:=by simp only[a6]
  rw[c,map_mul,Equiv.Perm.sign_swap hne,Units.val_mul,Units.val_neg,Units.val_one,dC ⟨k,by omega⟩,pow_succ]
lemma en {X:Type} [g5 X] {k:ℕ} {x0:X} (p:Equiv.Perm (Fin (k+2))) (f:ax X (k+2) x0) :
 bI.mk ⟨f.toFun.comp ⟨fun t=>t∘p.symm,ia fun _ =>h7 _⟩,
  fun x ⟨i,hi⟩=>f.map_bdry _ ⟨p i,by
   dsimp only[coe_mk,comp_apply];rw[p.symm_apply_apply i];exact hi⟩⟩ =
 (Equiv.Perm.sign p:ℤ)•bI.mk f:=by
 induction p using Equiv.Perm.swap_induction_on generalizing f with
 | one=>simp only[Equiv.Perm.sign_one,Units.val_one,one_zsmul];congr 1
 | swap_mul p a b hab ih =>
  simp only[Equiv.Perm.sign_swap hab,map_mul,Units.val_neg,neg_one_mul,neg_zsmul]
  have heq :
   (⟨f.toFun.comp ⟨fun t=>t∘(Equiv.swap a b*p).symm,ia fun _ =>h7 _⟩,
    fun x ⟨i,hi⟩=>f.map_bdry _ ⟨(Equiv.swap a b*p) i,by
     dsimp only[coe_mk,comp_apply];rw[(Equiv.swap a b*p).symm_apply_apply i];exact hi⟩⟩:ax X (k+2) x0) =
   ⟨(eC a b f).toFun.comp ⟨fun t=>t∘p.symm,ia fun _ =>h7 _⟩,
    fun x ⟨i,hi⟩=>(eC a b f).map_bdry _ ⟨p i,by
     dsimp only[coe_mk,comp_apply]
     rw[p.symm_apply_apply i];exact hi⟩⟩:=by
   apply ax.ext;intro t;exact ju f.toFun (funext fun i=>ju t (by
    apply (Equiv.swap a b*p).injective;simp[Equiv.Perm.mul_apply]))
  rw[heq,ih (eC a b f),fJ hab,smul_neg]
def aJ {X:Type} [g5 X] {k:ℕ} {x0:X} (G:C(aq (k+1),X)) (j:Fin (k+1)) (b:UI) (c:∀ t:aq (k+1),(∃ i1 i2:Fin (k+1),i1 ≠ i2∧((t i1:ℝ)=0∨(t i1:ℝ)=1)∧((t i2:ℝ)=0∨(t i2:ℝ)=1))->G t=x0) (hb:(b:ℝ)=0∨(b:ℝ)=1):ax X k x0:=
 ⟨G.comp ⟨fun s=>insertNth j b s,ia fun i =>
  Fin.succAboveCases j (by simpa using h6) (fun l=>by simpa using h7 l) i⟩,
  fun _ ⟨l,hl⟩=>c _ ⟨j,j.succAbove l,(kw j l).symm,by simpa using hb,by simpa using hl⟩⟩
def aM (c:Fin 3) (x:UI):UI:=ae ((c.val:ℝ)/3+(x:ℝ)/3)
lemma bD (c:Fin 3):Continuous (aM c):=ad.comp (h6.add (hZ.div_const 3))
lemma ay (c:Fin 3) (x:UI):(aM c x:ℝ)=(c.val:ℝ)/3+(x:ℝ)/3:=by
 have h1:(c.val:ℝ)<=2:=by exact_mod_cast Nat.le_of_lt_succ c.isLt
 exact i3 (by linarith [x.2.1]) (by linarith [x.2.2])
def fc {X:Type} [g5 X] {k:ℕ} {x0:X} (h:ax X k x0) (c:Fin k->Fin 3) (d:∀ t:aq k,(∃ i:Fin k,(t i:ℝ)=(c i).val/3∨(t i:ℝ)=((c i).val+1)/3)->h.toFun t=x0) :
 ax X k x0:=
 ⟨h.toFun.comp ⟨fun t i=>aM (c i) (t i),ia fun i =>
  (bD (c i)).comp (h7 i)⟩,
  fun t ⟨i,hi⟩=>d _ ⟨i,by
   change (aM (c i) (t i):ℝ)=_∨(aM (c i) (t i):ℝ)=_;rcases hi with h0 | h1
   . left;rw[ay,h0];ring
   . right;rw[ay,h1];ring⟩⟩
lemma fW {X:Type} [g5 X] {k:ℕ} {x0:X} (h:ax X (k+2) x0) (q:∀ t:aq (k+2), (∃ i:Fin (k+2),(t i:ℝ)=1/3∨(t i:ℝ)=2/3)->h.toFun t=x0) :
 bI.mk h=∑ c:Fin (k+2)->Fin 3,
  bI.mk (fc h c fun t ⟨i,hi⟩=>by
   generalize hd:c i=d at hi
   fin_cases d
   . rcases hi with h0 | h1
     . exact h.map_bdry t ⟨i,jH (by simp only[cast_zero,zero_div] at h0;exact h0)⟩
     . exact q t ⟨i,jH (by simp only[cast_zero,zero_add] at h1;exact h1)⟩
   . rcases hi with h0 | h1
     . exact q t ⟨i,jH (by simp only[cast_one] at h0;exact h0)⟩
     . exact q t ⟨i,jI (by simp only[cast_one] at h1;norm_num at h1;exact h1)⟩
   . rcases hi with h0 | h1
     . exact q t ⟨i,jI (by simp only[cast_ofNat] at h0;exact h0)⟩
     . exact h.map_bdry t ⟨i,jI (by simp only[cast_ofNat] at h1;norm_num at h1;exact ju Subtype.val h1)⟩):=by
 have l (d:Fin 3) (x:UI) (hx:(x:ℝ)=0∨(x:ℝ)=1) :
  (aM d x:ℝ)=0∨(aM d x:ℝ)=1/3∨(aM d x:ℝ)=2/3∨(aM d x:ℝ)=1:=by
  fin_cases d
  . rcases hx with h0 | h1 <;> [exact Or.inl (by simp[ay,h0]);exact Or.inr (Or.inl (by simp[ay,h1]))]
  . rcases hx with h0 | h1 <;> [exact Or.inr (Or.inl (by simp[ay,h0]));exact Or.inr (Or.inr (Or.inl (by simp[ay,h1];norm_num)))]
  . rcases hx with h0 | h1 <;> [exact Or.inr (Or.inr (Or.inl (by simp[ay,h0])));exact Or.inr (Or.inr (Or.inr (by simp[ay,h1];norm_num)))]
 have n {t:aq (k+2)} {i:Fin (k+2)}
  (hi:(t i:ℝ)=0∨(t i:ℝ)=1/3∨(t i:ℝ)=2/3∨(t i:ℝ)=1):h.toFun t=x0:=by
  rcases hi with h0 | h1 | h2 | h3
  . exact h.map_bdry t ⟨i,jH h0⟩
  . exact q t ⟨i,jH h1⟩
  . exact q t ⟨i,jI h2⟩
  . exact h.map_bdry t ⟨i,jI h3⟩
 have r:∀(m:ℕ) (hm:m<=k+2),
  bI.mk h=∑ c:Fin m->Fin 3,
   bI.mk (⟨h.toFun.comp ⟨fun t i=>if hi:i.val < m then aM (c ⟨i.val,hi⟩) (t i) else t i,
    ia fun i=>by
     split_ifs with hi
     . exact (bD _).comp (h7 i)
     . exact h7 i⟩,
    fun t ⟨i,hi⟩=>n (i:=i) (by
     by_cases him:i.val < m
     . simp only[coe_mk,him,↓reduceDIte];exact l _ _ hi
     . simp only[coe_mk,him,↓reduceDIte];rcases hi with h0 | h1 <;> [exact Or.inl h0;exact Or.inr (Or.inr (Or.inr h1))])⟩:ax X (k+2) x0):=by
  intro m hm;induction m with
  | zero =>
   simp only[Finset.univ_unique,sum_singleton];exact ju bI.mk (ax.ext fun t=>rfl)
  | succ m ih =>
   rw[ih (le_of_succ_le hm)]
   let j:Fin (k+2):=⟨m,hm⟩
   have v (c:Fin m->Fin 3) :
    let hc:ax X (k+2) x0:=
     ⟨h.toFun.comp ⟨fun t i=>if hi:i.val < m then aM (c ⟨i.val,hi⟩) (t i) else t i,
      ia fun i=>by
       split_ifs with hi
       . exact (bD _).comp (h7 i)
       . exact h7 i⟩,
      fun t ⟨i,hi⟩=>n (i:=i) (by
       by_cases him:i.val < m
       . simp only[coe_mk,him,↓reduceDIte];exact l _ _ hi
       . simp only[coe_mk,him,↓reduceDIte];rcases hi with h0 | h1 <;> [exact Or.inl h0;exact Or.inr (Or.inr (Or.inr h1))])⟩
    bI.mk hc=∑ d:Fin 3,bI.mk (⟨hc.toFun.comp ⟨o j (aM d),aD j (bD d)⟩,
     fun t ⟨i,hi⟩=>by
      by_cases hij:i=j
      . subst hij;exact n (i:=j) (by
         simp only[coe_mk,show ¬ j.val < m by dsimp[j];omega,↓reduceDIte,o,update_self]
         exact l d (t j) hi)
      . exact hc.map_bdry _ ⟨i,by simpa[o,hij] using hi⟩⟩:ax X (k+2) x0):=by
    intro hc
    let f (d:Fin 3):ax X (k+2) x0:=
     ⟨hc.toFun.comp ⟨o j (aM d),aD j (bD d)⟩,
      fun t ⟨i,hi⟩=>by
       by_cases hij:i=j
       . subst hij;exact n (i:=j) (by
          simp only[coe_mk,show ¬ j.val < m by dsimp[j];omega,↓reduceDIte,o,update_self]
          exact l d (t j) hi)
       . exact hc.map_bdry _ ⟨i,by simpa[o,hij] using hi⟩⟩
    have s:hc=fz j (f 0) (f 1) (f 2):=by
     apply ax.ext;intro t
     change hc.toFun t=(if _ then _ else if _ then _ else _)
     by_cases h1:(t j:ℝ)<=1/3
     . rw[if_pos h1];apply ju hc.toFun;funext i;by_cases hij:i=j
       . subst hij;apply ip;simp only[coe_mk,o,update_self,ay,val_zero,cast_zero]
         rw[i3 (by linarith [(t j).2.1]) (by linarith)];ring
       . simp[o,hij]
     . rw[if_neg h1];by_cases h2:(t j:ℝ)<=2/3
       . rw[if_pos h2];apply ju hc.toFun;funext i;by_cases hij:i=j
         . subst hij;apply ip;simp only[coe_mk,o,update_self,ay,val_one,cast_one]
           rw[i3 (by linarith) (by linarith)];ring
         . simp[o,hij]
       . rw[if_neg h2];apply ju hc.toFun;funext i;by_cases hij:i=j
         . subst hij;apply ip;simp only[coe_mk,o,update_self,ay,val_two,cast_ofNat]
           rw[i3 (by linarith) (by linarith [(t j).2.2])];ring
         . simp[o,hij]
    exact (ju bI.mk s).trans (by rw[fB,Fin.sum_univ_three])
   simp_rw[v]
   rw[<- Fintype.sum_prod_type']
   refine Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.snocEquiv (α:=fun _ =>Fin 3))) _ _ fun p=>?_
   apply ju bI.mk;apply ax.ext;intro t;change h.toFun _ =h.toFun _;congr 1;funext i
   by_cases hi1:i.val < m
   . have hij:i ≠ j:=fun h=>by subst h;exact Nat.lt_irrefl _ hi1
     simp only[coe_mk,hi1,Nat.lt_succ_of_lt hi1,↓reduceDIte,o,update_of_ne hij]
     congr 1;exact (jT (α:=fun _ =>Fin 3) p.2 p.1 ⟨i.val,hi1⟩).symm
   . by_cases hij:i=j
     . subst hij;simp only[coe_mk,j,lt_succ_self,show ¬ m < m from Nat.lt_irrefl m,↓reduceDIte,o,update_self]
       congr 1;exact (snoc_last (α:=fun _ =>Fin 3) p.2 p.1).symm
     . have:¬ i.val < m+1:=by intro hlt;apply hij;ext;dsimp[j];omega
       simp only[coe_mk,hi1,this,↓reduceDIte,o,update_of_ne hij]
 convert r (k+2) le_rfl using 1
 refine jN rfl fun c _ =>ju bI.mk (ax.ext fun t=>?_)
 change h.toFun (fun i=>aM (c i) (t i))=h.toFun (fun i=>if hi:i.val < k+2 then aM (c ⟨i.val,hi⟩) (t i) else t i)
 congr 1;funext i;simp[i.isLt]
def bK {k:ℕ} (hk:0 < k) (u:aq k):aq (k+1):=
 let m:ℝ:=Finset.univ.sup' ⟨⟨0,hk⟩,g9 _⟩ (fun i=>|(u i:ℝ)-1/2|)
 cons (ae (3/2-3*m)) (fun i=>ae (3*(u i:ℝ)-1))
lemma cx {k:ℕ} (hk:0 < k):Continuous (bK hk):=by
 have c:Continuous (fun u:aq k =>
  Finset.univ.sup' ⟨⟨0,hk⟩,g9 _⟩ (fun i=>|(u i:ℝ)-1/2|)):=
  Continuous.finset_sup'_apply _ fun i _ =>((hZ.comp (h7 i)).sub h6).abs
 exact ia fun i=>Fin.cases
  (ad.comp (h6.sub (h6.mul c)))
  (fun l=>ad.comp ((h6.mul (hZ.comp (h7 l))).sub h6)) i
theorem fd {X:Type} [g5 X] {k:ℕ} {x0:X} (G:C(aq (k+3),X)) (n:∀ t:aq (k+3), (∃ i1 i2:Fin (k+3),i1 ≠ i2∧((t i1:ℝ)=0∨(t i1:ℝ)=1)∧((t i2:ℝ)=0∨(t i2:ℝ)=1))->G t=x0) :
 ∑ j:Fin (k+3),(-1:ℤ)^j.val •
  (bI.mk (aJ G j 1 n (jI rfl))-bI.mk (aJ G j 0 n (jH rfl))) =
  (0:bI X (k+2) x0):=by
 classical
 let m:=k+2;have hm:0 < m:=by omega
 have E (u:aq m) (i:Fin m) (hi:(u i:ℝ)=0∨(u i:ℝ)=1) :
  Finset.univ.sup' ⟨⟨0,hm⟩,g9 _⟩ (fun l=>|(u l:ℝ)-1/2|)=1/2:=
  iF (sup'_le _ _ fun l _ =>abs_le.mpr ⟨by linarith [(u l).2.1],by linarith [(u l).2.2]⟩)
   (jx (by rcases hi with h0 | h1 <;> [rw[h0];rw[h1]] <;> norm_num)
    (le_sup' (fun l=>|(u l:ℝ)-1/2|) (g9 i)))
 let h:ax X m x0:=
  ⟨G.comp ⟨bK hm,cx hm⟩,fun u ⟨i,hi⟩ =>
   n _ ⟨0,i.succ,(kC i).symm,
    jH (by
     show (ae (3/2-3*Finset.univ.sup' _ _):ℝ)=0
     rw[E u i hi];exact aw (by norm_num)),
    by rcases hi with h0 | h1
       . left;show (ae (3*(u i:ℝ)-1):ℝ)=0;rw[h0];exact aw (by norm_num)
       . right;show (ae (3*(u i:ℝ)-1):ℝ)=1;rw[h1];exact aA (by norm_num)⟩⟩
 have aV:bI.mk h=bI.mk (aJ G 0 0 n (jH rfl)):=by
  let L:ax X m x0:=
   ⟨(aJ G 0 0 n (jH rfl)).toFun.comp
    ⟨fun u l=>ae (3*(u l:ℝ)-1),ia fun l =>ad.comp ((h6.mul (hZ.comp (h7 l))).sub h6)⟩,
    fun u ⟨i,hi⟩=>(aJ G 0 0 n (jH rfl)).map_bdry _ ⟨i,by
     rcases hi with h0 | h1
     . left;show (ae (3*(u i:ℝ)-1):ℝ)=0;rw[h0];exact aw (by norm_num)
     . right;show (ae (3*(u i:ℝ)-1):ℝ)=1;rw[h1];exact aA (by norm_num)⟩⟩
  have a1:aC h L:=
   ⟨⟨fun p=>G (Fin.cases (motive:=fun _ =>UI) (ae ((1-(p.2:ℝ))*(bK hm p.1 0:ℝ))) (fun l=>bK hm p.1 l.succ)),
    G.continuous.comp (ia fun i=>by
     cases i using Fin.cases with
     | zero =>
      exact ad.comp ((h6.sub (hZ.comp h9)).mul
       (hZ.comp ((h7 (0:Fin (m+1))).comp ((cx hm).comp h8))))
     | succ l =>
      change Continuous (fun p:aq m×UI=>bK hm p.1 l.succ);exact (h7 l.succ).comp ((cx hm).comp h8))⟩,
    fun _ =>ju G (funext fun i=>Fin.cases (by simp) (fun _ =>rfl) i),
    fun _ =>ju G (funext fun i=>Fin.cases (by simp[bK,aX (le_refl (0:ℝ))]) (fun _ =>rfl) i),
    fun u s ⟨i,hi⟩=>n _ ⟨0,i.succ,(kC i).symm,
     jH (by
      have h0:(bK hm u 0:ℝ)=0:=by
       show (ae (3/2-3*Finset.univ.sup' _ _):ℝ)=0
       rw[E u i hi];exact aw (by norm_num)
      simp[h0]),
     by rcases hi with h0 | h1
        . left;show (ae (3*(u i:ℝ)-1):ℝ)=0;rw[h0];exact aw (by norm_num)
        . right;show (ae (3*(u i:ℝ)-1):ℝ)=1;rw[h1];exact aA (by norm_num)⟩⟩
  have a2:aC L (aJ G 0 0 n (jH rfl)):=
   ⟨⟨fun p=>G (insertNth (α:=fun _ =>UI) 0 0 fun l =>
    ae ((1-(p.2:ℝ))*(ae (3*(p.1 l:ℝ)-1):ℝ)+(p.2:ℝ)*(p.1 l:ℝ))),
    G.continuous.comp (ia fun i=>Fin.succAboveCases 0 h6
     (fun l=>ad.comp
      (((h6.sub (hZ.comp h9)).mul
       (hZ.comp (ad.comp
        ((h6.mul (hZ.comp ((h7 l).comp h8))).sub h6)))).add
       ((hZ.comp h9).mul
        (hZ.comp ((h7 l).comp h8))))) i)⟩,
    fun u=>ju G (funext fun i=>Fin.succAboveCases 0 (by simp) (fun l=>by
     exact ip (by
      change (ae ((1-0)*(ae (3*(u l:ℝ)-1):ℝ)+0*(u l:ℝ)):ℝ)=(ae (3*(u l:ℝ)-1):ℝ)
      simp)) i),
    fun u=>ju G (funext fun i=>Fin.succAboveCases 0 (by simp) (fun l=>by simp) i),
    fun u _ ⟨i,hi⟩=>n _ ⟨0,i.succ,(kC i).symm,jH (by simp),by
     rcases hi with h0 | h1
     . left;simp[h0]
     . right;rw[show (i.succ:Fin (m+1))=(0:Fin (m+1)).succAbove i from rfl,insertNth_apply_succAbove];change (ae ((1-_)*(ae (3*(u i:ℝ)-1):ℝ)+_*(u i:ℝ)):ℝ)=1
       rw[h1,show (ae (3*1-1:ℝ):ℝ)=1 from aA (by norm_num)]
       exact aA (by linarith)⟩⟩
  exact bI.sound (bg a1 a2)
 have I:∀ u:aq m,(∃ i:Fin m,(u i:ℝ)=1/3∨(u i:ℝ)=2/3)->h.toFun u=x0:=by
  intro u ⟨i,hi⟩
  let mx:ℝ:=Finset.univ.sup' ⟨⟨0,hm⟩,g9 _⟩ (fun l=>|(u l:ℝ)-1/2|)
  have Y:(1:ℝ)/6<=mx:=
   jx (by rcases hi with h1 | h2 <;> [rw[h1];rw[h2]] <;> norm_num)
    (le_sup' (fun l=>|(u l:ℝ)-1/2|) (g9 i))
  have c1:(bK hm u i.succ:ℝ)=0∨(bK hm u i.succ:ℝ)=1:=by
   rcases hi with h1 | h2
   . left;show (ae (3*(u i:ℝ)-1):ℝ)=0;rw[h1];exact aw (by norm_num)
   . right;show (ae (3*(u i:ℝ)-1):ℝ)=1;rw[h2];exact aA (by norm_num)
  by_cases hother:∃ j:Fin m,j ≠ i∧(1:ℝ)/6<=|(u j:ℝ)-1/2|
  . obtain⟨j,hji,hj⟩:=hother
    exact n _ ⟨i.succ,j.succ,fun heq=>hji (kA _ heq).symm,c1,by
     rcases le_abs.mp hj with hpos | hneg
     . right;show (ae (3*(u j:ℝ)-1):ℝ)=1;exact aA (by linarith)
     . left;show (ae (3*(u j:ℝ)-1):ℝ)=0;exact aw (by linarith)⟩
  . push Not at hother
    have Z:mx=1/6:=iF
     (sup'_le _ _ fun l _ =>by
      by_cases hli:l=i
      . subst hli;rcases hi with h1 | h2 <;> [rw[h1];rw[h2]] <;> norm_num
      . exact jw (hother l hli)) Y
    exact n _ ⟨0,i.succ,(kC i).symm,jI (by
     show (ae (3/2-3*mx):ℝ)=1;rw[Z];exact aA (by norm_num)),c1⟩
 have cV:=fW h I
 let B:Fin m->Fin 3:=fun _ =>1
 let v (j:Fin m):Fin m->Fin 3:=Function.update B j 2
 let A (j:Fin m):Fin m->Fin 3:=Function.update B j 0
 have O (j:Fin m) (b:UI) (s:aq m) (l:Fin m) :
  (insertNth (α:=fun _ =>UI) j.succ b (s∘(a6 j).symm)) l.succ=if l=j then b else s l:=by
  by_cases hlj:l=j
  . subst hlj;simp[insertNth_apply_same]
  . have hne:l.succ ≠ j.succ:=fun he=>hlj (kA _ he)
    obtain⟨r,hr⟩:=ka hne;rw[<- hr,insertNth_apply_succAbove]
    have bU:r ≠ 0:=by intro h0;subst h0;have :=ju Fin.val hr;simp[succAbove] at this
    obtain⟨q,hq⟩:=j8 bU;rw[hq];simp only[comp_apply,eD]
    have dU:(j.succAbove q).succ=l.succ:=by
     rw[<- hr,hq];by_cases hlt:q.castSucc < j
     . have c0:q.succ.castSucc < j.succ:=Fin.castSucc_lt_succ_iff.mpr hlt
       simp[succAbove,hlt]
     . have c0:¬ q.succ.castSucc < j.succ:=not_lt.mpr (by change j.val+1<=q.val+1;have:j.val<=q.val:=not_lt.mp hlt;omega)
       simp[succAbove,hlt]
    rw[succ_injective _ dU];simp[hlj]
 have b1 (c:Fin m->Fin 3) (hc:∀ t:aq m,(∃ i:Fin m,(t i:ℝ)=(c i).val/3∨(t i:ℝ)=((c i).val+1)/3)->h.toFun t=x0) :
  bI.mk (fc h c hc) =
   if c=B then bI.mk (aJ G 0 1 n (jI rfl))
   else if hP:∃ j,c=v j then (-1:ℤ)^(hP.choose.val+1)•bI.mk (aJ G hP.choose.succ 1 n (jI rfl))
   else if hN:∃ j,c=A j then-((-1:ℤ)^(hN.choose.val+1)•bI.mk (aJ G hN.choose.succ 0 n (jH rfl)))
   else 0:=by
  by_cases hcm:c=B
  . subst hcm;rw[if_pos rfl];congr 1;apply ax.ext;intro t;apply ju G;funext i
    refine Fin.cases ?_ ?_ i
    . have hle:Finset.univ.sup' ⟨⟨0,hm⟩,g9 _⟩ (fun l=>|(aM 1 (t l):ℝ)-1/2|)<=1/6:=
       sup'_le _ _ fun l _ =>by
        rw[ay]
        exact abs_le.mpr ⟨by simp only[val_one,cast_one];linarith [(t l).2.1],
         by simp only[val_one,cast_one];linarith [(t l).2.2]⟩
      exact ip (by
       change (ae (3/2-3*Finset.univ.sup' ⟨⟨0,hm⟩,g9 _⟩ (fun l=>|(aM 1 (t l):ℝ)-1/2|)):ℝ)=1
       exact aA (by linarith))
    . intro l;exact ip (by
       change (ae (3*(aM 1 (t l):ℝ)-1):ℝ)=(t l:ℝ)
       rw[ay,show (((1:Fin 3).val:ℝ))=1 by norm_num,
        show 3*(1/3+(t l:ℝ)/3)-1=(t l:ℝ) by ring,
        i3 (t l).2.1 (t l).2.2])
  . rw[if_neg hcm]
    by_cases hP:∃ j,c=v j
    . rw[dif_pos hP];generalize hj:hP.choose=j
      have cp:c=v j:=hj▸hP.choose_spec;subst cp
      let K:=aJ G j.succ 1 n (jI rfl)
      let D:ax X m x0:=
       ⟨K.toFun.comp ⟨fun t=>t∘(a6 j).symm,ia fun _ =>h7 _⟩,
        fun _ ⟨i,hi⟩=>K.map_bdry _ ⟨a6 j i,by simpa using hi⟩⟩
      have aU:fc h (v j) hc=cB j D:=by
       apply ax.ext;intro t;apply ju G;funext i
       have hmx:Finset.univ.sup' ⟨⟨0,hm⟩,g9 _⟩ (fun l=>|(aM (v j l) (t l):ℝ)-1/2|)=1/6+(t j:ℝ)/3:=
        iF (sup'_le _ _ fun l _ =>by
         by_cases hlj:l=j
         . subst hlj;simp only[v,update_self,ay]
           exact abs_le.mpr ⟨by simp only[val_two,cast_ofNat];linarith [(t l).2.1],
            by simp only[val_two,cast_ofNat];linarith [(t l).2.2]⟩
         . simp only[v,B,update_of_ne hlj,ay]
           exact abs_le.mpr ⟨by simp only[val_one,cast_one];linarith [(t l).2.1,(t j).2.1],
            by simp only[val_one,cast_one];linarith [(t l).2.2,(t j).2.1]⟩)
        (jx (by
         simp only[v,update_self,ay]
         rw[abs_of_nonneg (by simp only[val_two,cast_ofNat];linarith [(t j).2.1])]
         simp only[val_two,cast_ofNat];linarith)
         (le_sup' (fun l=>|(aM (v j l) (t l):ℝ)-1/2|) (g9 j)))
       refine Fin.cases ?_ ?_ i
       . exact ip (by
          simp only[bK,cons_zero,hmx,coe_mk]
          have h0:(insertNth (α:=fun _ =>UI) j.succ (1:UI) (o j unitInterval.symm t∘(a6 j).symm)) 0=(o j unitInterval.symm t∘(a6 j).symm) 0:=by rw[show (0:Fin (m+1))=j.succ.succAbove 0 from by simp[succAbove]];exact kc _ _ _ _
          rw[h0];simp only[comp_apply,du,o,update_self,unitInterval.coe_symm_eq]
          rw[show 3/2-3*(1/6+(t j:ℝ)/3)=1-(t j:ℝ) by ring,i3 (by linarith [(t j).2.2]) (by linarith [(t j).2.1])])
       . intro l;dsimp only[bK,cB,D,K,aJ,ContinuousMap.comp_apply,coe_mk,cons_succ];rw[O j 1 (o j unitInterval.symm t) l]
         by_cases hlj:l=j
         . subst hlj;exact ip (by
            rw[cons_succ,if_pos rfl];change (ae (3*(aM (v l l) (t l):ℝ)-1):ℝ)=1;simp only[v,update_self,ay,val_two,cast_ofNat]
            exact aA (by linarith [(t l).2.1]))
         . exact ip (by simp[v,B,hlj,ay,o];ring_nf;exact i3 (t l).2.1 (t l).2.2)
      rw[aU,e3,en,dC,pow_succ,mul_comm ((-1:ℤ)^j.val) (-1),neg_one_mul,neg_zsmul]
    . rw[dif_neg hP]
      by_cases hN:∃ j,c=A j
      . rw[dif_pos hN];generalize hj:hN.choose=j
        have cp:c=A j:=hj▸hN.choose_spec;subst cp
        let K:=aJ G j.succ 0 n (jH rfl)
        let D:ax X m x0:=
         ⟨K.toFun.comp ⟨fun t=>t∘(a6 j).symm,ia fun _ =>h7 _⟩,
          fun _ ⟨i,hi⟩=>K.map_bdry _ ⟨a6 j i,by simpa using hi⟩⟩
        have bV:fc h (A j) hc=D:=by
         apply ax.ext;intro t;apply ju G;funext i
         have hmx:Finset.univ.sup' ⟨⟨0,hm⟩,g9 _⟩ (fun l=>|(aM (A j l) (t l):ℝ)-1/2|)=1/2-(t j:ℝ)/3:=
          iF (sup'_le _ _ fun l _ =>by
           by_cases hlj:l=j
           . subst hlj;simp only[A,update_self,ay]
             exact abs_le.mpr ⟨by simp only[val_zero,cast_zero];linarith [(t l).2.1],
              by simp only[val_zero,cast_zero];linarith [(t l).2.2]⟩
           . simp only[A,B,update_of_ne hlj,ay]
             exact abs_le.mpr ⟨by simp only[val_one,cast_one];linarith [(t l).2.1,(t j).2.2],
              by simp only[val_one,cast_one];linarith [(t l).2.2,(t j).2.2]⟩)
          (jx (by
           simp only[A,update_self,ay]
           rw[abs_of_nonpos (by simp only[val_zero,cast_zero];linarith [(t j).2.2])]
           simp only[val_zero,cast_zero];linarith)
           (le_sup' (fun l=>|(aM (A j l) (t l):ℝ)-1/2|) (g9 j)))
         refine Fin.cases ?_ ?_ i
         . exact ip (by
            simp only[bK,cons_zero,hmx,coe_mk]
            have h0:(insertNth (α:=fun _ =>UI) j.succ (0:UI) (t∘(a6 j).symm)) 0=(t∘(a6 j).symm) 0:=by rw[show (0:Fin (m+1))=j.succ.succAbove 0 from by simp[succAbove]];exact kc _ _ _ _
            rw[h0];simp only[comp_apply,du]
            rw[show 3/2-3*(1/2-(t j:ℝ)/3)=(t j:ℝ) by ring,i3 (t j).2.1 (t j).2.2])
         . intro l;dsimp only[bK,D,K,aJ,ContinuousMap.comp_apply,coe_mk,cons_succ];rw[O j 0 t l]
           by_cases hlj:l=j
           . subst hlj;exact ip (by
              rw[cons_succ,if_pos rfl];change (ae (3*(aM (A l l) (t l):ℝ)-1):ℝ)=0;simp only[A,update_self,ay,val_zero,cast_zero]
              exact aw (by linarith [(t l).2.2]))
           . exact ip (by simp[A,B,hlj,ay];ring_nf;exact i3 (t l).2.1 (t l).2.2)
        rw[bV,en,dC,pow_succ,mul_comm ((-1:ℤ)^j.val) (-1),neg_one_mul,neg_zsmul,neg_neg]
      . rw[dif_neg hN]
        have cq:∃ i1 i2:Fin m,i1 ≠ i2∧c i1 ≠ 1∧c i2 ≠ 1:=by
         obtain⟨i1,hi1⟩:∃ i1,c i1 ≠ 1:=by by_contra R;push Not at R;exact hcm (funext R)
         by_contra hno;push Not at hno
         have R:∀ i2,i2 ≠ i1->c i2=1:=fun i2 h2=>hno i1 i2 h2.symm hi1
         rcases (show c i1=0∨c i1=2 by have :=(c i1).isLt;omega) with h0 | h2
         . exact hN ⟨i1,funext fun i=>by by_cases hi:i=i1 <;> [exact (by subst hi;simp[A,h0]);exact (by simp[A,B,hi,R i hi])]⟩
         . exact hP ⟨i1,funext fun i=>by by_cases hi:i=i1 <;> [exact (by subst hi;simp[v,h2]);exact (by simp[v,B,hi,R i hi])]⟩
        obtain⟨i1,i2,hne,h1,h2⟩:=cq
        refine eB _ fun t=>n _ ⟨i1.succ,i2.succ,fun he=>hne (kA _ he),?_,?_⟩
        . rcases (show c i1=0∨c i1=2 by have :=(c i1).isLt;omega) with h0 | h2'
          . left;show (ae (3*(aM (c i1) (t i1):ℝ)-1):ℝ)=0
            rw[ay,h0,show ((0:Fin 3).val:ℝ)=0 by norm_num];exact aw (by linarith [(t i1).2.2])
          . right;show (ae (3*(aM (c i1) (t i1):ℝ)-1):ℝ)=1
            rw[ay,h2',show ((2:Fin 3).val:ℝ)=2 by norm_num];exact aA (by linarith [(t i1).2.1])
        . rcases (show c i2=0∨c i2=2 by have :=(c i2).isLt;omega) with h0 | h2'
          . left;show (ae (3*(aM (c i2) (t i2):ℝ)-1):ℝ)=0
            rw[ay,h0,show ((0:Fin 3).val:ℝ)=0 by norm_num];exact aw (by linarith [(t i2).2.2])
          . right;show (ae (3*(aM (c i2) (t i2):ℝ)-1):ℝ)=1
            rw[ay,h2',show ((2:Fin 3).val:ℝ)=2 by norm_num];exact aA (by linarith [(t i2).2.1])
 have F:Injective v:=fun j1 j2 he=>by by_contra hne;have :=jv he j1;simp[v,B,hne] at this
 have H:Injective A:=fun j1 j2 he=>by by_contra hne;have :=jv he j1;simp[A,B,hne] at this
 have P:∑ c:Fin m->Fin 3,bI.mk (fc h c fun t ⟨i,hi⟩=>by
  generalize hd:c i=d at hi
  fin_cases d
  . rcases hi with h0 | h1
    . exact h.map_bdry t ⟨i,jH (by simp only[cast_zero,zero_div] at h0;exact h0)⟩
    . exact I t ⟨i,jH (by simp only[cast_zero,zero_add] at h1;exact h1)⟩
  . rcases hi with h0 | h1
    . exact I t ⟨i,jH (by simp only[cast_one] at h0;exact h0)⟩
    . exact I t ⟨i,jI (by simp only[cast_one] at h1;norm_num at h1;exact h1)⟩
  . rcases hi with h0 | h1
    . exact I t ⟨i,jI (by simp only[cast_ofNat] at h0;exact h0)⟩
    . exact h.map_bdry t ⟨i,jI (by simp only[cast_ofNat] at h1;norm_num at h1;exact ju Subtype.val h1)⟩) =
  bI.mk (aJ G 0 1 n (jI rfl)) +
  ∑ j:Fin m,(-1:ℤ)^(j.val+1) •
   (bI.mk (aJ G j.succ 1 n (jI rfl))-bI.mk (aJ G j.succ 0 n (jH rfl))):=by
  rw[sum_congr rfl fun c _ =>b1 c _]
  let S:Finset (Fin m->Fin 3):=insert B (Finset.univ.image v∪Finset.univ.image A);rw[<- sum_subset (Finset.subset_univ S)]
  . have T:B∉Finset.univ.image v∪Finset.univ.image A:=by
     simp only[Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,not_or,not_exists]
     exact⟨fun j he=>by have :=jv he j;simp[v,B] at this,
      fun j he=>by have :=jv he j;simp[A,B] at this⟩
    have b2:Disjoint (Finset.univ.image v) (Finset.univ.image A):=Finset.disjoint_left.mpr fun _ h1 h2=>by
     obtain⟨j1,_,rfl⟩:=ix.mp h1;obtain⟨j2,_,he⟩:=ix.mp h2
     have :=jv he j1;by_cases hj:j1=j2
     . subst hj;simp[v,A] at this
     . simp[v,A,B,hj] at this
    rw[Finset.sum_insert T,sum_union b2,if_pos rfl,kD (fun _ _ _ _ h=>F h),kD (fun _ _ _ _ h=>H h)]
    congr 1
    have hp (j:Fin m) :
     (if v j=B then bI.mk (aJ G 0 1 n (jI rfl))
      else if hP:∃ i,v j=v i then (-1:ℤ)^(hP.choose.val+1)•bI.mk (aJ G hP.choose.succ 1 n (jI rfl))
      else if hN:∃ i,v j=A i then-((-1:ℤ)^(hN.choose.val+1)•bI.mk (aJ G hN.choose.succ 0 n (jH rfl)))
      else 0) =
     (-1:ℤ)^(j.val+1)•bI.mk (aJ G j.succ 1 n (jI rfl)):=by
     have hne:v j ≠ B:=fun he=>by have :=jv he j;simp[v,B] at this
     have hex:∃ i,v j=v i:=⟨j,rfl⟩
     rw[if_neg hne,dif_pos hex,(F hex.choose_spec).symm]
    have hn (j:Fin m) :
     (if A j=B then bI.mk (aJ G 0 1 n (jI rfl))
      else if hP:∃ i,A j=v i then (-1:ℤ)^(hP.choose.val+1)•bI.mk (aJ G hP.choose.succ 1 n (jI rfl))
      else if hN:∃ i,A j=A i then-((-1:ℤ)^(hN.choose.val+1)•bI.mk (aJ G hN.choose.succ 0 n (jH rfl)))
      else 0) =
     - ((-1:ℤ)^(j.val+1)•bI.mk (aJ G j.succ 0 n (jH rfl))):=by
     have hne:A j ≠ B:=fun he=>by have :=jv he j;simp[A,B] at this
     have cU:¬ ∃ i,A j=v i:=fun ⟨i,hi⟩=>by
      have :=jv hi j;by_cases hj:j=i
      . subst hj;simp[v,A] at this
      . simp[v,A,B,hj] at this
     have hex:∃ i,A j=A i:=⟨j,rfl⟩
     rw[if_neg hne,dif_neg cU,dif_pos hex,(H hex.choose_spec).symm]
    simp_rw[hp,hn,<- sum_add_distrib]
    exact jN rfl fun j _ =>by rw[smul_sub,sub_eq_add_neg]
  . intro c _ hcS;simp only[S,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,not_or,not_exists] at hcS
    rw[if_neg hcS.1,dif_neg (by push Not;exact fun j he=>hcS.2.1 j he.symm),dif_neg (by push Not;exact fun j he=>hcS.2.2 j he.symm)]
 rw[sum_univ_succ];simp only[val_zero,pow_zero,one_zsmul,val_succ]
 have heq:bI.mk (aJ G 0 1 n (jI rfl)) +
  ∑ j:Fin m,(-1:ℤ)^(j.val+1) •
   (bI.mk (aJ G j.succ 1 n (jI rfl))-bI.mk (aJ G j.succ 0 n (jH rfl))) =
  bI.mk (aJ G 0 0 n (jH rfl)):=by rw[<- P,<- cV,aV]
 calc bI.mk (aJ G 0 1 n (jI rfl))-bI.mk (aJ G 0 0 n (jH rfl)) +
       ∑ j:Fin m,(-1:ℤ)^(j.val+1) •
         (bI.mk (aJ G j.succ 1 n (jI rfl))-bI.mk (aJ G j.succ 0 n (jH rfl)))
     = (bI.mk (aJ G 0 1 n (jI rfl)) +
         ∑ j:Fin m,(-1:ℤ)^(j.val+1) •
           (bI.mk (aJ G j.succ 1 n (jI rfl))-bI.mk (aJ G j.succ 0 n (jH rfl)))) -
       bI.mk (aJ G 0 0 n (jH rfl)):=by abel
   _ =0:=i7.mpr heq
def bt (X:Type) [g5 X] (k:ℕ):Prop:=
 ∀ g:C(↥(ar k),X),∃ G:C(aq k,X),∀ t:↥(ar k),G t.val=g t
lemma dD {X Y:Type} [g5 X] [g5 Y] (e:X ≃ₕ Y) {k:ℕ} (hk:0 < k) (hY:bt Y k):bt X k:=by
 intro g
 obtain⟨GY,hGY⟩:=hY (e.toFun.comp g)
 obtain⟨H⟩:=e.left_inv
 let d:aq k->ℝ:=fun t=>Finset.univ.sup' ⟨⟨0,hk⟩,g9 _⟩ (fun i=>|(t i:ℝ)-1/2|)
 have l:Continuous d:=Continuous.finset_sup'_apply _ fun i _ =>((hZ.comp (h7 i)).sub h6).abs
 let inner (t:aq k):aq k:=fun i=>ae (2*(t i:ℝ)-1/2)
 have q:Continuous inner:=ia fun i =>ad.comp ((h6.mul (hZ.comp (h7 i))).sub h6)
 let proj (t:aq k):aq k:=fun i=>ae (1/2+((t i:ℝ)-1/2)/(2*max (d t) (1/4)))
 have n:Continuous proj:=ia fun i =>
  ad.comp (h6.add
   (((hZ.comp (h7 i)).sub h6).div
    (h6.mul (l.max h6)) fun t=>by have :=le_max_right (d t) (1/4:ℝ);linarith))
 have c (t:aq k) (ht:1/4<=d t):proj t∈ar k:=by
  obtain⟨i,_,hi⟩:=j9 ⟨⟨0,hk⟩,g9 _⟩ (fun j:Fin k=>|(t j:ℝ)-1/2|)
  have hmx:max (d t) (1/4)=d t:=max_eq_left ht
  have E:0 < d t:=by linarith
  refine⟨i,?_⟩
  rcases eq_or_eq_neg_of_abs_eq hi.symm with hpos | hneg
  . right;change (ae (1/2+((t i:ℝ)-1/2)/(2*max (d t) (1/4))):ℝ)=1
    rw[hmx,hpos,show (1:ℝ)/2+d t/(2*d t)=1 by field_simp[ne_of_gt E];ring];norm_num
  . left;change (ae (1/2+((t i:ℝ)-1/2)/(2*max (d t) (1/4))):ℝ)=0
    rw[hmx,hneg,show (1:ℝ)/2+(-d t)/(2*d t)=0 by field_simp[ne_of_gt E];ring];norm_num
 let Gfun (t:aq k):X:=
  if ht:d t<=1/4 then e.invFun (GY (inner t))
  else H (ae (4*d t-1),g ⟨proj t,c t (le_of_not_ge ht)⟩)
 have v:Continuous Gfun:=by
  have F:IsClosed {t:aq k | d t<=1/4}:=isClosed_le l h6
  have I:IsClosed {t:aq k | 1/4<=d t}:=isClosed_le h6 l
  have B:{t:aq k | d t<=1/4}∪{t:aq k | 1/4<=d t}=univ:=by ext t;simp[le_total]
  rw[<- continuousOn_univ,<- B]
  have hc1:ContinuousOn Gfun {t | d t<=1/4}:=(e.invFun.continuous.comp (GY.continuous.comp q)).continuousOn.congr fun t ht=>dif_pos ht
  have hproj_on:ContinuousOn (fun t:{t:aq k | 1/4<=d t}=>(⟨proj t.val,c t.val t.property⟩:↥(ar k))) univ:=(n.comp hZ).subtype_mk _ |>.continuousOn
  have hc2:ContinuousOn Gfun {t | 1/4<=d t}:=by
   rw[continuousOn_iff_continuous_domRestrict]
   have D:Continuous (fun t:{t:aq k | 1/4<=d t} =>
    (ae (4*d t.val-1),g ⟨proj t.val,c t.val t.property⟩)):=
    (ad.comp ((h6.mul (l.comp hZ)).sub h6)).prodMk
     (g.continuous.comp ((n.comp hZ).subtype_mk _))
   refine (H.continuous.comp D).congr fun t=>?_;change _ =Gfun t.val;dsimp only[Gfun];split_ifs with hlt
   . have heq:d t.val=1/4:=iF hlt t.property
     have h0:ae (4*d t.val-1)=0:=aX (by linarith)
     change H (ae (4*d t.val-1),g ⟨proj t.val,c t.val t.property⟩)=e.invFun (GY (inner t.val))
     rw[h0];exact (H.apply_zero _).trans (by
      have s:inner t.val=proj t.val:=funext fun i=>ip (by
       change (ae (2*(t.val i:ℝ)-1/2):ℝ)=(ae (1/2+((t.val i:ℝ)-1/2)/(2*max (d t.val) (1/4))):ℝ);rw[heq,max_self];congr 1;ring)
      change e.invFun (e.toFun (g ⟨proj t.val,c t.val t.property⟩))=e.invFun (GY (inner t.val));rw[s,hGY ⟨proj t.val,c t.val t.property⟩];rfl)
   . rfl
  exact hc1.union_of_isClosed hc2 F I
 refine⟨⟨Gfun,v⟩,fun t=>?_⟩
 obtain⟨i,hi⟩:=t.property
 have r:d t.val=1/2:=iF
  (sup'_le _ _ fun j _ =>abs_le.mpr ⟨by linarith [(t.val j).2.1],by linarith [(t.val j).2.2]⟩)
  (jx (by rcases hi with h | h <;> [rw[h];rw[h]] <;> norm_num) (le_sup' (fun j:Fin k=>|(t.val j:ℝ)-1/2|) (g9 i)))
 have hnot:¬ d t.val<=1/4:=by linarith
 change Gfun t.val=g t;dsimp only[Gfun];rw[dif_neg hnot]
 have h1:ae (4*d t.val-1)=1:=a8 (by linarith)
 have A:proj t.val=t.val:=funext fun j=>ip (by
  change (ae (1/2+((t.val j:ℝ)-1/2)/(2*max (d t.val) (1/4))):ℝ)=(t.val j:ℝ)
  rw[r,max_eq_left (by norm_num:(1/4:ℝ)<=1/2)]
  rw[show 1/2+((t.val j:ℝ)-1/2)/(2*(1/2))=(t.val j:ℝ) by ring,i3 (t.val j).2.1 (t.val j).2.2])
 rw[h1];exact (H.map_one_left _).trans (ju g (ip A))
abbrev E4:=g6 (Fin 4)
lemma eu (M:Type) [g5 M] [T2Space M] [SecondCountableTopology M] [g8 E4 M] [IsManifold (𝓡 4) ∞ M] (p0:M) :
 ∃ f:E4->M,IsOpenEmbedding f∧f 0=p0∧ContMDiff (𝓡 4) (𝓡 4) ∞ f:=by
 let c:=chartAt E4 p0
 have hp:c p0∈c.target:=c.map_source (mem_chart_source E4 p0);obtain⟨r,hr,hsub⟩:=ke.mp c.open_target (c p0) hp
 let φ:E4->E4:=fun v=>c p0+(r/sqrt (1+‖v‖ ^ 2))•v
 let ψ:E4->E4:=fun y=>(1/sqrt (r^2 - ‖y-c p0‖ ^ 2))•(y-c p0)
 have d (v:E4):0 < 1+‖v‖ ^ 2:=by positivity
 have q (v:E4):φ v∈ball (c p0) r:=by
  rw[mem_ball,dist_eq_norm]
  have hsq:‖(r/sqrt (1+‖v‖ ^ 2))•v‖=r*‖v‖ / sqrt (1+‖v‖ ^ 2):=by rw[norm_smul,norm_of_nonneg (by positivity)];ring
  simpa[φ,hsq] using (div_lt_iff₀ (sqrt_pos.mpr (d v))).mpr <| by
   nlinarith [sq_sqrt (jw (d v)),iD v,sqrt_pos.mpr (d v),hr,iH (‖v‖ - sqrt (1+‖v‖ ^ 2))]
 have hφ_smooth:ContDiff ℝ ∞ φ:=by
  refine contDiff_const.add ((contDiff_const.div ?_ fun v=>jt (sqrt_pos.mpr (d v))).smul contDiff_id);exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v=>jt (d v)
 have hψ_cont:ContinuousOn ψ (ball (c p0) r):=by
  have n:∀ y∈ball (c p0) r,0 < r^2 - ‖y-c p0‖ ^ 2:=fun y hy=>by
   have:‖y-c p0‖ < r:=by simpa[mem_ball,dist_eq_norm] using hy
   nlinarith [iD (y-c p0)]
  refine ContinuousOn.smul (f:=fun y:E4=>1/sqrt (r^2 - ‖y-c p0‖ ^ 2)) ?_
   ((ic (X:=E4)).sub h6).continuousOn
  exact (continuousOn_const (c:=(1:ℝ))).div
   ((h6.sub ((ic (X:=E4) |>.sub h6).norm.pow 2)).sqrt.continuousOn)
   fun y hy=>jt (sqrt_pos.mpr (n y hy))
 have D (v:E4):ψ (φ v)=v:=by
  have l:φ v-c p0=(r/sqrt (1+‖v‖ ^ 2))•v:=by simp[φ]
  have hsq:r^2 - ‖φ v-c p0‖ ^ 2=r^2/(1+‖v‖ ^ 2):=by
   rw[l,norm_smul,norm_of_nonneg (by positivity),mul_pow,div_pow,sq_sqrt (jw (d v))]
   field_simp;ring
  have hrt:sqrt (r^2 - ‖φ v-c p0‖ ^ 2)=r/sqrt (1+‖v‖ ^ 2):=by rw[hsq,Real.sqrt_div (by positivity),sqrt_sq (le_of_lt hr)]
  simp only[ψ];rw[hrt,l,smul_smul]
  have h1:(1/(r/sqrt (1+‖v‖ ^ 2)))*(r/sqrt (1+‖v‖ ^ 2))=1:=one_div_mul_cancel (jt (div_pos hr (sqrt_pos.mpr (d v))));rw[h1,one_smul]
 have A (y:E4) (hy:y∈ball (c p0) r):φ (ψ y)=y:=by
  have n:0 < r^2 - ‖y-c p0‖ ^ 2:=by
   have hlt:‖y-c p0‖ < r:=by simpa[mem_ball,dist_eq_norm] using hy
   nlinarith [iD (y-c p0)]
  have h1:1+‖ψ y‖ ^ 2=r^2/(r^2 - ‖y-c p0‖ ^ 2):=by
   simp only[ψ,norm_smul,norm_of_nonneg (by positivity:(0:ℝ)<=1/sqrt (r^2 - ‖y-c p0‖ ^ 2)),mul_pow,div_pow,one_pow,sq_sqrt (jw n)]
   have hne:r^2 - ‖y-c p0‖ ^ 2 ≠ 0:=jt n;field_simp[hne];ring
  have hrt:r/sqrt (1+‖ψ y‖ ^ 2)=sqrt (r^2 - ‖y-c p0‖ ^ 2):=by
   rw[h1,Real.sqrt_div (by positivity),sqrt_sq (le_of_lt hr)]
   have:sqrt (r^2 - ‖y-c p0‖ ^ 2) ≠ 0:=jt (sqrt_pos.mpr n)
   field_simp[this]
  simp only[φ,hrt,ψ,smul_smul]
  have:sqrt (r^2 - ‖y-c p0‖ ^ 2)*(1/sqrt (r^2 - ‖y-c p0‖ ^ 2))=1:=by have :=jt (sqrt_pos.mpr n);field_simp[this]
  rw[this,one_smul,add_sub_cancel]
 let B:E4 ≃ₜ ↥(ball (c p0) r):=
  { toFun:=fun v=>⟨φ v,q v⟩
    invFun:=fun y=>ψ y.val
    left_inv:=D
    right_inv:=fun y=>ip (A y.val y.property)
    continuous_toFun:=hφ_smooth.continuous.subtype_mk q
    continuous_invFun:=hψ_cont.comp_continuous hZ (fun y=>y.property) }
 let f:E4->M:=fun v=>c.symm (φ v)
 refine⟨f,?_,?_,?_⟩
 . have h1:IsOpenEmbedding (fun y:↥(ball (c p0) r)=>c.symm y.val):=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
     ((c.continuousOn_symm.mono hsub).comp_continuous hZ fun y=>y.property)
     (fun a b hab=>ip (by
      have :=ju c hab;rw[c.right_inv (hsub a.property),c.right_inv (hsub b.property)] at this;exact this))
     (fun s hs=>by
      have:(fun y:↥(ball (c p0) r)=>c.symm y.val) '' s=c.symm '' (Subtype.val '' s):=by ext z;simp
      rw[this];exact c.isOpen_image_symm_of_subset_target (iP.isOpenMap_subtype_val s hs)
       (fun y ⟨z,_,hz⟩=>hz▸hsub z.property))
   exact h1.comp B.isOpenEmbedding
 . simp[f,φ,c.left_inv (mem_chart_source E4 p0)]
 . exact (contMDiffOn_chart_symm (I:=𝓡 4) (x:=p0)).comp_contMDiff
    hφ_smooth.contMDiff (fun v=>hsub (q v))
def cC (q:E4) (x:E4):E4:=
 if ‖x‖<=1 then
  let d:=x-q
  let t:=(- inner ℝ q d+sqrt (inner ℝ q d^2+‖d‖ ^ 2*(1 - ‖q‖ ^ 2))) / ‖d‖ ^ 2
  q+t•d
 else x
lemma e7 {q x:E4} (hq:‖q‖ < 1) (hx:x ≠ q):1<=‖cC q x‖:=by
 dsimp only[cC];split_ifs with h
 . let d:=x-q
   have hd:0 < ‖d‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
   have c:0<=inner ℝ q d^2+‖d‖ ^ 2*(1 - ‖q‖ ^ 2):=by
    have hq2:‖q‖ ^ 2 < 1:=by nlinarith [iD q]
    nlinarith [iH (inner ℝ q d)]
   let t:=(- inner ℝ q d+sqrt (inner ℝ q d^2+‖d‖ ^ 2*(1 - ‖q‖ ^ 2))) / ‖d‖ ^ 2
   have hsq:‖q+t•d‖ ^ 2=1:=by
    have h1:‖q+t•d‖ ^ 2=‖q‖ ^ 2+2*t*inner ℝ q d+t^2*‖d‖ ^ 2:=by rw[norm_add_sq_real,norm_smul,norm_eq_abs,mul_pow,sq_abs,inner_smul_right];ring
    rw[h1]
    have hne:‖d‖ ^ 2 ≠ 0:=jt hd
    have hrt:sqrt (inner ℝ q d^2+‖d‖ ^ 2*(1 - ‖q‖ ^ 2))^2 =
     inner ℝ q d^2+‖d‖ ^ 2*(1 - ‖q‖ ^ 2):=sq_sqrt c
    change ‖q‖ ^ 2+2*((-inner ℝ q d+sqrt _) / ‖d‖ ^ 2)*inner ℝ q d +
     ((-inner ℝ q d+sqrt _) / ‖d‖ ^ 2)^2*‖d‖ ^ 2=1
    have l:‖d‖ ^ 2*(‖q‖ ^ 2+2*((-inner ℝ q d+sqrt (inner ℝ q d^2+‖d‖ ^ 2*(1 - ‖q‖ ^ 2))) / ‖d‖ ^ 2)*inner ℝ q d +
     ((-inner ℝ q d+sqrt (inner ℝ q d^2+‖d‖ ^ 2*(1 - ‖q‖ ^ 2))) / ‖d‖ ^ 2)^2*‖d‖ ^ 2)=‖d‖ ^ 2*1:=by
     have n:‖d‖ ^ 2*(‖q‖ ^ 2+2*((-inner ℝ q d+sqrt (inner ℝ q d^2+‖d‖ ^ 2*(1 - ‖q‖ ^ 2))) / ‖d‖ ^ 2)*inner ℝ q d +
      ((-inner ℝ q d+sqrt (inner ℝ q d^2+‖d‖ ^ 2*(1 - ‖q‖ ^ 2))) / ‖d‖ ^ 2)^2*‖d‖ ^ 2) =
      ‖d‖ ^ 2*‖q‖ ^ 2-inner ℝ q d^2+sqrt (inner ℝ q d^2+‖d‖ ^ 2*(1 - ‖q‖ ^ 2))^2:=by
      have r:‖d‖ ≠ 0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx);field_simp[r];ring
     rw[n,hrt];ring
    exact mul_left_cancel₀ hne l
   nlinarith [iD (q+t•d)]
 . linarith
lemma b4 {q x:E4} (hq:‖q‖ < 1) (hx:1<=‖x‖):cC q x=x:=by
 dsimp only[cC];split_ifs with h
 . have l:‖x‖=1:=iF h hx
   let d:=x-q
   have hd:0 < ‖d‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr fun he=>by have:x=q:=i7.mp he;subst this;linarith)
   have c:‖d‖ ^ 2+2*inner ℝ q d+(‖q‖ ^ 2-1)=0:=by
    have h1:‖q+d‖ ^ 2=‖q‖ ^ 2+2*inner ℝ q d+‖d‖ ^ 2:=norm_add_sq_real q d
    have:q+d=x:=add_sub_cancel q x
    rw[this,l] at h1;linarith
   have hrt:sqrt (inner ℝ q d^2+‖d‖ ^ 2*(1 - ‖q‖ ^ 2))=‖d‖ ^ 2+inner ℝ q d:=by
    have hq2:‖q‖ ^ 2 < 1:=by nlinarith [iD q]
    have hnn:0<=‖d‖ ^ 2+inner ℝ q d:=by linarith [c,iH ‖d‖,show 1 - ‖q‖ ^ 2 > 0 by linarith]
    have hsq:inner ℝ q d^2+‖d‖ ^ 2*(1 - ‖q‖ ^ 2)=(‖d‖ ^ 2+inner ℝ q d)^2:=by linear_combination -‖d‖ ^ 2*c
    exact (Real.sqrt_eq_iff_eq_sq (by nlinarith [iH (inner ℝ q d)]) hnn).mpr hsq
   have ht:(- inner ℝ q d+sqrt (inner ℝ q d^2+‖d‖ ^ 2*(1 - ‖q‖ ^ 2))) / ‖d‖ ^ 2=1:=by rw[hrt];have hne:‖d‖ ^ 2 ≠ 0:=jt hd;rw[show -inner ℝ q d+(‖d‖ ^ 2+inner ℝ q d)=‖d‖ ^ 2 by ring];exact div_self hne
   rw[ht,one_smul];exact add_sub_cancel q x
 . rfl
lemma dE {q:E4} (hq:‖q‖ < 1):ContinuousOn (cC q) ({q}ᶜ):=by
 let g:E4->E4:=fun x =>
  let d:=x-q
  let t:=(- inner ℝ q d+sqrt (inner ℝ q d^2+‖d‖ ^ 2*(1 - ‖q‖ ^ 2))) / ‖d‖ ^ 2
  q+t•d
 have B:ContinuousOn g ({q}ᶜ):=by
  have s:Continuous (fun x:E4=>x-q):=ic.sub h6
  have n:Continuous (fun x:E4=>inner ℝ q (x-q)):=h6.inner s
  have r:Continuous (fun x:E4=>‖x-q‖ ^ 2):=s.norm.pow 2
  have htc:ContinuousOn (fun x:E4 =>
   (- inner ℝ q (x-q)+sqrt (inner ℝ q (x-q)^2+‖x-q‖ ^ 2*(1 - ‖q‖ ^ 2))) / ‖x-q‖ ^ 2) ({q}ᶜ):=
   ((n.neg.add ((n.pow 2).add (r.mul h6)).sqrt).continuousOn).div
    r.continuousOn fun x hx=>jt (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)))
  exact continuousOn_const.add (htc.smul s.continuousOn)
 have c:IsClosed (closedBall (0:E4) 1):=isClosed_closedBall
 have l:IsClosed ((ball (0:E4) 1)ᶜ):=iP.isClosed_compl
 have v:({q}ᶜ:Set E4)⊆closedBall 0 1∪(ball 0 1)ᶜ:=fun x _ =>by
  by_cases hx:‖x‖<=1
  . exact jH (by simpa[mem_closedBall,io] using hx)
  . exact jI (by simpa[mem_ball,io] using not_lt.mpr (le_of_not_ge hx))
 rw[continuousOn_iff_continuous_domRestrict]
 have A:({y:↥({q}ᶜ:Set E4) | y.val∈closedBall (0:E4) 1}∪{y | y.val∈(ball (0:E4) 1)ᶜ})=univ:=by
  ext y;simp only[mem_union,mem_ofPred_eq,mem_univ,iff_true]
  exact v y.property
 rw[<- continuousOn_univ,<- A]
 have hc1:ContinuousOn (fun y:↥({q}ᶜ:Set E4)=>cC q y.val) {y | y.val∈closedBall (0:E4) 1}:=
  (B.comp_continuous hZ (fun y=>y.property)).continuousOn.congr fun y hy=>by simp[cC,show ‖y.val‖<=1 by simpa[mem_closedBall,dist_zero_right] using hy,g]
 have hc2:ContinuousOn (fun y:↥({q}ᶜ:Set E4)=>cC q y.val) {y | y.val∈(ball (0:E4) 1)ᶜ}:=
  hZ.continuousOn.congr fun y hy =>
   b4 hq (by simpa[mem_ball,io] using hy)
 exact hc1.union_of_isClosed hc2 (c.preimage hZ) (l.preimage hZ)
def bj {M:Type} [g5 M] (f:E4->M) (q:E4) (y:M):M:=
 by classical exact if y∈f '' closedBall (0:E4) 1 then f (cC q (Function.invFun f y)) else y
def dk {M:Type} [g5 M] [T2Space M] (f:E4->M) (hf:IsOpenEmbedding f) (q:E4) (hq:‖q‖ < 1) :
 C(↥(({f q}:Set M)ᶜ),↥((f '' ball (0:E4) 1)ᶜ)):=by
 classical
 let W:Set M:=(f '' ball (0:E4) 1)ᶜ
 let B:Set M:=f '' closedBall (0:E4) 1
 have c:IsClosed B:=(iW (0:E4) 1).image hf.continuous |>.isClosed
 have d:IsClosed W:=(hf.isOpenMap _ iP).isClosed_compl
 have l:∀ y:↥(({f q}:Set M)ᶜ),bj f q y.val∈W:=by
  intro y;classical dsimp only[bj];split_ifs with hy
  . obtain⟨x,_,hfx⟩:=hy
    have hne:x ≠ q:=fun he=>y.property (by simp[<- hfx,he])
    rw[<- hfx,leftInverse_invFun hf.injective x]
    rintro⟨z,hz,hfz⟩
    have v:=hf.injective hfz
    have hge:=e7 hq hne;rw[<- v] at hge
    have:‖z‖ < 1:=by simpa[mem_ball,io] using hz
    linarith
  . intro hmem;exact hy (image_mono ij hmem)
 have n:Continuous (fun y:↥(({f q}:Set M)ᶜ)=>bj f q y.val):=by
  classical
  have r:ContinuousOn (Function.invFun f) (range f):=hf.toIsInducing.continuousOn_iff.mpr (ic.continuousOn.congr fun x hx =>kd (show ∃ a,f a=x from hx))
  have hcB:ContinuousOn (fun y:↥(({f q}:Set M)ᶜ)=>bj f q y.val) {y | y.val∈B}:=by
   have hcomp:ContinuousOn (fun y:↥(({f q}:Set M)ᶜ)=>f (cC q (Function.invFun f y.val))) {y | y.val∈B}:=by
    refine hf.continuous.comp_continuousOn ((dE hq).comp ?_ ?_)
    . exact (r.mono (image_subset_range f _)).comp hZ.continuousOn fun y hy=>hy
    . intro y hy he;obtain⟨x,_,hfx⟩:=hy
      change Function.invFun f y.val=q at he;rw[<- hfx,leftInverse_invFun hf.injective] at he
      exact y.property (by simp[<- hfx,he])
   exact hcomp.congr fun y hy=>by dsimp only[bj];exact if_pos hy
  have A:ContinuousOn (fun y:↥(({f q}:Set M)ᶜ)=>bj f q y.val) {y | y.val∈W}:=by
   refine hZ.continuousOn.congr fun y hy=>?_;dsimp only[bj];split_ifs with hB
   . obtain⟨x,_,hfx⟩:=hB;rw[<- hfx,leftInverse_invFun hf.injective]
     have hge:1<=‖x‖:=by
      by_contra hlt;push Not at hlt
      exact hy ⟨x,by simpa[mem_ball,io] using hlt,hfx⟩
     rw[b4 hq hge]
   . rfl
  have s:({y:↥(({f q}:Set M)ᶜ) | y.val∈B}∪{y | y.val∈W})=univ:=by
   ext y;simp only[mem_union,mem_ofPred_eq,mem_univ,iff_true]
   by_cases h:y.val∈W
   . exact jI h
   . exact jH (image_mono ij (not_not.mp h))
  rw[<- continuousOn_univ,<- s];exact hcB.union_of_isClosed A (c.preimage hZ) (d.preimage hZ)
 exact⟨fun y=>⟨bj f q y.val,l y⟩,n.subtype_mk l⟩
lemma c6 {M:Type} [g5 M] [T2Space M] (f:E4->M) (hf:IsOpenEmbedding f) (q:E4) (hq:‖q‖ < 1) (w:M) (hw:w∈(f '' ball (0:E4) 1)ᶜ) (hne:w ≠ f q) : (dk f hf q hq ⟨w,hne⟩).val=w:=by
 classical
 change bj f q w=w;dsimp only[bj];split_ifs with hB
 . obtain⟨x,_,hfx⟩:=hB;rw[<- hfx,leftInverse_invFun hf.injective]
   have hge:1<=‖x‖:=by
    by_contra hlt;push Not at hlt
    exact hw ⟨x,by simpa[mem_ball,io] using hlt,hfx⟩
   rw[b4 hq hge]
 . rfl
def ed {M:Type} [g5 M] [T2Space M] (f:E4->M) (hf:IsOpenEmbedding f) :
 ↥(({f 0}:Set M)ᶜ) ≃ₕ ↥((f '' ball (0:E4) 1)ᶜ):=by
 classical
 let W:Set M:=(f '' ball (0:E4) 1)ᶜ
 let P:Set M:=({f 0}:Set M)ᶜ
 have hsub:W⊆P:=fun y hy he=>hy ⟨0,by simp,he.symm⟩
 let toF:C(↥P,↥W):=dk f hf 0 (by norm_num)
 let invF:C(↥W,↥P):=⟨fun w=>⟨w.val,hsub w.property⟩,hZ.subtype_mk _⟩
 refine⟨toF,invF,?_,?_⟩
 ·
  have v:IsClosed (f '' closedBall (0:E4) 1):=(iW (0:E4) 1).image hf.continuous |>.isClosed
  have A:IsClosed W:=(hf.isOpenMap _ iP).isClosed_compl
  let Hfun:unitInterval×↥P->M:=fun p =>
   if p.2.val∈f '' closedBall (0:E4) 1 then
    let x:=Function.invFun f p.2.val
    f ((p.1:ℝ)•x+(1-(p.1:ℝ))•cC 0 x)
   else p.2.val
  have q (p:unitInterval×↥P):Hfun p∈P:=by
   dsimp only[Hfun];split_ifs with hy
   . obtain⟨x,_,hfx⟩:=hy
     have hx0:x ≠ 0:=fun he=>p.2.property (by simp[<- hfx,he])
     rw[<- hfx,leftInverse_invFun hf.injective];intro he
     have r:(p.1:ℝ)•x+(1-(p.1:ℝ))•cC 0 x=0:=hf.injective (by simpa[<- hfx] using he)
     have B:cC 0 x=(if ‖x‖<=1 then (‖x‖⁻¹:ℝ) else 1)•x:=by
      dsimp only[cC];split_ifs with h
      . simp only[inner_zero_left,neg_zero,zero_add,norm_zero,zero_pow two_ne_zero,sub_zero,mul_one,sqrt_sq (iD x)]
        congr 1;field_simp[ne_of_gt (norm_pos_iff.mpr hx0)]
      . simp
     rw[B,smul_smul,<- add_smul] at r
     have n:0 < (p.1:ℝ)+(1-(p.1:ℝ))*(if ‖x‖<=1 then ‖x‖⁻¹ else 1):=by
      split_ifs with h
      . have hinv:1<=‖x‖⁻¹:=(one_le_inv₀ (norm_pos_iff.mpr hx0)).mpr h
        nlinarith [p.1.2.1,p.1.2.2]
      . linarith
     exact (smul_ne_zero (jt n) hx0) r
   . exact p.2.property
  have s:Continuous Hfun:=by
   have l:ContinuousOn (Function.invFun f) (range f):=hf.toIsInducing.continuousOn_iff.mpr (ic.continuousOn.congr fun x hx =>kd (show ∃ a,f a=x from hx))
   have h1:ContinuousOn Hfun {p | p.2.val∈f '' closedBall (0:E4) 1}:=by
    let c:unitInterval×↥P->E4:=fun p=>Function.invFun f p.2.val
    have hxc:ContinuousOn c {p | p.2.val∈f '' closedBall (0:E4) 1}:=(l.mono (image_subset_range f _)).comp (hZ.comp h9).continuousOn fun p hp=>hp
    have E:ContinuousOn (fun p:unitInterval×↥P=>cC 0 (c p)) {p | p.2.val∈f '' closedBall (0:E4) 1}:=
     (dE (by norm_num)).comp hxc fun p hp he=>by
      obtain⟨x,_,hfx⟩:=hp
      change Function.invFun f p.2.val=0 at he;rw[<- hfx,leftInverse_invFun hf.injective] at he
      exact p.2.property (by simp[<- hfx,he])
    have d:ContinuousOn (fun p:unitInterval×↥P=>f ((p.1:ℝ)•c p+(1-(p.1:ℝ))•cC 0 (c p)))
     {p | p.2.val∈f '' closedBall (0:E4) 1}:=
     hf.continuous.comp_continuousOn
      (((hZ.comp h8).continuousOn.smul hxc).add
       ((h6.sub (hZ.comp h8)).continuousOn.smul E))
    exact d.congr fun p hp=>by dsimp only[Hfun,c];exact if_pos hp
   have h2:ContinuousOn Hfun {p | p.2.val∈W}:=
    (hZ.comp h9).continuousOn.congr fun p hp=>by
     dsimp only[Hfun];split_ifs with hB
     . obtain⟨x,_,hfx⟩:=hB;rw[<- hfx,leftInverse_invFun hf.injective]
       have hge:1<=‖x‖:=by by_contra hlt;push Not at hlt;exact hp ⟨x,by simpa[mem_ball,io] using hlt,hfx⟩
       rw[b4 (by norm_num) hge,<- add_smul];simp[hfx]
     . rfl
   have D:({p:unitInterval×↥P | p.2.val∈f '' closedBall (0:E4) 1}∪{p | p.2.val∈W})=univ:=by
    ext p;simp only[mem_union,mem_ofPred_eq,mem_univ,iff_true]
    by_cases h:p.2.val∈W
    . exact jI h
    . exact jH (image_mono ij (not_not.mp h))
   rw[<- continuousOn_univ,<- D];exact h1.union_of_isClosed h2 (v.preimage (hZ.comp h9))
    (A.preimage (hZ.comp h9))
  exact⟨⟨⟨fun p=>⟨Hfun p,q p⟩,s.subtype_mk q⟩,
   fun y=>ip (by
    change Hfun (0,y)=(invF (toF y)).val;dsimp only[Hfun,Set.Icc.coe_zero];split_ifs with hB
    . obtain⟨x,hx,hfx⟩:=hB;change f ((0:ℝ)•Function.invFun f y.val+(1-0)•cC 0 (Function.invFun f y.val))=bj f 0 y.val;rw[zero_smul,sub_zero,one_smul,zero_add];dsimp only[bj];rw[if_pos ⟨x,hx,hfx⟩]
    . change y.val=bj f 0 y.val;dsimp only[bj];rw[if_neg hB]),
   fun y=>ip (by
    change Hfun (1,y)=y.val;dsimp only[Hfun,Set.Icc.coe_one];split_ifs with hB
    . obtain⟨x,_,hfx⟩:=hB;rw[sub_self,zero_smul,one_smul,add_zero,<- hfx,leftInverse_invFun hf.injective]
    . rfl)⟩⟩
 . have:toF.comp invF=ContinuousMap.id ↥W:=it fun w =>
    ip (c6 f hf 0 (by norm_num) w.val w.property (hsub w.property))
   rw[this]
theorem ev (M:Type) [g5 M] [T2Space M] [SecondCountableTopology M] [g8 E4 M] [IsManifold (𝓡 4) ∞ M] [CompactSpace M] [Nonempty M] :
 ∃(N:ℕ) (ι:C(M,g6 (Fin N))) (U:Set (g6 (Fin N)))
  (r:C(↥U,M)),IsOpen U∧∃ hmem:∀ x:M,ι x∈U,∀ x:M,r ⟨ι x,hmem x⟩=x:=by
 classical
 have O (x:M) :
  ∃(r:ℝ),0 < r∧closedBall (chartAt E4 x x) (2*r)⊆(chartAt E4 x).target:=by
  have hp:=(chartAt E4 x).map_source (mem_chart_source E4 x);obtain⟨δ,hδ,hsub⟩:=ke.mp (chartAt E4 x).open_target _ hp
  refine⟨δ / 3,by linarith,fun y hy=>hsub ?_⟩
  rw[mem_ball];rw[mem_closedBall] at hy;linarith
 choose rChart c d using O
 let Vcov (x:M):Set M:=(chartAt E4 x).symm '' ball (chartAt E4 x x) (rChart x/2)
 have Y (x:M):IsOpen (Vcov x):=
  (chartAt E4 x).isOpen_image_symm_of_subset_target (iP (x:=chartAt E4 x x) (ε:=rChart x/2))
   (Subset.trans (ij.trans (closedBall_subset_closedBall (by linarith [c x]))) (d x))
 have aV:(univ:Set M)⊆⋃ x:M,Vcov x:=fun x _ =>iK.mpr
  ⟨x,chartAt E4 x x,by simp[c x],(chartAt E4 x).left_inv (mem_chart_source E4 x)⟩
 obtain⟨S,gl⟩:=iX.elim_finite_subcover Vcov Y aV
 let m:=S.card
 let xs:Fin m->M:=fun i=>(S.equivFin.symm i).val
 let ch (i:Fin m):=chartAt E4 (xs i)
 let rad (i:Fin m):=rChart (xs i)
 let B (i:Fin m):ContDiffBump (ch i (xs i)):=
  ⟨rad i,2*rad i,c (xs i),by linarith [c (xs i)]⟩
 let ρ (i:Fin m) (y:M):ℝ:=if y∈(ch i).source then B i (ch i y) else 0
 let ψ (i:Fin m) (y:M):E4:=if y∈(ch i).source then ρ i y•ch i y else 0
 have hsmooth_ρ (i:Fin m):ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (ρ i):=by
  have eV:IsClosed ((ch i).symm '' closedBall (ch i (xs i)) (2*rad i)):=
   ((iW _ _).image_of_continuousOn
    ((ch i).continuousOn_symm.mono (d (xs i)))).isClosed
  intro y
  by_cases hy:y∈(ch i).source
  . have h1:ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (fun z=>B i (ch i z)) y:=
     ((B i).contDiff.contMDiff.contMDiffAt).comp y
      ((contMDiffOn_chart (I:=𝓡 4) (x:=xs i)).contMDiffAt ((ch i).open_source.mem_nhds hy))
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem ((ch i).open_source.mem_nhds hy) fun z hz=>by simp[ρ,hz])
  . have gq:y∉(ch i).symm '' closedBall (ch i (xs i)) (2*rad i):=by rintro⟨u,hu,rfl⟩;exact hy ((ch i).map_target (d (xs i) hu))
    have h0:ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (fun _:M=>(0:ℝ)) y:=contMDiffAt_const
    refine h0.congr_of_eventuallyEq (Filter.eventually_of_mem (eV.isOpen_compl.mem_nhds gq) fun z hz=>?_);dsimp only[ρ];split_ifs with hzs
    . by_contra hne
      have l:ch i z∈Function.support (B i):=hne;rw[(B i).support_eq] at l;exact hz ⟨ch i z,ij l,(ch i).left_inv hzs⟩
    . rfl
 have hsmooth_ψ (i:Fin m):ContMDiff (𝓡 4) 𝓘(ℝ,E4) ∞ (ψ i):=by
  have eV:IsClosed ((ch i).symm '' closedBall (ch i (xs i)) (2*rad i)):=
   ((iW _ _).image_of_continuousOn
    ((ch i).continuousOn_symm.mono (d (xs i)))).isClosed
  intro y
  by_cases hy:y∈(ch i).source
  . have h1:ContMDiffAt (𝓡 4) 𝓘(ℝ,E4) ∞ (fun z=>ρ i z•ch i z) y:=
     (hsmooth_ρ i y).smul ((contMDiffOn_chart (I:=𝓡 4)).contMDiffAt ((ch i).open_source.mem_nhds hy))
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem ((ch i).open_source.mem_nhds hy) fun z hz=>by simp[ψ,hz])
  . have gq:y∉(ch i).symm '' closedBall (ch i (xs i)) (2*rad i):=by rintro⟨u,hu,rfl⟩;exact hy ((ch i).map_target (d (xs i) hu))
    have h0:ContMDiffAt (𝓡 4) 𝓘(ℝ,E4) ∞ (fun _:M=>(0:E4)) y:=contMDiffAt_const
    refine h0.congr_of_eventuallyEq (Filter.eventually_of_mem (eV.isOpen_compl.mem_nhds gq) fun z hz=>?_);dsimp only[ψ,ρ];split_ifs with hzs
    . have gb:B i (ch i z)=0:=by
       by_contra hne
       have l:ch i z∈Function.support (B i):=hne;rw[(B i).support_eq] at l;exact hz ⟨ch i z,ij l,(ch i).left_inv hzs⟩
      simp[gb]
    . rfl
 let N:=m*5
 let H:=g6 (Fin N)
 let eqv:Fin m×Fin 5 ≃ Fin N:=finProdFinEquiv
 let ιFun (y:M):H:=WithLp.toLp 2 fun k =>
  let p:=eqv.symm k
  match p.2 with
  | ⟨0,_⟩=>(ψ p.1 y) 0
  | ⟨1,_⟩=>(ψ p.1 y) 1
  | ⟨2,_⟩=>(ψ p.1 y) 2
  | ⟨3,_⟩=>(ψ p.1 y) 3
  | ⟨4,_⟩=>ρ p.1 y
 have hι_smooth:ContMDiff (𝓡 4) 𝓘(ℝ,H) ∞ ιFun:=by
  let e:(Fin N->ℝ) ≃L[ℝ] H:=(EuclideanSpace.equiv (Fin N) ℝ).symm
  have dV (k:Fin N):ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (fun y:M=>(e.symm (ιFun y)) k):=by
   change ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (fun y:M=>ιFun y k);dsimp only[ιFun]
   generalize eqv.symm k=p
   rcases p with ⟨p1,p2⟩;fin_cases p2
   . exact (EuclideanSpace.proj (0:Fin 4)).contDiff.contMDiff.comp (hsmooth_ψ p1)
   . exact (EuclideanSpace.proj (1:Fin 4)).contDiff.contMDiff.comp (hsmooth_ψ p1)
   . exact (EuclideanSpace.proj (2:Fin 4)).contDiff.contMDiff.comp (hsmooth_ψ p1)
   . exact (EuclideanSpace.proj (3:Fin 4)).contDiff.contMDiff.comp (hsmooth_ψ p1)
   . exact hsmooth_ρ p1
  exact e.contDiff.contMDiff.comp (contMDiff_pi_space.mpr dV)
 let proj (i:Fin m) (v:H):E4:=WithLp.toLp 2 fun j=>v (eqv (i,⟨j.val,by omega⟩))
 have Z (i:Fin m) (v:H):‖proj i v‖<=‖v‖:=by
  have hsq:‖proj i v‖ ^ 2<=‖v‖ ^ 2:=by
   rw[norm_sq_eq,norm_sq_eq]
   let f:Fin 4 ↪ Fin N:=⟨fun j=>eqv (i,⟨j.val,by omega⟩),fun a b h=>by have :=eqv.injective h;exact iA (by simpa[Prod.mk.injEq,Fin.ext_iff] using this)⟩
   calc ∑ j:Fin 4,‖(proj i v) j‖ ^ 2
       = ∑ k∈Finset.univ.map f,‖v k‖ ^ 2:=by rw[Finset.sum_map];congr 1
     _ <=∑ k:Fin N,‖v k‖ ^ 2:=Finset.sum_le_univ_sum_of_nonneg fun k=>iH _
  nlinarith [iD (proj i v),iD v]
 have hproj_ι_eq (i:Fin m) (y:M):proj i (ιFun y)=ψ i y:=by ext j;fin_cases j <;> simp[proj,ιFun]
 have hρ_one (i:Fin m) (u:E4) (hu:u∈closedBall (ch i (xs i)) (rad i)) :
  ρ i ((ch i).symm u)=1:=by
  have ht:u∈(ch i).target:=d (xs i) (closedBall_subset_closedBall (by linarith [c (xs i)]) hu)
  simp only[ρ,(ch i).map_target ht,↓reduceIte,(ch i).right_inv ht];exact (B i).one_of_mem_closedBall hu
 have q (i:Fin m) (u:E4) (hu:u∈closedBall (ch i (xs i)) (rad i)) :
  proj i (ιFun ((ch i).symm u))=u:=by
  have ht:u∈(ch i).target:=d (xs i) (closedBall_subset_closedBall (by linarith [c (xs i)]) hu)
  rw[hproj_ι_eq];simp[ψ,(ch i).map_target ht,(ch i).right_inv ht,hρ_one i u hu]
 have a1 (y:M):∃ i:Fin m,y∈(ch i).symm '' ball (ch i (xs i)) (rad i/2):=by
  obtain⟨x,hxS,hy⟩:=iL.mp (gl (iJ y))
  refine⟨S.equivFin ⟨x,hxS⟩,?_⟩
  simpa[ch,xs,rad,Vcov] using hy
 have hι_inj:Injective ιFun:=by
  intro x y hxy;obtain⟨i,u,hu,hux⟩:=a1 x
  have c1:u∈closedBall (ch i (xs i)) (rad i):=
   ij.trans (closedBall_subset_closedBall (by linarith [c (xs i)])) hu
  have hρx:ρ i x=1:=hux▸hρ_one i u c1
  have hρy:ρ i y=1:=by
   have :=ju (fun v:H=>v (eqv (i,4))) hxy
   simpa[ιFun,hρx] using this.symm
  have gx:y∈(ch i).source:=by by_contra hns;simp[ρ,hns] at hρy
  have hxs:x∈(ch i).source:=by rw[<- hux];exact (ch i).map_target (d (xs i) (closedBall_subset_closedBall (by linarith [c (xs i)]) c1))
  have hψeq:ψ i x=ψ i y:=by rw[<- hproj_ι_eq,<- hproj_ι_eq,hxy]
  simp only[ψ,hxs,gx,hρx,hρy,one_smul,↓reduceIte] at hψeq;rw[<- (ch i).left_inv hxs,<- (ch i).left_inv gx,hψeq]
 have fR (i:Fin m) :
  ∃ K:ℝ,0<=K∧∀(y:H) (u1 u2:E4),
   u1∈ball (ch i (xs i)) (rad i)->u2∈ball (ch i (xs i)) (rad i) ->
   (∀ u∈ball (ch i (xs i)) (rad i),‖y - ιFun ((ch i).symm u1)‖<=‖y - ιFun ((ch i).symm u)‖) ->
   ‖y - ιFun ((ch i).symm u2)‖<=‖y - ιFun ((ch i).symm u1)‖ ->
   ‖y - ιFun ((ch i).symm u1)‖ < 1/(2*K+1) ->
   u1=u2:=by
  let g:E4->H:=fun u=>ιFun ((ch i).symm u)
  have gy:ContDiffOn ℝ ∞ g (ball (ch i (xs i)) (2*rad i)):=
   (hι_smooth.comp_contMDiffOn (contMDiffOn_chart_symm (I:=𝓡 4) (x:=xs i))).contDiffOn.mono
    (ij.trans (d (xs i)))
  have fS:ContDiffOn ℝ 1 (fderiv ℝ g) (ball (ch i (xs i)) (2*rad i)):=by
   have:ContDiffOn ℝ (1+1:WithTop ℕ∞) g (ball (ch i (xs i)) (2*rad i)):=gy.of_le (WithTop.coe_le_coe.mpr le_top)
   exact (this.fderiv_of_isOpen iP (by norm_num)).mono Subset.rfl
  have D:closedBall (ch i (xs i)) (rad i)⊆ball (ch i (xs i)) (2*rad i):=
   ik (by linarith [c (xs i)])
  have a2:ContinuousOn (fun z=>‖fderiv ℝ (fderiv ℝ g) z‖) (closedBall (ch i (xs i)) (rad i)):=((fS.continuousOn_fderiv_of_isOpen iP le_rfl).mono D).norm
  obtain⟨z0,_,hz0⟩:=(iW (ch i (xs i)) (rad i)).exists_isMaxOn
   ⟨ch i (xs i),iO (jw (c (xs i)))⟩ a2
  refine⟨‖fderiv ℝ (fderiv ℝ g) z0‖,iD (fderiv ℝ (fderiv ℝ g) z0),?_⟩;intro y u1 u2 hu1 hu2 hmin hle aU
  by_contra hne
  let h:E4:=u2-u1
  have E:0 < ‖h‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have A (t:ℝ) (ht0:0<=t) (ht1:t<=1):u1+t•h∈ball (ch i (xs i)) (rad i):=by
   have:u1+t•h=(1-t)•u1+t•u2:=by dsimp[h];module
   rw[this];exact (convex_ball _ _) hu1 hu2 (by linarith) ht0 (by ring)
  have P (t:ℝ) (ht0:0<=t) (ht1:t<=1):HasFDerivAt g (fderiv ℝ g (u1+t•h)) (u1+t•h):=
   ((gy.differentiableOn (by norm_num)).differentiableAt
    (iP.mem_nhds (D (ij (A t ht0 ht1))))).hasFDerivAt
  have f0:inner ℝ (y-g u1) (fderiv ℝ g u1 h)=0:=by
   let φ:ℝ->ℝ:=fun t=>‖y-g (u1+t•h)‖ ^ 2
   have gu:IsLocalMin φ 0:=by
    obtain⟨δ,hδ,hδsub⟩:=ke.mp iP u1 hu1
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (div_pos hδ E)) fun t ht=>?_
    have dX:u1+t•h∈ball (ch i (xs i)) (rad i):=hδsub <| by
     rw[mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_abs];rw[mem_ball,dist_zero_right,norm_eq_abs] at ht
     calc |t| *‖h‖ < (δ / ‖h‖)*‖h‖:=mul_lt_mul_of_pos_right ht E
       _ =δ:=div_mul_cancel₀ _ (jt E)
    have h1:‖y-g u1‖<=‖y-g (u1+t•h)‖:=hmin _ dX;show ‖y-g (u1+(0:ℝ)•h)‖ ^ 2<=‖y-g (u1+t•h)‖ ^ 2;rw[zero_smul,add_zero];exact pow_le_pow_left₀ (iD (y-g u1)) h1 2
   have eL:HasDerivAt φ (- 2*inner ℝ (y-g u1) (fderiv ℝ g u1 h)) 0:=by
    have bU:HasDerivAt (fun t:ℝ=>u1+t•h) h 0:=by simpa using (hasDerivAt_id (0:ℝ)).smul_const h |>.const_add u1
    have hg':HasDerivAt (fun t:ℝ=>y-g (u1+t•h)) (- fderiv ℝ g u1 h) 0:=by simpa using ((P 0 le_rfl zero_le_one).comp_hasDerivAt 0 bU).const_sub y
    have hns:HasDerivAt (fun t:ℝ=>‖y-g (u1+t•h)‖ ^ 2)
     (2*inner ℝ (y-g u1) (- fderiv ℝ g u1 h)) 0:=by
     have f1:=hg'.inner ℝ hg'
     have gm:(fun t:ℝ=>inner ℝ (y-g (u1+t•h)) (y-g (u1+t•h)))=fun t=>‖y-g (u1+t•h)‖ ^ 2:=funext fun t=>real_inner_self_eq_norm_sq _
     rw[gm] at f1
     exact f1.congr_deriv (by
      have hc:inner ℝ (-fderiv ℝ g u1 h) (y-g (u1+(0:ℝ)•h))=inner ℝ (y-g u1) (-fderiv ℝ g u1 h):=by rw[zero_smul,add_zero,real_inner_comm]
      have gv:y-g (u1+(0:ℝ)•h)=y-g u1:=by simp
      rw[hc,gv];ring)
    simpa[φ,inner_neg_right] using hns
   linarith [gu.hasDerivAt_eq_zero eL]
  have gr (t:ℝ) (ht0:0<=t) (ht1:t<=1) :
   ‖fderiv ℝ g (u1+t•h)-fderiv ℝ g u1‖<=‖fderiv ℝ (fderiv ℝ g) z0‖*‖h‖:=by
   have h1:=(iY (ch i (xs i)) (rad i)).norm_image_sub_le_of_norm_fderiv_le
    (f:=fderiv ℝ g)
    (fun z hz=>(fS.differentiableOn (by norm_num)).differentiableAt (iP.mem_nhds (D hz)))
    (fun z hz=>hz0 hz)
    (ij hu1)
    (ij (A t ht0 ht1))
   have gn:‖(u1+t•h)-u1‖<=‖h‖:=by
    rw[add_sub_cancel_left,norm_smul,norm_of_nonneg ht0];nlinarith [iD h]
   exact jx h1 (mul_le_mul_of_nonneg_left gn (iD (fderiv ℝ (fderiv ℝ g) z0)))
  let ψ:ℝ->ℝ:=fun t=>inner ℝ (y-g u1) (g (u1+t•h))
  let K:=‖fderiv ℝ (fderiv ℝ g) z0‖
  have hψ_bound:ψ 1 - ψ 0<=K*‖y-g u1‖*‖h‖ ^ 2:=by
   have hψ_deriv (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
    HasDerivAt ψ (inner ℝ (y-g u1) (fderiv ℝ g (u1+t•h) h)) t:=by
    have bU:HasDerivAt (fun s:ℝ=>u1+s•h) h t:=by simpa using (hasDerivAt_id t).smul_const h |>.const_add u1
    exact ((hasDerivAt_const t (y-g u1)).inner ℝ ((P t ht.1 ht.2).comp_hasDerivAt t bU)).congr_deriv (by
     rw[inner_zero_left,add_zero])
   have gs:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=ψ) (f':=fun t=>inner ℝ (y-g u1) (fderiv ℝ g (u1+t•h) h))
    (fun t ht=>(hψ_deriv t ht).hasDerivWithinAt)
    (C:=K*‖y-g u1‖*‖h‖ ^ 2)
    (fun t ht=>by
     rw[norm_eq_abs,<- sub_zero (inner ℝ (y-g u1) _),<- f0,<- inner_sub_right]
     have:fderiv ℝ g (u1+t•h) h-fderiv ℝ g u1 h=(fderiv ℝ g (u1+t•h)-fderiv ℝ g u1) h:=rfl
     rw[this]
     calc |inner ℝ (y-g u1) ((fderiv ℝ g (u1+t•h)-fderiv ℝ g u1) h)|
         <= ‖y-g u1‖*‖(fderiv ℝ g (u1+t•h)-fderiv ℝ g u1) h‖:=abs_real_inner_le_norm _ _
       _ <=‖y-g u1‖*(‖fderiv ℝ g (u1+t•h)-fderiv ℝ g u1‖*‖h‖):=mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (iD _)
       _ <=‖y-g u1‖*((K*‖h‖)*‖h‖):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (gr t ht.1 ht.2) (iD _)) (iD _)
       _ =K*‖y-g u1‖*‖h‖ ^ 2:=by ring)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
   have:|ψ 1 - ψ 0|<=K*‖y-g u1‖*‖h‖ ^ 2:=by simpa[kq] using gs
   exact le_of_abs_le this
  have hlow:‖h‖<=‖g u2-g u1‖:=by
   have hp:proj i (g u2-g u1)=u2-u1:=by
    dsimp only[g]
    have h1:proj i (ιFun ((ch i).symm u2))=u2:=q i u2 (ij hu2)
    have h2:proj i (ιFun ((ch i).symm u1))=u1:=q i u1 (ij hu1)
    ext j;change (ιFun ((ch i).symm u2) - ιFun ((ch i).symm u1)) (eqv (i,⟨j.val,by omega⟩))=u2 j-u1 j
    have e1:=ju (fun v:E4=>v j) h1
    have e2:=ju (fun v:E4=>v j) h2
    change (ιFun ((ch i).symm u2)) (eqv (i,⟨j.val,by omega⟩))=u2 j at e1
    change (ιFun ((ch i).symm u1)) (eqv (i,⟨j.val,by omega⟩))=u1 j at e2
    change (ιFun ((ch i).symm u2)) (eqv (i,⟨j.val,by omega⟩))-(ιFun ((ch i).symm u1)) (eqv (i,⟨j.val,by omega⟩))=u2 j-u1 j
    exact congrArg₂ (· - ·) e1 e2
   simpa[hp,h] using Z i (g u2-g u1)
  have hquad:‖g u2-g u1‖ ^ 2<=2*(ψ 1 - ψ 0):=by
   have hsub:y-g u2=(y-g u1)-(g u2-g u1):=by abel
   have hsq:‖y-g u2‖ ^ 2<=‖y-g u1‖ ^ 2:=by
    have h1:‖y-g u2‖<=‖y-g u1‖:=hle;exact pow_le_pow_left₀ (iD (y-g u2)) h1 2
   rw[hsub,norm_sub_sq_real] at hsq
   have hψeq:ψ 1 - ψ 0=inner ℝ (y-g u1) (g u2-g u1):=by dsimp only[ψ];simp[h,inner_sub_right]
   linarith
  have hlt1:2*K*‖y-g u1‖ < 1:=by
   have cp:0 < 2*K+1:=by positivity
   have :=(lt_div_iff₀ cp).mp aU;nlinarith [iD (y-g u1)]
  nlinarith [pow_le_pow_left₀ (iD h) hlow 2,sq_pos_of_pos E]
 choose K hK_nn hK_uniq using fR
 let Kmax:ℝ:=Finset.univ.fold max 0 K
 have F:0<=Kmax:=by
  have:∀(s:Finset (Fin m)),0<=s.fold max 0 K:=fun s=>by
   induction s using kb with
   | empty=>simp
   | insert a s ha ih=>rw[Finset.fold_insert ha];exact jx ih (le_max_right _ _)
  exact this Finset.univ
 have bV (i:Fin m):K i<=Kmax:=by
  have:∀(s:Finset (Fin m)),i∈s->K i<=s.fold max 0 K:=by
   intro s;induction s using kb with
   | empty=>simp
   | insert a s ha ih =>
    intro hi;rw[Finset.fold_insert ha];rcases Finset.mem_insert.mp hi with rfl | hs
    . exact le_max_left _ _
    . exact jx (ih hs) (le_max_right _ _)
  exact this Finset.univ (g9 i)
 let Bad:Set (M×M):={p | ¬ ∃ i:Fin m,
  p.1∈(ch i).symm '' ball (ch i (xs i)) (rad i/2) ∧
  p.2∈(ch i).symm '' ball (ch i (xs i)) (rad i)}
 have R:IsClosed Bad:=by
  have:Bad=(⋃ i:Fin m,((ch i).symm '' ball (ch i (xs i)) (rad i/2)) ×ˢ
   ((ch i).symm '' ball (ch i (xs i)) (rad i)))ᶜ:=by
   ext p;simp[Bad]
  rw[this];refine (isOpen_iUnion fun i=>IsOpen.prod ?_ ?_).isClosed_compl
  . exact (ch i).isOpen_image_symm_of_subset_target iP
     (ij.trans ((closedBall_subset_closedBall (by linarith [c (xs i)])).trans (d (xs i))))
  . exact (ch i).isOpen_image_symm_of_subset_target iP
     (ij.trans ((closedBall_subset_closedBall (by linarith [c (xs i)])).trans (d (xs i))))
 have hη:∃ η:ℝ,0 < η∧∀ p∈Bad,η<=‖ιFun p.1 - ιFun p.2‖:=by
  by_cases hne:Bad.Nonempty
  . obtain⟨p0,hp0,hmin⟩:=(iX.of_isClosed_subset R (subset_univ _)).exists_isMinOn
     hne ((hι_smooth.continuous.comp h8).sub (hι_smooth.continuous.comp h9)).norm.continuousOn
    have cp:0 < ‖ιFun p0.1 - ιFun p0.2‖:=by
     refine norm_pos_iff.mpr (sub_ne_zero.mpr fun he=>?_)
     have h12:p0.1=p0.2:=hι_inj he;obtain⟨i,hi⟩:=a1 p0.1
     exact hp0 ⟨i,hi,h12▸image_mono (ball_subset_ball (by linarith [c (xs i)])) hi⟩
    exact⟨‖ιFun p0.1 - ιFun p0.2‖,cp,fun p hp=>hmin hp⟩
  . rw[not_nonempty_iff_eq_empty] at hne
    exact⟨1,zero_lt_one,fun p hp=>by simp[hne] at hp⟩
 obtain⟨η,hη_pos,hη_le⟩:=hη
 let ε:ℝ:=min (1/(2*Kmax+1)) (η / 2)
 have hε_pos:0 < ε:=lt_min (one_div_pos.mpr (by linarith [F])) (by linarith)
 let U:Set H:={y | ∃ x:M,‖y - ιFun x‖ < ε}
 have cq:IsOpen U:=by
  have:U=⋃ x:M,ball (ιFun x) ε:=by ext y;rw[mem_iUnion];exact exists_congr fun x=>by rw[mem_ball,dist_eq_norm]
  rw[this];exact isOpen_iUnion fun _ =>iP
 have b1 (x:M):ιFun x∈U:=⟨x,by simpa using hε_pos⟩
 have b2 (y:↥U):∃! x:M,∀ z:M,‖y.val - ιFun x‖<=‖y.val - ιFun z‖:=by
  obtain⟨x1,_,hx1⟩:=iX.exists_isMinOn Set.univ_nonempty
   (h6.sub hι_smooth.continuous).norm.continuousOn
  refine⟨x1,fun z=>hx1 (iJ z),fun x2 hx2=>?_⟩
  obtain⟨x0,hx0⟩:=y.property
  have h1:‖y.val - ιFun x1‖ < ε:=jz (hx1 (iJ x0)) hx0
  have h2:‖y.val - ιFun x2‖<=‖y.val - ιFun x1‖:=hx2 x1
  have hdist:‖ιFun x1 - ιFun x2‖ < η:=by
   have :=norm_sub_le (ιFun x1-y.val) (ιFun x2-y.val)
   have gw:ιFun x1 - ιFun x2=(ιFun x1-y.val)-(ιFun x2-y.val):=by abel
   rw[gw] at *
   have:‖ιFun x1-y.val‖=‖y.val - ιFun x1‖:=norm_sub_rev _ _
   have:‖ιFun x2-y.val‖=‖y.val - ιFun x2‖:=norm_sub_rev _ _
   have:ε<=η / 2:=min_le_right _ _
   linarith
  have f2:∃ i:Fin m,
   x1∈(ch i).symm '' ball (ch i (xs i)) (rad i/2) ∧
   x2∈(ch i).symm '' ball (ch i (xs i)) (rad i):=by
   by_contra hbad
   linarith [hη_le (x1,x2) hbad]
  obtain⟨i,⟨u1,hu1,rfl⟩,⟨u2,hu2,rfl⟩⟩:=f2
  have hu1':u1∈ball (ch i (xs i)) (rad i):=ball_subset_ball (by linarith [c (xs i)]) hu1
  have aU:‖y.val - ιFun ((ch i).symm u1)‖ < 1/(2*K i+1):=by
   have:ε<=1/(2*Kmax+1):=min_le_left _ _
   have:1/(2*Kmax+1)<=1/(2*K i+1):=
    one_div_le_one_div_of_le (by linarith [hK_nn i]) (by linarith [bV i])
   linarith
  have go:u1=u2:=hK_uniq i y.val u1 u2 hu1' hu2
   (fun u hu=>hx1 (iJ _)) h2 aU
  rw[go]
 let rFun (y:↥U):M:=(b2 y).choose
 have eR (y:↥U) (z:M):‖y.val - ιFun (rFun y)‖<=‖y.val - ιFun z‖:=(b2 y).choose_spec.1 z
 have dU (y:↥U) (x:M) (hx:∀ z:M,‖y.val - ιFun x‖<=‖y.val - ιFun z‖):rFun y=x:=((b2 y).choose_spec.2 x hx).symm
 have eU (x:M):rFun ⟨ιFun x,b1 x⟩=x:=
  dU _ x fun z=>by simp
 have cU:Continuous rFun:=by
  rw[continuous_iff_continuousAt];intro y
  by_contra hnc
  rw[ContinuousAt,Filter.tendsto_def] at hnc
  push Not at hnc
  obtain⟨W,hW_nhds,hnot_mem⟩:=hnc;obtain⟨V,hVW,hV_open,hyV⟩:=mem_nhds_iff.mp hW_nhds
  have T:IsCompact Vᶜ:=hV_open.isClosed_compl.isCompact
  have cV:∀ n:ℕ,∃ y':↥U,dist y' y < 1/(n+1:ℝ)∧rFun y'∈Vᶜ:=by
   intro n
   have e0:Metric.ball y (1/(n+1:ℝ))∈𝓝 y:=Metric.ball_mem_nhds y (by positivity)
   have gp:¬ Metric.ball y (1/(n+1:ℝ))⊆rFun⁻¹' V:=fun hsub =>hnot_mem (kl e0 (hsub.trans (preimage_mono hVW)))
   obtain⟨y',hy'b,hy'v⟩:=Set.not_subset.mp gp
   exact⟨y',by simpa[mem_ball] using hy'b,hy'v⟩
  choose seq hseq_dist hseq_vc using cV
  obtain⟨x',hx'_vc,φ,hφ_mono,hφ_lim⟩:=T.tendsto_subseq hseq_vc
  have X:Filter.Tendsto (fun n=>(seq (φ n)).val) Filter.atTop (𝓝 y.val):=by
   refine Metric.tendsto_atTop.mpr fun δ hδ=>?_;obtain⟨N0,hN0⟩:=exists_nat_gt (1 / δ)
   refine⟨N0,fun n hn=>?_⟩
   have h1:=hseq_dist (φ n)
   have h2:N0<=φ n:=jx hn (hφ_mono.id_le n)
   have h3:(1:ℝ)/((φ n:ℝ)+1) < δ:=by
    have cp:(0:ℝ) < (φ n:ℝ)+1:=by positivity
    rw[div_lt_iff₀ cp]
    have:1 / δ < (φ n:ℝ)+1:=jy hN0 (by exact_mod_cast jx h2 (Nat.le_succ _))
    exact (div_lt_iff₀ hδ).mp this |>.trans_eq (i9 _ _) |> fun h=>by linarith
   exact lt_trans h1 h3
  have c0:∀ z:M,‖y.val - ιFun x'‖<=‖y.val - ιFun z‖:=fun z =>
   le_of_tendsto_of_tendsto
    ((X.sub (hι_smooth.continuous.tendsto x' |>.comp hφ_lim)).norm)
    ((X.sub tendsto_const_nhds).norm)
    (Filter.Eventually.of_forall fun n=>eR (seq (φ n)) z)
  have:x'=rFun y:=(dU y x' c0).symm
  rw[this] at hx'_vc;exact hx'_vc hyV
 exact⟨N,⟨ιFun,hι_smooth.continuous⟩,U,⟨rFun,cU⟩,cq,b1,eU⟩
def bv {k:ℕ} (S:Finset (Fin k)) (u:aq k):ℝ:=
 if h:S.Nonempty then S.inf' h (fun i=>(u i:ℝ)) else 1
def bw {k:ℕ} (S:Finset (Fin k)) (u:aq k):ℝ:=
 if h:Sᶜ.Nonempty then Sᶜ.sup' h (fun j=>(u j:ℝ)) else 0
def bk {k:ℕ} (S:Finset (Fin k)) (u:aq k):ℝ:=max 0 (bv S u-bw S u)
lemma e8 {k:ℕ} (S:Finset (Fin k)):Continuous (bk S):=by
 have c:Continuous (bv S):=by
  unfold bv;split_ifs with h
  . exact Continuous.finset_inf'_apply h fun i _ =>hZ.comp (h7 i)
  . exact h6
 have d:Continuous (bw S):=by
  unfold bw;split_ifs with h
  . exact Continuous.finset_sup'_apply h fun j _ =>hZ.comp (h7 j)
  . exact h6
 exact h6.max (c.sub d)
lemma dO {k:ℕ} (S:Finset (Fin k)) (u:aq k):0<=bk S u:=le_max_left _ _
lemma cY {k:ℕ} {S:Finset (Fin k)} {u:aq k} {i:Fin k} (hi:i∈S) (h0:(u i:ℝ)=0):bk S u=0:=by
 have hlo:bv S u<=0:=by
  unfold bv;rw[dif_pos ⟨i,hi⟩]
  exact jx (inf'_le _ hi) (le_of_eq h0)
 have hhi:0<=bw S u:=by
  unfold bw;split_ifs with h
  . obtain⟨j,hj⟩:=h;exact jx (u j).2.1 (le_sup' (fun j=>(u j:ℝ)) hj)
  . exact le_rfl
 exact max_eq_left (by linarith)
lemma c7 {k:ℕ} {S:Finset (Fin k)} {u:aq k} {i:Fin k} (hi:i∉S) (h1:(u i:ℝ)=1):bk S u=0:=by
 have hhi:1<=bw S u:=by
  unfold bw;rw[dif_pos ⟨i,Finset.mem_compl.mpr hi⟩]
  exact jx (le_of_eq h1.symm) (le_sup' (fun j=>(u j:ℝ)) (Finset.mem_compl.mpr hi))
 have hlo:bv S u<=1:=by
  unfold bv;split_ifs with h
  . obtain⟨j,hj⟩:=h;exact jx (inf'_le _ hj) (u j).2.2
  . exact le_rfl
 exact max_eq_left (by linarith)
lemma dP {k:ℕ} (u:aq k) :
 ∃(P:Fin (k+1)->Finset (Fin k)),
  (∀ S:Finset (Fin k),bk S u ≠ 0->∃ r,S=P r) ∧
  (∑ S:Finset (Fin k),bk S u=1):=by
 let prm:Equiv.Perm (Fin k):=Tuple.sort (fun i=>-(u i:ℝ))
 have c:∀ a b:Fin k,a<=b->(u (prm b):ℝ)<=(u (prm a):ℝ):=fun a b hab=>by
  have :=Tuple.monotone_sort (fun i=>-(u i:ℝ)) hab
  dsimp only[Function.comp] at this;linarith
 let P (r:Fin (k+1)):Finset (Fin k):=Finset.univ.filter (fun i=>(prm.symm i).val < r.val)
 have B:Injective P:=fun r1 r2 he=>by
  by_contra hne
  wlog hlt:r1.val < r2.val generalizing r1 r2
  . exact this r2 r1 he.symm (Ne.symm hne) (by omega)
  let a:Fin k:=⟨r1.val,by omega⟩
  have K:prm a∈P r2:=by simp[P,a,hlt]
  rw[<- he] at K;simp[P,a] at K
 have A:∀ S:Finset (Fin k),(∀ r,S ≠ P r)->bk S u=0:=by
  intro S hS
  by_contra hpos
  have hdiff:0 < bv S u-bw S u:=by
   unfold bk at hpos
   by_contra hle;push Not at hle;exact hpos (max_eq_left hle)
  have s:∀ a b:Fin k,a < b->prm a∉S->prm b∈S->False:=fun a b hab ha hb=>by
   have hlo:bv S u<=(u (prm b):ℝ):=by unfold bv;rw[dif_pos ⟨prm b,hb⟩];exact inf'_le _ hb
   have hhi:(u (prm a):ℝ)<=bw S u:=by unfold bw;rw[dif_pos ⟨prm a,Finset.mem_compl.mpr ha⟩];exact le_sup' (fun j=>(u j:ℝ)) (Finset.mem_compl.mpr ha)
   linarith [c a b (jw hab)]
  let r:Fin (k+1):=⟨S.card,Nat.lt_succ_of_le (by simpa using card_le_univ S)⟩
  apply hS r
  have l:∀ i∈S,(prm.symm i).val < r.val:=by
   intro i hi
   by_contra hge;push Not at hge
   let T:Finset (Fin k):=Finset.univ.filter (fun j=>(prm.symm j).val<=(prm.symm i).val)
   have hTS:T⊆S:=by
    intro j hj
    by_contra hnj
    have hlt:prm.symm j < prm.symm i:=by
     have hle:(prm.symm j).val<=(prm.symm i).val:=(kj.mp hj).2
     have hne:prm.symm j ≠ prm.symm i:=fun he=>hnj (by rw[prm.symm.injective he];exact hi)
     exact lt_of_le_of_ne (le_def.mpr hle) hne
    exact s (prm.symm j) (prm.symm i) hlt (by simpa using hnj) (by simpa using hi)
   have hTcard:T.card=(prm.symm i).val+1:=by
    have D:T=(Finset.univ.image (fun b:Fin ((prm.symm i).val+1)=>prm ⟨b.val,by have :=(prm.symm i).isLt;omega⟩)):=by
     ext j;simp only[T,mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
     exact⟨fun h=>⟨⟨(prm.symm j).val,by omega⟩,by simp⟩,fun ⟨b,h⟩=>h▸by simp;omega⟩
    rw[D,Finset.card_image_of_injective _ (fun a b h=>Fin.ext (by have :=prm.injective h;simpa[Fin.ext_iff] using this))];simp
   have :=Finset.card_le_card hTS;dsimp only[r] at hge;omega
  exact Finset.eq_of_subset_of_card_le (fun j hj=>by simp[P,l j hj]) (by
   have E:(P r).card=r.val:=by
    have D:P r=(Finset.univ.filter (fun a:Fin k=>a.val < r.val)).image prm:=by
     ext j;simp only[P,mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
     exact⟨fun h=>⟨prm.symm j,h,prm.apply_symm_apply j⟩,fun ⟨a,ha,h⟩=>h▸by simpa using ha⟩
    rw[D,Finset.card_image_of_injective _ prm.injective]
    have hle:(Finset.univ.filter (fun a:Fin k=>a.val < r.val)).card=r.val:=by
     have :=r.isLt
     have H:Finset.univ.filter (fun a:Fin k=>a.val < r.val) =
      Finset.univ.image (fun b:Fin r.val=>(⟨b.val,by omega⟩:Fin k)):=by
      ext a;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      exact⟨fun h=>⟨⟨a.val,h⟩,rfl⟩,fun ⟨b,h⟩=>h▸b.isLt⟩
     rw[H,Finset.card_image_of_injective _ (fun a b h=>Fin.ext (by simpa[Fin.ext_iff] using h))]
     simp
    exact hle
   rw[E])
 let val (r:ℕ):ℝ:=
  if hr0:r=0 then 1
  else if v:r<=k then (u (prm ⟨r-1,by omega⟩):ℝ)
  else 0
 have d:∀ r≤ k,val (r+1)<=val r:=fun r hr=>by
  by_cases hr0:r=0
  . subst hr0;dsimp only[val]
    by_cases h1k:1<=k
    . simp[h1k,(u (prm ⟨0,by omega⟩)).2.2]
    . simp[h1k]
  . by_cases hlt:r+1<=k
    . simp only[val,hr0,Nat.succ_ne_zero,hlt,show r<=k by omega,↓reduceDIte,Nat.add_sub_cancel]
      exact c ⟨r-1,by omega⟩ ⟨r,by omega⟩ (le_def.mpr (by dsimp;omega))
    . have v:r=k:=by omega
      simp only[val,v,show k ≠ 0 by omega,Nat.succ_ne_zero,show ¬ k+1<=k by omega,le_rfl,↓reduceDIte]
      exact (u (prm ⟨k-1,by omega⟩)).2.1
 have q (r:Fin (k+1)):bk (P r) u=val r.val-val (r.val+1):=by
  have hlo:bv (P r) u=val r.val:=by
   unfold bv
   by_cases hr0:r.val=0
   . have F:¬(P r).Nonempty:=fun ⟨i,hi⟩=>by simp[P,hr0] at hi
     rw[dif_neg F];simp[val,hr0]
   . have hne:(P r).Nonempty:=⟨prm ⟨r.val-1,by omega⟩,by simp only[P,mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply];omega⟩
     rw[dif_pos hne]
     have v:r.val<=k:=Nat.le_of_lt_succ r.isLt;simp only[val,hr0,v,↓reduceDIte];refine iF ?_ ?_
     . exact inf'_le _ (by simp only[P,mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply];omega)
     . refine le_inf' _ _ fun i hi=>?_
       have hlt:(prm.symm i).val < r.val:=(kj.mp hi).2
       simpa using c (prm.symm i) ⟨r.val-1,by omega⟩ (le_def.mpr (by dsimp;omega))
  have hhi:bw (P r) u=val (r.val+1):=by
   unfold bw
   by_cases v:r.val=k
   . have F:¬(P r)ᶜ.Nonempty:=fun ⟨i,hi⟩=>by have :=(prm.symm i).isLt;simp[P,v] at hi
     rw[dif_neg F];simp[val,v]
   . have I:r.val < k:=lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt) v
     have hne:(P r)ᶜ.Nonempty:=⟨prm ⟨r.val,I⟩,by simp[P]⟩
     rw[dif_pos hne]
     simp only[val,Nat.succ_ne_zero,show r.val+1<=k by omega,↓reduceDIte,Nat.add_sub_cancel]
     refine iF ?_ ?_
     . refine sup'_le _ _ fun i hi=>?_
       have hge:r.val<=(prm.symm i).val:=by simp[P] at hi;omega
       simpa using c ⟨r.val,I⟩ (prm.symm i) (le_def.mpr (by dsimp;omega))
     . exact le_sup' (fun j=>(u j:ℝ)) (by simp[P])
  unfold bk;rw[hlo,hhi,max_eq_right (sub_nonneg.mpr (d r.val (Nat.le_of_lt_succ r.isLt)))]
 refine⟨P,fun S hS=>by by_contra hno;push Not at hno;exact hS (A S hno),?_⟩
 rw[<- sum_subset (Finset.subset_univ (Finset.univ.image P))]
 . rw[sum_image (fun a _ b _ h=>B h)]
   simp_rw[q]
   rw[Fin.sum_univ_eq_sum_range (fun i=>val i-val (i+1)) (k+1)]
   have L:∀ n:ℕ,∑ i∈Finset.range n,(val i-val (i+1))=val 0-val n:=by
    intro n;induction n with
    | zero=>simp
    | succ n ih=>rw[sum_range_succ,ih];ring
   rw[L (k+1)];simp[val]
 . intro S _ hS;exact A S fun r hr=>hS (ix.mpr ⟨r,g9 r,hr.symm⟩)
def bc {k:ℕ} {E:Type*} [AddCommGroup E] [Module ℝ E] (g:Finset (Fin k)->E) (u:aq k):E:=∑ S:Finset (Fin k),bk S u•g S
lemma eh {k:ℕ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g:Finset (Fin k)->E):Continuous (bc g):=continuous_finsetSum _ fun S _ =>(e8 S).smul h6
lemma dv {k:ℕ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g:Finset (Fin k)->E) (u:aq k) :
 ∃(prm:Equiv.Perm (Fin k)),
  bc g u∈affineSpan ℝ (hX (fun r:Fin (k+1) =>
   g (Finset.univ.filter fun i=>(prm.symm i).val < r.val))):=by
 let prm:Equiv.Perm (Fin k):=Tuple.sort (fun i=>-(u i:ℝ))
 have v:∀ a b:Fin k,a<=b->(u (prm b):ℝ)<=(u (prm a):ℝ):=fun a b hab=>by
  have :=Tuple.monotone_sort (fun i=>-(u i:ℝ)) hab
  dsimp only[Function.comp] at this;linarith
 let P (r:Fin (k+1)):Finset (Fin k):=Finset.univ.filter (fun i=>(prm.symm i).val < r.val)
 obtain⟨P',hsupp,hsum1⟩:=dP u
 refine⟨prm,?_⟩
 let A:=affineSpan ℝ (hX (fun r:Fin (k+1)=>g (P r)))
 have n (S:Finset (Fin k)) (hS:bk S u ≠ 0):g S∈A:=by
  have hdiff:0 < bv S u-bw S u:=by unfold bk at hS;by_contra hle;push Not at hle;exact hS (max_eq_left hle)
  let r:Fin (k+1):=⟨S.card,Nat.lt_succ_of_le (by simpa using card_le_univ S)⟩
  have H:S=P r:=by
   have hsub:S⊆P r:=fun i hi=>by
    simp only[P,mem_filter,Finset.mem_univ,true_and]
    by_contra hge;push Not at hge
    let T:=Finset.univ.filter (fun j=>(prm.symm j).val<=(prm.symm i).val)
    have hTS:T⊆S:=fun j hj=>by
     by_contra hnj
     have hlt:prm.symm j < prm.symm i:=lt_of_le_of_ne (le_def.mpr (kj.mp hj).2)
      (fun h=>hnj (by rw[prm.symm.injective h];exact hi))
     have hlo:bv S u<=(u i:ℝ):=by unfold bv;rw[dif_pos ⟨i,hi⟩];exact inf'_le _ hi
     have hhi:(u j:ℝ)<=bw S u:=by unfold bw;rw[dif_pos ⟨j,Finset.mem_compl.mpr hnj⟩];exact le_sup' (fun l=>(u l:ℝ)) (Finset.mem_compl.mpr hnj)
     have hle:=v (prm.symm j) (prm.symm i) (jw hlt);simp only[apply_symm_apply] at hle;linarith
    have hTcard:T.card=(prm.symm i).val+1:=by
     have q:T=(Finset.Iic (prm.symm i)).image prm:=by
      ext j;simp only[T,mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_Iic,Fin.le_iff_val_le_val]
      exact⟨fun h=>⟨prm.symm j,h,prm.apply_symm_apply j⟩,fun ⟨a,ha,h⟩=>h▸by simpa using ha⟩
     rw[q,Finset.card_image_of_injective _ prm.injective,Fin.card_Iic]
    have :=Finset.card_le_card hTS;dsimp only[r] at hge;omega
   exact Finset.eq_of_subset_of_card_le hsub (by
    have s:(P r).card=r.val:=by
     have q:P r=(Finset.univ.image (fun b:Fin r.val=>prm ⟨b.val,by have :=r.isLt;omega⟩)):=by
      ext j;simp only[P,mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      exact⟨fun h=>⟨⟨(prm.symm j).val,h⟩,by simp⟩,fun ⟨b,h⟩=>h▸by simp[b.isLt]⟩
     rw[q,Finset.card_image_of_injective _ (fun a b h=>Fin.ext (by have :=prm.injective h;simpa[Fin.ext_iff] using this))];simp
    rw[s])
  rw[H];exact subset_affineSpan ℝ _ ⟨r,rfl⟩
 let w:Finset (Fin k)->ℝ:=fun S=>bk S u
 have hpos_card:(Finset.univ.filter (fun S=>w S ≠ 0)).card>=0:=zero_le _
 have B:(Finset.univ.filter (fun S=>w S ≠ 0)).centerMass w g∈A:=by
  rw[Finset.centerMass]
  have h1:∑ S∈Finset.univ.filter (fun S=>w S ≠ 0),w S=1:=by rw[Finset.sum_filter_of_ne (fun _ _ h=>h)];exact hsum1
  rw[h1,inv_one,one_smul]
  have F:g ∅∈A:=by
   have:P ⟨0,Nat.zero_lt_succ k⟩=∅:=by ext i;simp[P]
   rw[<- this];exact subset_affineSpan ℝ _ ⟨⟨0,Nat.zero_lt_succ k⟩,rfl⟩
  have c:∑ S∈Finset.univ.filter (fun S=>w S ≠ 0),w S•(g S-g ∅)∈A.direction:=
   Submodule.sum_mem _ fun S hS=>Submodule.smul_mem _ _ <| by
    have D:g S∈A:=n S (kj.mp hS).2
    simpa[vsub_eq_sub] using AffineSubspace.vsub_mem_direction D F
  have d:∑ S∈Finset.univ.filter (fun S=>w S ≠ 0),w S•g S =
   (∑ S∈Finset.univ.filter (fun S=>w S ≠ 0),w S•(g S-g ∅))+g ∅:=by
   simp_rw[smul_sub,sum_sub_distrib,<- Finset.sum_smul,h1,one_smul,sub_add_cancel]
  rw[d]
  simpa[vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction c F
 have heq:(Finset.univ.filter (fun S=>w S ≠ 0)).centerMass w g=bc g u:=by
  rw[Finset.centerMass]
  have h1:∑ S∈Finset.univ.filter (fun S=>w S ≠ 0),w S=1:=by rw[Finset.sum_filter_of_ne (fun _ _ h=>h)];exact hsum1
  rw[h1,inv_one,one_smul]
  unfold bc
  rw[Finset.sum_filter_of_ne (fun S _ h=>by intro hz;simp[w,hz] at h)]
 rw[<- heq];exact B
lemma c8 {k d:ℕ} (hkd:k < d) {ι:Type*} (s:Finset ι) (pts:ι->Fin (k+1)->g6 (Fin d)) :
 MeasureTheory.volume (⋃ i∈s,(affineSpan ℝ (hX (pts i)):Set (g6 (Fin d))))=0:=by
 refine MeasureTheory.measure_biUnion_null_iff s.countable_toSet |>.mpr fun i _ =>?_
 refine MeasureTheory.Measure.addHaar_affineSubspace _ _ fun htop=>?_
 have l:Module.finrank ℝ (affineSpan ℝ (hX (pts i))).direction<=k:=by
  rw[direction_affineSpan]
  let p0:=pts i 0
  have hsub:vectorSpan ℝ (hX (pts i))<=Submodule.span ℝ (hX (fun j:Fin k=>pts i j.succ-p0)):=by
   rw[vectorSpan_def,span_le];rintro _ ⟨a,⟨ja,rfl⟩,b,⟨jb,rfl⟩,rfl⟩
   have c (j:Fin (k+1)):pts i j-p0∈Submodule.span ℝ (hX (fun r:Fin k=>pts i r.succ-p0)):=by
    refine Fin.cases ?_ (fun r=>Submodule.subset_span ⟨r,rfl⟩) j;change p0-p0∈_;rw[sub_self];exact Submodule.zero_mem _
   have:pts i ja-pts i jb=(pts i ja-p0)-(pts i jb-p0):=by abel
   change pts i ja-pts i jb∈_;rw[this];exact Submodule.sub_mem _ (c ja) (c jb)
  exact jx (Submodule.finrank_mono hsub) (jx (finrank_range_le_card _) (by simp))
 rw[htop,AffineSubspace.direction_top,finrank_top,finrank_euclideanSpace_fin] at l;omega
lemma bT {k d:ℕ} (hkd:k < d) {ι:Type*} (s:Finset ι) (pts:ι->Fin (k+1)->g6 (Fin d)) (c:g6 (Fin d)) {r:ℝ} (hr:0 < r) :
 ∃ q∈ball c r,∀ i∈s,q∉affineSpan ℝ (hX (pts i)):=by
 have l:=c8 hkd s pts
 have n:0 < MeasureTheory.volume (ball c r):=Metric.measure_ball_pos _ c hr
 have v:¬ ball c r⊆⋃ i∈s,(affineSpan ℝ (hX (pts i)):Set (g6 (Fin d))):=by
  intro hsub
  have :=MeasureTheory.measure_mono_null hsub l;rw[this] at n;exact lt_irrefl 0 n
 obtain⟨q,hqb,hqn⟩:=Set.not_subset.mp v
 refine⟨q,hqb,fun i hi hmem=>hqn (jP hi hmem)⟩
lemma eP {k:ℕ} {E:Type*} [AddCommGroup E] [Module ℝ E] (g:(Fin k->ℕ)->E) (q1 q2:Fin k->ℕ) (u1 u2:aq k) (c:∀ i:Fin k, (q1 i=q2 i∧u1 i=u2 i) ∨ (q2 i=q1 i+1∧(u1 i:ℝ)=1∧(u2 i:ℝ)=0) ∨ (q1 i=q2 i+1∧(u2 i:ℝ)=1∧(u1 i:ℝ)=0)) :
 bc (fun S=>g (fun i=>q1 i+if i∈S then 1 else 0)) u1 =
 bc (fun S=>g (fun i=>q2 i+if i∈S then 1 else 0)) u2:=by
 let F:Finset (Fin k):=Finset.univ.filter (fun i=>q1 i=q2 i)
 let A:Finset (Fin k):=Finset.univ.filter (fun i=>q2 i=q1 i+1)
 let B:Finset (Fin k):=Finset.univ.filter (fun i=>q1 i=q2 i+1)
 let φ₁ (T:Finset (Fin k)):Finset (Fin k):=(T∩F)∪A
 let φ₂ (T:Finset (Fin k)):Finset (Fin k):=(T∩F)∪B
 have v (T:Finset (Fin k)) :
  (fun i=>q1 i+if i∈φ₁ T then 1 else 0)=(fun i=>q2 i+if i∈φ₂ T then 1 else 0):=by
  funext i;rcases c i with ⟨heq,_⟩ | ⟨h12,_,_⟩ | ⟨h21,_,_⟩
  . have d:i∈F:=by simp[F,heq]
    have q:i∉A:=by simp[A];omega
    have r:i∉B:=by simp[B];omega
    simp[φ₁,φ₂,d,q,r,heq]
  . have d:i∉F:=by simp[F];omega
    have q:i∈A:=by simp[A,h12]
    have r:i∉B:=by simp[B];omega
    simp[φ₁,φ₂,d,q,r,h12]
  . have d:i∉F:=by simp[F];omega
    have q:i∉A:=by simp[A];omega
    have r:i∈B:=by simp[B,h21]
    simp[φ₁,φ₂,d,q,r,h21]
 have D (T:Finset (Fin k)) (hTF:T⊆F):bk (φ₁ T) u1=bk (φ₂ T) u2:=by
  have hlo:bv (φ₁ T) u1=bv (φ₂ T) u2:=by
   have h1:bv (φ₁ T) u1=if h:T.Nonempty then T.inf' h (fun i=>(u1 i:ℝ)) else 1:=by
    unfold bv
    by_cases hT:T.Nonempty
    . rw[dif_pos hT,dif_pos (hT.mono (fun i hi=>Finset.mem_union_left A (Finset.mem_inter.mpr ⟨hi,hTF hi⟩)))]
      refine iF ?_ ?_
      . exact le_inf' _ _ fun i hi=>inf'_le _ (Finset.mem_union_left A (iw.mpr ⟨hi,hTF hi⟩))
      . refine le_inf' _ _ fun i hi=>?_;rcases iv.mp hi with hiT | q
        . exact inf'_le _ (iw.mp hiT).1
        . have:q2 i=q1 i+1:=(kj.mp q).2
          rcases c i with ⟨heq,_⟩ | ⟨_,h1,_⟩ | ⟨h21,_,_⟩
          . omega
          . rw[h1];obtain⟨j,hj⟩:=hT;exact jx (inf'_le _ hj) (u1 j).2.2
          . omega
    . rw[dif_neg hT]
      split_ifs with hne
      . refine iF ?_ ?_
        . obtain⟨j,hj⟩:=hne;exact jx (inf'_le _ hj) (u1 j).2.2
        . refine le_inf' _ _ fun i hi=>?_;rcases iv.mp hi with hiT | q
          . exact (hT ⟨i,(iw.mp hiT).1⟩).elim
          . have:q2 i=q1 i+1:=(kj.mp q).2
            rcases c i with ⟨heq,_⟩ | ⟨_,h1,_⟩ | ⟨h21,_,_⟩
            . omega
            . rw[h1]
            . omega
      . rfl
   have h2:bv (φ₂ T) u2=if h:T.Nonempty then T.inf' h (fun i=>(u2 i:ℝ)) else 1:=by
    unfold bv
    by_cases hT:T.Nonempty
    . rw[dif_pos hT,dif_pos (hT.mono (fun i hi=>Finset.mem_union_left B (Finset.mem_inter.mpr ⟨hi,hTF hi⟩)))]
      refine iF ?_ ?_
      . exact le_inf' _ _ fun i hi=>inf'_le _ (Finset.mem_union_left B (iw.mpr ⟨hi,hTF hi⟩))
      . refine le_inf' _ _ fun i hi=>?_;rcases iv.mp hi with hiT | r
        . exact inf'_le _ (iw.mp hiT).1
        . have:q1 i=q2 i+1:=(kj.mp r).2
          rcases c i with ⟨heq,_⟩ | ⟨h12,_,_⟩ | ⟨_,h2,_⟩
          . omega
          . omega
          . rw[h2];obtain⟨j,hj⟩:=hT;exact jx (inf'_le _ hj) (u2 j).2.2
    . rw[dif_neg hT]
      split_ifs with hne
      . refine iF ?_ ?_
        . obtain⟨j,hj⟩:=hne;exact jx (inf'_le _ hj) (u2 j).2.2
        . refine le_inf' _ _ fun i hi=>?_;rcases iv.mp hi with hiT | r
          . exact (hT ⟨i,(iw.mp hiT).1⟩).elim
          . have:q1 i=q2 i+1:=(kj.mp r).2
            rcases c i with ⟨heq,_⟩ | ⟨h12,_,_⟩ | ⟨_,h2,_⟩
            . omega
            . omega
            . rw[h2]
      . rfl
   rw[h1,h2];split_ifs with hT
   . refine Finset.inf'_congr hT rfl fun i hi=>?_
     have:q1 i=q2 i:=(kj.mp (hTF hi)).2
     rcases c i with ⟨_,hu⟩ | ⟨h12,_,_⟩ | ⟨h21,_,_⟩
     . exact ju Subtype.val hu
     . omega
     . omega
   . rfl
  have hhi:bw (φ₁ T) u1=bw (φ₂ T) u2:=by
   let R:=F \ T
   have h1:bw (φ₁ T) u1=if h:R.Nonempty then R.sup' h (fun i=>(u1 i:ℝ)) else 0:=by
    unfold bw
    by_cases hR:R.Nonempty
    . have n:R⊆(φ₁ T)ᶜ:=fun i hi=>by
       have ⟨d,hiT⟩:=Finset.mem_sdiff.mp hi
       have:q1 i=q2 i:=(kj.mp d).2
       simp[φ₁,A,hiT];omega
      rw[dif_pos hR,dif_pos (hR.mono n)];refine iF ?_ ?_
      . refine sup'_le _ _ fun i hi=>?_
        have hnot:i∉φ₁ T:=Finset.mem_compl.mp hi;rcases c i with ⟨heq,_⟩ | ⟨h12,_,_⟩ | ⟨_,_,h1z⟩
        . exact le_sup' (fun j=>(u1 j:ℝ)) (Finset.mem_sdiff.mpr ⟨by simp[F,heq],fun h=>hnot (Finset.mem_union_left A (iw.mpr ⟨h,by simp[F,heq]⟩))⟩)
        . exact (hnot (Finset.mem_union_right _ (by simp[A,h12]))).elim
        . rw[h1z];obtain⟨j,hj⟩:=hR;exact jx (u1 j).2.1 (le_sup' (fun l=>(u1 l:ℝ)) hj)
      . exact sup'_le _ _ fun i hi=>le_sup' (fun l=>(u1 l:ℝ)) (n hi)
    . rw[dif_neg hR]
      split_ifs with hne
      . refine iF ?_ ?_
        . refine sup'_le _ _ fun i hi=>?_
          have hnot:i∉φ₁ T:=Finset.mem_compl.mp hi;rcases c i with ⟨heq,_⟩ | ⟨h12,_,_⟩ | ⟨_,_,h1z⟩
          . exact (hR ⟨i,Finset.mem_sdiff.mpr ⟨by simp[F,heq],fun h=>hnot (Finset.mem_union_left A (iw.mpr ⟨h,by simp[F,heq]⟩))⟩⟩).elim
          . exact (hnot (Finset.mem_union_right _ (by simp[A,h12]))).elim
          . rw[h1z]
        . obtain⟨j,hj⟩:=hne;exact jx (u1 j).2.1 (le_sup' (fun l=>(u1 l:ℝ)) hj)
      . rfl
   have h2:bw (φ₂ T) u2=if h:R.Nonempty then R.sup' h (fun i=>(u2 i:ℝ)) else 0:=by
    unfold bw
    by_cases hR:R.Nonempty
    . have n:R⊆(φ₂ T)ᶜ:=fun i hi=>by
       have ⟨d,hiT⟩:=Finset.mem_sdiff.mp hi
       have:q1 i=q2 i:=(kj.mp d).2
       simp[φ₂,B,hiT];omega
      rw[dif_pos hR,dif_pos (hR.mono n)];refine iF ?_ ?_
      . refine sup'_le _ _ fun i hi=>?_
        have hnot:i∉φ₂ T:=Finset.mem_compl.mp hi;rcases c i with ⟨heq,_⟩ | ⟨_,_,h2z⟩ | ⟨h21,_,_⟩
        . exact le_sup' (fun j=>(u2 j:ℝ)) (Finset.mem_sdiff.mpr ⟨by simp[F,heq],fun h=>hnot (Finset.mem_union_left B (iw.mpr ⟨h,by simp[F,heq]⟩))⟩)
        . rw[h2z];obtain⟨j,hj⟩:=hR;exact jx (u2 j).2.1 (le_sup' (fun l=>(u2 l:ℝ)) hj)
        . exact (hnot (Finset.mem_union_right _ (by simp[B,h21]))).elim
      . exact sup'_le _ _ fun i hi=>le_sup' (fun l=>(u2 l:ℝ)) (n hi)
    . rw[dif_neg hR]
      split_ifs with hne
      . refine iF ?_ ?_
        . refine sup'_le _ _ fun i hi=>?_
          have hnot:i∉φ₂ T:=Finset.mem_compl.mp hi;rcases c i with ⟨heq,_⟩ | ⟨_,_,h2z⟩ | ⟨h21,_,_⟩
          . exact (hR ⟨i,Finset.mem_sdiff.mpr ⟨by simp[F,heq],fun h=>hnot (Finset.mem_union_left B (iw.mpr ⟨h,by simp[F,heq]⟩))⟩⟩).elim
          . rw[h2z]
          . exact (hnot (Finset.mem_union_right _ (by simp[B,h21]))).elim
        . obtain⟨j,hj⟩:=hne;exact jx (u2 j).2.1 (le_sup' (fun l=>(u2 l:ℝ)) hj)
      . rfl
   rw[h1,h2];split_ifs with hR
   . refine Finset.sup'_congr hR rfl fun i hi=>?_
     have:q1 i=q2 i:=(kj.mp (Finset.mem_sdiff.mp hi).1).2
     rcases c i with ⟨_,hu⟩ | ⟨h12,_,_⟩ | ⟨h21,_,_⟩
     . exact ju Subtype.val hu
     . omega
     . omega
   . rfl
  unfold bk;rw[hlo,hhi]
 have P:bc (fun S=>g (fun i=>q1 i+if i∈S then 1 else 0)) u1 =
  ∑ T∈F.powerset,bk (φ₁ T) u1•g (fun i=>q1 i+if i∈φ₁ T then 1 else 0):=by
  unfold bc
  rw[<- sum_subset (Finset.subset_univ (F.powerset.image φ₁))]
  . refine kD fun T1 hT1 T2 hT2 heq=>?_
    ext i;have h1:=Finset.ext_iff.mp heq i
    by_cases d:i∈F
    . have q:i∉A:=by simp[A];simp[F] at d;omega
      simp[φ₁,d,q] at h1;exact h1
    . exact⟨fun h=>(d (iu.mp hT1 h)).elim,fun h=>(d (iu.mp hT2 h)).elim⟩
  . intro S _ hnot
    by_contra hne
    have s:bk S u1 ≠ 0:=fun hz=>hne (by simp[hz])
    have K:A⊆S:=fun i hi=>by
     by_contra hns
     have h1:(u1 i:ℝ)=1:=by
      rcases c i with ⟨heq,_⟩ | ⟨_,h1,_⟩ | ⟨h21,_,_⟩
      . simp[A] at hi;omega
      . exact h1
      . simp[A] at hi;omega
     exact s (c7 hns h1)
    have H:Disjoint B S:=Finset.disjoint_left.mpr fun i r hiS=>by
     have h0:(u1 i:ℝ)=0:=by
      rcases c i with ⟨heq,_⟩ | ⟨h12,_,_⟩ | ⟨_,_,h0⟩
      . simp[B] at r;omega
      . simp[B] at r;omega
      . exact h0
     exact s (cY hiS h0)
    apply hnot;refine ix.mpr ⟨S∩F,iu.mpr Finset.inter_subset_right,?_⟩
    ext i;simp only[φ₁,Finset.mem_union,Finset.mem_inter]
    constructor
    . rintro (⟨hS,_⟩ | hA) <;> [exact hS.1;exact K hA]
    . intro hS;rcases c i with ⟨heq,_⟩ | ⟨h12,_,_⟩ | ⟨h21,_,_⟩
      . exact jH ⟨⟨hS,by simp[F,heq]⟩,by simp[F,heq]⟩
      . exact jI (by simp[A,h12])
      . exact (Finset.disjoint_left.mp H (by simp[B,h21]) hS).elim
 have L:bc (fun S=>g (fun i=>q2 i+if i∈S then 1 else 0)) u2 =
  ∑ T∈F.powerset,bk (φ₂ T) u2•g (fun i=>q2 i+if i∈φ₂ T then 1 else 0):=by
  unfold bc
  rw[<- sum_subset (Finset.subset_univ (F.powerset.image φ₂))]
  . refine kD fun T1 hT1 T2 hT2 heq=>?_
    ext i;have h1:=Finset.ext_iff.mp heq i
    by_cases d:i∈F
    . have r:i∉B:=by simp[B];simp[F] at d;omega
      simp[φ₂,d,r] at h1;exact h1
    . exact⟨fun h=>(d (iu.mp hT1 h)).elim,fun h=>(d (iu.mp hT2 h)).elim⟩
  . intro S _ hnot
    by_contra hne
    have s:bk S u2 ≠ 0:=fun hz=>hne (by simp[hz])
    have O:B⊆S:=fun i hi=>by
     by_contra hns
     have h1:(u2 i:ℝ)=1:=by
      rcases c i with ⟨heq,_⟩ | ⟨h12,_,_⟩ | ⟨_,h2,_⟩
      . simp[B] at hi;omega
      . simp[B] at hi;omega
      . exact h2
     exact s (c7 hns h1)
    have I:Disjoint A S:=Finset.disjoint_left.mpr fun i q hiS=>by
     have h0:(u2 i:ℝ)=0:=by
      rcases c i with ⟨heq,_⟩ | ⟨_,_,h0⟩ | ⟨h21,_,_⟩
      . simp[A] at q;omega
      . exact h0
      . simp[A] at q;omega
     exact s (cY hiS h0)
    apply hnot;refine ix.mpr ⟨S∩F,iu.mpr Finset.inter_subset_right,?_⟩
    ext i;simp only[φ₂,Finset.mem_union,Finset.mem_inter]
    constructor
    . rintro (⟨hS,_⟩ | hB) <;> [exact hS.1;exact O hB]
    . intro hS;rcases c i with ⟨heq,_⟩ | ⟨h12,_,_⟩ | ⟨h21,_,_⟩
      . exact jH ⟨⟨hS,by simp[F,heq]⟩,by simp[F,heq]⟩
      . exact (Finset.disjoint_left.mp I (by simp[A,h12]) hS).elim
      . exact jI (by simp[B,h21])
 rw[P,L]
 refine jN rfl fun T hT=>?_;rw[D T (Finset.mem_powerset.mp hT),v T]
def ba {k:ℕ} (N:ℕ) (q:Fin k->Fin N):Set (aq k):={t | ∀ i,((q i).val:ℝ)/N<=(t i:ℝ)∧(t i:ℝ)<=(((q i).val:ℝ)+1)/N}
lemma cM {k:ℕ} (N:ℕ) (q:Fin k->Fin N):IsClosed (ba N q):=by
 have:ba N q=⋂ i:Fin k,
  {t:aq k | ((q i).val:ℝ)/N<=(t i:ℝ)}∩{t | (t i:ℝ)<=(((q i).val:ℝ)+1)/N}:=by
  ext t;simp[ba]
 rw[this]
 refine isClosed_iInter fun i=>?_
 have hc:Continuous (fun t:aq k=>(t i:ℝ)):=hZ.comp (h7 i)
 exact (isClosed_le h6 hc).inter (isClosed_le hc h6)
def aQ {k:ℕ} {N:ℕ} (_hN:0 < N) (q:Fin k->Fin N) (t:aq k) :
 aq k:=
 fun i=>ae ((N:ℝ)*(t i:ℝ)-(q i).val)
theorem cZ {k d:ℕ} (N:ℕ) (hN:0 < N) (𝒜:Finset (Fin k->Fin N)) (g:(Fin k->ℕ)->g6 (Fin d)) :
 let U:Set (aq k):=⋃ q∈𝒜,ba N q
 ∃(L:C(↥U,g6 (Fin d)))
  (ι:Type) (s:Finset ι) (pts:ι->Fin (k+1)->g6 (Fin d)),
  (∀(q:Fin k->Fin N) (hq:q∈𝒜) (t:aq k) (ht:t∈ba N q),
   L ⟨t,iL.mpr ⟨q,hq,ht⟩⟩ =
    bc (fun S=>g (fun i=>(q i).val+if i∈S then 1 else 0))
     (aQ hN q t)) ∧
  (∀ x:↥U,∃ i∈s,L x∈affineSpan ℝ (hX (pts i))):=by
 intro U
 classical
 have A (q1 q2:Fin k->Fin N) (t:aq k)
  (h1:t∈ba N q1) (h2:t∈ba N q2) :
  bc (fun S=>g (fun i=>(q1 i).val+if i∈S then 1 else 0)) (aQ hN q1 t) =
  bc (fun S=>g (fun i=>(q2 i).val+if i∈S then 1 else 0)) (aQ hN q2 t):=by
  refine eP g (fun i=>(q1 i).val) (fun i=>(q2 i).val) _ _ fun i=>?_
  have hNr:(0:ℝ) < N:=by exact_mod_cast hN
  have ⟨a1,b1⟩:=h1 i
  have ⟨a2,b2⟩:=h2 i
  have ha1:((q1 i).val:ℝ)<=(N:ℝ)*(t i:ℝ):=by linarith [(div_le_iff₀ hNr).mp a1]
  have hb1:(N:ℝ)*(t i:ℝ)<=((q1 i).val:ℝ)+1:=by linarith [(le_div_iff₀ hNr).mp b1]
  have ha2:((q2 i).val:ℝ)<=(N:ℝ)*(t i:ℝ):=by linarith [(div_le_iff₀ hNr).mp a2]
  have hb2:(N:ℝ)*(t i:ℝ)<=((q2 i).val:ℝ)+1:=by linarith [(le_div_iff₀ hNr).mp b2]
  by_cases heq:(q1 i).val=(q2 i).val
  . left;exact⟨heq,by simp[aQ,heq]⟩
  . by_cases hlt:(q1 i).val < (q2 i).val
    . have c:(q2 i).val=(q1 i).val+1:=by
       have:((q2 i).val:ℝ) < ((q1 i).val:ℝ)+2:=by linarith
       have:(q2 i).val < (q1 i).val+2:=by exact_mod_cast this
       omega
      right;left
      have l:(N:ℝ)*(t i:ℝ)=((q1 i).val:ℝ)+1:=by
       have:((q2 i).val:ℝ)=((q1 i).val:ℝ)+1:=by exact_mod_cast c
       linarith
      exact⟨c,
       by simp[aQ,l,a8 le_rfl],
       by simp[aQ,l,show ((q2 i).val:ℝ)=((q1 i).val:ℝ)+1 by exact_mod_cast c,aX le_rfl]⟩
    . have hgt:(q2 i).val < (q1 i).val:=by omega
      have c:(q1 i).val=(q2 i).val+1:=by
       have:((q1 i).val:ℝ) < ((q2 i).val:ℝ)+2:=by linarith
       have:(q1 i).val < (q2 i).val+2:=by exact_mod_cast this
       omega
      right;right
      have l:(N:ℝ)*(t i:ℝ)=((q2 i).val:ℝ)+1:=by
       have:((q1 i).val:ℝ)=((q2 i).val:ℝ)+1:=by exact_mod_cast c
       linarith
      exact⟨c,
       by simp[aQ,l,a8 le_rfl],
       by simp[aQ,l,show ((q1 i).val:ℝ)=((q2 i).val:ℝ)+1 by exact_mod_cast c,aX le_rfl]⟩
 let Lfun (x:↥U):g6 (Fin d):=
  let q:=(iL.mp x.property).choose
  bc (fun S=>g (fun i=>(q i).val+if i∈S then 1 else 0)) (aQ hN q x.val)
 have n (q:Fin k->Fin N) (hq:q∈𝒜) (t:aq k) (ht:t∈ba N q) :
  Lfun ⟨t,iL.mpr ⟨q,hq,ht⟩⟩ =
  bc (fun S=>g (fun i=>(q i).val+if i∈S then 1 else 0)) (aQ hN q t):=by
  have I:=(iL.mp (show t∈⋃ q∈𝒜,ba N q from iL.mpr ⟨q,hq,ht⟩)).choose_spec;exact A _ q t I.2 ht
 have v:Continuous Lfun:=by
  have D:(⋃ q∈𝒜,{x:↥U | x.val∈ba N q})=univ:=by
   ext x;simp only[mem_iUnion,mem_ofPred_eq,mem_univ,iff_true]
   exact iL.mp x.property
  have B:∀(s:Finset (Fin k->Fin N)),s⊆𝒜 ->
   ContinuousOn Lfun (⋃ q∈s,{x:↥U | x.val∈ba N q}):=by
   intro s;induction s using kb with
   | empty=>intro _;simp
   | insert q s hq ih =>
    intro hsub;rw[Finset.set_biUnion_insert]
    have hc1:ContinuousOn Lfun {x:↥U | x.val∈ba N q}:=by
     have E:Continuous (fun x:↥U =>
      bc (fun S=>g (fun i=>(q i).val+if i∈S then 1 else 0)) (aQ hN q x.val)):=
      (eh _).comp (ia fun i =>ad.comp ((h6.mul (hZ.comp ((h7 i).comp hZ))).sub h6))
     exact E.continuousOn.congr fun x hx=>n q (hsub (kk q s)) x.val hx
    have hc2:=ih (Subset.trans (Finset.subset_insert q s) hsub)
    have F:IsClosed {x:↥U | x.val∈ba N q}:=(cM N q).preimage hZ
    have H:IsClosed (⋃ q'∈s,{x:↥U | x.val∈ba N q'}):=isClosed_biUnion_finset fun q' _ =>(cM N q').preimage hZ
    exact hc1.union_of_isClosed hc2 F H
  rw[<- continuousOn_univ,<- D];exact B 𝒜 Subset.rfl
 let pts:(Fin k->Fin N)×Equiv.Perm (Fin k)->Fin (k+1)->g6 (Fin d):=
  fun ⟨q,σ⟩ r=>g (fun i=>(q i).val+if (σ.symm i).val < r.val then 1 else 0)
 refine⟨⟨Lfun,v⟩,(Fin k->Fin N)×Equiv.Perm (Fin k),𝒜 ×ˢ Finset.univ,pts,n,?_⟩;intro x
 obtain⟨q,hq,hx⟩:=iL.mp x.property;obtain⟨σ,hσ⟩:=dv (fun S=>g (fun i=>(q i).val+if i∈S then 1 else 0)) (aQ hN q x.val)
 refine⟨(q,σ),Finset.mem_product.mpr ⟨hq,g9 σ⟩,?_⟩
 change Lfun ⟨x.val,x.property⟩∈(affineSpan ℝ (hX (pts (q,σ))):Set (g6 (Fin d)));rw[show (⟨x.val,x.property⟩:↥U)=⟨x.val,mem_iUnion₂.mpr ⟨q,hq,hx⟩⟩ from rfl,n q hq x.val hx]
 exact SetLike.mem_coe.mpr (by simpa only [pts,kj,g9,true_and] using hσ)
lemma c2 {k d:ℕ} (g:Finset (Fin k)->g6 (Fin d)) (u:aq k) (y:g6 (Fin d)) {ε:ℝ} (h:∀ S:Finset (Fin k),‖g S-y‖ < ε) :
 ‖bc g u-y‖ < ε:=by
 obtain⟨_,_,hsum1⟩:=dP u
 have heq:bc g u-y=∑ S:Finset (Fin k),bk S u•(g S-y):=by
  unfold bc
  simp_rw[smul_sub,sum_sub_distrib,<- Finset.sum_smul,hsum1,one_smul]
 rw[heq]
 calc ‖∑ S:Finset (Fin k),bk S u•(g S-y)‖
     <= ∑ S:Finset (Fin k),‖bk S u•(g S-y)‖:=norm_sum_le _ _
   _ =∑ S:Finset (Fin k),bk S u*‖g S-y‖:=by congr 1;ext S;rw[norm_smul,norm_of_nonneg (dO S u)]
   _ < ∑ S:Finset (Fin k),bk S u*ε:=by
       obtain⟨S0,hS0⟩:∃ S0:Finset (Fin k),0 < bk S0 u:=by
         by_contra hall;push Not at hall
         have h0:∑ S:Finset (Fin k),bk S u=0:=jO fun S _ =>iF (hall S) (dO S u)
         linarith
       exact Finset.sum_lt_sum (fun S _ =>mul_le_mul_of_nonneg_left (jw (h S)) (dO S u))
         ⟨S0,g9 S0,mul_lt_mul_of_pos_left (h S0) hS0⟩
   _ =ε:=by rw[<- sum_mul,hsum1,one_mul]
lemma ee {M:Type} [g5 M] [T2Space M] (f:E4->M) (hf:IsOpenEmbedding f) {m:ℕ} (hm:m < 4) (F:C(aq m,M)) (P:∀ t∈ar m,F t∈(f '' ball (0:E4) 1)ᶜ) :
 ∃ G:C(aq m,↥((f '' ball (0:E4) 1)ᶜ)),
  ∀ t (_ht:t∈ar m),(G t).val=F t:=by
 let Uf:Set (aq m):=F⁻¹' range f
 have D:IsOpen Uf:=hf.isOpen_range.preimage F.continuous
 let K:Set (aq m):=F⁻¹' (f '' closedBall (0:E4) (7/8))
 let Ko:Set (aq m):=F⁻¹' (f '' ball (0:E4) (7/8))
 have Y:IsClosed K:=((iW (0:E4) (7/8)).image hf.continuous).isClosed.preimage F.continuous
 have R:IsOpen Ko:=(hf.isOpenMap _ iP).preimage F.continuous
 have T:K⊆Uf:=fun _ ⟨x,_,hx⟩=>⟨x,hx⟩
 let c (t:aq m):E4:=Function.invFun f (F t)
 have A:ContinuousOn c Uf:=
  (hf.toIsInducing.continuousOn_iff.mpr (ic.continuousOn.congr fun x hx =>
   kd (show ∃ a,f a=x from hx))).comp
   F.continuous.continuousOn fun _ ht=>ht
 have aV (t:aq m):∃ r:ℝ,0 < r ∧
  ((ball t r⊆Uf∧∀ t'∈ball t r,‖c t' - c t‖ < 1/16)∨ball t r⊆Kᶜ):=by
  by_cases ht:t∈Uf
  . obtain⟨r1,hr1,hs1⟩:=ke.mp D t ht
    obtain⟨r2,hr2,hs2⟩:=Metric.continuousWithinAt_iff.mp (A t ht) (1/16) (by norm_num)
    refine⟨min r1 r2,lt_min hr1 hr2,jH ⟨(ball_subset_ball (min_le_left _ _)).trans hs1,fun t' ht'=>?_⟩⟩
    have h1:t'∈Uf:=hs1 (ball_subset_ball (min_le_left _ _) ht')
    have h2:dist t' t < r2:=jy (by simpa[mem_ball] using ht') (min_le_right _ _)
    simpa[dist_eq_norm] using hs2 h1 h2
  . obtain⟨r,hr,hs⟩:=ke.mp Y.isOpen_compl t (fun h=>ht (T h));exact⟨r,hr,jI hs⟩
 choose rLoc hrLoc_p hrLoc_pr using aV
 obtain⟨δ,hδ_p,hδ_leb⟩:=lebesgue_number_lemma_of_metric (iX (X:=aq m))
  (fun _ =>iP) (fun t _ =>iK.mpr ⟨t,iN (hrLoc_p t)⟩)
 obtain⟨N,hN_gt⟩:=exists_nat_gt (1 / δ)
 have B:0 < N:=by
  by_contra h0;push Not at h0;rw[Nat.eq_zero_of_le_zero h0] at hN_gt
  simp at hN_gt;linarith [one_div_pos.mpr hδ_p]
 classical
 let 𝒜:Finset (Fin m->Fin N):=Finset.univ.filter fun q=>(ba N q∩K).Nonempty
 have h𝒜_sub (q:Fin m->Fin N) (hq:q∈𝒜) :
  ba N q⊆Uf∧∀ t1 t2,t1∈ba N q->t2∈ba N q->‖c t1-c t2‖ < 1/8:=by
  obtain⟨t0,ht₀q,ht₀K⟩:=(kj.mp hq).2;obtain⟨tc,htc⟩:=hδ_leb t0 (iJ t0)
  have I:ba N q⊆ball tc (rLoc tc):=fun t ht=>htc <| by
   rw[mem_ball,dist_pi_lt_iff hδ_p];intro i
   have ⟨a1,b1⟩:=ht i;have ⟨a2,b2⟩:=ht₀q i
   have hNr:(0:ℝ) < N:=by exact_mod_cast B
   have hlt:1/(N:ℝ) < δ:=(div_lt_iff₀ hNr).mpr (by have :=(div_lt_iff₀ hδ_p).mp hN_gt;linarith)
   rw[add_div] at b1 b2
   exact jz (abs_le.mpr ⟨by linarith,by linarith⟩) hlt
  rcases hrLoc_pr tc with ⟨hU,hosc⟩ | Z
  . exact⟨I.trans hU,fun t1 t2 h1 h2=>by
     have bU:c t1-c t2=(c t1-c tc)-(c t2-c tc):=by abel
     rw[bU];linarith [norm_sub_le (c t1-c tc) (c t2-c tc),hosc t1 (I h1),hosc t2 (I h2)]⟩
  . exact (Z (I ht₀q) ht₀K).elim
 obtain⟨L,ι,s,pts,hLval,hLaff⟩:=cZ N B 𝒜 (fun v=>c (fun i=>ae ((v i:ℝ)/N)))
 obtain⟨q0,hq₀_b,hq₀_m⟩:=bT hm s pts (0:E4) (by norm_num:(0:ℝ) < 1/2)
 have hq₀_n:‖q0‖ < 1/2:=by simpa[mem_ball,io] using hq₀_b
 let U𝒜:Set (aq m):=⋃ q∈𝒜,ba N q
 have hU𝒜_cl:IsClosed U𝒜:=isClosed_biUnion_finset fun q _ =>cM N q
 have E (t:aq m) (ht:t∈K):t∈U𝒜:=by
  have hNr:(0:ℝ) < N:=by exact_mod_cast B
  let q:Fin m->Fin N:=fun i=>⟨min (N-1) ⌊(N:ℝ)*(t i:ℝ)⌋₊,jz (min_le_left _ _) (sub_lt B jD)⟩
  have H:t∈ba N q:=fun i=>by
   have hle:(N:ℝ)*(t i:ℝ)<=N:=by nlinarith [(t i).2.2]
   show ((q i).val:ℝ)/N<=(t i:ℝ)∧(t i:ℝ)<=(((q i).val:ℝ)+1)/N
   by_cases hlt:⌊(N:ℝ)*(t i:ℝ)⌋₊ < N
   . have aU:(q i).val=⌊(N:ℝ)*(t i:ℝ)⌋₊:=min_eq_right (Nat.le_sub_one_of_lt hlt)
     rw[aU]
     exact⟨(div_le_iff₀ hNr).mpr (by linarith [Nat.floor_le (jg (jw hNr) (t i).2.1)]),(le_div_iff₀ hNr).mpr (by linarith [Nat.lt_floor_add_one ((N:ℝ)*(t i:ℝ))])⟩
   . have hfl:⌊(N:ℝ)*(t i:ℝ)⌋₊=N:=by have :=Nat.floor_le_of_le hle;omega
     have hti:(t i:ℝ)=1:=by have :=Nat.floor_le (jg (jw hNr) (t i).2.1);rw[hfl] at this;nlinarith
     have aU:(q i).val=N-1:=min_eq_left (by omega)
     rw[aU,hti]
     exact⟨(div_le_one hNr).mpr (by exact_mod_cast Nat.sub_le N 1),
      by rw[show ((N-1:ℕ):ℝ)+1=(N:ℝ) by exact_mod_cast Nat.sub_add_cancel B,div_self (ne_of_gt hNr)]⟩
  exact jP (kj.mpr ⟨g9 _,t,H,ht⟩) H
 let Graw (t:aq m):M:=
  if ht:t∈U𝒜 then
   let ρ:ℝ:=(ae (8*(7/8 - ‖c t‖)):ℝ)
   f ((1 - ρ)•c t+ρ•L ⟨t,ht⟩)
  else F t
 have d (t:aq m):Graw t ≠ f q0:=by
  dsimp only[Graw];split_ifs with ht
  . obtain⟨q,hq,H⟩:=iL.mp ht
    have ⟨_,hosc⟩:=h𝒜_sub q hq
    have hLc:‖L ⟨t,ht⟩ - c t‖ < 1/8:=by
     rw[hLval q hq t H]
     refine c2 _ _ _ fun S=>hosc _ t (fun i=>?_) H
     have hNr:(0:ℝ) < N:=by exact_mod_cast B
     have hv1:(((q i).val+if i∈S then 1 else 0:ℕ):ℝ)/N<=1:=
      (div_le_one hNr).mpr (by have :=(q i).isLt;split_ifs <;> exact_mod_cast (by omega))
     show ((q i).val:ℝ)/N<=(ae _:ℝ)∧(ae _:ℝ)<=((q i).val+1)/N
     rw[i3 (by positivity) hv1]
     have h1N:(0:ℝ)<=1/N:=by positivity
     split_ifs
     . push_cast;rw[add_div];exact⟨by linarith,by linarith⟩
     . push_cast;rw[add_zero];exact⟨le_rfl,by rw[add_div];linarith⟩
    intro heq;have n:=hf.injective heq
    by_cases h1:‖c t‖<=3/4
    . have hρ1:(ae (8*(7/8 - ‖c t‖)):ℝ)=1:=aA (by linarith)
      rw[hρ1] at n;simp only[sub_self,zero_smul,zero_add,one_smul] at n;obtain⟨i,hi,hm'⟩:=hLaff ⟨t,ht⟩;rw[n] at hm';exact hq₀_m i hi hm'
    . by_cases h2:‖c t‖<=7/8
      . have hρ01:=(ae (8*(7/8 - ‖c t‖))).2
        have hd:‖((1-(ae (8*(7/8 - ‖c t‖)):ℝ))•c t +
         (ae (8*(7/8 - ‖c t‖)):ℝ)•L ⟨t,ht⟩)-c t‖ < 1/8:=by
         rw[show _-c t=(ae (8*(7/8 - ‖c t‖)):ℝ)•(L ⟨t,ht⟩ - c t) by module,iE,kr hρ01.1]
         exact jz (mul_le_of_le_one_left (iD _) hρ01.2) hLc
        rw[n] at hd;linarith [norm_sub_norm_le (c t) q0,norm_sub_rev q0 (c t)]
      . have hρ0:(ae (8*(7/8 - ‖c t‖)):ℝ)=0:=aw (by linarith)
        rw[hρ0] at n;simp only[sub_zero,one_smul,zero_smul,add_zero] at n;rw[n] at h2;linarith
  . intro heq;exact ht (E t ⟨q0,by rw[mem_closedBall,dist_zero_right];linarith,heq.symm⟩)
 have l (t:aq m) (ht:t∈ar m):Graw t=F t:=by
  dsimp only[Graw];split_ifs with hU
  . obtain⟨q,hq,H⟩:=iL.mp hU;obtain⟨x,hx⟩:=(h𝒜_sub q hq).1 H
    have hge:1<=‖c t‖:=by
     change 1<=‖Function.invFun f (F t)‖;rw[<- hx,leftInverse_invFun hf.injective]
     by_contra hlt;push Not at hlt;exact P t ht ⟨x,by simpa[mem_ball,io] using hlt,hx⟩
    rw[aw (by linarith)];simp only[sub_zero,one_smul,zero_smul,add_zero]
    exact kd ⟨x,hx⟩
  . rfl
 have O:Continuous Graw:=by
  have hc1:ContinuousOn Graw U𝒜:=by
   have cp:Continuous (fun t:↥U𝒜=>c t.val):=
    ie.mp (A.mono fun t ht=>by obtain⟨q,hq,H⟩:=iL.mp ht;exact (h𝒜_sub q hq).1 H)
   have hρ:Continuous (fun t:↥U𝒜=>(ae (8*(7/8 - ‖c t.val‖)):ℝ)):=hZ.comp (ad.comp (h6.mul (h6.sub cp.norm)))
   rw[continuousOn_iff_continuous_domRestrict]
   exact (hf.continuous.comp (((h6 (y:=(1:ℝ)).sub hρ).smul cp).add (hρ.smul L.continuous))).congr fun t=>by simp[Graw,t.property]
  have hc2:ContinuousOn Graw Koᶜ:=by
   refine F.continuous.continuousOn.congr fun t ht=>?_;dsimp only[Graw];split_ifs with hU
   . obtain⟨q,hq,H⟩:=iL.mp hU;obtain⟨x,hx⟩:=(h𝒜_sub q hq).1 H
     have hge:7/8<=‖c t‖:=by
      change 7/8<=‖Function.invFun f (F t)‖;rw[<- hx,leftInverse_invFun hf.injective]
      by_contra hlt;push Not at hlt;exact ht ⟨x,by simpa[mem_ball,io] using hlt,hx⟩
     rw[aw (by linarith)];simp only[sub_zero,one_smul,zero_smul,add_zero]
     exact kd ⟨x,hx⟩
   . rfl
  have bV:U𝒜∪Koᶜ=univ:=by
   ext t;simp only[mem_union,mem_compl_iff,mem_univ,iff_true]
   by_cases h:t∈Ko
   . exact jH (E t (by obtain⟨x,hx,hfx⟩:=h;exact⟨x,ij hx,hfx⟩))
   . exact jI h
  rw[<- continuousOn_univ,<- bV];exact hc1.union_of_isClosed hc2 hU𝒜_cl R.isClosed_compl
 exact⟨(dk f hf q0 (by linarith)).comp ⟨fun t=>⟨Graw t,d t⟩,O.subtype_mk d⟩,
  fun t ht=>by
   dsimp only[ContinuousMap.comp_apply,coe_mk]
   rw[show (⟨Graw t,d t⟩:↥(({f q0}:Set M)ᶜ))=⟨F t,by rw[<- l t ht];exact d t⟩ from Subtype.ext (l t ht)]
   exact c6 f hf q0 (by linarith) (F t) (P t ht) (by rw[<- l t ht];exact d t)⟩
lemma ca {X:Type} [g5 X] {k:ℕ} (h:∀(x0:X) (f:ax X (k+1) x0),aC f (ax.const (k+1) x0)) :
 bt X (k+2):=by
 intro g
 let m:=k+1
 classical
 let d:aq (m+1):=cons 1 (fun _ =>⟨1/2,by norm_num,by norm_num⟩)
 let x0:X:=g ⟨d,0,jI rfl⟩
 let φFun (s:UI) (t:aq (m+1)):aq (m+1):=
  if (s:ℝ)<=1/2 then
   cons (ae ((t 0:ℝ)+2*(s:ℝ)*(1-(t 0:ℝ)))) (fun j=>t j.succ)
  else
   cons 1 (fun j=>ae ((1-(2*(s:ℝ)-1))*(t j.succ:ℝ)+(2*(s:ℝ)-1)/2))
 have hφ_cont:Continuous (fun p:UI×aq (m+1)=>φFun p.1 p.2):=by
  refine ig ?_ ?_ (hZ.comp h8) h6 ?_
  . exact ia fun i=>Fin.cases
     (motive:=fun i=>Continuous (fun p:UI×aq (m+1) =>
      cons (α:=fun _ =>UI) (ae ((p.2 0:ℝ)+2*(p.1:ℝ)*(1-(p.2 0:ℝ)))) (fun j=>p.2 j.succ) i))
     (ad.comp ((hZ.comp ((h7 (0:Fin (m+1))).comp h9)).add
      ((h6.mul (hZ.comp h8)).mul
       (h6.sub (hZ.comp ((h7 (0:Fin (m+1))).comp h9))))))
     (fun j=>show Continuous (fun p:UI×aq (m+1)=>p.2 j.succ) from (h7 j.succ).comp h9) i
  . exact ia fun i=>Fin.cases
     (motive:=fun i=>Continuous (fun p:UI×aq (m+1) =>
      cons (α:=fun _ =>UI) 1 (fun j=>ae ((1-(2*(p.1:ℝ)-1))*(p.2 j.succ:ℝ)+(2*(p.1:ℝ)-1)/2)) i))
     h6
     (fun j=>ad.comp (((h6.sub ((h6.mul (hZ.comp h8)).sub h6)).mul
      (hZ.comp ((h7 j.succ).comp h9))).add
      (((h6.mul (hZ.comp h8)).sub h6).div_const 2))) i
  . intro p hp;have hp':(p.1:ℝ)=1/2:=hp;funext i
    exact Fin.cases (ip (by simp[hp'])) (fun j=>ip (by simp[hp'])) i
 let D':Set (aq (m+1)):={t | (t 0:ℝ)=1∨∃ j:Fin m,(t j.succ:ℝ)=0∨(t j.succ:ℝ)=1}
 have c:D'⊆ar (m+1):=fun t ht=>by
  rcases ht with h1 | ⟨j,hj⟩
  . exact⟨0,jI h1⟩
  . exact⟨j.succ,hj⟩
 have hφ_mem (s:UI) (t:aq (m+1)) (ht:t∈D'):φFun s t∈D':=by
  dsimp only[φFun];split_ifs with hs
  . rcases ht with h1 | ⟨j,hj⟩
    . left;simp[h1]
    . right;exact⟨j,by simpa using hj⟩
  . left;simp
 have v:∃ Hf:C(aq m×UI,X),
  (∀ u,Hf (u,0)=g ⟨cons 0 u,0,jH rfl⟩) ∧
  (∀ u s (hu:u∈ar m),Hf (u,s)=g ⟨φFun s (cons 0 u),c (hφ_mem s _ (jI (by obtain⟨j,hj⟩:=hu;exact⟨j,hj⟩)))⟩):=by
  let μ (p:aq m×UI):ℝ:=
   max (1-(p.2:ℝ)/2)
    (Finset.univ.sup' ⟨⟨0,by omega⟩,g9 _⟩ (fun j:Fin m=>2*|(p.1 j:ℝ)-1/2|))
  have hμ_ge (p):(1:ℝ)/2<=μ p:=jx (by linarith [p.2.2.2]) (le_max_left _ _)
  have hμ_le (p):μ p<=1:=max_le (by linarith [p.2.2.1]) (sup'_le _ _ fun j _ =>
   by have ha:|(p.1 j:ℝ)-1/2|<=1/2:=abs_le.mpr ⟨by linarith [(p.1 j).2.1],by linarith [(p.1 j).2.2]⟩;linarith)
  have hμ_c:Continuous μ:=
   (h6.sub ((hZ.comp h9).div_const 2)).max
    (Continuous.finset_sup'_apply _ fun j _ =>h6.mul ((hZ.comp ((h7 j).comp h8)).sub h6).abs)
  let rC (p:aq m×UI):aq m×UI:=(fun j=>ae (1/2+(μ p)⁻¹*((p.1 j:ℝ)-1/2)),ae (2-(μ p)⁻¹*(2-(p.2:ℝ))))
  have I:Continuous rC:=
   (ia fun j=>ad.comp (h6.add ((hμ_c.inv₀ fun p=>by linarith [hμ_ge p]).mul
    ((hZ.comp ((h7 j).comp h8)).sub h6)))).prodMk
    (ad.comp (h6.sub ((hμ_c.inv₀ fun p=>by linarith [hμ_ge p]).mul
     (h6.sub (hZ.comp h9)))))
  have A (p):((rC p).2:ℝ)=0∨(rC p).1∈ar m:=by
   have hμp:0 < μ p:=by linarith [hμ_ge p]
   rcases max_choice (1-(p.2:ℝ)/2)
    (Finset.univ.sup' ⟨⟨0,by omega⟩,g9 _⟩ (fun j:Fin m=>2*|(p.1 j:ℝ)-1/2|)) with hL | hR
   . left;exact aw (by
      have hμe:μ p=1-(p.2:ℝ)/2:=hL
      have hd:0 < 2-(p.2:ℝ):=by linarith [p.2.2.2]
      rw[hμe,show (1-(p.2:ℝ)/2)=(2-(p.2:ℝ))/2 by ring,inv_div,
       show 2/(2-(p.2:ℝ))*(2-(p.2:ℝ))=2 by exact div_mul_cancel₀ 2 (jt hd)];norm_num)
   . obtain⟨j,_,hj⟩:=j9 ⟨⟨0,by omega⟩,g9 _⟩ (fun j:Fin m=>2*|(p.1 j:ℝ)-1/2|)
     right;refine⟨j,?_⟩
     have hμeq:μ p=2*|(p.1 j:ℝ)-1/2|:=hR.trans hj
     have F:0 < |(p.1 j:ℝ)-1/2|:=by linarith [hμp,hμeq]
     rcases le_or_gt 0 ((p.1 j:ℝ)-1/2) with hnn | hneg
     . right;rw[show (rC p).1 j=ae (1/2+(μ p)⁻¹*((p.1 j:ℝ)-1/2)) from rfl]
       have:(μ p)⁻¹*((p.1 j:ℝ)-1/2)=1/2:=by
        rw[hμeq];rw[abs_of_nonneg hnn] at F ⊢
        have hne:(p.1 j:ℝ)-1/2 ≠ 0:=by linarith
        rw[mul_inv,mul_assoc,inv_mul_cancel₀ hne,mul_one];norm_num
       exact aA (by linarith)
     . left;rw[show (rC p).1 j=ae (1/2+(μ p)⁻¹*((p.1 j:ℝ)-1/2)) from rfl]
       have:(μ p)⁻¹*((p.1 j:ℝ)-1/2)=- (1/2):=by
        rw[hμeq,abs_of_neg hneg]
        have hne:(p.1 j:ℝ)-1/2 ≠ 0:=by linarith
        rw[show 2*-((p.1 j:ℝ)-1/2)=-(2*((p.1 j:ℝ)-1/2)) by ring,inv_neg,neg_mul,mul_inv,mul_assoc,inv_mul_cancel₀ hne,mul_one];norm_num
       exact aw (by linarith)
  have q (p:aq m×UI) (hp:(p.2:ℝ)=0∨p.1∈ar m):rC p=p:=by
   have hμ1:μ p=1:=iF (hμ_le p) (by
    rcases hp with h0 | ⟨j,hj⟩
    . exact jx (by rw[h0];norm_num) (le_max_left _ _)
    . exact jx (jx (by rcases hj with h0 | h1 <;> [rw[h0];rw[h1]] <;> norm_num)
       (le_sup' (fun j:Fin m=>2*|(p.1 j:ℝ)-1/2|) (g9 j))) (le_max_right _ _))
   apply iq
   . funext j;apply ip;change (ae _:ℝ)=(p.1 j:ℝ);rw[hμ1];simp
   . apply ip;change (ae _:ℝ)=(p.2:ℝ);rw[hμ1];simp
  let gH (p:aq m×UI):X:=
   if (p.2:ℝ)=0 then g ⟨cons 0 p.1,0,jH rfl⟩
   else if hu:p.1∈ar m then
    g ⟨φFun p.2 (cons 0 p.1),c (hφ_mem p.2 _ (jI (by obtain⟨j,hj⟩:=hu;exact⟨j,hj⟩)))⟩
   else g ⟨cons 0 p.1,0,jH rfl⟩
  have L:ContinuousOn gH {p | (p.2:ℝ)=0∨p.1∈ar m}:=by
   have hc0:ContinuousOn gH {p | (p.2:ℝ)=0}:=
    (g.continuous.comp ((ia fun i=>Fin.cases
     (motive:=fun i=>Continuous (fun p:aq m×UI=>cons (α:=fun _ =>UI) 0 p.1 i))
     h6 (fun j=>(h7 j).comp h8) i).subtype_mk (fun _ =>⟨0,jH rfl⟩))).continuousOn.congr
     fun p hp=>by
      have hp0:(p.2:ℝ)=0:=hp;change gH p=g ⟨cons 0 p.1,0,jH rfl⟩;dsimp only[gH];rw[if_pos hp0]
   have hcB:ContinuousOn gH {p | p.1∈ar m}:=by
    rw[continuousOn_iff_continuous_domRestrict]
    have Z:Continuous (fun p:↥{p:aq m×UI | p.1∈ar m} =>
     (⟨φFun p.val.2 (cons 0 p.val.1),c (hφ_mem p.val.2 _ (jI (by obtain⟨j,hj⟩:=p.property;exact⟨j,hj⟩)))⟩:↥(ar (m+1)))):=
     (hφ_cont.comp ((h9.comp hZ).prodMk
      (ia fun i=>Fin.cases h6 (fun j=>(h7 j).comp (h8.comp hZ)) i))).subtype_mk _
    exact (g.continuous.comp Z).congr fun p=>by
     dsimp only[comp_apply,Set.domRestrict_apply,gH];split_ifs with h0 hu
     . congr 1;apply ip;funext i
       exact Fin.cases (ip (by simp[φFun,show (p.val.2:ℝ)=0 from h0])) (fun j=>by simp[φFun,show (p.val.2:ℝ)=0 from h0]) i
     . rfl
     . exact (hu p.property).elim
   exact hc0.union_of_isClosed hcB (iT (hZ.comp h9) h6)
    ((d1 m).preimage h8)
  refine⟨⟨fun p=>gH (rC p),L.comp_continuous I A⟩,?_,?_⟩
  . intro u;change gH (rC (u,0))=_;rw[q (u,0) (Or.inl rfl)];simp[gH]
  . intro u s hu;change gH (rC (u,s))=_;rw[q (u,s) (Or.inr hu)];dsimp only[gH];split_ifs with h0
    . congr 1;apply ip;funext i
      exact Fin.cases (ip (by simp[φFun,h0])) (fun j=>by simp[φFun,h0]) i
    . rfl
 obtain⟨Hf,hHf0,T⟩:=v
 let f1:ax X m x0:=
  ⟨Hf.comp ((iy (aq m)).prodMk (hh _ 1)),
   fun u hu=>by
    have :=T u 1 hu
    have heq:φFun 1 (cons 0 u)=d:=funext fun i =>
     Fin.cases (by dsimp[φFun,d];rw[if_neg (by norm_num)];rfl)
      (fun j=>ip (by dsimp[φFun,d];rw[if_neg (by norm_num)];simp only[cons_succ];norm_num [clampI_of_mem])) i
    exact this.trans (by congr 1;exact ip heq)⟩
 obtain⟨K,hK0,hK1,hKb⟩:=h x0 f1
 let G1:C(aq (m+1),X):=⟨fun t=>K (fun j=>t j.succ,t 0),K.continuous.comp ((ia fun j=>h7 j.succ).prodMk (h7 0))⟩
 let radInf (t:aq (m+1)):ℝ:=Finset.univ.sup' ⟨0,g9 _⟩ (fun i=>|(t i:ℝ)-1/2|)
 have n:Continuous radInf:=Continuous.finset_sup'_apply _ fun i _ =>((hZ.comp (h7 i)).sub h6).abs
 let projB (t:aq (m+1)):aq (m+1):=
  let r:=max (radInf t) (1/4)
  fun i=>ae (1/2+((t i:ℝ)-1/2)/(2*r))
 have D:Continuous projB:=ia fun i =>
  ad.comp (h6.add (((hZ.comp (h7 i)).sub h6).div
   (h6.mul (n.max h6)) (fun t=>by linarith [le_max_right (radInf t) (1/4)])))
 have l (t:aq (m+1)) (ht:1/4<=radInf t):projB t∈ar (m+1):=by
  obtain⟨i,_,hi⟩:=j9 ⟨0,g9 _⟩ (fun j=>|(t j:ℝ)-1/2|)
  refine⟨i,?_⟩
  have hr:max (radInf t) (1/4)=|(t i:ℝ)-1/2|:=(max_eq_left ht).trans hi
  have aU:0 < |(t i:ℝ)-1/2|:=by linarith
  rcases le_or_gt 0 ((t i:ℝ)-1/2) with hnn | hneg
  . right;change (ae _:ℝ)=1;rw[hr,abs_of_nonneg hnn]
    exact aA (by
     rw[abs_of_nonneg hnn] at aU
     rw[show ((t i:ℝ)-1/2)/(2*((t i:ℝ)-1/2))=1/2 by rw[div_eq_iff (by linarith)];ring]
     norm_num)
  . left;change (ae _:ℝ)=0;rw[hr,abs_of_neg hneg]
    exact aw (by
     have hne:(t i:ℝ)-1/2 ≠ 0:=by linarith
     rw[show 2*-((t i:ℝ)-1/2)=-((t i:ℝ)*2-1) by ring,show (t i:ℝ)-1/2=((t i:ℝ)*2-1)/2 by ring,
      show ((t i:ℝ)*2-1)/2 / -((t i:ℝ)*2-1)=-(1/2) by field_simp[show (t i:ℝ)*2-1 ≠ 0 by linarith]]
     norm_num)
 let Hbdry (t:aq (m+1)) (s:UI):X:=
  if (t 0:ℝ)=0 then Hf (fun j=>t j.succ,s)
  else if ht:t∈D' then g ⟨φFun s t,c (hφ_mem s t ht)⟩
  else x0
 let Gfun (t:aq (m+1)):X:=
  if radInf t<=1/4 then G1 (fun i=>ae (1/2+2*((t i:ℝ)-1/2)))
  else Hbdry (projB t) (ae (4*(1/2-radInf t)))
 have E:Continuous Gfun:=by
  have h1:ContinuousOn Gfun {t | radInf t<=1/4}:=
   (G1.continuous.comp (ia fun i=>ad.comp ((h6 (y:=(1/2:ℝ))).add
    ((h6 (y:=(2:ℝ))).mul ((hZ.comp (h7 i)).sub (h6 (y:=(1/2:ℝ)))))))).continuousOn.congr
    fun t ht=>by
     have ht':radInf t<=1/4:=ht;change Gfun t=G1 fun i=>ae (1/2+2*((t i:ℝ)-1/2))
     dsimp only[Gfun];rw[if_pos ht']
  have h2:ContinuousOn Gfun {t | 1/4<=radInf t}:=by
   have O:ContinuousOn (fun p:aq (m+1)×UI=>Hbdry p.1 p.2) (ar (m+1) ×ˢ univ):=by
    have a1:ContinuousOn (fun p:aq (m+1)×UI=>Hbdry p.1 p.2) {p | (p.1 0:ℝ)=0}:=
     (Hf.continuous.comp ((ia fun j=>(h7 j.succ).comp h8).prodMk h9)).continuousOn.congr
      fun p hp=>by
       have hp0:(p.1 0:ℝ)=0:=hp;change Hbdry p.1 p.2=Hf (fun j=>p.1 j.succ,p.2)
       dsimp only[Hbdry];rw[if_pos hp0]
    have hD:ContinuousOn (fun p:aq (m+1)×UI=>Hbdry p.1 p.2) {p | p.1∈D'}:=by
     rw[continuousOn_iff_continuous_domRestrict];exact (g.continuous.comp ((hφ_cont.comp ((h9.comp hZ).prodMk
      (h8.comp hZ))).subtype_mk
       (fun p=>c (hφ_mem p.val.2 p.val.1 p.property)))).congr fun p=>by
      dsimp only[comp_apply,Set.domRestrict_apply,Hbdry];split_ifs with h0 hd
      . have hbd:(fun j:Fin m=>p.val.1 j.succ)∈ar m:=by
         rcases p.property with h1 | ⟨j,hj⟩
         . linarith
         . exact⟨j,hj⟩
        have R:cons (0:UI) (fun j:Fin m=>p.val.1 j.succ)=p.val.1:=funext fun i=>Fin.cases (ip h0.symm) (fun _ =>rfl) i
        have :=(T (fun j=>p.val.1 j.succ) p.val.2 hbd).symm
        refine Eq.trans ?_ this;congr 1;exact ip (ju (φFun p.val.2) R.symm)
      . rfl
      . exact (hd p.property).elim
    have P:IsClosed D':=by
     have:D'={t:aq (m+1) | (t 0:ℝ)=1}∪⋃ j:Fin m,({t | (t j.succ:ℝ)=0}∪{t | (t j.succ:ℝ)=1}):=by ext t;simp[D']
     rw[this];exact (iT (hZ.comp (h7 (0:Fin (m+1)))) h6).union
      (isClosed_iUnion_of_finite fun j:Fin m =>
       (iT (hZ.comp (h7 j.succ)) h6).union
       (iT (hZ.comp (h7 j.succ)) h6))
    exact (a1.union_of_isClosed hD
     (iT (hZ.comp ((h7 0).comp h8)) h6)
     (P.preimage h8)).mono fun p hp=>by
      obtain⟨i,hi⟩:=hp.1
      exact Fin.cases (fun h=>by rcases h with h0 | h1 <;> [exact jH h0;exact jI (jH h1)])
       (fun j h=>jI (jI ⟨j,h⟩)) i hi
   refine (O.comp (D.prodMk (ad.comp ((h6 (y:=(4:ℝ))).mul ((h6 (y:=(1/2:ℝ))).sub n)))).continuousOn
    fun t ht=>⟨l t ht,iJ _⟩).congr fun t ht=>?_
   dsimp only[Gfun,comp_apply,Pi.mul_apply,Pi.sub_apply];split_ifs with hle
   . have ht':1/4<=radInf t:=ht
     have heq:radInf t=1/4:=iF hle ht'
     have hs1:ae (4*(1/2-radInf t))=1:=a8 (by linarith)
     rw[hs1]
     have hpb:projB t=fun i=>ae (1/2+2*((t i:ℝ)-1/2)):=funext fun i=>by
      apply ip;change (ae (1/2+((t i:ℝ)-1/2)/(2*max (radInf t) (1/4))):ℝ)=_;rw[max_eq_left ht',heq];congr 1;ring
     rw[hpb]
     have hb:=l t ht';rw[hpb] at hb;dsimp only[Hbdry];split_ifs with h0 hd
     . show K ((fun j=>ae (1/2+2*((t j.succ:ℝ)-1/2))),ae (1/2+2*((t 0:ℝ)-1/2)))=Hf _;rw[show ae (1/2+2*((t 0:ℝ)-1/2))=0 from Subtype.ext h0,hK0];exact rfl
     . have hφ1:φFun 1 (fun i=>ae (1/2+2*((t i:ℝ)-1/2)))=d:=funext fun i =>
        Fin.cases (by dsimp[φFun,d];rw[if_neg (by norm_num)];rfl)
         (fun j=>ip (by
          dsimp only[φFun,d];rw[if_neg (by norm_num)]
          have h10:(1-(2*((1:UI):ℝ)-1))=0:=by norm_num
          have h11:(2*((1:UI):ℝ)-1)/2=1/2:=by norm_num
          simp only[cons_succ,h10,h11,zero_mul,zero_add]
          exact i3 (by norm_num) (by norm_num))) i
       have B:d∈ar (k+2):=c (jH rfl)
       have H:G1 (fun i=>ae (1/2+2*((t i:ℝ)-1/2)))=x0:=by
        rcases hd with h1' | ⟨j,hj⟩
        . show K ((fun j=>ae (1/2+2*((t j.succ:ℝ)-1/2))),ae (1/2+2*((t 0:ℝ)-1/2)))=x0;rw[show ae (1/2+2*((t 0:ℝ)-1/2))=1 from Subtype.ext h1'];exact hK1 _
        . exact hKb _ _ ⟨j,hj⟩
       have Y:g ⟨φFun 1 (fun i=>ae (1/2+2*((t i:ℝ)-1/2))),c (hφ_mem 1 _ hd)⟩=g ⟨d,B⟩:=ju g (ip hφ1)
       exact H.trans Y.symm
     . exact (hd (by obtain⟨i,hi⟩:=hb;exact Fin.cases (fun h=>by rcases h with hz | ho <;> [exact (h0 hz).elim;exact jH ho]) (fun j hj=>jI ⟨j,hj⟩) i hi)).elim
   . rfl
  have aV:{t:aq (m+1) | radInf t<=1/4}∪{t | 1/4<=radInf t}=univ:=by ext t;simp[le_total]
  rw[<- continuousOn_univ,<- aV];exact h1.union_of_isClosed h2 (isClosed_le n h6) (isClosed_le h6 n)
 refine⟨⟨Gfun,E⟩,fun t=>?_⟩
 have hrm:radInf t.val=1/2:=iF
  (sup'_le _ _ fun i _ =>abs_le.mpr ⟨by linarith [(t.val i).2.1],by linarith [(t.val i).2.2]⟩)
  (by obtain⟨i,hi⟩:=t.property
      exact jx (by rcases hi with h0 | h1 <;> [rw[h0];rw[h1]] <;> norm_num)
       (le_sup' (fun j=>|(t.val j:ℝ)-1/2|) (g9 i)))
 have hpb:projB t.val=t.val:=funext fun i=>ip (by
  show (ae (1/2+((t.val i:ℝ)-1/2)/(2*max (radInf t.val) (1/4))):ℝ)=(t.val i:ℝ)
  rw[hrm,max_eq_left (by norm_num:(1:ℝ)/4<=1/2)]
  rw[show 1/2+((t.val i:ℝ)-1/2)/(2*(1/2))=(t.val i:ℝ) by ring,i3 (t.val i).2.1 (t.val i).2.2])
 have hs0:ae (4*(1/2-radInf t.val))=0:=aX (by linarith)
 change (if radInf t.val<=1/4 then _ else Hbdry (projB t.val) (ae (4*(1/2-radInf t.val))))=g t
 rw[if_neg (by linarith),hpb,hs0]
 dsimp only[Hbdry];split_ifs with h0 hd
 . rw[hHf0];congr 1;apply ip;funext i;exact Fin.cases (ip h0.symm) (fun _ =>rfl) i
 . congr 1;apply ip;funext i;exact Fin.cases (ip (by simp[φFun])) (fun _ =>by simp[φFun]) i
 . obtain⟨i,hi⟩:=t.property
   exact (hd (Fin.cases (fun h=>by rcases h with hz | ho <;> [exact (h0 hz).elim;exact jH ho]) (fun j hj=>jI ⟨j,hj⟩) i hi)).elim
lemma e9 {n:ℕ} (p q0:g6 (Fin (n+1))) (hp:‖p‖=1) (hq:‖q0‖=1) (hne:q0 ≠ p) :
 ∃ H:C(UI×↥(sphere (0:g6 (Fin (n+1))) 1 \ {p}),
  ↥(sphere (0:g6 (Fin (n+1))) 1 \ {p})),
  (∀ x,H (0,x)=x) ∧
  (∀ x,(H (1,x)).val=q0) ∧
  (∀ t,(H (t,⟨q0,by rw[mem_sphere,dist_zero_right];exact hq,hne⟩)).val=q0):=by
 let En:=g6 (Fin (n+1))
 let c (x:En):En:=(1-inner ℝ x p)⁻¹•(x-inner ℝ x p•p)
 let d (v:En):En:=((‖v‖ ^ 2-1)/(‖v‖ ^ 2+1))•p+(2/(‖v‖ ^ 2+1))•v
 have F (x:En) (hx:‖x‖=1) (hxp:x ≠ p):inner ℝ x p < 1:=by
  have B:0 < ‖x-p‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxp));rw[norm_sub_sq_real,hx,hp] at B;linarith
 have r (x:En):inner ℝ (c x) p=0:=by
  simp only[c,inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,hp,one_pow,mul_one];simp[sub_self]
 have l (v:En) (hv:inner ℝ v p=0):‖d v‖=1:=by
  have hsq:‖d v‖ ^ 2=1:=by
   dsimp only[d]
   rw[norm_add_sq_real,norm_smul,norm_smul,hp,mul_one,real_inner_smul_left,real_inner_smul_right,
    show inner ℝ p v=0 by rw[real_inner_comm,hv],jc,jc,jc,add_zero]
   simp only[norm_eq_abs,mul_pow,sq_abs]
   have B:0 < ‖v‖ ^ 2+1:=by positivity
   field_simp[ne_of_gt B];ring
  nlinarith [iD (d v)]
 have D (v:En) (hv:inner ℝ v p=0):d v ≠ p:=fun he=>by
  have :=ju (fun w=>inner ℝ w p) he
  have h1:inner ℝ (d v) p=(‖v‖ ^ 2-1)/(‖v‖ ^ 2+1):=by simp[d,inner_add_left,inner_smul_left,hp,hv]
  have h2:inner ℝ p p=1:=by simp[hp]
  rw[h1,h2] at this
  have B:0 < ‖v‖ ^ 2+1:=by positivity
  rw[div_eq_one_iff_eq (ne_of_gt B)] at this;linarith
 have s (x:En) (hx:‖x‖=1) (hxp:x ≠ p):d (c x)=x:=by
  have hd:0 < 1-inner ℝ x p:=sub_pos.mpr (F x hx hxp)
  have K:‖c x‖ ^ 2=(1+inner ℝ x p)/(1-inner ℝ x p):=by
   dsimp only[c];rw[norm_smul,norm_of_nonneg (by positivity),mul_pow,inv_pow,norm_sub_sq_real,hx,iE,kq,mul_pow,iG,hp,inner_smul_right]
   field_simp[ne_of_gt hd];ring
  dsimp only[d];rw[K]
  have h1:((1+inner ℝ x p)/(1-inner ℝ x p)-1)/((1+inner ℝ x p)/(1-inner ℝ x p)+1)=inner ℝ x p:=by field_simp[ne_of_gt hd];ring
  have h2:2/((1+inner ℝ x p)/(1-inner ℝ x p)+1)=1-inner ℝ x p:=by field_simp[ne_of_gt hd];ring
  rw[h1,h2];dsimp only[c];rw[smul_smul,mul_inv_cancel₀ (ne_of_gt hd),one_smul];abel
 let Hval (t:UI) (x:↥(sphere (0:En) 1 \ {p})):En:=d ((1-(t:ℝ))•c x.val+(t:ℝ)•c q0)
 have P (t:UI) (x:↥(sphere (0:En) 1 \ {p})):Hval t x∈sphere (0:En) 1 \ {p}:=by
  have ho:inner ℝ ((1-(t:ℝ))•c x.val+(t:ℝ)•c q0) p=0:=by
   have h1:inner ℝ ((1-(t:ℝ))•c x.val) p=(1-(t:ℝ))*inner ℝ (c x.val) p:=real_inner_smul_left _ _ _
   have h2:inner ℝ ((t:ℝ)•c q0) p=(t:ℝ)*inner ℝ (c q0) p:=real_inner_smul_left _ _ _;rw[inner_add_left,h1,h2,r x.val,r q0];ring
  exact⟨by rw[mem_sphere,dist_zero_right];exact l _ ho,D _ ho⟩
 have I:Continuous (fun q:UI×↥(sphere (0:En) 1 \ {p})=>Hval q.1 q.2):=by
  have L:Continuous (fun x:↥(sphere (0:En) 1 \ {p})=>c x.val):=
   ((h6.sub (hZ.inner h6)).inv₀ fun x =>
    jt (sub_pos.mpr (F x.val (by simpa[mem_sphere,io] using x.property.1) x.property.2))).smul
    (hZ.sub (Continuous.smul (f:=fun x:↥(sphere (0:En) 1 \ {p})=>inner ℝ x.val p) (g:=fun _ =>p)
     (hZ.inner (h6 (y:=p))) (h6 (y:=p))))
  have A (v:En):‖v‖ ^ 2+1 ≠ 0:=jt (add_pos_of_nonneg_of_pos (iH _) one_pos)
  have O:Continuous d:=
   ((((continuous_norm.pow 2).sub (h6 (y:=(1:ℝ)))).div ((continuous_norm.pow 2).add (h6 (y:=(1:ℝ)))) A).smul (h6 (y:=p))).add
   (((h6 (y:=(2:ℝ))).div ((continuous_norm.pow 2).add (h6 (y:=(1:ℝ)))) A).smul (ic (X:=En)))
  have E:Continuous (fun q:UI×↥(sphere (0:En) 1 \ {p}) =>
   (1-(q.1:ℝ))•c q.2.val+(q.1:ℝ)•c q0):=by
   let f1:UI×↥(sphere (0:En) 1 \ {p})->g6 (Fin (n+1)):=fun q=>(1-(q.1:ℝ))•c q.2.val
   let f2:UI×↥(sphere (0:En) 1 \ {p})->g6 (Fin (n+1)):=fun q=>(q.1:ℝ)•c q0
   have h1:Continuous f1:=(h6.sub (hZ.comp h8)).smul (L.comp h9)
   have h2:Continuous f2:=(hZ.comp h8).smul (h6 (y:=c q0));exact h1.add h2
  exact O.comp E
 refine⟨⟨fun q=>⟨Hval q.1 q.2,P q.1 q.2⟩,I.subtype_mk _⟩,
  fun x=>ip (by simp[Hval,s x.val (by simpa[mem_sphere,dist_zero_right] using x.property.1) x.property.2]),
  fun x=>by simp[Hval,s q0 hq hne],
  fun t=>by simp[Hval,<- add_smul,s q0 hq hne]⟩
lemma d9 {m n:ℕ} (hm:0 < m) (hmn:m < n) (q0:↥(sphere (0:g6 (Fin (n+1))) 1)) (φ:ax ↥(sphere (0:g6 (Fin (n+1))) 1) m q0) :
 aC φ (ax.const m q0):=by
 let En:=g6 (Fin (n+1))
 have hqn:‖q0.val‖=1:=by simpa[mem_sphere,io] using q0.property
 let d (t:aq m):aq m:=fun i=>ae (2*(t i:ℝ)-1/2)
 have R:Continuous d:=ia fun i =>ad.comp ((h6.mul (hZ.comp (h7 i))).sub h6)
 have bV (t:aq m) (ht:t∈ar m):d t∈ar m:=by
  obtain⟨i,hi⟩:=ht;refine⟨i,?_⟩;rcases hi with h0 | h1
  . left;change (ae (2*(t i:ℝ)-1/2):ℝ)=0;rw[h0];exact aw (by norm_num)
  . right;change (ae (2*(t i:ℝ)-1/2):ℝ)=1;rw[h1];exact aA (by norm_num)
 let φ_sq:=φ
 let Fsq:aq m->En:=fun t=>(φ_sq.toFun t).val
 have T:Continuous Fsq:=hZ.comp φ_sq.toFun.continuous
 have X (t:aq m):‖Fsq t‖=1:=by simpa[Fsq,mem_sphere,io] using (φ_sq.toFun t).property
 obtain⟨δ,hδ_p,hδ⟩:=Metric.uniformContinuousOn_iff.mp (iX.uniformContinuousOn_of_continuous T.continuousOn) (1/8) (by norm_num)
 obtain⟨N,hN_gt⟩:=exists_nat_gt (1 / δ)
 have aV:0 < N:=by by_contra h0;push Not at h0;rw[Nat.eq_zero_of_le_zero h0] at hN_gt;simp at hN_gt;linarith [one_div_pos.mpr hδ_p]
 have Y:(⋃ q∈(Finset.univ:Finset (Fin m->Fin N)),ba N q)=univ:=by
  ext t;simp only[mem_iUnion,Finset.mem_univ,mem_univ,iff_true]
  have hNr:(0:ℝ) < N:=by exact_mod_cast aV
  refine⟨fun i=>⟨min (N-1) ⌊(N:ℝ)*(t i:ℝ)⌋₊,jz (min_le_left _ _) (sub_lt aV jD)⟩,trivial,fun i=>?_⟩
  have hle:(N:ℝ)*(t i:ℝ)<=N:=by nlinarith [(t i).2.2]
  show ((min (N-1) ⌊(N:ℝ)*(t i:ℝ)⌋₊:ℕ):ℝ)/N<=(t i:ℝ)∧(t i:ℝ)<=(((min (N-1) ⌊(N:ℝ)*(t i:ℝ)⌋₊:ℕ):ℝ)+1)/N
  by_cases hlt:⌊(N:ℝ)*(t i:ℝ)⌋₊ < N
  . rw[min_eq_right (Nat.le_sub_one_of_lt hlt)]
    exact⟨(div_le_iff₀ hNr).mpr (by linarith [Nat.floor_le (jg (jw hNr) (t i).2.1)]),(le_div_iff₀ hNr).mpr (by linarith [Nat.lt_floor_add_one ((N:ℝ)*(t i:ℝ))])⟩
  . have hfl:⌊(N:ℝ)*(t i:ℝ)⌋₊=N:=by have :=Nat.floor_le_of_le hle;omega
    have hti:(t i:ℝ)=1:=by have :=Nat.floor_le (jg (jw hNr) (t i).2.1);rw[hfl] at this;nlinarith
    rw[min_eq_left (by omega),hti]
    exact⟨(div_le_one hNr).mpr (by exact_mod_cast Nat.sub_le N 1),
     by rw[show ((N-1:ℕ):ℝ)+1=(N:ℝ) by exact_mod_cast Nat.sub_add_cancel aV,div_self (ne_of_gt hNr)]⟩
 obtain⟨L,ι,s,pts,hLval,hLaff⟩:=cZ N aV Finset.univ (fun v=>Fsq (fun i=>ae ((v i:ℝ)/N)))
 let PL:C(aq m,En):=L.comp ⟨fun t=>⟨t,Y.symm▸iJ t⟩,ic.subtype_mk _⟩
 have a2 (t:aq m):‖PL t-Fsq t‖ < 1/8:=by
  obtain⟨q,hq,ht⟩:=iL.mp (Y.symm▸iJ t);change ‖L ⟨t,_⟩ - Fsq t‖ < 1/8;rw[hLval q hq t ht]
  refine c2 _ _ _ fun S=>?_
  have hNr:(0:ℝ) < N:=by exact_mod_cast aV
  have hd:dist (fun i:Fin m=>ae ((((q i).val+if i∈S then 1 else 0:ℕ):ℝ)/N)) t < δ:=by
   rw[dist_pi_lt_iff hδ_p];intro i;have ⟨a,b⟩:=ht i
   have hv1:(((q i).val+if i∈S then 1 else 0:ℕ):ℝ)/N<=1:=
    (div_le_one hNr).mpr (by have :=(q i).isLt;split_ifs <;> exact_mod_cast (by omega))
   show |(ae _:ℝ)-(t i:ℝ)| < δ;rw[i3 (by positivity) hv1]
   have hlt:1/(N:ℝ) < δ:=(div_lt_iff₀ hNr).mpr (by have :=(div_lt_iff₀ hδ_p).mp hN_gt;linarith)
   refine jz (abs_le.mpr ?_) hlt
   have h1N:(0:ℝ)<=1/N:=by positivity
   rw[add_div] at b;split_ifs
   . push_cast;rw[add_div];exact⟨by linarith,by linarith⟩
   . push_cast;rw[add_zero];exact⟨by linarith,by linarith⟩
  rw[<- dist_eq_norm];exact hδ _ (iJ _) t (iJ _) hd
 let F (i:ι):Fin (m+2)->En:=cons 0 (pts i)
 obtain⟨p0,hp₀_b,hp₀_m⟩:=bT (by omega:m+1 < n+1) s F (-q0.val) (by norm_num:(0:ℝ) < 1/2)
 have hp₀_d:‖p0+q0.val‖ < 1/2:=by simpa[mem_ball,dist_eq_norm,sub_neg_eq_add] using hp₀_b
 have hp₀_n:1/2 < ‖p0‖:=by have :=norm_sub_norm_le q0.val (-p0);simp[sub_neg_eq_add,add_comm,hqn] at this;linarith
 have hp₀_ne:p0 ≠ 0:=norm_pos_iff.mp (by linarith)
 let p:En:=‖p0‖⁻¹•p0
 have b1:‖p‖=1:=by simp[p,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp₀_ne)]
 have hp_q_neg:inner ℝ p q0.val < - (1/3):=by
  have h1:‖p0+q0.val‖ ^ 2=‖p0‖ ^ 2+2*inner ℝ p0 q0.val+1:=by rw[norm_add_sq_real,hqn];ring
  have h2:inner ℝ p0 q0.val < - (1/2)*‖p0‖:=by
   have hsq:‖p0+q0.val‖ ^ 2 < 1/4:=by nlinarith [iD (p0+q0.val)]
   have hlt:‖p0‖ < 3/2:=by have :=norm_sub_norm_le p0 (-q0.val);simp[sub_neg_eq_add,hqn] at this;linarith
   nlinarith [iH (‖p0‖ - 1)]
  have eV:inner ℝ p q0.val=‖p0‖⁻¹*inner ℝ p0 q0.val:=by simp[p,real_inner_smul_left]
  rw[eV]
  have hinv:‖p0‖⁻¹*inner ℝ p0 q0.val < -(1/2):=by rw[inv_mul_lt_iff₀ (show 0 < ‖p0‖ by linarith)];linarith
  linarith
 have B (y:En) (hy:‖y-q0.val‖ < 1/4) (c:ℝ) (hc:0 < c):c•p ≠ y:=fun he=>by
  have hcs:|inner ℝ p (y-q0.val)|<=‖y-q0.val‖:=by simpa[b1] using abs_real_inner_le_norm p (y-q0.val)
  have h1:inner ℝ p y=c:=by rw[<- he,inner_smul_right,real_inner_self_eq_norm_sq,b1];ring
  rw[inner_sub_right] at hcs;linarith [le_of_abs_le hcs]
 have P (t:aq m) (c:ℝ) (hc:0 < c):c•p ≠ PL t:=fun he=>by
  obtain⟨i,hi,hmem⟩:=hLaff ⟨t,Y.symm▸iJ t⟩;apply hp₀_m i hi
  have cV:(0:En)∈affineSpan ℝ (hX (F i)):=subset_affineSpan ℝ _ ⟨0,rfl⟩
  have c0:PL t∈affineSpan ℝ (hX (F i)):=
   affineSpan_mono ℝ (by rintro _ ⟨r,rfl⟩;exact⟨r.succ,rfl⟩) hmem
  have heq:p0=(‖p0‖ / c)•PL t:=by
   rw[<- he,smul_smul];dsimp[p];rw[smul_smul]
   have:‖p0‖ / c*c*‖p0‖⁻¹=1:=by field_simp[ne_of_gt hc,norm_ne_zero_iff.mpr hp₀_ne]
   rw[this,one_smul]
  rw[heq,show (‖p0‖ / c)•PL t=(‖p0‖ / c)•(PL t-0)+(0:En) by simp]
  exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction c0 cV)) cV
 have D (t:aq m) (u:UI):(1-(u:ℝ))•Fsq t+(u:ℝ)•PL t ≠ 0:=fun h0=>by
  have hd:‖((1-(u:ℝ))•Fsq t+(u:ℝ)•PL t)-Fsq t‖ < 1/8:=by
   rw[show _-Fsq t=(u:ℝ)•(PL t-Fsq t) by module,norm_smul,norm_of_nonneg u.2.1]
   exact jz (mul_le_of_le_one_left (iD _) u.2.2) (a2 t)
  rw[h0,zero_sub,norm_neg,X t] at hd;linarith
 let H1 (t:aq m) (u:UI):En:=
  let v:=(1-(u:ℝ))•Fsq t+(u:ℝ)•PL t
  ‖v‖⁻¹•v
 have bU:Continuous (fun q:aq m×UI=>H1 q.1 q.2):=by
  have hv:Continuous (fun q:aq m×UI=>(1-(q.2:ℝ))•Fsq q.1+(q.2:ℝ)•PL q.1):=
   ((h6.sub (hZ.comp h9)).smul (T.comp h8)).add
   ((hZ.comp h9).smul (PL.continuous.comp h8))
  exact (hv.norm.inv₀ fun q=>norm_ne_zero_iff.mpr (D q.1 q.2)).smul hv
 have O (t:aq m) (u:UI):‖H1 t u‖=1:=by dsimp only[H1];rw[norm_smul,norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (D t u))]
 let radInf (t:aq m):ℝ:=Finset.univ.sup' ⟨⟨0,hm⟩,g9 _⟩ (fun i=>|(t i:ℝ)-1/2|)
 have I:Continuous radInf:=Continuous.finset_sup'_apply _ fun i _ =>((hZ.comp (h7 i)).sub h6).abs
 let projB (t:aq m):aq m:=
  let r:=max (radInf t) (1/4)
  fun i=>ae (1/2+((t i:ℝ)-1/2)/(2*r))
 have a1:Continuous projB:=ia fun i =>
  ad.comp (h6.add (((hZ.comp (h7 i)).sub h6).div
   (h6.mul (I.max h6)) (fun t=>by linarith [le_max_right (radInf t) (1/4)])))
 have E (t:aq m) (ht:1/4<=radInf t):projB t∈ar m:=by
  obtain⟨i,_,hi⟩:=j9 ⟨⟨0,hm⟩,g9 _⟩ (fun j=>|(t j:ℝ)-1/2|)
  refine⟨i,?_⟩
  have hr:max (radInf t) (1/4)=|(t i:ℝ)-1/2|:=(max_eq_left ht).trans hi
  have dX:0 < |(t i:ℝ)-1/2|:=by linarith
  rcases le_or_gt 0 ((t i:ℝ)-1/2) with hnn | hneg
  . right;change (ae _:ℝ)=1;rw[hr,abs_of_nonneg hnn]
    exact aA (by
     rw[abs_of_nonneg hnn] at dX
     rw[show ((t i:ℝ)-1/2)/(2*((t i:ℝ)-1/2))=1/2 by rw[div_eq_iff (by linarith)];ring]
     norm_num)
  . left;change (ae _:ℝ)=0;rw[hr,abs_of_neg hneg]
    exact aw (by
     have hne:(t i:ℝ)-1/2 ≠ 0:=by linarith
     rw[show 2*-((t i:ℝ)-1/2)=-((t i:ℝ)*2-1) by ring,show (t i:ℝ)-1/2=((t i:ℝ)*2-1)/2 by ring,
      show ((t i:ℝ)*2-1)/2 / -((t i:ℝ)*2-1)=-(1/2) by field_simp[show (t i:ℝ)*2-1 ≠ 0 by linarith]]
     norm_num)
 let Gfun (t:aq m) (u:UI):En:=
  if radInf t<=1/4 then H1 (d t) u
  else H1 (projB t) (ae ((u:ℝ)*4*(1/2-radInf t)))
 have K:Continuous (fun q:aq m×UI=>Gfun q.1 q.2):=by
  have h1:ContinuousOn (fun q:aq m×UI=>Gfun q.1 q.2) {q | radInf q.1<=1/4}:=
   (bU.comp ((R.comp h8).prodMk h9)).continuousOn.congr fun q hq=>by
    have hq':radInf q.1<=1/4:=hq;change Gfun q.1 q.2=H1 (d q.1) q.2;dsimp only[Gfun];rw[if_pos hq']
  have h2:ContinuousOn (fun q:aq m×UI=>Gfun q.1 q.2) {q | 1/4<=radInf q.1}:=
   (bU.comp ((a1.comp h8).prodMk (ad.comp
    (((hZ.comp h9).mul (h6 (y:=(4:ℝ)))).mul ((h6 (y:=(1/2:ℝ))).sub (I.comp h8)))))).continuousOn.congr
    fun q hq=>by
     dsimp only[Gfun];split_ifs with hle
     . have heq:radInf q.1=1/4:=iF hle hq
       have hpb:projB q.1=d q.1:=funext fun i=>ip (by
        show (ae (1/2+((q.1 i:ℝ)-1/2)/(2*max (radInf q.1) (1/4))):ℝ)=(ae (2*(q.1 i:ℝ)-1/2):ℝ);rw[heq,max_self (1/4:ℝ)];congr 1;ring)
       have hu':ae ((q.2:ℝ)*4*(1/2-radInf q.1))=q.2:=ip (by
        rw[heq,show (q.2:ℝ)*4*(1/2-1/4)=(q.2:ℝ) by ring,i3 q.2.2.1 q.2.2.2])
       change H1 (d q.1) q.2=H1 (projB q.1) (ae ((q.2:ℝ)*4*(1/2-radInf q.1)));rw[hpb,hu']
     . rfl
  have eL:({q:aq m×UI | radInf q.1<=1/4}∪{q | 1/4<=radInf q.1})=univ:=by ext q;simp[le_total]
  rw[<- continuousOn_univ,<- eL];exact h1.union_of_isClosed h2 (isClosed_le (I.comp h8) h6) (isClosed_le h6 (I.comp h8))
 have l (t:aq m):Gfun t 1 ≠ p:=by
  dsimp only[Gfun];split_ifs with hr
  . intro he
    let v:En:=(1-((1:UI):ℝ))•Fsq (d t)+((1:UI):ℝ)•PL (d t)
    have hv:‖v‖•(‖v‖⁻¹•v)=‖v‖•p:=ju (‖v‖•·) he
    have e0:‖v‖ ≠ 0:=norm_ne_zero_iff.mpr (D (d t) 1);rw[smul_smul,mul_inv_cancel₀ e0,one_smul] at hv
    have c1:v=PL (d t):=by change ((1-(1:ℝ))•Fsq (d t)+(1:ℝ)•PL (d t))=_;rw[sub_self,zero_smul,zero_add,one_smul]
    rw[c1] at hv
    exact P (d t) ‖PL (d t)‖ (norm_pos_iff.mpr (by rw[<- c1];exact D (d t) 1)) hv.symm
  . have hbd:=E t (le_of_not_ge hr)
    have eR:Fsq (projB t)=q0.val:=ju Subtype.val (φ_sq.map_bdry _ hbd)
    let u':=ae (((1:UI):ℝ)*4*(1/2-radInf t))
    have hd:‖((1-(u':ℝ))•Fsq (projB t)+(u':ℝ)•PL (projB t))-q0.val‖ < 1/4:=by
     rw[eR,show _-q0.val=(u':ℝ)•(PL (projB t)-q0.val) by module,iE,kr u'.2.1]
     have :=a2 (projB t);rw[eR] at this
     exact jz (mul_le_of_le_one_left (iD _) u'.2.2) (by linarith)
    intro he;have hv:=ju (‖(1-(u':ℝ))•Fsq (projB t)+(u':ℝ)•PL (projB t)‖•·) he
    have dU:=norm_ne_zero_iff.mpr (D (projB t) u');change ‖(1-(u':ℝ))•Fsq (projB t)+(u':ℝ)•PL (projB t)‖•(‖(1-(u':ℝ))•Fsq (projB t)+(u':ℝ)•PL (projB t)‖⁻¹•((1-(u':ℝ))•Fsq (projB t)+(u':ℝ)•PL (projB t)))=_ at hv;rw[smul_smul,mul_inv_cancel₀ dU,one_smul] at hv;exact B _ hd _ (norm_pos_iff.mpr (D (projB t) u')) hv.symm
 have Z (t:aq m) (ht:t∈ar m) (u:UI):Gfun t u=q0.val:=by
  have hrm:radInf t=1/2:=iF
   (sup'_le _ _ fun i _ =>abs_le.mpr ⟨by linarith [(t i).2.1],by linarith [(t i).2.2]⟩)
   (by
    obtain⟨i,hi⟩:=ht
    exact jx
     (by rcases hi with h0 | h1 <;> [rw[h0];rw[h1]] <;> norm_num)
     (le_sup' (fun j=>|(t j:ℝ)-1/2|) (g9 i)))
  have hpb:projB t=t:=funext fun i=>ip (by
   show (ae (1/2+((t i:ℝ)-1/2)/(2*max (radInf t) (1/4))):ℝ)=(t i:ℝ)
   rw[hrm,max_eq_left (by norm_num:(1:ℝ)/4<=1/2)]
   rw[show 1/2+((t i:ℝ)-1/2)/(2*(1/2))=(t i:ℝ) by ring,i3 (t i).2.1 (t i).2.2])
  have e1:ae ((u:ℝ)*4*(1/2-radInf t))=0:=aX (by rw[hrm];norm_num)
  dsimp only[Gfun];rw[if_neg (by linarith),hpb,e1]
  simp[H1,show Fsq t=q0.val from congrArg Subtype.val (φ_sq.map_bdry t ht),hqn]
 have A (t:aq m):Gfun t 1∈sphere (0:En) 1:=by rw[mem_sphere,dist_zero_right];dsimp only[Gfun];split_ifs <;> exact O _ _
 let G1:ax ↥(sphere (0:En) 1) m q0:=
  ⟨⟨fun t=>⟨Gfun t 1,A t⟩,(K.comp (ic.prodMk h6)).subtype_mk _⟩,
   fun t ht=>ip (Z t ht 1)⟩
 have b2:aC φ_sq G1:=by
  let φ_sq2:ax ↥(sphere (0:En) 1) m q0:=⟨φ_sq.toFun.comp ⟨d,R⟩,fun t ht=>φ_sq.map_bdry _ (bV t ht)⟩
  have aU:aC φ_sq φ_sq2:=by
   let H:aq m×UI->↥(sphere (0:En) 1):=fun q =>φ_sq.toFun (fun i=>ae ((1-(q.2:ℝ))*(q.1 i:ℝ)+(q.2:ℝ)*(d q.1 i:ℝ)))
   refine⟨⟨H,φ_sq.toFun.continuous.comp (ia fun i=>ad.comp
    (((h6.sub (hZ.comp h9)).mul (hZ.comp ((h7 i).comp h8))).add
     ((hZ.comp h9).mul (hZ.comp ((h7 i).comp (R.comp h8))))))⟩,
    fun t=>ju φ_sq.toFun (funext fun i=>ip (by simp)),
    fun t=>ju φ_sq.toFun (funext fun i=>ip (by simp)),
    fun t _ ⟨i,hi⟩=>φ_sq.map_bdry _ ⟨i,by
     rcases hi with h0 | h1
     . left;simp only[h0,d,clampI_val];norm_num
     . right;simp only[h1,d,clampI_val];norm_num⟩⟩
  have cp (q:aq m×UI):Gfun q.1 q.2∈sphere (0:En) 1:=by rw[mem_sphere,dist_zero_right];dsimp only[Gfun];split_ifs <;> exact O _ _
  have cq:aC φ_sq2 G1:=
   ⟨⟨fun q=>⟨Gfun q.1 q.2,cp q⟩,K.subtype_mk _⟩,
    fun t=>ip (by
     dsimp only[Gfun,φ_sq2,ContinuousMap.comp_apply,coe_mk];split_ifs with hr
     . simp[H1,Fsq,X]
     . have hbd:=E t (le_of_not_ge hr)
       have dV:d t∈ar m:=by
        obtain⟨i,_,hi⟩:=j9 ⟨⟨0,hm⟩,g9 _⟩ (fun j=>|(t j:ℝ)-1/2|)
        refine⟨i,?_⟩;rcases lt_abs.mp (by linarith:(1:ℝ)/4 < |(t i:ℝ)-1/2|) with dX | hneg
        . right;simp only[d,clampI_val];rw[min_eq_left (by linarith),max_eq_right zero_le_one]
        . left;simp only[d,clampI_val];exact max_eq_left (jx (min_le_right _ _) (by linarith))
       simp[H1,Fsq,φ_sq.map_bdry _ hbd,φ_sq.map_bdry _ dV]),
    fun _ =>rfl,
    fun t u ht=>ip (Z t ht u)⟩
  exact bg aU cq
 have eU:q0.val ≠ p:=fun he=>B q0.val (by simp) 1 one_pos (by simp[he])
 obtain⟨Hs,hHs0,hHs1,hHsb⟩:=e9 p q0.val b1 hqn eU
 have cU:aC G1 (ax.const m q0):=
  ⟨⟨fun q=>⟨(Hs (q.2,⟨Gfun q.1 1,A q.1,l q.1⟩)).val,(Hs _).property.1⟩,
   (hZ.comp (Hs.continuous.comp (h9.prodMk
    (((K.comp (h8.prodMk h6)).subtype_mk _))))).subtype_mk _⟩,
   fun t=>ip (by
    have :=hHs0 ⟨Gfun t 1,A t,l t⟩
    simpa[G1] using ju Subtype.val this),
   fun t=>ip (hHs1 ⟨Gfun t 1,A t,l t⟩),
   fun t u ht=>ip (by
    have heq:(⟨Gfun t 1,A t,l t⟩:↥(sphere (0:En) 1 \ {p}))=⟨q0.val,by rw[mem_sphere,dist_zero_right];exact hqn,eU⟩:=ip (Z t ht 1)
    change (Hs (u,⟨Gfun t 1,A t,l t⟩)).val=q0.val;rw[heq];exact hHsb u)⟩
 exact bg b2 cU
abbrev Δ (n:ℕ):=stdSimplex ℝ (Fin (n+1))
def gj {n:ℕ} (i:Fin (n+2)):Δ n->Δ (n+1):=stdSimplex.map (succAbove i)
def an {n:ℕ} (i:Fin (n+2)):C(Δ n,Δ (n+1)):=⟨gj i,stdSimplex.continuous_map _⟩
lemma co {n:ℕ} {i j:Fin (n+2)} (h:i.val<=j.val) (t:Fin (n+1)) :
 j.succ.succAbove (i.succAbove t)=i.castSucc.succAbove (j.succAbove t):=by
 ext
 have hi:=i.isLt
 have hj:=j.isLt
 have ht:=t.isLt
 by_cases h1:t.castSucc < i
 . have h1v:t.val < i.val:=h1
   have h2:t.castSucc < j:=by show t.val < j.val;omega
   have h3:t.castSucc.castSucc < j.succ:=by show t.val < j.val+1;omega
   have h4:t.castSucc.castSucc < i.castSucc:=by show t.val < i.val;omega
   simp[succAbove,h1,h2,h3,h4]
 . have h1v:i.val<=t.val:=not_lt.mp h1
   by_cases h2:t.castSucc < j
   . have h2v:t.val < j.val:=h2
     have h3:t.succ.castSucc < j.succ:=by show t.val+1 < j.val+1;omega
     have h4:¬ t.castSucc.castSucc < i.castSucc:=by show ¬ t.val < i.val;omega
     simp[succAbove,h1,h2,h4]
   . have h2v:j.val<=t.val:=not_lt.mp h2
     have h3:¬ t.succ.castSucc < j.succ:=by show ¬ t.val+1 < j.val+1;omega
     have h4:¬ t.succ.castSucc < i.castSucc:=by show ¬ t.val+1 < i.val;omega
     have h5:¬ t.castSucc.succ < i.castSucc:=by show ¬ t.val+1 < i.val;omega
     simp[succAbove,h1,h2,h5]
lemma aR {α β:Type*} {f:α->β} {x:α →₀ ℤ} {b:β} (hb:b∈(mapDomain f x).support) :
 ∃ a∈x.support,f a=b:=by
 classical
 have :=Finsupp.mapDomain_support hb
 simpa only [ix] using this
lemma eE {n:ℕ} {i j:Fin (n+2)} (h:i.val<=j.val) : (an (n:=n+1) j.succ).comp (an (n:=n) i) =
 (an (n:=n+1) i.castSucc).comp (an (n:=n) j):=by
 ext s k
 change stdSimplex.map (succAbove j.succ) (stdSimplex.map (succAbove i) s) k =
  stdSimplex.map (succAbove i.castSucc) (stdSimplex.map (succAbove j) s) k
 rw[map_comp_apply,map_comp_apply];exact ju (fun φ=>(stdSimplex.map φ s) k) (funext (co h))
abbrev SC (X:Type) [g5 X] (n:ℕ):=C(Δ n,X) →₀ ℤ
def bb {X:Type} [g5 X] {n:ℕ} (i:Fin (n+2)) (σ:C(Δ (n+1),X)):C(Δ n,X):=σ.comp (an i)
lemma d2 {X:Type} [g5 X] {n:ℕ} (σ:C(Δ (n+2),X)) {i j:Fin (n+2)} (h:i.val<=j.val) :
 bb i (bb j.succ σ)=bb j (bb i.castSucc σ):=by
 ext s
 change σ ((an j.succ).comp (an i) s)=σ ((an i.castSucc).comp (an j) s);rw[eE h]
def ak {X:Type} [g5 X] (n:ℕ):SC X (n+1) →ₗ[ℤ] SC X n:=linearCombination ℤ fun σ =>∑ i:Fin (n+2),(-1:ℤ)^i.val•single (bb i σ) (1:ℤ)
@[simp]
lemma bdry_single {X:Type} [g5 X] (n:ℕ) (σ:C(Δ (n+1),X)) :
 ak n (single σ 1) =
  ∑ i:Fin (n+2),(-1:ℤ)^i.val•single (bb i σ) (1:ℤ):=by
 simp[ak]
lemma bO {X:Type} [g5 X] (n:ℕ) (x:SC X (n+2)) :
 ak n (ak (n+1) x)=0:=by
 induction x using jJ with
 | zero=>simp
 | add f g hf hg=>simp[map_add,hf,hg]
 | single σ c =>
  rw[show single σ c=c•single σ (1:ℤ) by simp,jq,jq]
  suffices ak n (ak (n+1) (single σ 1))=0 by
   simpa[this] using ju (c•·) this
  simp only[bdry_single,map_sum,map_smul,Finset.smul_sum,smul_smul]
  have d:∀(f:Fin (n+3)->Fin (n+2)->SC X n),
   ∑ j:Fin (n+3),∑ i:Fin (n+2),f j i =
   ∑ p:Fin (n+2)×Fin (n+2),
    if p.1.val<=p.2.val then f p.2.succ p.1+f p.1.castSucc p.2 else 0:=by
   intro f;rw[Fintype.sum_prod_type]
   rw[show (∑ j:Fin (n+3),∑ i:Fin (n+2),f j i) =
    (∑ p:Fin (n+3)×Fin (n+2),f p.1 p.2) from
     (Fintype.sum_prod_type (fun p:Fin (n+3)×Fin (n+2)=>f p.1 p.2)).symm]
   let S1:Finset (Fin (n+3)×Fin (n+2)):=Finset.univ.filter (fun p=>p.2.val < p.1.val)
   let S2:Finset (Fin (n+3)×Fin (n+2)):=Finset.univ.filter (fun p=>p.1.val<=p.2.val)
   have l:(∑ p:Fin (n+3)×Fin (n+2),f p.1 p.2) =
    ∑ p∈S1,f p.1 p.2+∑ p∈S2,f p.1 p.2:=by
    rw[<- sum_union (Finset.disjoint_filter.mpr fun p _ h1 h2=>by omega)]
    congr 1;ext p;simp[lt_or_ge]
   rw[l]
   have h1:∑ p∈S1,f p.1 p.2 =
    ∑ p:Fin (n+2)×Fin (n+2),if p.1.val<=p.2.val then f p.2.succ p.1 else 0:=by
    rw[<- Finset.sum_filter]
    refine sum_bij (fun p hp=>(p.2,p.1.pred (by
     simp only[S1,mem_filter,Finset.mem_univ,true_and] at hp;intro h;rw[h] at hp;simp at hp))) ?_ ?_ ?_ ?_
    . intro p hp;simp only[S1,mem_filter,Finset.mem_univ,true_and] at hp ⊢;simp only[Fin.val_pred];omega
    . intro p1 hp1 p2 hp2 heq;simp only[Prod.mk.injEq] at heq;refine iq ?_ heq.1
      have :=ju Fin.succ heq.2
      simpa using this
    . intro q hq;simp only[mem_filter,Finset.mem_univ,true_and] at hq;refine⟨(q.2.succ,q.1),?_,?_⟩
      . simp only[S1,mem_filter,Finset.mem_univ,true_and,val_succ];omega
      . ext <;> simp
    . intro p hp;simp only[S1,mem_filter,Finset.mem_univ,true_and] at hp
      simp
   have h2:∑ p∈S2,f p.1 p.2 =
    ∑ p:Fin (n+2)×Fin (n+2),if p.1.val<=p.2.val then f p.1.castSucc p.2 else 0:=by
    rw[<- Finset.sum_filter]
    refine sum_bij (fun p hp=>(p.1.castPred (by
     simp only[S2,mem_filter,Finset.mem_univ,true_and] at hp;intro h;rw[h] at hp;simp at hp;omega),p.2)) ?_ ?_ ?_ ?_
    . intro p hp;simp only[S2,mem_filter,Finset.mem_univ,true_and] at hp ⊢;simp only[Fin.coe_castPred];exact hp
    . intro p1 hp1 p2 hp2 heq;simp only[Prod.mk.injEq] at heq;refine iq ?_ heq.2
      have :=ju Fin.castSucc heq.1
      simpa using this
    . intro q hq;simp only[mem_filter,Finset.mem_univ,true_and] at hq;refine⟨(q.1.castSucc,q.2),?_,?_⟩
      . simp only[S2,mem_filter,Finset.mem_univ,true_and,val_castSucc];exact hq
      . ext <;> simp
    . intro p hp;simp only[S2,mem_filter,Finset.mem_univ,true_and] at hp
      simp
   rw[h1,h2,<- sum_add_distrib,
    <- Fintype.sum_prod_type (fun p:Fin (n+2)×Fin (n+2) =>
     if p.1.val<=p.2.val then f p.2.succ p.1+f p.1.castSucc p.2 else 0)]
   refine jN rfl fun p _ =>by split_ifs <;> simp
  have :=d (fun j i=>((-1:ℤ)^j.val*(-1:ℤ)^i.val) •
   single (bb i (bb j σ)) 1)
  rw[this];apply jO;intro p _;split_ifs with hle
  . rw[d2 σ hle,val_succ,val_castSucc,<- add_smul]
    have r:(-1:ℤ)^(p.2.val+1)*(-1:ℤ)^p.1.val +
     (-1:ℤ)^p.1.val*(-1:ℤ)^p.2.val=0:=by ring
    rw[r,zero_smul]
  . rfl
def Q {X Y:Type} [g5 X] [g5 Y] (f:C(X,Y)) (n:ℕ):SC X n →ₗ[ℤ] SC Y n:=lmapDomain ℤ ℤ (fun σ=>f.comp σ)
@[simp]
lemma pushSC_single {X Y:Type} [g5 X] [g5 Y] (f:C(X,Y)) (n:ℕ) (σ:C(Δ n,X)) (c:ℤ) :
 Q f n (single σ c)=single (f.comp σ) c:=by
 simp[Q]
@[simp]
lemma pushSC_id {X:Type} [g5 X] (n:ℕ) (x:SC X n) :
 Q (ContinuousMap.id X) n x=x:=by
 induction x using jJ with
 | zero=>simp
 | add f g hf hg=>simp[map_add,hf,hg]
 | single σ c=>simp
lemma aE {X Y Z:Type} [g5 X] [g5 Y] [g5 Z] (f:C(X,Y)) (g:C(Y,Z)) (n:ℕ) (x:SC X n) :
 Q g n (Q f n x)=Q (g.comp f) n x:=by
 induction x using jJ with
 | zero=>simp
 | add a b ha hb=>simp[map_add,ha,hb]
 | single σ c=>simp[comp_assoc]
lemma aj {X Y:Type} [g5 X] [g5 Y] (f:C(X,Y)) (n:ℕ) (x:SC X (n+1)) :
 ak n (Q f (n+1) x)=Q f n (ak n x):=by
 induction x using jJ with
 | zero=>simp
 | add a b ha hb=>simp[map_add,ha,hb]
 | single σ c =>
  rw[show single σ c=c•single σ (1:ℤ) by simp,jq,jq,jq,jq]
  congr 1;simp only[pushSC_single,bdry_single,map_sum,map_smul];rfl
lemma aP {X Y:Type} [g5 X] [g5 Y] (f:C(X,Y)) (hf:Injective f) (n:ℕ) :
 Injective (Q f n):=
 Finsupp.mapDomain_injective fun σ₁ σ₂ h=>by ext s;exact hf (is h s)
def d3 {X:Type} [g5 X]:SC X 0 →ₗ[ℤ] ℤ:=linearCombination ℤ fun _ =>(1:ℤ)
@[simp]
lemma aug_single {X:Type} [g5 X] (σ:C(Δ 0,X)) :
 d3 (single σ 1)=1:=by
 simp[d3]
@[simp]
lemma aug_pushSC {X Y:Type} [g5 X] [g5 Y] (f:C(X,Y)) (x:SC X 0) :
 d3 (Q f 0 x)=d3 x:=by
 induction x using jJ with
 | zero=>simp
 | add a b ha hb=>simp[map_add,ha,hb]
 | single σ c =>
  rw[show single σ c=c•single σ 1 by simp,map_smul,map_smul]
  simp only[pushSC_single,aug_single,map_smul,smul_eq_mul,mul_one]
lemma gh {X:Type} [g5 X] (x:SC X 1) :
 d3 (ak 0 x)=0:=by
 induction x using jJ with
 | zero=>simp
 | add a b ha hb=>simp[map_add,ha,hb]
 | single σ c =>
  rw[show single σ c=c•single σ 1 by simp,map_smul,map_smul]
  simp[sum_univ_two]
abbrev aY (k n:ℕ):=Fin (n+1)->Δ k
abbrev aZ (k n:ℕ):=aY k n →₀ ℤ
def bm {k n:ℕ} (i:Fin (n+2)) (v:aY k (n+1)):aY k n:=v∘succAbove i
lemma fv {k n:ℕ} (v:aY k (n+2)) {i j:Fin (n+2)} (h:i.val<=j.val) :
 bm i (bm j.succ v)=bm j (bm i.castSucc v):=by
 funext t;change v (j.succ.succAbove (i.succAbove t))=v (i.castSucc.succAbove (j.succAbove t));rw[co h t]
def a9 {k:ℕ} (n:ℕ):aZ k (n+1) →ₗ[ℤ] aZ k n:=linearCombination ℤ fun v =>∑ i:Fin (n+2),(-1:ℤ)^i.val•single (bm i v) (1:ℤ)
@[simp]
lemma affBdry_single {k:ℕ} (n:ℕ) (v:aY k (n+1)) :
 a9 n (single v 1) =
  ∑ i:Fin (n+2),(-1:ℤ)^i.val•single (bm i v) (1:ℤ):=by
 simp[a9]
lemma eo {k:ℕ} (n:ℕ) (α:aZ k (n+2)) :
 a9 n (a9 (n+1) α)=0:=by
 induction α using jJ with
 | zero=>simp
 | add f g hf hg=>simp[map_add,hf,hg]
 | single v c =>
  rw[show single v c=c•single v 1 by simp,map_smul,map_smul]
  suffices a9 n (a9 (n+1) (single v 1))=0 by
   simpa[this] using ju (c•·) this
  simp only[affBdry_single,map_sum,map_smul,Finset.smul_sum,smul_smul]
  have d:∀(f:Fin (n+3)->Fin (n+2)->aZ k n),
   ∑ j:Fin (n+3),∑ i:Fin (n+2),f j i =
   ∑ p:Fin (n+2)×Fin (n+2),
    if p.1.val<=p.2.val then f p.2.succ p.1+f p.1.castSucc p.2 else 0:=by
   intro f
   rw[show (∑ j:Fin (n+3),∑ i:Fin (n+2),f j i) =
    (∑ p:Fin (n+3)×Fin (n+2),f p.1 p.2) from
     (Fintype.sum_prod_type (fun p:Fin (n+3)×Fin (n+2)=>f p.1 p.2)).symm]
   let S1:Finset (Fin (n+3)×Fin (n+2)):=Finset.univ.filter (fun p=>p.2.val < p.1.val)
   let S2:Finset (Fin (n+3)×Fin (n+2)):=Finset.univ.filter (fun p=>p.1.val<=p.2.val)
   have l:(∑ p:Fin (n+3)×Fin (n+2),f p.1 p.2) =
    ∑ p∈S1,f p.1 p.2+∑ p∈S2,f p.1 p.2:=by
    rw[<- sum_union (Finset.disjoint_filter.mpr fun p _ h1 h2=>by omega)]
    congr 1;ext p;simp[lt_or_ge]
   rw[l]
   have h1:∑ p∈S1,f p.1 p.2 =
    ∑ p:Fin (n+2)×Fin (n+2),if p.1.val<=p.2.val then f p.2.succ p.1 else 0:=by
    rw[<- Finset.sum_filter]
    refine sum_bij (fun p hp=>(p.2,p.1.pred (by
     simp only[S1,mem_filter,Finset.mem_univ,true_and] at hp;intro h;rw[h] at hp;simp at hp))) ?_ ?_ ?_ ?_
    . intro p hp;simp only[S1,mem_filter,Finset.mem_univ,true_and] at hp ⊢;simp only[Fin.val_pred];omega
    . intro p1 hp1 p2 hp2 heq;simp only[Prod.mk.injEq] at heq
      exact iq (by simpa using ju Fin.succ heq.2) heq.1
    . intro q hq;simp only[mem_filter,Finset.mem_univ,true_and] at hq;refine⟨(q.2.succ,q.1),?_,?_⟩
      . simp only[S1,mem_filter,Finset.mem_univ,true_and,val_succ];omega
      . ext <;> simp
    . intro p _;simp
   have h2:∑ p∈S2,f p.1 p.2 =
    ∑ p:Fin (n+2)×Fin (n+2),if p.1.val<=p.2.val then f p.1.castSucc p.2 else 0:=by
    rw[<- Finset.sum_filter]
    refine sum_bij (fun p hp=>(p.1.castPred (by
     simp only[S2,mem_filter,Finset.mem_univ,true_and] at hp;intro h;rw[h] at hp;simp at hp;omega),p.2)) ?_ ?_ ?_ ?_
    . intro p hp;simp only[S2,mem_filter,Finset.mem_univ,true_and] at hp ⊢;simp only[Fin.coe_castPred];exact hp
    . intro p1 hp1 p2 hp2 heq;simp only[Prod.mk.injEq] at heq
      exact iq (by simpa using ju Fin.castSucc heq.1) heq.2
    . intro q hq;simp only[mem_filter,Finset.mem_univ,true_and] at hq;refine⟨(q.1.castSucc,q.2),?_,?_⟩
      . simp only[S2,mem_filter,Finset.mem_univ,true_and,val_castSucc];exact hq
      . ext <;> simp
    . intro p _;simp
   rw[h1,h2,<- sum_add_distrib]
   refine jN rfl fun p _ =>by split_ifs <;> simp
  rw[d];apply jO;intro p _;split_ifs with hle
  . rw[fv v hle,val_succ,val_castSucc,<- add_smul]
    have r:(-1:ℤ)^(p.2.val+1)*(-1:ℤ)^p.1.val +
     (-1:ℤ)^p.1.val*(-1:ℤ)^p.2.val=0:=by ring
    rw[r,zero_smul]
  . rfl
def fX {k:ℕ}:aZ k 0 →ₗ[ℤ] ℤ:=linearCombination ℤ fun _ =>(1:ℤ)
@[simp]
lemma affAug_single {k:ℕ} (v:aY k 0) :
 fX (single v 1)=1:=by
 simp[fX]
lemma fC {k:ℕ} (α:aZ k 1) :
 fX (a9 0 α)=0:=by
 induction α using jJ with
 | zero=>simp
 | add f g hf hg=>simp[map_add,hf,hg]
 | single v c =>
  rw[show single v c=c•single v 1 by simp,map_smul,map_smul]
  simp[sum_univ_two]
def cr {k:ℕ} (b:Δ k) (n:ℕ):aZ k n →ₗ[ℤ] aZ k (n+1):=lmapDomain ℤ ℤ (fun v:aY k n=>cons b v)
@[simp]
lemma affCone_single {k:ℕ} (b:Δ k) (n:ℕ) (v:aY k n) :
 cr b n (single v 1)=single (cons b v) 1:=by
 simp[cr]
lemma dw {k:ℕ} (b:Δ k) (n:ℕ) (α:aZ k n) :
 cr b n α=mapDomain (fun v:aY k n=>cons b v) α:=by
 rfl
lemma d4 {k n:ℕ} (b:Δ k) (v:aY k n) :
 bm 0 (cons b v)=v:=by
 ext i;simp[bm]
lemma fe {k n:ℕ} (b:Δ k) (v:aY k (n+1)) (i:Fin (n+2)) :
 bm i.succ (cons b v)=cons b (bm i v):=by
 ext j
 cases j using Fin.cases with
 | zero=>simp[bm]
 | succ t=>simp[bm,Fin.succ_succAbove_succ]
lemma ff {k:ℕ} (b:Δ k) (α:aZ k 0) :
 a9 0 (cr b 0 α)=α - fX α•single (fun _ =>b) 1:=by
 induction α using jJ with
 | zero=>simp
 | add f g hf hg=>simp[map_add,hf,hg,add_smul];abel
 | single v c =>
  rw[show single v c=c•single v 1 by simp,map_smul,map_smul,map_smul]
  have d:a9 0 (cr b 0 (single v 1)) =
   single v 1-single (fun _ =>b) 1:=by
   rw[affCone_single,affBdry_single,sum_univ_two,d4]
   have h1:bm 1 (cons b v)=(fun _:Fin 1=>b):=by funext i;simp[bm,eq_zero i]
   rw[h1];simp[sub_eq_add_neg]
  rw[d,affAug_single,smul_eq_mul,mul_one,smul_sub]
lemma c9 {k:ℕ} (b:Δ k) (n:ℕ) (α:aZ k (n+1)) :
 a9 (n+1) (cr b (n+1) α)=α - cr b n (a9 n α):=by
 induction α using jJ with
 | zero=>simp
 | add f g hf hg=>simp[map_add,hf,hg];abel
 | single v c =>
  rw[show single v c=c•single v 1 by simp,map_smul,map_smul,map_smul]
  have d:a9 (n+1) (cr b (n+1) (single v 1)) =
   single v 1-cr b n (a9 n (single v 1)):=by
   simp only[affCone_single,affBdry_single,map_sum,map_smul];rw[sum_univ_succ]
   simp only[val_zero,pow_zero,one_smul,d4,val_succ,pow_succ,mul_neg,je,neg_smul,sum_neg_distrib,fe];abel
  rw[d,smul_sub,<- map_smul]
def eQ {k n:ℕ} (v:aY k n):Δ k:=
 ⟨fun c=>(∑ i:Fin (n+1),v i c)/(n+1:ℝ),
  ⟨fun c=>jh (Finset.sum_nonneg fun i _ =>(v i).2.1 c) (by positivity),by
   rw[<- Finset.sum_div,sum_comm]
   have:∑ i:Fin (n+1),∑ c:Fin (k+1),v i c=(n+1:ℝ):=by simp[stdSimplex.sum_eq_one]
   rw[this,div_self (by positivity)]⟩⟩
def fK {k n:ℕ} (v:aY k n) (s:Δ n):Δ k:=
 ⟨fun c=>∑ i:Fin (n+1),s i*v i c,
  ⟨fun c=>Finset.sum_nonneg fun i _ =>jg (s.2.1 i) ((v i).2.1 c),by
   rw[sum_comm]
   simp_rw[<- mul_sum,stdSimplex.sum_eq_one,mul_one]
   exact s.2.2⟩⟩
def au {k n:ℕ} (v:aY k n):C(Δ n,Δ k):=
 ⟨fK v,by
  refine ii (ia fun c=>?_) _
  refine continuous_finsetSum _ fun i _ =>?_
  exact ((h7 i).comp hZ).mul h6⟩
lemma da {k n:ℕ} (v:aY k n) (i:Fin (n+1)) :
 au v (vertex i)=v i:=by
 ext c
 change ∑ j:Fin (n+1),(Pi.single i (1:ℝ):Fin (n+1)->ℝ) j*v j c=v i c;simp[Pi.single_apply]
lemma dx {n:ℕ} (i:Fin (n+2)) (s:Δ n) (j:Fin (n+2)) :
 an i s j=∑ u∈Finset.univ.filter (fun u:Fin (n+1)=>i.succAbove u=j),s u:=by
 change FunOnFinite.linearMap ℝ ℝ (succAbove i) s j=_;simp[FunOnFinite.linearMap_apply_apply]
lemma c3 {k n:ℕ} (v:aY k (n+1)) (i:Fin (n+2)) : (au v).comp (an i)=au (bm i v):=by
 ext s c
 change ∑ j:Fin (n+2),an i s j*v j c =
  ∑ t:Fin (n+1),s t*v (i.succAbove t) c
 rw[sum_univ_succAbove _ i]
 have d:an i s i=0:=by rw[dx];simp[succAbove_ne]
 rw[d,zero_mul,zero_add]
 refine jN rfl fun t _ =>?_
 congr 1;rw[dx]
 have:(Finset.univ.filter fun u:Fin (n+1)=>i.succAbove u=i.succAbove t)={t}:=by ext u;simp[succAbove_right_injective.eq_iff]
 rw[this,sum_singleton]
lemma eS {k1 k2 n:ℕ} (w:aY k1 k2) (v:aY k2 n) : (au w).comp (au v)=au (fun i=>au w (v i)):=by
 ext s c
 change ∑ j:Fin (k2+1),(∑ i:Fin (n+1),s i*v i j)*w j c =
  ∑ i:Fin (n+1),s i*(∑ j:Fin (k2+1),v i j*w j c)
 simp_rw[sum_mul,mul_sum,mul_assoc]
 exact sum_comm
def bn {X:Type} [g5 X] {k n:ℕ} (σ:C(Δ k,X)):aZ k n →ₗ[ℤ] SC X n:=linearCombination ℤ fun v=>single (σ.comp (au v)) (1:ℤ)
@[simp]
lemma evalAff_single {X:Type} [g5 X] {k n:ℕ} (σ:C(Δ k,X)) (v:aY k n) :
 bn σ (single v 1)=single (σ.comp (au v)) 1:=by
 simp[bn]
lemma dG {X:Type} [g5 X] {k n:ℕ} (σ:C(Δ k,X)) (α:aZ k (n+1)) :
 ak n (bn σ α)=bn σ (a9 n α):=by
 induction α using jJ with
 | zero=>simp
 | add f g hf hg=>simp[map_add,hf,hg]
 | single v c =>
  rw[show single v c=c•single v 1 by simp,map_smul,map_smul,map_smul,map_smul]
  congr 1;simp only[evalAff_single,bdry_single,affBdry_single,map_sum,map_smul]
  refine jN rfl fun i _ =>ju ((-1:ℤ)^i.val•·) ?_
  have hc:bb i (σ.comp (au v))=σ.comp (au (bm i v)):=by
   apply it;intro s;change σ ((au v).comp (an i) s)=σ (au (bm i v) s);rw[c3]
  rw[hc]
def dQ {k m n:ℕ} (w:aY k m):aZ m n →ₗ[ℤ] aZ k n:=lmapDomain ℤ ℤ (fun v i=>au w (v i))
@[simp]
lemma mapAff_single {k m n:ℕ} (w:aY k m) (v:aY m n) (c:ℤ) :
 dQ w (single v c)=single (fun i=>au w (v i)) c:=by
 simp[dQ]
lemma eF {X:Type} [g5 X] {k m n:ℕ} (σ:C(Δ k,X)) (w:aY k m) (α:aZ m n) :
 bn σ (dQ w α)=bn (σ.comp (au w)) α:=by
 induction α using jJ with
 | zero=>simp
 | add a b ha hb=>simp[map_add,ha,hb]
 | single v c =>
  rw[show single v c=c•single v 1 by simp,map_smul,map_smul,map_smul]
  simp only[mapAff_single,evalAff_single]
  have hc:σ.comp (au (fun i=>au w (v i))) =
   (σ.comp (au w)).comp (au v):=by
   apply it;intro s;change σ (au (fun i=>au w (v i)) s)=σ ((au w).comp (au v) s);rw[eS]
  rw[hc]
lemma ep {k m n:ℕ} (w:aY k m) (v:aY m n) :
 au w (eQ v)=eQ (fun i=>au w (v i)):=by
 ext c
 change ∑ j:Fin (m+1),((∑ i:Fin (n+1),v i j)/(n+1:ℝ))*w j c =
  (∑ i:Fin (n+1),∑ j:Fin (m+1),v i j*w j c)/(n+1:ℝ)
 simp_rw[div_mul_eq_mul_div,<- Finset.sum_div,sum_mul]
 congr 1;exact sum_comm
lemma eG {k m n:ℕ} (w:aY k m) (b:Δ m) (α:aZ m n) :
 dQ w (cr b n α)=cr (au w b) n (dQ w α):=by
 induction α using jJ with
 | zero=>simp
 | add a b ha hb=>simp[map_add,ha,hb]
 | single v c =>
  rw[show single v c=c•single v 1 by simp,map_smul,map_smul,map_smul]
  simp only[affCone_single,mapAff_single]
  have hv:(fun i=>au w (cons (α:=fun _ =>Δ m) b v i)) =
   cons (au w b) (fun i=>au w (v i)):=by
   funext i;cases i using Fin.cases <;> simp
  rw[hv,map_smul,affCone_single]
lemma eH {k m n:ℕ} (w:aY k m) (α:aZ m (n+1)) :
 dQ w (a9 n α)=a9 n (dQ w α):=by
 induction α using jJ with
 | zero=>simp
 | add a b ha hb=>simp[map_add,ha,hb]
 | single v c =>
  rw[show single v c=c•single v 1 by simp,map_smul,map_smul,map_smul]
  simp only[affBdry_single,mapAff_single,map_sum,map_smul];rfl
def cA {k:ℕ}:∀ n:ℕ,aZ k n →ₗ[ℤ] aZ k n
 | 0=>LinearMap.id
 | n+1 =>
  linearCombination ℤ fun v =>cr (eQ v) n (cA n (a9 n (single v 1)))
@[simp]
lemma affS_zero {k:ℕ} (α:aZ k 0):cA 0 α=α:=rfl
lemma bZ {k:ℕ} (n:ℕ) (v:aY k (n+1)) :
 cA (n+1) (single v 1) =
  cr (eQ v) n (cA n (a9 n (single v 1))):=by
 simp[cA]
lemma dH {k:ℕ}:∀(n:ℕ) (α:aZ k (n+1)),
 a9 n (cA (n+1) α)=cA n (a9 n α)
 | 0,α=>by
  induction α using jJ with
  | zero=>simp
  | add f g hf hg=>simp[map_add,hf,hg]
  | single v c =>
   rw[show single v c=c•single v 1 by simp,map_smul,map_smul,map_smul]
   congr 1;rw[bZ,ff,affS_zero,fC]
   simp
 | n+1,α=>by
  induction α using jJ with
  | zero=>simp
  | add f g hf hg=>simp[map_add,hf,hg]
  | single v c =>
   rw[show single v c=c•single v 1 by simp,map_smul,map_smul,map_smul]
   rw[bZ,c9,dH n,eo]
   simp
lemma eI {k m:ℕ} (w:aY k m):∀(n:ℕ) (α:aZ m n),
 dQ w (cA n α)=cA n (dQ w α)
 | 0,α=>rfl
 | n+1,α=>by
  induction α using jJ with
  | zero=>simp
  | add f g hf hg=>simp[map_add,hf,hg]
  | single v c =>
   rw[show single v c=c•single v 1 by simp,map_smul,map_smul,map_smul]
   rw[bZ,eG,eI w n,eH,mapAff_single,ep,jq,bZ]
def dR {k:ℕ}:∀ n:ℕ,aZ k n →ₗ[ℤ] aZ k (n+1)
 | 0=>0
 | n+1 =>
  linearCombination ℤ fun v =>
   cr (eQ v) (n+1)
    (single v 1-cA (n+1) (single v 1) -
     dR n (a9 n (single v 1)))
@[simp]
lemma affT_zero {k:ℕ} (α:aZ k 0):dR 0 α=0:=rfl
lemma cG {k:ℕ} (n:ℕ) (v:aY k (n+1)) :
 dR (n+1) (single v 1) =
  cr (eQ v) (n+1)
   (single v 1-cA (n+1) (single v 1) -
    dR n (a9 n (single v 1))):=by
 simp[dR]
lemma dS {k:ℕ}:∀(n:ℕ) (α:aZ k (n+1)),
 a9 (n+1) (dR (n+1) α)+dR n (a9 n α)=α - cA (n+1) α
 | 0,α=>by
  induction α using jJ with
  | zero=>simp
  | add f g hf hg =>
   simp only[map_add]
   calc _ =(a9 1 (dR 1 f)+dR 0 (a9 0 f)) +
            (a9 1 (dR 1 g)+dR 0 (a9 0 g)):=by abel
     _ =(f-cA 1 f)+(g-cA 1 g):=by rw[hf,hg]
     _ =_:=by abel
  | single v c =>
   rw[show single v c=c•single v 1 by simp,map_smul,map_smul,map_smul,jq,jq]
   simp only[affT_zero,cG,c9,dH,affS_zero,jp,map_zero,smul_zero,add_zero];rw[<- smul_sub];congr 1;abel
 | n+1,α=>by
  induction α using jJ with
  | zero=>simp
  | add f g hf hg =>
   simp only[map_add]
   calc _ =(a9 (n+1+1) (dR (n+1+1) f)+dR (n+1) (a9 (n+1) f)) +
            (a9 (n+1+1) (dR (n+1+1) g)+dR (n+1) (a9 (n+1) g)):=by abel
     _ =(f-cA (n+1+1) f)+(g-cA (n+1+1) g):=by rw[hf,hg]
     _ =_:=by abel
  | single v c =>
   rw[show single v c=c•single v 1 by simp,map_smul,map_smul,map_smul]
   have l:a9 (n+1)
    (single v 1-cA (n+2) (single v 1) -
     dR (n+1) (a9 (n+1) (single v 1)))=0:=by
    simp only[map_sub,dH]
    have ih:=dS n (a9 (n+1) (single v 1));rw[eo,map_zero,add_zero] at ih;rw[ih,sub_self]
   have d:=c9 (eQ v) (n+1)
    (single v 1-cA (n+2) (single v 1) -
     dR (n+1) (a9 (n+1) (single v 1)))
   rw[l,map_zero,sub_zero] at d;simp only[cG,d,map_smul];rw[<- smul_add,<- smul_sub];congr 1;abel
lemma ft {k m:ℕ} (w:aY k m):∀(n:ℕ) (α:aZ m n),
 dQ w (dR n α)=dR n (dQ w α)
 | 0,α=>by simp
 | n+1,α=>by
  induction α using jJ with
  | zero=>simp
  | add f g hf hg=>simp[map_add,hf,hg]
  | single v c =>
   rw[show single v c=c•single v 1 by simp,map_smul,map_smul,map_smul]
   rw[cG,eG,
    jp,jp,jp,mapAff_single,eI w (n+1),ft w n,
    eH,mapAff_single,ep,jq,cG,<- jp]
def dT (n:ℕ):aY n n:=vertex
lemma dl (n:ℕ):au (dT n)=ContinuousMap.id (Δ n):=by
 ext s c
 change ∑ i:Fin (n+1),s i*(Pi.single i (1:ℝ):Fin (n+1)->ℝ) c=s c;simp[Pi.single_apply]
def bf {X:Type} [g5 X] (n:ℕ):SC X n →ₗ[ℤ] SC X n:=linearCombination ℤ fun σ=>bn σ (cA n (single (dT n) 1))
def bJ {X:Type} [g5 X] (n:ℕ):SC X n →ₗ[ℤ] SC X (n+1):=linearCombination ℤ fun σ=>bn σ (dR n (single (dT n) 1))
@[simp]
lemma subdiv_single {X:Type} [g5 X] (n:ℕ) (σ:C(Δ n,X)) :
 bf n (single σ 1)=bn σ (cA n (single (dT n) 1)):=by
 simp[bf]
@[simp]
lemma subdivH_single {X:Type} [g5 X] (n:ℕ) (σ:C(Δ n,X)) :
 bJ n (single σ 1)=bn σ (dR n (single (dT n) 1)):=by
 simp[bJ]
lemma db {X:Type} [g5 X] {k n:ℕ} (σ:C(Δ k,X)) (α:aZ k n) :
 bf n (bn σ α)=bn σ (cA n α):=by
 induction α using jJ with
 | zero=>simp
 | add f g hf hg=>simp[map_add,hf,hg]
 | single v c =>
  rw[show single v c=c•single v 1 by simp,map_smul,map_smul,map_smul,map_smul]
  congr 1
  rw[show bf n (bn σ (single v 1)) =
   bn σ (cA n (single v 1)) by
   rw[evalAff_single,subdiv_single,<- eF,eI,mapAff_single]
   have hvv:(fun i=>au v (dT n i))=v:=funext fun i=>da v i
   rw[hvv]]
lemma er {X:Type} [g5 X] {k n:ℕ} (σ:C(Δ k,X)) (α:aZ k n) :
 bJ n (bn σ α)=bn σ (dR n α):=by
 induction α using jJ with
 | zero=>simp
 | add f g hf hg=>simp[map_add,hf,hg]
 | single v c =>
  rw[show single v c=c•single v 1 by simp,map_smul,map_smul,map_smul,map_smul]
  congr 1
  rw[show bJ n (bn σ (single v 1)) =
   bn σ (dR n (single v 1)) by
   rw[evalAff_single,subdivH_single,<- eF,ft,mapAff_single]
   have hvv:(fun i=>au v (dT n i))=v:=funext fun i=>da v i
   rw[hvv]]
lemma f3 {X:Type} [g5 X] (n:ℕ) (x:SC X (n+1)) :
 ak n (bf (n+1) x)=bf n (ak n x):=by
 induction x using jJ with
 | zero=>simp
 | add f g hf hg=>simp[map_add,hf,hg]
 | single σ c =>
  rw[show single σ c=c•single σ 1 by simp,map_smul,map_smul,map_smul,map_smul]
  congr 1
  have hσ:single σ 1=bn σ (single (dT (n+1)) 1):=by simp[dl]
  rw[hσ,db,dG,dH,dG,db]
lemma ew {X:Type} [g5 X] (n:ℕ) (x:SC X (n+1)) :
 ak (n+1) (bJ (n+1) x)+bJ n (ak n x)=x-bf (n+1) x:=by
 induction x using jJ with
 | zero=>simp
 | add f g hf hg =>
  simp only[map_add]
  calc _ =(ak (n+1) (bJ (n+1) f)+bJ n (ak n f)) +
           (ak (n+1) (bJ (n+1) g)+bJ n (ak n g)):=by abel
    _ =(f-bf (n+1) f)+(g-bf (n+1) g):=by rw[hf,hg]
    _ =_:=by abel
 | single σ c =>
  rw[show single σ c=c•single σ 1 by simp,map_smul,map_smul,map_smul,jq,jq,<- smul_add,<- smul_sub]
  congr 1
  have hσ:single σ 1=bn σ (single (dT (n+1)) 1):=by simp[dl]
  rw[hσ,er,dG,dG,er,db,<- map_add,dS,jp]
lemma eT {X:Type} [g5 X] {k n:ℕ} (σ:C(Δ k,X)) (m:ℕ) (α:aZ k n) : (bf n)^[m] (bn σ α)=bn σ ((cA n)^[m] α):=by
 induction m generalizing α with
 | zero=>rfl
 | succ m ih=>simp[Function.iterate_succ_apply,db,ih]
def c4 {k n:ℕ} (r:ℝ) (v:aY k n):Prop:=
 ∀ i j:Fin (n+1),dist (v i) (v j)<=r
lemma bq {k:ℕ} (x y:Δ k) {r:ℝ} (hr:0<=r) :
 dist x y<=r↔∀ c:Fin (k+1),|x c-y c|<=r:=by
 change dist (x:Fin (k+1)->ℝ) y<=r↔_;rw[dist_pi_le_iff hr];simp[dist_eq]
lemma eJ {k n:ℕ} {r:ℝ} (hr:0<=r) {v:aY k n} (hv:c4 r v) (s t:Δ n):dist (au v s) (au v t)<=r:=by
 rw[bq _ _ hr];intro c
 have h1:au v s c=∑ i:Fin (n+1),∑ j:Fin (n+1),s i*t j*v i c:=by
  change ∑ i:Fin (n+1),s i*v i c=_
  refine jN rfl fun i _ =>?_
  calc s i*v i c=s i*(∑ j:Fin (n+1),t j)*v i c:=by rw[stdSimplex.sum_eq_one t,mul_one]
    _ =∑ j:Fin (n+1),s i*t j*v i c:=by rw[mul_sum,sum_mul]
 have h2:au v t c=∑ i:Fin (n+1),∑ j:Fin (n+1),s i*t j*v j c:=by
  rw[sum_comm];change ∑ j:Fin (n+1),t j*v j c=_
  refine jN rfl fun j _ =>?_
  calc t j*v j c=(∑ i:Fin (n+1),s i)*t j*v j c:=by rw[stdSimplex.sum_eq_one s,one_mul]
    _ =∑ i:Fin (n+1),s i*t j*v j c:=by rw[sum_mul,sum_mul]
 rw[h1,h2,<- sum_sub_distrib]
 calc |∑ i:Fin (n+1),(∑ j:Fin (n+1),s i*t j*v i c -
         ∑ j:Fin (n+1),s i*t j*v j c)|
     <= ∑ i:Fin (n+1),|∑ j:Fin (n+1),s i*t j*(v i c-v j c)|:=by
       refine (jZ _ _).trans (le_of_eq ?_)
       refine jN rfl fun i _ =>ju abs ?_;rw[<- sum_sub_distrib]
       exact jN rfl fun j _ =>by ring
   _ <=∑ i:Fin (n+1),∑ j:Fin (n+1),s i*t j*r:=by
       refine kE fun i _ =>(jZ _ _).trans ?_
       refine kE fun j _ =>?_
       rw[abs_mul,abs_of_nonneg (show 0<=s i*t j from mul_nonneg (s.2.1 i) (t.2.1 j))];exact mul_le_mul_of_nonneg_left ((bq _ _ hr).mp (hv i j) c)
         (jg (s.2.1 i) (t.2.1 j))
   _ =r:=by
       calc ∑ i:Fin (n+1),∑ j:Fin (n+1),s i*t j*r
           = ∑ i:Fin (n+1),s i*((∑ j:Fin (n+1),t j)*r):=by
             refine jN rfl fun i _ =>?_;rw[sum_mul,mul_sum]
             exact jN rfl fun j _ =>by ring
         _ =(∑ i:Fin (n+1),s i)*r:=by rw[stdSimplex.sum_eq_one t,one_mul,sum_mul]
         _ =r:=by rw[stdSimplex.sum_eq_one s,one_mul]
lemma eW {k n:ℕ} {r:ℝ} (hr:0<=r) {v:aY k n} (hv:c4 r v) (i:Fin (n+1)):dist (eQ v) (v i)<=((n:ℝ)/(n+1:ℝ))*r:=by
 rw[bq _ _ (by positivity)]
 intro c
 have heq:eQ v c-v i c=(∑ j:Fin (n+1),(v j c-v i c))/(n+1:ℝ):=by
  rw[sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div,cast_add,cast_one,mul_div_cancel_left₀ _ (by positivity)]
  rfl
 rw[heq,abs_div,abs_of_pos (show (0:ℝ) < n+1 by positivity)]
 calc |∑ j:Fin (n+1),(v j c-v i c)| / (n+1:ℝ)
     <= (∑ j:Fin (n+1),|v j c-v i c|)/(n+1:ℝ):=
       div_le_div_of_nonneg_right (jZ _ _) (by positivity)
   _ <=((n:ℝ)*r)/(n+1:ℝ):=by
       refine div_le_div_of_nonneg_right ?_ (by positivity)
       rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ i)];simp only[sub_self,abs_zero,zero_add]
       calc ∑ j∈Finset.univ.erase i,|v j c-v i c|
           <= ∑ _j∈Finset.univ.erase i,r:=kE fun j _ =>(bq _ _ hr).mp (hv j i) c
         _ =(n:ℝ)*r:=by
             rw[sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul]
             simp
   _ =((n:ℝ)/(n+1:ℝ))*r:=by ring
lemma cK {k:ℕ} :
 ∀(n:ℕ) (v:aY k n) (w:aY k n),
  w∈(cA n (single v 1)).support ->
  ∀ j:Fin (n+1),∃ s:Δ n,au v s=w j
 | 0,v,w,hw,j=>by
  rw[affS_zero] at hw
  have heq:w=v:=Finset.mem_singleton.mp (kK hw);subst heq;exact⟨vertex j,da w j⟩
 | n+1,v,w,hw,j=>by
  rw[bZ,affBdry_single,map_sum,map_sum] at hw
  have ⟨i,_,hwi⟩:=Finset.mem_biUnion.mp (kJ hw);rw[map_smul,map_smul] at hwi
  have d:=kL hwi;rw[dw] at d;obtain⟨w',hw',rfl⟩:=aR d
  cases j using Fin.cases with
  | zero =>
   refine⟨stdSimplex.barycenter,?_⟩
   ext c
   rw[cons_zero]
   change ∑ j:Fin (n+2),(stdSimplex.barycenter:Δ (n+1)) j*v j c =
    (∑ j:Fin (n+2),v j c)/((n+1:ℕ)+1:ℝ)
   have hb:∀ j:Fin (n+2),(stdSimplex.barycenter:Δ (n+1)) j=((n+1:ℕ)+1:ℝ)⁻¹:=by
    intro j;change (stdSimplex.barycenter:stdSimplex ℝ (Fin (n+2))).val j=_;rw[stdSimplex.barycenter_apply,Fintype.card_fin];push_cast;ring
   simp_rw[hb,<- mul_sum,div_eq_inv_mul]
  | succ t =>
   obtain⟨s,hs⟩:=cK n (bm i v) w' hw' t
   refine⟨an i s,?_⟩;change (au v).comp (an i) s=w' t;rw[c3,hs]
lemma fg {k:ℕ} :
 ∀(n:ℕ) {r:ℝ} (_hr:0<=r) (v:aY k n) (_hv:c4 r v)
  (w:aY k n),w∈(cA n (single v 1)).support ->
  c4 (((n:ℝ)/(n+1:ℝ))*r) w
 | 0,r,hr,v,hv,w,hw=>by
  rw[affS_zero] at hw
  have heq:w=v:=Finset.mem_singleton.mp (kK hw);intro i j;rw[eq_zero i,eq_zero j]
  simp
 | n+1,r,hr,v,hv,w,hw=>by
  have hmem:=hw;rw[bZ,affBdry_single,map_sum,map_sum] at hw;obtain⟨i,_,hwi⟩:=Finset.mem_biUnion.mp (kJ hw)
  rw[map_smul,map_smul] at hwi
  have l:=kL hwi;rw[dw] at l;obtain⟨w',hw',rfl⟩:=aR l
  have q:c4 r (bm i v):=fun a b=>hv (i.succAbove a) (i.succAbove b)
  have D:=fg n hr (bm i v) q w' hw'
  have d:(n:ℝ)/(n+1:ℝ)<=((n+1:ℕ):ℝ)/((n+1:ℕ)+1:ℝ):=by
   rw[div_le_div_iff₀ (by positivity) (by positivity)]
   push_cast;nlinarith
  have B:∀ j:Fin (n+1),dist (eQ v) (w' j)<=(((n+1:ℕ):ℝ)/((n+1:ℕ)+1:ℝ))*r:=by
   intro j;obtain⟨s,hs⟩:=cK n (bm i v) w' hw' j;rw[<- hs]
   have A:dist (eQ v) (au (bm i v) s) <=
    (((n+1:ℕ):ℝ)/((n+1:ℕ)+1:ℝ))*r:=by
    rw[bq _ _ (by positivity)]
    intro c
    have heq:eQ v c-au (bm i v) s c =
     ∑ t:Fin (n+1),s t*(eQ v c-bm i v t c):=by
     change eQ v c - ∑ t:Fin (n+1),s t*bm i v t c=_
     simp_rw[mul_sub]
     rw[sum_sub_distrib,<- sum_mul,stdSimplex.sum_eq_one s,one_mul]
    rw[heq]
    calc |∑ t:Fin (n+1),s t*(eQ v c-bm i v t c)|
        <= ∑ t:Fin (n+1),|s t*(eQ v c-bm i v t c)|:=jZ _ _
      _ <=∑ t:Fin (n+1),s t*((((n+1:ℕ):ℝ)/((n+1:ℕ)+1:ℝ))*r):=by
          refine kE fun t _ =>?_
          rw[abs_mul,abs_of_nonneg (show 0<=s t from s.2.1 t)];exact mul_le_mul_of_nonneg_left
            ((bq _ _ (by positivity)).mp (eW hr hv (i.succAbove t)) c)
            (s.2.1 t)
      _ =(((n+1:ℕ):ℝ)/((n+1:ℕ)+1:ℝ))*r:=by rw[<- sum_mul,stdSimplex.sum_eq_one s,one_mul]
   exact A
  intro a b
  cases a using Fin.cases with
  | zero =>
   cases b using Fin.cases with
   | zero=>simp;positivity
   | succ t=>exact B t
  | succ s =>
   cases b using Fin.cases with
   | zero=>rw[dist_comm];exact B s
   | succ t=>exact (D s t).trans (mul_le_mul_of_nonneg_right d hr)
lemma fh {k n:ℕ} (m:ℕ) {r:ℝ} (hr:0<=r) (v:aY k n) (hv:c4 r v) (w:aY k n) (hw:w∈((cA n)^[m] (single v 1)).support) :
 c4 (((n:ℝ)/(n+1:ℝ))^m*r) w:=by
 induction m generalizing w with
 | zero =>
  rw[Function.iterate_zero_apply] at hw
  have heq:w=v:=Finset.mem_singleton.mp (kK hw);subst heq
  simpa using hv
 | succ m ih =>
  rw[iterate_succ_apply'] at hw
  have c:cA n ((cA n)^[m] (single v 1)) =
   ∑ u∈((cA n)^[m] (single v 1)).support,
    ((cA n)^[m] (single v 1) u)•cA n (single u 1):=by
   conv_lhs=>rw[<- sum_single ((cA n)^[m] (single v 1))]
   simp only[Finsupp.sum,map_sum];congr 1;ext u
   rw[show single u ((cA n)^[m] (single v 1) u) =
    ((cA n)^[m] (single v 1) u)•single u 1 by simp,jq]
  rw[c] at hw;obtain⟨u,hu,hwu⟩:=Finset.mem_biUnion.mp (kJ hw)
  have l:=kL hwu
  have q:=ih u hu
  have d:=fg n (by positivity) u q w l
  simpa only [pow_succ',mul_assoc] using d
lemma ei {n:ℕ} {δ:ℝ} (hδ:0 < δ) :
 ∃ m:ℕ,∀ w∈((cA n)^[m] (single (dT n) 1)).support,
  ∀ s t:Δ n,dist (au w s) (au w t) < δ:=by
 have hlt:((n:ℝ)/(n+1:ℝ)) < 1:=by rw[div_lt_one (by positivity)];linarith
 have hnn:0<=((n:ℝ)/(n+1:ℝ)):=by positivity
 obtain⟨m,hm⟩:=exists_pow_lt_of_lt_one hδ hlt
 refine⟨m,fun w hw s t=>?_⟩
 have l:c4 1 (dT n):=fun i j=>by
  rw[bq _ _ zero_le_one];intro c;simp only[dT,stdSimplex.vertex_coe,Pi.single_apply];split_ifs <;> norm_num
 have d:=fh m zero_le_one (dT n) l w hw;rw[mul_one] at d
 exact (eJ (by positivity) d s t).trans_lt hm
def ej {X:Type} [g5 X] (U V:Set X) {n:ℕ} (σ:C(Δ n,X)):Prop:=range σ⊆U∨range σ⊆V
def aI {X:Type} [g5 X] (U V:Set X) (n:ℕ) (x:SC X n):Prop:=
 ∀ σ∈x.support,ej U V σ
lemma ek {X:Type} [g5 X] {U V:Set X} {m n:ℕ} {σ:C(Δ m,X)} (h:ej U V σ) (f:C(Δ n,Δ m)):ej U V (σ.comp f):=by
 rcases h with hU | hV
 . exact jH fun _ ⟨s,hs⟩=>hU ⟨f s,hs⟩
 . exact jI fun _ ⟨s,hs⟩=>hV ⟨f s,hs⟩
lemma dc {X:Type} [g5 X] (U V:Set X) (n:ℕ):aI U V n 0:=by intro σ hσ;simp at hσ
lemma dm {X:Type} [g5 X] {U V:Set X} {n:ℕ} {x y:SC X n} (hx:aI U V n x) (hy:aI U V n y) :
 aI U V n (x+y):=by
 classical
 intro σ hσ;rcases iv.mp (support_add hσ) with h | h
 . exact hx σ h
 . exact hy σ h
lemma bP {X:Type} [g5 X] {U V:Set X} {n:ℕ} (c:ℤ) {x:SC X n} (hx:aI U V n x):aI U V n (c•x):=
 fun σ hσ=>hx σ (kL hσ)
lemma ce {X ι:Type} [g5 X] {U V:Set X} {n:ℕ} (s:Finset ι) (f:ι->SC X n) (hf:∀ i∈s,aI U V n (f i)):aI U V n (∑ i∈s,f i):=by
 classical
 intro σ hσ;obtain⟨i,hi,hσi⟩:=Finset.mem_biUnion.mp (kJ hσ);exact hf i hi σ hσi
lemma dy {X:Type} [g5 X] {U V:Set X} {k n:ℕ} {σ:C(Δ k,X)} (hσ:ej U V σ) (α:aZ k n):aI U V n (bn σ α):=by
 induction α using jJ with
 | zero=>simp[dc]
 | add f g hf hg=>rw[map_add];exact dm hf hg
 | single v c =>
  rw[show single v c=c•single v 1 by simp,map_smul,evalAff_single]
  refine bP c fun τ hτ=>?_
  have heq:τ=σ.comp (au v):=Finset.mem_singleton.mp (kK hτ);subst heq;exact ek hσ (au v)
lemma eX {X:Type} [g5 X] {U V:Set X} {n:ℕ} {x:SC X n} (hx:aI U V n x):aI U V n (bf n x):=by
 rw[show bf n x=bf n (Finsupp.sum x single) by rw[sum_single]]
 rw[Finsupp.sum,map_sum]
 refine ce _ _ fun σ hσ=>?_
 rw[show single σ (x σ)=(x σ)•single σ 1 by simp,map_smul,subdiv_single]
 exact bP _ (dy (hx σ hσ) _)
lemma b6 {X:Type} [g5 X] {U V:Set X} {n:ℕ} (m:ℕ) {x:SC X n} (hx:aI U V n x):aI U V n ((bf n)^[m] x):=by
 induction m with
 | zero=>exact hx
 | succ m ih=>rw[iterate_succ_apply'];exact eX ih
lemma eK {X:Type} [g5 X] {U V:Set X} {n:ℕ} {x:SC X n} (hx:aI U V n x):aI U V (n+1) (bJ n x):=by
 rw[show bJ n x=bJ n (Finsupp.sum x single) by rw[sum_single]]
 rw[Finsupp.sum,map_sum]
 refine ce _ _ fun σ hσ=>?_
 rw[show single σ (x σ)=(x σ)•single σ 1 by simp,map_smul,subdivH_single]
 exact bP _ (dy (hx σ hσ) _)
lemma eY {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (d:U∪V=univ) {n:ℕ} (σ:C(Δ n,X)) :
 ∃ m:ℕ,aI U V n ((bf n)^[m] (single σ 1)):=by
 have hc:∀ s:Δ n,∃ i:Bool,s∈if i then σ⁻¹' U else σ⁻¹' V:=by
  intro s
  have l:σ s∈U∪V:=d▸iJ _;rcases l with hs | hs
  . exact⟨true,hs⟩
  . exact⟨false,hs⟩
 have c:∀ i:Bool,IsOpen (if i then σ⁻¹' U else σ⁻¹' V):=by
  intro i;cases i
  . exact hV.preimage σ.continuous
  . exact hU.preimage σ.continuous
 obtain⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric iX c
  (fun s _ =>iK.mpr (hc s))
 obtain⟨m,hm⟩:=ei (n:=n) hδ
 refine⟨m,?_⟩
 have hσ:single σ 1=bn σ (single (dT n) 1):=by simp[dl]
 rw[hσ,eT]
 set α:=(cA n)^[m] (single (dT n) 1)
 rw[show bn σ α=bn σ (Finsupp.sum α single) by rw[sum_single]]
 rw[Finsupp.sum,map_sum]
 refine ce _ _ fun w hw=>?_
 rw[show single w (α w)=(α w)•single w 1 by simp,map_smul,evalAff_single]
 refine bP _ fun τ hτ=>?_
 have heq:=Finset.mem_singleton.mp (kK hτ);subst heq
 let s0:Δ n:=vertex 0;obtain⟨i,hi⟩:=hleb (au w s0) (iJ _)
 have hsub:range (au w)⊆Metric.ball (au w s0) δ:=by
  rintro _ ⟨t,rfl⟩;exact hm w hw t s0
 cases i
 . exact jI fun _ ⟨t,ht⟩=>ht▸hi (hsub ⟨t,rfl⟩)
 . exact jH fun _ ⟨t,ht⟩=>ht▸hi (hsub ⟨t,rfl⟩)
def bA {X:Type} [g5 X] (U V:Set X):∀ {n:ℕ},C(Δ n,X)->ℕ->Prop
 | 0,_,_ =>True
 | n+1,σ,m =>
  aI U V (n+1) ((bf (n+1))^[m] (single σ 1)) ∧
  ∀ i:Fin (n+2),bA U V (bb i σ) m
lemma dh {X:Type} [g5 X] {U V:Set X} :
 ∀ {n:ℕ} {σ:C(Δ n,X)} {m1 m2:ℕ},m1<=m2 ->
  bA U V σ m1->bA U V σ m2
 | 0,_,_,_,_,_ =>trivial
 | n+1,σ,m1,m2,hle,⟨hs,hf⟩=>by
  refine⟨?_,fun i=>dh hle (hf i)⟩
  have heq:m2=(m2-m1)+m1:=by omega
  rw[heq,iterate_add_apply];exact b6 (m2-m1) hs
lemma cy {X:Type} [g5 X] {U V:Set X} :
 ∀ {n:ℕ} {σ:C(Δ n,X)},ej U V σ->bA U V σ 0
 | 0,_,_ =>trivial
 | n+1,σ,hσ =>
  ⟨by
   simp only[Function.iterate_zero_apply];intro τ hτ
   have heq:=Finset.mem_singleton.mp (kK hτ);exact heq▸hσ,
   fun i=>cy (ek hσ (an i))⟩
lemma cf {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) :
 ∀ {n:ℕ} (σ:C(Δ n,X)),∃ m:ℕ,bA U V σ m
 | 0,_ =>⟨0,trivial⟩
 | n+1,σ=>by
  obtain⟨m0,hm0⟩:=eY hU hV c σ
  have d:∀ i:Fin (n+2),∃ m:ℕ,bA U V (bb i σ) m:=
   fun i=>cf hU hV c (bb i σ)
  choose mf hmf using d
  let M:=max m0 (Finset.univ.sup mf)
  refine⟨M,?_,fun i=>dh ?_ (hmf i)⟩
  . have heq:M=(M-m0)+m0:=by omega
    rw[heq,iterate_add_apply];exact b6 (M-m0) hm0
  . exact (Finset.le_sup (g9 i)).trans (le_max_right _ _)
def el {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) {n:ℕ} (σ:C(Δ n,X)):ℕ:=by
 classical
 exact Nat.find (cf hU hV c σ)
lemma eM {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) {n:ℕ} (σ:C(Δ n,X)) :
 bA U V σ (el hU hV c σ):=by
 classical
 exact Nat.find_spec (cf hU hV c σ)
lemma dd {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) {n:ℕ} {σ:C(Δ n,X)} (hσ:ej U V σ) :
 el hU hV c σ=0:=by
 classical
 exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (cy hσ))
lemma es {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) (σ:C(Δ 0,X)) :
 el hU hV c σ=0:=by
 classical
 exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (show bA U V σ 0 from trivial))
lemma fD {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) {n:ℕ} (σ:C(Δ (n+1),X)) (i:Fin (n+2)) :
 el hU hV c (bb i σ)<=el hU hV c σ:=by
 classical
 exact Nat.find_min' _ ((eM hU hV c σ).2 i)
def fb {X:Type} [g5 X] (m n:ℕ):SC X n →ₗ[ℤ] SC X (n+1):=∑ j∈Finset.range m,(bJ n).comp ((bf n)^j)
@[simp]
lemma DOp_zero {X:Type} [g5 X] (n:ℕ):fb (X:=X) 0 n=0:=by simp[fb]
lemma fp {X:Type} [g5 X] (n j:ℕ) (x:SC X n) : ((bf n)^j) x=(bf n)^[j] x:=by
 induction j generalizing x with
 | zero=>rfl
 | succ j ih =>
  rw[pow_succ',Module.End.mul_apply,ih,iterate_succ_apply']
lemma fQ {X:Type} [g5 X] (m n:ℕ) (x:SC X n) :
 fb m n x=∑ j∈Finset.range m,bJ n ((bf n)^[j] x):=by
 simp[fb,LinearMap.sum_apply,fp]
lemma fE {X:Type} [g5 X] (m n:ℕ) (x:SC X n) :
 fb (m+1) n x=fb m n x+bJ n ((bf n)^[m] x):=by
 simp[fQ,sum_range_succ]
lemma fq {X:Type} [g5 X] (m n:ℕ) (x:SC X (n+1)) :
 ak n ((bf (n+1))^[m] x)=(bf n)^[m] (ak n x):=by
 induction m with
 | zero=>rfl
 | succ m ih =>
  rw[iterate_succ_apply',f3,ih,iterate_succ_apply']
lemma fL {X:Type} [g5 X] (m n:ℕ) (x:SC X (n+1)) :
 ak (n+1) (fb m (n+1) x)+fb m n (ak n x)=x-(bf (n+1))^[m] x:=by
 induction m with
 | zero=>simp[DOp_zero]
 | succ m ih =>
  rw[fE,fE,map_add]
  have c:=ew n ((bf (n+1))^[m] x);rw[fq] at c
  calc ak (n+1) (fb m (n+1) x)+ak (n+1) (bJ (n+1) ((bf (n+1))^[m] x)) +
          (fb m n (ak n x)+bJ n ((bf n)^[m] (ak n x)))
      = (ak (n+1) (fb m (n+1) x)+fb m n (ak n x)) +
          (ak (n+1) (bJ (n+1) ((bf (n+1))^[m] x)) +
            bJ n ((bf n)^[m] (ak n x))):=by abel
    _ =(x-(bf (n+1))^[m] x) +
          ((bf (n+1))^[m] x-bf (n+1) ((bf (n+1))^[m] x)):=by rw[ih,c]
    _ =x-(bf (n+1))^[m+1] x:=by rw[iterate_succ_apply'];abel
lemma e4 {X:Type} [g5 X] {U V:Set X} {n:ℕ} {m1 m2:ℕ} (hle:m1<=m2) {x:SC X n} (hx:aI U V n ((bf n)^[m1] x)) :
 aI U V (n+1) (fb m2 n x-fb m1 n x):=by
 induction m2 with
 | zero =>
  have:m1=0:=by omega
  subst this;simp[dc]
 | succ m2 ih =>
  by_cases h:m1=m2+1
  . subst h;simp[dc]
  . have c:m1<=m2:=by omega
    have heq:fb (m2+1) n x-fb m1 n x =
     (fb m2 n x-fb m1 n x)+bJ n ((bf n)^[m2] x):=by
     rw[fE];abel
    rw[heq];refine dm (ih c) (eK ?_)
    have hm:m2=(m2-m1)+m1:=by omega
    rw[hm,iterate_add_apply];exact b6 (m2-m1) hx
def dn {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) (n:ℕ):SC X n →ₗ[ℤ] SC X (n+1):=linearCombination ℤ fun σ =>fb (el hU hV c σ) n (single σ 1)
@[simp]
lemma Drho_single {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) (n:ℕ) (σ:C(Δ n,X)) :
 dn hU hV c n (single σ 1) =
  fb (el hU hV c σ) n (single σ 1):=by
 simp[dn]
lemma fi {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (d:U∪V=univ) (x:SC X 0) :
 dn hU hV d 0 x=0:=by
 induction x using jJ with
 | zero=>simp
 | add f g hf hg=>simp[map_add,hf,hg]
 | single σ c =>
  rw[show single σ c=c•single σ 1 by simp,map_smul,Drho_single,es,DOp_zero]
  simp
def dI {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ):∀ n:ℕ,SC X n →ₗ[ℤ] SC X n
 | 0=>LinearMap.id
 | n+1=>LinearMap.id-(ak (n+1)).comp (dn hU hV c (n+1)) -
  (dn hU hV c n).comp (ak n)
lemma ef {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) (n:ℕ) (x:SC X (n+1)) :
 ak n (dI hU hV c (n+1) x)=dI hU hV c n (ak n x):=by
 cases n with
 | zero =>
  simp[dI,bO,fi]
 | succ n =>
  simp[dI,map_sub,bO]
lemma cD {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) (n:ℕ) {x:SC X n} (hx:aI U V n x) :
 dI hU hV c n x=x:=by
 cases n with
 | zero=>rfl
 | succ n =>
  have d:dn hU hV c (n+1) x=0:=by
   conv_lhs=>rw[<- sum_single x]
   rw[Finsupp.sum,map_sum]
   refine jO fun σ hσ=>?_
   rw[show single σ (x σ)=(x σ)•single σ 1 by simp,map_smul,Drho_single,dd hU hV c (hx σ hσ),DOp_zero]
   simp
  have l:dn hU hV c n (ak n x)=0:=by
   conv_lhs=>rw[<- sum_single x]
   rw[Finsupp.sum,map_sum,map_sum]
   refine jO fun σ hσ=>?_
   rw[show single σ (x σ)=(x σ)•single σ 1 by simp,map_smul,map_smul,bdry_single,map_sum]
   simp only[map_smul,Drho_single]
   have h0:∀ i:Fin (n+2),el hU hV c (bb i σ)=0:=
    fun i=>dd hU hV c (ek (hx σ hσ) (an i))
   simp[h0,DOp_zero]
  simp[dI,d,l]
lemma bE {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) (n:ℕ) (x:SC X n) :
 aI U V n (dI hU hV c n x):=by
 cases n with
 | zero =>
  intro σ _
  have l:σ (vertex 0)∈U∪V:=c▸iJ _;rcases l with h | h
  . exact jH fun _ ⟨s,hs⟩=>by
     have:s=vertex 0:=hI _ _
     rwa[<- hs,this]
  . exact jI fun _ ⟨s,hs⟩=>by
     have:s=vertex 0:=hI _ _
     rwa[<- hs,this]
 | succ n =>
  rw[show dI hU hV c (n+1) x=dI hU hV c (n+1) (Finsupp.sum x single) by rw[sum_single]]
  rw[Finsupp.sum,map_sum]
  refine ce _ _ fun σ _ =>?_
  rw[show single σ (x σ)=(x σ)•single σ 1 by simp,map_smul]
  refine bP _ ?_;rw[show dI hU hV c (n+1) (single σ 1)=_ from rfl]
  let m:=el hU hV c σ
  have q:=eM hU hV c σ
  have heq:dI hU hV c (n+1) (single σ 1) =
   (bf (n+1))^[m] (single σ 1) +
   (fb m n (ak n (single σ 1))-dn hU hV c n (ak n (single σ 1))):=by
   simp only[dI,LinearMap.sub_apply,id_apply,LinearMap.comp_apply,Drho_single]
   have r:=fL m n (single σ 1)
   have:single σ 1-ak (n+1) (fb m (n+1) (single σ 1)) =
    (bf (n+1))^[m] (single σ 1)+fb m n (ak n (single σ 1)):=by
    calc single σ 1-ak (n+1) (fb m (n+1) (single σ 1))
        = (ak (n+1) (fb m (n+1) (single σ 1))+fb m n (ak n (single σ 1)) +
            (bf (n+1))^[m] (single σ 1))-ak (n+1) (fb m (n+1) (single σ 1)):=by
          rw[r];abel
      _ =_:=by abel
   calc _ =(single σ 1-ak (n+1) (fb m (n+1) (single σ 1))) -
             dn hU hV c n (ak n (single σ 1)):=rfl
     _ =_:=by rw[this];abel
  rw[heq];refine dm q.1 ?_;rw[bdry_single,map_sum,map_sum,<- sum_sub_distrib]
  refine ce _ _ fun i _ =>?_
  rw[map_smul,map_smul,<- smul_sub,Drho_single];refine bP _ ?_
  cases n with
  | zero =>
   have:∀(τ:C(Δ 0,X)),aI U V 1 (fb m 0 (single τ 1)):=by
    intro τ
    have hτ:ej U V τ:=by
     have l:τ (vertex 0)∈U∪V:=c▸iJ _;rcases l with h | h
     . exact jH fun _ ⟨s,hs⟩=>by rw[<- hs,show s=vertex 0 from Subsingleton.elim _ _];exact h
     . exact jI fun _ ⟨s,hs⟩=>by rw[<- hs,show s=vertex 0 from Subsingleton.elim _ _];exact h
    have d:aI U V 0 (single τ 1):=by
     intro ρ hρ
     have heq:=Finset.mem_singleton.mp (kK hρ);exact heq▸hτ
    have hsub:=e4 (zero_le m) d;rwa[DOp_zero,LinearMap.zero_apply,sub_zero] at hsub
   simpa[es hU hV c (bb i σ),DOp_zero] using this (bb i σ)
  | succ n' =>
   exact e4 (fD hU hV c σ i) (eM hU hV c (bb i σ)).1
def aN {X:Type} [g5 X] (U:Set X):C(↥U,X):=⟨Subtype.val,hZ⟩
lemma bB {X:Type} [g5 X] {U V:Set X} {n:ℕ} {z:SC X n} (hz:aI U V n z) :
 ∃(a:SC ↥U n) (b:SC ↥V n),
  Q (aN U) n a+Q (aN V) n b=z:=by
 classical
 have c:∀(S:Set X) (σ:C(Δ n,X)),range σ⊆S ->
  ∃ τ:C(Δ n,↥S),(aN S).comp τ=σ:=
  fun S σ hσ=>⟨⟨fun s=>⟨σ s,hσ ⟨s,rfl⟩⟩,σ.continuous.subtype_mk _⟩,rfl⟩
 let AU:Finset C(Δ n,X):=z.support.filter (fun σ=>range σ⊆U)
 let AV:Finset C(Δ n,X):=z.support.filter (fun σ=>¬ range σ⊆U)
 have l:∀ σ∈AU,∃ τ:C(Δ n,↥U),(aN U).comp τ=σ:=
  fun σ hσ=>c U σ (kj.mp hσ).2
 have q:∀ σ∈AV,∃ τ:C(Δ n,↥V),(aN V).comp τ=σ:=fun σ hσ=>by
  have ⟨hm,hnu⟩:=kj.mp hσ;exact c V σ ((hz σ hm).resolve_left hnu)
 choose τU hτU using l
 choose τV hτV using q
 refine⟨∑ σ:AU,single (τU σ.1 σ.2) (z σ.1),∑ σ:AV,single (τV σ.1 σ.2) (z σ.1),?_⟩;simp only[map_sum,pushSC_single,hτU,hτV]
 rw[Finset.sum_coe_sort AU (fun σ=>single σ (z σ)),
  Finset.sum_coe_sort AV (fun σ=>single σ (z σ)),
  <- sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2=>h2 h1)]
 have d:AU∪AV=z.support:=by
  ext σ;simp only[AU,AV,Finset.mem_union,mem_filter]
  constructor
  . rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
  . intro h;by_cases hu:range σ⊆U
    . exact jH ⟨h,hu⟩
    . exact jI ⟨h,hu⟩
 rw[d];exact sum_single z
lemma dW {X:Type} [g5 X] {U V:Set X} {n:ℕ} {a:SC ↥U n} {b:SC ↥V n} (heq:Q (aN U) n a=Q (aN V) n b) :
 ∃ u:SC ↥(U∩V) n,
  Q ⟨inclusion Set.inter_subset_left,ib Set.inter_subset_left⟩ n u=a:=by
 let incUV:C(↥(U∩V),↥U):=⟨inclusion Set.inter_subset_left,ib Set.inter_subset_left⟩
 have c:∀ σ∈a.support,range ((aN U).comp σ)⊆V:=by
  intro σ hσ
  have h1:(aN U).comp σ∈(Q (aN U) n a).support:=by
   have:(Q (aN U) n a) ((aN U).comp σ)=a σ:=by
    simpa[Q] using kh
     (fun σ₁ σ₂ h=>by apply it;intro s;exact ip (is h s)) a σ
   exact kn.mpr (this▸kn.mp hσ)
  rw[heq] at h1;obtain⟨τ,hτ,hcomp⟩:=aR h1;rintro _ ⟨s,rfl⟩
  have hs:(τ s).val=(σ s).val:=is hcomp s;change (σ s).val∈V;exact hs▸(τ s).2
 have d:∀ σ:a.support,∃ w:C(Δ n,↥(U∩V)),incUV.comp w=σ.1:=by
  rintro⟨σ,hσ⟩
  refine⟨⟨fun s=>⟨(σ s).val,⟨(σ s).2,c σ hσ ⟨s,rfl⟩⟩⟩,(hZ.comp σ.continuous).subtype_mk _⟩,?_⟩
  apply it;intro s;rfl
 choose w hw using d
 refine⟨∑ σ:a.support,single (w σ) (a σ.1),?_⟩;simp only[map_sum,pushSC_single]
 have l:∑ x:a.support,single (incUV.comp (w x)) (a x.1) =
  ∑ x:a.support,single x.1 (a x.1):=
  jN rfl fun x _ =>by rw[hw x]
 change ∑ x:a.support,single (incUV.comp (w x)) (a x.1)=a;rw[l];exact (Finset.sum_coe_sort a.support (fun σ=>single σ (a σ))).trans (sum_single a)
def aF {X:Type} [g5 X] (A:Set X) {n:ℕ} (x:SC X n):Prop:=
 ∀ σ∈x.support,hX σ⊆A
lemma aB {X:Type} [g5 X] (A:Set X) (n:ℕ):aF A (0:SC X n):=by intro σ hσ;simp at hσ
lemma dp {X:Type} [g5 X] {A:Set X} {n:ℕ} {x y:SC X n} (hx:aF A x) (hy:aF A y):aF A (x+y):=by
 classical
 intro σ hσ;rcases iv.mp (support_add hσ) with h | h <;> [exact hx σ h;exact hy σ h]
lemma br {X:Type} [g5 X] {A:Set X} {n:ℕ} (c:ℤ) {x:SC X n} (hx:aF A x):aF A (c•x):=by
 classical
 exact fun σ hσ=>hx σ (kL hσ)
lemma b0 {X:Type} [g5 X] {A:Set X} {n:ℕ} {x y:SC X n} (hx:aF A x) (hy:aF A y):aF A (x-y):=by
 rw[sub_eq_add_neg];exact dp hx (by simpa using br (-1) hy)
lemma cH {X:Type} {ι:Type*} [g5 X] {A:Set X} {n:ℕ} (s:Finset ι) (f:ι->SC X n) (h:∀ i∈s,aF A (f i)):aF A (∑ i∈s,f i):=by
 classical
 induction s using kb with
 | empty=>simp[aB]
 | insert a s ha ih =>
  rw[Finset.sum_insert ha];exact dp (h a (kk _ _)) (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
lemma dJ {X:Type} [g5 X] {A:Set X} {n:ℕ} {σ:C(Δ n,X)} (hσ:hX σ⊆A) (c:ℤ):aF A (single σ c):=fun τ hτ=>by
 rw[Finset.mem_singleton.mp (support_single_subset hτ)];exact hσ
lemma b7 {X:Type} [g5 X] {A:Set X} {n:ℕ} {x:SC X (n+1)} (hx:aF A x):aF A (ak n x):=by
 rw[<- sum_single x,Finsupp.sum,map_sum]
 refine cH _ _ fun σ hσ=>?_
 rw[show single σ (x σ)=(x σ)•single σ 1 by simp,map_smul]
 refine br _ ?_;rw[bdry_single]
 refine cH _ _ fun i _ =>br _ (dJ ?_ 1);rintro _ ⟨s,rfl⟩;exact hx σ hσ ⟨an i s,rfl⟩
lemma be {X Y:Type} [g5 X] [g5 Y] {A:Set X} {B:Set Y} (f:C(X,Y)) (hf:f '' A⊆B) {n:ℕ} {x:SC X n} (hx:aF A x):aF B (Q f n x):=fun τ hτ=>by
 obtain⟨σ,hσ,rfl⟩:=aR hτ;rintro _ ⟨s,rfl⟩;exact hf ⟨σ s,hx σ hσ ⟨s,rfl⟩,rfl⟩
lemma a5 {X:Type} [g5 X] (A:Set X) {n:ℕ} (x:SC ↥A n) :
 aF A (Q (aN A) n x):=
 be (aN A) (by rintro _ ⟨a,_,rfl⟩;exact a.property) (fun _ _ _ ⟨s,_⟩=>iJ _)
lemma aK {X:Type} [g5 X] {A:Set X} {n:ℕ} {x:SC X n} (hx:aF A x):∃ y:SC ↥A n,Q (aN A) n y=x:=by
 have ⟨y,_,hy⟩:=bB (U:=A) (V:=∅) (fun σ hσ=>jH (hx σ hσ))
 have h0:∀ b:SC ↥(∅:Set X) n,b=0:=fun b=>by ext σ;exact (σ (vertex 0)).property.elim
 rename_i b;exact⟨y,by simpa[h0 b] using hy⟩
lemma e5 {X:Type} [g5 X] {A:Set X} {k n:ℕ} {σ:C(Δ k,X)} (hσ:hX σ⊆A) (α:aZ k n):aF A (bn σ α):=by
 rw[<- sum_single α,Finsupp.sum,map_sum]
 refine cH _ _ fun v _ =>?_
 rw[show single v (α v)=(α v)•single v 1 by simp,map_smul,evalAff_single]
 exact br _ (dJ (fun _ ⟨s,hs⟩=>hs▸hσ ⟨au v s,rfl⟩) 1)
lemma fY {X:Type} [g5 X] {A:Set X} {n:ℕ} {x:SC X n} (hx:aF A x):aF A (bf n x):=by
 rw[<- sum_single x,Finsupp.sum,map_sum]
 refine cH _ _ fun σ hσ=>?_
 rw[show single σ (x σ)=(x σ)•single σ 1 by simp,map_smul,subdiv_single]
 exact br _ (e5 (hx σ hσ) _)
lemma fj {X:Type} [g5 X] {A:Set X} {n:ℕ} (m:ℕ) {x:SC X n} (hx:aF A x):aF A ((bf n)^[m] x):=by
 induction m generalizing x with
 | zero=>exact hx
 | succ m ih=>rw[Function.iterate_succ_apply];exact ih (fY hx)
lemma fM {X:Type} [g5 X] {A:Set X} {n:ℕ} {x:SC X n} (hx:aF A x):aF A (bJ n x):=by
 rw[<- sum_single x,Finsupp.sum,map_sum]
 refine cH _ _ fun σ hσ=>?_
 rw[show single σ (x σ)=(x σ)•single σ 1 by simp,map_smul,subdivH_single]
 exact br _ (e5 (hx σ hσ) _)
lemma gc {X:Type} [g5 X] {A:Set X} {n:ℕ} (m:ℕ) {x:SC X n} (hx:aF A x):aF A (fb m n x):=by
 rw[fQ];exact cH _ _ fun j _ =>fM (fj j hx)
lemma cR {X:Type} [g5 X] {U V A:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) {n:ℕ} {x:SC X n} (hx:aF A x):aF A (dn hU hV c n x):=by
 rw[<- sum_single x,Finsupp.sum,map_sum]
 refine cH _ _ fun σ hσ=>?_
 rw[show single σ (x σ)=(x σ)•single σ 1 by simp,map_smul,Drho_single]
 exact br _ (gc _ (dJ (hx σ hσ) 1))
lemma fF {X:Type} [g5 X] {U V A:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) {n:ℕ} {x:SC X n} (hx:aF A x):aF A (dI hU hV c n x):=by
 cases n with
 | zero=>exact hx
 | succ n =>
  change aF A (x-ak (n+1) (dn hU hV c (n+1) x)-dn hU hV c n (ak n x));exact b0 (b0 hx (b7 (cR hU hV c hx))) (cR hU hV c (b7 hx))
lemma am {X:Type} [g5 X] {n:ℕ} {x:SC X n} (hx:aF ∅ x):x=0:=by
 ext σ;by_contra hne
 exact hx σ (kn.mpr hne) ⟨vertex 0,rfl⟩
lemma dq {X:Type} [g5 X] {A B:Set X} (hAB:A⊆B) {n:ℕ} {x:SC X n} (hx:aF A x):aF B x:=fun σ hσ=>(hx σ hσ).trans hAB
def gi (X:Type) [g5 X] (A:Set X) (n:ℕ):Submodule ℤ (SC X n) where
 carrier:={x | aF A x}
 add_mem':=dp
 zero_mem':=aB A n
 smul_mem' c _ hx:=br c hx
def bW (X:Type) [g5 X] (A:Set X):∀ n:ℕ,Submodule ℤ (SC X n)
 | 0=>⊤
 | n+1=>(gi X A n).comap (ak n)
def gd (X:Type) [g5 X] (A:Set X) (n:ℕ):Submodule ℤ (SC X n):=LinearMap.range (ak n) ⊔ gi X A n
abbrev ag (X:Type) [g5 X] (A:Set X) (n:ℕ):Type:=bW X A n ⧸ (gd X A n).comap (bW X A n).subtype
def ag.mk {X:Type} [g5 X] {A:Set X} {n:ℕ} (z:SC X n) (hz:z∈bW X A n):ag X A n:=Submodule.Quotient.mk ⟨z,hz⟩
lemma ag.mk_eq_zero_iff {X:Type} [g5 X] {A:Set X} {n:ℕ} {z:SC X n} (hz:z∈bW X A n) :
 ag.mk z hz=0↔∃(w:SC X (n+1)) (a:SC X n),aF A a∧z=ak n w+a:=by
 rw[ag.mk,Submodule.Quotient.mk_eq_zero];simp only[mem_comap,coe_subtype,gd,mem_sup,LinearMap.mem_range];constructor
 . rintro⟨_,⟨w,rfl⟩,a,ha,heq⟩;exact⟨w,a,ha,heq.symm⟩
 . rintro⟨w,a,ha,heq⟩;exact⟨ak n w,⟨w,rfl⟩,a,ha,heq.symm⟩
alias iz:=ag.mk_eq_zero_iff
lemma ag.mk_eq_iff {X:Type} [g5 X] {A:Set X} {n:ℕ} {z1 z2:SC X n} (h1:z1∈bW X A n) (h2:z2∈bW X A n) :
 ag.mk z1 h1=ag.mk z2 h2↔∃(w:SC X (n+1)) (a:SC X n),aF A a∧z1-z2=ak n w+a:=by
 rw[<- sub_eq_zero];exact iz (Submodule.sub_mem _ h1 h2)
alias iU:=ag.mk_eq_iff
lemma ag.exists_rep {X:Type} [g5 X] {A:Set X} {n:ℕ} (α:ag X A n) :
 ∃(z:SC X n) (hz:z∈bW X A n),ag.mk z hz=α:=by
 refine Quotient.inductionOn α fun ⟨z,hz⟩=>⟨z,hz,rfl⟩
alias iC:=ag.exists_rep
def J {X Y:Type} [g5 X] [g5 Y] {A:Set X} {B:Set Y} (f:C(X,Y)) (hf:f '' A⊆B) (n:ℕ) :
 ag X A n →ₗ[ℤ] ag Y B n:=
 Submodule.mapQ _ _ (LinearMap.restrict (Q f n) fun z hz=>by
  cases n with
  | zero=>trivial
  | succ n=>exact by change aF B (ak n (Q f (n+1) z));rw[aj];exact be f hf hz)
  (fun ⟨z,hz⟩ hzB=>by
   simp only[mem_comap,coe_subtype,gd,mem_sup,LinearMap.mem_range] at hzB ⊢;obtain⟨_,⟨w,rfl⟩,a,ha,heq⟩:=hzB
   exact⟨ak n (Q f (n+1) w),⟨Q f (n+1) w,rfl⟩,
    Q f n a,be f hf ha,
    by rw[aj,<- map_add];exact ju (Q f n) heq⟩)
@[simp] lemma pushRelH_mk {X Y:Type} [g5 X] [g5 Y]
 {A:Set X} {B:Set Y} (f:C(X,Y)) (hf:f '' A⊆B) {n:ℕ}
 (z:SC X n) (hz:z∈bW X A n) :
 J f hf n (ag.mk z hz)=ag.mk (Q f n z) (by
  cases n with
  | zero=>trivial
  | succ n=>change aF B (ak n (Q f (n+1) z));rw[aj];exact be f hf hz):=rfl
lemma dz {X:Type} [g5 X] {A:Set X} (n:ℕ) :
 J (ContinuousMap.id X) (by simp:(ContinuousMap.id X) '' A⊆A) n=LinearMap.id:=by
 refine ir fun α=>Quotient.inductionOn α fun p=>?_;change J (ContinuousMap.id X) _ n (ag.mk p.val p.property)=ag.mk p.val p.property;rw[pushRelH_mk];apply ju Submodule.Quotient.mk;exact ip (pushSC_id n p.val)
lemma cv {X Y Z:Type} [g5 X] [g5 Y] [g5 Z] {A:Set X} {B:Set Y} {C:Set Z} (f:C(X,Y)) (hf:f '' A⊆B) (g:C(Y,Z)) (hg:g '' B⊆C) (n:ℕ) : (J g hg n).comp (J f hf n)=J (g.comp f) (by intro y ⟨x,hx,hy⟩;exact hy▸hg ⟨f x,hf ⟨x,hx,rfl⟩,rfl⟩) n:=by
 refine ir fun α=>Quotient.inductionOn α fun p=>?_;change J g hg n (J f hf n (ag.mk p.val p.property))=J (g.comp f) _ n (ag.mk p.val p.property);rw[pushRelH_mk,pushRelH_mk];change ag.mk _ _ =ag.mk _ _;apply ju Submodule.Quotient.mk;exact ip (aE f g n p.val)
lemma cP {X Y Z W:Type} [g5 X] [g5 Y] [g5 Z] [g5 W] {A:Set X} {B:Set Y} {C:Set Z} {D:Set W} (f:C(X,Y)) (hf:f '' A⊆B) (g:C(Y,W)) (hg:g '' B⊆D) (f':C(X,Z)) (hf':f' '' A⊆C) (g':C(Z,W)) (hg':g' '' C⊆D) (c:g.comp f=g'.comp f') (n:ℕ) : (J g hg n).comp (J f hf n)=(J g' hg' n).comp (J f' hf' n):=by
 refine ir fun α=>Quotient.inductionOn α fun p=>?_;change J g hg n (J f hf n (ag.mk p.val p.property))=J g' hg' n (J f' hf' n (ag.mk p.val p.property));rw[pushRelH_mk,pushRelH_mk,pushRelH_mk,pushRelH_mk];apply ju Submodule.Quotient.mk;apply ip;exact (aE f g n p.val).trans ((ju (fun k=>Q k n p.val) c).trans (aE f' g' n p.val).symm)
lemma de {X:Type} [g5 X] {A B:Set X} (h:iy X '' A⊆B) {n:ℕ} (z:SC X n) (hzA:z∈bW X A n) (hzB:z∈bW X B n) :
 J (iy X) h n (ag.mk z hzA)=ag.mk z hzB:=by
 rw[pushRelH_mk];apply ju Submodule.Quotient.mk;exact ip (pushSC_id n z)
lemma cE {X:Type} [g5 X] {A B C:Set X} (hBC:B=C) (hB:iy X '' A⊆Bᶜ) (hC:iy X '' A⊆Cᶜ) (n:ℕ) (α:ag X A n) (h0:J (iy X) hB n α=0) :
 J (iy X) hC n α=0:=by
 subst hBC;exact h0
def bG {X Y:Type} [g5 X] [g5 Y] {A:Set X} {B:Set Y} (e:X ≃ₜ Y) (hAB:e '' A=B) (n:ℕ) :
 ag X A n ≃ₗ[ℤ] ag Y B n:=
 LinearEquiv.ofLinearMap
  (J ⟨e,e.continuous⟩ (le_of_eq hAB) n)
  (J ⟨e.symm,e.symm.continuous⟩ (by rw[<- hAB];intro y ⟨_,⟨a,ha,rfl⟩,hy⟩;simpa[<- hy] using ha) n)
  (by rw[cv];convert dz n;ext x;simp)
  (by rw[cv];convert dz n;ext x;simp)
def bs {X:Type} [g5 X] (A:Set X) (n:ℕ) :
 ag X A (n+1) →ₗ[ℤ] ag ↥A ∅ n:=
 let d (z:bW X A (n+1)):bW ↥A ∅ n:=
  ⟨(aK z.property).choose,by
   cases n with
   | zero=>trivial
   | succ n =>
    change aF ∅ (ak n _)
    have heq:=(aK z.property).choose_spec
    have h0:Q (aN A) n (ak n (aK z.property).choose)=0:=by rw[<- aj,heq,bO]
    have :=aP (aN A) hJ n (h0.trans (map_zero _).symm);rw[this];exact aB ∅ n⟩
 have l:∀ z1 z2:bW X A (n+1),(d (z1+z2)).val=(d z1).val+(d z2).val:=by
  intro z1 z2;apply aP (aN A) hJ n;rw[map_add,(aK (z1+z2).property).choose_spec,(aK z1.property).choose_spec,(aK z2.property).choose_spec];change ak n (z1.val+z2.val)=ak n z1.val+ak n z2.val;exact map_add (ak n) z1.val z2.val
 let f:bW X A (n+1) →ₗ[ℤ] bW ↥A ∅ n:=
  { toFun:=d
    map_add':=fun z1 z2=>ip (l z1 z2)
    map_smul':=fun c z=>ip (aP (aN A) hJ n (by
     change Q (aN A) n (aK (c•z).property).choose=Q (aN A) n (c•(aK z.property).choose);rw[map_smul,(aK (c•z).property).choose_spec,(aK z.property).choose_spec];exact jq (ak n) c z.val)) }
 Submodule.mapQ _ _ f fun ⟨z,hz⟩ hzB=>by
  simp only[mem_comap,coe_subtype,gd,mem_sup,LinearMap.mem_range] at hzB ⊢;obtain⟨_,⟨w,rfl⟩,a,ha,heq⟩:=hzB;obtain⟨a',ha'⟩:=aK ha
  refine⟨ak n a',⟨a',rfl⟩,0,aB ∅ n,?_⟩;rw[add_zero];apply aP (aN A) hJ n;change Q (aN A) n (ak n a')=Q (aN A) n (aK hz).choose;rw[<- aj,ha',(aK hz).choose_spec];change ak n a=ak n z;rw[<- heq,map_add,bO,zero_add]
lemma et {X:Type} [g5 X] (A:Set X) (n:ℕ) (α:ag X ∅ n) :
 J (ContinuousMap.id X) (by simp:(ContinuousMap.id X) '' ∅⊆A) n α=0 ↔
 ∃ β:ag ↥A ∅ n,J (aN A) (by simp:(aN A) '' ∅⊆∅) n β=α:=by
 obtain⟨z,hz,rfl⟩:=iC α;rw[pushRelH_mk,iz];constructor
 . rintro⟨w,a,ha,heq⟩
   obtain⟨a',ha'⟩:=aK ha
   have c:a'∈bW ↥A ∅ n:=by
    cases n with
    | zero=>trivial
    | succ n =>
     change aF ∅ (ak n a')
     have h0:Q (aN A) n (ak n a')=0:=by
      rw[<- aj,ha']
      have hz0:ak n z=0:=am hz
      have :=ju (ak n) heq;rw[pushSC_id,map_add,bO,zero_add,hz0] at this;exact this.symm
     rw[aP (aN A) Subtype.val_injective n (h0.trans (map_zero _).symm)];exact aB ∅ n
   refine⟨ag.mk a' c,?_⟩
   rw[pushRelH_mk,iU];exact⟨-w,0,aB ∅ n,by rw[pushSC_id] at heq;rw[ha',map_neg,add_zero,heq];abel⟩
 . rintro⟨β,hβ⟩;obtain⟨a',ha',rfl⟩:=iC β
   rw[pushRelH_mk,iU] at hβ;obtain⟨w,e,he,heq⟩:=hβ;rw[am he,add_zero] at heq
   exact⟨-w,Q (aN A) n a',a5 A a',by rw[pushSC_id,map_neg];rw[sub_eq_iff_eq_add.mp heq];abel⟩
lemma cg {X:Type} [g5 X] (A:Set X) (n:ℕ) (α:ag X A (n+1)) :
 bs A n α=0 ↔
 ∃ β:ag X ∅ (n+1),J (ContinuousMap.id X) (by simp:(ContinuousMap.id X) '' ∅⊆A) (n+1) β=α:=by
 obtain⟨z,hz,rfl⟩:=iC α;constructor
 . intro h0;change ag.mk _ _ =0 at h0;rw[iz] at h0
   obtain⟨a',e,he,heq⟩:=h0;rw[am he,add_zero] at heq
   have c:ak n z=ak n (Q (aN A) (n+1) a'):=by rw[aj,<- heq];exact (aK hz).choose_spec.symm
   have hz':z-Q (aN A) (n+1) a'∈bW X ∅ (n+1):=by
    change aF ∅ (ak n (z-Q (aN A) (n+1) a'));rw[map_sub,c,sub_self];exact aB ∅ n
   refine⟨ag.mk (z-Q (aN A) (n+1) a') hz',?_⟩;rw[pushRelH_mk,iU]
   refine⟨0,- Q (aN A) (n+1) a',?_,by simp[pushSC_id,sub_eq_add_neg]⟩
   simpa using br (-1:ℤ) (a5 A a')
 . rintro⟨β,hβ⟩;obtain⟨z',hz',rfl⟩:=iC β
   rw[pushRelH_mk,iU] at hβ;obtain⟨w,a,ha,heq⟩:=hβ;obtain⟨a',ha'⟩:=aK ha;change ag.mk _ _ =0;rw[iz];refine⟨-a',0,aB ∅ n,?_⟩;apply aP (aN A) hJ n;rw[add_zero,map_neg,map_neg,<- aj,ha',(aK hz).choose_spec]
   have d:ak n z'=0:=am hz'
   have :=ju (ak n) heq;rw[pushSC_id,map_sub,d,map_add,bO,zero_add] at this
   exact eq_neg_of_add_eq_zero_left (by rw[<- this];abel)
lemma bR {X:Type} [g5 X] (A:Set X) (n:ℕ) (α:ag ↥A ∅ n) :
 J (aN A) (by simp:(aN A) '' ∅⊆∅) n α=0 ↔
 ∃ β:ag X A (n+1),bs A n β=α:=by
 obtain⟨a',ha',rfl⟩:=iC α;rw[pushRelH_mk,iz];constructor
 . rintro⟨w,e,he,heq⟩
   rw[am he,add_zero] at heq
   have hw:w∈bW X A (n+1):=by change aF A (ak n w);rw[<- heq];exact a5 A a'
   refine⟨ag.mk w hw,?_⟩;change ag.mk _ _ =ag.mk a' ha';rw[iU];refine⟨0,0,aB ∅ n,?_⟩
   have:(aK hw).choose=a':=aP (aN A) hJ n
    ((aK hw).choose_spec.trans heq.symm)
   simp[this]
 . rintro⟨β,hβ⟩;obtain⟨w,hw,rfl⟩:=iC β
   change ag.mk _ _ =ag.mk a' ha' at hβ;rw[iU] at hβ;obtain⟨u,e,he,heq⟩:=hβ;rw[am he,add_zero] at heq;refine⟨w-Q (aN A) (n+1) u,0,aB ∅ n,?_⟩;rw[add_zero,map_sub,aj,<- (aK hw).choose_spec]
   have :=ju (Q (aN A) n) heq
   rw[map_sub] at this;exact eq_sub_of_add_eq (by rw[<- this];abel)
theorem fG {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) (n:ℕ) :
 Bijective (J (aN U) (by rintro _ ⟨u,hu,rfl⟩;exact hu:aN U '' {u:↥U | u.val∈V}⊆V) n):=by
 let S:=dI hU hV c
 let D:=dn hU hV c
 let incUV:=aN U
 have hS_hom (k:ℕ) (z:SC X k):z-S k z=(match k with | 0=>0 | k'+1=>ak (k'+1) (D (k'+1) z)+D k' (ak k' z)):=by
  cases k with
  | zero=>simp[S,dI]
  | succ k'=>simp[S,dI,D];abel
 constructor
 ·
  intro α₁ α₂ heq;rw[<- sub_eq_zero,<- map_sub] at heq;rw[<- sub_eq_zero];obtain⟨u,hu,hrep⟩:=iC (α₁ - α₂);rw[<- hrep] at heq ⊢
  have K:Q incUV n u∈bW X V n:=by
   cases n with
   | zero=>trivial
   | succ n'=>change aF V (ak n' (Q incUV (n'+1) u));rw[aj];exact be incUV (by rintro _ ⟨a,ha,rfl⟩;exact ha) hu
  change ag.mk (Q incUV n u) K=0 at heq;rw[iz] at heq;obtain⟨w,v,hv,hweq⟩:=heq;rw[iz]
  let uX:=Q incUV n u
  have l:aI U V n uX:=fun σ hσ=>jH (a5 U u σ hσ)
  have hSu:S n uX=uX:=cD hU hV c n l
  have O:aF V (S n v):=fF hU hV c hv
  have d:aI U V (n+1) (S (n+1) w):=bE hU hV c (n+1) w;obtain⟨wU,wV,hwsplit⟩:=bB d
  have q:ak n (S (n+1) w)=S n (ak n w):=ef hU hV c n w
  have I:uX=Q incUV n (ak n wU)+(ak n (Q (aN V) (n+1) wV)+S n v):=by
   have h1:S n uX=S n (ak n w)+S n v:=by rw[<- map_add,<- hweq]
   rw[hSu,<- q,<- hwsplit,map_add,aj,aj] at h1;rw[h1,aj];abel
  have B:aF U (uX-Q incUV n (ak n wU)):=b0 (a5 U u) (a5 U _)
  have E:aF V (uX-Q incUV n (ak n wU)):=by
   have:uX-Q incUV n (ak n wU)=ak n (Q (aN V) (n+1) wV)+S n v:=by rw[I];abel
   rw[this];exact dp (b7 (a5 V wV)) O
  obtain⟨a,ha⟩:=aK B
  have A:aF {x:↥U | x.val∈V} a:=fun σ hσ=>by
   rintro _ ⟨s,rfl⟩
   have F:Injective (fun τ:C(Δ n,↥U)=>incUV.comp τ):=
    fun σ₁ σ₂ h=>it fun t=>ip (ju (fun f:C(Δ n,X)=>f t) h)
   have h1:incUV.comp σ∈(Q incUV n a).support:=
    kn.mpr (by rw[show Q incUV n a=mapDomain _ a from rfl,mapDomain_apply F];exact kn.mp hσ)
   rw[ha] at h1;exact E _ h1 ⟨s,rfl⟩
  refine⟨wU,a,A,?_⟩;apply aP incUV hJ n;rw[map_add,ha];abel
 ·
  intro α;obtain⟨z,hz,rfl⟩:=iC α;obtain⟨u,v,huv⟩:=bB (bE hU hV c n z)
  have r:u∈bW ↥U {x:↥U | x.val∈V} n:=by
   cases n with
   | zero=>trivial
   | succ n' =>
    change aF {x:↥U | x.val∈V} (ak n' u)
    have hbd:ak n' (Q incUV (n'+1) u)=S n' (ak n' z)-ak n' (Q (aN V) (n'+1) v):=by have :=ju (ak n') huv;rw[map_add,ef] at this;rw[<- eq_sub_of_add_eq this]
    have H:aF V (ak n' (Q incUV (n'+1) u)):=by rw[hbd];exact b0 (fF hU hV c hz) (b7 (a5 V v))
    rw[aj] at H;intro σ hσ;rintro _ ⟨s,rfl⟩
    have h1:incUV.comp σ∈(Q incUV n' (ak n' u)).support:=by
     have F:Injective (fun τ:C(Δ n',↥U)=>incUV.comp τ):=
      fun σ₁ σ₂ h=>it fun t=>ip (ju (fun f:C(Δ n',X)=>f t) h)
     have :=kh F (ak n' u) σ
     exact kn.mpr (by rw[show Q incUV n' (ak n' u)=mapDomain _ _ from rfl,this];exact kn.mp hσ)
    exact H _ h1 ⟨s,rfl⟩
  refine⟨ag.mk u r,?_⟩
  have K:Q incUV n u∈bW X V n:=by
   cases n with
   | zero=>trivial
   | succ n'=>change aF V (ak n' (Q incUV (n'+1) u));rw[aj];exact be incUV (by rintro _ ⟨a,ha,rfl⟩;exact ha) r
  change ag.mk (Q incUV n u) K=ag.mk z hz;rw[iU]
  cases n with
  | zero =>
   refine⟨0,- Q (aN V) 0 v,by simpa using br (-1) (a5 V v),?_⟩
   have:S 0 z=z:=by simp[S,dI]
   rw[this] at huv;simp only[map_zero,zero_add]
   have:Q incUV 0 u-z=- Q (aN V) 0 v:=by rw[show z=Q incUV 0 u+Q (aN V) 0 v from huv.symm];abel
   rw[this]
  | succ n' =>
   refine⟨- D (n'+1) z,- D n' (ak n' z)-Q (aN V) (n'+1) v,b0 (by simpa using br (-1) (cR hU hV c hz)) (a5 V v),?_⟩
   have L:z-S (n'+1) z=ak (n'+1) (D (n'+1) z)+D n' (ak n' z):=by simp[S,dI,D];abel
   rw[map_neg]
   exact eq_of_sub_eq_zero (by rw[show Q incUV (n'+1) u-z=-(z-S (n'+1) z)-Q (aN V) (n'+1) v by rw[<- huv];abel,L];abel)
def b8 {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) (n:ℕ) :
 ag ↥U {u:↥U | u.val∈V} n ≃ₗ[ℤ] ag X V n:=
 ks _ (fG hU hV c n)
lemma df {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (c:U∪V=univ) (n:ℕ) (hU_zero:Subsingleton (ag ↥U ∅ (n+1))) (hV_zero:Subsingleton (ag ↥V ∅ (n+1))) :
 ∀ γ:ag X ∅ (n+1),
  (∃ δ:ag ↥(U∩V) ∅ n,
   J ⟨inclusion il,ib il⟩ (by simp:_ '' ∅⊆∅) n δ=0 ∧
   J ⟨inclusion im,ib im⟩ (by simp:_ '' ∅⊆∅) n δ=0 ∧
   (δ=0->γ=0)):=by
 intro γ;obtain⟨z,hz,rfl⟩:=iC γ;obtain⟨a,b,hab⟩:=bB (bE hU hV c (n+1) z)
 have hbd:Q (aN U) n (ak n a)=Q (aN V) n (- ak n b):=by
  have :=ju (ak n) hab;rw[map_add,aj,aj,ef,am hz,map_zero] at this;rw[map_neg];exact eq_neg_of_add_eq_zero_left this
 obtain⟨d,hd⟩:=dW hbd
 have r:d∈bW ↥(U∩V) ∅ n:=by
  cases n with
  | zero=>trivial
  | succ n' =>
   change aF ∅ (ak n' d)
   have h0:Q (⟨inclusion il,ib il⟩:C(↥(U∩V),↥U)) n' (ak n' d)=0:=by rw[<- aj,hd,bO]
   rw[aP _ (Set.inclusion_injective inter_subset_left) n' (h0.trans (map_zero _).symm)];exact aB ∅ n'
 have A:Q (⟨inclusion im,ib im⟩:C(↥(U∩V),↥V)) n d=- ak n b:=by
  apply aP (aN V) hJ n
  rw[aE,show (aN V).comp ⟨inclusion inter_subset_right,continuous_inclusion inter_subset_right⟩ =
   (aN U).comp ⟨inclusion il,ib il⟩ from rfl,<- aE,hd,hbd]
 refine⟨ag.mk d r,?_,?_,?_⟩
 . rw[pushRelH_mk,iz];exact⟨a,0,aB ∅ n,by rw[hd,add_zero]⟩
 . rw[pushRelH_mk,iz];exact⟨-b,0,aB ∅ n,by rw[A,map_neg,add_zero]⟩
 . intro hd0;rw[iz] at hd0;obtain⟨u,e,he,heq⟩:=hd0;rw[am he,add_zero] at heq
   let uU:=Q ⟨inclusion il,ib il⟩ (n+1) u
   let uV:=Q ⟨inclusion im,ib im⟩ (n+1) u
   have s:a-uU∈bW ↥U ∅ (n+1):=by change aF ∅ (ak n (a-uU));rw[map_sub,aj,<- heq,hd,sub_self];exact aB ∅ n
   have v:b+uV∈bW ↥V ∅ (n+1):=by change aF ∅ (ak n (b+uV));rw[map_add,aj,<- heq,A];abel_nf;exact aB ∅ n
   have ha0:ag.mk (a-uU) s=0:=hI _ _
   have hb0:ag.mk (b+uV) v=0:=hI _ _;rw[iz] at ha0 hb0;obtain⟨wU,eU,heU,heqU⟩:=ha0;rw[am heU,add_zero] at heqU;obtain⟨wV,eV,heV,heqV⟩:=hb0;rw[am heV,add_zero] at heqV
   rw[iz];refine⟨dn hU hV c (n+1) z+Q (aN U) (n+2) wU+Q (aN V) (n+2) wV,0,aB ∅ _,?_⟩;rw[add_zero,map_add,map_add,aj,aj]
   have q:Q (aN U) (n+1) uU=Q (aN V) (n+1) uV:=by rw[aE,aE];rfl
   have hSz:dI hU hV c (n+1) z=z-ak (n+1) (dn hU hV c (n+1) z):=by simp[dI,am hz]
   rw[hSz] at hab
   have l:Q (aN U) (n+1) (ak (n+1) wU)+Q (aN V) (n+1) (ak (n+1) wV)=Q (aN U) (n+1) a+Q (aN V) (n+1) b:=by rw[<- heqU,<- heqV];simp only[map_sub,map_add,q];abel
   rw[add_assoc,l,hab];abel
lemma cQ {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (n:ℕ) (hunion:Subsingleton (ag X (U∪V) (n+1))) (α:ag X (U∩V) n) (hU0:J (iy X) (by rintro _ ⟨x,hx,rfl⟩;exact hx.1) n α=0) (hV0:J (iy X) (by rintro _ ⟨x,hx,rfl⟩;exact hx.2) n α=0) :
 α=0:=by
 obtain⟨z,hz,rfl⟩:=iC α
 have a2:Q (ContinuousMap.id X) n z∈bW X U n:=by
  cases n with
  | zero=>trivial
  | succ n'=>change aF U (ak n' (Q _ _ z));rw[aj];exact be _ (by rintro _ ⟨x,hx,rfl⟩;exact hx.1) hz
 have bU:Q (ContinuousMap.id X) n z∈bW X V n:=by
  cases n with
  | zero=>trivial
  | succ n'=>change aF V (ak n' (Q _ _ z));rw[aj];exact be _ (by rintro _ ⟨x,hx,rfl⟩;exact hx.2) hz
 have R:ag.mk (Q (ContinuousMap.id X) n z) a2=0:=hU0
 have T:ag.mk (Q (ContinuousMap.id X) n z) bU=0:=hV0;rw[iz] at R T;obtain⟨wU,aU,haU,heqU⟩:=R;obtain⟨wV,aV,haV,heqV⟩:=T;rw[pushSC_id] at heqU heqV
 have a1:wU-wV∈bW X (U∪V) (n+1):=by
  change aF (U∪V) (ak n (wU-wV))
  have:ak n (wU-wV)=aV-aU:=by
   rw[map_sub]
   have h1:ak n wU+aU=ak n wV+aV:=by rw[<- heqU,<- heqV]
   exact eq_sub_of_add_eq (by
    calc ak n wU-ak n wV+aU=(ak n wU+aU)-ak n wV:=by abel
      _ =(ak n wV+aV)-ak n wV:=by rw[h1]
      _ =aV:=by abel)
  rw[this];exact b0 (dq subset_union_right haV) (dq subset_union_left haU)
 have E:ag.mk (wU-wV) a1=0:=hI _ _;rw[iz] at E;obtain⟨y,c,hc,hyeq⟩:=E;obtain⟨c',hc'⟩:=aK hc
 have hU':IsOpen {x:↥(U∪V) | x.val∈U}:=hU.preimage hZ
 have hV':IsOpen {x:↥(U∪V) | x.val∈V}:=hV.preimage hZ
 have d:{x:↥(U∪V) | x.val∈U}∪{x:↥(U∪V) | x.val∈V}=univ:=by ext x;exact⟨fun _ =>iJ _,fun _ =>x.property⟩
 let S':=dI hU' hV' d
 let D':=dn hU' hV' d;obtain⟨cU,cV,hc_split⟩:=bB (bE hU' hV' d (n+1) c')
 let cUX:=Q ((aN (U∪V)).comp (aN _)) (n+1) cU
 let cVX:=Q ((aN (U∪V)).comp (aN _)) (n+1) cV
 let dX:=Q (aN (U∪V)) (n+2) (D' (n+1) c')
 let Y:=Q (aN (U∪V)) (n+1) (D' n (ak n c'))
 have F:c=cUX+cVX+ak (n+1) dX+Y:=by
  have h1:S' (n+1) c'=c' - ak (n+1) (D' (n+1) c')-D' n (ak n c'):=rfl;rw[<- hc_split] at h1
  have :=ju (Q (aN (U∪V)) (n+1)) h1;rw[map_add,map_sub,map_sub,hc',<- aj,aE,aE] at this;dsimp only[cUX,cVX,dX,Y];rw[this];abel
 have H:aF U cUX:=by
  rintro σ hσ;obtain⟨τ,hτ,rfl⟩:=aR hσ;rintro _ ⟨s,rfl⟩;exact (τ s).property
 have I:aF V cVX:=by
  rintro σ hσ;obtain⟨τ,hτ,rfl⟩:=aR hσ;rintro _ ⟨s,rfl⟩;exact (τ s).property
 obtain⟨aU',haU'_eq⟩:=aK (dq (B:=U∪V) subset_union_left haU);obtain⟨aV',haV'_eq⟩:=aK (dq (B:=U∪V) subset_union_right haV)
 have hbc:ak n c'=aV' - aU':=aP (aN (U∪V)) hJ n (by
  rw[<- aj,hc',map_sub,haU'_eq,haV'_eq]
  have h1:=ju (ak n) hyeq;rw[map_sub,map_add,bO,zero_add] at h1
  have h2:ak n wU=z-aU:=eq_sub_of_add_eq heqU.symm
  have h3:ak n wV=z-aV:=eq_sub_of_add_eq heqV.symm;rw[h2,h3] at h1
  exact eq_of_sub_eq_zero (by rw[<- h1];abel))
 have l:aF {x:↥(U∪V) | x.val∈U} aU':=fun σ hσ _ ⟨s,hs⟩=>by
  have h1:(aN (U∪V)).comp σ∈(Q (aN (U∪V)) n aU').support:=by
   have K:Injective (fun τ:C(Δ n,↥(U∪V))=>(aN (U∪V)).comp τ):=
    fun σ₁ σ₂ h=>it fun t=>ip (ju (fun f:C(Δ n,X)=>f t) h)
   have :=kh K aU' σ
   exact kn.mpr (by rw[show Q (aN (U∪V)) n aU'=mapDomain _ _ from rfl,this];exact kn.mp hσ)
  rw[haU'_eq] at h1;exact hs▸haU _ h1 ⟨s,rfl⟩
 have q:aF {x:↥(U∪V) | x.val∈V} aV':=fun σ hσ _ ⟨s,hs⟩=>by
  have h1:(aN (U∪V)).comp σ∈(Q (aN (U∪V)) n aV').support:=by
   have K:Injective (fun τ:C(Δ n,↥(U∪V))=>(aN (U∪V)).comp τ):=
    fun σ₁ σ₂ h=>it fun t=>ip (ju (fun f:C(Δ n,X)=>f t) h)
   have :=kh K aV' σ
   exact kn.mpr (by rw[show Q (aN (U∪V)) n aV'=mapDomain _ _ from rfl,this];exact kn.mp hσ)
  rw[haV'_eq] at h1;exact hs▸haV _ h1 ⟨s,rfl⟩
 let P:=Q (aN (U∪V)) (n+1) (D' n aU')
 let Z:=Q (aN (U∪V)) (n+1) (D' n aV')
 have r:aF U P:=be (aN (U∪V)) (by rintro _ ⟨x,hx,rfl⟩;exact hx) (cR hU' hV' d l)
 have v:aF V Z:=be (aN (U∪V)) (by rintro _ ⟨x,hx,rfl⟩;exact hx) (cR hU' hV' d q)
 have A:Y=Z-P:=by dsimp only[Y,Z,P];rw[hbc,map_sub,map_sub]
 let D:=z-ak n (wU-cUX+P)
 have L:aF U D:=by
  have:D=aU+ak n (cUX-P):=by dsimp only[D];rw[map_add,map_sub,map_sub,heqU];abel
  rw[this];exact dp haU (b7 (b0 H r))
 have O:aF V D:=by
  have:D=aV-ak n (cVX+Z):=by
   dsimp only[D];rw[map_add,map_sub,map_add]
   have h1:=ju (ak n) hyeq;rw[map_sub,map_add,bO,zero_add] at h1
   have h2:=ju (ak n) F;rw[map_add,map_add,map_add,bO,add_zero,A,map_sub] at h2;rw[show ak n wU=ak n wV+ak n c from eq_add_of_sub_eq' h1,heqV,h2];abel
  rw[this];exact b0 haV (b7 (dp I v))
 rw[iz]
 exact⟨wU-cUX+P,D,fun σ hσ=>subset_inter (L σ hσ) (O σ hσ),by dsimp only[D];abel⟩
lemma f4 {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (n:ℕ) (α:ag X U n) (β:ag X V n) (heq:J (iy X) (by rintro _ ⟨x,hx,rfl⟩;exact jH hx:iy X '' U⊆U∪V) n α =
  J (iy X) (by rintro _ ⟨x,hx,rfl⟩;exact jI hx:iy X '' V⊆U∪V) n β) :
 ∃ γ:ag X (U∩V) n,
  J (iy X) (by rintro _ ⟨x,hx,rfl⟩;exact hx.1) n γ=α ∧
  J (iy X) (by rintro _ ⟨x,hx,rfl⟩;exact hx.2) n γ=β:=by
 obtain⟨zU,hzU,rfl⟩:=iC α;obtain⟨zV,hzV,rfl⟩:=iC β
 have aU:Q (ContinuousMap.id X) n zU∈bW X (U∪V) n:=by
  cases n with
  | zero=>trivial
  | succ n'=>change aF (U∪V) (ak n' (Q _ _ zU));rw[aj];exact be _ (by rintro _ ⟨x,hx,rfl⟩;exact jH hx) hzU
 have aV:Q (ContinuousMap.id X) n zV∈bW X (U∪V) n:=by
  cases n with
  | zero=>trivial
  | succ n'=>change aF (U∪V) (ak n' (Q _ _ zV));rw[aj];exact be _ (by rintro _ ⟨x,hx,rfl⟩;exact jI hx) hzV
 have R:ag.mk (Q (ContinuousMap.id X) n zU) aU=ag.mk (Q (ContinuousMap.id X) n zV) aV:=heq;rw[iU] at R;obtain⟨w,c,hc,hweq⟩:=R;rw[pushSC_id,pushSC_id] at hweq;obtain⟨c',hc'⟩:=aK hc
 have hU':IsOpen {x:↥(U∪V) | x.val∈U}:=hU.preimage hZ
 have hV':IsOpen {x:↥(U∪V) | x.val∈V}:=hV.preimage hZ
 have r:{x:↥(U∪V) | x.val∈U}∪{x:↥(U∪V) | x.val∈V}=univ:=by ext x;exact⟨fun _ =>iJ _,fun _ =>x.property⟩
 let S':=dI hU' hV' r
 let D':=dn hU' hV' r;obtain⟨cU,cV,hc_split⟩:=bB (bE hU' hV' r n c')
 let cUX:=Q ((aN (U∪V)).comp (aN _)) n cU
 let cVX:=Q ((aN (U∪V)).comp (aN _)) n cV
 have d:aF U cUX:=by rintro σ hσ;obtain⟨τ,hτ,rfl⟩:=aR hσ;rintro _ ⟨s,rfl⟩;exact (τ s).property
 have l:aF V cVX:=by rintro σ hσ;obtain⟨τ,hτ,rfl⟩:=aR hσ;rintro _ ⟨s,rfl⟩;exact (τ s).property
 cases n with
 | zero =>
  let z:SC X 0:=zU-cUX
  have I:S' 0 c'=c':=by simp[S',dI]
  rw[<- hc_split] at I
  have hcs:cUX+cVX=c:=by
   have :=ju (Q (aN (U∪V)) 0) I;rw[map_add,hc'] at this;dsimp only[cUX,cVX];rw[<- aE,<- aE];exact this
  refine⟨ag.mk z trivial,?_,?_⟩
  . change ag.mk (Q (ContinuousMap.id X) 0 z) trivial=ag.mk zU hzU
    exact (iU _ _).mpr ⟨0,-cUX,by simpa using br (-1) d,by simp[pushSC_id,z,sub_eq_add_neg]⟩
  . change ag.mk (Q (ContinuousMap.id X) 0 z) trivial=ag.mk zV hzV
    exact (iU _ _).mpr ⟨w,cVX,l,by
     rw[pushSC_id];dsimp only[z]
     calc zU-cUX-zV=(zU-zV)-cUX:=by abel
       _ =(ak 0 w+c)-cUX:=by rw[hweq]
       _ =(ak 0 w+(cUX+cVX))-cUX:=by rw[hcs]
       _ =ak 0 w+cVX:=by abel⟩
 | succ n' =>
  have v:aF U (ak n' zU):=hzU
  have A:aF V (ak n' zV):=hzV;obtain⟨bU,hbU⟩:=aK (dq subset_union_left v);obtain⟨bV,hbV⟩:=aK (dq subset_union_right A)
  have hbc:ak n' c'=bU-bV:=aP (aN (U∪V)) hJ n' (by
   rw[<- aj,hc',map_sub,hbU,hbV]
   have h1:=ju (ak n') hweq;rw[map_sub,map_add,bO,zero_add] at h1;exact h1.symm)
  have K:aF {x:↥(U∪V) | x.val∈U} bU:=fun σ hσ=>by
   rintro _ ⟨s,rfl⟩
   have h1:(aN (U∪V)).comp σ∈(Q (aN (U∪V)) n' bU).support:=by
    have P:Injective (fun τ:C(Δ n',↥(U∪V))=>(aN (U∪V)).comp τ):=
     fun σ₁ σ₂ h=>it fun t=>ip (ju (fun f:C(Δ n',X)=>f t) h)
    have :=kh P bU σ
    exact kn.mpr (by rw[show Q (aN (U∪V)) n' bU=mapDomain _ _ from rfl,this];exact kn.mp hσ)
   rw[hbU] at h1;exact v _ h1 ⟨s,rfl⟩
  have L:aF {x:↥(U∪V) | x.val∈V} bV:=fun σ hσ=>by
   rintro _ ⟨s,rfl⟩
   have h1:(aN (U∪V)).comp σ∈(Q (aN (U∪V)) n' bV).support:=by
    have P:Injective (fun τ:C(Δ n',↥(U∪V))=>(aN (U∪V)).comp τ):=
     fun σ₁ σ₂ h=>it fun t=>ip (ju (fun f:C(Δ n',X)=>f t) h)
    have :=kh P bV σ
    exact kn.mpr (by rw[show Q (aN (U∪V)) n' bV=mapDomain _ _ from rfl,this];exact kn.mp hσ)
   rw[hbV] at h1;exact A _ h1 ⟨s,rfl⟩
  let dU:=Q (aN (U∪V)) (n'+1) (D' n' bU)
  let dV:=Q (aN (U∪V)) (n'+1) (D' n' bV)
  have D:aF U dU:=be (aN (U∪V)) (by rintro _ ⟨x,hx,rfl⟩;exact hx) (cR hU' hV' r K)
  have E:aF V dV:=be (aN (U∪V)) (by rintro _ ⟨x,hx,rfl⟩;exact hx) (cR hU' hV' r L)
  have I:cUX+cVX=c-ak (n'+1) (Q (aN (U∪V)) (n'+2) (D' (n'+1) c'))-(dU-dV):=by
   have h0:S' (n'+1) c'=c' - ak (n'+1) (D' (n'+1) c')-D' n' (ak n' c'):=rfl;rw[<- hc_split,hbc,map_sub] at h0
   have h1:=ju (Q (aN (U∪V)) (n'+1)) h0;simp only[map_add,map_sub,hc',<- aj] at h1;dsimp only[cUX,cVX,dU,dV];rw[<- aE,<- aE];exact h1
  let z:SC X (n'+1):=zU-cUX-dU
  have q:z=zV+ak (n'+1) (w+Q (aN (U∪V)) (n'+2) (D' (n'+1) c'))+cVX-dV:=by
   dsimp only[z]
   have O:zU=zV+ak (n'+1) w+c:=by rw[<- sub_add_cancel zU zV,hweq];abel
   have T:c=cUX+cVX+ak (n'+1) (Q (aN (U∪V)) (n'+2) (D' (n'+1) c'))+(dU-dV):=by rw[I];abel
   rw[O,T,map_add];abel
  have B:z∈bW X (U∩V) (n'+1):=by
   change aF (U∩V) (ak n' z)
   have F:aF U (ak n' z):=by
    dsimp only[z];rw[map_sub,map_sub];exact b0 (b0 v (b7 d)) (b7 D)
   have H:aF V (ak n' z):=by
    rw[q,map_sub,map_add,map_add,bO,add_zero];exact b0 (dp A (b7 l)) (b7 E)
   exact fun σ hσ=>subset_inter (F σ hσ) (H σ hσ)
  have Y:Q (ContinuousMap.id X) (n'+1) z∈bW X U (n'+1):=by change aF U (ak n' (Q _ _ z));rw[aj];exact be _ (by rintro _ ⟨x,hx,rfl⟩;exact hx.1) B
  have Z:Q (ContinuousMap.id X) (n'+1) z∈bW X V (n'+1):=by change aF V (ak n' (Q _ _ z));rw[aj];exact be _ (by rintro _ ⟨x,hx,rfl⟩;exact hx.2) B
  refine⟨ag.mk z B,?_,?_⟩
  . change ag.mk (Q (ContinuousMap.id X) (n'+1) z) Y=ag.mk zU hzU
    exact (iU _ _).mpr ⟨0,-cUX-dU,b0 (by simpa using br (-1) d) D,by rw[pushSC_id];simp[z,sub_eq_add_neg];abel⟩
  . change ag.mk (Q (ContinuousMap.id X) (n'+1) z) Z=ag.mk zV hzV
    exact (iU _ _).mpr ⟨w+Q (aN (U∪V)) (n'+2) (D' (n'+1) c'),cVX-dV,b0 l E,by
     rw[pushSC_id,q];abel⟩
def bp {n:ℕ} (i:Fin (n+1)) (m:Fin (n+2)):Fin (n+1):=
 if h:m.val<=i.val then ⟨m.val,by omega⟩ else ⟨m.val-1,by omega⟩
def bd {n:ℕ} (i:Fin (n+1)):C(Δ (n+1),Δ n×UI):=
 ⟨fun s =>
  (stdSimplex.map (bp i) s,
   ⟨∑ m:Fin (n+2),if i.val < m.val then s.val m else 0,
    Finset.sum_nonneg fun m _ =>by split_ifs <;> [exact s.2.1 m;exact le_rfl],
    jx (kE fun m _ =>by split_ifs <;> [exact le_rfl;exact s.2.1 m]) (le_of_eq s.2.2)⟩),
  (stdSimplex.continuous_map _).prodMk <|
   (continuous_finsetSum _ fun m _ =>by
    split_ifs
    . exact (h7 m).comp hZ
    . exact h6).subtype_mk _⟩
lemma d5 {ι:Type*} [Fintype ι] (s:stdSimplex ℝ ι):stdSimplex.map id s=s:=stdSimplex.map_id_apply s
lemma af {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (f:ι->κ) (s:stdSimplex ℝ ι) (j:κ) : (stdSimplex.map f s).val j=∑ i∈Finset.univ.filter (fun i=>f i=j),s.val i:=by
 change (FunOnFinite.linearMap ℝ ℝ f s) j=_;rw[FunOnFinite.linearMap_apply_apply];rfl
lemma ex {n:ℕ} (i:Fin (n+1)) :
 bp (n:=n+1) i.castSucc∘succAbove (i.succ.castSucc:Fin (n+3)) =
 bp (n:=n+1) i.succ∘succAbove (i.succ.castSucc:Fin (n+3)):=by
 funext m;apply iA;dsimp only[comp_apply,bp]
 by_cases h:m.val<=i.val
 . rw[succAbove_of_castSucc_lt _ _ (show m.val < i.val+1 by omega)]
   simp only[val_castSucc,val_succ,dif_pos (show m.val<=i.val by omega),dif_pos (show m.val<=i.val+1 by omega)]
 . rw[succAbove_of_le_castSucc _ _ (show i.val+1<=m.val by omega)]
   simp only[val_castSucc,val_succ,dif_neg (show ¬(m.val+1<=i.val) by omega),dif_neg (show ¬(m.val+1<=i.val+1) by omega)]
lemma fN {n:ℕ} (i:Fin (n+1)) : (bd (n:=n+1) i.castSucc).comp (an (i.succ.castSucc:Fin (n+3))) =
 (bd (n:=n+1) i.succ).comp (an (i.succ.castSucc:Fin (n+3))):=by
 ext s
 . change stdSimplex.map (bp i.castSucc) (stdSimplex.map (succAbove (i.succ.castSucc:Fin (n+3))) s) _ =
    stdSimplex.map (bp i.succ) (stdSimplex.map (succAbove (i.succ.castSucc:Fin (n+3))) s) _
   rw[map_comp_apply,map_comp_apply,ex]
 . change (∑ m:Fin (n+3),if i.val < m.val then (stdSimplex.map (succAbove (i.succ.castSucc:Fin (n+3))) s).val m else 0) =
    (∑ m:Fin (n+3),if i.val+1 < m.val then (stdSimplex.map (succAbove (i.succ.castSucc:Fin (n+3))) s).val m else 0)
   refine jN rfl fun m _ =>?_
   by_cases hm:m=i.succ.castSucc
   . subst hm
     have hz:(stdSimplex.map (succAbove (i.succ.castSucc:Fin (n+3))) s).val i.succ.castSucc=0:=by
      rw[af];exact jO fun r hr=>absurd (kj.mp hr).2 (kw _ r)
     simp only[val_castSucc,val_succ,hz,ite_self]
   . have:i.val < m.val↔i.val+1 < m.val:=by have:m.val ≠ i.val+1:=fun h=>hm (iA (by simpa[val_castSucc,val_succ] using h));omega
     simp[this]
lemma fk (n:ℕ) : (bd (n:=n) 0).comp (an 0) =
 (iy (Δ n)).prodMk (hh (Δ n) (1:UI)):=by
 ext s
 . change stdSimplex.map (bp 0) (stdSimplex.map (succAbove 0) s) _ =s.val _;rw[map_comp_apply]
   have:bp (n:=n) 0∘succAbove 0=id:=by funext m;apply iA;simp[bp,Fin.succAbove_zero]
   rw[this,d5];rfl
 . change (∑ m:Fin (n+2),if 0 < m.val then (stdSimplex.map (succAbove 0) s).val m else 0)=1
   have h0:(stdSimplex.map (succAbove 0) s).val 0=0:=by
    rw[af];exact jO fun r hr=>absurd (kj.mp hr).2 (kw 0 r)
   rw[<- (stdSimplex.map (succAbove 0) s).2.2];rw[sum_univ_succ (f:=fun m:Fin (n+2)=>if 0 < m.val then (stdSimplex.map (succAbove 0) s).val m else 0)]
   rw[sum_univ_succ (f:=fun m:Fin (n+2)=>(stdSimplex.map (succAbove 0) s).val m),h0,zero_add];simp
lemma fl (n:ℕ) : (bd (n:=n) (Fin.last n)).comp (an (Fin.last (n+1))) =
 (iy (Δ n)).prodMk (hh (Δ n) (0:UI)):=by
 ext s
 . change stdSimplex.map (bp (Fin.last n)) (stdSimplex.map (succAbove (Fin.last (n+1))) s) _ =s.val _;rw[map_comp_apply]
   have:bp (n:=n) (Fin.last n)∘succAbove (Fin.last (n+1))=id:=by
    funext m;apply iA;simp only[comp_apply,bp,succAbove_last,val_castSucc,val_last,id_eq];rw[dif_pos (Nat.le_of_lt_succ m.isLt)]
   rw[this,d5];rfl
 . change (∑ m:Fin (n+2),if n < m.val then (stdSimplex.map (succAbove (Fin.last (n+1))) s).val m else 0)=0
   refine jO fun m _ =>?_
   split_ifs with hm
   . have heq:m=Fin.last (n+1):=iA (by have :=m.isLt;simp only[val_last];omega)
     subst heq;rw[af];exact jO fun r hr=>absurd (kj.mp hr).2 (kw _ r)
   . rfl
def ck {X Y:Type} [g5 X] [g5 Y] (H:C(X×UI,Y)) (n:ℕ):SC X n →ₗ[ℤ] SC Y (n+1):=
 linearCombination ℤ fun σ =>
  ∑ i:Fin (n+1),(-1:ℤ)^i.val •
   single (H.comp ((σ.prodMap (ContinuousMap.id UI)).comp (bd i))) (1:ℤ)
lemma fw {X Y:Type} [g5 X] [g5 Y] (H:C(X×UI,Y)) (x:SC X 0) :
 ak 0 (ck H 0 x) =
  Q (H.comp ((ContinuousMap.id X).prodMk (hh X 1))) 0 x -
  Q (H.comp ((ContinuousMap.id X).prodMk (hh X 0))) 0 x:=by
 induction x using jJ with
 | zero=>simp
 | add a b ha hb=>simp only[map_add,ha,hb];abel
 | single σ c =>
  rw[show single σ c=c•single σ 1 by simp,map_smul,map_smul,map_smul,map_smul,<- smul_sub]
  congr 1;simp only[ck,linearCombination_single,one_smul];rw[Fin.sum_univ_one];simp only[val_zero,pow_zero,one_smul,bdry_single,pushSC_single]
  have h0:bb 0 (H.comp ((σ.prodMap (ContinuousMap.id UI)).comp (bd (n:=0) 0))) =
   (H.comp ((ContinuousMap.id X).prodMk (hh X 1))).comp σ:=by
   ext s;change H ((σ.prodMap (ContinuousMap.id UI)) (((bd (n:=0) 0).comp (an 0)) s))=H (σ s,1)
   rw[fk];rfl
  have h1:bb 1 (H.comp ((σ.prodMap (ContinuousMap.id UI)).comp (bd (n:=0) 0))) =
   (H.comp ((ContinuousMap.id X).prodMk (hh X 0))).comp σ:=by
   ext s;change H ((σ.prodMap (ContinuousMap.id UI)) (((bd (n:=0) 0).comp (an 1)) s))=H (σ s,0)
   rw[show (0:Fin 1)=Fin.last 0 from rfl,show (1:Fin 2)=Fin.last 1 from rfl,fl];rfl
  rw[sum_univ_two,h0,h1,sub_eq_add_neg];simp
lemma ey {n:ℕ} {i:Fin (n+2)} {r:Fin (n+3)} (h:r.val < i.val) :
 bp (n:=n+1) i∘succAbove r=succAbove ⟨r.val,by omega⟩∘bp (n:=n) ⟨i.val-1,by omega⟩:=by
 funext m;apply iA;dsimp only[comp_apply,bp]
 by_cases h1:m.val < r.val
 . rw[succAbove_of_castSucc_lt r m (show m.val < r.val by omega)]
   simp only[val_castSucc,dif_pos (show m.val<=i.val by omega),dif_pos (show m.val<=i.val-1 by omega)]
   rw[succAbove_of_castSucc_lt _ _ (show m.val < r.val by omega)];rfl
 . rw[succAbove_of_le_castSucc r m (show r.val<=m.val by omega)]
   by_cases h2:m.val+1<=i.val
   . simp only[val_succ,dif_pos h2,dif_pos (show m.val<=i.val-1 by omega)]
     rw[succAbove_of_le_castSucc (⟨r.val,by omega⟩:Fin (n+2)) (⟨m.val,by omega⟩:Fin (n+1)) (show r.val<=m.val by omega)];rfl
   . simp only[val_succ,dif_neg h2,dif_neg (show ¬(m.val<=i.val-1) by omega)]
     have c:r.val<=m.val-1:=by omega
     rw[succAbove_of_le_castSucc (⟨r.val,by omega⟩:Fin (n+2)) (⟨m.val-1,by omega⟩:Fin (n+1)) (by show r.val<=m.val-1;exact c)]
     simp only[val_succ];omega
lemma ez {n:ℕ} {i:Fin (n+2)} {r:Fin (n+3)} (h:i.val+1 < r.val) :
 bp (n:=n+1) i∘succAbove r=succAbove ⟨r.val-1,by omega⟩∘bp (n:=n) ⟨i.val,by omega⟩:=by
 funext m;apply iA;dsimp only[comp_apply,bp]
 by_cases h1:m.val < r.val
 . rw[succAbove_of_castSucc_lt r m (show m.val < r.val by omega)]
   by_cases h2:m.val<=i.val
   . simp only[val_castSucc,dif_pos h2]
     rw[succAbove_of_castSucc_lt _ _ (show m.val < r.val-1 by omega)];rfl
   . simp only[val_castSucc,dif_neg h2]
     rw[succAbove_of_castSucc_lt _ _ (show m.val-1 < r.val-1 by omega)];rfl
 . rw[succAbove_of_le_castSucc r m (show r.val<=m.val by omega)]
   simp only[val_succ,dif_neg (show ¬(m.val+1<=i.val) by omega),dif_neg (show ¬(m.val<=i.val) by omega)]
   rw[succAbove_of_le_castSucc _ _ (show r.val-1<=m.val-1 by omega)]
   simp only[val_succ];omega
lemma f5 {n:ℕ} {i:Fin (n+2)} {r:Fin (n+3)} (h:r.val < i.val) : (bd (n:=n+1) i).comp (an r) =
 ((an ⟨r.val,by omega⟩).prodMap (ContinuousMap.id UI)).comp (bd (n:=n) ⟨i.val-1,by omega⟩):=by
 ext s
 . change stdSimplex.map (bp i) (stdSimplex.map (succAbove r) s) _ =
    stdSimplex.map (succAbove ⟨r.val,by omega⟩) (stdSimplex.map (bp ⟨i.val-1,by omega⟩) s) _
   rw[map_comp_apply,map_comp_apply,ey h]
 . change (∑ m:Fin (n+3),if i.val < m.val then (stdSimplex.map (succAbove r) s).val m else 0) =
    (∑ m:Fin (n+2),if i.val-1 < m.val then s.val m else 0)
   rw[sum_univ_succAbove _ r]
   have hz:(if i.val < r.val then (stdSimplex.map (succAbove r) s).val r else 0)=0:=by rw[if_neg (by omega)]
   rw[hz,zero_add]
   refine jN rfl fun m _ =>?_
   have c:(stdSimplex.map (succAbove r) s).val (r.succAbove m)=s.val m:=by
    rw[af]
    have:Finset.univ.filter (fun q:Fin (n+2)=>r.succAbove q=r.succAbove m)={m}:=by ext q;simp[(succAbove_right_injective (p:=r)).eq_iff]
    rw[this,sum_singleton]
   rw[c];have d:i.val < (r.succAbove m).val↔i.val-1 < m.val:=by
    by_cases hm:m.castSucc < r
    . rw[succAbove_of_castSucc_lt r m hm];simp only[val_castSucc];have:m.val < r.val:=hm;omega
    . rw[succAbove_of_le_castSucc r m (le_of_not_gt hm)];simp only[val_succ];have:r.val<=m.val:=not_lt.mp hm;omega
   simp[d]
lemma f6 {n:ℕ} {i:Fin (n+2)} {r:Fin (n+3)} (h:i.val+1 < r.val) : (bd (n:=n+1) i).comp (an r) =
 ((an ⟨r.val-1,by omega⟩).prodMap (ContinuousMap.id UI)).comp (bd (n:=n) ⟨i.val,by omega⟩):=by
 ext s
 . change stdSimplex.map (bp i) (stdSimplex.map (succAbove r) s) _ =
    stdSimplex.map (succAbove ⟨r.val-1,by omega⟩) (stdSimplex.map (bp ⟨i.val,by omega⟩) s) _
   rw[map_comp_apply,map_comp_apply,ez h]
 . change (∑ m:Fin (n+3),if i.val < m.val then (stdSimplex.map (succAbove r) s).val m else 0) =
    (∑ m:Fin (n+2),if i.val < m.val then s.val m else 0)
   rw[sum_univ_succAbove _ r]
   have hz:(stdSimplex.map (succAbove r) s).val r=0:=by
    rw[af];exact jO fun q hq=>absurd (kj.mp hq).2 (kw r q)
   simp only[hz,ite_self,zero_add]
   refine jN rfl fun m _ =>?_
   have c:(stdSimplex.map (succAbove r) s).val (r.succAbove m)=s.val m:=by
    rw[af]
    have:Finset.univ.filter (fun q:Fin (n+2)=>r.succAbove q=r.succAbove m)={m}:=by ext q;simp[(succAbove_right_injective (p:=r)).eq_iff]
    rw[this,sum_singleton]
   rw[c];have d:i.val < (r.succAbove m).val↔i.val < m.val:=by
    by_cases hm:m.castSucc < r
    . rw[succAbove_of_castSucc_lt r m hm];simp only[val_castSucc]
    . rw[succAbove_of_le_castSucc r m (le_of_not_gt hm)];simp only[val_succ]
      have:r.val<=m.val:=not_lt.mp hm;omega
   simp[d]
lemma fx {X Y:Type} [g5 X] [g5 Y] (H:C(X×UI,Y)) (n:ℕ) (x:SC X (n+1)) :
 ak (n+1) (ck H (n+1) x)+ck H n (ak n x) =
  Q (H.comp ((ContinuousMap.id X).prodMk (hh X 1))) (n+1) x -
  Q (H.comp ((ContinuousMap.id X).prodMk (hh X 0))) (n+1) x:=by
 induction x using jJ with
 | zero=>simp
 | add a b ha hb =>
  simp only[map_add]
  rw[show ak (n+1) (ck H (n+1) a)+ak (n+1) (ck H (n+1) b) +
   (ck H n (ak n a)+ck H n (ak n b)) =
   (ak (n+1) (ck H (n+1) a)+ck H n (ak n a)) +
   (ak (n+1) (ck H (n+1) b)+ck H n (ak n b)) by abel,ha,hb];abel
 | single σ c =>
  rw[show single σ c=c•single σ 1 by simp,map_smul,map_smul,map_smul,map_smul,map_smul,map_smul,<- smul_add,<- smul_sub]
  congr 1
  let g (i:Fin (n+2)) (r:Fin (n+3)):SC Y (n+1):=
   (-1:ℤ)^(i.val+r.val) •
    single (H.comp ((σ.prodMap (ContinuousMap.id UI)).comp ((bd i).comp (an r)))) 1
  have hL:ak (n+1) (ck H (n+1) (single σ 1))=∑ i:Fin (n+2),∑ r:Fin (n+3),g i r:=by
   simp only[ck,linearCombination_single,map_sum,map_smul,bdry_single,Finset.smul_sum,smul_smul]
   refine jN rfl fun i _ =>jN rfl fun r _ =>?_;rw[one_mul,<- pow_add];simp only[g,bb,comp_assoc]
  have hR:ck H n (ak n (single σ 1)) =
   ∑ p:Fin (n+2)×Fin (n+1),
    (-1:ℤ)^(p.1.val+p.2.val) •
     single (H.comp (((bb p.1 σ).prodMap (ContinuousMap.id UI)).comp (bd p.2))) 1:=by
   simp only[bdry_single,map_sum,map_smul,ck,linearCombination_single,Finset.smul_sum,smul_smul];rw[Fintype.sum_prod_type]
   refine jN rfl fun r _ =>jN rfl fun i _ =>?_;rw[one_mul,<- pow_add]
  have l (i:Fin (n+2)):∑ r:Fin (n+3),g i r =
   (g i i.castSucc+g i i.succ) +
   (∑ r∈Finset.univ.filter (fun r:Fin (n+3)=>r.val < i.val),g i r +
    ∑ r∈Finset.univ.filter (fun r:Fin (n+3)=>i.val+1 < r.val),g i r):=by
   have I:Disjoint ({i.castSucc,i.succ}:Finset _) (Finset.univ.filter (fun r:Fin (n+3)=>r.val < i.val)):=
    Finset.disjoint_left.mpr fun r h1 h2=>by
     simp only[Finset.mem_insert,Finset.mem_singleton,mem_filter,Finset.mem_univ,true_and] at h1 h2;rcases h1 with rfl | rfl <;> simp at h2 <;> omega
   have K:Disjoint ({i.castSucc,i.succ}:Finset _) (Finset.univ.filter (fun r:Fin (n+3)=>i.val+1 < r.val)):=
    Finset.disjoint_left.mpr fun r h1 h2=>by
     simp only[Finset.mem_insert,Finset.mem_singleton,mem_filter,Finset.mem_univ,true_and] at h1 h2;rcases h1 with rfl | rfl <;> simp at h2 <;> omega
   have L:Disjoint (Finset.univ.filter (fun r:Fin (n+3)=>r.val < i.val))
    (Finset.univ.filter (fun r:Fin (n+3)=>i.val+1 < r.val)):=
    Finset.disjoint_left.mpr fun r h1 h2=>by simp only[mem_filter,Finset.mem_univ,true_and] at h1 h2;omega
   have huniv:({i.castSucc,i.succ}:Finset _) ∪
    (Finset.univ.filter (fun r:Fin (n+3)=>r.val < i.val) ∪
     Finset.univ.filter (fun r:Fin (n+3)=>i.val+1 < r.val))=Finset.univ:=by
    ext r;simp only[Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_filter,Finset.mem_univ,true_and,iff_true]
    by_cases h1:r.val < i.val
    . exact jI (jH h1)
    . by_cases h2:i.val+1 < r.val
      . exact jI (jI h2)
      . by_cases h3:r.val=i.val
        . exact jH (jH (iA (by simpa[val_castSucc] using h3)))
        . exact jH (jI (iA (by simp only[val_succ];omega)))
   conv_lhs=>rw[<- huniv]
   rw[sum_union (Finset.disjoint_union_right.mpr ⟨I,K⟩),sum_union L,
    Finset.sum_pair (by intro h;have :=ju Fin.val h;simp at this)]
  have v:∑ i:Fin (n+2),(g i i.castSucc+g i i.succ) =
   Q (H.comp ((ContinuousMap.id X).prodMk (hh X 1))) (n+1) (single σ 1) -
   Q (H.comp ((ContinuousMap.id X).prodMk (hh X 0))) (n+1) (single σ 1):=by
   have A (i:Fin (n+1)):g i.castSucc i.castSucc.succ+g i.succ i.castSucc.succ=0:=by
    dsimp only[g]
    have E:i.castSucc.succ=i.succ.castSucc:=iA (by simp)
    have F:(bd (n:=n+1) i.castSucc).comp (an i.castSucc.succ) =
     (bd (n:=n+1) i.succ).comp (an i.castSucc.succ):=by
     rw[E];exact fN i
    rw[F,<- add_smul]
    have hpow:(-1:ℤ)^(i.val+(i.val+1))+(-1:ℤ)^((i.val+1)+(i.val+1))=0:=by
     rw[show i.val+(i.val+1)=2*i.val+1 by ring,show i.val+1+(i.val+1)=2*(i.val+1) by ring]
     simp[pow_add,pow_mul]
    simp
   rw[sum_add_distrib,sum_univ_succ (fun i=>g i i.castSucc),sum_univ_castSucc (fun i=>g i i.succ)]
   have d:(∑ i:Fin (n+1),g i.succ i.succ.castSucc)+(∑ i:Fin (n+1),g i.castSucc i.castSucc.succ)=0:=by
    rw[<- sum_add_distrib]
    exact jO fun i _ =>by
     have heq:g i.succ i.succ.castSucc=g i.succ i.castSucc.succ:=ju (g i.succ) (iA rfl);rw[heq];exact (add_comm _ _).trans (A i)
   rw[show (g 0 (Fin.castSucc 0)+∑ i:Fin (n+1),g i.succ i.succ.castSucc)+(∑ i:Fin (n+1),g i.castSucc i.castSucc.succ +
    g (Fin.last (n+1)) (Fin.last (n+1)).succ) =
    g 0 (Fin.castSucc 0)+((∑ i:Fin (n+1),g i.succ i.succ.castSucc)+∑ i:Fin (n+1),g i.castSucc i.castSucc.succ) +
    g (Fin.last (n+1)) (Fin.last (n+1)).succ by abel,d,add_zero]
   dsimp only[g];rw[show (0:Fin (n+2)).castSucc=(0:Fin (n+3)) from rfl,show (Fin.last (n+1)).succ=Fin.last (n+2) from rfl,fk,fl]
   have hp1:(-1:ℤ)^((0:Fin (n+2)).val+(0:Fin (n+3)).val)=1:=by simp
   have hp2:(-1:ℤ)^((Fin.last (n+1)).val+(Fin.last (n+2)).val)=-1:=by rw[val_last,val_last,show n+1+(n+2)=2*(n+1)+1 by ring];simp[pow_add,pow_mul]
   rw[hp1,hp2,one_smul,neg_one_smul,pushSC_single,pushSC_single,sub_eq_add_neg];rfl
  have D:∑ i:Fin (n+2),
   (∑ r∈Finset.univ.filter (fun r:Fin (n+3)=>r.val < i.val),g i r +
    ∑ r∈Finset.univ.filter (fun r:Fin (n+3)=>i.val+1 < r.val),g i r) =
   - ck H n (ak n (single σ 1)):=by
   rw[hR,sum_add_distrib,<- sum_neg_distrib]
   let fR (p:Fin (n+2)×Fin (n+1)):SC Y (n+1):=
    - ((-1:ℤ)^(p.1.val+p.2.val) •
     single (H.comp (((bb p.1 σ).prodMap (ContinuousMap.id UI)).comp (bd p.2))) 1)
   have B:∑ p:Fin (n+2)×Fin (n+1),fR p =
    ∑ p∈Finset.univ.filter (fun p:Fin (n+2)×Fin (n+1)=>p.1.val<=p.2.val),fR p +
    ∑ p∈Finset.univ.filter (fun p:Fin (n+2)×Fin (n+1)=>p.2.val < p.1.val),fR p:=by
    rw[<- sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2=>by omega)]
    congr 1;ext p;simp[le_or_gt]
   rw[show (∑ p:Fin (n+2)×Fin (n+1),- ((-1:ℤ)^(p.1.val+p.2.val)•_))=∑ p,fR p from rfl,B];congr 1
   ·
    rw[Finset.sum_sigma'];refine sum_bij
     (fun x hx=>(⟨x.2.val,by have :=(kj.mp (km.mp hx).2).2;have :=x.1.isLt;omega⟩,
      ⟨x.1.val-1,by have :=(kj.mp (km.mp hx).2).2;have :=x.1.isLt;omega⟩))
     (fun x hx=>by
      have :=(kj.mp (km.mp hx).2).2
      exact kj.mpr ⟨g9 _,by dsimp;omega⟩)
     (fun x1 hx1 x2 hx2 he=>by
      have h1:=(kj.mp (km.mp hx1).2).2
      have h2:=(kj.mp (km.mp hx2).2).2
      have hp:=Prod.mk.inj he
      have hr:x1.2=x2.2:=iA (by have :=ju (fun q:Fin (n+2)=>q.val) hp.1;exact this)
      have hi:x1.1=x2.1:=iA (by have :=ju (fun q:Fin (n+1)=>q.val) hp.2;dsimp at this;omega)
      exact Sigma.ext hi (heq_of_eq hr))
     (fun p hp=>by
      have hle:=(kj.mp hp).2
      refine⟨⟨⟨p.2.val+1,by have :=p.2.isLt;omega⟩,⟨p.1.val,by have :=p.1.isLt;omega⟩⟩,
       km.mpr ⟨g9 _,kj.mpr ⟨g9 _,by dsimp;omega⟩⟩,
       iq (iA rfl) (iA rfl)⟩)
     (fun x hx=>by
      have hlt:=(kj.mp (km.mp hx).2).2;dsimp only[g,fR,bb]
      rw[show (σ.prodMap (ContinuousMap.id UI)).comp ((bd x.1).comp (an x.2)) =
       (σ.prodMap (ContinuousMap.id UI)).comp (((an ⟨x.2.val,by omega⟩).prodMap (ContinuousMap.id UI)).comp (bd ⟨x.1.val-1,by omega⟩)) from
       ju (ContinuousMap.comp _) (f5 hlt)]
      have hsm:H.comp ((σ.prodMap (ContinuousMap.id UI)).comp (((an ⟨x.2.val,by omega⟩).prodMap (ContinuousMap.id UI)).comp (bd ⟨x.1.val-1,by omega⟩))) =
       H.comp (((σ.comp (an ⟨x.2.val,by omega⟩)).prodMap (ContinuousMap.id UI)).comp (bd ⟨x.1.val-1,by omega⟩)):=by
       ext s;rfl
      rw[hsm,<- neg_smul];congr 1
      have:x.1.val+x.2.val=(x.2.val+(x.1.val-1))+1:=by omega
      rw[this,pow_succ,mul_neg_one])
   ·
    rw[Finset.sum_sigma'];refine sum_bij
     (fun x hx=>(⟨x.2.val-1,by have :=(kj.mp (km.mp hx).2).2;have :=x.2.isLt;omega⟩,
      ⟨x.1.val,by have :=(kj.mp (km.mp hx).2).2;have :=x.1.isLt;omega⟩))
     (fun x hx=>by
      have :=(kj.mp (km.mp hx).2).2
      exact kj.mpr ⟨g9 _,by dsimp;omega⟩)
     (fun x1 hx1 x2 hx2 he=>by
      have h1:=(kj.mp (km.mp hx1).2).2
      have h2:=(kj.mp (km.mp hx2).2).2
      have hp:=Prod.mk.inj he
      have hi:x1.1=x2.1:=iA (by have :=ju (fun q:Fin (n+1)=>q.val) hp.2;exact this)
      have hr:x1.2=x2.2:=iA (by have :=ju (fun q:Fin (n+2)=>q.val) hp.1;dsimp at this;omega)
      exact Sigma.ext hi (heq_of_eq hr))
     (fun p hp=>by
      have hlt:=(kj.mp hp).2
      refine⟨⟨⟨p.2.val,by have :=p.2.isLt;omega⟩,⟨p.1.val+1,by have :=p.1.isLt;omega⟩⟩,
       km.mpr ⟨g9 _,kj.mpr ⟨g9 _,by dsimp;omega⟩⟩,
       iq (iA rfl) (iA rfl)⟩)
     (fun x hx=>by
      have hgt:=(kj.mp (km.mp hx).2).2;dsimp only[g,fR,bb]
      rw[show (σ.prodMap (ContinuousMap.id UI)).comp ((bd x.1).comp (an x.2)) =
       (σ.prodMap (ContinuousMap.id UI)).comp (((an ⟨x.2.val-1,by omega⟩).prodMap (ContinuousMap.id UI)).comp (bd ⟨x.1.val,by omega⟩)) from
       ju (ContinuousMap.comp _) (f6 hgt)]
      have hsm:H.comp ((σ.prodMap (ContinuousMap.id UI)).comp (((an ⟨x.2.val-1,by omega⟩).prodMap (ContinuousMap.id UI)).comp (bd ⟨x.1.val,by omega⟩))) =
       H.comp (((σ.comp (an ⟨x.2.val-1,by omega⟩)).prodMap (ContinuousMap.id UI)).comp (bd ⟨x.1.val,by omega⟩)):=by
       ext s;rfl
      rw[hsm,<- neg_smul];congr 1
      have:x.1.val+x.2.val=((x.2.val-1)+x.1.val)+1:=by omega
      rw[this,pow_succ,mul_neg_one])
  rw[hL,sum_congr rfl fun i _ =>l i,sum_add_distrib,v,D];abel
lemma f7 {X Y:Type} [g5 X] [g5 Y] {A:Set X} {B:Set Y} (H:C(X×UI,Y)) (hAB:∀ a∈A,∀ t:UI,H (a,t)∈B) (n:ℕ) {x:SC X n} (hx:aF A x):aF B (ck H n x):=by
 rw[<- sum_single x,Finsupp.sum,map_sum]
 refine cH _ _ fun σ hσ=>?_
 rw[show single σ (x σ)=(x σ)•single σ 1 by simp,map_smul]
 refine br (x σ) ?_;simp only[ck,linearCombination_single,one_smul]
 refine cH _ _ fun i _ =>br _ (dJ ?_ 1);rintro _ ⟨s,rfl⟩;exact hAB _ (hx σ hσ ⟨(bd i s).1,rfl⟩) (bd i s).2
theorem c5 {X Y:Type} [g5 X] [g5 Y] {A:Set X} {B:Set Y} {f g:C(X,Y)} (hf:f '' A⊆B) (hg:g '' A⊆B) (H:C(X×UI,Y)) (h0:∀ x,H (x,0)=f x) (h1:∀ x,H (x,1)=g x) (hAB:∀ a∈A,∀ t:UI,H (a,t)∈B) (n:ℕ) :
 J f hf n=J g hg n:=by
 refine ir fun α=>?_;obtain⟨z,hz,rfl⟩:=iC α;rw[pushRelH_mk,pushRelH_mk,iU]
 have c:H.comp ((ContinuousMap.id X).prodMk (hh X 0))=f:=it h0
 have d:H.comp ((ContinuousMap.id X).prodMk (hh X 1))=g:=it h1
 cases n with
 | zero =>
  refine⟨- ck H 0 z,0,aB B 0,?_⟩;rw[add_zero,map_neg,fw,c,d];abel
 | succ n' =>
  refine⟨- ck H (n'+1) z,- ck H n' (ak n' z),
   by simpa using br (-1) (f7 H hAB n' hz),?_⟩
  have :=fx H n' z;rw[c,d] at this
  rw[map_neg];exact eq_of_sub_eq_zero (by rw[show Q f (n'+1) z-Q g (n'+1) z-(-ak (n'+1) (ck H (n'+1) z)+-ck H n' (ak n' z))=(ak (n'+1) (ck H (n'+1) z)+ck H n' (ak n' z))-(Q g (n'+1) z-Q f (n'+1) z) by abel,this,sub_self])
def av {X Y:Type} [g5 X] [g5 Y] (e:X ≃ₕ Y) (n:ℕ):ag X ∅ n ≃ₗ[ℤ] ag Y ∅ n:=
 LinearEquiv.ofLinearMap
  (J e.toFun (by simp) n)
  (J e.invFun (by simp) n)
  (by
   rw[cv]
   obtain⟨H⟩:=e.right_inv
   have :=c5 (A:=∅) (B:=∅) (by simp) (by simp)
    ⟨fun p=>H (p.2,p.1),H.continuous.comp continuous_swap⟩
    (fun y=>H.apply_zero y) (fun y=>H.apply_one y) (fun _ ha _ =>ha.elim) n
   exact this.trans (dz n))
  (by
   rw[cv]
   obtain⟨H⟩:=e.left_inv
   have :=c5 (A:=∅) (B:=∅) (by simp) (by simp)
    ⟨fun p=>H (p.2,p.1),H.continuous.comp continuous_swap⟩
    (fun x=>H.apply_zero x) (fun x=>H.apply_one x) (fun _ ha _ =>ha.elim) n
   exact this.trans (dz n))
def ci (X:Type) [g5 X]:ag X ∅ 0 →ₗ[ℤ] ℤ:=
 Submodule.liftQ _ (d3.comp (bW X ∅ 0).subtype) fun ⟨z,_⟩ hz=>by
  simp only[mem_comap,coe_subtype,gd,mem_sup,LinearMap.mem_range] at hz;obtain⟨_,⟨w,rfl⟩,e,he,heq⟩:=hz;rw[am he,add_zero] at heq;change d3 z=0;rw[<- heq,gh]
def b9 (X:Type) [g5 X] [ContractibleSpace X]:X ≃ₕ Unit:=
 let hx:∃ x0:X,Homotopic (ContinuousMap.id X) (hh X x0):=(contractible_iff_id_nullhomotopic X).mp inferInstance
 ⟨hh X (),hh Unit hx.choose,hx.choose_spec.symm,Homotopic.refl _⟩
lemma ah {X:Type} [g5 X] [ContractibleSpace X] (n:ℕ) :
 Subsingleton (ag X ∅ (n+1)):=by
 have heq:=av (b9 X) (n+1)
 have hunit:Subsingleton (ag Unit ∅ (n+1)):=by
  refine subsingleton_iff_forall_eq 0 |>.mpr fun α=>?_;obtain⟨z,hz,rfl⟩:=iC α;rw[iz]
  let c (m:ℕ):C(Δ m,Unit):=hh _ ()
  have d:z=single (c (n+1)) (z (c (n+1))):=by ext σ;have:σ=c (n+1):=it fun _ =>rfl;rw[this];simp
  have l (m:ℕ):ak m (single (c (m+1)) 1) =
   (if Even m then (0:ℤ) else 1)•single (c m) 1:=by
   rw[bdry_single]
   have q:∀ i:Fin (m+2),bb i (c (m+1))=c m:=fun _ =>it fun _ =>rfl
   simp_rw[q,<- Finset.sum_smul]
   congr 1;rw[Fin.sum_univ_eq_sum_range (fun i=>(-1:ℤ)^i) (m+2)]
   clear q
   induction m with
   | zero=>simp[sum_range_succ]
   | succ m ih =>
    rw[sum_range_succ,ih]
    by_cases hm:Even m
    . have hne:¬ Even (m+1):=by simpa[Nat.even_add_one] using hm
      rw[if_pos hm,if_neg hne,zero_add,show m+1+1=m+2 by omega,Even.neg_one_pow (hm.add (by decide:Even 2))]
    . have hev:Even (m+1):=by simpa[Nat.even_add_one] using hm
      rw[if_neg hm,if_pos hev,show m+1+1=(m+1)+1 by rfl,Odd.neg_one_pow hev.add_one];norm_num
  by_cases hn:Even n
  ·
   refine⟨z (c (n+1))•single (c (n+2)) 1,0,aB ∅ _,?_⟩
   rw[add_zero,map_smul,l (n+1),if_neg (by simpa[Nat.even_add_one] using hn),one_smul,smul_single,jm,je,<- d]
  ·
   have hb0:ak n z=0:=am hz
   rw[d,show single (c (n+1)) (z (c (n+1)))=z (c (n+1))•single (c (n+1)) 1 by simp,jq,l n,if_neg hn,jn] at hb0
   have hzc:z (c (n+1))=0:=by
    have :=ju (fun f=>f (c n)) hb0
    rw[Finsupp.smul_apply,single_eq_same,smul_eq_mul,mul_one] at this;exact this
   exact⟨0,0,aB ∅ _,by rw[add_zero,map_zero,d,hzc,Finsupp.single_zero]⟩
 exact heq.toEquiv.subsingleton
lemma bL {X:Type} [g5 X] [ContractibleSpace X] :
 Bijective (ci X):=by
 let heq:=av (b9 X) 0
 have hcomp:ci X=(ci Unit).comp heq.toLinearMap:=ir fun α=>by
  obtain⟨z,hz,rfl⟩:=iC α
  have:heq (ag.mk z hz)=J (b9 X).toFun (by simp) 0 (ag.mk z hz):=rfl
  change ci X (ag.mk z hz)=ci Unit (heq (ag.mk z hz));rw[this,pushRelH_mk];change d3 z=d3 (Q _ 0 z);rw[aug_pushSC]
 rw[hcomp]
 have c:Bijective (ci Unit):=by
  let c0:C(Δ 0,Unit):=hh _ ();constructor
  . intro α₁ α₂ h;rw[<- sub_eq_zero,<- map_sub] at h;rw[<- sub_eq_zero];obtain⟨z,hz,hrep⟩:=iC (α₁ - α₂)
    rw[<- hrep] at h ⊢
    have hzc:z c0=0:=by
     have d:z=single c0 (z c0):=by ext σ;have:σ=c0:=it fun _ =>rfl;rw[this];simp
     change d3 z=0 at h;rw[d,show single c0 (z c0)=z c0•single c0 1 by simp,map_smul,aug_single] at h
     simpa using h
    have:z=0:=by ext σ;have:σ=c0:=it fun _ =>rfl;rw[this];simp[hzc]
    rw[ag.mk_eq_zero_iff];exact⟨0,0,aB ∅ 0,by simp[this]⟩
  . intro n;exact⟨ag.mk (single c0 n) trivial,by change d3 (single c0 n)=n;simp[d3]⟩
 exact c.comp heq.bijective
lemma bH {X:Type} [g5 X] [PathConnectedSpace X] :
 Bijective (ci X):=by
 let x0:X:=Classical.arbitrary X
 let c0:C(Δ 0,X):=hh _ x0;constructor
 . intro α₁ α₂ h;rw[<- sub_eq_zero,<- map_sub] at h;rw[<- sub_eq_zero];obtain⟨z,hz,hrep⟩:=iC (α₁ - α₂)
   rw[<- hrep] at h ⊢;change d3 z=0 at h;rw[iz]
   have c (σ:C(Δ 0,X)):∃ γ:C(Δ 1,X),ak 0 (single γ 1)=single σ 1-single c0 1:=by
    obtain⟨p⟩:=PathConnectedSpace.joined x0 (σ (vertex 0))
    let γ:C(Δ 1,X):=p.toContinuousMap.comp ⟨fun s=>⟨s.val 1,s.2.1 1,by
     have :=s.2.2;rw[sum_univ_two] at this;linarith [s.2.1 0]⟩,
     ((h7 1).comp hZ).subtype_mk _⟩
    refine⟨γ,?_⟩;rw[bdry_single,sum_univ_two]
    have hf0:bb 0 γ=σ:=it fun s=>by
     have hs:s=vertex 0:=hI _ _;rw[hs];change p ⟨(an 0 (vertex 0)).val 1,_⟩=σ (vertex 0)
     have h1:(an (n:=0) 0 (vertex 0)).val 1=1:=by
      change (stdSimplex.map (succAbove 0) (vertex 0)).val 1=1;rw[af];simp
     exact (ju p (ip h1:(⟨(an (n:=0) 0 (vertex 0)).val 1,_⟩:UI)=1)).trans p.target
    have hf1:bb 1 γ=c0:=it fun s=>by
     have hs:s=vertex 0:=hI _ _;rw[hs];change p ⟨(an (n:=0) 1 (vertex 0)).val 1,_⟩=x0
     have h0:(an (n:=0) 1 (vertex 0)).val 1=0:=by
      change (stdSimplex.map (succAbove 1) (vertex 0)).val 1=0;rw[af];simp[succAbove]
     exact (ju p (ip h0:(⟨(an (n:=0) 1 (vertex 0)).val 1,_⟩:UI)=0)).trans p.source
    simp[hf0,hf1,sub_eq_add_neg]
   choose γ hγ using c
   refine⟨∑ σ∈z.support,(z σ)•single (γ σ) 1,0,aB ∅ 0,?_⟩;rw[add_zero,map_sum]
   have:∑ σ∈z.support,ak 0 ((z σ)•single (γ σ) 1)=z-(d3 z)•single c0 1:=by
    simp_rw[map_smul,hγ,smul_sub,sum_sub_distrib,<- Finset.sum_smul]
    congr 1
    . conv_rhs=>rw[<- sum_single z]
      exact jN rfl fun σ _ =>by simp
    . congr 1;rw[show d3 z=d3 (Finsupp.sum z single) by rw[sum_single]]
      simp only[Finsupp.sum,map_sum]
      refine jN rfl fun σ _ =>?_
      rw[show single σ (z σ)=(z σ)•single σ 1 by simp,map_smul,aug_single,smul_eq_mul,mul_one]
   rw[this,h,zero_smul,sub_zero]
 . intro n;exact⟨ag.mk (single c0 n) trivial,by change d3 (single c0 n)=n;simp[d3]⟩
abbrev cw (n:ℕ):=↥(sphere (0:g6 (Fin (n+1))) 1)
def bh (n:ℕ):Set (cw (n+1)):={x | -(1:ℝ)/2 < x.val 0}
def bQ (n:ℕ):Set (cw (n+1)):={x | x.val 0 < (1:ℝ)/2}
lemma dK (n:ℕ):IsOpen (bh n):=iS h6 ((iB 2 _ 0).comp hZ)
lemma dL (n:ℕ):IsOpen (bQ n):=iS ((iB 2 _ 0).comp hZ) h6
lemma cz (n:ℕ):bh n∪bQ n=univ:=by
 ext x;simp only[bh,bQ,mem_union,mem_ofPred_eq,mem_univ,iff_true]
 by_cases h:0 < x.val 0 <;> [exact jH (by linarith);exact jI (by linarith)]
lemma cs (n:ℕ) (sgn:ℝ) (hs:sgn=1∨sgn=-1) :
 ContractibleSpace ↥{x:cw (n+1) | 0 < sgn*x.val 0+1/2}:=by
 let c:cw (n+1):=⟨EuclideanSpace.single 0 sgn,by
  rw[mem_sphere,dist_zero_right];rcases hs with rfl | rfl <;> simp⟩
 have B:0 < sgn*c.val 0+1/2:=by rcases hs with rfl | rfl <;> simp[c] <;> norm_num
 have hne (t:UI) (x:cw (n+1)) (hx:0 < sgn*x.val 0+1/2) :
  (1-(t:ℝ))•x.val+(t:ℝ)•c.val ≠ 0:=by
  intro h0
  have F:‖x.val‖=1:=by simpa[mem_sphere,io] using x.property
  have hc:(1-(t:ℝ))•x.val=- ((t:ℝ)•c.val):=eq_neg_of_add_eq_zero_left h0
  have s:(1-(t:ℝ))*x.val 0+(t:ℝ)*sgn=0:=by
   have :=ju (fun v:g6 (Fin (n+2))=>v 0) h0
   simpa[c] using this
  by_cases ht1:(t:ℝ)=1
  . rw[ht1] at s;rcases hs with rfl | rfl <;> norm_num at s
  . have L:0 < 1-(t:ℝ):=lt_of_le_of_ne (i6.mpr t.2.2) (Ne.symm (sub_ne_zero.mpr (Ne.symm ht1)))
    have r:=ju norm hc
    rw[norm_smul,norm_neg,norm_smul,norm_of_nonneg (le_of_lt L),norm_of_nonneg t.2.1,
     F,show ‖c.val‖=1 by simpa[mem_sphere,io] using c.property,je,je] at r
    have D:(t:ℝ)=1/2:=by linarith
    rw[D] at s;rcases hs with rfl | rfl <;> linarith
 rw[contractible_iff_id_nullhomotopic]
 let Hfun (p:UI×↥{x:cw (n+1) | 0 < sgn*x.val 0+1/2}):g6 (Fin (n+2)):=
  let v:=(1-(p.1:ℝ))•p.2.val.val+(p.1:ℝ)•c.val
  ‖v‖⁻¹•v
 have H (p):Hfun p∈sphere (0:g6 (Fin (n+2))) 1:=by
  rw[mem_sphere,dist_zero_right];dsimp only[Hfun];rw[norm_smul,norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne p.1 p.2.val p.2.property))]
 have l (p):0 < sgn*(Hfun p) 0+1/2:=by
  have I:=hne p.1 p.2.val p.2.property
  have d:0 < ‖(1-(p.1:ℝ))•p.2.val.val+(p.1:ℝ)•c.val‖:=norm_pos_iff.mpr I
  have hnorm_le:‖(1-(p.1:ℝ))•p.2.val.val+(p.1:ℝ)•c.val‖<=1:=by
   calc _ <=‖(1-(p.1:ℝ))•p.2.val.val‖+‖(p.1:ℝ)•c.val‖:=norm_add_le _ _
     _ =(1-(p.1:ℝ))+(p.1:ℝ):=by
       rw[norm_smul,norm_smul,norm_of_nonneg (sub_nonneg.mpr p.1.2.2),norm_of_nonneg p.1.2.1,
           show ‖p.2.val.val‖=1 by simpa[mem_sphere,io] using p.2.val.property,
           show ‖c.val‖=1 by simpa[mem_sphere,io] using c.property];ring
     _ =1:=by ring
  have hnum:- (1/2) < sgn*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn):=by
   have hss:sgn*sgn=1:=by rcases hs with rfl | rfl <;> norm_num
   have heq:sgn*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn)=(1-(p.1:ℝ))*(sgn*p.2.val.val 0)+(p.1:ℝ):=by
    calc sgn*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn)
        = (1-(p.1:ℝ))*(sgn*p.2.val.val 0)+(p.1:ℝ)*(sgn*sgn):=by ring
      _ =(1-(p.1:ℝ))*(sgn*p.2.val.val 0)+(p.1:ℝ):=by rw[hss,mul_one]
   rw[heq]
   have hx:-(1/2:ℝ) < sgn*p.2.val.val 0:=by linarith [show 0 < sgn*p.2.val.val 0+1/2 from p.2.property]
   by_cases ht1:(p.1:ℝ)=1
   . rw[ht1];norm_num
   . have E:0 < 1-(p.1:ℝ):=sub_pos.mpr (lt_of_le_of_ne p.1.2.2 ht1)
     have :=mul_lt_mul_of_pos_left hx E;linarith [p.1.2.1]
  change 0 < sgn*(‖(1-(p.1:ℝ))•p.2.val.val+(p.1:ℝ)•c.val‖⁻¹*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn))+1/2
  by_cases hsign:0<=sgn*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn)
  . have hnn:0<=‖(1-(p.1:ℝ))•p.2.val.val+(p.1:ℝ)•c.val‖⁻¹*(sgn*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn)):=jg (inv_nonneg.mpr (iD _)) hsign
    have K:sgn*(‖(1-(p.1:ℝ))•p.2.val.val+(p.1:ℝ)•c.val‖⁻¹*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn)) =
     ‖(1-(p.1:ℝ))•p.2.val.val+(p.1:ℝ)•c.val‖⁻¹*(sgn*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn)):=by ring
    linarith [hnn,K]
  ·
   have q:‖(1-(p.1:ℝ))•p.2.val.val+(p.1:ℝ)•c.val‖ ^ 2 =
    (1-(p.1:ℝ))^2+(p.1:ℝ)^2+2*(1-(p.1:ℝ))*(p.1:ℝ)*(sgn*p.2.val.val 0):=by
    rw[norm_add_sq_real,norm_smul,norm_smul,norm_of_nonneg (sub_nonneg.mpr p.1.2.2),norm_of_nonneg p.1.2.1,
     show ‖p.2.val.val‖=1 by simpa[mem_sphere,io] using p.2.val.property,
     show ‖c.val‖=1 by simpa[mem_sphere,io] using c.property]
    have:inner ℝ p.2.val.val c.val=sgn*p.2.val.val 0:=by simp[c,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    rw[inner_smul_left,inner_smul_right];simp[this];ring
   have:(sgn*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn))^2 <
    (1/2:ℝ)^2*‖(1-(p.1:ℝ))•p.2.val.val+(p.1:ℝ)•c.val‖ ^ 2:=by
    rw[q]
    have hss:sgn*sgn=1:=by rcases hs with rfl | rfl <;> norm_num
    have heq:sgn*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn)=(1-(p.1:ℝ))*(sgn*p.2.val.val 0)+(p.1:ℝ):=by
     calc sgn*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn)
         = (1-(p.1:ℝ))*(sgn*p.2.val.val 0)+(p.1:ℝ)*(sgn*sgn):=by ring
       _ =(1-(p.1:ℝ))*(sgn*p.2.val.val 0)+(p.1:ℝ):=by rw[hss,mul_one]
    rw[heq];have hp2:0 < sgn*p.2.val.val 0+1/2:=p.2.property
    push Not at hsign;rw[heq] at hsign
    have ht1:0<=(p.1:ℝ)∧(p.1:ℝ)<=1:=p.1.2
    have hlt_a:(1-(p.1:ℝ))*(sgn*p.2.val.val 0)+(p.1:ℝ) < 0:=hsign
    have hgt_b:-(1/2:ℝ)*(1-(p.1:ℝ))+(p.1:ℝ) < (1-(p.1:ℝ))*(sgn*p.2.val.val 0)+(p.1:ℝ):=by nlinarith [ht1.1,ht1.2]
    nlinarith [ht1.1,ht1.2,iH (1-(p.1:ℝ)),iH (p.1:ℝ),iH (1-2*(p.1:ℝ))]
   have hdiv:|sgn*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn)| <
    (1/2:ℝ)*‖(1-(p.1:ℝ))•p.2.val.val+(p.1:ℝ)•c.val‖:=by
    nlinarith [iG (sgn*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn)),jB (sgn*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn)),d]
   have hgt:-(1/2:ℝ)*‖(1-(p.1:ℝ))•p.2.val.val+(p.1:ℝ)•c.val‖ <
    sgn*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn):=by linarith [neg_lt_of_abs_lt hdiv]
   have :=(lt_div_iff₀ d).mpr hgt;change 0 < sgn*(‖_‖⁻¹*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn))+1/2
   have:sgn*(‖(1-(p.1:ℝ))•p.2.val.val+(p.1:ℝ)•c.val‖⁻¹*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn)) =
    (sgn*((1-(p.1:ℝ))*p.2.val.val 0+(p.1:ℝ)*sgn)) / ‖(1-(p.1:ℝ))•p.2.val.val+(p.1:ℝ)•c.val‖:=by ring
   rw[this];linarith
 have A:Continuous Hfun:=by
  have hv:Continuous (fun p:UI×↥{x:cw (n+1) | 0 < sgn*x.val 0+1/2} =>
   (1-(p.1:ℝ))•p.2.val.val+(p.1:ℝ)•c.val):=
   ((h6.sub (hZ.comp h8)).smul
    (hZ.comp (hZ.comp h9))).add
   ((hZ.comp h8).smul h6)
  exact (hv.norm.inv₀ fun p=>norm_ne_zero_iff.mpr (hne p.1 p.2.val p.2.property)).smul hv
 refine⟨⟨c,B⟩,⟨⟨fun p=>⟨⟨Hfun p,H p⟩,l p⟩,(A.subtype_mk H).subtype_mk l⟩,
  fun x=>ip (ip (by
   simp[Hfun,show ‖x.val.val‖=1 by simpa[mem_sphere,dist_zero_right] using x.val.property])),
  fun x=>ip (ip (by
   simp[Hfun,show ‖c.val‖=1 by simpa[mem_sphere,dist_zero_right] using c.property]))⟩⟩
def a7 (n:ℕ) :
 ↥(bh n∩bQ n) ≃ₕ cw n:=by
 let c (v:g6 (Fin (n+2))):g6 (Fin (n+1)):=WithLp.toLp 2 fun i=>v i.succ
 have l (x:↥(bh n∩bQ n)):0 < ‖c x.val.val‖:=by
  have hnorm:‖x.val.val‖ ^ 2=1:=by simpa[mem_sphere,io] using x.val.property
  have hsplit:‖x.val.val‖ ^ 2=(x.val.val 0)^2+‖c x.val.val‖ ^ 2:=by rw[norm_sq_eq,norm_sq_eq,sum_univ_succ];simp[c,norm_eq_abs,sq_abs]
  have hx0:|x.val.val 0| < 1/2:=abs_lt.mpr ⟨by linarith [show -(1:ℝ)/2 < x.val.val 0 from x.property.1],show x.val.val 0 < 1/2 from x.property.2⟩
  have hx0_sq:(x.val.val 0)^2 < 1/4:=by nlinarith [iG (x.val.val 0),jB (x.val.val 0)]
  nlinarith [iD (c x.val.val)]
 have q (x:cw n):(WithLp.toLp 2 (cons (α:=fun _ =>ℝ) 0 fun i=>x.val i))∈sphere (0:g6 (Fin (n+2))) 1:=by
  rw[mem_sphere,dist_zero_right]
  have hsq:‖WithLp.toLp 2 (cons (α:=fun _ =>ℝ) 0 fun i=>x.val i)‖ ^ 2=1:=by
   rw[norm_sq_eq,sum_univ_succ];simp only[cons_zero,norm_zero,zero_pow two_ne_zero,zero_add,cons_succ]
   have hx1:‖x.val‖=1:=by simpa[mem_sphere,io] using x.property
   rw[<- norm_sq_eq,hx1,one_pow]
  nlinarith [iD (WithLp.toLp 2 (cons (α:=fun _ =>ℝ) 0 fun i=>x.val i))]
 let s:C(cw n,↥(bh n∩bQ n)):=
  ⟨fun x=>⟨⟨WithLp.toLp 2 (cons (α:=fun _ =>ℝ) 0 fun i=>x.val i),q x⟩,
   by simp[bh,bQ];norm_num⟩,
   ((WithLp.linearEquiv 2 ℝ (Fin (n+2)->ℝ)).symm.toContinuousLinearEquiv.continuous.comp (ia fun i =>
    Fin.cases (motive:=fun i=>Continuous (fun x:cw n=>cons (α:=fun _ =>ℝ) 0 (fun j=>x.val j) i))
     h6 (fun j=>(iB 2 _ j).comp hZ) i)).subtype_mk q |>.subtype_mk (fun x=>by simp[bh,bQ];norm_num)⟩
 let B:C(↥(bh n∩bQ n),cw n):=
  ⟨fun x=>⟨‖c x.val.val‖⁻¹•c x.val.val,by
   rw[mem_sphere,dist_zero_right,norm_smul,norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (jt (l x))]⟩,
   by
    have ht:Continuous (fun x:↥(bh n∩bQ n)=>c x.val.val):=(WithLp.linearEquiv 2 ℝ _).symm.toContinuousLinearEquiv.continuous.comp (ia fun j=>(iB 2 _ j.succ).comp (hZ.comp hZ))
    exact ((ht.norm.inv₀ fun x=>jt (l x)).smul ht).subtype_mk _⟩
 refine⟨B,s,?_,?_⟩
 ·
  let Hfun (p:UI×↥(bh n∩bQ n)):g6 (Fin (n+2)):=
   let v:=WithLp.toLp 2 (cons (α:=fun _ =>ℝ) ((p.1:ℝ)*p.2.val.val 0) fun i=>p.2.val.val i.succ)
   ‖v‖⁻¹•v
  have d (p:UI×↥(bh n∩bQ n)) :
   0 < ‖WithLp.toLp 2 (cons (α:=fun _ =>ℝ) ((p.1:ℝ)*p.2.val.val 0) fun i=>p.2.val.val i.succ)‖:=by
   have h1:‖c p.2.val.val‖<=‖WithLp.toLp 2 (cons (α:=fun _ =>ℝ) ((p.1:ℝ)*p.2.val.val 0) fun i=>p.2.val.val i.succ)‖:=by
    have hsq:‖c p.2.val.val‖ ^ 2<=‖WithLp.toLp 2 (cons (α:=fun _ =>ℝ) ((p.1:ℝ)*p.2.val.val 0) fun i=>p.2.val.val i.succ)‖ ^ 2:=by
     rw[norm_sq_eq,norm_sq_eq,sum_univ_succ (n:=n+1)];simp only[cons_zero,cons_succ,norm_eq_abs,sq_abs,c];linarith [iH ((p.1:ℝ)*p.2.val.val 0)]
    nlinarith [iD (c p.2.val.val),iD (WithLp.toLp 2 (cons (α:=fun _ =>ℝ) ((p.1:ℝ)*p.2.val.val 0) fun i=>p.2.val.val i.succ))]
   exact jy (l p.2) h1
  have A (p):Hfun p∈sphere (0:g6 (Fin (n+2))) 1:=by
   rw[mem_sphere,dist_zero_right];dsimp only[Hfun];rw[norm_smul,norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (ne_of_gt (d p))]
  have D (p):(⟨Hfun p,A p⟩:cw (n+1))∈bh n∩bQ n:=by
   have hsq:‖c p.2.val.val‖ ^ 2 > 3/4:=by
    have h1:‖p.2.val.val‖ ^ 2=1:=by simpa[mem_sphere,io] using p.2.val.property
    have h2:‖p.2.val.val‖ ^ 2=(p.2.val.val 0)^2+‖c p.2.val.val‖ ^ 2:=by rw[norm_sq_eq,norm_sq_eq,sum_univ_succ];simp[c,norm_eq_abs,sq_abs]
    have hx0:|p.2.val.val 0| < 1/2:=abs_lt.mpr ⟨by linarith [show -(1:ℝ)/2 < p.2.val.val 0 from p.2.property.1],p.2.property.2⟩
    nlinarith [iG (p.2.val.val 0),jB (p.2.val.val 0)]
   have E:=d p
   have hdiv_lt:|(p.1:ℝ)*p.2.val.val 0| / ‖WithLp.toLp 2 (cons (α:=fun _ =>ℝ) ((p.1:ℝ)*p.2.val.val 0) fun i=>p.2.val.val i.succ)‖ < 1/2:=by
    rw[div_lt_iff₀ E]
    have h1:|(p.1:ℝ)*p.2.val.val 0|<=|p.2.val.val 0|:=by rw[abs_mul,abs_of_nonneg p.1.2.1];nlinarith [p.1.2.2,abs_nonneg (p.2.val.val 0)]
    have hx0:|p.2.val.val 0| < 1/2:=abs_lt.mpr ⟨by linarith [show -(1:ℝ)/2 < p.2.val.val 0 from p.2.property.1],p.2.property.2⟩
    have hle_ratio:|(p.1:ℝ)*p.2.val.val 0| ^ 2 < (1/4:ℝ)*‖WithLp.toLp 2 (cons (α:=fun _ =>ℝ) ((p.1:ℝ)*p.2.val.val 0) fun i=>p.2.val.val i.succ)‖ ^ 2:=by
     rw[norm_sq_eq,sum_univ_succ];simp only[cons_zero,cons_succ,norm_eq_abs,sq_abs]
     have:∑ i:Fin (n+1),(p.2.val.val i.succ)^2=‖c p.2.val.val‖ ^ 2:=by rw[norm_sq_eq];simp[c,norm_eq_abs,sq_abs]
     rw[this]
     have K:((p.1:ℝ)*p.2.val.val 0)^2<=(p.2.val.val 0)^2:=by nlinarith [iG ((p.1:ℝ)*p.2.val.val 0),iG (p.2.val.val 0),jB ((p.1:ℝ)*p.2.val.val 0),jB (p.2.val.val 0),h1]
     have L:(p.2.val.val 0)^2 < 1/4:=by nlinarith [iG (p.2.val.val 0),jB (p.2.val.val 0)]
     nlinarith [iG ((p.1:ℝ)*p.2.val.val 0),K,L,hsq]
    nlinarith [jB ((p.1:ℝ)*p.2.val.val 0),E]
   have H:|(Hfun p) 0| < 1/2:=by
    dsimp only[Hfun];simp only[PiLp.smul_apply,smul_eq_mul,cons_zero,abs_mul,abs_of_nonneg (inv_nonneg.mpr (iD _))];rwa[<- abs_mul,<- div_eq_inv_mul]
   exact⟨by simp only[bh,mem_ofPred_eq];linarith [(abs_lt.mp H).1],(abs_lt.mp H).2⟩
  have F:Continuous Hfun:=by
   have hv:Continuous (fun p:UI×↥(bh n∩bQ n) =>
    WithLp.toLp 2 (cons (α:=fun _ =>ℝ) ((p.1:ℝ)*p.2.val.val 0) fun i=>p.2.val.val i.succ)):=
    (WithLp.linearEquiv 2 ℝ (Fin (n+2)->ℝ)).symm.toContinuousLinearEquiv.continuous.comp (ia fun i =>
     Fin.cases (motive:=fun i=>Continuous (fun p:UI×↥(bh n∩bQ n)=>cons (α:=fun _ =>ℝ) ((p.1:ℝ)*p.2.val.val 0) (fun j=>p.2.val.val j.succ) i))
      ((hZ.comp h8).mul
       ((iB 2 _ 0).comp (hZ.comp (hZ.comp h9))))
      (fun j=>(iB 2 _ j.succ).comp (hZ.comp (hZ.comp h9))) i)
   exact (hv.norm.inv₀ fun p=>jt (d p)).smul hv
  have hH0 (x:↥(bh n∩bQ n)):Hfun (0,x)=(s (B x)).val.val:=by
   let v0:g6 (Fin (n+2)):=WithLp.toLp 2 (cons (α:=fun _ =>ℝ) 0 fun r=>x.val.val r.succ)
   have P:‖v0‖=‖c x.val.val‖:=by
    have:‖v0‖ ^ 2=‖c x.val.val‖ ^ 2:=by rw[norm_sq_eq,norm_sq_eq,sum_univ_succ];simp[v0,c]
    nlinarith [iD v0,iD (c x.val.val)]
   have hv0:WithLp.toLp 2 (cons (α:=fun _ =>ℝ) (((0:UI):ℝ)*x.val.val 0) fun r=>x.val.val r.succ)=v0:=by apply PiLp.ext;intro i;refine Fin.cases ?_ (fun _ =>rfl) i;simp[v0]
   change ‖WithLp.toLp 2 (cons (α:=fun _ =>ℝ) (((0:UI):ℝ)*x.val.val 0) fun r=>x.val.val r.succ)‖⁻¹ •
    WithLp.toLp 2 (cons (α:=fun _ =>ℝ) (((0:UI):ℝ)*x.val.val 0) fun r=>x.val.val r.succ) =
    WithLp.toLp 2 (cons (α:=fun _ =>ℝ) 0 fun i=>(‖c x.val.val‖⁻¹•c x.val.val).ofLp i)
   rw[hv0,P];apply PiLp.ext;intro i;refine Fin.cases ?_ ?_ i
   . change ‖c x.val.val‖⁻¹*(v0.ofLp 0)=0;simp[v0]
   . intro j;change ‖c x.val.val‖⁻¹*(v0.ofLp j.succ)=‖c x.val.val‖⁻¹*(c x.val.val).ofLp j;simp[v0,c]
  exact⟨⟨⟨fun p=>⟨⟨Hfun p,A p⟩,D p⟩,(F.subtype_mk A).subtype_mk D⟩,
   fun x=>ip (ip (hH0 x)),
   fun x=>ip (ip (by
    have heq:WithLp.toLp 2 (cons (α:=fun _ =>ℝ) (((1:UI):ℝ)*x.val.val 0) fun i=>x.val.val i.succ)=x.val.val:=by ext i;exact Fin.cases (by simp) (fun _ =>rfl) i
    have hx1:‖x.val.val‖=1:=by simpa[mem_sphere,io] using x.val.property
    dsimp only[Hfun];simp only[Set.Icc.coe_one,one_mul]
    have O:WithLp.toLp 2 (cons (α:=fun _ =>ℝ) (x.val.val 0) fun i=>x.val.val i.succ)=x.val.val:=by simpa only [Set.Icc.coe_one,one_mul] using heq
    rw[O,hx1,inv_one,one_smul];rfl))⟩⟩
 . have:B.comp s=ContinuousMap.id (cw n):=it fun x=>ip (by
    have I:c (s x).val.val=x.val:=by apply PiLp.ext;intro i;change (cons (α:=fun _ =>ℝ) 0 (fun j=>x.val j)) i.succ=x.val i;exact cons_succ _ _ _
    have R:‖c (s x).val.val‖=1:=by rw[I];simpa[mem_sphere,dist_zero_right] using x.property
    change ‖c (s x).val.val‖⁻¹•c (s x).val.val=x.val;rw[R,inv_one,one_smul,I])
   rw[this]
lemma dg (n:ℕ):PathConnectedSpace (cw (n+1)):=by
 refine PathConnectedSpace.mk ⟨⟨EuclideanSpace.single 0 1,by rw[mem_sphere,dist_zero_right,norm_eq];simp⟩⟩ fun x y=>?_
 have c {a b:cw (n+1)} (h:a.val+b.val ≠ 0):Joined a b:=by
  have hne (t:UI):(1-(t:ℝ))•a.val+(t:ℝ)•b.val ≠ 0:=fun h0=>by
   have ha:‖a.val‖=1:=by simpa[mem_sphere,io] using a.property
   have hb:‖b.val‖=1:=by simpa[mem_sphere,io] using b.property
   have hn:=ju norm (eq_neg_of_add_eq_zero_left h0);rw[norm_smul,norm_neg,norm_smul,norm_of_nonneg (sub_nonneg.mpr t.2.2),norm_of_nonneg t.2.1,ha,hb,mul_one,mul_one] at hn
   have ht:(t:ℝ)=1/2:=by linarith
   rw[ht] at h0
   have:(2:ℝ)•((1-(1/2:ℝ))•a.val+(1/2:ℝ)•b.val)=a.val+b.val:=by module
   exact h (by rw[<- this,h0,smul_zero])
  have hv:Continuous (fun t:UI=>(1-(t:ℝ))•a.val+(t:ℝ)•b.val):=((h6.sub hZ).smul h6).add (hZ.smul h6)
  have d (t:UI):‖(1-(t:ℝ))•a.val+(t:ℝ)•b.val‖⁻¹•((1-(t:ℝ))•a.val+(t:ℝ)•b.val)∈sphere (0:g6 (Fin (n+2))) 1:=by rw[mem_sphere,dist_zero_right,norm_smul,norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne t))]
  have l:Continuous (fun t:UI=>‖(1-(t:ℝ))•a.val+(t:ℝ)•b.val‖⁻¹•((1-(t:ℝ))•a.val+(t:ℝ)•b.val)):=(hv.norm.inv₀ fun t=>norm_ne_zero_iff.mpr (hne t)).smul hv
  refine⟨⟨⟨fun t=>⟨‖(1-(t:ℝ))•a.val+(t:ℝ)•b.val‖⁻¹•((1-(t:ℝ))•a.val+(t:ℝ)•b.val),d t⟩,
   l.subtype_mk d⟩,
   ip (by simp[show ‖a.val‖=1 by simpa[mem_sphere,dist_zero_right] using a.property]),
   ip (by simp[show ‖b.val‖=1 by simpa[mem_sphere,dist_zero_right] using b.property])⟩⟩
 by_cases hxy:x.val+y.val ≠ 0
 . exact c hxy
 . push Not at hxy
   let p:cw (n+1):=⟨EuclideanSpace.single 0 1,by rw[mem_sphere,dist_zero_right,norm_eq];simp⟩
   let q:cw (n+1):=⟨EuclideanSpace.single 1 1,by rw[mem_sphere,dist_zero_right,norm_eq];simp⟩
   by_cases hxp:x.val+p.val ≠ 0∧p.val+y.val ≠ 0
   . exact (c hxp.1).trans (c hxp.2)
   . have r:x.val+q.val ≠ 0:=fun h=>by
      have e0:=ju (fun v:g6 (Fin (n+2))=>v 0) h
      have e1:=ju (fun v:g6 (Fin (n+2))=>v 1) h
      simp[q] at e0 e1;rcases not_and_or.mp hxp with hp1 | hp2
      . push Not at hp1;have :=ju (fun v:g6 (Fin (n+2))=>v 0) hp1;simp[p] at this;linarith
      . push Not at hp2;have :=ju (fun v:g6 (Fin (n+2))=>v 0) hp2
        have :=ju (fun v:g6 (Fin (n+2))=>v 0) hxy;simp[p] at *;linarith
     have s:q.val+y.val ≠ 0:=fun h=>by
      have e0:=ju (fun v:g6 (Fin (n+2))=>v 0) h
      have e0':=ju (fun v:g6 (Fin (n+2))=>v 0) hxy
      simp[q] at e0 e0';rcases not_and_or.mp hxp with hp1 | hp2
      . push Not at hp1;have :=ju (fun v:g6 (Fin (n+2))=>v 0) hp1;simp[p] at this;linarith
      . push Not at hp2;have :=ju (fun v:g6 (Fin (n+2))=>v 0) hp2;simp[p] at this;linarith
     exact (c r).trans (c s)
lemma cS (n:ℕ):ContractibleSpace ↥(bh n):=by
 have heq:bh n={x:cw (n+1) | 0 < (1:ℝ)*x.val 0+1/2}:=by ext x;simp only[bh,mem_ofPred_eq];constructor <;> intro h <;> linarith
 exact heq▸cs n 1 (jH rfl)
lemma cT (n:ℕ):ContractibleSpace ↥(bQ n):=by
 have heq:bQ n={x:cw (n+1) | 0 < (-1:ℝ)*x.val 0+1/2}:=by ext x;simp only[bQ,mem_ofPred_eq];constructor <;> intro h <;> linarith
 exact heq▸cs n (-1) (jI rfl)
theorem bS:∀(n k:ℕ),0 < n->0 < k->k ≠ n ->
 Subsingleton (ag (cw n) ∅ k)
 | 0,_,h,_,_ =>(lt_irrefl 0 h).elim
 | n+1,0,_,h,_ =>(lt_irrefl 0 h).elim
 | 1,1,_,_,hne=>(hne rfl).elim
 | n+2,1,_,_,_ =>by
  have:ContractibleSpace ↥(bh (n+1)):=cS (n+1)
  have:ContractibleSpace ↥(bQ (n+1)):=cT (n+1)
  have:PathConnectedSpace (cw (n+1)):=dg n
  refine subsingleton_iff_forall_eq 0 |>.mpr fun γ=>?_
  obtain⟨δ,hδU,_,hδ_imp⟩:=df (dK (n+1)) (dL (n+1))
   (cz (n+1)) 0 (ah 0) (ah 0) γ
  refine hδ_imp ?_
  have haug_δ:ci ↥(bh (n+1)∩bQ (n+1)) δ=0:=by
   have:ci ↥(bh (n+1)) (J (⟨inclusion il,ib il⟩:C(↥(bh (n+1)∩bQ (n+1)),↥(bh (n+1)))) (by simp) 0 δ)=ci _ δ:=by obtain⟨z,hz,rfl⟩:=iC δ;change d3 (Q _ 0 z)=d3 z;exact aug_pushSC _ z
   rw[<- this,hδU,map_zero]
  let he:=av (a7 (n+1)) 0
  have v:ci (cw (n+1)) (he δ)=ci _ δ:=by
   obtain⟨z,hz,rfl⟩:=iC δ
   have:he (ag.mk z hz)=J (a7 (n+1)).toFun (by simp) 0 (ag.mk z hz):=rfl
   rw[this,pushRelH_mk];change d3 (Q _ 0 z)=d3 z;exact aug_pushSC _ z
  exact he.injective (by
   rw[map_zero]
   exact (bH).1 (by rw[v,haug_δ,map_zero]))
 | 1,k+2,_,_,_ =>by
  have:ContractibleSpace ↥(bh 0):=cS 0
  have:ContractibleSpace ↥(bQ 0):=cT 0
  have hS0:Subsingleton (ag (cw 0) ∅ (k+1)):=by
   refine subsingleton_iff_forall_eq 0 |>.mpr fun α=>?_;obtain⟨z,hz,rfl⟩:=iC α;rw[iz]
   have hconst (σ:C(Δ (k+1),cw 0)):True:=trivial
   let p:cw 0:=⟨EuclideanSpace.single 0 1,by rw[mem_sphere,dist_zero_right,norm_eq];simp⟩
   let q:cw 0:=⟨EuclideanSpace.single 0 (-1),by rw[mem_sphere,dist_zero_right,norm_eq];simp⟩
   have l (x:cw 0):x=p∨x=q:=by
    have :=ju (· ^ 2) (by simpa[mem_sphere,io] using x.property:‖x.val‖=1)
    rw[norm_sq_eq] at this;simp only[norm_eq_abs,sq_abs] at this
    rcases (by simpa using this:x.val 0=1∨x.val 0=-1) with h1 | hm1
    . left;ext i;have:i=0:=eq_zero i;subst this;simp[p,h1]
    . right;ext i;have:i=0:=eq_zero i;subst this;simp[q,hm1]
   have c (m:ℕ) (σ:C(Δ m,cw 0)):σ=ContinuousMap.const _ (σ (vertex 0)):=by
    ext s i;have:i=0:=eq_zero i;subst this
    have hne (t:Δ m):(σ t).val 0 ≠ 0:=by rcases l (σ t) with h | h <;> simp[h,p,q]
    have hcl:IsClopen {t:Δ m | 0 < (σ t).val 0}:=
     ⟨isOpen_compl_iff.mp (by
      convert iS ((iB 2 _ 0).comp (hZ.comp σ.continuous)) h6
      ext t;simp only[mem_compl_iff,mem_ofPred_eq,not_lt];exact⟨fun h=>lt_of_le_of_ne h (hne t),jw⟩),
      iS h6 ((iB 2 _ 0).comp (hZ.comp σ.continuous))⟩
    rcases isClopen_iff.mp hcl with hemp | huniv
    . rcases l (σ s) with h | h <;> rcases l (σ (vertex 0)) with h0 | h0
      . exact ((eq_empty_iff_forall_notMem.mp hemp s) (by simp[h,p])).elim
      . exact ((eq_empty_iff_forall_notMem.mp hemp s) (by simp[h,p])).elim
      . exact ((eq_empty_iff_forall_notMem.mp hemp (vertex 0)) (by simp[h0,p])).elim
      . simp[h,h0]
    . rcases l (σ s) with h | h <;> rcases l (σ (vertex 0)) with h0 | h0
      . simp[h,h0]
      . have:0 < (σ (vertex 0)).val 0:=eq_univ_iff_forall.mp huniv (vertex 0);simp[h0,q] at this;linarith
      . have:0 < (σ s).val 0:=eq_univ_iff_forall.mp huniv s;simp[h,q] at this;linarith
      . have:0 < (σ s).val 0:=eq_univ_iff_forall.mp huniv s;simp[h,q] at this;linarith
   let cp (m:ℕ):C(Δ m,cw 0):=ContinuousMap.const _ p
   let cq (m:ℕ):C(Δ m,cw 0):=ContinuousMap.const _ q
   have r:z=single (cp (k+1)) (z (cp (k+1)))+single (cq (k+1)) (z (cq (k+1))):=by
    have hne:cp (k+1) ≠ cq (k+1):=fun he=>by
     have :=ju (fun x:cw 0=>x.val 0) (is he (vertex 0))
     simp[cp,cq,p,q] at this;norm_num at this
    ext σ;rcases l (σ (vertex 0)) with h | h
    . have hσ:σ=cp (k+1):=(c (k+1) σ).trans (by rw[h])
      rw[hσ];simp[hne]
    . have hσ:σ=cq (k+1):=(c (k+1) σ).trans (by rw[h])
      rw[hσ];simp[hne.symm]
   have d (m:ℕ) (x:cw 0):ak m (single (ContinuousMap.const (Δ (m+1)) x) 1) =
    (if Even m then (0:ℤ) else 1)•single (ContinuousMap.const (Δ m) x) 1:=by
    rw[bdry_single];simp_rw[show ∀ i:Fin (m+2),bb i (ContinuousMap.const (Δ (m+1)) x)=ContinuousMap.const (Δ m) x from fun _ =>rfl,<- Finset.sum_smul]
    congr 1;rw[Fin.sum_univ_eq_sum_range (fun i=>(-1:ℤ)^i) (m+2)]
    induction m with
    | zero=>simp[sum_range_succ]
    | succ m ih =>
     rw[sum_range_succ,ih]
     by_cases hm:Even m
     . have hne:¬ Even (m+1):=by simpa[Nat.even_add_one] using hm
       rw[if_pos hm,if_neg hne,zero_add,show m+1+1=m+2 by omega,Even.neg_one_pow (hm.add (by decide:Even 2))]
     . have hev:Even (m+1):=by simpa[Nat.even_add_one] using hm
       rw[if_neg hm,if_pos hev,show m+1+1=(m+1)+1 by rfl,Odd.neg_one_pow hev.add_one];norm_num
   by_cases hk:Even k
   . refine⟨z (cp (k+1))•single (cp (k+2)) 1+z (cq (k+1))•single (cq (k+2)) 1,0,aB ∅ _,?_⟩
     rw[add_zero,map_add,map_smul,map_smul,d (k+1) p,d (k+1) q,
      if_neg (by simpa[Nat.even_add_one] using hk),jn,jn,
      smul_single,smul_single,jm,jm,je,je]
     exact r
   . have hb0:ak k z=0:=am hz
     rw[r,show single (cp (k+1)) (z (cp (k+1)))=z (cp (k+1))•single (cp (k+1)) 1 by simp,
      show single (cq (k+1)) (z (cq (k+1)))=z (cq (k+1))•single (cq (k+1)) 1 by simp,
      map_add,jq,jq,d k p,d k q,if_neg hk,jn,jn] at hb0
     have hne:cp k ≠ cq k:=fun he=>by
      have :=ju (fun x:cw 0=>x.val 0) (is he (vertex 0))
      simp[cp,cq,p,q] at this;norm_num at this
     have A:z (cp (k+1))=0:=by
      have :=ju (fun f=>f (cp k)) hb0
      rw[Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,single_eq_same,Finsupp.single_eq_of_ne hne,jm,je,jm,jc,add_zero] at this;exact this
     have B:z (cq (k+1))=0:=by
      have :=ju (fun f=>f (cq k)) hb0
      rw[Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hne.symm,single_eq_same,jm,jc,zero_add,jm,je] at this;exact this
     exact⟨0,0,aB ∅ _,by rw[add_zero,r,A,B];simp⟩
  refine subsingleton_iff_forall_eq 0 |>.mpr fun γ=>?_
  obtain⟨δ,_,_,hδ_imp⟩:=df (dK 0) (dL 0)
   (cz 0) (k+1) (ah (k+1)) (ah (k+1)) γ
  exact hδ_imp ((av (a7 0) (k+1)).toEquiv.subsingleton.elim δ 0)
 | n+2,k+2,_,_,hne=>by
  have:ContractibleSpace ↥(bh (n+1)):=cS (n+1)
  have:ContractibleSpace ↥(bQ (n+1)):=cT (n+1)
  have hIH:Subsingleton (ag (cw (n+1)) ∅ (k+1)):=
   bS (n+1) (k+1) (by omega) (by omega) (by omega)
  refine subsingleton_iff_forall_eq 0 |>.mpr fun γ=>?_
  obtain⟨δ,_,_,hδ_imp⟩:=df (dK (n+1)) (dL (n+1))
   (cz (n+1)) (k+1) (ah (k+1)) (ah (k+1)) γ
  exact hδ_imp ((av (a7 (n+1)) (k+1)).toEquiv.subsingleton.elim δ 0)
lemma fm :
 ∃(gen:ag (cw 0) ∅ 0) (εH:ag (cw 0) ∅ 0 →ₗ[ℤ] ℤ),
  ci (cw 0) gen=0∧εH gen=1 ∧
  ∀ α:ag (cw 0) ∅ 0,ci (cw 0) α=0->α=(εH α)•gen:=by
 let p:cw 0:=⟨EuclideanSpace.single 0 1,by rw[mem_sphere,dist_zero_right,norm_eq];simp⟩
 let q:cw 0:=⟨EuclideanSpace.single 0 (-1),by rw[mem_sphere,dist_zero_right,norm_eq];simp⟩
 let gen:ag (cw 0) ∅ 0:=ag.mk (single (ContinuousMap.const (Δ 0) p) 1-single (ContinuousMap.const (Δ 0) q) 1) trivial
 let εSC:SC (cw 0) 0 →ₗ[ℤ] ℤ:=linearCombination ℤ fun σ=>if 0 < (σ (vertex 0)).val 0 then 1 else 0
 have n:εSC (single (ContinuousMap.const (Δ 0) p) (1:ℤ))=1:=by
  change (linearCombination ℤ _) _ =1;rw[linearCombination_single,one_smul]
  exact if_pos (by change (0:ℝ) < (EuclideanSpace.single 0 (1:ℝ)) 0;simp)
 have v:εSC (single (ContinuousMap.const (Δ 0) q) (1:ℤ))=0:=by
  change (linearCombination ℤ _) _ =0;rw[linearCombination_single,one_smul]
  exact if_neg (by change ¬((0:ℝ) < (EuclideanSpace.single 0 (-1:ℝ)) 0);simp)
 let εH:ag (cw 0) ∅ 0 →ₗ[ℤ] ℤ:=Submodule.liftQ _ (εSC.comp (bW (cw 0) ∅ 0).subtype) fun ⟨z,_⟩ hz=>by
  simp only[mem_comap,coe_subtype,gd,mem_sup,LinearMap.mem_range] at hz;obtain⟨_,⟨w,rfl⟩,e',he',heq⟩:=hz;rw[am he',add_zero] at heq;change εSC z=0;rw[<- heq];clear heq he' e'
  induction w using jJ with
  | zero=>simp
  | add a b ha hb=>rw[map_add,map_add,ha,hb,add_zero]
  | single σ c =>
   rw[show single σ c=c•single σ 1 by simp,map_smul,map_smul]
   suffices h0:εSC (ak 0 (single σ 1))=0 by rw[h0,smul_zero]
   have A:(0 < (bb 0 σ (vertex 0)).val 0)↔(0 < (bb 1 σ (vertex 0)).val 0):=by
    have hne (s:Δ 1):(σ s).val 0 ≠ 0:=fun h0=>by
     have :=ju (· ^ 2) (by simpa[mem_sphere,io] using (σ s).property:‖(σ s).val‖=1)
     rw[norm_sq_eq] at this;simp[h0] at this
    have hcl:IsClopen {s:Δ 1 | 0 < (σ s).val 0}:=
     ⟨isOpen_compl_iff.mp (by
      convert iS ((iB 2 _ 0).comp (hZ.comp σ.continuous)) h6
      ext s;simp only[mem_compl_iff,mem_ofPred_eq,not_lt];exact⟨fun h=>lt_of_le_of_ne h (hne s),jw⟩),
      iS h6 ((iB 2 _ 0).comp (hZ.comp σ.continuous))⟩
    rcases isClopen_iff.mp hcl with hemp | huniv
    . constructor <;> intro h
      . exact ((eq_empty_iff_forall_notMem.mp hemp (an 0 (vertex 0))) h).elim
      . exact ((eq_empty_iff_forall_notMem.mp hemp (an 1 (vertex 0))) h).elim
    . constructor <;> intro _
      . exact eq_univ_iff_forall.mp huniv (an 1 (vertex 0))
      . exact eq_univ_iff_forall.mp huniv (an 0 (vertex 0))
   simp[εSC,sum_univ_two,A]
 refine⟨gen,εH,?_,?_,?_⟩
 . change d3 (single (ContinuousMap.const (Δ 0) p) 1-single (ContinuousMap.const (Δ 0) q) 1)=0
   simp
 . change εSC (single (ContinuousMap.const (Δ 0) p) 1-single (ContinuousMap.const (Δ 0) q) 1)=1;rw[map_sub,n,v];ring
 . intro α haug;obtain⟨z,hz,rfl⟩:=iC α
   have d (σ:C(Δ 0,cw 0)) (c:cw 0) (hc:(σ (vertex 0)).val.ofLp 0=c.val.ofLp 0) :
    σ=ContinuousMap.const (Δ 0) c:=by
    refine it fun s=>ip (PiLp.ext fun i=>?_);change (σ s).val.ofLp i=c.val.ofLp i;rw[show s=vertex 0 from Subsingleton.elim _ _,show i=0 from eq_zero i];exact hc
   have B (σ:C(Δ 0,cw 0)):σ=ContinuousMap.const (Δ 0) p∨σ=ContinuousMap.const (Δ 0) q:=by
    have D:‖(σ (vertex 0)).val‖=1:=mem_sphere_zero_iff_norm.mp (σ (vertex 0)).property
    have hsq:((σ (vertex 0)).val.ofLp 0)^2=1:=by
     have h1:=ju (fun r:ℝ=>r^2) D
     rw[norm_sq_eq,Fin.sum_univ_one] at h1
     have h2:‖(σ (vertex 0)).val.ofLp 0‖ ^ 2=((σ (vertex 0)).val.ofLp 0)^2:=by rw[norm_eq_abs,sq_abs]
     exact h2.symm.trans (h1.trans (one_pow 2))
    have hp0:p.val.ofLp 0=1:=by simp[p]
    have hq0:q.val.ofLp 0=-1:=by simp[q]
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    . exact jH (d σ p (h1.trans hp0.symm))
    . exact jI (d σ q (hm1.trans hq0.symm))
   have hne:(ContinuousMap.const (Δ 0) p) ≠ ContinuousMap.const (Δ 0) q:=fun he=>by
    have h0:(1:ℝ)=-1:=ju (fun x:cw 0=>x.val 0) (is he (vertex 0))
    norm_num at h0
   have l:z=z (ContinuousMap.const (Δ 0) p)•single (ContinuousMap.const (Δ 0) p) 1 +
    z (ContinuousMap.const (Δ 0) q)•single (ContinuousMap.const (Δ 0) q) 1:=by
    ext σ;rcases B σ with rfl | rfl <;> simp[hne,hne.symm]
   have ha:z (ContinuousMap.const (Δ 0) p)+z (ContinuousMap.const (Δ 0) q)=0:=by change d3 z=0 at haug;rw[l,map_add,map_smul,map_smul,aug_single,aug_single] at haug;simpa using haug
   have he:εH (ag.mk z hz)=z (ContinuousMap.const (Δ 0) p):=by
    change εSC z=_;rw[l,map_add,map_smul,map_smul,n,v,smul_eq_mul,smul_eq_mul];simp[hne]
   rw[he];change ag.mk z hz=ag.mk _ _;rw[iU];refine⟨0,0,aB ∅ 0,?_⟩
   rw[add_zero,l,show z (ContinuousMap.const (Δ 0) q)=- z (ContinuousMap.const (Δ 0) p) by linarith]
   ext σ;rcases B σ with rfl | rfl <;> simp[hne,hne.symm]
lemma gk {X:Type} [g5 X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (r:U∪V=univ) (n:ℕ) [ContractibleSpace ↥U] [ContractibleSpace ↥V] :
 Nonempty (ag X ∅ (n+1) ≃ₗ[ℤ] LinearMap.ker ((J (aN U) (A:=∅) (B:=∅) (by simp) n).comp
  (J (⟨inclusion il,ib il⟩:C(↥(U∩V),↥U)) (A:=∅) (B:=∅) (by simp) n))):=by
 let l:C(↥(U∩V),↥U):=⟨inclusion il,ib il⟩
 let s:C(↥(U∩V),↥V):=⟨inclusion im,ib im⟩
 let S:=dI hU hV r
 let D:=dn hU hV r
 let E:=LinearMap.ker ((J (aN U) (A:=∅) (B:=∅) (by simp) n).comp (J l (A:=∅) (B:=∅) (by simp) n))
 let incU':=aN U
 let incV':=aN V
 have q:incU'.comp l=incV'.comp s:=it fun _ =>rfl
 have d (δ:E) :
  ∃(γ:ag X ∅ (n+1)) (u:SC ↥(U∩V) n) (hu:u∈bW ↥(U∩V) ∅ n)
   (a:SC ↥U (n+1)) (b:SC ↥V (n+1))
   (ha:ak n a=Q l n u) (hb:ak n b=Q s n u),
   ag.mk u hu=δ.val ∧
   γ=ag.mk (Q incU' (n+1) a-Q incV' (n+1) b) (by
    change aF ∅ (ak n _);rw[map_sub,aj,aj,ha,hb,aE,aE,q,sub_self];exact aB ∅ n):=by
  obtain⟨u,hu,hurep⟩:=iC δ.val
  have bU:J l (A:=∅) (B:=∅) (by simp) n δ.val=0:=by
   cases n with
   | zero =>
    have K:ci ↥U (J l (by simp) 0 δ.val)=0:=by
     have :=ju (ci X) δ.property
     have heq:ci X (J incU' (A:=∅) (B:=∅) (by simp) 0 (J l (A:=∅) (B:=∅) (by simp) 0 δ.val)) =
      ci ↥U (J l (A:=∅) (B:=∅) (by simp) 0 δ.val):=by
      obtain⟨z,_,hz⟩:=iC (J l (A:=∅) (B:=∅) (by simp) 0 δ.val)
      rw[<- hz,pushRelH_mk];change d3 (Q _ 0 z)=d3 z;exact aug_pushSC _ z
     have hδ0:ci X (J incU' (A:=∅) (B:=∅) (by simp) 0 (J l (A:=∅) (B:=∅) (by simp) 0 δ.val))=0:=by have v:=ju (ci X) δ.property;rw[map_zero] at v;exact v
     rw[<- heq,hδ0]
    exact (bL (X:=↥U)).1 (by rw[K,map_zero])
   | succ _ =>exact (ah (X:=↥U) _).elim _ 0
  have bV:J s (A:=∅) (B:=∅) (by simp) n δ.val=0:=by
   cases n with
   | zero =>
    have K:ci ↥V (J s (A:=∅) (B:=∅) (by simp) 0 δ.val)=0:=by
     have :=ju (ci X) δ.property
     have P:ci ↥V (J s (A:=∅) (B:=∅) (by simp) 0 δ.val)=ci ↥(U∩V) δ.val:=by rw[<- hurep,pushRelH_mk];change d3 (Q _ 0 u)=d3 u;exact aug_pushSC _ u
     have R:ci X (J incU' (A:=∅) (B:=∅) (by simp) 0 (J l (A:=∅) (B:=∅) (by simp) 0 δ.val))=ci ↥(U∩V) δ.val:=by rw[<- hurep,pushRelH_mk,pushRelH_mk];change d3 (Q _ 0 (Q _ 0 u))=d3 u;rw[aug_pushSC,aug_pushSC]
     have hδ0:ci X (J incU' (A:=∅) (B:=∅) (by simp) 0 (J l (A:=∅) (B:=∅) (by simp) 0 δ.val))=0:=by have v:=ju (ci X) δ.property;rw[map_zero] at v;exact v
     rw[P,<- R,hδ0]
    exact (bL (X:=↥V)).1 (by rw[K,map_zero])
   | succ _ =>exact (ah (X:=↥V) _).elim _ 0
  rw[<- hurep,pushRelH_mk,iz] at bU bV;obtain⟨a,eL,heL,ha⟩:=bU;rw[am heL,add_zero] at ha;obtain⟨b,eR,heR,hb⟩:=bV;rw[am heR,add_zero] at hb;exact⟨_,u,hu,a,b,ha.symm,hb.symm,hurep,rfl⟩
 have T (u1 u2:SC ↥(U∩V) n) (h1:u1∈bW ↥(U∩V) ∅ n) (h2:u2∈bW ↥(U∩V) ∅ n)
  (heq:ag.mk u1 h1=ag.mk u2 h2)
  (a₁ a₂:SC ↥U (n+1)) (b₁ b₂:SC ↥V (n+1))
  (ha1:ak n a₁=Q l n u1) (ha2:ak n a₂=Q l n u2)
  (hb1:ak n b₁=Q s n u1) (hb2:ak n b₂=Q s n u2) :
  ag.mk (Q incU' (n+1) a₁ - Q incV' (n+1) b₁) (by
   change aF ∅ (ak n _);rw[map_sub,aj,aj,ha1,hb1,aE,aE,q,sub_self];exact aB ∅ n) =
  ag.mk (Q incU' (n+1) a₂ - Q incV' (n+1) b₂) (by
   change aF ∅ (ak n _);rw[map_sub,aj,aj,ha2,hb2,aE,aE,q,sub_self];exact aB ∅ n):=by
  rw[iU] at heq ⊢;obtain⟨w,e,he,hwe⟩:=heq;rw[am he,add_zero] at hwe
  have b1:a₁ - a₂ - Q l (n+1) w∈bW ↥U ∅ (n+1):=by change aF ∅ (ak n _);rw[map_sub,map_sub,aj,ha1,ha2,<- map_sub,hwe,sub_self];exact aB ∅ n
  have b2:b₁ - b₂ - Q s (n+1) w∈bW ↥V ∅ (n+1):=by change aF ∅ (ak n _);rw[map_sub,map_sub,aj,hb1,hb2,<- map_sub,hwe,sub_self];exact aB ∅ n
  have ha0:ag.mk _ b1=0:=(ah (X:=↥U) n).elim _ 0
  have hb0:ag.mk _ b2=0:=(ah (X:=↥V) n).elim _ 0;rw[iz] at ha0 hb0;obtain⟨yU,eU,heU,hyU⟩:=ha0;rw[am heU,add_zero] at hyU;obtain⟨yV,eV,heV,hyV⟩:=hb0;rw[am heV,add_zero] at hyV
  refine⟨Q incU' (n+2) yU-Q incV' (n+2) yV,0,aB ∅ _,?_⟩;rw[add_zero,map_sub,aj,aj,<- hyU,<- hyV,map_sub,map_sub,map_sub,map_sub]
  have L:Q incU' (n+1) (Q l (n+1) w)=Q incV' (n+1) (Q s (n+1) w):=by rw[aE,aE];rfl
  abel_nf;rw[L];abel
 let ψf:E->ag X ∅ (n+1):=fun δ=>(d δ).choose
 let ψ:E →ₗ[ℤ] ag X ∅ (n+1):=
  { toFun:=ψf
    map_add':=fun δ₁ δ₂=>by
     obtain⟨u1,h1,a₁,b₁,ha1,hb1,hr1,hg1⟩:=(d δ₁).choose_spec;obtain⟨u2,h2,a₂,b₂,ha2,hb2,hr2,hg2⟩:=(d δ₂).choose_spec;obtain⟨u3,h3,a₃,b₃,ha3,hb3,hr3,hg3⟩:=(d (δ₁+δ₂)).choose_spec
     have Y:Q incU' (n+1) (a₁+a₂)-Q incV' (n+1) (b₁+b₂)∈bW X ∅ (n+1):=by change aF ∅ (ak n _);rw[map_sub,aj,aj,map_add (ak n),map_add (ak n),ha1,ha2,hb1,hb2,<- map_add,<- map_add,aE,aE,q,sub_self];exact aB ∅ n
     rw[show ψf (δ₁+δ₂)=_ from hg3,show ψf δ₁=_ from hg1,show ψf δ₂=_ from hg2,
      show ag.mk _ _+ag.mk _ _ =ag.mk (Q incU' (n+1) (a₁+a₂)-Q incV' (n+1) (b₁+b₂)) Y by
       change ag.mk _ _ =ag.mk _ _;rw[ag.mk_eq_iff];exact⟨0,0,aB ∅ _,by simp[map_add];abel⟩]
     exact T u3 (u1+u2) h3 (Submodule.add_mem _ h1 h2) (by rw[hr3];change δ₁.val+δ₂.val=_;rw[<- hr1,<- hr2];rfl)
      a₃ (a₁+a₂) b₃ (b₁+b₂) ha3 (by rw[map_add,ha1,ha2,map_add]) hb3 (by rw[map_add,hb1,hb2,map_add])
    map_smul':=fun c δ=>by
     obtain⟨u,h,a,b,ha,hb,hr,hg⟩:=(d δ).choose_spec;obtain⟨u',h',a',b',ha',hb',hr',hg'⟩:=(d (c•δ)).choose_spec
     have hzc:Q incU' (n+1) (c•a)-Q incV' (n+1) (c•b)∈bW X ∅ (n+1):=by change aF ∅ (ak n _);rw[map_sub,aj,aj,map_smul (ak n),map_smul (ak n),ha,hb,<- map_smul,<- map_smul,aE,aE,q,sub_self];exact aB ∅ n
     rw[show ψf (c•δ)=_ from hg',show ψf δ=_ from hg,
      show (RingHom.id ℤ) c•ag.mk _ _ =ag.mk (Q incU' (n+1) (c•a)-Q incV' (n+1) (c•b)) hzc by
       change ag.mk _ _ =ag.mk _ _;rw[ag.mk_eq_iff];exact⟨0,0,aB ∅ _,by simp[map_smul,smul_sub]⟩]
     exact T u' (c•u) h' (Submodule.smul_mem _ c h) (by rw[hr'];change c•δ.val=_;rw[<- hr];rfl)
      a' (c•a) b' (c•b) ha' (by rw[map_smul,ha,map_smul]) hb' (by rw[map_smul,hb,map_smul]) }
 have hψ_inj:Injective ψ:=fun δ₁ δ₂ h=>by
  obtain⟨u1,h1,a₁,b₁,ha1,hb1,hr1,hg1⟩:=(d δ₁).choose_spec;obtain⟨u2,h2,a₂,b₂,ha2,hb2,hr2,hg2⟩:=(d δ₂).choose_spec
  have I:ag.mk (Q incU' (n+1) a₁ - Q incV' (n+1) b₁) (by
   change aF ∅ (ak n _);rw[map_sub,aj,aj,ha1,hb1,aE,aE,q,sub_self];exact aB ∅ n) =
   ag.mk (Q incU' (n+1) a₂ - Q incV' (n+1) b₂) (by
    change aF ∅ (ak n _);rw[map_sub,aj,aj,ha2,hb2,aE,aE,q,sub_self];exact aB ∅ n):=
   hg1.symm.trans (Eq.trans h hg2)
  let a:=a₁ - a₂;let b:=b₁ - b₂;let u:=u1-u2
  have ha:ak n a=Q l n u:=by dsimp[a,u];rw[map_sub,map_sub,ha1,ha2]
  have hb:ak n b=Q s n u:=by dsimp[b,u];rw[map_sub,map_sub,hb1,hb2]
  rw[iU] at I;obtain⟨w,e,he,hwe⟩:=I;rw[am he,add_zero] at hwe
  have aV:Q incU' (n+1) a-Q incV' (n+1) b=ak (n+1) w:=by dsimp[a,b];rw[map_sub,map_sub,<- hwe];abel
  have hsm:=bE hU hV r (n+2) w;obtain⟨wU,wV,hwsp⟩:=bB hsm
  have Z:Q incU' (n+1) (a-ak (n+1) wU)=Q incV' (n+1) (b+ak (n+1) wV):=by
   have h1':ak (n+1) (Q incU' (n+2) wU+Q incV' (n+2) wV)=ak (n+1) (S (n+2) w):=ju (ak (n+1)) hwsp
   have cp:S (n+1) (Q incU' (n+1) a)=Q incU' (n+1) a:=cD hU hV r (n+1) (fun σ hσ=>jH (a5 U a σ hσ))
   have cq:S (n+1) (Q incV' (n+1) b)=Q incV' (n+1) b:=cD hU hV r (n+1) (fun σ hσ=>jI (a5 V b σ hσ))
   have h2':Q incU' (n+1) (ak (n+1) wU)+Q incV' (n+1) (ak (n+1) wV) =
    Q incU' (n+1) a-Q incV' (n+1) b:=by
    rw[map_add,aj,aj] at h1';rw[ef,<- aV,map_sub,cp,cq] at h1';exact h1'
   rw[map_sub,map_add]
   exact eq_of_sub_eq_zero (by
    calc (Q incU' (n+1) a-Q incU' (n+1) (ak (n+1) wU)) -
          (Q incV' (n+1) b+Q incV' (n+1) (ak (n+1) wV))
        = (Q incU' (n+1) a-Q incV' (n+1) b) -
          (Q incU' (n+1) (ak (n+1) wU)+Q incV' (n+1) (ak (n+1) wV)):=by abel
      _ =0:=by rw[h2',sub_self])
  obtain⟨c,hc⟩:=dW Z
  have h0:ag.mk u (Submodule.sub_mem _ h1 h2)=0:=by
   rw[iz];refine⟨c,0,aB ∅ _,?_⟩;rw[add_zero]
   have a1:Injective (Q l n):=aP l (Set.inclusion_injective il) n;apply a1
   symm
   calc Q l n (ak n c)
       = ak n (Q l (n+1) c):=(aj l n c).symm
     _ =ak n (a-ak (n+1) wU):=ju (ak n) hc
     _ =ak n a-ak n (ak (n+1) wU):=jp (ak n) _ _
     _ =ak n a-0:=by rw[bO]
     _ =ak n a:=sub_zero _
     _ =Q l n u:=ha
  apply ip;apply i7.mp;change δ₁.val - δ₂.val=0;rw[<- hr1,<- hr2];exact h0
 have hψ_surj:Surjective ψf:=fun γ=>by
  obtain⟨z,hz,hγ⟩:=iC γ;rw[<- hγ];obtain⟨a,b,hab⟩:=bB (bE hU hV r (n+1) z)
  have hbd:Q incU' n (ak n a)=Q incV' n (- ak n b):=by
   have h1:ak n (Q incU' (n+1) a+Q incV' (n+1) b)=ak n (S (n+1) z):=ju (ak n) hab
   have cU:ak n z=0:=am hz
   have aU:ak n (S (n+1) z)=S n (ak n z):=ef hU hV r n z;rw[aU,cU,map_zero] at h1;rw[map_add,aj,aj] at h1;rw[map_neg];exact eq_neg_of_add_eq_zero_left h1
  obtain⟨u,hu_eq⟩:=dW hbd
  have H:u∈bW ↥(U∩V) ∅ n:=by
   cases n with
   | zero=>trivial
   | succ n' =>
    change aF ∅ (ak n' u)
    have h0:Q l n' (ak n' u)=0:=by rw[<- aj,hu_eq,bO]
    rw[aP l (Set.inclusion_injective inter_subset_left) n' (h0.trans (map_zero _).symm)];exact aB ∅ n'
  have F:ag.mk u H∈LinearMap.ker ((J incU' (A:=∅) (B:=∅) (by simp) n).comp (J l (A:=∅) (B:=∅) (by simp) n)):=by
   change J incU' (A:=∅) (B:=∅) (by simp) n (J l (A:=∅) (B:=∅) (by simp) n (ag.mk u H))=0
   rw[pushRelH_mk,pushRelH_mk,iz]
   exact⟨Q incU' (n+1) a,0,aB ∅ _,by rw[add_zero,aj,hu_eq]⟩
  refine⟨⟨ag.mk u H,F⟩,?_⟩
  obtain⟨u',hu',a',b',ha',hb',hr',hg'⟩:=(d ⟨ag.mk u H,F⟩).choose_spec
  have hψ_val:ψf ⟨ag.mk u H,F⟩=ag.mk (Q incU' (n+1) a' - Q incV' (n+1) b') (by
   change aF ∅ (ak n _);rw[map_sub,aj,aj,ha',hb',aE,aE,q,sub_self];exact aB ∅ n):=hg'
  rw[hψ_val]
  have O:ak n (-b)=Q s n u:=by
   apply aP incV' hJ n
   calc Q incV' n (ak n (-b))
       = Q incV' n (- ak n b):=ju _ (map_neg _ _)
     _ =Q incU' n (ak n a):=hbd.symm
     _ =Q incU' n (Q l n u):=ju _ hu_eq.symm
     _ =Q (incU'.comp l) n u:=aE _ _ _ _
     _ =Q (incV'.comp s) n u:=rfl
     _ =Q incV' n (Q s n u):=(aE _ _ _ _).symm
  rw[T u' u hu' H hr' a' a b' (-b) ha' hu_eq.symm hb' O,iU];refine⟨- dn hU hV r (n+1) z,0,aB ∅ _,?_⟩
  have hSz:S (n+1) z=z-ak (n+1) (dn hU hV r (n+1) z):=by
   change z-ak (n+1) (dn hU hV r (n+1) z)-dn hU hV r n (ak n z)=_;rw[am hz,map_zero,sub_zero]
  rw[add_zero,map_neg]
  have a2:Q incU' (n+1) a+Q incV' (n+1) b=z-ak (n+1) (dn hU hV r (n+1) z):=hab.trans hSz;apply eq_of_sub_eq_zero
  have hnb:(ak (n+1)) (- dn hU hV r (n+1) z)=- (ak (n+1)) (dn hU hV r (n+1) z):=map_neg _ _;rw[hnb]
  calc (Q incU' (n+1) a - - Q incV' (n+1) b-z)-(- ak (n+1) (dn hU hV r (n+1) z))
      = (Q incU' (n+1) a+Q incV' (n+1) b)-(z-ak (n+1) (dn hU hV r (n+1) z)):=by abel
    _ =0:=by rw[a2,sub_self]
 exact⟨(ks ψ ⟨hψ_inj,hψ_surj⟩).symm⟩
theorem cL:∀(n:ℕ),0 < n->Nonempty (ag (cw n) ∅ n ≃ₗ[ℤ] ℤ):=by
 intro n hn;induction n with
 | zero=>exact (lt_irrefl 0 hn).elim
 | succ n ih =>
  have:ContractibleSpace ↥(bh n):=by
   have heq:bh n={x:cw (n+1) | 0 < (1:ℝ)*x.val 0+1/2}:=by ext x;simp only[bh,mem_ofPred_eq];constructor <;> intro h <;> linarith
   rw[heq];exact cs n 1 (jH rfl)
  have:ContractibleSpace ↥(bQ n):=by
   have heq:bQ n={x:cw (n+1) | 0 < (-1:ℝ)*x.val 0+1/2}:=by ext x;simp only[bQ,mem_ofPred_eq];constructor <;> intro h <;> linarith
   rw[heq];exact cs n (-1) (jI rfl)
  obtain⟨e⟩:=gk (dK n) (dL n) (cz n) n
  cases n with
  | zero =>
   let e0:=av (a7 0) 0;obtain⟨gen,εH,haug_gen,hε_gen,hker_eq⟩:=fm
   let f0:ag ↥(bh 0∩bQ 0) ∅ 0 →ₗ[ℤ] ag (cw 1) ∅ 0:=
    (J (aN (bh 0)) (A:=∅) (B:=∅) (by simp) 0).comp
     (J (⟨inclusion il,ib il⟩:C(↥(bh 0∩bQ 0),↥(bh 0))) (A:=∅) (B:=∅) (by simp) 0)
   let φK:LinearMap.ker f0 →ₗ[ℤ] ℤ:=εH.comp (e0.toLinearMap.comp (Submodule.subtype _))
   have hφK_bij:Bijective φK:=by
    have d (δ:LinearMap.ker f0):ci (cw 0) (e0 δ.val)=0:=by
     obtain⟨z,_,hz⟩:=iC δ.val
     have h1:ci (cw 0) (e0 δ.val)=ci _ δ.val:=by rw[<- hz];change d3 (Q _ 0 z)=d3 z;exact aug_pushSC _ z
     have h2:ci (cw 1) (f0 δ.val)=ci _ δ.val:=by
      rw[<- hz];dsimp only[f0];rw[LinearMap.comp_apply,pushRelH_mk,pushRelH_mk];change d3 (Q _ 0 (Q _ 0 z))=d3 z;rw[aug_pushSC,aug_pushSC]
     rw[h1,<- h2,δ.property,map_zero]
    constructor
    . intro a b h;apply ip;apply e0.injective;rw[hker_eq (e0 a.val) (d a),hker_eq (e0 b.val) (d b)];exact ju (·•gen) h
    . intro c
      have s:e0.symm (c•gen)∈LinearMap.ker f0:=by
       have r:ci (cw 0) (c•gen)=0:=by rw[map_smul,haug_gen,smul_zero]
       have q:ci ↥(bh 0) (J (⟨inclusion il,ib il⟩:C(↥(bh 0∩bQ 0),↥(bh 0))) (A:=∅) (B:=∅) (by simp) 0 (e0.symm (c•gen)))=0:=by
        obtain⟨z,_,hz⟩:=iC (e0.symm (c•gen))
        have:ci ↥(bh 0) (J (⟨inclusion il,ib il⟩:C(↥(bh 0∩bQ 0),↥(bh 0))) (A:=∅) (B:=∅) (by simp) 0 (e0.symm (c•gen)))=ci (cw 0) (e0 (e0.symm (c•gen))):=by rw[<- hz,pushRelH_mk];change d3 (Q _ 0 z)=d3 (Q _ 0 z);rw[aug_pushSC,aug_pushSC]
        rw[this,e0.apply_symm_apply,r]
       have v:J (⟨inclusion il,ib il⟩:C(↥(bh 0∩bQ 0),↥(bh 0))) (A:=∅) (B:=∅) (by simp) 0 (e0.symm (c•gen))=0:=
        (bL (X:=↥(bh 0))).1 (by rw[q,map_zero])
       change J (aN (bh 0)) (A:=∅) (B:=∅) (by simp) 0 (J _ (A:=∅) (B:=∅) (by simp) 0 (e0.symm (c•gen)))=0
       rw[v,map_zero]
      refine⟨⟨e0.symm (c•gen),s⟩,?_⟩;change εH (e0 (e0.symm (c•gen)))=c;rw[e0.apply_symm_apply,map_smul,hε_gen,smul_eq_mul,mul_one]
   exact⟨e.trans (ks φK hφK_bij)⟩
  | succ n' =>
   obtain⟨eIH⟩:=ih (succ_pos n')
   have l:LinearMap.ker ((J (aN (bh (n'+1))) (A:=∅) (B:=∅) (by simp) (n'+1)).comp
    (J (⟨inclusion il,ib il⟩:C(↥(bh (n'+1)∩bQ (n'+1)),↥(bh (n'+1)))) (A:=∅) (B:=∅) (by simp) (n'+1)))=⊤:=
    eq_top_iff.mpr fun x _ =>by
     let gx:=J (⟨inclusion il,ib il⟩:C(↥(bh (n'+1)∩bQ (n'+1)),↥(bh (n'+1)))) (A:=∅) (B:=∅) (by simp) (n'+1) x
     change (J (aN (bh (n'+1))) (A:=∅) (B:=∅) (by simp) (n'+1)) gx=0
     rw[(ah (X:=↥(bh (n'+1))) n').elim gx 0,map_zero]
   exact⟨e.trans ((LinearEquiv.ofTop _ l).trans ((av (a7 (n'+1)) (n'+1)).trans eIH))⟩
lemma cl (K:Set E4) (hKc:IsCompact K) (Z:Convex ℝ K) {x0:E4} (hx0:x0∈K) :
 ∃(_e:↥(Kᶜ) ≃ₕ cw 3),
  Bijective (J (iy E4) (by
   rintro _ ⟨y,hy,rfl⟩ h;exact hy (by change y=x0 at h;rwa[h]) :
   iy E4 '' Kᶜ⊆({x0}:Set E4)ᶜ) 4):=by
 obtain⟨R,hR⟩:=hKc.isBounded.subset_closedBall x0
 let R':=max R 1+1
 have d:0 < R':=by positivity
 have l:K⊆ball x0 R':=fun y hy=>by
  have:‖y-x0‖<=R:=by simpa[mem_closedBall,dist_eq_norm] using hR hy
  rw[mem_ball,dist_eq_norm];linarith [le_max_left R 1]
 let toS':C(↥(Kᶜ),cw 3):=
  ⟨fun y=>⟨‖y.val-x0‖⁻¹•(y.val-x0),by
   have hne:y.val-x0 ≠ 0:=sub_ne_zero.mpr fun h=>y.property (h▸hx0)
   rw[mem_sphere,dist_zero_right,norm_smul,norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩,
   by
    have hd:Continuous (fun y:↥(Kᶜ)=>y.val-x0):=hZ.sub h6
    exact ((hd.norm.inv₀ fun y=>norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h=>y.property (h▸hx0))).smul hd).subtype_mk _⟩
 let E:C(cw 3,↥(Kᶜ)):=
  { toFun:=fun s=>⟨x0+R'•s.val,fun hmem=>by
     have hb:=l hmem
     rw[mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_of_nonneg (le_of_lt d),
      show ‖s.val‖=1 by simpa[mem_sphere,io] using s.property,je] at hb
     exact lt_irrefl R' hb⟩
    continuous_toFun:=by fun_prop }
 have aU (t:UI) (y:↥(Kᶜ)) :
  x0+((t:ℝ)*‖y.val-x0‖+(1-(t:ℝ))*R')•(‖y.val-x0‖⁻¹•(y.val-x0))∉K:=by
  intro hmem
  have hne:y.val-x0 ≠ 0:=sub_ne_zero.mpr fun h=>y.property (h▸hx0)
  have a2:0 < ‖y.val-x0‖:=norm_pos_iff.mpr hne
  let s:ℝ:=((t:ℝ)*‖y.val-x0‖+(1-(t:ℝ))*R') / ‖y.val-x0‖
  have P:x0+((t:ℝ)*‖y.val-x0‖+(1-(t:ℝ))*R')•(‖y.val-x0‖⁻¹•(y.val-x0))=x0+s•(y.val-x0):=by rw[smul_smul];congr 2
  rw[P] at hmem
  by_cases h1:1<=s
  ·
   have aV:y.val=(1-s⁻¹)•x0+s⁻¹•(x0+s•(y.val-x0)):=by rw[smul_add,smul_smul,inv_mul_cancel₀ (by linarith),one_smul];module
   exact y.property (aV▸Z hx0 hmem (by have :=inv_le_one_of_one_le₀ h1;linarith) (inv_nonneg.mpr (by linarith)) (by ring))
  . have hnorm_gt:R' < (t:ℝ)*‖y.val-x0‖+(1-(t:ℝ))*R':=by
     have hgt:R' < ‖y.val-x0‖:=by
      have:‖y.val-x0‖ < R'->1<=s:=fun hlt=>(one_le_div a2).mpr (by nlinarith [t.2.1,t.2.2])
      by_contra hle;exact h1 (this (lt_of_le_of_ne (not_lt.mp hle) fun he=>by
       have hs1:s=1:=by dsimp[s];rw[he];field_simp[ne_of_gt d];ring
       exact absurd (le_of_eq hs1.symm) h1))
     by_cases ht0:(t:ℝ)=0
     . have I:‖x0+((t:ℝ)*‖y.val-x0‖+(1-(t:ℝ))*R')•(‖y.val-x0‖⁻¹•(y.val-x0))-x0‖=R':=by
        simp[ht0,norm_smul,norm_of_nonneg (le_of_lt d),inv_mul_cancel₀ (jt a2)]
       have hb:=l (P▸hmem);rw[mem_ball,dist_eq_norm,I] at hb;exact (lt_irrefl R' hb).elim
     . nlinarith [t.2.1,t.2.2,lt_of_le_of_ne t.2.1 (Ne.symm ht0)]
    have F:‖x0+s•(y.val-x0)-x0‖=(t:ℝ)*‖y.val-x0‖+(1-(t:ℝ))*R':=by
     have bU:0<=s:=jh (by nlinarith [t.2.1,t.2.2]) (jw a2)
     rw[add_sub_cancel_left,norm_smul,norm_of_nonneg bU];dsimp[s];rw[div_mul_cancel₀ _ (ne_of_gt a2)]
    have hb:=l hmem;rw[mem_ball,dist_eq_norm,F] at hb;linarith
 let he:↥(Kᶜ) ≃ₕ cw 3:=by
  refine⟨toS',E,?_,?_⟩
  . refine⟨⟨⟨fun p=>⟨x0+((p.1:ℝ)*‖p.2.val-x0‖+(1-(p.1:ℝ))*R')•(‖p.2.val-x0‖⁻¹•(p.2.val-x0)),aU p.1 p.2⟩,
     by
      have hd:Continuous (fun p:UI×↥(Kᶜ)=>p.2.val-x0):=(hZ.comp h9).sub h6
      have hsc:Continuous (fun p:UI×↥(Kᶜ)=>(p.1:ℝ)*‖p.2.val-x0‖+(1-(p.1:ℝ))*R'):=
       ((hZ.comp h8).mul hd.norm).add
       ((h6.sub (hZ.comp h8)).mul h6)
      exact (h6.add (hsc.smul ((hd.norm.inv₀ fun p=>norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h=>p.2.property (h▸hx0))).smul hd))).subtype_mk _⟩,
     fun y=>ip (by
      simp[E,toS']),
     fun y=>ip (by
      have hne:y.val-x0 ≠ 0:=sub_ne_zero.mpr fun h=>y.property (h▸hx0)
      simp[smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne)])⟩⟩
  . have:toS'.comp E=ContinuousMap.id (cw 3):=it fun s=>ip (by
     simp[toS',E,norm_smul,norm_of_nonneg (le_of_lt d),
      show ‖s.val‖=1 by simpa[mem_sphere,io] using s.property,smul_smul,inv_mul_cancel₀ (jt d)])
    rw[this]
 refine⟨he,?_⟩
 have c:Kᶜ⊆({x0}:Set E4)ᶜ:=fun y hy h=>hy (by rw[mem_singleton_iff.mp h];exact hx0)
 have L:Bijective (J (⟨inclusion c,ib c⟩:C(↥(Kᶜ),↥(({x0}:Set E4)ᶜ))) (A:=∅) (B:=∅) (by simp) 3):=by
  let a1:C(↥(Kᶜ),↥(({x0}:Set E4)ᶜ)):=⟨inclusion c,ib c⟩
  let q:C(↥(({x0}:Set E4)ᶜ),cw 3):=
   ⟨fun y=>⟨‖y.val-x0‖⁻¹•(y.val-x0),by
    have hne:y.val-x0 ≠ 0:=sub_ne_zero.mpr y.property;rw[mem_sphere,dist_zero_right,norm_smul,norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩,
    by
     have hd:Continuous (fun y:↥(({x0}:Set E4)ᶜ)=>y.val-x0):=hZ.sub h6
     exact ((hd.norm.inv₀ fun y=>norm_ne_zero_iff.mpr (sub_ne_zero.mpr y.property)).smul hd).subtype_mk _⟩
  have hcomp:q.comp a1=toS':=rfl
  have T:Bijective (J q (A:=∅) (B:=∅) (by simp) 3):=by
   let D:C(cw 3,↥(({x0}:Set E4)ᶜ)):=
    ⟨fun s=>⟨x0+R'•s.val,fun h=>by
     have:‖R'•s.val‖=0:=by simpa[add_eq_left] using ju norm (i7.mpr h)
     rw[norm_smul,norm_of_nonneg (le_of_lt d),
      show ‖s.val‖=1 by simpa[mem_sphere,io] using s.property,je] at this
     linarith⟩,
     ii ((h6 (y:=x0)).add ((h6 (y:=R')).smul hZ)) _⟩
   let he0:↥(({x0}:Set E4)ᶜ) ≃ₕ cw 3:=
    ⟨q,D,
     ⟨⟨⟨fun p=>⟨x0+((p.1:ℝ)*‖p.2.val-x0‖+(1-(p.1:ℝ))*R')•(‖p.2.val-x0‖⁻¹•(p.2.val-x0)),by
      intro h;have hne:p.2.val-x0 ≠ 0:=sub_ne_zero.mpr p.2.property
      have hc:0 < (p.1:ℝ)*‖p.2.val-x0‖+(1-(p.1:ℝ))*R':=by
       have b1:0 < ‖p.2.val-x0‖:=norm_pos_iff.mpr hne
       by_cases hp0:(p.1:ℝ)=0
       . rw[hp0];linarith
       . have:0 < (p.1:ℝ):=lt_of_le_of_ne p.1.2.1 (Ne.symm hp0)
         nlinarith [p.1.2.2,d,b1]
      have :=ju (fun v=>‖v-x0‖) h
      simp only[add_sub_cancel_left,sub_self,norm_zero,norm_smul,
       kr (jw hc),norm_inv,norm_norm,
       inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne),je] at this
      linarith⟩,
      by
       have hd:Continuous (fun p:UI×↥(({x0}:Set E4)ᶜ)=>p.2.val-x0):=(hZ.comp h9).sub h6
       have hsc:Continuous (fun p:UI×↥(({x0}:Set E4)ᶜ)=>(p.1:ℝ)*‖p.2.val-x0‖+(1-(p.1:ℝ))*R'):=
        ((hZ.comp h8).mul hd.norm).add
        ((h6.sub (hZ.comp h8)).mul h6)
       exact (h6.add (hsc.smul ((hd.norm.inv₀ fun p=>norm_ne_zero_iff.mpr (sub_ne_zero.mpr p.2.property)).smul hd))).subtype_mk _⟩,
      fun y=>ip (by simp[D,q]),
      fun y=>ip (by simp[smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr y.property))])⟩⟩,
     by
      have:q.comp D=ContinuousMap.id (cw 3):=it fun s=>ip (by
       simp[q,D,norm_smul,norm_of_nonneg (le_of_lt d),
        show ‖s.val‖=1 by simpa[mem_sphere,io] using s.property,smul_smul,inv_mul_cancel₀ (jt d)])
      rw[this]⟩
   exact (av he0 3).bijective
  have r:Bijective ((J q (A:=∅) (B:=∅) (by simp) 3).comp (J a1 (A:=∅) (B:=∅) (by simp) 3)):=by
   have hc:=cv a1 (A:=∅) (B:=∅) (by simp) q (C:=∅) (by simp) 3
   rw[hc]
   have Y:J (q.comp a1) (A:=∅) (B:=∅) (by simp) 3=J he.toFun (A:=∅) (B:=∅) (by simp) 3:=by
    have ht:q.comp a1=he.toFun:=hcomp
    exact ju (fun f:C(↥Kᶜ,cw 3)=>J f (A:=∅) (B:=∅) (by simp) 3) ht
   rw[Y];exact (av he 3).bijective
  exact⟨Injective.of_comp r.1,fun y=>by
   obtain⟨x,hx⟩:=r.2 (J q (A:=∅) (B:=∅) (by simp) 3 y)
   exact⟨x,T.1 hx⟩⟩
 have hb1:Bijective (bs (Kᶜ) 3):=
  ⟨fun a b h=>i7.mp <| by
   obtain⟨γ,hγ⟩:=(cg (Kᶜ) 3 (a-b)).mp (by rw[map_sub,h,sub_self])
   have:γ=0:=(ah (X:=E4) 3).elim γ 0
   rw[<- hγ,this,map_zero],
   fun a=>(bR (Kᶜ) 3 a).mp ((ah (X:=E4) 2).elim _ 0)⟩
 have hb2:Bijective (bs ({x0}ᶜ) 3):=
  ⟨fun a b h=>i7.mp <| by
   obtain⟨γ,hγ⟩:=(cg ({x0}ᶜ) 3 (a-b)).mp (by rw[map_sub,h,sub_self])
   have:γ=0:=(ah (X:=E4) 3).elim γ 0
   rw[<- hγ,this,map_zero],
   fun a=>(bR ({x0}ᶜ) 3 a).mp ((ah (X:=E4) 2).elim _ 0)⟩
 have bV:(bs ({x0}ᶜ) 3).comp (J (iy E4) (by rintro _ ⟨y,hy,rfl⟩;exact c hy) 4) =
  (J ⟨inclusion c,ib c⟩ (by simp) 3).comp (bs (Kᶜ) 3):=by
  refine ir fun α=>?_;obtain⟨z,hz,rfl⟩:=iC α;change ag.mk _ _ =ag.mk _ _;rw[ag.mk_eq_iff];refine⟨0,0,aB ∅ 3,?_⟩;apply aP (aN ({x0}ᶜ)) hJ 3;simp only[map_sub,map_zero,add_zero,sub_eq_zero]
  have O:aF ({x0}ᶜ) (ak 3 (Q (ContinuousMap.id E4) 4 z)):=by rw[pushSC_id];intro σ hσ;exact (hz σ hσ).trans c
  have hL:Q (aN ({x0}ᶜ)) 3 (aK O).choose=ak 3 (Q (ContinuousMap.id E4) 4 z):=(aK O).choose_spec
  have hR:Q (aN ({x0}ᶜ)) 3 (Q ⟨inclusion c,ib c⟩ 3 (aK hz).choose)=ak 3 z:=by
   have hc:=aE ⟨inclusion c,ib c⟩ (aN ({x0}ᶜ)) 3 (aK hz).choose;exact hc.trans (aK hz).choose_spec
  exact hL.trans ((ju (ak 3) (pushSC_id 4 z)).trans hR.symm)
 have n:=L.comp hb1
 have H:((J ⟨inclusion c,ib c⟩ (by simp) 3).comp (bs (Kᶜ) 3)) =
  ((bs ({x0}ᶜ) 3).comp (J (ContinuousMap.id E4) (by rintro _ ⟨y,hy,rfl⟩;exact c hy) 4)):=bV.symm
 change Bijective ⇑((J ⟨inclusion c,ib c⟩ (by simp) 3).comp (bs (Kᶜ) 3)) at n
 rw[H] at n
 exact⟨Injective.of_comp n.1,fun y=>by
  obtain⟨x,hx⟩:=n.2 (bs ({x0}ᶜ) 3 y);exact⟨x,hb2.1 hx⟩⟩
theorem bu {M:Type} [g5 M] [T2Space M] [g8 E4 M] (ch:g7 M E4) (K:Set E4) (hKc:IsCompact K) (L:Convex ℝ K) (l:K⊆ch.target) (b2:K.Nonempty) : (∀ k:ℕ,k ≠ 4->Subsingleton (ag M (ch.symm '' K)ᶜ k)) ∧
 Nonempty (ag M (ch.symm '' K)ᶜ 4 ≃ₗ[ℤ] ℤ) ∧
 (∀ x (hx:x∈K),Bijective (J (iy M)
  (by rintro _ ⟨y,hy,rfl⟩ h;exact hy (by change y=ch.symm x at h;rw[h];exact⟨x,hx,rfl⟩) :
   iy M '' (ch.symm '' K)ᶜ⊆({ch.symm x}:Set M)ᶜ) 4)):=by
 have cp:IsClosed (ch.symm '' K):=(hKc.image_of_continuousOn (ch.continuousOn_symm.mono l)).isClosed
 have hU:IsOpen ch.source:=ch.open_source
 have hV:IsOpen (ch.symm '' K)ᶜ:=cp.isOpen_compl
 have cq:ch.source∪(ch.symm '' K)ᶜ=univ:=by
  ext y;simp only[mem_union,mem_compl_iff,mem_univ,iff_true]
  by_cases hy:y∈ch.source
  . exact jH hy
  . exact jI fun ⟨x,hx,hxy⟩=>hy (hxy▸ch.map_target (l hx))
 let F:=b8 hU hV cq
 have s:IsOpen ch.target:=ch.open_target
 have H:IsOpen Kᶜ:=hKc.isClosed.isOpen_compl
 have bU:ch.target∪Kᶜ=univ:=by
  ext x;simp only[mem_union,mem_compl_iff,mem_univ,iff_true]
  by_cases hx:x∈ch.target
  . exact jH hx
  . exact jI fun h=>hx (l h)
 let v:=b8 s H bU
 let homeo:↥ch.source ≃ₜ ↥ch.target:=
  { toFun:=fun y=>⟨ch y.val,ch.map_source y.property⟩
    invFun:=fun x=>⟨ch.symm x.val,ch.map_target x.property⟩
    left_inv:=fun y=>ip (ch.left_inv y.property)
    right_inv:=fun x=>ip (ch.right_inv x.property)
    continuous_toFun:=(ie.mp ch.continuousOn).subtype_mk _
    continuous_invFun:=(ie.mp ch.continuousOn_symm).subtype_mk _ }
 have T:homeo '' {y:↥ch.source | y.val∈(ch.symm '' K)ᶜ}={x:↥ch.target | x.val∈Kᶜ}:=by
  ext x;simp only[mem_image,mem_ofPred_eq,mem_compl_iff]
  constructor
  . rintro⟨y,hy,rfl⟩ hmem;exact hy ⟨(homeo y).val,hmem,ch.left_inv y.property⟩
  . intro hx;refine⟨homeo.symm x,fun ⟨z,hz,hzx⟩=>hx ?_,homeo.apply_symm_apply x⟩
    have :=ju ch hzx;change ch (ch.symm z)=ch (ch.symm x.val) at this;rw[ch.right_inv (l hz),ch.right_inv x.property] at this;exact this▸hz
 let Y (k:ℕ):ag M (ch.symm '' K)ᶜ k ≃ₗ[ℤ] ag E4 Kᶜ k:=(F k).symm.trans ((bG homeo T k).trans (v k));obtain⟨x0,hx0⟩:=b2;obtain⟨eS3,hbij_x₀⟩:=cl K hKc L hx0
 refine⟨?_,?_,?_⟩
 . intro k hk
   have c0:Subsingleton (ag E4 Kᶜ k):=by
    cases k with
    | zero =>
     refine subsingleton_iff_forall_eq 0 |>.mpr fun α=>?_;obtain⟨z,hz,rfl⟩:=iC α;rw[iz]
     have bV:(Kᶜ:Set E4).Nonempty:=by
      have:Nonempty (cw 3):=⟨⟨EuclideanSpace.single 0 1,by simp⟩⟩
      obtain⟨y⟩:=this;exact⟨(eS3.invFun y).val,(eS3.invFun y).property⟩
     obtain⟨p,hp⟩:=bV
     have h0:=(et (Kᶜ) 0 (ag.mk z hz)).mpr <| by
      let zc:SC ↥(Kᶜ) 0:=d3 z•single (hh (Δ 0) ⟨p,hp⟩) 1
      have hzc:zc∈bW ↥(Kᶜ) ∅ 0:=mem_top
      refine⟨ag.mk zc hzc,(bH (X:=E4)).1 ?_⟩
      change d3 (Q (aN (Kᶜ)) 0 zc)=d3 z;rw[aug_pushSC];dsimp only[zc];rw[map_smul,aug_single];simp
     have h0':ag.mk (Q (ContinuousMap.id E4) 0 z) (by trivial)=0:=h0
     simpa[pushSC_id] using (iz (by trivial)).mp h0'
    | succ k' =>
     have E:Injective (bs (Kᶜ) k'):=fun a b h=>i7.mp <| by
      obtain⟨γ,hγ⟩:=(cg (Kᶜ) k' (a-b)).mp (by rw[map_sub,h,sub_self])
      rw[<- hγ,(ah (X:=E4) k').elim γ 0,map_zero]
     cases k' with
     | zero =>
      refine subsingleton_iff_forall_eq 0 |>.mpr fun α=>E ?_;rw[map_zero]
      have Z:ci ↥(Kᶜ) (bs (Kᶜ) 0 α)=0:=by
       have :=(bR (Kᶜ) 0 (bs (Kᶜ) 0 α)).mpr ⟨α,rfl⟩;obtain⟨z,hz,hrep⟩:=iC (bs (Kᶜ) 0 α);rw[<- hrep] at this ⊢;rw[pushRelH_mk] at this;change d3 z=0;rw[<- aug_pushSC (aN (Kᶜ)) z];exact ju (ci E4) this
      have:PathConnectedSpace (cw 3):=dg 2
      obtain⟨z,hz,hrep⟩:=iC (bs (Kᶜ) 0 α);rw[<- hrep] at Z ⊢
      let he0:=av eS3 0
      exact he0.injective (by
       rw[map_zero];exact (bH (X:=cw 3)).1 (by
        rw[map_zero]
        have:ci (cw 3) (he0 (ag.mk z hz))=d3 z:=by
         change ci (cw 3) (J eS3.toFun (by simp) 0 (ag.mk z hz))=d3 z
         rw[pushRelH_mk];change d3 (Q eS3.toFun 0 z)=d3 z;exact aug_pushSC _ z
        rw[this];exact Z))
     | succ k'' =>
      have hss:Subsingleton (ag ↥(Kᶜ) ∅ (k''+1)):=
       (av eS3 (k''+1)).toEquiv.subsingleton_congr.mpr
        (bS 3 (k''+1) (by omega) (by omega) (by omega))
      exact (E.subsingleton)
   exact (Y k).toEquiv.subsingleton_congr.mpr c0
 . obtain⟨eS3Z⟩:=cL 3 (by omega)
   have P:Bijective (bs (Kᶜ) 3):=
    ⟨fun a b h=>i7.mp <| by
     obtain⟨γ,hγ⟩:=(cg (Kᶜ) 3 (a-b)).mp (by rw[map_sub,h,sub_self])
     rw[<- hγ,(ah (X:=E4) 3).elim γ 0,map_zero],
     fun a=>(bR (Kᶜ) 3 a).mp ((ah (X:=E4) 2).elim _ 0)⟩
   exact⟨(Y 4).trans ((ks _ P).trans ((av eS3 3).trans eS3Z))⟩
 . intro x hx;obtain⟨_,hbx⟩:=cl K hKc L hx
   have I:IsOpen ({ch.symm x}:Set M)ᶜ:=isClosed_singleton.isOpen_compl
   have aU:ch.source∪({ch.symm x}:Set M)ᶜ=univ:=by
    ext y;simp only[mem_union,mem_compl_iff,mem_singleton_iff,mem_univ,iff_true]
    by_cases hy:y∈ch.source
    . exact jH hy
    . exact jI fun h=>hy (h▸ch.map_target (l hx))
   let n:=b8 hU I aU
   have aV:ch.target∪({x}:Set E4)ᶜ=univ:=by
    ext y;simp only[mem_union,mem_compl_iff,mem_singleton_iff,mem_univ,iff_true]
    by_cases hy:y∈ch.target
    . exact jH hy
    . exact jI fun h=>hy (h▸l hx)
   let q:=b8 s isClosed_singleton.isOpen_compl aV
   have r:homeo '' {y:↥ch.source | y.val∈({ch.symm x}:Set M)ᶜ}={z:↥ch.target | z.val∈({x}:Set E4)ᶜ}:=by
    ext z;simp only[mem_image,mem_ofPred_eq,mem_compl_iff,mem_singleton_iff]
    constructor
    . rintro⟨y,hy,rfl⟩ h;exact hy (by rw[show y.val=ch.symm (homeo y).val from (ch.left_inv y.property).symm,h])
    . intro hz;refine⟨homeo.symm z,fun h=>hz ?_,homeo.apply_symm_apply z⟩
      have :=ju ch h;change ch (ch.symm z.val)=ch (ch.symm x) at this;rw[ch.right_inv z.property,ch.right_inv (l hx)] at this;exact this
   have c:∀(y:↥ch.source),y.val∈(ch.symm '' K)ᶜ->y.val∈({ch.symm x}:Set M)ᶜ:=
    fun y hy h=>hy (by rw[mem_singleton_iff.mp h];exact⟨x,hx,rfl⟩)
   have d:∀(z:↥ch.target),z.val∈Kᶜ->z.val∈({x}:Set E4)ᶜ:=
    fun z hz h=>hz (by rw[mem_singleton_iff.mp h];exact hx)
   have cU:(J (ContinuousMap.id M) (B:=({ch.symm x}:Set M)ᶜ) (by rintro _ ⟨y,hy,rfl⟩;exact fun h=>hy (by change y=ch.symm x at h;rw[h];exact⟨x,hx,rfl⟩)) 4).comp (F 4).toLinearMap =
    (n 4).toLinearMap.comp (J (ContinuousMap.id ↥ch.source) (by rintro _ ⟨y,hy,rfl⟩;exact c y hy) 4):=by
    have O:=cP (A:={y:↥ch.source | y.val∈(ch.symm '' K)ᶜ}) (B:=(ch.symm '' K)ᶜ)
     (C:={y:↥ch.source | y.val∈({ch.symm x}:Set M)ᶜ}) (D:=({ch.symm x}:Set M)ᶜ)
     (aN ch.source) (by rintro _ ⟨y,hy,rfl⟩;exact hy)
     (ContinuousMap.id M) (by rintro _ ⟨y,hy,rfl⟩;exact fun h=>hy (by change y=ch.symm x at h;rw[h];exact⟨x,hx,rfl⟩))
     (ContinuousMap.id ↥ch.source) (by rintro _ ⟨y,hy,rfl⟩;exact c y hy)
     (aN ch.source) (by rintro _ ⟨y,hy,rfl⟩;exact hy) rfl 4
    refine ir fun α=>?_;rw[LinearMap.comp_apply,LinearMap.comp_apply,coe_toLinearMap,coe_toLinearMap]
    have hc:=LinearMap.congr_fun O α;rw[LinearMap.comp_apply,LinearMap.comp_apply] at hc;exact hc
   have cV:(J ⟨homeo,homeo.continuous⟩ (by rintro _ ⟨y,hy,rfl⟩;exact (r▸mem_image_of_mem homeo hy)) 4).comp (J (ContinuousMap.id ↥ch.source) (by rintro _ ⟨y,hy,rfl⟩;exact c y hy) 4) =
    (J (ContinuousMap.id ↥ch.target) (B:={z:↥ch.target | z.val∈({x}:Set E4)ᶜ}) (by rintro _ ⟨z,hz,rfl⟩;exact d z hz) 4).comp (J ⟨homeo,homeo.continuous⟩ (by rintro _ ⟨y,hy,rfl⟩;show homeo y∈{z:↥ch.target | z.val∈Kᶜ};exact T▸mem_image_of_mem homeo hy) 4):=
    cP (ContinuousMap.id ↥ch.source) _ ⟨homeo,homeo.continuous⟩ _ ⟨homeo,homeo.continuous⟩ _ (ContinuousMap.id ↥ch.target) _ rfl 4
   have b1:(J (ContinuousMap.id E4) (B:=({x}:Set E4)ᶜ)
    (by rintro _ ⟨y,hy,rfl⟩;exact fun h=>hy (by change y=x at h;rw[h];exact hx)) 4).comp (v 4).toLinearMap =
    (q 4).toLinearMap.comp (J (ContinuousMap.id ↥ch.target) (B:={z:↥ch.target | z.val∈({x}:Set E4)ᶜ}) (by rintro _ ⟨z,hz,rfl⟩;exact d z hz) 4):=by
    refine ir fun α=>?_;rw[LinearMap.comp_apply,LinearMap.comp_apply,coe_toLinearMap,coe_toLinearMap]
    have O:=cP (A:={z:↥ch.target | z.val∈Kᶜ}) (B:=Kᶜ)
     (C:={z:↥ch.target | z.val∈({x}:Set E4)ᶜ}) (D:=({x}:Set E4)ᶜ)
     (aN ch.target) (by rintro _ ⟨z,hz,rfl⟩;exact hz)
     (ContinuousMap.id E4) (by rintro _ ⟨y,hy,rfl⟩;exact fun h=>hy (by change y=x at h;rw[h];exact hx))
     (ContinuousMap.id ↥ch.target) (by rintro _ ⟨z,hz,rfl⟩;exact d z hz)
     (aN ch.target) (by rintro _ ⟨z,hz,rfl⟩;exact hz) rfl 4
    have hc:=LinearMap.congr_fun O α;rw[LinearMap.comp_apply,LinearMap.comp_apply] at hc;exact hc
   have a1:Bijective (J (ContinuousMap.id ↥ch.target) (B:={z:↥ch.target | z.val∈({x}:Set E4)ᶜ}) (by rintro _ ⟨z,hz,rfl⟩;exact d z hz) 4):=by
    have h:=hbx.comp (v 4).bijective
    change Bijective ((J (ContinuousMap.id E4) (B:=({x}:Set E4)ᶜ)
     (by rintro _ ⟨y,hy,rfl⟩;exact fun h=>hy (by change y=x at h;rw[h];exact hx)) 4).comp (v 4).toLinearMap) at h
    rw[b1] at h
    exact⟨Injective.of_comp h.1,fun y=>by obtain⟨a,ha⟩:=h.2 ((q 4) y);exact⟨a,(q 4).injective ha⟩⟩
   have a2:Bijective (J (ContinuousMap.id ↥ch.source) (B:={y:↥ch.source | y.val∈({ch.symm x}:Set M)ᶜ}) (by rintro _ ⟨y,hy,rfl⟩;exact c y hy) 4):=by
    have h:=a1.comp (bG homeo T 4).bijective
    change Bijective ((J (ContinuousMap.id ↥ch.target) (B:={z:↥ch.target | z.val∈({x}:Set E4)ᶜ}) (by rintro _ ⟨z,hz,rfl⟩;exact d z hz) 4).comp
     (J ⟨homeo,homeo.continuous⟩ (B:={z:↥ch.target | z.val∈Kᶜ}) (by rintro _ ⟨y,hy,rfl⟩;show homeo y∈{z:↥ch.target | z.val∈Kᶜ};exact T▸mem_image_of_mem homeo hy) 4)) at h
    rw[<- cV] at h
    have R:Bijective (J ⟨homeo,homeo.continuous⟩ (B:={z:↥ch.target | z.val∈({x}:Set E4)ᶜ}) (by rintro _ ⟨y,hy,rfl⟩;exact (r▸mem_image_of_mem homeo hy)) 4):=(bG homeo r 4).bijective
    exact⟨Injective.of_comp h.1,fun y=>by obtain⟨a,ha⟩:=h.2 (J ⟨homeo,homeo.continuous⟩ (B:={z:↥ch.target | z.val∈({x}:Set E4)ᶜ}) _ 4 y);exact⟨a,R.1 ha⟩⟩
   have h:=(n 4).bijective.comp a2
   change Bijective ((n 4).toLinearMap.comp (J (ContinuousMap.id ↥ch.source) (B:={y:↥ch.source | y.val∈({ch.symm x}:Set M)ᶜ}) (by rintro _ ⟨y,hy,rfl⟩;exact c y hy) 4)) at h
   rw[<- cU] at h
   exact⟨fun a b hab=>by
    obtain⟨a',rfl⟩:=(F 4).surjective a;obtain⟨b',rfl⟩:=(F 4).surjective b;exact ju (F 4) (h.1 hab),
    fun y=>by obtain⟨a,ha⟩:=h.2 y;exact⟨(F 4) a,ha⟩⟩
def ct {M:Type} [g5 M] (x:M) (μ:ag M ({x}:Set M)ᶜ 4):Prop:=
 ∀ α:ag M ({x}:Set M)ᶜ 4,∃ c:ℤ,α=c•μ
lemma fy {M:Type} [g5 M] [T2Space M] [g8 E4 M] (x:M) :
 ∃ μ:ag M ({x}:Set M)ᶜ 4,ct x μ:=by
 let ch:=chartAt E4 x
 have hx:ch x∈ch.target:=ch.map_source (mem_chart_source E4 x)
 obtain⟨_,⟨e⟩,_⟩:=bu ch {ch x} iV (convex_singleton _)
  (iZ.mpr hx) (singleton_nonempty _)
 have c:ch.symm '' ({ch x}:Set E4)={x}:=by simp[ch.left_inv (mem_chart_source E4 x)]
 rw[c] at e
 refine⟨e.symm 1,fun α=>⟨e α,?_⟩⟩
 rw[<- map_smul,smul_eq_mul,mul_one,e.symm_apply_apply]
def cc {M:Type} [g5 M] [g8 E4 M] (D:Set M):Prop:=
 ∃(ch:g7 M E4) (c:E4) (r:ℝ),0 < r∧closedBall c r⊆ch.target∧D=ch.symm '' closedBall c r
def bl {M:Type} [g5 M] [g8 E4 M] (D U:Set M):Prop:=
 ∃(ch:g7 M E4) (c:E4) (r:ℝ),0 < r∧closedBall c r⊆ch.target∧D=ch.symm '' closedBall c r∧U=ch.symm '' ball c r
lemma ac {M:Type} [g5 M] [g8 E4 M] {D U:Set M} (h:bl D U):cc D:=by
 obtain⟨ch,c,r,hr,hs,hd,_⟩:=h;exact⟨ch,c,r,hr,hs,hd⟩
lemma aa {M:Type} [g5 M] [g8 E4 M] {D U:Set M} (h:bl D U):U⊆D:=by
 obtain⟨ch,c,r,_,_,rfl,rfl⟩:=h;exact image_mono ij
def ao (N i:ℕ):UI:=ae ((i:ℝ)/(N:ℝ))
lemma bN (N:ℕ):ao N 0=0:=ip (by simp[ao])
lemma a0 {N:ℕ} (hN:0 < N):ao N N=1:=
 ip (by simp[ao,div_self (show (N:ℝ) ≠ 0 by exact_mod_cast ne_of_gt hN)])
lemma ap {X:Type} [g5 X] {A B C:Set X} (h1:(iy X) '' A⊆B) (h2:(iy X) '' B⊆C) (n:ℕ) (α:ag X A n) :
 J (iy X) h2 n (J (iy X) h1 n α) =
 J (iy X) (by intro y ⟨x,hx,hy⟩;exact hy▸h2 ⟨x,h1 ⟨x,hx,rfl⟩,rfl⟩) n α:=
 LinearMap.congr_fun (cv (iy X) h1 (iy X) h2 n) α
lemma d6 {X:Type} [g5 X] {A:Set X} (h:(iy X) '' A⊆A) (n:ℕ) (α:ag X A n) :
 J (iy X) h n α=α:=
 LinearMap.congr_fun (dz n) α
lemma ai (N m:ℕ):ao N m<=ao N (m+1):=
 max_le_max_left _ (min_le_min_left _ (div_le_div_of_nonneg_right (show (m:ℝ)<=((m+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ m) (Nat.cast_nonneg N)))
lemma a3 {N i:ℕ} (hi:i<=N):(ao N i:ℝ)=(i:ℝ)/(N:ℝ):=by
 show (ae ((i:ℝ)/(N:ℝ)):ℝ)=_
 by_cases hN:N=0
 . subst hN;rw[Nat.eq_zero_of_le_zero hi];simp[ae]
 . exact i3 (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity))
def aH {M:Type} [g5 M] [g8 E4 M] (γ:C(UI,M)) (N:ℕ) (D U:Fin N->Set M):Prop:=
 0 < N∧∀ i:Fin N,bl (D i) (U i)∧IsOpen (U i) ∧
  ∀ t∈Icc (ao N i.val) (ao N (i.val+1)),γ t∈U i
def al {M:Type} [g5 M] {x y:M} (h:x=y) :
 ag M ({x}:Set M)ᶜ 4 ≃ₗ[ℤ] ag M ({y}:Set M)ᶜ 4:=by
 subst h;exact LinearEquiv.refl ℤ _
lemma cm {M:Type} [g5 M] {x:M} (h:x=x) (α:ag M ({x}:Set M)ᶜ 4):al h α=α:=rfl
lemma aS {M:Type} [g5 M] {x y z:M} (h1:x=y) (h2:y=z) (α:ag M ({x}:Set M)ᶜ 4):al h2 (al h1 α)=al (h1.trans h2) α:=by
 subst h1 h2;rfl
lemma d7 {M:Type} [g5 M] {x y:M} (h:x=y) {α:ag M ({x}:Set M)ᶜ 4} (hα:ct x α):ct y (al h α):=fun β=>by
 obtain⟨c,hc⟩:=hα ((al h).symm β)
 exact⟨c,by simpa[jq] using ju (al h) hc⟩
lemma cI {M:Type} [g5 M] [T2Space M] [g8 E4 M] {D:Set M} (hD:cc D) {x:M} (hx:x∈D) :
 Bijective (J (iy M)
  (by rintro _ ⟨y,hy,rfl⟩ h;exact hy (by change y=x at h;rwa[h]) :
   iy M '' Dᶜ⊆({x}:Set M)ᶜ) 4):=by
 obtain⟨ch,c,r,hr,hsub,rfl⟩:=hD;obtain⟨u,hu,rfl⟩:=hx
 exact (bu ch (closedBall c r) (iW c r)
  (iY c r) hsub ⟨c,iO (jw hr)⟩).2.2 u hu
def aT {M:Type} [g5 M] [T2Space M] [g8 E4 M] {D:Set M} (hD:cc D) {x y:M} (hx:x∈D) (hy:y∈D) :
 ag M ({x}:Set M)ᶜ 4 ≃ₗ[ℤ] ag M ({y}:Set M)ᶜ 4:=
 (ks _ (cI hD hx)).symm.trans (ks _ (cI hD hy))
lemma fn {M:Type} [g5 M] [T2Space M] [g8 E4 M] {D:Set M} (hD:cc D) {x:M} (hx:x∈D) (α:ag M ({x}:Set M)ᶜ 4) :
 aT hD hx hx α=α:=by simp[aT]
lemma bX {M:Type} [g5 M] [T2Space M] [g8 E4 M] {D:Set M} (hD:cc D) {x y z:M} (hx:x∈D) (hy:y∈D) (hz:z∈D) (α:ag M ({x}:Set M)ᶜ 4):aT hD hy hz (aT hD hx hy α)=aT hD hx hz α:=by
 simp[aT]
lemma cu {M:Type} [g5 M] [T2Space M] [g8 E4 M] {D:Set M} (hD:cc D) {x y:M} (hx:x∈D) (hy:y∈D) (h:x=y) (α:ag M ({x}:Set M)ᶜ 4):aT hD hx hy α=al h α:=by
 subst h;rw[fn,cm]
lemma f8 {M:Type} [g5 M] [T2Space M] [g8 E4 M] {D:Set M} (hD:cc D) {x y:M} (hx:x∈D) (hy:y∈D) {α:ag M ({x}:Set M)ᶜ 4} (hα:ct x α):ct y (aT hD hx hy α):=fun β=>by
 obtain⟨c,hc⟩:=hα ((aT hD hx hy).symm β)
 exact⟨c,by simpa[jq] using ju (aT hD hx hy) hc⟩
lemma ea {M:Type} [g5 M] [T2Space M] [g8 E4 M] {D1 D2:Set M} (hD1:cc D1) (hD2:cc D2) (c:D1=D2) {x1 y1 x2 y2:M} (hx1:x1∈D1) (hy1:y1∈D1) (hx2:x2∈D2) (hy2:y2∈D2) (hx:x1=x2) (hy:y1=y2) (α:ag M ({x1}:Set M)ᶜ 4) :
 al hy (aT hD1 hx1 hy1 α)=aT hD2 hx2 hy2 (al hx α):=by
 subst c hx hy;simp[cm]
lemma cJ {M:Type} [g5 M] [T2Space M] [g8 E4 M] {D1 D2:Set M} (hD1:cc D1) (hD2:cc D2) (c:D1=D2) {x y:M} (hx1:x∈D1) (hy1:y∈D1) (hx2:x∈D2) (hy2:y∈D2) (α:ag M ({x}:Set M)ᶜ 4) :
 aT hD1 hx1 hy1 α=aT hD2 hx2 hy2 α:=by
 subst c;rfl
lemma d8 {M:Type} [g5 M] [T2Space M] [g8 E4 M] {D1 D2:Set M} (hD1:cc D1) (hD2:cc D2) (hsub:D1⊆D2) {x y:M} (hx:x∈D1) (hy:y∈D1) (α:ag M ({x}:Set M)ᶜ 4) :
 aT hD1 hx hy α=aT hD2 (hsub hx) (hsub hy) α:=by
 let e1:=ks _ (cI hD1 hx)
 let e2:=ks _ (cI hD2 (hsub hx))
 let β:=e2.symm α
 have h1:J (iy M) (B:=D1ᶜ) (by rintro _ ⟨z,hz,rfl⟩ h;exact hz (hsub h)) 4 β=e1.symm α:=by
  apply e1.injective
  have hc:=ap (A:=D2ᶜ) (B:=D1ᶜ) (C:=({x}:Set M)ᶜ)
   (by rintro _ ⟨z,hz,rfl⟩ h;exact hz (hsub h))
   (by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=x at h;rw[h];exact hx)) 4 β
  exact hc.trans ((e2.apply_symm_apply α).trans (e1.apply_symm_apply α).symm)
 change J (ContinuousMap.id M) (B:=({y}:Set M)ᶜ) (by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=y at h;rw[h];exact hy)) 4 (e1.symm α) =
  J (ContinuousMap.id M) (B:=({y}:Set M)ᶜ) (by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=y at h;rw[h];exact hsub hy)) 4 β
 rw[<- h1]
 exact ap (A:=D2ᶜ) (B:=D1ᶜ) (C:=({y}:Set M)ᶜ)
  (by rintro _ ⟨z,hz,rfl⟩ h;exact hz (hsub h))
  (by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=y at h;rw[h];exact hy)) 4 β
lemma dF {M:Type} [g5 M] [T2Space M] [g8 E4 M] {D:Set M} (hD:cc D) {x y z:M} (hx:x∈D) (hy:y∈D) (hz:z∈D) (hyz:y=z) (α:ag M ({x}:Set M)ᶜ 4) :
 al hyz (aT hD hx hy α)=aT hD hx hz α:=by
 subst hyz;simp[cm]
def aL {M:Type} [g5 M] [T2Space M] [g8 E4 M] {γ:C(UI,M)} {N:ℕ} {D U:Fin N->Set M} (hc:aH γ N D U) :
 ∀(m:ℕ),m<=N->ag M ({γ 0}:Set M)ᶜ 4 ≃ₗ[ℤ] ag M ({γ (ao N m)}:Set M)ᶜ 4
 | 0,_ =>al (ju γ (bN N).symm)
 | m+1,hm =>
  (aL hc m (kf hm)).trans
   (aT (ac (hc.2 ⟨m,hm⟩).1)
    (aa (hc.2 ⟨m,hm⟩).1 ((hc.2 ⟨m,hm⟩).2.2 _ ⟨le_rfl,ai N m⟩))
    (aa (hc.2 ⟨m,hm⟩).1 ((hc.2 ⟨m,hm⟩).2.2 _ ⟨ai N m,le_rfl⟩)))
def aO {M:Type} [g5 M] [T2Space M] [g8 E4 M] {γ:C(UI,M)} {N:ℕ} {D U:Fin N->Set M} (hc:aH γ N D U) :
 ag M ({γ 0}:Set M)ᶜ 4 ≃ₗ[ℤ] ag M ({γ 1}:Set M)ᶜ 4:=
 (aL hc N le_rfl).trans (al (ju γ (a0 hc.1)))
lemma bY {M:Type} [g5 M] [T2Space M] [g8 E4 M] {γ:C(UI,M)} {N:ℕ} {D U:Fin N->Set M} (hc:aH γ N D U) (h0:0<=N) (α:ag M ({γ 0}:Set M)ᶜ 4) :
 aL hc 0 h0 α=al (ju γ (bN N).symm) α:=rfl
lemma bi {M:Type} [g5 M] [T2Space M] [g8 E4 M] {γ:C(UI,M)} {N:ℕ} {D U:Fin N->Set M} (hc:aH γ N D U) (m:ℕ) (hm:m+1<=N) (α:ag M ({γ 0}:Set M)ᶜ 4) :
 aL hc (m+1) hm α =
  aT (ac (hc.2 ⟨m,hm⟩).1)
   (aa (hc.2 ⟨m,hm⟩).1 ((hc.2 ⟨m,hm⟩).2.2 _ ⟨le_rfl,ai N m⟩))
   (aa (hc.2 ⟨m,hm⟩).1 ((hc.2 ⟨m,hm⟩).2.2 _ ⟨ai N m,le_rfl⟩))
   (aL hc m (kf hm) α):=rfl
lemma fZ {M:Type} [g5 M] [T2Space M] [g8 E4 M] {γ:C(UI,M)} {N:ℕ} {D U:Fin N->Set M} (hc:aH γ N D U) (m:ℕ) (hm:m<=N) {α:ag M ({γ 0}:Set M)ᶜ 4} (hα:ct (γ 0) α) :
 ct (γ (ao N m)) (aL hc m hm α):=by
 induction m with
 | zero=>exact d7 _ hα
 | succ m ih =>
  rw[bi];exact f8 _ _ _ (ih (kf hm))
lemma bF {M:Type} [g5 M] [T2Space M] [g8 E4 M] {z:M} {W:Set M} (hW:IsOpen W) (hz:z∈W) :
 ∃ D U:Set M,bl D U∧IsOpen U∧z∈U∧D⊆W:=by
 let ch:=chartAt E4 z
 have c:z∈ch.source:=mem_chart_source E4 z
 have hO:IsOpen (ch.target∩ch.symm⁻¹' W):=ch.isOpen_inter_preimage_symm hW
 have d:ch z∈ch.target∩ch.symm⁻¹' W:=
  ⟨ch.map_source c,by simpa[ch.left_inv c] using hz⟩
 obtain⟨δ,hδ,hsub⟩:=ke.mp hO (ch z) d
 have hcb:closedBall (ch z) (δ / 2)⊆ch.target∩ch.symm⁻¹' W:=
  (ik (by linarith)).trans hsub
 refine⟨ch.symm '' closedBall (ch z) (δ / 2),ch.symm '' ball (ch z) (δ / 2),
  ⟨ch,ch z,δ / 2,by linarith,hcb.trans il,rfl,rfl⟩,
  ch.isOpen_image_symm_of_subset_target iP (ij.trans (hcb.trans il)),
  ⟨ch z,iN (by linarith),ch.left_inv c⟩,
  by rintro _ ⟨u,hu,rfl⟩;exact (hcb hu).2⟩
lemma cN {M:Type} [g5 M] [T2Space M] [g8 E4 M] {D1 U1 D2 U2:Set M} (h1:bl D1 U1) (h2:bl D2 U2) (hU1:IsOpen U1) (hU2:IsOpen U2) (γ:C(UI,M)) {a b:UI} (hab:a<=b) (d:∀ t∈Icc a b,γ t∈U1∩U2) (α:ag M ({γ a}:Set M)ᶜ 4) :
 aT (ac h1) (aa h1 (d a ⟨le_rfl,hab⟩).1)
  (aa h1 (d b ⟨hab,le_rfl⟩).1) α =
 aT (ac h2) (aa h2 (d a ⟨le_rfl,hab⟩).2)
  (aa h2 (d b ⟨hab,le_rfl⟩).2) α:=by
 have hD1:=ac h1;have hD2:=ac h2
 have hU₁D:=aa h1;have hU₂D:=aa h2
 let S:Set ↥(Icc a b):={t | aT hD1 (hU₁D (d a ⟨le_rfl,hab⟩).1) (hU₁D (d t.val t.property).1) α =
  aT hD2 (hU₂D (d a ⟨le_rfl,hab⟩).2) (hU₂D (d t.val t.property).2) α}
 have n:IsClopen S:=by
  have l:∀(t:↥(Icc a b)),
   ∃(E UE:Set M) (_:bl E UE),IsOpen UE ∧
    γ t.val∈UE∧E⊆U1∩U2 ∧
    (t∈S->∀ s:↥(Icc a b),γ s.val∈UE->s∈S) ∧
    (t∉S->∀ s:↥(Icc a b),γ s.val∈UE->s∉S):=fun t=>by
   obtain⟨E,UE,hE,hUE_o,htUE,hEsub⟩:=bF (hU1.inter hU2) (d t.val t.property)
   have v:=ac hE;have c:=aa hE;refine⟨E,UE,hE,hUE_o,htUE,hEsub,?_,?_⟩
   . intro ht s hs;change aT hD1 _ _ α=aT hD2 _ _ α
     rw[<- bX hD1 _ (hU₁D (d t.val t.property).1) (hU₁D (d s.val s.property).1),
      <- bX hD2 _ (hU₂D (d t.val t.property).2) (hU₂D (d s.val s.property).2),ht,
      <- d8 v hD1 (hEsub.trans (il.trans hU₁D)) (c htUE) (c hs),
      <- d8 v hD2 (hEsub.trans (im.trans hU₂D)) (c htUE) (c hs)]
   . intro ht s hs hS;apply ht;change aT hD1 _ _ α=aT hD2 _ _ α
     rw[<- bX hD1 _ (hU₁D (d s.val s.property).1) (hU₁D (d t.val t.property).1),
      <- bX hD2 _ (hU₂D (d s.val s.property).2) (hU₂D (d t.val t.property).2),hS,
      <- d8 v hD1 (hEsub.trans (il.trans hU₁D)) (c hs) (c htUE),
      <- d8 v hD2 (hEsub.trans (im.trans hU₂D)) (c hs) (c htUE)]
  refine⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht=>?_),isOpen_iff_mem_nhds.mpr fun t ht=>?_⟩
  . obtain⟨_,UE,_,hUE_o,htUE,_,_,hn⟩:=l t;exact kl ((hUE_o.preimage (γ.continuous.comp hZ)).mem_nhds htUE) (hn ht)
  . obtain⟨_,UE,_,hUE_o,htUE,_,hp,_⟩:=l t;exact kl ((hUE_o.preimage (γ.continuous.comp hZ)).mem_nhds htUE) (hp ht)
 have A:IsPreconnected (Icc a b):=by
  have B:ae '' Icc (a:ℝ) (b:ℝ)=Icc a b:=by
   ext u;simp only[mem_image,mem_Icc];constructor
   . rintro⟨r,⟨hr1,hr2⟩,rfl⟩
     exact⟨le_max_of_le_right (le_min a.2.2 hr1),max_le b.2.1 (jx (min_le_right 1 r) hr2)⟩
   . rintro⟨hu1,hu2⟩;exact⟨(u:ℝ),⟨hu1,hu2⟩,ip (i3 u.2.1 u.2.2)⟩
  rw[<- B];exact isPreconnected_Icc.image ae ad.continuousOn
 have:ConnectedSpace ↥(Icc a b):=Subtype.connectedSpace ⟨⟨a,le_rfl,hab⟩,A⟩
 have q:(⟨b,hab,le_rfl⟩:↥(Icc a b))∈S:=by
  have hSu:=n.eq_univ ⟨⟨a,le_rfl,hab⟩,by simp[S,fn]⟩
  have:(⟨b,hab,le_rfl⟩:↥(Icc a b))∈(univ:Set ↥(Icc a b)):=iJ _
  rwa[<- hSu] at this
 exact q
lemma eN {M:Type} [g5 M] [T2Space M] [g8 E4 M] {γ:C(UI,M)} {K:ℕ} {DA UA DB UB:Fin K->Set M} (ha:aH γ K DA UA) (hb:aH γ K DB UB) (α:ag M ({γ 0}:Set M)ᶜ 4) (k:ℕ) (hk:k<=K) :
 aL ha k hk α=aL hb k hk α:=by
 induction k with
 | zero=>rw[bY,bY]
 | succ k ih =>
  rw[bi,bi,ih (le_of_succ_le hk)];exact cN (ha.2 ⟨k,hk⟩).1 (hb.2 ⟨k,hk⟩).1 (ha.2 ⟨k,hk⟩).2.1 (hb.2 ⟨k,hk⟩).2.1
   γ (ai _ k) (fun t ht=>⟨(ha.2 ⟨k,hk⟩).2.2 t ht,(hb.2 ⟨k,hk⟩).2.2 t ht⟩) _
lemma fr {M:Type} [g5 M] [T2Space M] [g8 E4 M] (γ:C(UI,M)):∃ N D U,aH γ N D U:=by
 let n (t:UI):=(bF iQ (iJ (γ t))).choose_spec.choose
 have c (t:UI):bl ((bF iQ (iJ (γ t))).choose) (n t) ∧
  IsOpen (n t)∧γ t∈n t:=by
  have :=(bF iQ (iJ (γ t))).choose_spec.choose_spec;exact⟨this.1,this.2.1,this.2.2.1⟩
 obtain⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric iX
  (fun t:UI=>(c t).2.1.preimage γ.continuous)
  (fun t _ =>iK.mpr ⟨t,(c t).2.2⟩)
 let N:=Nat.ceil (1 / δ)+1
 have l:0 < N:=succ_pos _
 have d:(1:ℝ)/(N:ℝ) < δ:=by
  have:1 / δ < (N:ℝ):=by dsimp[N];push_cast;linarith [Nat.le_ceil (1 / δ)]
  have hNp:(0:ℝ) < N:=by positivity
  rwa[div_lt_iff₀ hNp,<- div_lt_iff₀' hδ]
 have q (i:Fin N):∃ t:UI,∀ u∈Icc (ao N i.val) (ao N (i.val+1)),γ u∈n t:=by
  obtain⟨t,ht⟩:=hleb (ao N i.val) (iJ _)
  refine⟨t,fun u hu=>ht ?_⟩
  rw[mem_ball,Subtype.dist_eq,dist_eq,abs_lt]
  have h1:=a3 (jw i.isLt)
  have h2:=a3 (kB i.isLt)
  have hlo:(i.val:ℝ)/N<=(u:ℝ):=by rw[<- h1];exact hu.1
  have hhi:(u:ℝ)<=((i.val+1:ℕ):ℝ)/N:=by rw[<- h2];exact hu.2
  push_cast at hhi
  exact⟨by linarith [h1,d],by linarith [h1,d,show ((i.val:ℝ)+1)/N-(i.val:ℝ)/N=1/N by ring]⟩
 choose idx hidx using q
 exact⟨N,fun i=>(bF iQ (iJ (γ (idx i)))).choose,fun i=>n (idx i),l,fun i=>⟨(c (idx i)).1,(c (idx i)).2.1,hidx i⟩⟩
lemma em {M:Type} [g5 M] [T2Space M] [g8 E4 M] {γ:C(UI,M)} {N1:ℕ} {D1 U1:Fin N1->Set M} (hc1:aH γ N1 D1 U1) {N2:ℕ} {D2 U2:Fin N2->Set M} (hc2:aH γ N2 D2 U2) (α:ag M ({γ 0}:Set M)ᶜ 4):aO hc1 α=aO hc2 α:=by
 have s {N:ℕ} {D U:Fin N->Set M} (hc:aH γ N D U) (Mmul:ℕ) (hM:0 < Mmul) :
  let D' (j:Fin (N*Mmul)):=D ⟨j.val/Mmul,hQ (i9 N Mmul▸j.isLt)⟩
  let U' (j:Fin (N*Mmul)):=U ⟨j.val/Mmul,hQ (i9 N Mmul▸j.isLt)⟩
  ∃(hc':aH γ (N*Mmul) D' U'),
   ∀(α:ag M ({γ 0}:Set M)ᶜ 4),aO hc' α=aO hc α:=by
  intro D' U'
  have hNp:(0:ℝ) < N:=by exact_mod_cast hc.1
  have a1:(0:ℝ) < Mmul:=by exact_mod_cast hM
  have v (j:Fin (N*Mmul)) :
   ao N (j.val/Mmul)<=ao (N*Mmul) j.val ∧
   ao (N*Mmul) (j.val+1)<=ao N (j.val/Mmul+1):=by
   constructor
   . refine max_le_max_left _ (min_le_min_left _ ((div_le_div_iff₀ hNp (by push_cast;positivity)).mpr ?_))
     have:(j.val/Mmul)*Mmul<=j.val:=Nat.div_mul_le_self _ _
     exact_mod_cast (by nlinarith:(j.val/Mmul)*(N*Mmul)<=j.val*N)
   . refine max_le_max_left _ (min_le_min_left _ ((div_le_div_iff₀ (by push_cast;positivity) hNp).mpr ?_))
     have:j.val+1<=(j.val/Mmul+1)*Mmul:=by have :=Nat.div_add_mod j.val Mmul;have :=Nat.mod_lt j.val hM;nlinarith
     exact_mod_cast (by nlinarith:(j.val+1)*N<=(j.val/Mmul+1)*(N*Mmul))
  let hc':aH γ (N*Mmul) D' U':=⟨Nat.mul_pos hc.1 hM,fun j=>⟨(hc.2 _).1,(hc.2 _).2.1,fun t ht =>(hc.2 _).2.2 t ⟨jx (v j).1 ht.1,jx ht.2 (v j).2⟩⟩⟩
  have c (m q:ℕ) (hqm:q*Mmul<=m):ao N q<=ao (N*Mmul) m:=by
   refine max_le_max_left _ (min_le_min_left _ ((div_le_div_iff₀ hNp (by push_cast;positivity)).mpr ?_))
   exact_mod_cast (by nlinarith:q*(N*Mmul)<=m*N)
  have d (m q:ℕ) (hqm:m<=(q+1)*Mmul):ao (N*Mmul) m<=ao N (q+1):=by
   refine max_le_max_left _ (min_le_min_left _ ((div_le_div_iff₀ (by push_cast;positivity) hNp).mpr ?_))
   exact_mod_cast (by nlinarith:m*N<=(q+1)*(N*Mmul))
  have F:∀(m:ℕ) (hm:m<=N*Mmul) (α:ag M ({γ 0}:Set M)ᶜ 4) (q:ℕ) (hq:q < N)
   (hlo:q*Mmul<=m) (hhi:m<=(q+1)*Mmul),
   aL hc' m hm α =
    aT (ac (hc.2 ⟨q,hq⟩).1)
     (aa (hc.2 ⟨q,hq⟩).1 ((hc.2 ⟨q,hq⟩).2.2 _ ⟨le_rfl,jx (c m q hlo) (d m q hhi)⟩))
     (aa (hc.2 ⟨q,hq⟩).1 ((hc.2 ⟨q,hq⟩).2.2 _ ⟨c m q hlo,d m q hhi⟩))
     (aL hc q (jw hq) α):=by
   intro m;induction m with
   | zero =>
    intro hm α q hq hlo hhi
    have hq0:q=0:=by nlinarith
    subst hq0
    have Z:(ao N 0)=(ao (N*Mmul) 0):=by rw[bN,bN]
    have B:aL hc' 0 (zero_le _) α=al (ju γ (bN _).symm) α:=rfl;rw[B,bY]
    have H:=cu (ac (hc.2 ⟨0,hq⟩).1)
     (aa (hc.2 ⟨0,hq⟩).1 ((hc.2 ⟨0,hq⟩).2.2 _ ⟨le_rfl,jx (c 0 0 hlo) (d 0 0 hhi)⟩))
     (aa (hc.2 ⟨0,hq⟩).1 ((hc.2 ⟨0,hq⟩).2.2 _ ⟨c 0 0 hlo,d 0 0 hhi⟩))
     (ju γ Z) (al (ju γ (bN N).symm) α)
    rw[H,aS]
   | succ m ih =>
    intro hm α q hq hlo hhi
    by_cases hm_eq:m+1=q*Mmul
    . have:0 < q:=by by_contra h0;push Not at h0;interval_cases q;simp at hm_eq
      let q':=q-1
      have hq':q'+1=q:=jF this
      have hdiv:m/Mmul=q':=Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
      have P:(⟨m/Mmul,hQ (i9 N Mmul▸hm)⟩:Fin N)=⟨q',by omega⟩:=iA hdiv
      have R:ao (N*Mmul) (m+1)=ao N q:=by
       show ae (((m+1:ℕ):ℝ)/((N*Mmul:ℕ):ℝ))=ae ((q:ℝ)/(N:ℝ));rw[hm_eq];congr 1;push_cast;exact mul_div_mul_right (q:ℝ) (N:ℝ) (jt a1)
      rw[bi,ih (le_of_succ_le hm) α q' (by omega) (by nlinarith) (by nlinarith)]
      have E:aT (ac (hc'.2 ⟨m,hm⟩).1)
       (aa (hc'.2 ⟨m,hm⟩).1 ((hc'.2 ⟨m,hm⟩).2.2 _ ⟨le_rfl,ai _ m⟩))
       (aa (hc'.2 ⟨m,hm⟩).1 ((hc'.2 ⟨m,hm⟩).2.2 _ ⟨ai _ m,le_rfl⟩))
       (aT (ac (hc.2 ⟨q',by omega⟩).1)
        (aa (hc.2 ⟨q',by omega⟩).1 ((hc.2 ⟨q',by omega⟩).2.2 _ ⟨le_rfl,jx (c m q' (by nlinarith)) (d m q' (by nlinarith))⟩))
        (aa (hc.2 ⟨q',by omega⟩).1 ((hc.2 ⟨q',by omega⟩).2.2 _ ⟨c m q' (by nlinarith),d m q' (by nlinarith)⟩))
        (aL hc q' (by omega) α)) =
       aT (ac (hc.2 ⟨q',by omega⟩).1)
        (aa (hc.2 ⟨q',by omega⟩).1 ((hc.2 ⟨q',by omega⟩).2.2 _ ⟨le_rfl,jx (c m q' (by nlinarith)) (d m q' (by nlinarith))⟩))
        (aa (hc.2 ⟨q',by omega⟩).1 ((hc.2 ⟨q',by omega⟩).2.2 _ ⟨c (m+1) q' (by nlinarith),d (m+1) q' (by nlinarith)⟩))
        (aL hc q' (by omega) α):=by
       rw[cJ
        (ac (hc'.2 ⟨m,hm⟩).1)
        (ac (hc.2 ⟨q',by omega⟩).1)
        (ju D P)
        (aa (hc'.2 ⟨m,hm⟩).1 ((hc'.2 ⟨m,hm⟩).2.2 _ ⟨le_rfl,ai _ m⟩))
        (aa (hc'.2 ⟨m,hm⟩).1 ((hc'.2 ⟨m,hm⟩).2.2 _ ⟨ai _ m,le_rfl⟩))
        (aa (hc.2 ⟨q',by omega⟩).1 ((hc.2 ⟨q',by omega⟩).2.2 _ ⟨c m q' (by nlinarith),d m q' (by nlinarith)⟩))
        (aa (hc.2 ⟨q',by omega⟩).1 ((hc.2 ⟨q',by omega⟩).2.2 _ ⟨c (m+1) q' (by nlinarith),d (m+1) q' (by nlinarith)⟩))]
       exact bX (ac (hc.2 ⟨q',by omega⟩).1) _ _ _ _
      rw[E]
      have n:∀ {a b:ℕ} (hab:a=b) (ha:a<=N) (hb:b<=N),
       al (ju γ (ju (ao N) hab)) (aL hc a ha α)=aL hc b hb α:=by
       intro a b hab ha hb;subst hab;simp[cm]
      have I:aL hc q (jw hq) α =
       al (ju γ (ju (ao N) hq'))
        (aT (ac (hc.2 ⟨q',by omega⟩).1)
         (aa (hc.2 ⟨q',by omega⟩).1 ((hc.2 ⟨q',by omega⟩).2.2 _ ⟨le_rfl,ai N q'⟩))
         (aa (hc.2 ⟨q',by omega⟩).1 ((hc.2 ⟨q',by omega⟩).2.2 _ ⟨ai N q',le_rfl⟩))
         (aL hc q' (by omega) α)):=by
       rw[<- bi hc q' (by omega) α]
       exact (n hq' (by omega) (jw hq)).symm
      have T:ao (N*Mmul) (m+1)=ao N (q'+1):=by rwa[hq']
      rw[cu (ac (hc.2 ⟨q,hq⟩).1) _ _ (congrArg γ R.symm),I,aS]
      exact (dF (ac (hc.2 ⟨q',by omega⟩).1)
       (aa (hc.2 ⟨q',by omega⟩).1 ((hc.2 ⟨q',by omega⟩).2.2 _ ⟨le_rfl,ai N q'⟩))
       (aa (hc.2 ⟨q',by omega⟩).1 ((hc.2 ⟨q',by omega⟩).2.2 _ ⟨ai N q',le_rfl⟩))
       (aa (hc.2 ⟨q',by omega⟩).1 ((hc.2 ⟨q',by omega⟩).2.2 _ ⟨c (m+1) q' (by nlinarith),d (m+1) q' (by nlinarith)⟩))
       (ju γ T.symm) (aL hc q' (by omega) α)).symm
    . have hdiv:m/Mmul=q:=Nat.div_eq_of_lt_le (by omega) (by nlinarith)
      have P:(⟨m/Mmul,hQ (i9 N Mmul▸hm)⟩:Fin N)=⟨q,hq⟩:=iA hdiv
      rw[bi,ih (le_of_succ_le hm) α q hq (by omega) (by omega)]
      rw[cJ
       (ac (hc'.2 ⟨m,hm⟩).1)
       (ac (hc.2 ⟨q,hq⟩).1)
       (ju D P)
       (aa (hc'.2 ⟨m,hm⟩).1 ((hc'.2 ⟨m,hm⟩).2.2 _ ⟨le_rfl,ai _ m⟩))
       (aa (hc'.2 ⟨m,hm⟩).1 ((hc'.2 ⟨m,hm⟩).2.2 _ ⟨ai _ m,le_rfl⟩))
       (aa (hc.2 ⟨q,hq⟩).1 ((hc.2 ⟨q,hq⟩).2.2 _ ⟨c m q (by omega),d m q (by omega)⟩))
       (aa (hc.2 ⟨q,hq⟩).1 ((hc.2 ⟨q,hq⟩).2.2 _ ⟨c (m+1) q (by omega),d (m+1) q hhi⟩))]
      rw[bX]
  refine⟨hc',fun α=>?_⟩
  let qL:=N-1
  have l:qL < N:=sub_lt hc.1 jD
  have r:qL+1=N:=jF hc.1
  have h:=F (N*Mmul) le_rfl α qL l (by nlinarith) (by rw[r])
  change al (ju γ (a0 (Nat.mul_pos hc.1 hM))) (aL hc' (N*Mmul) le_rfl α) =
   al (ju γ (a0 hc.1)) (aL hc N le_rfl α)
  rw[h]
  have L:aL hc N le_rfl α =
   al (ju γ (ju (ao N) r))
    (aT (ac (hc.2 ⟨qL,l⟩).1)
     (aa (hc.2 ⟨qL,l⟩).1 ((hc.2 ⟨qL,l⟩).2.2 _ ⟨le_rfl,ai N qL⟩))
     (aa (hc.2 ⟨qL,l⟩).1 ((hc.2 ⟨qL,l⟩).2.2 _ ⟨ai N qL,le_rfl⟩))
     (aL hc qL (jw l) α)):=by
   rw[<- bi hc qL (by omega) α]
   have n:∀ {a b:ℕ} (hab:a=b) (ha:a<=N) (hb:b<=N),
    al (ju γ (ju (ao N) hab)) (aL hc a ha α)=aL hc b hb α:=by
    intro a b hab ha hb;subst hab;simp[cm]
   exact (n r (by omega) le_rfl).symm
  have a2:ao (N*Mmul) (N*Mmul)=ao N (qL+1):=by rw[r,a0 (Nat.mul_pos hc.1 hM),a0 hc.1]
  have aU:ao N qL<=ao (N*Mmul) (N*Mmul):=c (N*Mmul) qL (Nat.mul_le_mul_right Mmul (jw l))
  have aV:ao (N*Mmul) (N*Mmul)<=ao N (qL+1):=d (N*Mmul) qL (by rw[r])
  have hγ_pt:γ (ao (N*Mmul) (N*Mmul))=γ (ao N (qL+1)):=ju γ a2
  have hγ_end:γ (ao N (qL+1))=γ 1:=ju γ (by rw[r,a0 hc.1])
  have X:=dF (ac (hc.2 ⟨qL,l⟩).1)
   (aa (hc.2 ⟨qL,l⟩).1 ((hc.2 ⟨qL,l⟩).2.2 _ ⟨le_rfl,ai N qL⟩))
   (aa (hc.2 ⟨qL,l⟩).1 ((hc.2 ⟨qL,l⟩).2.2 _ ⟨aU,aV⟩))
   (aa (hc.2 ⟨qL,l⟩).1 ((hc.2 ⟨qL,l⟩).2.2 _ ⟨ai N qL,le_rfl⟩))
   hγ_pt (aL hc qL (jw l) α)
  calc al (ju γ (a0 (Nat.mul_pos hc.1 hM)))
        (aT (ac (hc.2 ⟨qL,l⟩).1) _ _ (aL hc qL (jw l) α))
      = al hγ_end (al hγ_pt (aT (ac (hc.2 ⟨qL,l⟩).1) _ _ (aL hc qL (jw l) α))):=(aS hγ_pt hγ_end _).symm
    _ =al hγ_end (aT (ac (hc.2 ⟨qL,l⟩).1) _ _ (aL hc qL (jw l) α)):=ju (al hγ_end) X
    _ =al (ju γ (a0 hc.1)) (aL hc N le_rfl α):=by
        have h1:=aS (ju γ (ju (ao N) r)) (ju γ (a0 hc.1))
          (aT (ac (hc.2 ⟨qL,l⟩).1)
            (aa (hc.2 ⟨qL,l⟩).1 ((hc.2 ⟨qL,l⟩).2.2 _ ⟨le_rfl,ai N qL⟩))
            (aa (hc.2 ⟨qL,l⟩).1 ((hc.2 ⟨qL,l⟩).2.2 _ ⟨ai N qL,le_rfl⟩))
            (aL hc qL (jw l) α))
        exact h1.symm.trans (ju (al (ju γ (a0 hc.1))) L.symm)
 obtain⟨hc1',h1eq⟩:=s hc1 N2 hc2.1;obtain⟨hc2',h2eq⟩:=s hc2 N1 hc1.1
 have Y:N1*N2=N2*N1:=i9 N1 N2
 let D2'' (j:Fin (N1*N2)):=D2 ⟨j.val/N1,hQ j.isLt⟩
 let U2'' (j:Fin (N1*N2)):=U2 ⟨j.val/N1,hQ j.isLt⟩
 have hc2'':aH γ (N1*N2) D2'' U2'':=by
  have:∀(K:ℕ) (hK:K=N2*N1),aH γ K
   (fun j:Fin K=>D2 ⟨j.val/N1,hQ (i9 N1 N2▸hK▸j.isLt)⟩)
   (fun j:Fin K=>U2 ⟨j.val/N1,hQ (i9 N1 N2▸hK▸j.isLt)⟩):=by
   rintro _ rfl;exact hc2'
  exact this (N1*N2) Y
 have A:aL hc1' (N1*N2) le_rfl α=aL hc2'' (N1*N2) le_rfl α:=
  eN (K:=N1*N2) (DA:=fun j=>D1 ⟨j.val/N2,hQ (i9 N1 N2▸j.isLt)⟩)
   (UA:=fun j=>U1 ⟨j.val/N2,hQ (i9 N1 N2▸j.isLt)⟩)
   (DB:=D2'') (UB:=U2'')
   hc1' hc2'' α (N1*N2) le_rfl
 have O:aO hc2'' α=aO hc2' α:=by
  have:∀(K:ℕ) (hK:K=N2*N1) (hcA:aH γ K
   (fun j:Fin K=>D2 ⟨j.val/N1,hQ (i9 N1 N2▸hK▸j.isLt)⟩)
   (fun j:Fin K=>U2 ⟨j.val/N1,hQ (i9 N1 N2▸hK▸j.isLt)⟩)),
   aO hcA α=aO hc2' α:=by
   rintro _ rfl hcA;rfl
  exact this (N1*N2) Y hc2''
 rw[<- h1eq α,<- h2eq α,<- O];exact ju (al (ju γ (a0 (Nat.mul_pos hc1.1 hc2.1)))) A
lemma fa {M:Type} [g5 M] [T2Space M] [g8 E4 M] {p0 q0:M} {K:ℕ} (c:0 < K) {H:C(aq 2,M)} {a b:UI} (hab:a<=b) (hHl:∀ t:UI,H (fun l=>if l=0 then 0 else t)=p0) (hHr:∀ t:UI,H (fun l=>if l=0 then 1 else t)=q0) {D U:Fin K->Set M} (hDU:∀ i:Fin K,bl (D i) (U i)∧IsOpen (U i) ∧
  ∀ s∈Icc (ao K i.val) (ao K (i.val+1)),∀ t∈Icc a b,H (fun l=>if l=0 then s else t)∈U i)
 (rBot:aH ⟨fun s=>H (fun l=>if l=0 then s else a),H.continuous.comp (ia fun l=>Fin.cases ic (fun _ =>h6) l)⟩ K D U)
 (rTop:aH ⟨fun s=>H (fun l=>if l=0 then s else b),H.continuous.comp (ia fun l=>Fin.cases ic (fun _ =>h6) l)⟩ K D U)
 (μ₀:ag M ({p0}:Set M)ᶜ 4) :
 al (hHr b) (aO rTop (al (hHl b).symm μ₀)) =
  al (hHr a) (aO rBot (al (hHl a).symm μ₀)):=by
 let mk2 (s t:UI):aq 2:=fun l=>if l=0 then s else t
 have I (m:ℕ) (hm:m<=K) :
  let iR:Fin K:=⟨min m (K-1),jz (min_le_right _ _) (sub_lt c jD)⟩
  have d:∀ t∈Icc a b,H (mk2 (ao K m) t)∈U iR:=fun t ht=>by
   apply (hDU iR).2.2 (ao K m) _ t ht
   by_cases hmK:m < K
   . simp only[iR,min_eq_left (Nat.le_sub_one_of_lt hmK)];exact⟨le_rfl,ai K m⟩
   . have L:m=K:=by omega
     simp only[iR,L,min_eq_right (Nat.sub_le K 1)]
     have hle:=ai K (K-1);rw[Nat.sub_add_cancel c] at hle ⊢;exact⟨hle,le_rfl⟩
  aL rTop m hm (al (hHl b).symm μ₀) =
   aT (ac (hDU iR).1)
    (aa (hDU iR).1 (d a ⟨le_rfl,hab⟩))
    (aa (hDU iR).1 (d b ⟨hab,le_rfl⟩))
    (aL rBot m hm (al (hHl a).symm μ₀)):=by
  intro iR d
  induction m with
  | zero =>
   rw[bY,bY];simp only[aS]
   have O:H (mk2 (ao K 0) a)=H (mk2 (ao K 0) b):=by rw[bN,hHl,hHl]
   rw[cu _ _ _ O,aS]
  | succ m ih =>
   have hlt:m < K:=hm
   have n:(⟨min m (K-1),jz (min_le_right _ _) (sub_lt c jD)⟩:Fin K)=⟨m,hlt⟩:=iA (min_eq_left (Nat.le_sub_one_of_lt hlt));rw[bi,bi,ih (le_of_succ_le hm)]
   let iM:Fin K:=⟨min m (K-1),jz (min_le_right _ _) (sub_lt c jD)⟩
   let i0:Fin K:=⟨m,hlt⟩
   have E:aT (ac (rTop.2 i0).1)
    (aa (rTop.2 i0).1 ((rTop.2 i0).2.2 _ ⟨le_rfl,ai K m⟩))
    (aa (rTop.2 i0).1 ((rTop.2 i0).2.2 _ ⟨ai K m,le_rfl⟩))
    (aT (ac (hDU iM).1)
     (aa (hDU iM).1 ((hDU iM).2.2 (ao K m) (by rw[show iM=⟨m,hlt⟩ from n];exact⟨le_rfl,ai K m⟩) a ⟨le_rfl,hab⟩))
     (aa (hDU iM).1 ((hDU iM).2.2 (ao K m) (by rw[show iM=⟨m,hlt⟩ from n];exact⟨le_rfl,ai K m⟩) b ⟨hab,le_rfl⟩))
     (aL rBot m (kf hm) (al (hHl a).symm μ₀))) =
    aT (ac (hDU i0).1)
     (aa (hDU i0).1 ((hDU i0).2.2 (ao K (m+1)) ⟨ai K m,le_rfl⟩ a ⟨le_rfl,hab⟩))
     (aa (hDU i0).1 ((hDU i0).2.2 (ao K (m+1)) ⟨ai K m,le_rfl⟩ b ⟨hab,le_rfl⟩))
     (aT (ac (rBot.2 i0).1)
      (aa (rBot.2 i0).1 ((rBot.2 i0).2.2 _ ⟨le_rfl,ai K m⟩))
      (aa (rBot.2 i0).1 ((rBot.2 i0).2.2 _ ⟨ai K m,le_rfl⟩))
      (aL rBot m (kf hm) (al (hHl a).symm μ₀))):=by
    have q:=aa (hDU iM).1 ((hDU iM).2.2 (ao K m) (by rw[show iM=⟨m,hlt⟩ from n];exact⟨le_rfl,ai K m⟩) a ⟨le_rfl,hab⟩)
    have r:=aa (hDU iM).1 ((hDU iM).2.2 (ao K m) (by rw[show iM=⟨m,hlt⟩ from n];exact⟨le_rfl,ai K m⟩) b ⟨hab,le_rfl⟩)
    have v:=aa (hDU i0).1 ((hDU i0).2.2 (ao K m) ⟨le_rfl,ai K m⟩ a ⟨le_rfl,hab⟩)
    have A:=aa (hDU i0).1 ((hDU i0).2.2 (ao K m) ⟨le_rfl,ai K m⟩ b ⟨hab,le_rfl⟩);rw[cJ (ac (hDU iM).1) (ac (hDU i0).1) (congrArg D n) q r v A];rw[bX,bX]
   rw[E]
   by_cases hm1:m+1 < K
   . have B:iR=⟨m+1,hm1⟩:=iA (min_eq_left (Nat.le_sub_one_of_lt hm1))
     let F:C(UI,M):=⟨fun t=>H (mk2 (ao K (m+1)) t),H.continuous.comp (ia fun l=>Fin.cases h6 (fun _ =>ic) l)⟩
     exact cN (hDU i0).1 (hDU iR).1 (hDU i0).2.1 (hDU iR).2.1
      F hab (fun t ht=>⟨(hDU i0).2.2 (ao K (m+1)) ⟨ai K m,le_rfl⟩ t ht,d t ht⟩) _
   . have B:iR=i0:=iA (by change min (m+1) (K-1)=m;omega)
     exact cJ (ac (hDU i0).1) (ac (hDU iR).1) (ju D B.symm) _ _ _ _ _
 change al _ (al _ (aL rTop K le_rfl _))=al _ (al _ (aL rBot K le_rfl _))
 have hs:=I K le_rfl;dsimp only at hs;rw[hs,aS,aS]
 have P:H (mk2 (ao K K) a)=H (mk2 (ao K K) b):=by rw[a0 c,hHr,hHr]
 rw[cu _ _ _ P,aS]
lemma dY {M:Type} [g5 M] [T2Space M] [g8 E4 M] {γ₀ γ₁:C(UI,M)} (heq:γ₀=γ₁) {N0:ℕ} {D0 U0:Fin N0->Set M} (hc0:aH γ₀ N0 D0 U0) {N1:ℕ} {D1 U1:Fin N1->Set M} (hc1:aH γ₁ N1 D1 U1) (α:ag M ({γ₀ 0}:Set M)ᶜ 4) :
 al (ju (fun f:C(UI,M)=>f 1) heq) (aO hc0 α) =
  aO hc1 (al (ju (fun f:C(UI,M)=>f 0) heq) α):=by
 subst heq;simp only[cm];exact em hc0 hc1 α
lemma f9 {M:Type} [g5 M] [T2Space M] [g8 E4 M] {D D':Set M} (hD':cc D') (hsub:D⊆D') {seg:C(UI,M)} {U:Fin 1->Set M} (c:aH seg 1 (fun _ =>D') U) {p q:M} (h0:seg 0=p) (h1:seg 1=q) (hp:p∈D') (hq:q∈D') (hqD:q∈D) (α:ag M ({p}:Set M)ᶜ 4) :
 al h1 (aO c (al h0.symm α)) =
  J (iy M) (B:=({q}:Set M)ᶜ)
   (by rintro _ ⟨y,hy,rfl⟩ h;exact hy (by change y=q at h;rw[h];exact hqD)) 4
   (J (iy M) (B:=Dᶜ)
    (by rintro _ ⟨y,hy,rfl⟩ h;exact hy (hsub h)) 4
    ((ks _ (cI hD' hp)).symm α)):=by
 rw[ap (A:=D'ᶜ) (B:=Dᶜ) (C:=({q}:Set M)ᶜ)
  (by rintro _ ⟨y,hy,rfl⟩ h;exact hy (hsub h))
  (by rintro _ ⟨y,hy,rfl⟩ h;exact hy (by change y=q at h;rw[h];exact hqD)) 4 _]
 have hp0:seg (ao 1 0)=p:=by rw[bN,h0]
 have hp1:seg (ao 1 1)=q:=by rw[a0 Nat.one_pos,h1]
 change al h1 (al (ju seg (a0 jD))
  (aT (ac (c.2 ⟨0,jD⟩).1)
   (aa (c.2 ⟨0,jD⟩).1 ((c.2 ⟨0,jD⟩).2.2 _ ⟨le_rfl,ai 1 0⟩))
   (aa (c.2 ⟨0,jD⟩).1 ((c.2 ⟨0,jD⟩).2.2 _ ⟨ai 1 0,le_rfl⟩))
   (al (ju seg (bN 1).symm) (al h0.symm α))))=aT hD' hp hq α
 rw[aS,aS];exact (ea (ac (c.2 ⟨0,jD⟩).1) hD' rfl
  (aa (c.2 ⟨0,jD⟩).1 ((c.2 ⟨0,jD⟩).2.2 _ ⟨le_rfl,ai 1 0⟩))
  (aa (c.2 ⟨0,jD⟩).1 ((c.2 ⟨0,jD⟩).2.2 _ ⟨ai 1 0,le_rfl⟩))
  hp hq hp0 hp1 (al _ α)).trans (by simp only[aS,cm])
lemma dZ {M:Type} [g5 M] [T2Space M] [g8 E4 M] (h1:bt M 2) {p0:M} {γ₀ γ₁:C(UI,M)} (h0:γ₀ 0=p0) (h1e:γ₁ 0=p0) (he0:γ₀ 1=γ₁ 1) {N0:ℕ} {D0 U0:Fin N0->Set M} (hc₀:aH γ₀ N0 D0 U0) {N1:ℕ} {D1 U1:Fin N1->Set M} (hc₁:aH γ₁ N1 D1 U1) (μ₀:ag M ({p0}:Set M)ᶜ 4) :
 aO hc₀ (al h0.symm μ₀)=al he0.symm (aO hc₁ (al h1e.symm μ₀)):=by
 let d (p:aq 2):M:=
  if (p 1:ℝ)=0 then γ₀ (p 0)
  else if (p 1:ℝ)=1 then γ₁ (p 0)
  else if (p 0:ℝ)=0 then p0
  else γ₀ 1
 have P:ContinuousOn d (ar 2):=by
  have hc0:ContinuousOn d {p | (p 1:ℝ)=0}:=
   (γ₀.continuous.comp (h7 0)).continuousOn.congr fun p hp=>by change d p=γ₀ (p 0);dsimp only[d];rw[if_pos (show (p 1:ℝ)=0 from hp)]
  have hc1:ContinuousOn d {p | (p 1:ℝ)=1}:=
   (γ₁.continuous.comp (h7 0)).continuousOn.congr fun p hp=>by
    change d p=γ₁ (p 0);dsimp only[d]
    rw[if_neg (by linarith [show (p 1:ℝ)=1 from hp]),if_pos (show (p 1:ℝ)=1 from hp)]
  have hc2:ContinuousOn d {p | (p 0:ℝ)=0}:=
   (h6 (y:=p0)).continuousOn.congr fun p hp=>by
    have hp0:(p 0:ℝ)=0:=hp;change d p=p0;dsimp only[d];split_ifs with ha hb
    . rw[show p 0=0 from Subtype.ext hp0,h0]
    . rw[show p 0=0 from Subtype.ext hp0,h1e]
    . rfl
  have R:ContinuousOn d {p | (p 0:ℝ)=1}:=
   (h6 (y:=γ₀ 1)).continuousOn.congr fun p hp=>by
    have hp1:(p 0:ℝ)=1:=hp;change d p=γ₀ 1;dsimp only[d];split_ifs with ha hb hc'
    . rw[show p 0=1 from Subtype.ext hp1]
    . rw[show p 0=1 from Subtype.ext hp1,he0]
    . exact absurd hp1 (by linarith)
    . rfl
  have F:({p:aq 2 | (p 1:ℝ)=0}∪{p | (p 1:ℝ)=1})∪({p | (p 0:ℝ)=0}∪{p | (p 0:ℝ)=1})=ar 2:=by ext p;simp only[ar,mem_union,mem_ofPred_eq,Fin.exists_fin_two];tauto
  rw[<- F]
  have hcl (i:Fin 2) (v:ℝ):IsClosed {p:aq 2 | (p i:ℝ)=v}:=iT (hZ.comp (h7 i)) h6
  exact (hc0.union_of_isClosed hc1 (hcl 1 0) (hcl 1 1)).union_of_isClosed
   (hc2.union_of_isClosed R (hcl 0 0) (hcl 0 1))
   ((hcl 1 0).union (hcl 1 1)) ((hcl 0 0).union (hcl 0 1))
 obtain⟨H,hH⟩:=h1 ⟨fun p=>d p.val,P.comp_continuous hZ fun p=>p.property⟩
 let mk2 (s t:UI):aq 2:=fun i=>if i=0 then s else t
 have hH0 (s:UI):H (mk2 s 0)=γ₀ s:=by simpa[mk2,d] using hH ⟨mk2 s 0,1,jH rfl⟩
 have hH1 (s:UI):H (mk2 s 1)=γ₁ s:=by simpa[mk2,d] using hH ⟨mk2 s 1,1,jI rfl⟩
 have hHl (t:UI):H (mk2 0 t)=p0:=by
  have :=hH ⟨mk2 0 t,0,jH rfl⟩;dsimp[d,mk2] at this;split_ifs at this with h1t h2t h3t
  . simpa[h0] using this
  . simpa[h1e] using this
  . exact this
  . exact absurd rfl h3t
 have hHr (t:UI):H (mk2 1 t)=γ₀ 1:=by
  have :=hH ⟨mk2 1 t,0,jI rfl⟩;dsimp[d,mk2] at this;split_ifs at this with h1t h2t h3t
  . exact this
  . simpa[he0] using this
  . exfalso;simp at h3t
  . exact this
 have D (p:aq 2):=bF iQ (iJ (H p))
 choose D2 U2 hD2U2 hU2o hpU2 _ using D
 obtain⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric iX
  (fun p:aq 2=>(hU2o p).preimage H.continuous)
  (fun p _ =>iK.mpr ⟨p,hpU2 p⟩)
 let K:=Nat.ceil (1 / δ)+1
 have c:0 < K:=succ_pos _
 have hK_inv:(1:ℝ)/(K:ℝ) < δ:=by
  have:1 / δ < (K:ℝ):=by dsimp[K];push_cast;linarith [Nat.le_ceil (1 / δ)]
  have T:(0:ℝ) < K:=by positivity
  rwa[div_lt_iff₀ T,<- div_lt_iff₀' hδ]
 have hsq (i j:Fin K):∃ p:aq 2,∀ s∈Icc (ao K i.val) (ao K (i.val+1)),
  ∀ t∈Icc (ao K j.val) (ao K (j.val+1)),H (mk2 s t)∈U2 p:=by
  obtain⟨p,hp⟩:=hleb (mk2 (ao K i.val) (ao K j.val)) (iJ _)
  refine⟨p,fun s hs t ht=>hp ?_⟩
  rw[mem_ball,dist_pi_lt_iff hδ];intro l;fin_cases l
  . rw[Subtype.dist_eq,dist_eq,abs_lt]
    have h1v:=a3 (jw i.isLt)
    have h2v:=a3 (kB i.isLt)
    have hlo:(i.val:ℝ)/K<=(s:ℝ):=by rw[<- h1v];exact hs.1
    have hhi:(s:ℝ)<=((i.val+1:ℕ):ℝ)/K:=by rw[<- h2v];exact hs.2
    push_cast at hhi;rw[add_div] at hhi;change -δ < (s:ℝ)-(ao K i.val:ℝ)∧(s:ℝ)-(ao K i.val:ℝ) < δ
    rw[h1v];exact⟨by linarith,by linarith⟩
  . rw[Subtype.dist_eq,dist_eq,abs_lt]
    have h1v:=a3 (jw j.isLt)
    have h2v:=a3 (kB j.isLt)
    have hlo:(j.val:ℝ)/K<=(t:ℝ):=by rw[<- h1v];exact ht.1
    have hhi:(t:ℝ)<=((j.val+1:ℕ):ℝ)/K:=by rw[<- h2v];exact ht.2
    push_cast at hhi;rw[add_div] at hhi;change -δ < (t:ℝ)-(ao K j.val:ℝ)∧(t:ℝ)-(ao K j.val:ℝ) < δ
    rw[h1v];exact⟨by linarith,by linarith⟩
 choose idx hidx using hsq
 let q (t:UI):C(UI,M):=⟨fun s=>H (mk2 s t),H.continuous.comp (ia fun l=>Fin.cases ic (fun _ =>h6) l)⟩
 let rBot (j:Fin K):aH (q (ao K j.val)) K (fun i=>D2 (idx i j)) (fun i=>U2 (idx i j)):=⟨c,fun i=>⟨hD2U2 (idx i j),hU2o (idx i j),fun s hs=>hidx i j s hs _ ⟨le_rfl,ai K j.val⟩⟩⟩
 let rTop (j:Fin K):aH (q (ao K (j.val+1))) K (fun i=>D2 (idx i j)) (fun i=>U2 (idx i j)):=⟨c,fun i=>⟨hD2U2 (idx i j),hU2o (idx i j),fun s hs=>hidx i j s hs _ ⟨ai K j.val,le_rfl⟩⟩⟩
 have n (j:Fin K):=
  fa c (ai K j.val) hHl hHr
   (fun i=>⟨hD2U2 (idx i j),hU2o (idx i j),hidx i j⟩) (rBot j) (rTop j) μ₀
 have A:q (ao K 0)=γ₀:=it fun s=>by change H (mk2 s (ao K 0))=γ₀ s;rw[bN];exact hH0 s
 have B:q (ao K K)=γ₁:=it fun s=>by change H (mk2 s (ao K K))=γ₁ s;rw[a0 c];exact hH1 s
 have r (j:ℕ) (hj:j < K) :
  al (hHr (ao K (j+1))) (aO (rTop ⟨j,hj⟩) (al (hHl (ao K (j+1))).symm μ₀)) =
   al (hHr (ao K 0)) (aO (rBot ⟨0,c⟩) (al (hHl (ao K 0)).symm μ₀)):=by
  induction j with
  | zero=>exact n ⟨0,c⟩
  | succ j ih =>
   rw[n ⟨j+1,hj⟩,em (rBot ⟨j+1,hj⟩) (rTop ⟨j,by omega⟩)]
   exact ih (by omega)
 let jL:Fin K:=⟨K-1,sub_lt c jD⟩
 have E:jL.val+1=K:=jF c
 have I:=r jL.val jL.isLt
 have h1_eq':q (ao K (jL.val+1))=γ₁:=by rw[E];exact B
 have L:al (hHr (ao K 0)) (aO (rBot ⟨0,c⟩) (al (hHl (ao K 0)).symm μ₀)) =
  aO hc₀ (al h0.symm μ₀):=by
  have he:=dY A (rBot ⟨0,c⟩) hc₀ (al (hHl (ao K 0)).symm μ₀);rw[aS] at he;exact he
 have O:al (hHr (ao K (jL.val+1))) (aO (rTop jL) (al (hHl (ao K (jL.val+1))).symm μ₀)) =
  al he0.symm (aO hc₁ (al h1e.symm μ₀)):=by
  have :=dY h1_eq' (rTop jL) hc₁ (al (hHl (ao K (jL.val+1))).symm μ₀);rw[aS] at this
  have :=ju (al he0.symm) this
  simpa only [aS,cm] using this
 rw[<- L,<- O];exact I.symm
lemma eO {M:Type} [g5 M] [T2Space M] [g8 E4 M] (h1:bt M 2) {p0 pc px:M} {D':Set M} {U':Set M} (hD':bl D' U') (X:IsOpen U') {γc γx seg:C(UI,M)} (hγc0:γc 0=p0) (hγc1:γc 1=pc) (hγx0:γx 0=p0) (hγx1:γx 1=px) (q:seg 0=pc) (r:seg 1=px) (s:∀ t:UI,seg t∈U') {Nc Nx:ℕ} {Dc Uc:Fin Nc->Set M} {Dx Ux:Fin Nx->Set M} (n:aH γc Nc Dc Uc) (K:aH γx Nx Dx Ux) (d:aH seg 1 (fun _ =>D') (fun _ =>U')) (μ₀:ag M ({p0}:Set M)ᶜ 4) :
 al hγx1 (aO K (al hγx0.symm μ₀)) =
  al r (aO d (al q.symm (al hγc1 (aO n (al hγc0.symm μ₀))))):=by
 let Dcat (i:Fin (Nc+1)):Set M:=if h:i.val < Nc then Dc ⟨i.val,h⟩ else D'
 let Ucat (i:Fin (Nc+1)):Set M:=if h:i.val < Nc then Uc ⟨i.val,h⟩ else U'
 have hNp:(0:ℝ) < Nc:=by exact_mod_cast n.1
 have aU:(0:ℝ) < Nc+1:=by positivity
 let γcat':C(UI,M):=
  ⟨fun t=>if (t:ℝ)<=(Nc:ℝ)/(Nc+1:ℝ) then γc (ae ((Nc+1:ℝ)/(Nc:ℝ)*(t:ℝ)))
   else seg (ae ((Nc+1:ℝ)*(t:ℝ)-(Nc:ℝ))),
   ig (γc.continuous.comp (ad.comp (h6.mul hZ)))
    (seg.continuous.comp (ad.comp ((h6.mul hZ).sub h6)))
    hZ h6
    fun t ht=>by
     have ht':(t:ℝ)=(Nc:ℝ)/(Nc+1:ℝ):=ht
     have h1c:ae ((Nc+1:ℝ)/(Nc:ℝ)*(t:ℝ))=1:=
      a8 (by rw[ht',show (Nc+1:ℝ)/Nc*(Nc/(Nc+1:ℝ))=1 by field_simp])
     have h0c:ae ((Nc+1:ℝ)*(t:ℝ)-(Nc:ℝ))=0:=
      aX (by rw[ht',show (Nc+1:ℝ)*(Nc/(Nc+1:ℝ))-Nc=0 by field_simp;ring])
     rw[h1c,h0c,hγc1,q]⟩
 have v:aH γcat' (Nc+1) Dcat Ucat:=by
  refine⟨succ_pos _,fun i=>?_⟩
  by_cases hi:i.val < Nc
  . refine⟨by simpa[Dcat,Ucat,hi] using (n.2 ⟨i.val,hi⟩).1,
     by simpa[Ucat,hi] using (n.2 ⟨i.val,hi⟩).2.1,fun t ht=>?_⟩
    have h1t:(t:ℝ)<=((i.val+1:ℕ):ℝ)/((Nc+1:ℕ):ℝ):=by rw[<- a3 (succ_le_of_lt i.isLt)];exact ht.2
    have h0t:(i.val:ℝ)/((Nc+1:ℕ):ℝ)<=(t:ℝ):=by rw[<- a3 (le_of_lt i.isLt)];exact ht.1
    have L:(t:ℝ)<=(Nc:ℝ)/(Nc+1:ℝ):=by
     calc (t:ℝ)<=((i.val+1:ℕ):ℝ)/((Nc+1:ℕ):ℝ):=h1t
       _ <=(Nc:ℝ)/(Nc+1:ℝ):=by push_cast;gcongr;exact_mod_cast hi
    have hnn:0<=(Nc+1:ℝ)/Nc*(t:ℝ):=jg (by positivity) t.2.1
    have H:(Nc+1:ℝ)/Nc*(t:ℝ)<=1:=by
     calc (Nc+1:ℝ)/Nc*(t:ℝ)<=(Nc+1:ℝ)/Nc*(Nc/(Nc+1:ℝ)):=by gcongr
       _ =1:=by field_simp
    simp only[Ucat,dif_pos hi,γcat',coe_mk,if_pos L];apply (n.2 ⟨i.val,hi⟩).2.2;refine⟨?_,?_⟩
    . change (ao Nc i.val:ℝ)<=(ae ((Nc+1:ℝ)/(Nc:ℝ)*(t:ℝ)):ℝ);rw[a3 (le_of_lt hi),i3 hnn H]
      calc (i.val:ℝ)/Nc=(Nc+1:ℝ)/Nc*((i.val:ℝ)/((Nc+1:ℕ):ℝ)):=by push_cast;field_simp
        _ <=(Nc+1:ℝ)/Nc*(t:ℝ):=by gcongr
    . change (ae ((Nc+1:ℝ)/(Nc:ℝ)*(t:ℝ)):ℝ)<=(ao Nc (i.val+1):ℝ);rw[a3 (succ_le_of_lt hi),i3 hnn H]
      calc (Nc+1:ℝ)/Nc*(t:ℝ)<=(Nc+1:ℝ)/Nc*(((i.val+1:ℕ):ℝ)/((Nc+1:ℕ):ℝ)):=by gcongr
        _ =((i.val+1:ℕ):ℝ)/Nc:=by push_cast;field_simp
  . have O:i.val=Nc:=by omega
    refine⟨by simpa[Dcat,Ucat,hi] using hD',
     by simpa[Ucat,hi] using X,fun t ht=>?_⟩
    have hlo:(Nc:ℝ)/(Nc+1:ℝ)<=(t:ℝ):=by
     have :=ht.1;change (ao (Nc+1) i.val:ℝ)<=(t:ℝ) at this;rw[O,a3 (Nat.le_succ Nc)] at this;simpa[cast_add,cast_one] using this
    simp only[Ucat,dif_neg hi,γcat',coe_mk];split_ifs with hle
    . have Y:(t:ℝ)=(Nc:ℝ)/(Nc+1:ℝ):=iF hle hlo
      have h1c:ae ((Nc+1:ℝ)/(Nc:ℝ)*(t:ℝ))=1:=
       a8 (by rw[Y,show (Nc+1:ℝ)/Nc*(Nc/(Nc+1:ℝ))=1 by field_simp])
      rw[h1c,hγc1,<- q];exact s 0
    . exact s _
 have D:γcat' 0=p0:=by
  have P:(0:ℝ)<=(Nc:ℝ)/(Nc+1:ℝ):=by positivity
  change (if (0:ℝ)<=(Nc:ℝ)/(Nc+1:ℝ) then γc (ae ((Nc+1:ℝ)/(Nc:ℝ)*0)) else _)=p0
  rw[if_pos P,mul_zero,show ae 0=0 from aX le_rfl,hγc0]
 have E:γcat' 1=px:=by
  have hlt:¬((1:ℝ)<=(Nc:ℝ)/(Nc+1:ℝ)):=by rw[not_le,div_lt_one aU];linarith
  have h1c:ae ((Nc+1:ℝ)*1-(Nc:ℝ))=1:=
   a8 (by linarith)
  change (if (1:ℝ)<=(Nc:ℝ)/(Nc+1:ℝ) then _ else seg (ae ((Nc+1:ℝ)*1-(Nc:ℝ))))=px
  rw[if_neg hlt,h1c,r]
 have he:=dZ h1 hγx0 D (by rw[hγx1,E]) K v μ₀
 have l (m:ℕ) (hm:m<=Nc):γc (ao Nc m)=γcat' (ao (Nc+1) m):=by
  have R:(m:ℝ)/((Nc+1:ℕ):ℝ)<=(Nc:ℝ)/(Nc+1:ℝ):=by
   rw[cast_add,cast_one]
   exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (jw aU)
  change γc (ao Nc m)=if ((ao (Nc+1) m:UI):ℝ)<=(Nc:ℝ)/(Nc+1:ℝ) then _ else _
  rw[a3 (show m<=Nc+1 by omega),if_pos R]
  congr 1;exact ip (by
   have Z:(Nc+1:ℝ)/Nc*((m:ℝ)/((Nc+1:ℕ):ℝ))=(m:ℝ)/Nc:=by push_cast;field_simp
   rw[Z,i3 (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hm) (le_of_lt hNp)),a3 hm])
 have A (m:ℕ) (hm:m<=Nc) :
  aL v m (by omega) (al D.symm μ₀) =
   al (l m hm) (aL n m hm (al hγc0.symm μ₀)):=by
  induction m with
  | zero =>
   rw[bY,bY];simp only[aS]
  | succ m ih =>
   rw[bi,bi,ih (le_of_succ_le hm)]
   have F:Dcat ⟨m,by omega⟩=Dc ⟨m,hm⟩:=by simp[Dcat,show m < Nc by omega]
   exact (ea (ac (n.2 ⟨m,hm⟩).1) (ac (v.2 ⟨m,by omega⟩).1) F.symm
    _ _ _ _ (l m (kf hm)) (l (m+1) hm) _).symm
 have B:aO v (al D.symm μ₀) =
  al E.symm (al r (aO d (al q.symm (al hγc1 (aO n (al hγc0.symm μ₀)))))):=by
  have F:Dcat ⟨Nc,kg Nc⟩=D':=by simp[Dcat]
  have T:γcat' (ao (Nc+1) Nc)=seg (ao 1 0):=by rw[<- l Nc le_rfl,a0 n.1,hγc1,bN,q]
  have I:γcat' (ao (Nc+1) (Nc+1))=seg (ao 1 1):=by rw[a0 (succ_pos _),E,a0 Nat.one_pos,r]
  change al (ju γcat' (a0 (succ_pos Nc))) (aL v (Nc+1) le_rfl (al D.symm μ₀)) =
   al E.symm (al r (al (ju seg (a0 jD)) (aL d 1 le_rfl _)))
  rw[bi,bi,bY,A Nc le_rfl];simp only[aS]
  have hL:=ea (ac (v.2 ⟨Nc,kg Nc⟩).1) (ac hD') F
   (aa (v.2 ⟨Nc,kg Nc⟩).1 ((v.2 ⟨Nc,kg Nc⟩).2.2 _ ⟨le_rfl,ai (Nc+1) Nc⟩))
   (aa (v.2 ⟨Nc,kg Nc⟩).1 ((v.2 ⟨Nc,kg Nc⟩).2.2 _ ⟨ai (Nc+1) Nc,le_rfl⟩))
   (aa (d.2 ⟨0,jD⟩).1 ((d.2 ⟨0,jD⟩).2.2 _ ⟨le_rfl,ai 1 0⟩))
   (aa (d.2 ⟨0,jD⟩).1 ((d.2 ⟨0,jD⟩).2.2 _ ⟨ai 1 0,le_rfl⟩))
   T I (al (l Nc le_rfl) (aL n Nc le_rfl (al hγc0.symm μ₀)))
  have hL':=ju (al (by rw[<- I,a0 (succ_pos Nc)]:seg (ao 1 1)=γcat' 1)) hL
  simp only[aO,LinearEquiv.trans_apply,aS] at hL' ⊢;exact hL'
 rw[B,aS] at he
 have he':=ju (al hγx1) he;simp only[aS] at he' ⊢;exact he'
theorem d0 {M:Type} [g5 M] [T2Space M] [g8 E4 M] [ConnectedSpace M] (h1:bt M 2) (p0:M) :
 ∃ μ:∀ x:M,ag M ({x}:Set M)ᶜ 4,
  (∀ x,ct x (μ x)) ∧
  (∀(ch:g7 M E4) (c:E4) (r:ℝ),
   0<=r->closedBall c r⊆ch.target ->
   ∃ μB:ag M (ch.symm '' closedBall c r)ᶜ 4,
    ∀ x (hx:x∈closedBall c r),
     J (ContinuousMap.id M) (by rintro _ ⟨y,hy,rfl⟩ h;exact hy (by change y=ch.symm x at h;rw[h];exact⟨x,hx,rfl⟩)) 4 μB =
      μ (ch.symm x)):=by
 have H {z:M} {W:Set M} (hW:IsOpen W) (hz:z∈W):=bF hW hz
 have htr_eq_on {D1 U1 D2 U2:Set M} (h1:bl D1 U1) (h2:bl D2 U2)
  (hU1:IsOpen U1) (hU2:IsOpen U2) (γ:C(UI,M)) {a b:UI} (hab:a<=b)
  (L:∀ t∈Icc a b,γ t∈U1∩U2) (α:ag M ({γ a}:Set M)ᶜ 4):=
  cN h1 h2 hU1 hU2 γ hab L α
 have d (γ:C(UI,M)):=fr γ
 have hpathTrans_eq {γ:C(UI,M)} {N1:ℕ} {D1 U1:Fin N1->Set M} (hc1:aH γ N1 D1 U1)
  {N2:ℕ} {D2 U2:Fin N2->Set M} (hc2:aH γ N2 D2 U2)
  (α:ag M ({γ 0}:Set M)ᶜ 4):aO hc1 α=aO hc2 α:=
  em hc1 hc2 α
 have hpathTrans_homotopy {γ₀ γ₁:C(UI,M)} (h0:γ₀ 0=p0) (h1e:γ₁ 0=p0)
  (he0:γ₀ 1=γ₁ 1)
  {N0:ℕ} {D0 U0:Fin N0->Set M} (hc0:aH γ₀ N0 D0 U0)
  {N1:ℕ} {D1 U1:Fin N1->Set M} (hc1:aH γ₁ N1 D1 U1)
  (μ₀:ag M ({p0}:Set M)ᶜ 4) :
  aO hc0 (al h0.symm μ₀)=al he0.symm (aO hc1 (al h1e.symm μ₀)):=
  dZ h1 h0 h1e he0 hc0 hc1 μ₀
 obtain⟨μ₀,hμ₀⟩:=fy p0
 have n (x:M):∃ γ:C(UI,M),γ 0=p0∧γ 1=x:=by
  have:LocallyPathConnectedSpace M:=by
   refine⟨fun y=>?_⟩
   rw[Filter.hasBasis_iff];intro s;constructor
   . intro hs;obtain⟨W,hWs,hWo,hyW⟩:=mem_nhds_iff.mp hs
     obtain⟨D,U,hDU,hUo,hyU,hDW⟩:=H hWo hyW
     refine⟨U,⟨hUo.mem_nhds hyU,?_⟩,(aa hDU).trans (hDW.trans hWs)⟩
     obtain⟨ch',c,r,hr,hsub,rfl,rfl⟩:=hDU;exact ((isPathConnected_ball hr).image' (ch'.continuousOn_symm.mono (ij.trans hsub)))
   . rintro⟨t,⟨ht,_⟩,hts⟩;exact kl ht hts
  have:PathConnectedSpace M:=pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain⟨p⟩:=PathConnectedSpace.joined p0 x;exact⟨p.toContinuousMap,p.source,p.target⟩
 choose γx hγx0 hγx1 using n
 let μ (x:M):ag M ({x}:Set M)ᶜ 4:=
  let h:=d (γx x)
  al (hγx1 x) (aO h.choose_spec.choose_spec.choose_spec (al (hγx0 x).symm μ₀))
 refine⟨μ,fun x=>?_,fun ch c r hr hsub=>?_⟩
 . exact d7 _ (d7 _ (fZ _ _ le_rfl (d7 _ hμ₀)))
 . obtain⟨δ,hδ,hδsub⟩:∃ δ:ℝ,0 < δ∧closedBall c (r+δ)⊆ch.target:=by
    obtain⟨δ,hδ,hsub'⟩:=(iW c r).exists_thickening_subset_open ch.open_target hsub
    refine⟨δ / 2,by linarith,fun x hx=>hsub' (Metric.mem_thickening_iff.mpr ?_)⟩
    by_cases h0:dist x c<=r
    . exact⟨x,mem_closedBall.mpr h0,by simp;linarith⟩
    . let y:=c+(r/dist x c)•(x-c)
      have K:0 < dist x c:=jz hr (not_le.mp h0)
      refine⟨y,mem_closedBall.mpr (by
       rw[dist_eq_norm,add_sub_cancel_left,norm_smul,norm_of_nonneg (by positivity),<- dist_eq_norm,div_mul_cancel₀ _ (jt K)]),?_⟩
      rw[dist_eq_norm,show x-y=(1-r/dist x c)•(x-c) by dsimp[y];module,
       iE,kr (by have :=(div_le_one K).mpr (le_of_not_ge h0);linarith),
       <- dist_eq_norm,show (1-r/dist x c)*dist x c=dist x c-r by field_simp[ne_of_gt K]]
      linarith [mem_closedBall.mp hx]
   let D':=ch.symm '' closedBall c (r+δ)
   have hD':cc D':=⟨ch,c,r+δ,by linarith,hδsub,rfl⟩
   let D:=ch.symm '' closedBall c r
   have I:ch.symm c∈D':=⟨c,iO (by linarith),rfl⟩
   let μB':=(ks _ (cI hD' I)).symm (μ (ch.symm c))
   let μB:ag M Dᶜ 4:=J (iy M) (by rintro _ ⟨y,hy,rfl⟩ h;exact hy (image_mono (closedBall_subset_closedBall (by linarith)) h)) 4 μB'
   refine⟨μB,fun x hx=>?_⟩
   let seg:C(UI,M):=⟨fun t=>ch.symm ((1-(t:ℝ))•c+(t:ℝ)•x),
    (ch.continuousOn_symm.mono hδsub).comp_continuous
     (((h6.sub hZ).smul h6).add (hZ.smul h6))
     fun t=>(iY c (r+δ)) (iO (by linarith)) (closedBall_subset_closedBall (by linarith) hx)
      (i6.mpr t.2.2) t.2.1 (by ring)⟩
   have q (t:UI):seg t∈ch.symm '' ball c (r+δ):=
    ⟨_,(convex_ball c (r+δ)) (iN (by linarith)) (ik (by linarith) hx)
     (i6.mpr t.2.2) t.2.1 (by ring),rfl⟩
   have l:aH seg 1 (fun _ =>D') (fun _ =>ch.symm '' ball c (r+δ)):=
    ⟨jD,fun _ =>⟨⟨ch,c,r+δ,by linarith,hδsub,rfl,rfl⟩,
     ch.isOpen_image_symm_of_subset_target iP (ij.trans hδsub),
     fun t _ =>q t⟩⟩
   have v:seg 0=ch.symm c:=by simp[seg]
   have A:seg 1=ch.symm x:=by simp[seg]
   have E:al A (aO l (al v.symm (μ (ch.symm c)))) =
    J (ContinuousMap.id M) (B:=({ch.symm x}:Set M)ᶜ) (by rintro _ ⟨y,hy,rfl⟩ h;exact hy (by change y=ch.symm x at h;rw[h];exact⟨x,hx,rfl⟩)) 4 μB:=
    f9 hD' (image_mono (closedBall_subset_closedBall (by linarith))) l v A I
     ⟨x,closedBall_subset_closedBall (by linarith) hx,rfl⟩ ⟨x,hx,rfl⟩ (μ (ch.symm c))
   have F:μ (ch.symm x)=al A (aO l (al v.symm (μ (ch.symm c)))):=
    eO h1
     ⟨ch,c,r+δ,by linarith,hδsub,rfl,rfl⟩
     (ch.isOpen_image_symm_of_subset_target iP (ij.trans hδsub))
     (hγx0 (ch.symm c)) (hγx1 (ch.symm c)) (hγx0 (ch.symm x)) (hγx1 (ch.symm x))
     v A q
     (d (γx (ch.symm c))).choose_spec.choose_spec.choose_spec
     (d (γx (ch.symm x))).choose_spec.choose_spec.choose_spec
     l μ₀
   exact E.symm.trans F.symm
theorem eb {M:Type} [g5 M] [T2Space M] [SecondCountableTopology M] [g8 E4 M] [ConnectedSpace M] [CompactSpace M] (h1:bt M 2) (p0:M) :
 ∃ α:ag M ∅ 4,ct p0 (J (ContinuousMap.id M) (by simp) 4 α):=by
 obtain⟨μ,hgen,hball⟩:=d0 h1 p0
 classical
 let P (A:Set M):Prop:=
  (∀ k:ℕ,4 < k->Subsingleton (ag M Aᶜ k)) ∧
  (∀ α:ag M Aᶜ 4,
   (∀ x (hx:x∈A),J (ContinuousMap.id M) (B:=({x}:Set M)ᶜ) (by rintro _ ⟨y,hy,rfl⟩ h;exact hy (by change y=x at h;rwa[h])) 4 α=0)->α=0) ∧
  (∃ αA:ag M Aᶜ 4,∀ x (hx:x∈A),
   J (ContinuousMap.id M) (B:=({x}:Set M)ᶜ) (by rintro _ ⟨y,hy,rfl⟩ h;exact hy (by change y=x at h;rwa[h])) 4 αA=μ x)
 have gs {A1 A2:Set M} (hcl₁:IsClosed A1) (hcl₂:IsClosed A2)
  (h₁:P A1) (h₂:P A2) (h₁₂:P (A1∩A2)):P (A1∪A2):=by
  have hU:IsOpen A1ᶜ:=hcl₁.isOpen_compl
  have hV:IsOpen A2ᶜ:=hcl₂.isOpen_compl
  have gy:(A1∪A2)ᶜ=A1ᶜ∩A2ᶜ:=compl_union A1 A2
  have Z:(A1∩A2)ᶜ=A1ᶜ∪A2ᶜ:=compl_inter A1 A2;refine⟨?_,?_,?_⟩
  . intro k hk
    have gl:Subsingleton (ag M (A1ᶜ∩A2ᶜ) k):=
     subsingleton_iff_forall_eq 0 |>.mpr fun α =>
      cQ hU hV k (by rw[<- Z];exact h₁₂.1 (k+1) (by omega))
       α ((h₁.1 k hk).elim _ 0) ((h₂.1 k hk).elim _ 0)
    exact gy▸gl
  . intro α hα
    have hα₁:J (iy M) (B:=A1ᶜ) (by rintro _ ⟨y,hy,rfl⟩ h;exact hy (jH h)) 4 α=0:=
     h₁.2.1 _ fun x hx=>(ap (A:=(A1∪A2)ᶜ) (B:=A1ᶜ) (C:=({x}:Set M)ᶜ) _ _ 4 α).trans (hα x (jH hx))
    have hα₂:J (iy M) (B:=A2ᶜ) (by rintro _ ⟨y,hy,rfl⟩ h;exact hy (jI h)) 4 α=0:=
     h₂.2.1 _ fun x hx=>(ap (A:=(A1∪A2)ᶜ) (B:=A2ᶜ) (C:=({x}:Set M)ᶜ) _ _ 4 α).trans (hα x (jI hx))
    have dX:∀(β:ag M (A1ᶜ∩A2ᶜ) 4),
     J (ContinuousMap.id M) (B:=A1ᶜ) (by rintro _ ⟨y,hy,rfl⟩;exact hy.1) 4 β=0 ->
     J (ContinuousMap.id M) (B:=A2ᶜ) (by rintro _ ⟨y,hy,rfl⟩;exact hy.2) 4 β=0->β=0:=
     cQ hU hV 4 (by rw[<- Z];exact h₁₂.1 5 (by omega))
    have h0:=dX (J (ContinuousMap.id M) (B:=A1ᶜ∩A2ᶜ) (by rintro _ ⟨y,hy,rfl⟩;exact⟨fun h=>hy (jH h),fun h=>hy (jI h)⟩) 4 α)
     ((ap (A:=(A1∪A2)ᶜ) (B:=A1ᶜ∩A2ᶜ) (C:=A1ᶜ) _ _ 4 α).trans hα₁)
     ((ap (A:=(A1∪A2)ᶜ) (B:=A1ᶜ∩A2ᶜ) (C:=A2ᶜ) _ _ 4 α).trans hα₂)
    have h1':=ju (J (ContinuousMap.id M) (B:=(A1∪A2)ᶜ) (by rintro _ ⟨y,hy,rfl⟩;exact fun h=>h.elim hy.1 hy.2) 4) h0
    exact (d6 _ 4 α).symm.trans ((ap (A:=(A1∪A2)ᶜ) (B:=A1ᶜ∩A2ᶜ) (C:=(A1∪A2)ᶜ) _ _ 4 α).symm.trans (h1'.trans (map_zero _)))
  . obtain⟨α₁,hα₁⟩:=h₁.2.2;obtain⟨α₂,hα₂⟩:=h₂.2.2
    have gD:J (ContinuousMap.id M) (B:=A1ᶜ∪A2ᶜ) (by rintro _ ⟨y,hy,rfl⟩;exact jH hy) 4 α₁ =
     J (ContinuousMap.id M) (B:=A1ᶜ∪A2ᶜ) (by rintro _ ⟨y,hy,rfl⟩;exact jI hy) 4 α₂:=by
     have h0:J (ContinuousMap.id M) (B:=(A1∩A2)ᶜ) (by rintro _ ⟨y,hy,rfl⟩;exact Z▸hy) 4
      (J (ContinuousMap.id M) (B:=A1ᶜ∪A2ᶜ) (by rintro _ ⟨y,hy,rfl⟩;exact jH hy) 4 α₁ -
       J (ContinuousMap.id M) (B:=A1ᶜ∪A2ᶜ) (by rintro _ ⟨y,hy,rfl⟩;exact jI hy) 4 α₂)=0:=by
      refine h₁₂.2.1 _ fun x hx=>?_;rw[map_sub,map_sub]
      have b1:(ContinuousMap.id M) '' (A1ᶜ∪A2ᶜ)⊆(A1∩A2)ᶜ:=by rintro _ ⟨y,hy,rfl⟩;exact Z▸hy
      have b2:(ContinuousMap.id M) '' (A1∩A2)ᶜ⊆({x}:Set M)ᶜ:=by rintro _ ⟨y,hy,rfl⟩ h;exact hy (by change y=x at h;rw[h];exact hx)
      have gu:(ContinuousMap.id M) '' A1ᶜ⊆A1ᶜ∪A2ᶜ:=by rintro _ ⟨y,hy,rfl⟩;exact jH hy
      have gx:(ContinuousMap.id M) '' A2ᶜ⊆A1ᶜ∪A2ᶜ:=by rintro _ ⟨y,hy,rfl⟩;exact jI hy
      have e1:=(ap (A:=A1ᶜ∪A2ᶜ) (B:=(A1∩A2)ᶜ) (C:=({x}:Set M)ᶜ) b1 b2 4 (J (ContinuousMap.id M) (B:=A1ᶜ∪A2ᶜ) gu 4 α₁)).trans
       ((ap (A:=A1ᶜ) (B:=A1ᶜ∪A2ᶜ) (C:=({x}:Set M)ᶜ) gu (by rintro _ ⟨y,hy,rfl⟩;exact b2 ⟨y,b1 ⟨y,hy,rfl⟩,rfl⟩) 4 α₁).trans (hα₁ x hx.1))
      have e2:=(ap (A:=A1ᶜ∪A2ᶜ) (B:=(A1∩A2)ᶜ) (C:=({x}:Set M)ᶜ) b1 b2 4 (J (ContinuousMap.id M) (B:=A1ᶜ∪A2ᶜ) gx 4 α₂)).trans
       ((ap (A:=A2ᶜ) (B:=A1ᶜ∪A2ᶜ) (C:=({x}:Set M)ᶜ) gx (by rintro _ ⟨y,hy,rfl⟩;exact b2 ⟨y,b1 ⟨y,hy,rfl⟩,rfl⟩) 4 α₂).trans (hα₂ x hx.2))
      exact sub_eq_zero.mpr (e1.trans e2.symm)
     have h1':=ju (J (ContinuousMap.id M) (B:=A1ᶜ∪A2ᶜ) (by rintro _ ⟨y,hy,rfl⟩;exact Z.symm▸hy) 4) h0
     have h2':=(d6 _ 4 _).symm.trans ((ap (A:=A1ᶜ∪A2ᶜ) (B:=(A1∩A2)ᶜ) (C:=A1ᶜ∪A2ᶜ) _ _ 4 _).symm.trans (h1'.trans (map_zero _)));exact i7.mp h2'
    obtain⟨γ,hγ₁,hγ₂⟩:=f4 hU hV 4 α₁ α₂ gD
    refine⟨J (ContinuousMap.id M) (B:=(A1∪A2)ᶜ) (by rintro _ ⟨y,hy,rfl⟩;exact fun h=>h.elim hy.1 hy.2) 4 γ,fun x hx=>?_⟩
    rcases hx with hx₁ | hx₂
    . exact (ap (A:=A1ᶜ∩A2ᶜ) (B:=(A1∪A2)ᶜ) (C:=({x}:Set M)ᶜ) _ _ 4 γ).trans
       ((ap (A:=A1ᶜ∩A2ᶜ) (B:=A1ᶜ) (C:=({x}:Set M)ᶜ) _ _ 4 γ).symm.trans
        ((ju _ hγ₁).trans (hα₁ x hx₁)))
    . exact (ap (A:=A1ᶜ∩A2ᶜ) (B:=(A1∪A2)ᶜ) (C:=({x}:Set M)ᶜ) _ _ 4 γ).trans
       ((ap (A:=A1ᶜ∩A2ᶜ) (B:=A2ᶜ) (C:=({x}:Set M)ᶜ) _ _ 4 γ).symm.trans
        ((ju _ hγ₂).trans (hα₂ x hx₂)))
 have gm (ch:g7 M E4) (c:E4) (r:ℝ) (hr:0<=r) (hsub:closedBall c r⊆ch.target) :
  P (ch.symm '' closedBall c r):=by
  have ⟨hss,_,hbx⟩:=bu ch (closedBall c r) (iW c r)
   (iY c r) hsub ⟨c,iO hr⟩
  obtain⟨μB,hμB⟩:=hball ch c r hr hsub
  refine⟨fun k hk=>hss k (by omega),fun α hα=>?_,⟨μB,fun x ⟨y,hy,hxy⟩=>hxy▸hμB y hy⟩⟩
  exact (hbx c (iO hr)).1 (by rw[map_zero];exact hα (ch.symm c) ⟨c,iO hr,rfl⟩)
 have cV (ch:g7 M E4) (K:Set E4)
  (hKc:IsCompact K) (bV:Convex ℝ K) (q:K⊆ch.target) (gM:K.Nonempty) :
  P (ch.symm '' K):=by
  obtain⟨hss,_,hbx⟩:=bu ch K hKc bV q gM;obtain⟨x0,hx₀⟩:=gM;obtain⟨δ,hδ,hδsub⟩:=ke.mp ch.open_target x0 (q hx₀)
  have hK_cl:IsClosed (ch.symm '' K):=(hKc.image_of_continuousOn (ch.continuousOn_symm.mono q)).isClosed
  have h_univ_sub:K⊆ch.target:=q;obtain⟨μK,hμK⟩:=(hbx x0 hx₀).2 (μ (ch.symm x0))
  refine⟨fun k hk=>hss k (by omega),fun α hα=>(hbx x0 hx₀).1 (by rw[map_zero];exact hα (ch.symm x0) ⟨x0,hx₀,rfl⟩),⟨μK,fun y ⟨x,hx,hxy⟩=>?_⟩⟩
  subst hxy
  have L:∀ t:UI,(1-(t:ℝ))•x0+(t:ℝ)•x∈K:=fun t=>bV hx₀ hx (i6.mpr t.2.2) t.2.1 (by ring)
  let S:Set UI:={t | J (ContinuousMap.id M) (by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=_ at h;rw[h];exact⟨_,L t,rfl⟩)) 4 μK=μ (ch.symm ((1-(t:ℝ))•x0+(t:ℝ)•x))}
  have gr:IsClopen S:=by
   have hnb (t:UI):∃ nh∈nhds t,(t∈S->∀ s∈nh,s∈S)∧(t∉S->∀ s∈nh,s∉S):=by
    let xt:=(1-(t:ℝ))•x0+(t:ℝ)•x;obtain⟨r,hr,hrsub⟩:=ke.mp ch.open_target xt (q (L t))
    have hcb:closedBall xt (r/2)⊆ch.target:=(ik (by linarith)).trans hrsub
    obtain⟨μB,hμB⟩:=hball ch xt (r/2) (by linarith) hcb
    let B:=closedBall xt (r/2)
    have cp:=(bu ch (K∩B) (hKc.inter_right isClosed_closedBall)
     (bV.inter (iY xt (r/2))) (im.trans hcb)
     ⟨xt,L t,iO (by linarith)⟩).2.2
    have hc:Continuous (fun s:UI=>(1-(s:ℝ))•x0+(s:ℝ)•x):=((h6.sub hZ).smul h6).add (hZ.smul h6)
    refine⟨{s:UI | (1-(s:ℝ))•x0+(s:ℝ)•x∈ball xt (r/2)},(iP.preimage hc).mem_nhds (iN (by linarith)),?_,?_⟩
    . intro ht s hs
      have hxs:(1-(s:ℝ))•x0+(s:ℝ)•x∈K∩B:=⟨L s,ij hs⟩
      have gP:xt∈K∩B:=⟨L t,iO (by linarith)⟩
      have hsub_t:ContinuousMap.id M '' (ch.symm '' K)ᶜ⊆({ch.symm xt}:Set M)ᶜ:=by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=_ at h;rw[h];exact⟨xt,L t,rfl⟩)
      have I:ContinuousMap.id M '' (ch.symm '' K)ᶜ⊆({ch.symm ((1-(s:ℝ))•x0+(s:ℝ)•x)}:Set M)ᶜ:=by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=_ at h;rw[h];exact⟨_,L s,rfl⟩)
      have l:iy M '' (ch.symm '' K)ᶜ⊆(ch.symm '' (K∩B))ᶜ:=by rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,rfl⟩;exact hz ⟨u,hu.1,rfl⟩
      have n:iy M '' (ch.symm '' B)ᶜ⊆(ch.symm '' (K∩B))ᶜ:=by rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,rfl⟩;exact hz ⟨u,hu.2,rfl⟩
      have E:ContinuousMap.id M '' (ch.symm '' (K∩B))ᶜ⊆({ch.symm ((1-(s:ℝ))•x0+(s:ℝ)•x)}:Set M)ᶜ:=by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=_ at h;rw[h];exact⟨_,hxs,rfl⟩)
      have F:ContinuousMap.id M '' (ch.symm '' (K∩B))ᶜ⊆({ch.symm xt}:Set M)ᶜ:=by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=_ at h;rw[h];exact⟨_,gP,rfl⟩)
      have hsub_Bt:ContinuousMap.id M '' (ch.symm '' B)ᶜ⊆({ch.symm xt}:Set M)ᶜ:=by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=_ at h;rw[h];exact⟨xt,iO (by linarith),rfl⟩)
      have hsub_Bs:ContinuousMap.id M '' (ch.symm '' B)ᶜ⊆({ch.symm ((1-(s:ℝ))•x0+(s:ℝ)•x)}:Set M)ᶜ:=by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=_ at h;rw[h];exact⟨_,ij hs,rfl⟩)
      have a2:J (iy M) l 4 μK=J (iy M) n 4 μB:=
       (cp xt gP).1 ((ap l F 4 μK).trans (ht.trans ((hμB xt (iO (by linarith))).symm.trans (ap n F 4 μB).symm)))
      exact (ap l E 4 μK).symm.trans ((ju (J (iy M) E 4) a2).trans ((ap n E 4 μB).trans (hμB _ (ij hs))))
    . intro ht s hs hS;apply ht
      have hxs:(1-(s:ℝ))•x0+(s:ℝ)•x∈K∩B:=⟨L s,ij hs⟩
      have gP:xt∈K∩B:=⟨L t,iO (by linarith)⟩
      have l:iy M '' (ch.symm '' K)ᶜ⊆(ch.symm '' (K∩B))ᶜ:=by rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,rfl⟩;exact hz ⟨u,hu.1,rfl⟩
      have n:iy M '' (ch.symm '' B)ᶜ⊆(ch.symm '' (K∩B))ᶜ:=by rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,rfl⟩;exact hz ⟨u,hu.2,rfl⟩
      have E:ContinuousMap.id M '' (ch.symm '' (K∩B))ᶜ⊆({ch.symm ((1-(s:ℝ))•x0+(s:ℝ)•x)}:Set M)ᶜ:=by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=_ at h;rw[h];exact⟨_,hxs,rfl⟩)
      have F:ContinuousMap.id M '' (ch.symm '' (K∩B))ᶜ⊆({ch.symm xt}:Set M)ᶜ:=by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=_ at h;rw[h];exact⟨_,gP,rfl⟩)
      have a2:J (iy M) l 4 μK=J (iy M) n 4 μB:=(cp _ hxs).1 ((ap l E 4 μK).trans (hS.trans ((hμB _ (ij hs)).symm.trans (ap n E 4 μB).symm)))
      exact (ap l F 4 μK).symm.trans ((ju (J (iy M) F 4) a2).trans ((ap n F 4 μB).trans (hμB xt (iO (by linarith)))))
   refine⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht=>?_),isOpen_iff_mem_nhds.mpr fun t ht=>?_⟩
   . obtain⟨nh,hnh,_,hn⟩:=hnb t;exact kl hnh (hn ht)
   . obtain⟨nh,hnh,hp,_⟩:=hnb t;exact kl hnh (hp ht)
  have cq {u v:E4} (hu:u∈K) (hv:v∈K) (heq:u=v) :
   J (ContinuousMap.id M) (by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=_ at h;rw[h];exact⟨u,hu,rfl⟩)) 4 μK=μ (ch.symm u) ↔
   J (ContinuousMap.id M) (by rintro _ ⟨z,hz,rfl⟩ h;exact hz (by change z=_ at h;rw[h];exact⟨v,hv,rfl⟩)) 4 μK=μ (ch.symm v):=by
   subst heq;rfl
  have g0:(0:UI)∈S:=
   (cq hx₀ (L 0) (by simp)).mp hμK
  have g1:(1:UI)∈S:=by
   have hSu:=gr.eq_univ ⟨0,g0⟩
   have:(1:UI)∈(univ:Set UI):=iJ 1
   rwa[<- hSu] at this
  exact (cq (L 1) hx (by simp)).mp g1
 have eL:P ∅:=
  ⟨fun k _ =>subsingleton_iff_forall_eq 0 |>.mpr fun α=>by
   obtain⟨z,hz,rfl⟩:=iC α;rw[iz]
   exact⟨0,z,fun _ _ _ _ =>by simp,by simp⟩,
   fun α _ =>by
    obtain⟨z,hz,rfl⟩:=iC α;rw[iz]
    exact⟨0,z,fun _ _ _ _ =>by simp,by simp⟩,
   ⟨0,fun _ h=>h.elim⟩⟩
 have D (ch:g7 M E4) :
  ∀(m:ℕ) (Ks:Fin m->Set E4),
   (∀ i,IsCompact (Ks i)∧Convex ℝ (Ks i)∧Ks i⊆ch.target) ->
   P (ch.symm '' (⋃ i:Fin m,Ks i)):=by
  intro m;induction m with
  | zero=>intro _ _;simpa using eL
  | succ m ih =>
   intro Ks hKs
   let K0:=Ks 0
   let KU:=⋃ i:Fin m,Ks i.succ
   have gH:ch.symm '' (⋃ i:Fin (m+1),Ks i)=(ch.symm '' K0)∪(ch.symm '' KU):=by rw[<- image_union];congr 1;ext x;simp[Fin.exists_fin_succ,K0,KU]
   rw[gH]
   by_cases h0ne:K0.Nonempty
   . have gE:IsClosed (ch.symm '' K0):=((hKs 0).1.image_of_continuousOn (ch.continuousOn_symm.mono (hKs 0).2.2)).isClosed
     have gF:IsClosed (ch.symm '' KU):=((isCompact_iUnion fun (i:Fin m)=>(hKs i.succ).1).image_of_continuousOn
      (ch.continuousOn_symm.mono (iUnion_subset fun (i:Fin m)=>(hKs i.succ).2.2))).isClosed
     have c0:(ch.symm '' K0)∩(ch.symm '' KU)=ch.symm '' (⋃ i:Fin m,K0∩Ks i.succ):=by
      ext y;constructor
      . rintro⟨⟨x1,hx1,rfl⟩,⟨x2,hx2,hx2eq⟩⟩
        have gQ:x1=x2:=by
         have :=ju ch hx2eq
         rw[ch.right_inv ((hKs 0).2.2 hx1),ch.right_inv (by obtain⟨i,hi⟩:=mem_iUnion.mp hx2;exact (hKs i.succ).2.2 hi)] at this
         exact this.symm
        subst gQ;obtain⟨i,hi⟩:=iK.mp hx2;exact⟨x1,iK.mpr ⟨i,hx1,hi⟩,rfl⟩
      . rintro⟨x,hx,rfl⟩;obtain⟨i,h1,h2⟩:=iK.mp hx;exact⟨⟨x,h1,rfl⟩,⟨x,iK.mpr ⟨i,h2⟩,rfl⟩⟩
     have gz:P ((ch.symm '' K0)∩(ch.symm '' KU)):=by
      rw[c0]
      exact ih (fun i=>K0∩Ks i.succ) fun i =>
       ⟨(hKs 0).1.inter_right (hKs i.succ).1.isClosed,(hKs 0).2.1.inter (hKs i.succ).2.1,il.trans (hKs 0).2.2⟩
     exact gs gE gF (cV ch K0 (hKs 0).1 (hKs 0).2.1 (hKs 0).2.2 h0ne)
      (ih (fun i=>Ks i.succ) (fun i=>hKs i.succ)) gz
   . rw[not_nonempty_iff_eq_empty.mp h0ne,image_empty,empty_union];exact ih (fun i=>Ks i.succ) (fun i=>hKs i.succ)
 have eR (ch:g7 M E4) (A:Set M) (hAc:IsCompact A) (cU:A⊆ch.source):P A:=by
  let AE:Set E4:=ch '' A
  have bU:IsCompact AE:=hAc.image_of_continuousOn (ch.continuousOn.mono cU)
  have H:AE⊆ch.target:=by rintro _ ⟨y,hy,rfl⟩;exact ch.map_source (cU hy)
  have gR:ch.symm '' AE=A:=by
   ext y;constructor
   . rintro⟨_,⟨z,hz,rfl⟩,rfl⟩;simpa[ch.left_inv (cU hz)] using hz
   . intro hy;exact⟨ch y,⟨y,hy,rfl⟩,ch.left_inv (cU hy)⟩
  rw[<- gR]
  have R (O:Set E4) (gT:IsOpen O) (hAO:AE⊆O) (hOt:O⊆ch.target) :
   ∃(m:ℕ) (Bs:Fin m->Set E4),
    (∀ i,IsCompact (Bs i)∧Convex ℝ (Bs i)∧Bs i⊆O)∧AE⊆⋃ i,Bs i:=by
   have hr (x:E4) (hx:x∈AE):∃ r:ℝ,0 < r∧closedBall x r⊆O:=by
    obtain⟨δ,hδ,hsub⟩:=ke.mp gT x (hAO hx)
    exact⟨δ / 2,by linarith,(ik (by linarith)).trans hsub⟩
   choose rad hrad_p hrad_s using fun x:AE=>hr x.val x.property
   obtain⟨S,a1⟩:=bU.elim_finite_subcover (fun x:AE=>ball x.val (rad x))
    (fun _ =>iP) (fun x hx=>iK.mpr ⟨⟨x,hx⟩,iN (hrad_p ⟨x,hx⟩)⟩)
   let e:=S.equivFin
   refine⟨S.card,fun i=>closedBall (e.symm i).val.val (rad (e.symm i).val),
    fun i=>⟨iW _ _,iY _ _,hrad_s _⟩,fun x hx=>?_⟩
   obtain⟨y,hyS,hyx⟩:=iL.mp (a1 hx)
   refine iK.mpr ⟨e ⟨y,hyS⟩,by simpa using ij hyx⟩
  let d (S:Set E4) (hSc:IsCompact S) (f2:S⊆ch.target) :
   ∀ k,ag M (ch.symm '' S)ᶜ k ≃ₗ[ℤ] ag ↥ch.target {x:↥ch.target | x.val∈Sᶜ} k:=fun k=>by
   have gS:IsClosed (ch.symm '' S):=(hSc.image_of_continuousOn (ch.continuousOn_symm.mono f2)).isClosed
   have dU:ch.source∪(ch.symm '' S)ᶜ=univ:=by
    ext y;simp only[mem_union,mem_compl_iff,mem_univ,iff_true]
    by_cases hy:y∈ch.source
    . exact jH hy
    . exact jI fun ⟨x,hx,hxy⟩=>hy (hxy▸ch.map_target (f2 hx))
   let homeo:↥ch.source ≃ₜ ↥ch.target:=
    { toFun:=fun y=>⟨ch y.val,ch.map_source y.property⟩
      invFun:=fun x=>⟨ch.symm x.val,ch.map_target x.property⟩
      left_inv:=fun y=>ip (ch.left_inv y.property)
      right_inv:=fun x=>ip (ch.right_inv x.property)
      continuous_toFun:=(ie.mp ch.continuousOn).subtype_mk _
      continuous_invFun:=(ie.mp ch.continuousOn_symm).subtype_mk _ }
   have gW:homeo '' {y:↥ch.source | y.val∈(ch.symm '' S)ᶜ}={x:↥ch.target | x.val∈Sᶜ}:=by
    ext x;simp only[mem_image,mem_ofPred_eq,mem_compl_iff];constructor
    . rintro⟨y,hy,rfl⟩ hmem;exact hy ⟨(homeo y).val,hmem,ch.left_inv y.property⟩
    . intro hx;refine⟨homeo.symm x,fun ⟨z,hz,hzx⟩=>hx ?_,homeo.apply_symm_apply x⟩
      have :=ju ch hzx;change ch (ch.symm z)=ch (ch.symm x.val) at this;rw[ch.right_inv (f2 hz),ch.right_inv x.property] at this;exact this▸hz
   exact (b8 ch.open_source gS.isOpen_compl dU k).symm.trans (bG homeo gW k)
  have X {S1 S2:Set E4} (h1c:IsCompact S1) (h1s:S1⊆ch.target)
   (h2c:IsCompact S2) (h2s:S2⊆ch.target) (h12:S1⊆S2) (k:ℕ)
   (α:ag M (ch.symm '' S2)ᶜ k) :
   d S1 h1c h1s k (J (iy M) (by rintro _ ⟨y,hy,rfl⟩ ⟨x,hx,rfl⟩;exact hy ⟨x,h12 hx,rfl⟩) k α) =
   J (iy ↥ch.target) (by rintro _ ⟨x,hx,rfl⟩ h;exact hx (h12 h)) k (d S2 h2c h2s k α):=by
   have gI:ch.source∪(ch.symm '' S1)ᶜ=univ:=by
    ext y;simp only[mem_union,mem_compl_iff,mem_univ,iff_true]
    by_cases hy:y∈ch.source;exact jH hy;exact jI fun ⟨x,hx,hxy⟩=>hy (hxy▸ch.map_target (h1s hx))
   have gJ:ch.source∪(ch.symm '' S2)ᶜ=univ:=by
    ext y;simp only[mem_union,mem_compl_iff,mem_univ,iff_true]
    by_cases hy:y∈ch.source;exact jH hy;exact jI fun ⟨x,hx,hxy⟩=>hy (hxy▸ch.map_target (h2s hx))
   have gE:IsClosed (ch.symm '' S1):=(h1c.image_of_continuousOn (ch.continuousOn_symm.mono h1s)).isClosed
   have gF:IsClosed (ch.symm '' S2):=(h2c.image_of_continuousOn (ch.continuousOn_symm.mono h2s)).isClosed
   let homeo:↥ch.source ≃ₜ ↥ch.target:=
    { toFun:=fun y=>⟨ch y.val,ch.map_source y.property⟩
      invFun:=fun x=>⟨ch.symm x.val,ch.map_target x.property⟩
      left_inv:=fun y=>ip (ch.left_inv y.property)
      right_inv:=fun x=>ip (ch.right_inv x.property)
      continuous_toFun:=(ie.mp ch.continuousOn).subtype_mk _
      continuous_invFun:=(ie.mp ch.continuousOn_symm).subtype_mk _ }
   have gv:homeo '' {y:↥ch.source | y.val∈(ch.symm '' S1)ᶜ}={x:↥ch.target | x.val∈S1ᶜ}:=by
    ext x;simp only[mem_image,mem_ofPred_eq,mem_compl_iff];constructor
    . rintro⟨y,hy,rfl⟩ hm;exact hy ⟨(homeo y).val,hm,ch.left_inv y.property⟩
    . intro hx;refine⟨homeo.symm x,fun ⟨z,hz,hzx⟩=>hx ?_,homeo.apply_symm_apply x⟩
      have :=ju ch hzx;change ch (ch.symm z)=ch (ch.symm x.val) at this;rw[ch.right_inv (h1s hz),ch.right_inv x.property] at this;exact this▸hz
   have gw:homeo '' {y:↥ch.source | y.val∈(ch.symm '' S2)ᶜ}={x:↥ch.target | x.val∈S2ᶜ}:=by
    ext x;simp only[mem_image,mem_ofPred_eq,mem_compl_iff];constructor
    . rintro⟨y,hy,rfl⟩ hm;exact hy ⟨(homeo y).val,hm,ch.left_inv y.property⟩
    . intro hx;refine⟨homeo.symm x,fun ⟨z,hz,hzx⟩=>hx ?_,homeo.apply_symm_apply x⟩
      have :=ju ch hzx;change ch (ch.symm z)=ch (ch.symm x.val) at this;rw[ch.right_inv (h2s hz),ch.right_inv x.property] at this;exact this▸hz
   let e1:=b8 ch.open_source gE.isOpen_compl gI k
   let e2:=b8 ch.open_source gF.isOpen_compl gJ k
   let h1:=bG homeo gv k
   let h2:=bG homeo gw k
   have I:∀(y:↥ch.source),y.val∈(ch.symm '' S2)ᶜ->y.val∈(ch.symm '' S1)ᶜ:=
    fun y hy ⟨x,hx,hxy⟩=>hy ⟨x,h12 hx,hxy⟩
   have gK:J (iy M) (by rintro _ ⟨y,hy,rfl⟩ ⟨x,hx,rfl⟩;exact hy ⟨x,h12 hx,rfl⟩) k (e2 (e2.symm α)) =
    e1 (J (iy ↥ch.source) (by rintro _ ⟨y,hy,rfl⟩;exact I y hy) k (e2.symm α)):=
    LinearMap.congr_fun (cP (aN ch.source) (by rintro _ ⟨y,hy,rfl⟩;exact hy)
     (iy M) (by rintro _ ⟨y,hy,rfl⟩ ⟨x,hx,rfl⟩;exact hy ⟨x,h12 hx,rfl⟩)
     (iy ↥ch.source) (by rintro _ ⟨y,hy,rfl⟩;exact I y hy)
     (aN ch.source) (by rintro _ ⟨y,hy,rfl⟩;exact hy) rfl k) (e2.symm α)
   have gL:h1 (J (iy ↥ch.source) (by rintro _ ⟨y,hy,rfl⟩;exact I y hy) k (e2.symm α)) =
    J (iy ↥ch.target) (by rintro _ ⟨x,hx,rfl⟩ h;exact hx (h12 h)) k (h2 (e2.symm α)):=
    LinearMap.congr_fun (cP (iy ↥ch.source) (by rintro _ ⟨y,hy,rfl⟩;exact I y hy)
     ⟨homeo,homeo.continuous⟩ (by rintro _ ⟨y,hy,rfl⟩;show homeo y∈{x:↥ch.target | x.val∈S1ᶜ};exact gv▸mem_image_of_mem homeo hy)
     ⟨homeo,homeo.continuous⟩ (by rintro _ ⟨y,hy,rfl⟩;show homeo y∈{x:↥ch.target | x.val∈S2ᶜ};exact gw▸mem_image_of_mem homeo hy)
     (iy ↥ch.target) (by rintro _ ⟨x,hx,rfl⟩ h;exact hx (h12 h)) rfl k) (e2.symm α)
   have gG:e1.symm (J (iy M) (by rintro _ ⟨y,hy,rfl⟩ ⟨x,hx,rfl⟩;exact hy ⟨x,h12 hx,rfl⟩) k α) =
    J (iy ↥ch.source) (by rintro _ ⟨y,hy,rfl⟩;exact I y hy) k (e2.symm α):=by
    apply e1.injective;rw[e1.apply_symm_apply]
    have :=gK;rw[e2.apply_symm_apply] at this;exact this
   exact (ju h1 gG).trans gL
  have Y (m:ℕ) (c:SC ↥ch.target m) :
   IsCompact (⋃ σ∈c.support,(fun s=>(σ s).val) '' (univ:Set (Δ m))):=
   c.support.finite_toSet.isCompact_biUnion fun σ _ =>iX.image (hZ.comp σ.continuous)
  refine⟨?_,?_,?_⟩
  ·
   intro k hk;refine subsingleton_iff_forall_eq 0 |>.mpr fun α=>?_
   obtain⟨k',rfl⟩:∃ k',k=k'+1:=⟨k-1,by omega⟩
   refine (d AE bU H (k'+1)).injective (a₁:=α) (a₂:=0) ?_;rw[map_zero];obtain⟨z,hz,hrep⟩:=iC (d AE bU H (k'+1) α);rw[<- hrep]
   let aU:Set E4:=⋃ σ∈(ak k' z).support,(fun s=>(σ s).val) '' (univ:Set (Δ k'))
   have aV:IsCompact aU:=Y k' (ak k' z)
   have gb:aU⊆AEᶜ:=by
    intro x hx;obtain⟨σ,hσ,s,_,rfl⟩:=iL.mp hx;exact hz σ hσ ⟨s,rfl⟩
   let O:=ch.target \ aU
   have gT:IsOpen O:=ch.open_target.sdiff aV.isClosed;obtain⟨m,Bs,hBs,dU⟩:=R O gT (fun x hx=>⟨H hx,fun hs=>gb hs hx⟩) sdiff_subset
   let K:=⋃ i,Bs i
   have hKc:IsCompact K:=isCompact_iUnion fun i=>(hBs i).1
   have q:K⊆ch.target:=iUnion_subset fun i=>(hBs i).2.2.trans sdiff_subset
   have dV:z∈bW ↥ch.target {x:↥ch.target | x.val∈Kᶜ} (k'+1):=by
    rintro σ hσ _ ⟨s,rfl⟩ hmem;obtain⟨i,hi⟩:=iK.mp hmem;exact ((hBs i).2.2 hi).2 (jP hσ ⟨s,iJ s,rfl⟩)
   have gU:=D ch m Bs (fun i=>⟨(hBs i).1,(hBs i).2.1,(hBs i).2.2.trans sdiff_subset⟩)
   have g2:ag.mk z dV=0:=
    (d K hKc q (k'+1)).symm.injective (by rw[map_zero];exact (gU.1 (k'+1) hk).elim _ 0)
   have eU:J (iy ↥ch.target) (by rintro _ ⟨x,hx,rfl⟩ h;exact hx (dU h)) (k'+1) (ag.mk z dV)=ag.mk z hz:=de _ z dV hz
   rw[<- eU,g2,map_zero]
  ·
   intro α hα
   refine (d AE bU H 4).injective (a₁:=α) (a₂:=0) ?_;rw[map_zero];obtain⟨z,hz,hrep⟩:=iC (d AE bU H 4 α);rw[<- hrep]
   let aU:Set E4:=⋃ σ∈(ak 3 z).support,(fun s=>(σ s).val) '' (univ:Set (Δ 3))
   have aV:IsCompact aU:=Y 3 (ak 3 z)
   have gb:aU⊆AEᶜ:=fun x hx=>by obtain⟨σ,hσ,s,_,rfl⟩:=iL.mp hx;exact hz σ hσ ⟨s,rfl⟩
   have c1 (x:E4) (hx:x∈AE) :
    ∃ r:ℝ,0 < r∧closedBall x r⊆ch.target∧closedBall x r⊆aUᶜ ∧
     ∃(hB:z∈bW ↥ch.target {y:↥ch.target | y.val∈(closedBall x r)ᶜ} 4),ag.mk z hB=0:=by
    have g3:J (iy ↥ch.target) (A:={y:↥ch.target | y.val∈AEᶜ}) (B:={y:↥ch.target | y.val∈({x}:Set E4)ᶜ})
     (by rintro _ ⟨y,hy,rfl⟩;exact fun h=>hy (by have hy':y.val=x:=iI.mp h;rw[hy'];exact hx)) 4 (ag.mk z hz)=0:=by
     have gN:=X iV (iZ.mpr (H hx)) bU H (iZ.mpr hx) 4 α
     have hx0:=hα (ch.symm x) ⟨x,hx,rfl⟩
     have gA:J (iy M) (A:=(ch.symm '' AE)ᶜ) (B:=(ch.symm '' ({x}:Set E4))ᶜ)
      (by rintro _ ⟨y,hy,rfl⟩;exact fun ⟨w,hw,hwy⟩=>hy ⟨w,iZ.mpr hx hw,hwy⟩) 4 α=0:=
      cE image_singleton.symm _ _ 4 α hx0
     rw[gA,map_zero] at gN;simpa[hrep] using gN.symm
    have gY:z∈bW ↥ch.target {y:↥ch.target | y.val∈({x}:Set E4)ᶜ} 4:=fun σ hσ y hy=>by
     obtain⟨s,rfl⟩:=hy
     exact fun hmem=>hz σ hσ ⟨s,rfl⟩ (by have h':(σ s).val=x:=iI.mp hmem;rw[h'];exact hx)
    have gO:ag.mk z gY=0:=(de _ z hz gY).symm.trans g3;rw[iz] at gO;obtain⟨β,e,he,heq⟩:=gO
    let eV:Set E4:=⋃ σ∈e.support,(fun s=>(σ s).val) '' (univ:Set (Δ 4))
    have e0:IsCompact eV:=Y 4 e
    have gB:x∉aU∪eV:=by
     rintro (hs | hse)
     . exact gb hs hx
     . obtain⟨σ,hσ,s,_,rfl⟩:=iL.mp hse;exact he σ hσ ⟨s,rfl⟩ rfl
    obtain⟨δ,hδ,hδsub⟩:=ke.mp (ch.open_target.sdiff (aV.union e0).isClosed) x ⟨H hx,gB⟩
    have hcb:closedBall x (δ / 2)⊆ch.target \ (aU∪eV):=(ik (by linarith)).trans hδsub
    have hB:z∈bW ↥ch.target {y:↥ch.target | y.val∈(closedBall x (δ / 2))ᶜ} 4:=by rintro σ hσ _ ⟨s,rfl⟩ hm;exact (hcb hm).2 (jH (jP hσ ⟨s,iJ s,rfl⟩))
    refine⟨δ / 2,by linarith,hcb.trans sdiff_subset,fun y hy hs=>(hcb hy).2 (jH hs),hB,?_⟩
    rw[iz];refine⟨β,e,?_,heq⟩;rintro σ hσ _ ⟨s,rfl⟩ hm;exact (hcb hm).2 (jI (jP hσ ⟨s,iJ s,rfl⟩))
   choose rad hrp hrs hrsupp hBz hB0 using fun x:AE=>c1 x.val x.property
   obtain⟨S,a1⟩:=bU.elim_finite_subcover (fun x:AE=>ball x.val (rad x))
    (fun _ =>iP) (fun x hx=>iK.mpr ⟨⟨x,hx⟩,iN (hrp ⟨x,hx⟩)⟩)
   let e:=S.equivFin
   let Bs (i:Fin S.card):Set E4:=closedBall (e.symm i).val.val (rad (e.symm i).val)
   let K:=⋃ i,Bs i
   have hKc:IsCompact K:=isCompact_iUnion fun i=>iW _ _
   have q:K⊆ch.target:=iUnion_subset fun i=>hrs _
   have g4:AE⊆K:=fun x hx=>by
    obtain⟨y,hyS,hyx⟩:=iL.mp (a1 hx)
    exact iK.mpr ⟨e ⟨y,hyS⟩,by simpa[Bs] using ij hyx⟩
   have dV:z∈bW ↥ch.target {y:↥ch.target | y.val∈Kᶜ} 4:=by
    rintro σ hσ _ ⟨s,rfl⟩ hm;obtain⟨i,hi⟩:=iK.mp hm;exact hrsupp _ hi (jP hσ ⟨s,iJ s,rfl⟩)
   have gU:=D ch S.card Bs (fun i=>⟨iW _ _,iY _ _,hrs _⟩)
   let αK:=(d K hKc q 4).symm (ag.mk z dV)
   have hαK0:αK=0:=gU.2.1 αK fun y ⟨u,hu,huy⟩=>by
    subst huy;obtain⟨i,hi⟩:=iK.mp hu
    have gn:=X iV (iZ.mpr (q hu)) hKc q (iZ.mpr hu) 4 αK
    have go:J (iy ↥ch.target) (A:={w:↥ch.target | w.val∈Kᶜ}) (B:={w:↥ch.target | w.val∈(Bs i)ᶜ})
     (by rintro _ ⟨w,hw,rfl⟩;exact fun hv=>hw (iK.mpr ⟨i,hv⟩)) 4 (ag.mk z dV)=0:=
     (de _ z dV (hBz (e.symm i).val)).trans (hB0 (e.symm i).val)
    have fR:J (iy ↥ch.target) (A:={w:↥ch.target | w.val∈Kᶜ}) (B:={w:↥ch.target | w.val∈({u}:Set E4)ᶜ})
     (by rintro _ ⟨w,hw,rfl⟩;exact fun hv=>hw (by have hv':w.val=u:=iI.mp hv;rw[hv'];exact hu)) 4 (d K hKc q 4 αK)=0:=by
     rw[show d K hKc q 4 αK=ag.mk z dV by simp[αK]]
     have :=ap (A:={w:↥ch.target | w.val∈Kᶜ})
      (B:={w:↥ch.target | w.val∈(Bs i)ᶜ})
      (C:={w:↥ch.target | w.val∈({u}:Set E4)ᶜ})
      (by rintro _ ⟨w,hw,rfl⟩;exact fun hv=>hw (iK.mpr ⟨i,hv⟩))
      (by rintro _ ⟨w,hw,rfl⟩;exact fun hv=>hw (by have hv':w.val=u:=iI.mp hv;rw[hv'];exact hi)) 4 (ag.mk z dV)
     rw[<- this,go,map_zero]
    have gC:J (iy M) (B:=(ch.symm '' ({u}:Set E4))ᶜ)
     (by rintro _ ⟨w,hw,rfl⟩;exact fun ⟨v,hv,hvw⟩=>hw ⟨v,iZ.mpr hu hv,hvw⟩) 4 αK=0:=
     (d {u} iV (iZ.mpr (q hu)) 4).injective (by rw[map_zero];exact gn.trans fR)
    exact cE image_singleton _ _ 4 αK gC
   have eU:J (iy ↥ch.target) (by rintro _ ⟨y,hy,rfl⟩ h;exact hy (g4 h)) 4 (ag.mk z dV)=ag.mk z hz:=de _ z dV hz
   rw[<- eU,show ag.mk z dV=d K hKc q 4 αK by simp[αK],hαK0,map_zero,map_zero]
  ·
   obtain⟨m,Bs,hBs,dU⟩:=R ch.target ch.open_target H Subset.rfl;obtain⟨αK,hαK⟩:=(D ch m Bs hBs).2.2
   refine⟨J (iy M) (B:=(ch.symm '' AE)ᶜ) (by rintro _ ⟨y,hy,rfl⟩ ⟨x,hx,rfl⟩;exact hy ⟨x,dU hx,rfl⟩) 4 αK,
    fun y hy=>by
     obtain⟨x,hx,rfl⟩:=hy
     have :=hαK (ch.symm x) ⟨x,dU hx,rfl⟩;exact (ap (A:=(ch.symm '' ⋃ i,Bs i)ᶜ) (B:=(ch.symm '' AE)ᶜ) (C:=({ch.symm x}:Set M)ᶜ) _ _ 4 αK).trans this⟩
 have gX (x:M):∃ r:ℝ,0 < r∧closedBall (chartAt E4 x x) r⊆(chartAt E4 x).target:=by
  obtain⟨δ,hδ,hsub⟩:=ke.mp (chartAt E4 x).open_target _ ((chartAt E4 x).map_source (mem_chart_source E4 x))
  exact⟨δ / 2,by linarith,(ik (by linarith)).trans hsub⟩
 choose rD hrD_pos hrD_sub using gX
 let Dcov (x:M):Set M:=(chartAt E4 x).symm '' ball (chartAt E4 x x) (rD x)
 have gp (x:M):IsOpen (Dcov x):=(chartAt E4 x).isOpen_image_symm_of_subset_target iP (ij.trans (hrD_sub x))
 obtain⟨S,a1⟩:=iX.elim_finite_subcover Dcov gp (fun x _ =>iK.mpr
  ⟨x,chartAt E4 x x,iN (hrD_pos x),(chartAt E4 x).left_inv (mem_chart_source E4 x)⟩)
 have gV (T:Finset M):P (⋃ x∈T,(chartAt E4 x).symm '' closedBall (chartAt E4 x x) (rD x)):=by
  induction T using kb with
  | empty =>
   simp only[Finset.notMem_empty,iUnion_of_empty,iUnion_empty]
   refine⟨fun k _ =>subsingleton_iff_forall_eq 0 |>.mpr fun α=>by
    obtain⟨z,hz,rfl⟩:=iC α;rw[iz]
    exact⟨0,z,fun _ _ _ _ =>by simp,by simp⟩,
    fun α _ =>by
     obtain⟨z,hz,rfl⟩:=iC α;rw[iz]
     exact⟨0,z,fun _ _ _ _ =>by simp,by simp⟩,
    ⟨0,fun _ h=>h.elim⟩⟩
  | insert x T hx ih =>
   rw[Finset.set_biUnion_insert]
   let Dx:=(chartAt E4 x).symm '' closedBall (chartAt E4 x x) (rD x)
   let RT:=⋃ y∈T,(chartAt E4 y).symm '' closedBall (chartAt E4 y y) (rD y)
   have fS:IsClosed Dx:=((iW _ _).image_of_continuousOn
    ((chartAt E4 x).continuousOn_symm.mono (hrD_sub x))).isClosed
   have f0:IsClosed RT:=isClosed_biUnion_finset fun y _ =>((iW _ _).image_of_continuousOn ((chartAt E4 y).continuousOn_symm.mono (hrD_sub y))).isClosed
   have gq:Dx⊆(chartAt E4 x).source:=by rintro _ ⟨u,hu,rfl⟩;exact (chartAt E4 x).map_target (hrD_sub x hu)
   have f1:P (Dx∩RT):=eR (chartAt E4 x) (Dx∩RT)
    ((fS.isCompact).inter_right f0) (il.trans gq)
   exact gs fS f0 (gm (chartAt E4 x) _ _ (jw (hrD_pos x)) (hrD_sub x)) ih f1
 have huniv:(⋃ x∈S,(chartAt E4 x).symm '' closedBall (chartAt E4 x x) (rD x))=univ:=
  eq_univ_iff_forall.mpr fun y=>by
   obtain⟨x,hxS,hy⟩:=iL.mp (a1 (iJ y));exact jP hxS (image_mono ij hy)
 have gZ:=gV S;rw[huniv] at gZ;obtain⟨αM,hαM⟩:=gZ.2.2
 let hαM':ag M ∅ 4:=J (ContinuousMap.id M) (B:=∅) (by simp) 4 αM
 refine⟨hαM',?_⟩
 have heq:J (ContinuousMap.id M) (B:=({p0}:Set M)ᶜ) (by simp) 4 hαM'=μ p0:=
  (ap (A:=(univ:Set M)ᶜ) (B:=∅) (C:=({p0}:Set M)ᶜ) (by simp) (by simp) 4 αM).trans (hαM p0 (iJ p0))
 rw[heq];exact hgen p0
theorem eZ {M:Type} [g5 M] [T2Space M] [SecondCountableTopology M] [g8 E4 M] [ConnectedSpace M] [CompactSpace M] (e:M ≃ₕ cw 4) (h1:bt M 2) (f:E4->M) (hf:IsOpenEmbedding f) :
 ∀ k:ℕ,Subsingleton (ag ↥((f '' ball (0:E4) 1)ᶜ) ∅ (k+1)):=by
 let p0:=f 0
 let P:Set M:=({p0}:Set M)ᶜ
 have D:=ed f hf
 let ch:=chartAt E4 p0
 have hp:ch p0∈ch.target:=ch.map_source (mem_chart_source E4 p0)
 have v:P=(ch.symm '' ({ch p0}:Set E4))ᶜ:=by simp[P,p0,ch.left_inv (mem_chart_source E4 p0)]
 obtain⟨d,⟨hP_top⟩,_⟩:=bu ch {ch p0} iV (convex_singleton _)
  (iZ.mpr hp) (singleton_nonempty _)
 rw[<- v] at d hP_top
 have n (k:ℕ) (hk:0 < k) (hne:k ≠ 4):Subsingleton (ag M ∅ k):=
  (av e k).toEquiv.subsingleton_congr.mpr
   (bS 4 k (by omega) hk hne)
 obtain⟨hS4_top⟩:=cL 4 (by omega)
 let l:ag M ∅ 4 ≃ₗ[ℤ] ℤ:=(av e 4).trans hS4_top;obtain⟨αM,hgen⟩:=eb h1 p0
 let j:=J (ContinuousMap.id M) (by simp:ContinuousMap.id M '' ∅⊆P) 4
 have q:Surjective j:=fun y=>by obtain⟨c,rfl⟩:=hgen y;exact⟨c•αM,by simp[j]⟩
 have s:Injective j:=by
  let φ:ℤ →ₗ[ℤ] ℤ:=hP_top.toLinearMap.comp (j.comp l.symm.toLinearMap)
  have hφ_surj:Surjective φ:=hP_top.surjective.comp (q.comp l.symm.surjective);obtain⟨a,ha⟩:=hφ_surj 1
  have A:φ 1=1∨φ 1=-1:=by
   have B:a*φ 1=1:=by
    calc a*φ 1=a•φ 1:=(jm a (φ 1)).symm
      _ =φ (a•1):=(jq φ a (1:ℤ)).symm
      _ =φ a:=by rw[smul_eq_mul,mul_one]
      _ =1:=ha
   rcases Int.eq_one_or_neg_one_of_mul_eq_one' B with ⟨_,h1⟩ | ⟨_,hm1⟩
   . exact jH h1
   . exact jI hm1
  have hφ_inj:Injective φ:=fun x y hxy=>by
   have r:(x-y)*φ 1=0:=by
    calc (x-y)*φ 1=(x-y)•φ 1:=(jm (x-y) (φ 1)).symm
      _ =φ ((x-y)•1):=(jq φ (x-y) (1:ℤ)).symm
      _ =φ (x-y):=by rw[smul_eq_mul,mul_one]
      _ =0:=by rw[map_sub,hxy,sub_self]
   rcases A with h1' | hm1
   . rw[h1'] at r;linarith
   . rw[hm1] at r;linarith
  intro x y hxy
  exact l.injective (hφ_inj (by simp[φ,hxy]))
 intro k;refine (av D (k+1)).toEquiv.subsingleton_congr.mp ?_
 refine subsingleton_iff_forall_eq 0 |>.mpr fun α=>?_
 by_cases h3:k+1=3
 . have E:k=2:=by omega
   subst E
   obtain⟨β,hβ⟩:=(bR P 3 α).mp ((n 3 (by omega) (by omega)).elim _ 0)
   obtain⟨γ,hγ⟩:=q β;rw[<- hβ,<- hγ,(cg P 3 _).mpr ⟨γ,rfl⟩]
 . by_cases h4:k+1=4
   . have F:k=3:=by omega
     subst F
     have h0:J (aN P) (by simp) 4 α=0:=s (by
      rw[map_zero];exact ((et P 4 _).mpr ⟨α,rfl⟩))
     obtain⟨β,hβ⟩:=(bR P 4 α).mp h0
     rw[<- hβ,(d 5 (by omega)).elim β 0,map_zero]
   . obtain⟨β,hβ⟩:=(bR P (k+1) α).mp ((n (k+1) (by omega) h4).elim _ 0)
     rw[<- hβ,(d (k+2) (by omega)).elim β 0,map_zero]
def az:∀(k:ℕ),aq k->(Fin (k+1)->ℝ)
 | 0,_ =>fun _ =>1
 | k+1,t=>cons (t 0:ℝ) (fun i=>(1-(t 0:ℝ))*az k (fun j=>t j.succ) i)
lemma cj:∀(k:ℕ) (t:aq k) (i:Fin (k+1)),0<=az k t i
 | 0,_,_ =>by simp[az]
 | k+1,t,i=>Fin.cases (t 0).2.1 (fun l=>jg (i6.mpr (t 0).2.2) (cj k _ l)) i
lemma dA:∀(k:ℕ) (t:aq k),∑ i:Fin (k+1),az k t i=1
 | 0,_ =>by simp[az]
 | k+1,t=>by
  rw[sum_univ_succ];simp only[az,cons_zero,cons_succ,<- mul_sum,dA k _];ring
def ab (k:ℕ):C(aq k,stdSimplex ℝ (Fin (k+1))) where
 toFun t:=⟨az k t,cj k t,dA k t⟩
 continuous_toFun:=by
  refine ii ?_ _
  induction k with
  | zero=>exact h6
  | succ k ih =>
   refine ia fun i=>Fin.cases (hZ.comp (h7 0)) (fun l=>?_) i
   have h0:Continuous (fun t:aq (k+1)=>1-(t 0:ℝ)):=h6.sub (hZ.comp (h7 0))
   have ht:Continuous (fun t:aq (k+1)=>fun j:Fin k=>t j.succ):=ia fun j=>h7 j.succ
   exact h0.mul (((h7 l).comp (ih.comp ht)))
lemma bx:∀(k:ℕ),Surjective (ab k)
 | 0,x=>⟨Fin.elim0,ip (funext fun i=>by
  have:i=0:=eq_zero i;subst this
  have :=x.2.2;simp at this;simpa[ab,az] using this.symm)⟩
 | k+1,x=>by
  have c:x.val 0∈unitInterval:=⟨x.2.1 0,by
   calc x.val 0<=∑ i:Fin (k+1+1),x.val i:=Finset.single_le_sum (fun i _ =>x.2.1 i) (g9 0)
     _ =1:=x.2.2⟩
  by_cases h1:x.val 0=1
  . refine⟨fun _ =>1,ip (funext fun i=>Fin.cases (by simp[ab,az,h1]) (fun l=>?_) i)⟩
    have n:∑ r:Fin (k+1),x.val r.succ=0:=by have :=x.2.2;rw[sum_univ_succ,h1] at this;linarith
    have q:x.val l.succ=0:=iF
     (by rw[<- n];exact Finset.single_le_sum (fun r _ =>x.2.1 r.succ) (g9 l)) (x.2.1 l.succ)
    simp[ab,az,q]
  . have d:0 < 1-x.val 0:=sub_pos.mpr (lt_of_le_of_ne c.2 h1)
    let y:stdSimplex ℝ (Fin (k+1)):=
     ⟨fun l=>x.val l.succ/(1-x.val 0),
      fun l=>jh (x.2.1 l.succ) (jw d),
      by rw[<- Finset.sum_div];have :=x.2.2;rw[sum_univ_succ] at this
         rw[show ∑ l:Fin (k+1),x.val l.succ=1-x.val 0 by linarith,div_self (ne_of_gt d)]⟩
    obtain⟨t',ht'⟩:=bx k y
    refine⟨cons ⟨x.val 0,c⟩ t',ip (funext fun i=>Fin.cases (by simp[ab,az]) (fun l=>?_) i)⟩
    have hl:az k t' l=x.val l.succ/(1-x.val 0):=ju (fun s=>s.val l) ht'
    simp[ab,az,hl,mul_div_cancel₀ _ (ne_of_gt d)]
lemma cn:∀ {k:ℕ} {t1 t2:aq k},
 ab k t1=ab k t2 ->
 (∀ i:Fin (k+1),0 < (ab k t1).val i) ->
 t1=t2
 | 0,t1,t2,_,_ =>funext fun i=>i.elim0
 | k+1,t1,t2,heq,hpos=>by
  have h0:t1 0=t2 0:=ip (ju (fun s=>s.val 0) heq)
  have c:0 < 1-(t1 0:ℝ):=by
   have hp1:0 < (ab (k+1) t1).val 1:=hpos 1;change 0 < (1-(t1 0:ℝ))*az k (fun j=>t1 j.succ) 0 at hp1
   by_contra hle;push Not at hle
   have h0':1-(t1 0:ℝ)=0:=iF hle (i6.mpr (t1 0).2.2);rw[h0',zero_mul] at hp1;exact lt_irrefl 0 hp1
  have n:ab k (fun j=>t1 j.succ)=ab k (fun j=>t2 j.succ):=by
   apply ip;funext l
   have hl:=ju (fun s=>s.val l.succ) heq
   simp only[ab,az,coe_mk,cons_succ,<- h0] at hl;exact mul_left_cancel₀ (jt c) hl
  have d:∀ l:Fin (k+1),0 < (ab k (fun j=>t1 j.succ)).val l:=fun l=>by
   have :=hpos l.succ;simp only[ab,az,coe_mk,cons_succ] at this;exact pos_of_mul_pos_right this (jw c)
  have q:=cn n d
  funext i;exact Fin.cases h0 (fun j=>jv q j) i
lemma a4 {k:ℕ} {t:aq k} (ht:t∈ar k) :
 ∃ i:Fin (k+1),(ab k t).val i=0:=by
 induction k with
 | zero=>obtain⟨i,_⟩:=ht;exact i.elim0
 | succ k ih =>
  obtain⟨j,hj⟩:=ht
  refine Fin.cases (motive:=fun j=>(t j:ℝ)=0∨(t j:ℝ)=1->∃ i:Fin (k+2),(ab (k+1) t).val i=0) ?_ ?_ j hj
  . rintro (h0 | h1)
    . exact⟨0,by change (t 0:ℝ)=0;exact h0⟩
    . exact⟨1,by change (1-(t 0:ℝ))*az k _ 0=0;rw[h1];ring⟩
  . intro l hl;obtain⟨i,hi⟩:=ih (t:=fun r=>t r.succ) ⟨l,hl⟩
    exact⟨i.succ,by change (1-(t 0:ℝ))*(ab k (fun r=>t r.succ)).val i=0;rw[hi,mul_zero]⟩
lemma dr {X:Type} [g5 X] {k:ℕ} {x0:X} (f:C(stdSimplex ℝ (Fin (k+1)),X)) (hf:∀ s,(∃ i,s.val i=0)->f s=x0) (A:aC ⟨f.comp (ab k),fun _ ht=>hf _ (a4 ht)⟩ (ax.const k x0)) :
 ∃ H:C(stdSimplex ℝ (Fin (k+1))×UI,X),
  (∀ s,H (s,0)=f s) ∧
  (∀ s,H (s,1)=x0) ∧
  (∀ s u,(∃ i,s.val i=0)->H (s,u)=x0):=by
 obtain⟨H,h0,h1,hb⟩:=A
 let q:aq k×UI->stdSimplex ℝ (Fin (k+1))×UI:=fun p=>(ab k p.1,p.2)
 have D:Continuous q:=(ab k).continuous.comp h8 |>.prodMk h9
 have B:Surjective q:=fun p=>by
  obtain⟨t,ht⟩:=bx k p.1;exact⟨(t,p.2),iq ht rfl⟩
 have hqm:Topology.IsQuotientMap q:=D.isClosedMap.isQuotientMap D B
 have v:∀ p1 p2,q p1=q p2->H p1=H p2:=fun p1 p2 heq=>by
  have ⟨hx,hs⟩:ab k p1.1=ab k p2.1∧p1.2=p2.2:=Prod.mk.inj heq
  by_cases hpos:∀ i:Fin (k+1),0 < (ab k p1.1).val i
  . have ht:=cn hx hpos
    exact ju H (iq ht hs)
  . push Not at hpos;obtain⟨i,hi⟩:=hpos
    have hz:(ab k p1.1).val i=0:=iF hi (cj k _ i)
    have hgt:∀(m:ℕ) (t:aq m),(∀ j,0 < (t j:ℝ)∧(t j:ℝ) < 1) ->
     ∀ r:Fin (m+1),0 < (ab m t).val r:=by
     intro m;induction m with
     | zero=>intro _ _ _;simp[ab,az]
     | succ m ihm=>intro t ht r;exact Fin.cases (ht 0).1 (fun l=>mul_pos (sub_pos.mpr (ht 0).2) (ihm _ (fun j=>ht j.succ) l)) r
    have c:∀ t:aq k,(ab k t).val i=0->t∈ar k:=fun t hzt=>by
     by_contra hnb
     have n:∀ j:Fin k,0 < (t j:ℝ)∧(t j:ℝ) < 1:=fun j =>
      ⟨lt_of_le_of_ne (t j).2.1 (fun h=>hnb ⟨j,jH h.symm⟩),lt_of_le_of_ne (t j).2.2 (fun h=>hnb ⟨j,jI h⟩)⟩
     linarith [hgt k t n i]
    rw[hb _ _ (c p1.1 hz),hb _ _ (c p2.1 (hx▸hz))]
 let Hbar:stdSimplex ℝ (Fin (k+1))×UI->X:=fun p=>H (B p).choose
 have hcomp (p:aq k×UI):Hbar (q p)=H p:=v _ _ (B (q p)).choose_spec
 have d:Continuous Hbar:=hqm.continuous_iff.mpr ((H.continuous).congr fun p=>(hcomp p).symm)
 refine⟨⟨Hbar,d⟩,?_,?_,?_⟩
 . intro s;obtain⟨t,ht⟩:=bx k s
   have hq0:q (t,0)=(s,0):=iq ht rfl;change Hbar (s,0)=f s;rw[<- hq0,hcomp (t,0),h0];simp[ht]
 . intro s;obtain⟨t,ht⟩:=bx k s
   have hq1:q (t,1)=(s,1):=iq ht rfl;change Hbar (s,1)=x0;rw[<- hq1,hcomp (t,1),h1];rfl
 . intro s u ⟨i,hi⟩;obtain⟨t,ht⟩:=bx k s
   have hbd:t∈ar k:=by
    by_contra hnb
    have n:∀ j:Fin k,0 < (t j:ℝ)∧(t j:ℝ) < 1:=fun j =>
     ⟨lt_of_le_of_ne (t j).2.1 (fun h=>hnb ⟨j,jH h.symm⟩),lt_of_le_of_ne (t j).2.2 (fun h=>hnb ⟨j,jI h⟩)⟩
    have hgt:∀(m:ℕ) (t:aq m),(∀ j,0 < (t j:ℝ)∧(t j:ℝ) < 1) ->
     ∀ r:Fin (m+1),0 < (ab m t).val r:=by
     intro m;induction m with
     | zero=>intro _ _ _;simp[ab,az]
     | succ m ihm=>intro t ht r;exact Fin.cases (ht 0).1 (fun l=>mul_pos (sub_pos.mpr (ht 0).2) (ihm _ (fun j=>ht j.succ) l)) r
    rw[<- ht] at hi;linarith [hgt k t n i]
   have E:q (t,u)=(s,u):=iq ht rfl;change Hbar (s,u)=x0;rw[<- E,hcomp (t,u),hb t u hbd]
def eg:(n:ℕ) -> {e:aq n ≃ₜ Δ n // ∀ t:aq n,t∈ar n↔∃ i:Fin (n+1),(e t).val i=0}
 | 0=>⟨{
  toFun:=fun _ =>vertex 0
  invFun:=fun _ =>Fin.elim0
  left_inv:=fun _ =>funext fun i=>i.elim0
  right_inv:=fun s=>ip (funext fun i=>by
   have:i=0:=eq_zero i;subst this
   have :=s.2.2;simp at this;simp[this])
  continuous_toFun:=h6
  continuous_invFun:=ia fun i=>i.elim0 },
  fun _ =>⟨fun ⟨i,_⟩=>i.elim0,fun ⟨i,hi⟩=>by have:i=0:=eq_zero i;subst this;simp[vertex] at hi⟩⟩
 | n+1=>by
  let m:=n+1
  let gC (w:Fin m->ℝ):ℝ:=Finset.univ.sup' ⟨0,g9 _⟩ (fun i=>2*|w i|)
  let gS (v:Fin (m+1)->ℝ):ℝ:=Finset.univ.sup' ⟨0,g9 _⟩ (fun i=>- ((m+1:ℕ):ℝ)*v i)
  let L (w:Fin m->ℝ):Fin (m+1)->ℝ:=snoc w (- ∑ i:Fin m,w i)
  let Linv (v:Fin (m+1)->ℝ):Fin m->ℝ:=fun i=>v i.castSucc
  have D (w:Fin m->ℝ):∑ i:Fin (m+1),L w i=0:=by rw[sum_univ_castSucc];simp[L]
  have B (w:Fin m->ℝ):Linv (L w)=w:=funext fun i=>by simp[Linv,L]
  have a1 (v:Fin (m+1)->ℝ) (hv:∑ i,v i=0):L (Linv v)=v:=funext fun i =>
   lastCases (by simp[L,Linv];rw[sum_univ_castSucc] at hv;linarith)
    (fun j=>by simp[L,Linv]) i
  have Z (w:Fin m->ℝ):0<=gC w:=
   jx (by positivity) (le_sup' (fun i:Fin m=>2*|w i|) (g9 0))
  have P {w:Fin m->ℝ} (hw:w ≠ 0):0 < gC w:=by
   have ⟨i,hi⟩:∃ i,w i ≠ 0:=by by_contra h;push Not at h;exact hw (funext h)
   exact jy (by positivity:0 < 2*|w i|) (le_sup' (fun j:Fin m=>2*|w j|) (g9 i))
  have l {v:Fin (m+1)->ℝ} (f0:∑ i,v i=0) (hv:v ≠ 0):0 < gS v:=by
   have ⟨i,hi⟩:∃ i,v i < 0:=by
    by_contra h;push Not at h
    have h0:∀ i,v i=0:=fun i=>iF
     (by have :=Finset.single_le_sum (fun j _ =>h j) (g9 i);linarith) (h i)
    exact hv (funext h0)
   have gp:0 < - ((m+1:ℕ):ℝ)*v i:=mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity)) hi
   exact jy gp (le_sup' (fun j:Fin (m+1)=>- ((m+1:ℕ):ℝ)*v j) (g9 i))
  have hgS_nn {v:Fin (m+1)->ℝ} (f0:∑ i,v i=0):0<=gS v:=by
   by_cases hv:v=0
   . subst hv;exact jx (by simp) (le_sup' (fun j:Fin (m+1)=>- ((m+1:ℕ):ℝ)*(0:ℝ)) (g9 0))
   . exact jw (l f0 hv)
  have I {c:ℝ} (hc:0<=c) (w:Fin m->ℝ):gC (c•w)=c*gC w:=
   iF (sup'_le _ _ fun i _ =>by
    simp only[Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hc]
    calc 2*(c*|w i|)=c*(2*|w i|):=by ring
      _ <=c*gC w:=mul_le_mul_of_nonneg_left (le_sup' (fun j:Fin m=>2*|w j|) (g9 i)) hc)
    (by obtain⟨i,_,hi⟩:=j9 ⟨0,g9 _⟩ (fun j:Fin m=>2*|w j|)
        rw[show gC w=2*|w i| from hi]
        refine jx ?_ (le_sup' (fun j:Fin m=>2*|(c•w) j|) (g9 i));simp[abs_mul,abs_of_nonneg hc];linarith)
  have K {c:ℝ} (hc:0<=c) (v:Fin (m+1)->ℝ):gS (c•v)=c*gS v:=
   iF (sup'_le _ _ fun i _ =>by
    simp only[Pi.smul_apply,smul_eq_mul]
    calc-((m+1:ℕ):ℝ)*(c*v i)=c*(- ((m+1:ℕ):ℝ)*v i):=by ring
      _ <=c*gS v:=mul_le_mul_of_nonneg_left (le_sup' (fun j:Fin (m+1)=>- ((m+1:ℕ):ℝ)*v j) (g9 i)) hc)
    (by obtain⟨i,_,hi⟩:=j9 ⟨0,g9 _⟩ (fun j:Fin (m+1)=>- ((m+1:ℕ):ℝ)*v j)
        rw[show gS v=- ((m+1:ℕ):ℝ)*v i from hi]
        refine jx ?_ (le_sup' (fun j:Fin (m+1)=>- ((m+1:ℕ):ℝ)*(c•v) j) (g9 i))
        simp;linarith)
  have X:Continuous gC:=Continuous.finset_sup'_apply _ fun i _ =>h6.mul (h7 i).abs
  have Y:Continuous gS:=Continuous.finset_sup'_apply _ fun i _ =>h6.mul (h7 i)
  have H:Continuous L:=ia fun i=>lastCases
   (motive:=fun i=>Continuous (fun w:Fin m->ℝ=>L w i))
   (by
    have h:Continuous (fun w:Fin m->ℝ=>- ∑ j:Fin m,w j):=(continuous_finsetSum (Finset.univ:Finset (Fin m)) fun j _ =>h7 j).neg
    simpa[L] using h)
   (fun j=>by simpa[L] using (h7 j:Continuous (fun w:Fin m->ℝ=>w j))) i
  let toF (t:aq m):Fin (m+1)->ℝ:=
   let w:Fin m->ℝ:=fun i=>(t i:ℝ)-1/2
   let v:Fin (m+1)->ℝ:=if w=0 then 0 else (gC w/gS (L w))•L w
   fun i=>1/((m+1:ℕ):ℝ)+v i
  let invF (s:Δ m):aq m:=
   let v:Fin (m+1)->ℝ:=fun i=>s.val i-1/((m+1:ℕ):ℝ)
   let w:Fin m->ℝ:=if v=0 then 0 else (gS v/gC (Linv v))•Linv v
   fun i=>ae (1/2+w i)
  have E (t:aq m):gC (fun i=>(t i:ℝ)-1/2)<=1:=sup'_le _ _ fun i _ =>by
   have ha:|(t i:ℝ)-1/2|<=1/2:=abs_le.mpr ⟨by linarith [(t i).2.1],by linarith [(t i).2.2]⟩
   linarith
  have O:gC (0:Fin m->ℝ)=0:=by
   refine iF (sup'_le _ _ fun i _ =>by simp)
    (jx (by simp) (le_sup' (fun j:Fin m=>2*|(0:Fin m->ℝ) j|) (g9 0)))
  have cp:gS (0:Fin (m+1)->ℝ)=0:=by
   refine iF (sup'_le _ _ fun i _ =>by simp)
    (jx (by simp) (le_sup' (fun j:Fin (m+1)=>- ((m+1:ℕ):ℝ)*(0:Fin (m+1)->ℝ) j) (g9 0)))
  have R:L 0=0:=funext fun i=>lastCases (by simp[L]) (fun _ =>by simp[L]) i
  have q (t:aq m):toF t∈stdSimplex ℝ (Fin (m+1)):=by
   let w:Fin m->ℝ:=fun i=>(t i:ℝ)-1/2
   have dU:gC w<=1:=E t
   have d:(0:ℝ) < (m+1:ℕ):=by positivity
   by_cases hw:w=0
   . refine⟨fun _ =>by dsimp only[toF];rw[show (fun i=>(t i:ℝ)-1/2)=0 from hw,if_pos rfl];simp only[Pi.zero_apply,add_zero];positivity,
      by dsimp only[toF];rw[show (fun i=>(t i:ℝ)-1/2)=0 from hw,if_pos rfl];simp only[Pi.zero_apply,add_zero,sum_const,Finset.card_fin,nsmul_eq_mul,one_div,cast_add,cast_one];exact mul_inv_cancel₀ (by positivity)⟩
   . have A:L w ≠ 0:=fun h=>hw (by rw[<- B w,h];rfl)
     have F:0 < gS (L w):=l (D w) A
     refine⟨fun i=>?_,?_⟩
     . have hi:- ((m+1:ℕ):ℝ)*L w i<=gS (L w):=le_sup' (fun j:Fin (m+1)=>- ((m+1:ℕ):ℝ)*L w j) (g9 i)
       have h1:(gC w/gS (L w))*(- ((m+1:ℕ):ℝ)*L w i)<=1:=by
        calc _ <=(gC w/gS (L w))*gS (L w):=mul_le_mul_of_nonneg_left hi (jh (Z w) (jw F))
          _ =gC w:=div_mul_cancel₀ _ (jt F)
          _ <=1:=dU
       dsimp only[toF];rw[show (fun i=>(t i:ℝ)-1/2)=w from rfl,if_neg hw];simp only[Pi.smul_apply,smul_eq_mul]
       have:0<=1-(gC w/gS (L w))*(- ((m+1:ℕ):ℝ)*L w i):=by linarith
       have heq:1/((m+1:ℕ):ℝ)+gC w/gS (L w)*L w i =
        (1-(gC w/gS (L w))*(- ((m+1:ℕ):ℝ)*L w i))/((m+1:ℕ):ℝ):=by
        field_simp[ne_of_gt d,ne_of_gt F];ring
       rw[heq];exact jh this (jw d)
     . dsimp only[toF];simp_rw[show (fun i=>(t i:ℝ)-1/2)=w from rfl,if_neg hw,Pi.smul_apply,smul_eq_mul];rw[sum_add_distrib,<- mul_sum,D w,mul_zero,add_zero,sum_const,Finset.card_fin,nsmul_eq_mul,one_div];exact mul_inv_cancel₀ (jt d)
  have a2 (t:aq m):t∈ar m↔∃ i:Fin (m+1),toF t i=0:=by
   let w:Fin m->ℝ:=fun i=>(t i:ℝ)-1/2
   have d:(0:ℝ) < (m+1:ℕ):=by positivity
   have dV:t∈ar m↔gC w=1:=by
    have hle:gC w<=1:=E t;constructor
    . rintro⟨i,hi⟩;refine iF hle ?_
      refine jx ?_ (le_sup' (fun j:Fin m=>2*|w j|) (g9 i));rcases hi with h0 | h1 <;> [simp[w,h0];simp[w,h1]] <;> norm_num
    . intro heq;obtain⟨i,_,hi⟩:=j9 ⟨0,g9 _⟩ (fun j:Fin m=>2*|w j|)
      have f1:|w i|=1/2:=by linarith
      refine⟨i,?_⟩;rcases eq_or_eq_neg_of_abs_eq f1 with h1 | h0
      . right;dsimp only[w] at h1;linarith
      . left;dsimp only[w] at h0;linarith
   rw[dV]
   by_cases hw:w=0
   . have hg0:gC w=0:=by rw[hw,O]
     constructor
     . intro h;linarith
     . rintro⟨i,hi⟩;dsimp only[toF] at hi;rw[show (fun i=>(t i:ℝ)-1/2)=w from rfl,if_pos hw] at hi
       simp only[Pi.zero_apply,add_zero] at hi;linarith [one_div_pos.mpr d]
   . have A:L w ≠ 0:=fun h=>hw (by rw[<- B w,h];rfl)
     have F:0 < gS (L w):=l (D w) A;constructor
     . intro h1;obtain⟨i,_,hi⟩:=j9 ⟨0,g9 _⟩ (fun j:Fin (m+1)=>- ((m+1:ℕ):ℝ)*L w j)
       refine⟨i,?_⟩;dsimp only[toF];rw[show (fun i=>(t i:ℝ)-1/2)=w from rfl,if_neg hw]
       simp only[Pi.smul_apply,smul_eq_mul,h1]
       have:gS (L w)=- ((m+1:ℕ):ℝ)*L w i:=hi
       have dX:L w i ≠ 0:=fun h=>by rw[h,mul_zero] at this;linarith [this,F]
       rw[this];field_simp[ne_of_gt d,dX];ring
     . rintro⟨i,hi⟩
       have h1:gC w/gS (L w)*(- ((m+1:ℕ):ℝ)*L w i)=1:=by
        dsimp only[toF] at hi;rw[show (fun i=>(t i:ℝ)-1/2)=w from rfl,if_neg hw] at hi;simp only[Pi.smul_apply,smul_eq_mul] at hi
        have e0:((m+1:ℕ):ℝ) ≠ 0:=jt d
        have cq:gS (L w) ≠ 0:=jt F
        have gq:((m+1:ℕ):ℝ)*gS (L w)*(1/((m+1:ℕ):ℝ)+gC w/gS (L w)*L w i)=0:=by rw[hi,mul_zero]
        have f2:((m+1:ℕ):ℝ)*gS (L w)*(1/((m+1:ℕ):ℝ)+gC w/gS (L w)*L w i) =
         gS (L w)+((m+1:ℕ):ℝ)*gC w*L w i:=by
         field_simp[e0,cq]
        have hzero:gS (L w)+((m+1:ℕ):ℝ)*gC w*L w i=0:=f2.symm.trans gq
        have hL:gC w/gS (L w)*(- ((m+1:ℕ):ℝ)*L w i)=- (((m+1:ℕ):ℝ)*gC w*L w i)/gS (L w):=by field_simp[cq]
        rw[hL,div_eq_one_iff_eq cq];linarith
       have hge:1<=gC w:=by
        calc 1=gC w/gS (L w)*(- ((m+1:ℕ):ℝ)*L w i):=h1.symm
          _ <=gC w/gS (L w)*gS (L w):=mul_le_mul_of_nonneg_left (le_sup' (fun j:Fin (m+1)=>- ((m+1:ℕ):ℝ)*L w j) (g9 i)) (jh (Z w) (jw F))
          _ =gC w:=div_mul_cancel₀ _ (jt F)
       exact iF (E t) hge
  have bU:Continuous toF:=by
   have bV:IsCompact {w:Fin m->ℝ | gC w=1}:=
    (isCompact_univ_pi fun _ =>isCompact_Icc (a:=(-1/2:ℝ)) (b:=1/2)).of_isClosed_subset
     (iT X h6) fun w hw i _ =>by
      have:2*|w i|<=1:=hw▸le_sup' (fun j:Fin m=>2*|w j|) (g9 i)
      exact⟨by linarith [neg_le_of_abs_le (show |w i|<=1/2 by linarith)],by linarith [le_of_abs_le (show |w i|<=1/2 by linarith)]⟩
   have c0:({w:Fin m->ℝ | gC w=1}).Nonempty:=
    ⟨fun _ =>1/2,iF (sup'_le _ _ fun _ _ =>by norm_num)
     (jx (by norm_num) (le_sup' (fun _:Fin m=>2*|(1/2:ℝ)|) (g9 0)))⟩
   obtain⟨w0,hw0,hmin⟩:=bV.exists_isMinOn c0 (Y.comp H).continuousOn
   have hLw₀_ne:L w0 ≠ 0:=fun h=>by
    have gu:w0=0:=by rw[<- B w0,h];rfl
    have:gC w0=0:=by rw[gu,O]
    have hw1:gC w0=1:=hw0;linarith
   let c:=gS (L w0)
   have aU:0 < c:=l (D w0) hLw₀_ne
   have T (w:Fin m->ℝ):c*gC w<=gS (L w):=by
    by_cases hw:w=0
    . subst hw;rw[O,R,cp,mul_zero]
    . have hp:=P hw
      have h1:c<=gS (L ((gC w)⁻¹•w)):=hmin (by change gC ((gC w)⁻¹•w)=1;rw[I (inv_nonneg.mpr (le_of_lt hp)),inv_mul_cancel₀ (ne_of_gt hp)])
      have e1:L ((gC w)⁻¹•w)=(gC w)⁻¹•L w:=funext fun i =>
       lastCases (by simp[L,mul_sum]) (fun j=>by simp[L]) i
      rw[e1,K (inv_nonneg.mpr (le_of_lt hp))] at h1
      have :=mul_le_mul_of_nonneg_left h1 (jw hp);rwa[<- mul_assoc,mul_inv_cancel₀ (ne_of_gt hp),one_mul,mul_comm] at this
   rw[continuous_iff_continuousAt];intro t
   let w:Fin m->ℝ:=fun i=>(t i:ℝ)-1/2
   by_cases hw:w=0
   ·
    rw[Metric.continuousAt_iff];intro ε hε
    have hLc:Continuous (fun t':aq m=>L (fun i=>(t' i:ℝ)-1/2)):=H.comp (ia fun i=>(hZ.comp (h7 i)).sub h6)
    obtain⟨δ,hδ,hsub⟩:=Metric.continuousAt_iff.mp (hLc.continuousAt (x:=t)) (c*ε) (mul_pos aU hε)
    refine⟨δ,hδ,fun t' ht'=>?_⟩
    have gr:‖L (fun i=>(t' i:ℝ)-1/2)‖ < c*ε:=by
     have :=hsub ht';rw[dist_eq_norm] at this;rw[show (fun i=>(t i:ℝ)-1/2)=0 from hw,R,sub_zero] at this
     exact this
    have e2:toF t=fun _ =>1/((m+1:ℕ):ℝ):=funext fun _ =>by dsimp only[toF];rw[show (fun i=>(t i:ℝ)-1/2)=w from rfl,if_pos hw];simp
    rw[dist_pi_lt_iff hε];intro i;rw[e2]
    let w':Fin m->ℝ:=fun j=>(t' j:ℝ)-1/2
    show |toF t' i-1/((m+1:ℕ):ℝ)| < ε;dsimp only[toF];rw[show (fun i=>(t' i:ℝ)-1/2)=w' from rfl];split_ifs with hw'
    . simpa using hε
    . have b1:0 < gS (L w'):=l (D w') (fun h=>hw' (by rw[<- B w',h];rfl))
      have gn:gC w' / gS (L w')<=1/c:=(div_le_div_iff₀ b1 aU).mpr (by linarith [T w'])
      have gv:|L w' i|<=‖L w'‖:=by simpa[kq] using norm_le_pi_norm (L w') i
      change |1/((m+1:ℕ):ℝ)+gC w' / gS (L w')*L w' i-1/((m+1:ℕ):ℝ)| < ε;rw[add_sub_cancel_left,abs_mul,abs_of_nonneg (div_nonneg (Z w') (le_of_lt b1))]
      calc gC w' / gS (L w')*|L w' i|<=(1/c)*‖L w'‖:=
            mul_le_mul gn gv (jB _) (by positivity)
        _ < (1/c)*(c*ε):=mul_lt_mul_of_pos_left gr (by positivity)
        _ =ε:=by field_simp[ne_of_gt aU]
   . have A:L w ≠ 0:=fun h=>hw (by rw[<- B w,h];rfl)
     have gb:IsOpen {t':aq m | (fun i=>(t' i:ℝ)-1/2) ≠ 0}:=isOpen_ne_fun (ia fun i=>(hZ.comp (h7 i)).sub h6) h6
     have fR:ContinuousAt (fun t':aq m =>
      let w':Fin m->ℝ:=fun i=>(t' i:ℝ)-1/2
      fun i=>1/((m+1:ℕ):ℝ)+(gC w' / gS (L w'))*L w' i) t:=by
      have go:Continuous (fun t':aq m=>fun i=>(t' i:ℝ)-1/2):=ia fun i=>(hZ.comp (h7 i)).sub h6
      refine continuousAt_pi.mpr fun i=>continuousAt_const.add ?_
      exact ((X.comp go).continuousAt.div ((Y.comp (H.comp go)).continuousAt)
       (jt (l (D w) A))).mul (((h7 i).comp (H.comp go)).continuousAt)
     exact fR.congr (Filter.eventually_of_mem (gb.mem_nhds hw) fun t' ht'=>by funext i;dsimp only[toF];rw[if_neg ht'];rfl)
  have gs:Bijective (fun t:aq m=>(⟨toF t,q t⟩:Δ m)):=by
   have gl (t:aq m):invF ⟨toF t,q t⟩=t:=by
    let w:Fin m->ℝ:=fun i=>(t i:ℝ)-1/2
    by_cases hw:w=0
    . funext i;apply ip;have:(t i:ℝ)=1/2:=i7.mp (jv hw i)
      have eL:toF t=fun _ =>1/((m+1:ℕ):ℝ):=funext fun _ =>by dsimp only[toF];rw[show (fun i=>(t i:ℝ)-1/2)=w from rfl,if_pos hw];simp
      have hv0:(fun j=>toF t j-1/((m+1:ℕ):ℝ))=0:=funext fun j=>by rw[eL,sub_self];rfl
      have eR:invF ⟨toF t,q t⟩ i=ae (1/2+0):=by dsimp only[invF];rw[if_pos hv0];rfl
      rw[eR];change (ae (1/2+0):ℝ)=(t i:ℝ)
      rw[add_zero,i3 (by norm_num:(0:ℝ)<=1/2) (by norm_num:(1/2:ℝ)<=1),this]
    . have A:L w ≠ 0:=fun h=>hw (by rw[<- B w,h];rfl)
      have b1:0 < gS (L w):=l (D w) A
      have b2:0 < gC w:=P hw
      have hv:(fun i=>toF t i-1/((m+1:ℕ):ℝ))=(gC w/gS (L w))•L w:=by funext i;dsimp only[toF];rw[show (fun i=>(t i:ℝ)-1/2)=w from rfl,if_neg hw];simp
      have gm:(fun i=>toF t i-1/((m+1:ℕ):ℝ)) ≠ 0:=by rw[hv];exact smul_ne_zero (jt (div_pos b2 b1)) A
      funext i;apply ip;dsimp only[invF];rw[if_neg gm,hv];rw[K (div_nonneg (le_of_lt b2) (le_of_lt b1))]
      have gw:Linv ((gC w/gS (L w))•L w)=(gC w/gS (L w))•w:=funext fun j=>by change (gC w/gS (L w))*L w j.castSucc=(gC w/gS (L w))*w j;simp[L]
      rw[gw,I (div_nonneg (le_of_lt b2) (le_of_lt b1))]
      have hsc:gC w/gS (L w)*gS (L w)/(gC w/gS (L w)*gC w)*(gC w/gS (L w)*w i)=w i:=by field_simp[ne_of_gt b2,ne_of_gt b1]
      change (ae (1/2+gC w/gS (L w)*gS (L w)/(gC w/gS (L w)*gC w)*(gC w/gS (L w)*w i)):ℝ)=(t i:ℝ)
      exact (ju (fun r=>(ae (1/2+r):ℝ)) hsc).trans (by
       rw[show 1/2+w i=(t i:ℝ) by dsimp[w];ring,clampI_of_mem (t i).2.1 (t i).2.2])
   have eV (s:Δ m):(⟨toF (invF s),q _⟩:Δ m)=s:=by
    let v:Fin (m+1)->ℝ:=fun i=>s.val i-1/((m+1:ℕ):ℝ)
    have aV:∑ i,v i=0:=by
     have d:(0:ℝ) < (m+1:ℕ):=by positivity
     rw[sum_sub_distrib,s.2.2];simp only[sum_const,Finset.card_fin,nsmul_eq_mul,one_div];rw[mul_inv_cancel₀ (ne_of_gt d),sub_self]
    by_cases hv:v=0
    . apply ip;funext i
      have gx:s.val i=1/((m+1:ℕ):ℝ):=i7.mp (jv hv i);dsimp only[toF,invF];rw[show (fun i=>s.val i-1/((m+1:ℕ):ℝ))=v from rfl,if_pos hv]
      rw[if_pos (funext fun _ =>by change (ae (1/2+0):ℝ)-1/2=0;norm_num [ae])]
      simp[gx]
    . have b1:0 < gS v:=l aV hv
      have cU:Linv v ≠ 0:=fun h=>hv (by rw[<- a1 v aV,h,R])
      have b2:0 < gC (Linv v):=P cU
      have cV (i:Fin m):0<=1/2+gS v/gC (Linv v)*Linv v i∧1/2+gS v/gC (Linv v)*Linv v i<=1:=by
       have eU:gS v<=1:=sup'_le _ _ fun j _ =>by
        have d:(0:ℝ) < (m+1:ℕ):=by positivity
        dsimp only[v];have h0:0<=s.val j:=s.2.1 j
        have heq:-((m+1:ℕ):ℝ)*(s.val j-1/((m+1:ℕ):ℝ))=1-((m+1:ℕ):ℝ)*s.val j:=by field_simp[ne_of_gt d];ring
        rw[heq];nlinarith
       have f1:2*|Linv v i|<=gC (Linv v):=le_sup' (fun j:Fin m=>2*|Linv v j|) (g9 i)
       have T:|gS v/gC (Linv v)*Linv v i|<=1/2:=by
        rw[abs_mul,abs_of_nonneg (div_nonneg (le_of_lt b1) (le_of_lt b2))]
        calc gS v/gC (Linv v)*|Linv v i|<=(1/gC (Linv v))*(gC (Linv v)/2):=
              mul_le_mul (div_le_div_of_nonneg_right eU (jw b2)) (by linarith) (jB _) (by positivity)
          _ =1/2:=by field_simp[ne_of_gt b2]
       exact⟨by linarith [neg_le_of_abs_le T],by linarith [le_of_abs_le T]⟩
      have c1:(fun i:Fin m=>(invF s i:ℝ)-1/2)=(gS v/gC (Linv v))•Linv v:=funext fun i=>by dsimp only[invF];rw[if_neg hv,Pi.smul_apply,smul_eq_mul,clampI_of_mem (cV i).1 (cV i).2];ring
      have fS:(fun i:Fin m=>(invF s i:ℝ)-1/2) ≠ 0:=by rw[c1];exact smul_ne_zero (jt (div_pos b1 b2)) cU
      apply ip;funext i;dsimp only[toF];rw[if_neg fS,c1];rw[I (div_nonneg (le_of_lt b1) (le_of_lt b2))]
      have gy:L ((gS v/gC (Linv v))•Linv v)=(gS v/gC (Linv v))•v:=by
       have:L ((gS v/gC (Linv v))•Linv v)=(gS v/gC (Linv v))•L (Linv v):=funext fun j =>
        lastCases (by simp[L,mul_sum]) (fun _ =>by simp[L]) j
       rw[this,a1 v aV]
      rw[gy,K (div_nonneg (le_of_lt b1) (le_of_lt b2))];simp only[Pi.smul_apply,smul_eq_mul]
      have hsc:gS v/gC (Linv v)*gC (Linv v)/(gS v/gC (Linv v)*gS v)*(gS v/gC (Linv v)*v i)=v i:=by field_simp[ne_of_gt b2,ne_of_gt b1]
      rw[hsc];dsimp only[v];ring
   exact⟨Function.LeftInverse.injective gl,fun s=>⟨invF s,eV s⟩⟩
  let eqv:aq m ≃ Δ m:=Equiv.ofBijective (fun t=>⟨toF t,q t⟩) gs
  exact⟨(bU.subtype_mk q).homeoOfEquivCompactToT2 (f:=eqv),a2⟩
lemma continuous_finset_sup' {α ι:Type*} [g5 α] {s:Finset ι} (hs:s.Nonempty) {f:ι->α->ℝ} (hf:∀ i∈s,Continuous (f i)) :
 Continuous (fun a=>s.sup' hs (fun i=>f i a)):=by
 classical
 induction s using kb with
 | empty=>exact (Finset.not_nonempty_empty hs).elim
 | @insert i t hi ih =>
  by_cases ht:t.Nonempty
  . have:(fun a=>(insert i t).sup' hs (fun j=>f j a))=fun a=>max (f i a) (t.sup' ht (fun j=>f j a)):=by funext a;exact Finset.sup'_insert ht _
    rw[this];exact (hf i (kk i t)).max (ih ht fun j hj=>hf j (Finset.mem_insert_of_mem hj))
  . rw[Finset.not_nonempty_iff_eq_empty] at ht;subst ht
    simpa using hf i (kk i ∅)
def cW (n:ℕ):C(Δ n×UI,Δ n×UI):=
 let μ (p:Δ n×UI):ℝ:=
  max (1-(p.2:ℝ)/2)
   (Finset.univ.sup' ⟨⟨0,succ_pos n⟩,g9 _⟩ (fun i:Fin (n+1)=>1-((n+1:ℕ):ℝ)*p.1.val i))
 have hμ_ge (p:Δ n×UI):(1:ℝ)/2<=μ p:=jx (by linarith [p.2.2.2]) (le_max_left _ _)
 have hμ_le (p:Δ n×UI):μ p<=1:=max_le (by linarith [p.2.2.1]) <|
  sup'_le _ _ fun i _ =>by nlinarith [p.1.2.1 i]
 have hμ_c:Continuous μ:=
  (h6.sub ((hZ.comp h9).div_const 2)).max
   (continuous_finset_sup' _ fun i _ =>h6.sub (h6.mul ((h7 i).comp (hZ.comp h8))))
 let rFun (p:Δ n×UI):(Fin (n+1)->ℝ)×ℝ:=(fun i=>(1/((n+1:ℕ):ℝ))+(μ p)⁻¹*(p.1.val i-1/((n+1:ℕ):ℝ)),2-(μ p)⁻¹*(2-(p.2:ℝ)))
 have c:(0:ℝ) < (n+1:ℕ):=by positivity
 have q (p:Δ n×UI) (i:Fin (n+1)):0<=(rFun p).1 i:=by
  have hμp:0 < μ p:=by linarith [hμ_ge p]
  have hi:1-((n+1:ℕ):ℝ)*p.1.val i<=μ p:=jx (le_sup' (fun j:Fin (n+1)=>1-((n+1:ℕ):ℝ)*p.1.val j) (g9 i)) (le_max_right _ _)
  have:0<=1-(1-((n+1:ℕ):ℝ)*p.1.val i) / μ p:=i6.mpr ((div_le_one hμp).mpr hi)
  have heq:(rFun p).1 i=(1-(1-((n+1:ℕ):ℝ)*p.1.val i) / μ p)/((n+1:ℕ):ℝ):=by dsimp only[rFun];field_simp[ne_of_gt hμp,ne_of_gt c];ring
  rw[heq];exact jh this (jw c)
 have d (p:Δ n×UI):∑ i:Fin (n+1),(rFun p).1 i=1:=by
  dsimp only[rFun];rw[sum_add_distrib,<- mul_sum,sum_sub_distrib,p.1.2.2];simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hne:((n+1:ℕ):ℝ) ≠ 0:=jt c;field_simp[hne];ring
 have l (p:Δ n×UI):(rFun p).2∈unitInterval:=by
  have hμp:0 < μ p:=by linarith [hμ_ge p]
  constructor
  . have h1:1-(p.2:ℝ)/2<=μ p:=le_max_left _ _
    have heq:(rFun p).2=2*(1-(1-(p.2:ℝ)/2) / μ p):=by dsimp only[rFun];field_simp[ne_of_gt hμp]
    rw[heq];exact jg (by norm_num) (i6.mpr ((div_le_one hμp).mpr h1))
  . have hinv:1<=(μ p)⁻¹:=(one_le_inv₀ hμp).mpr (hμ_le p)
    dsimp only[rFun];nlinarith [p.2.2.2]
 ⟨fun p=>(⟨(rFun p).1,q p,d p⟩,⟨(rFun p).2,l p⟩),
  ((ia fun i=>h6.add ((hμ_c.inv₀ fun p=>by linarith [hμ_ge p]).mul
   (((h7 i).comp (hZ.comp h8)).sub h6))).subtype_mk _).prodMk
   ((h6.sub ((hμ_c.inv₀ fun p=>by linarith [hμ_ge p]).mul
    (h6.sub (hZ.comp h9)))).subtype_mk _)⟩
lemma ec (n:ℕ) (p:Δ n×UI) : ((cW n p).2:ℝ)=0∨∃ i:Fin (n+1),(cW n p).1.val i=0:=by
 let μ:ℝ:=max (1-(p.2:ℝ)/2)
  (Finset.univ.sup' ⟨⟨0,succ_pos n⟩,g9 _⟩ (fun i:Fin (n+1)=>1-((n+1:ℕ):ℝ)*p.1.val i))
 have hμp:0 < μ:=jy (by norm_num:(0:ℝ) < 1/2)
  (jx (by linarith [p.2.2.2]) (le_max_left (1-(p.2:ℝ)/2) _))
 have c:(0:ℝ) < (n+1:ℕ):=by positivity
 rcases max_choice (1-(p.2:ℝ)/2)
  (Finset.univ.sup' ⟨⟨0,succ_pos n⟩,g9 _⟩ (fun i:Fin (n+1)=>1-((n+1:ℕ):ℝ)*p.1.val i)) with hL | hR
 . left;change 2 - μ⁻¹*(2-(p.2:ℝ))=0
   have hμeq:μ=1-(p.2:ℝ)/2:=hL
   have hne:2-(p.2:ℝ) ≠ 0:=by linarith [p.2.2.2]
   rw[hμeq,show 1-(p.2:ℝ)/2=(2-(p.2:ℝ))/2 by ring,inv_div];field_simp[hne];ring
 . obtain⟨i,_,hi⟩:=j9 ⟨⟨0,succ_pos n⟩,g9 _⟩
    (fun i:Fin (n+1)=>1-((n+1:ℕ):ℝ)*p.1.val i)
   right;refine⟨i,?_⟩;change 1/((n+1:ℕ):ℝ)+μ⁻¹*(p.1.val i-1/((n+1:ℕ):ℝ))=0
   have hμeq:μ=1-((n+1:ℕ):ℝ)*p.1.val i:=hR.trans hi
   have hne:1-((n+1:ℕ):ℝ)*p.1.val i ≠ 0:=jt (hμeq▸hμp);rw[hμeq];field_simp[ne_of_gt c,hne];ring
lemma di (n:ℕ) (p:Δ n×UI) (hp:(p.2:ℝ)=0∨∃ i:Fin (n+1),p.1.val i=0) :
 cW n p=p:=by
 let μ:ℝ:=max (1-(p.2:ℝ)/2)
  (Finset.univ.sup' ⟨⟨0,succ_pos n⟩,g9 _⟩ (fun i:Fin (n+1)=>1-((n+1:ℕ):ℝ)*p.1.val i))
 have hμ_eq:μ=1:=iF
  (max_le (by linarith [p.2.2.1]) (sup'_le _ _ fun i _ =>by nlinarith [p.1.2.1 i]))
  (by rcases hp with h0 | ⟨i,hi⟩
      . exact jx (by rw[h0];norm_num) (le_max_left _ _)
      . exact jx (jx (by rw[hi];norm_num)
         (le_sup' (fun j:Fin (n+1)=>1-((n+1:ℕ):ℝ)*p.1.val j) (g9 i))) (le_max_right _ _))
 ext
 . change 1/((n+1:ℕ):ℝ)+μ⁻¹*(p.1.val _-1/((n+1:ℕ):ℝ))=p.1.val _;rw[hμ_eq];ring
 . change 2 - μ⁻¹*(2-(p.2:ℝ))=(p.2:ℝ);rw[hμ_eq];ring
lemma cO {X:Type} [g5 X] {n:ℕ} (σ:C(Δ (n+1),X)) (Hf:Fin (n+2)->C(Δ n×UI,X)) (h0:∀ i s,Hf i (s,0)=bb i σ s) (B:∀(m:ℕ) (hm:n=m+1) (i j:Fin (m+2)),∀(_hij:i.val<=j.val) (s:Δ m) (t:UI),
  Hf (hm▸j.succ) (hm▸(@an m i s),t) =
  Hf (hm▸i.castSucc) (hm▸(@an m j s),t)) :
 ∃ H:C(Δ (n+1)×UI,X),
  (∀ s,H (s,0)=σ s) ∧
  (∀ i s t,H (an i s,t)=Hf i (s,t)):=by
 classical
 let g (p:Δ (n+1)×UI):X:=
  if (p.2:ℝ)=0 then σ p.1
  else if h:∃ i:Fin (n+2),p.1.val i=0 then
   let i:=h.choose
   let s:Δ n:=⟨fun r=>p.1.val (i.succAbove r),fun r=>p.1.2.1 _,by
    have :=p.1.2.2;rw[sum_univ_succAbove _ i,h.choose_spec,zero_add] at this;exact this⟩
   Hf i (s,p.2)
  else σ p.1
 have c (i:Fin (n+2)) (s:Δ n) (t:UI):g (an i s,t)=Hf i (s,t):=by
  have O:∀(a b:Fin (n+2)),a ≠ b->∀(p:Δ (n+1)) (ha:p.val a=0) (hb:p.val b=0),
   Hf a (⟨fun r=>p.val (a.succAbove r),fun _ =>p.2.1 _,by
    have :=p.2.2;rw[sum_univ_succAbove _ a,ha,zero_add] at this;exact this⟩,t) =
   Hf b (⟨fun r=>p.val (b.succAbove r),fun _ =>p.2.1 _,by
    have :=p.2.2;rw[sum_univ_succAbove _ b,hb,zero_add] at this;exact this⟩,t):=by
   intro a b hab p ha hb
   wlog hlt:a.val < b.val generalizing a b p ha hb
   . exact (this b a hab.symm p hb ha (by have:a.val ≠ b.val:=fun h=>hab (iA h);omega)).symm
   let sa:Δ n:=⟨fun r=>p.val (a.succAbove r),fun _ =>p.2.1 _,by
    have :=p.2.2;rw[sum_univ_succAbove _ a,ha,zero_add] at this;exact this⟩
   let sb:Δ n:=⟨fun r=>p.val (b.succAbove r),fun _ =>p.2.1 _,by
    have :=p.2.2;rw[sum_univ_succAbove _ b,hb,zero_add] at this;exact this⟩
   change Hf a (sa,t)=Hf b (sb,t)
   cases n with
   | zero =>
    have ha0:a=0:=iA (by have :=a.isLt;have :=b.isLt;simp only[val_zero];omega)
    have hb1:b=1:=iA (by have :=a.isLt;have :=b.isLt;simp only[val_one];omega)
    have Y:=p.2.2;rw[sum_univ_two,<- ha0,<- hb1,ha,hb] at Y;norm_num at Y
   | succ n' =>
    let a':Fin (n'+2):=⟨a.val,by have :=b.isLt;omega⟩
    let b':Fin (n'+2):=⟨b.val-1,by have :=b.isLt;omega⟩
    have d:a'.castSucc=a:=iA rfl
    have l:b'.succ=b:=iA (by simp only[val_succ,b'];omega)
    let P:Δ n':=⟨fun r=>p.val (b.succAbove (a'.succAbove r)),fun _ =>p.2.1 _,by
     have h1:∑ r:Fin (n'+2),p.val (b.succAbove r)=1:=by have :=p.2.2;rw[sum_univ_succAbove _ b,hb,zero_add] at this;exact this
     rw[<- h1,sum_univ_succAbove _ a']
     have hz:p.val (b.succAbove a')=0:=by
      rw[show b.succAbove a'=a from by
       rw[<- l,succAbove_of_castSucc_lt _ _ (by show a'.val < b'.val+1;simp only[a',b'];omega),d]]
      exact ha
     rw[hz,zero_add]⟩
    have E:sb=an a' P:=by
     apply ip;funext r;change p.val (b.succAbove r)=(stdSimplex.map (succAbove a') P).val r;rw[af]
     by_cases hra:r=a'
     . subst hra
       have hz:Finset.univ.filter (fun q=>a'.succAbove q=a')=∅:=by ext q;simp[succAbove_ne]
       rw[hz,Finset.sum_empty]
       rw[show b.succAbove a'=a from by
        rw[<- l,succAbove_of_castSucc_lt _ _ (by show a'.val < b'.val+1;simp only[a',b'];omega),d]]
       exact ha
     . obtain⟨q,rfl⟩:=ka hra
       have:Finset.univ.filter (fun q'=>a'.succAbove q'=a'.succAbove q)={q}:=by ext q';simp[(succAbove_right_injective (p:=a')).eq_iff]
       rw[this,sum_singleton]
    have F:sa=an b' P:=by
     apply ip;funext r;change p.val (a.succAbove r)=(stdSimplex.map (succAbove b') P).val r;rw[af]
     by_cases hrb:r=b'
     . subst hrb
       have hz:Finset.univ.filter (fun q=>b'.succAbove q=b')=∅:=by ext q;simp[succAbove_ne]
       rw[hz,Finset.sum_empty]
       rw[show a.succAbove b'=b from by
        rw[<- d,<- l,succAbove_of_le_castSucc _ _ (by show a'.val<=b'.val;simp only[a',b'];omega)]]
       exact hb
     . obtain⟨q,rfl⟩:=ka hrb
       have:Finset.univ.filter (fun q'=>b'.succAbove q'=b'.succAbove q)={q}:=by ext q';simp[(succAbove_right_injective (p:=b')).eq_iff]
       rw[this,sum_singleton]
       exact ju p.val (by
        rw[<- d,<- l]
        exact (co (by show a'.val<=b'.val;simp only[a',b'];omega) q).symm)
    rw[E,F,<- d,<- l]
    exact (B n' rfl a' b' (by show a'.val<=b'.val;simp only[a',b'];omega) P t).symm
  dsimp only[g];split_ifs with ht hzero
  . have:t=0:=ip ht;rw[this,h0];rfl
  . let j:=hzero.choose
    have v:(an i s).val j=0:=hzero.choose_spec
    by_cases hij:j=i
    . have R:∀(a b:Fin (n+2)),a=b->∀(p:Δ (n+1)) (ha:p.val a=0) (hb:p.val b=0),
       Hf a (⟨fun r=>p.val (a.succAbove r),fun _ =>p.2.1 _,by
        have :=p.2.2;rw[sum_univ_succAbove _ a,ha,zero_add] at this;exact this⟩,t) =
       Hf b (⟨fun r=>p.val (b.succAbove r),fun _ =>p.2.1 _,by
        have :=p.2.2;rw[sum_univ_succAbove _ b,hb,zero_add] at this;exact this⟩,t):=by
       intro a b hab p ha hb;subst hab;rfl
      have hi0:(an i s).val i=0:=by
       change (stdSimplex.map (succAbove i) s).val i=0;rw[af];exact jO fun r hr=>absurd (kj.mp hr).2 (kw i r)
      have I:=R j i hij (an i s) v hi0
      have A:(⟨fun r=>(an i s).val (i.succAbove r),fun _ =>(an i s).2.1 _,by
       have :=(an i s).2.2;rw[sum_univ_succAbove _ i,hi0,zero_add] at this;exact this⟩:Δ n)=s:=by
       apply ip;funext r;change (stdSimplex.map (succAbove i) s).val (i.succAbove r)=s.val r;rw[af]
       have:Finset.univ.filter (fun q:Fin (n+1)=>i.succAbove q=i.succAbove r)={r}:=by ext q;simp[(succAbove_right_injective (p:=i)).eq_iff]
       rw[this,sum_singleton]
      exact I.trans (by rw[A])
    . have hi0:(an i s).val i=0:=by
       change (stdSimplex.map (succAbove i) s).val i=0;rw[af];exact jO fun r hr=>absurd (kj.mp hr).2 (kw i r)
      have K:=O j i hij (an i s) v hi0
      have A:(⟨fun r=>(an i s).val (i.succAbove r),fun _ =>(an i s).2.1 _,by
       have :=(an i s).2.2;rw[sum_univ_succAbove _ i,hi0,zero_add] at this;exact this⟩:Δ n)=s:=by
       apply ip;funext r;change (stdSimplex.map (succAbove i) s).val (i.succAbove r)=s.val r;rw[af]
       have:Finset.univ.filter (fun q=>i.succAbove q=i.succAbove r)={r}:=by ext q;simp[(succAbove_right_injective (p:=i)).eq_iff]
       rw[this,sum_singleton]
      exact K.trans (by rw[A])
  . exact (hzero ⟨i,by
     change (stdSimplex.map (succAbove i) s).val i=0;rw[af];exact jO fun r hr=>absurd (kj.mp hr).2 (kw i r)⟩).elim
 let Horn:Set (Δ (n+1)×UI):={p | (p.2:ℝ)=0∨∃ i:Fin (n+2),p.1.val i=0}
 have D:ContinuousOn g Horn:=by
  have hc0:ContinuousOn g {p | (p.2:ℝ)=0}:=
   (σ.continuous.comp h8).continuousOn.congr fun p hp=>by
    have hp0:(p.2:ℝ)=0:=hp;change g p=σ p.1;dsimp only[g];rw[if_pos hp0]
  have aV (i:Fin (n+2)):ContinuousOn g {p | p.1.val i=0}:=by
   have Z:Continuous (fun p:↥{p:Δ (n+1)×UI | p.1.val i=0} =>
    ((⟨fun r=>p.val.1.val (i.succAbove r),fun _ =>p.val.1.2.1 _,by
     have :=p.val.1.2.2;rw[sum_univ_succAbove _ i,p.property,zero_add] at this;exact this⟩:Δ n),p.val.2)):=
    ((ia fun r=>show Continuous (fun p:↥{p:Δ (n+1)×UI | p.1.val i=0}=>p.val.1.val (i.succAbove r)) from
     (h7 (i.succAbove r)).comp (hZ.comp (h8.comp hZ))).subtype_mk _).prodMk
     (h9.comp hZ)
   rw[continuousOn_iff_continuous_domRestrict]
   exact ((Hf i).continuous.comp Z).congr fun p=>by
    dsimp only[comp_apply,Set.domRestrict_apply]
    have T:an i ⟨fun r=>p.val.1.val (i.succAbove r),fun _ =>p.val.1.2.1 _,by
     have :=p.val.1.2.2;rw[sum_univ_succAbove _ i,p.property,zero_add] at this;exact this⟩=p.val.1:=by
     apply ip;funext q
     by_cases hqi:q=i
     . have a1:p.val.1.val q=0:=by rw[hqi];exact p.property
       rw[a1];subst hqi;change (stdSimplex.map (succAbove q) _).val q=0;rw[af];exact jO fun r hr=>absurd (kj.mp hr).2 (kw q r)
     . obtain⟨r,rfl⟩:=ka hqi;change (stdSimplex.map (succAbove i) _).val (i.succAbove r)=p.val.1.val (i.succAbove r);rw[af]
       have:Finset.univ.filter (fun q'=>i.succAbove q'=i.succAbove r)={r}:=by ext q';simp[(succAbove_right_injective (p:=i)).eq_iff]
       rw[this,sum_singleton]
    exact (c i _ p.val.2).symm.trans (ju g (iq T rfl))
  have L (S:Finset (Fin (n+2))):ContinuousOn g ({p | (p.2:ℝ)=0}∪⋃ i∈S,{p | p.1.val i=0}):=by
   induction S using kb with
   | empty=>simpa using hc0
   | insert i S hi ih =>
    rw[Finset.set_biUnion_insert,<- union_assoc,union_right_comm];exact ih.union_of_isClosed (aV i)
     ((iT (hZ.comp h9) h6).union
      (isClosed_biUnion_finset fun j _ =>iT ((h7 j).comp (hZ.comp h8)) h6))
     (iT ((h7 i).comp (hZ.comp h8)) h6)
  have aU:({p:Δ (n+1)×UI | (p.2:ℝ)=0}∪⋃ i∈(Finset.univ:Finset (Fin (n+2))),{p | p.1.val i=0})=Horn:=by ext p;simp[Horn]
  rw[<- aU];exact L Finset.univ
 let H:C(Δ (n+1)×UI,X):=⟨fun p=>g (cW (n+1) p),D.comp_continuous (cW (n+1)).continuous (ec (n+1))⟩
 refine⟨H,fun s=>?_,fun i s t=>?_⟩
 . change g (cW (n+1) (s,0))=σ s;rw[di (n+1) (s,0) (Or.inl rfl)];simp[g]
 . change g (cW (n+1) (an i s,t))=Hf i (s,t)
   have hi0:(an i s).val i=0:=by
    change (stdSimplex.map (succAbove i) s).val i=0;rw[af];exact jO fun r hr=>absurd (kj.mp hr).2 (kw i r)
   rw[di (n+1) (an i s,t) (Or.inr ⟨i,hi0⟩)];exact c i s t
lemma bo {n:ℕ} (s:Δ (n+1)) (i:Fin (n+2)) (hi:s.val i=0) :
 ∃ r:Δ n,an i r=s:=by
 refine⟨⟨fun q=>s.val (i.succAbove q),fun _ =>s.2.1 _,by
  have :=s.2.2;rw[sum_univ_succAbove _ i,hi,zero_add] at this;exact this⟩,ip (funext fun q=>?_)⟩
 by_cases hqi:q=i
 . subst hqi
   have h0:(stdSimplex.map (succAbove q) (⟨fun q'=>s.val (q.succAbove q'),fun _ =>s.2.1 _,by
    have :=s.2.2;rw[sum_univ_succAbove _ q,hi,zero_add] at this;exact this⟩:Δ n)).val q=0:=by
    rw[af];exact jO fun r hr=>absurd (kj.mp hr).2 (kw q r)
   exact h0.trans hi.symm
 . obtain⟨r,rfl⟩:=ka hqi;change (stdSimplex.map (succAbove i) _).val (i.succAbove r)=s.val (i.succAbove r);rw[af]
   have:Finset.univ.filter (fun q'=>i.succAbove q'=i.succAbove r)={r}:=by ext q';simp[(succAbove_right_injective (p:=i)).eq_iff]
   rw[this,sum_singleton]
lemma dj {n:ℕ} (i:Fin (n+2)) (r:Δ n) (j:Fin (n+1)) : (an i r).val (i.succAbove j)=r.val j:=by
 change (stdSimplex.map (succAbove i) r).val (i.succAbove j)=r.val j;rw[af]
 have hf:Finset.univ.filter (fun q=>i.succAbove q=i.succAbove j)={j}:=by ext q;simp[(succAbove_right_injective (p:=i)).eq_iff]
 rw[hf,sum_singleton]
theorem fO {X:Type} [g5 X] {k:ℕ} (cq:∀ j:ℕ,j<=k+1->bt X (j+1)) (hH:Subsingleton (ag X ∅ (k+2))) (x0:X) (f:ax X (k+2) x0) :
 aC f (ax.const (k+2) x0):=by
 classical
 have dU (fS:C(Δ (k+2),X)) (cp:∀ s:Δ (k+2),(∃ i,s.val i=0)->fS s=x0) :
  aC ⟨fS.comp (ab (k+2)),fun _ ht=>cp _ (a4 ht)⟩
   (ax.const (k+2) x0):=by
  let c (n:ℕ):C(Δ n,X):=hh _ x0
  have R (i:Fin (k+3)):bb i fS=c (k+1):=it fun s=>cp (an i s) ⟨i,by
   change (stdSimplex.map (succAbove i) s).val i=0;rw[af];exact jO fun r hr=>absurd (kj.mp hr).2 (kw i r)⟩
  have dV (n:ℕ) (i:Fin (n+2)):bb i (c (n+1))=c n:=rfl
  let z:SC X (k+2):=single fS 1-single (c (k+2)) 1
  have hz:z∈bW X ∅ (k+2):=by
   change aF ∅ (ak (k+1) z)
   have:ak (k+1) z=0:=by simp only[z,map_sub,bdry_single,R,dV (k+1),sub_self]
   rw[this];exact aB ∅ _
  have hz0:ag.mk z hz=0:=hH.elim _ 0;rw[iz] at hz0;obtain⟨α,e,he,hαeq⟩:=hz0;rw[am he,add_zero] at hαeq
  have I:∀(m:ℕ),m<=k+1 ->
   ∃(H:∀ n:ℕ,n<=m->C(Δ n,X)->C(Δ n×UI,X)),
    (∀ n hn τ s,H n hn τ (s,0)=τ s) ∧
    (∀ n hn τ s,H n hn τ (s,1)=x0) ∧
    (∀ n hn s t,H n hn (c n) (s,t)=x0) ∧
    (∀ n hn τ (i:Fin (n+2)) s t,
     H (n+1) hn τ (an i s,t)=H n (kf hn) (bb i τ) (s,t)):=by
   intro m hm;induction m with
   | zero =>
    have eU (τ:C(Δ 0,X)):∃ γ:C(Δ 0×UI,X),
     (∀ s,γ (s,0)=τ s)∧(∀ s,γ (s,1)=x0)∧(τ=c 0->∀ s t,γ (s,t)=x0):=by
     by_cases hc:τ=c 0
     . subst hc;exact⟨hh _ x0,fun _ =>rfl,fun _ =>rfl,fun _ _ _ =>rfl⟩
     . let g:C(↥(ar 1),X):=
        ⟨fun t=>if (t.val 0:ℝ)=0 then τ (vertex 0) else x0,by
         have hc0:ContinuousOn (fun t:↥(ar 1)=>if (t.val 0:ℝ)=0 then τ (vertex 0) else x0) {t | (t.val 0:ℝ)=0}:=
          (h6 (y:=τ (vertex 0))).continuousOn.congr fun t ht=>by
           have ht0:(t.val 0:ℝ)=0:=ht;change (if (t.val 0:ℝ)=0 then τ (vertex 0) else x0)=τ (vertex 0)
           rw[if_pos ht0]
         have hc1:ContinuousOn (fun t:↥(ar 1)=>if (t.val 0:ℝ)=0 then τ (vertex 0) else x0) {t | (t.val 0:ℝ)=1}:=
          (h6 (y:=x0)).continuousOn.congr fun t ht=>by
           have ht1:(t.val 0:ℝ)=1:=ht;change (if (t.val 0:ℝ)=0 then τ (vertex 0) else x0)=x0
           rw[if_neg (by linarith)]
         have c1:({t:↥(ar 1) | (t.val 0:ℝ)=0}∪{t | (t.val 0:ℝ)=1})=univ:=by
          ext t;simp only[mem_union,mem_ofPred_eq,mem_univ,iff_true]
          obtain⟨j,hj⟩:=t.property;rwa[Subsingleton.elim j 0] at hj
         rw[<- continuousOn_univ,<- c1];exact hc0.union_of_isClosed hc1
          (iT (hZ.comp ((h7 (0:Fin 1)).comp hZ)) h6)
          (iT (hZ.comp ((h7 (0:Fin 1)).comp hZ)) h6)⟩
       obtain⟨G,hG⟩:=cq 0 (zero_le _) g
       refine⟨G.comp ⟨fun p _ =>p.2,ia fun _ =>h9⟩,?_,?_,fun h=>(hc h).elim⟩
       . intro s;rw[show s=vertex 0 from Subsingleton.elim _ _]
         simpa[g] using hG ⟨fun _ =>0,0,jH rfl⟩
       . intro s;simpa[g] using hG ⟨fun _ =>1,0,jI rfl⟩
    choose H0 h00 h01 h0c using eU
    exact⟨fun n hn=>match n,hn with | 0,_ =>H0,
     fun n hn=>match n,hn with | 0,_ =>h00,
     fun n hn=>match n,hn with | 0,_ =>h01,
     fun n hn=>match n,hn with | 0,_ =>fun s t=>h0c (c 0) rfl s t,
     fun n hn=>by omega⟩
   | succ m ih =>
    obtain⟨Hprev,hp0,hp1,hpc,hpface⟩:=ih (kf hm)
    have eV (τ:C(Δ (m+1),X)) :
     ∃ Hτ:C(Δ (m+1)×UI,X),
      (∀ s,Hτ (s,0)=τ s)∧(∀ s,Hτ (s,1)=x0) ∧
      (τ=c (m+1)->∀ s t,Hτ (s,t)=x0) ∧
      (∀ i s t,Hτ (an i s,t)=Hprev m le_rfl (bb i τ) (s,t)):=by
     by_cases hc:τ=c (m+1)
     . subst hc;exact⟨hh _ x0,fun _ =>rfl,fun _ =>rfl,fun _ _ _ =>rfl,
        fun i s t=>(hpc m le_rfl s t).symm⟩
     ·
      obtain⟨H0,hH0_0,hH0_f⟩:=cO τ (fun i=>Hprev m le_rfl (bb i τ))
       (fun i s=>hp0 m le_rfl (bb i τ) s)
       (fun m' hm i j hij s t=>by
        subst hm;rw[hpface m' le_rfl (bb j.succ τ) i s t,hpface m' le_rfl (bb i.castSucc τ) j s t,d2 τ hij])
      let e:=eg (m+1)
      let Bset:Set (Δ (m+1)×UI):={q | (q.2:ℝ)=0∨(q.2:ℝ)=1∨∃ i:Fin (m+2),q.1.val i=0}
      let Horn:Set (Δ (m+1)×UI):={q | (q.2:ℝ)=0∨∃ i:Fin (m+2),q.1.val i=0}
      have D (s:Δ (m+1)) (hs:∃ i:Fin (m+2),s.val i=0):H0 (s,1)=x0:=by
       obtain⟨i,hi⟩:=hs;obtain⟨r,rfl⟩:=bo s i hi;rw[hH0_f i r 1,hp1]
      let B (q:Δ (m+1)×UI):X:=if (q.2:ℝ)=1 then x0 else H0 q
      have T:IsClosed Horn:=
       (iT (hZ.comp h9) h6).union
        (by
         have:{q:Δ (m+1)×UI | ∃ i:Fin (m+2),q.1.val i=0}=⋃ i:Fin (m+2),{q | q.1.val i=0}:=by ext q;simp
         change IsClosed {q:Δ (m+1)×UI | ∃ i:Fin (m+2),q.1.val i=0};rw[this];exact isClosed_iUnion_of_finite fun i=>iT ((h7 i).comp (hZ.comp h8)) h6)
      have bU:IsClosed {q:Δ (m+1)×UI | (q.2:ℝ)=1}:=iT (hZ.comp h9) h6
      have Y:ContinuousOn B Bset:=by
       have c1:Horn∪{q:Δ (m+1)×UI | (q.2:ℝ)=1}=Bset:=by ext q;simp[Horn,Bset];tauto
       rw[<- c1]
       refine (H0.continuous.continuousOn.congr fun q hq=>?_).union_of_isClosed
        ((h6 (y:=x0)).continuousOn.congr fun q hq=>by
         have hq1:(q.2:ℝ)=1:=hq;change B q=x0;dsimp only[B];rw[if_pos hq1]) T bU
       dsimp only[B];split_ifs with h1
       . rcases hq with h0 | hs
         . exfalso;linarith
         . exact (D q.1 hs).symm |> fun e=>by rw[show q=(q.1,1) from Prod.ext rfl (Subtype.ext h1)];exact e
       . rfl
      let d:aq (m+2)->Δ (m+1)×UI:=fun p=>(e.val (Fin.init p),p (Fin.last (m+1)))
      have Z:Continuous d:=(e.val.continuous.comp (ia fun i=>h7 i.castSucc)).prodMk (h7 (Fin.last (m+1)))
      have aU:∀ p∈ar (m+2),d p∈Bset:=by
       rintro p ⟨j,hj⟩;refine lastCases
        (motive:=fun j=>((p j:ℝ)=0∨(p j:ℝ)=1)->d p∈Bset)
        (fun hj'=>by rcases hj' with h0 | h1 <;> [exact jH h0;exact jI (jH h1)])
        (fun l hj'=>jI (jI ((e.property (Fin.init p)).mp ⟨l,hj'⟩))) j hj
      let dX:C(↥(ar (m+2)),X):=⟨fun p=>B (d p.val),Y.comp_continuous (Z.comp hZ) (fun p=>aU p.val p.property)⟩
      obtain⟨G,hG⟩:=cq (m+1) hm dX
      let Hτ:C(Δ (m+1)×UI,X):=
       ⟨fun q=>G (snoc (e.val.symm q.1) q.2),
        G.continuous.comp (ia fun j=>lastCases
         (motive:=fun j=>Continuous (fun q:Δ (m+1)×UI=>snoc (α:=fun _ =>UI) (e.val.symm q.1) q.2 j))
         (by simpa[snoc_last] using (h9:Continuous (fun q:Δ (m+1)×UI=>q.2)))
         (fun l=>show Continuous (fun q:Δ (m+1)×UI=>snoc (α:=fun _ =>UI) (e.val.symm q.1) q.2 l.castSucc) from by
          convert (h7 l).comp (e.val.symm.continuous.comp h8) using 1
          funext q;exact jT _ _ l) j)⟩
      have hHτ_bdry (q:Δ (m+1)×UI) (hq:q∈Bset):Hτ q=B q:=by
       have fR:snoc (α:=fun _ =>UI) (e.val.symm q.1) q.2∈ar (m+2):=by
        rcases hq with h0 | h1 | hs
        . exact⟨Fin.last (m+1),jH (by simpa using h0)⟩
        . exact⟨Fin.last (m+1),jI (by simpa using h1)⟩
        . obtain⟨l,hl⟩:=(e.property (e.val.symm q.1)).mpr (by simpa using hs)
          exact⟨l.castSucc,by simpa using hl⟩
       have eL:d (snoc (α:=fun _ =>UI) (e.val.symm q.1) q.2)=q:=
        iq (by
         dsimp only[d]
         have e0:Fin.init (snoc (α:=fun _ =>UI) (e.val.symm q.1) q.2)=e.val.symm q.1:=by funext l;simp[Fin.init]
         rw[e0,e.val.apply_symm_apply]) (by dsimp only[d];rw[snoc_last])
       change G (snoc _ _)=B q;rw[hG ⟨_,fR⟩];change B (d _)=B q;rw[eL]
      refine⟨Hτ,?_,?_,fun h=>(hc h).elim,?_⟩
      . intro s;rw[hHτ_bdry (s,0) (Or.inl rfl)];dsimp only[B];rw[if_neg (by norm_num)];exact hH0_0 s
      . intro s;rw[hHτ_bdry (s,1) (Or.inr (Or.inl rfl))];simp[B]
      . intro i s t
        have hi0:(an i s).val i=0:=by
         change (stdSimplex.map (succAbove i) s).val i=0;rw[af];exact jO fun r hr=>absurd (kj.mp hr).2 (kw i r)
        rw[hHτ_bdry (an i s,t) (Or.inr (Or.inr ⟨i,hi0⟩))];dsimp only[B];split_ifs with h1
        . rw[show t=1 from Subtype.ext h1,hp1]
        . exact hH0_f i s t
    choose Hm hm0 hm1 hmc hmface using eV
    refine⟨fun n hn=>if h:n=m+1 then h▸Hm else Hprev n (by omega),?_,?_,?_,?_⟩
    . intro n hn τ s;dsimp only;split_ifs with h
      . subst h;exact hm0 τ s
      . exact hp0 n (by omega) τ s
    . intro n hn τ s;dsimp only;split_ifs with h
      . subst h;exact hm1 τ s
      . exact hp1 n (by omega) τ s
    . intro n hn s t;dsimp only;split_ifs with h
      . subst h;exact hmc _ rfl s t
      . exact hpc n (by omega) s t
    . intro n hn τ i s t;dsimp only;by_cases h1:n+1=m+1
      . have gb:n=m:=Nat.succ.inj h1
        subst gb;rw[dif_pos rfl,dif_neg (Nat.ne_of_lt (lt_succ_self n))];exact hmface τ i s t
      . have gb:n<=m:=by omega
        have hne:n ≠ m+1:=by omega
        rw[dif_neg h1,dif_neg hne]
        exact hpface n (Nat.lt_of_succ_le (by omega)) τ i s t
  obtain⟨H,hH0,hH1,hHc,hHface⟩:=I (k+1) le_rfl
  have cU (τ:C(Δ (k+2),X)) :
   ∃ Hτ:C(Δ (k+2)×UI,X),
    (∀ s,Hτ (s,0)=τ s) ∧
    (∀ i s t,Hτ (an i s,t)=H (k+1) le_rfl (bb i τ) (s,t)) ∧
    (τ=fS->∀ s t,Hτ (s,t)=fS s) ∧
    (τ=c (k+2)->∀ s t,Hτ (s,t)=x0):=by
   by_cases hf:τ=fS
   . rw[hf];refine⟨⟨fun p=>fS p.1,fS.continuous.comp h8⟩,fun _ =>rfl,?_,fun _ _ _ =>rfl,fun h s _ =>by rw[h];rfl⟩
     intro i s t;rw[R i,hHc (k+1) le_rfl s t]
     exact cp (an i s) ⟨i,by change (stdSimplex.map (succAbove i) s).val i=0;rw[af];exact jO fun r hr=>absurd (kj.mp hr).2 (kw i r)⟩
   . by_cases hc:τ=c (k+2)
     . rw[hc];refine⟨hh _ x0,fun _ =>rfl,fun i s t=>(hHc (k+1) le_rfl s t).symm,fun h=>(hf (hc.trans h)).elim,fun _ _ _ =>rfl⟩
     . obtain⟨Hτ,h0,hface⟩:=cO τ (fun i=>H (k+1) le_rfl (bb i τ))
        (fun i s=>hH0 (k+1) le_rfl (bb i τ) s)
        (fun m' hm i j hij s t=>by
         cases Nat.succ.inj hm
         rw[hHface k le_rfl (bb j.succ τ) i s t,hHface k le_rfl (bb i.castSucc τ) j s t,d2 τ hij])
       exact⟨Hτ,h0,hface,fun h=>(hf h).elim,fun h=>(hc h).elim⟩
  choose Htop hHtop0 hHtop_face hHtop_f hHtop_c using cU
  let Φtop (τ:C(Δ (k+2),X)):ax X (k+2) x0:=
   ⟨⟨fun t=>Htop τ (ab (k+2) t,1),(Htop τ).continuous.comp ((ab (k+2)).continuous.prodMk h6)⟩,
    fun t ht=>by
     obtain⟨i,hi⟩:=a4 ht
     have f0:∃ s:Δ (k+1),an i s=ab (k+2) t:=bo _ i hi
     obtain⟨s,hs⟩:=f0;change Htop τ (ab (k+2) t,1)=x0;rw[<- hs,hHtop_face τ i s 1,hH1]⟩
  let Ψ:SC X (k+2) →ₗ[ℤ] bI X (k+2) x0:=linearCombination ℤ fun τ=>bI.mk (Φtop τ)
  have hΨ_bdry (σ:C(Δ (k+3),X)):Ψ (ak (k+2) (single σ 1))=0:=by
   obtain⟨Hσ,hσ0,hσ_face⟩:=cO σ (fun i=>Htop (bb i σ))
    (fun i s=>hHtop0 (bb i σ) s)
    (fun m' hm i j hij s t=>by
     have gl:m'=k+1:=by omega
     subst gl;rw[hHtop_face (bb j.succ σ) i s t,hHtop_face (bb i.castSucc σ) j s t,d2 σ hij])
   let G:C(aq (k+3),X):=⟨fun t=>Hσ (ab (k+3) t,1),Hσ.continuous.comp ((ab (k+3)).continuous.prodMk h6)⟩
   have O:∀(n:ℕ) (t:aq n),
    (∃ i1 i2:Fin n,i1 ≠ i2∧((t i1:ℝ)=0∨(t i1:ℝ)=1)∧((t i2:ℝ)=0∨(t i2:ℝ)=1)) ->
    ∃ j1 j2:Fin (n+1),j1 ≠ j2∧(ab n t).val j1=0∧(ab n t).val j2=0:=by
    intro n;induction n with
    | zero=>rintro _ ⟨i1,_,_,_⟩;exact i1.elim0
    | succ n ih =>
     intro t ⟨i1,i2,hne,h1,h2⟩
     by_cases h0_eq0:(t 0:ℝ)=0
     . have bV:(fun r:Fin n=>t r.succ)∈ar n:=by
        by_cases hi1:i1=0
        . subst hi1;obtain⟨r,rfl⟩:=j8 hne.symm;exact⟨r,h2⟩
        . obtain⟨r,rfl⟩:=j8 hi1;exact⟨r,h1⟩
       obtain⟨j,hj⟩:=a4 bV
       exact⟨0,j.succ,(kC j).symm,
        by simp[ab,az,h0_eq0],
        by change (1-(t 0:ℝ))*(ab n (fun r=>t r.succ)).val j=0;rw[hj,mul_zero]⟩
     . by_cases h0_eq1:(t 0:ℝ)=1
       . have hn_pos:0 < n:=by
          by_contra hn0;have:n=0:=by omega
          subst this;exact hne (by rw[eq_zero i1,eq_zero i2])
         exact⟨⟨1,by omega⟩,⟨2,by omega⟩,by intro h;simp[Fin.ext_iff] at h,
          by change (1-(t 0:ℝ))*_ =0;rw[h0_eq1];ring,
          by change (1-(t 0:ℝ))*_ =0;rw[h0_eq1];ring⟩
       . have cV:i1 ≠ 0:=fun h=>by subst h;rcases h1 with h | h <;> contradiction
         have c0:i2 ≠ 0:=fun h=>by subst h;rcases h2 with h | h <;> contradiction
         obtain⟨r1,rfl⟩:=j8 cV;obtain⟨r2,rfl⟩:=j8 c0
         obtain⟨j1,j2,hjne,hj1,hj2⟩:=ih (fun r=>t r.succ)
          ⟨r1,r2,fun h=>hne (ju Fin.succ h),h1,h2⟩
         exact⟨j1.succ,j2.succ,fun h=>hjne (kA _ h),
          by change (1-(t 0:ℝ))*(ab n (fun r=>t r.succ)).val j1=0;rw[hj1,mul_zero],
          by change (1-(t 0:ℝ))*(ab n (fun r=>t r.succ)).val j2=0;rw[hj2,mul_zero]⟩
   have A:∀ t:aq (k+3),
    (∃ i1 i2:Fin (k+3),i1 ≠ i2∧((t i1:ℝ)=0∨(t i1:ℝ)=1)∧((t i2:ℝ)=0∨(t i2:ℝ)=1))->G t=x0:=by
    intro t ht;obtain⟨j1,j2,hjne,hj1,hj2⟩:=O (k+3) t ht
    let s:=ab (k+3) t;obtain⟨r,hr⟩:=bo s j1 hj1;obtain⟨j2',hj2'⟩:=ka hjne.symm
    have hr0:r.val j2'=0:=by
     have a1:=ju (fun x:Δ (k+3)=>x.val j2) hr
     rw[<- hj2',dj,hj2'] at a1;exact a1.trans hj2
    obtain⟨u,hu⟩:=bo r j2' hr0;change Hσ (s,1)=x0;rw[<- hr,hσ_face j1 r 1,<- hu,hHtop_face (bb j1 σ) j2' u 1,hH1]
   have hcb:=fd G A
   have E:∀(n:ℕ) (j:Fin (n+1)) (u:aq n),
    ab (n+1) (insertNth (α:=fun _ =>UI) j 0 u)=an j.castSucc (ab n u):=by
    intro n;induction n with
    | zero =>
     intro j u;have hj:j=0:=eq_zero j;subst hj;apply ip;funext i;refine Fin.cases ?_ (fun l=>?_) i
     . change (0:ℝ)=(stdSimplex.map (succAbove 0) (ab 0 u)).val 0
       rw[af,show Finset.univ.filter (fun q:Fin 1=>(succAbove (0:Fin 2)) q=0)=∅ by decide]
       simp
     . have:l=0:=eq_zero l;subst this
       change (1-(0:ℝ))*1=(stdSimplex.map (succAbove 0) (ab 0 u)).val 1
       rw[af,show Finset.univ.filter (fun q:Fin 1=>(succAbove (0:Fin 2)) q=1)={0} by decide]
       simp[ab,az]
    | succ n ih =>
     intro j u;refine Fin.cases ?_ ?_ j
     . apply ip;funext i;refine Fin.cases ?_ (fun l=>?_) i
       . change (insertNth (α:=fun _ =>UI) 0 0 u 0:ℝ)=(stdSimplex.map (succAbove 0) _).val 0;rw[insertNth_apply_same,af];simp[succAbove]
       . change (1-(insertNth (α:=fun _ =>UI) 0 0 u 0:ℝ))*az (n+1) (fun r=>insertNth (α:=fun _ =>UI) 0 0 u r.succ) l =
          (stdSimplex.map (succAbove 0) _).val l.succ
         rw[insertNth_apply_same,show (fun r:Fin (n+1)=>insertNth (α:=fun _ =>UI) 0 0 u r.succ)=u from
          funext fun r=>by simp]
         rw[af]
         have hf:Finset.univ.filter (fun q:Fin (n+2)=>(0:Fin (n+3)).succAbove q=l.succ)={l}:=by ext q;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Fin.succAbove_zero,Fin.succ_inj]
         rw[hf,sum_singleton];simp[ab]
     . intro j';apply ip;funext i;refine Fin.cases ?_ (fun l=>?_) i
       . change (insertNth (α:=fun _ =>UI) j'.succ 0 u 0:ℝ)=(stdSimplex.map (succAbove j'.succ.castSucc) _).val 0;rw[show (0:Fin (n+2))=j'.succ.succAbove 0 from (succAbove_of_castSucc_lt j'.succ 0 (Fin.succ_pos j')).symm,insertNth_apply_succAbove,af]
         have hf:Finset.univ.filter (fun q:Fin (n+2)=>j'.succ.castSucc.succAbove q=0)={0}:=by
          ext q;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
          constructor
          . intro h;by_cases hq:q=0
            . exact hq
            . exfalso;have hlt:(0:Fin (n+2)).val < q.val:=Nat.pos_of_ne_zero (fun hz=>hq (iA hz))
              have :=ju Fin.val h
              by_cases hc:q.castSucc < j'.succ.castSucc
              . rw[succAbove_of_castSucc_lt _ _ hc,val_castSucc] at this;change q.val=0 at this;omega
              . rw[succAbove_of_le_castSucc _ _ (le_of_not_gt hc),val_succ] at this;change q.val+1=0 at this;omega
          . rintro rfl;exact kx j'.succ.castSucc 0 (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_pos j'))
         rw[hf,sum_singleton];simp[ab,az]
       . change (1-(insertNth (α:=fun _ =>UI) j'.succ 0 u 0:ℝ)) *
          (ab (n+1) (fun r=>insertNth (α:=fun _ =>UI) j'.succ 0 u r.succ)).val l =
          (stdSimplex.map (succAbove j'.succ.castSucc) (ab (n+1) u)).val l.succ
         have ht0:insertNth (α:=fun _ =>UI) j'.succ 0 u 0=u 0:=by rw[show (0:Fin (n+2))=j'.succ.succAbove 0 from (succAbove_of_castSucc_lt j'.succ 0 (Fin.succ_pos j')).symm,insertNth_apply_succAbove]
         have a2:(fun r:Fin (n+1)=>insertNth (α:=fun _ =>UI) j'.succ 0 u r.succ) =
          insertNth (α:=fun _ =>UI) j' 0 (fun r:Fin n=>u r.succ):=by
          funext r;by_cases hr:r=j'
          . subst hr;simp[insertNth_apply_same]
          . obtain⟨q,rfl⟩:=ka hr;rw[insertNth_apply_succAbove]
            have eR:(j'.succAbove q).succ=j'.succ.succAbove q.succ:=by
             by_cases h1:q.castSucc < j'
             . rw[succAbove_of_castSucc_lt j' q h1,kx j'.succ q.succ (Fin.succ_lt_succ_iff.mpr h1)];rfl
             . rw[succAbove_of_le_castSucc j' q (le_of_not_gt h1),ky j'.succ q.succ (Fin.succ_le_succ_iff.mpr (le_of_not_gt h1))]
            rw[eR,insertNth_apply_succAbove]
         rw[ht0,a2,ih j' (fun r=>u r.succ)]
         change (1-(u 0:ℝ))*(stdSimplex.map (succAbove j'.castSucc) _).val l =
          (stdSimplex.map (succAbove j'.succ.castSucc) _).val l.succ
         rw[af,af,mul_sum]
         by_cases hl:l=j'.castSucc
         . subst hl
           have h1:Finset.univ.filter (fun q:Fin (n+1)=>j'.castSucc.succAbove q=j'.castSucc)=∅:=by ext q;simp[succAbove_ne]
           have h2:Finset.univ.filter (fun q:Fin (n+2)=>j'.succ.castSucc.succAbove q=j'.castSucc.succ)=∅:=by
            ext q;simp only[mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
            exact kw j'.succ.castSucc q
           rw[h1,h2,Finset.sum_empty,Finset.sum_empty]
         . obtain⟨q,rfl⟩:=ka hl
           have h1:Finset.univ.filter (fun x:Fin (n+1)=>j'.castSucc.succAbove x=j'.castSucc.succAbove q)={q}:=by ext x;simp[(succAbove_right_injective (p:=j'.castSucc)).eq_iff]
           have eR:(j'.castSucc.succAbove q).succ=j'.succ.castSucc.succAbove q.succ:=by
            by_cases h1:q.castSucc < j'.castSucc
            . rw[succAbove_of_castSucc_lt j'.castSucc q h1,kx j'.succ.castSucc q.succ (by show q.succ.castSucc.val < j'.succ.castSucc.val;change q.val+1 < j'.val+1;exact Nat.succ_lt_succ h1)];rfl
            . rw[succAbove_of_le_castSucc j'.castSucc q (le_of_not_gt h1),ky j'.succ.castSucc q.succ (by show j'.succ.castSucc.val<=q.succ.castSucc.val;change j'.val+1<=q.val+1;exact Nat.succ_le_succ (le_of_not_gt h1))]
           have h2:Finset.univ.filter (fun x:Fin (n+2)=>j'.succ.castSucc.succAbove x=(j'.castSucc.succAbove q).succ)={q.succ}:=by
            ext x;rw[mem_filter,Finset.mem_singleton,eR]
            exact⟨fun ⟨_,hx⟩=>(succAbove_right_injective (p:=j'.succ.castSucc)) hx,fun hx=>⟨g9 _,by rw[hx]⟩⟩
           rw[h1,h2,sum_singleton,sum_singleton];rfl
   have F:∀(n:ℕ) (u:aq n),
    ab (n+1) (insertNth (α:=fun _ =>UI) (Fin.last n) 1 u)=an (Fin.last (n+1)) (ab n u):=by
    intro n;induction n with
    | zero =>
     intro u;apply ip;funext i;refine Fin.cases ?_ (fun l=>?_) i
     . change (1:ℝ)=(stdSimplex.map (succAbove 1) (ab 0 u)).val 0
       rw[af,show Finset.univ.filter (fun q:Fin 1=>(succAbove (1:Fin 2)) q=0)={0} by decide]
       simp[ab,az]
     . have:l=0:=eq_zero l;subst this
       change (1-(1:ℝ))*1=(stdSimplex.map (succAbove 1) (ab 0 u)).val 1
       rw[af,show Finset.univ.filter (fun q:Fin 1=>(succAbove (1:Fin 2)) q=1)=∅ by decide]
       simp
    | succ n ih =>
     intro u;apply ip;funext i;refine Fin.cases ?_ (fun l=>?_) i
     . change (insertNth (α:=fun _ =>UI) (Fin.last (n+1)) 1 u 0:ℝ)=(stdSimplex.map (succAbove (Fin.last (n+2))) _).val 0;rw[show (0:Fin (n+2))=(Fin.last (n+1)).succAbove 0 from (succAbove_of_castSucc_lt (Fin.last (n+1)) 0 (Fin.castSucc_lt_last 0)).symm,insertNth_apply_succAbove,af]
       have hf:Finset.univ.filter (fun q:Fin (n+2)=>(Fin.last (n+2)).succAbove q=0)={0}:=by ext q;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,succAbove_last,Fin.castSucc_eq_zero_iff]
       rw[hf,sum_singleton];simp[ab,az]
     . change (1-(insertNth (α:=fun _ =>UI) (Fin.last (n+1)) 1 u 0:ℝ)) *
        (ab (n+1) (fun r=>insertNth (α:=fun _ =>UI) (Fin.last (n+1)) 1 u r.succ)).val l =
        (stdSimplex.map (succAbove (Fin.last (n+2))) (ab (n+1) u)).val l.succ
       have ht0:insertNth (α:=fun _ =>UI) (Fin.last (n+1)) 1 u 0=u 0:=by rw[show (0:Fin (n+2))=(Fin.last (n+1)).succAbove 0 from (succAbove_of_castSucc_lt (Fin.last (n+1)) 0 (Fin.castSucc_lt_last 0)).symm,insertNth_apply_succAbove]
       have a2:(fun r:Fin (n+1)=>insertNth (α:=fun _ =>UI) (Fin.last (n+1)) 1 u r.succ) =
        insertNth (α:=fun _ =>UI) (Fin.last n) 1 (fun r:Fin n=>u r.succ):=by
        funext r;by_cases hr:r=Fin.last n
        . subst hr;rw[show (Fin.last n).succ=Fin.last (n+1) from rfl,insertNth_apply_same,insertNth_apply_same]
        . obtain⟨q,rfl⟩:=ka hr;rw[insertNth_apply_succAbove]
          have eR:((Fin.last n).succAbove q).succ=(Fin.last (n+1)).succAbove q.succ:=by rw[succAbove_last,succAbove_last];rfl
          rw[eR,insertNth_apply_succAbove]
       rw[ht0,a2,ih (fun r=>u r.succ)]
       refine lastCases ?_ (fun q=>?_) l
       . change (1-(u 0:ℝ))*(stdSimplex.map (succAbove (Fin.last (n+1))) _).val (Fin.last (n+1)) =
          (stdSimplex.map (succAbove (Fin.last (n+2))) _).val (Fin.last (n+2))
         rw[af,af]
         rw[sum_eq_zero fun r hr=>absurd (congrFun succAbove_last r▸(mem_filter.mp hr).2) (Fin.castSucc_ne_last r),
          jO fun r hr=>absurd (jv succAbove_last r▸(kj.mp hr).2) (Fin.castSucc_ne_last r),
          jc]
       . change (1-(u 0:ℝ))*(stdSimplex.map (succAbove (Fin.last (n+1))) _).val q.castSucc =
          (stdSimplex.map (succAbove (Fin.last (n+2))) _).val q.castSucc.succ
         rw[af,af]
         have h1:Finset.univ.filter (fun x:Fin (n+1)=>(Fin.last (n+1)).succAbove x=q.castSucc)={q}:=by ext x;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,succAbove_last,Fin.castSucc_inj]
         have h2:Finset.univ.filter (fun x:Fin (n+2)=>(Fin.last (n+2)).succAbove x=q.castSucc.succ)={q.succ}:=by ext x;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,succAbove_last,show q.castSucc.succ=q.succ.castSucc from rfl,Fin.castSucc_inj]
         rw[h1,h2,sum_singleton,sum_singleton];rfl
   have b1:Ψ (ak (k+2) (single σ 1)) =
    - ∑ j:Fin (k+3),(-1:ℤ)^j.val •
     (bI.mk (aJ G j 1 A (jI rfl))-bI.mk (aJ G j 0 A (jH rfl))):=by
    have aV (j:Fin (k+3)):aJ G j 0 A (jH rfl)=Φtop (bb j.castSucc σ):=by
     apply ax.ext;intro u;change Hσ (ab (k+3) (insertNth (α:=fun _ =>UI) j 0 u),1) =
      Htop (bb j.castSucc σ) (ab (k+2) u,1)
     rw[E (k+2) j u,hσ_face]
    have P (j:Fin (k+2)):bI.mk (aJ G j.castSucc 1 A (jI rfl))=0:=
     eB _ fun u=>by
      have h1:(insertNth (α:=fun _ =>UI) j.castSucc 1 u j.castSucc:ℝ)=1:=by simp[insertNth_apply_same]
      have h2:(j.castSucc.succAbove ⟨k+1,by omega⟩:Fin (k+3)) ≠ j.castSucc:=kw _ _
      have hne_c:=h2.symm
      have L:∃ a b:Fin (k+4),a ≠ b ∧
       (ab (k+3) (insertNth (α:=fun _ =>UI) j.castSucc 1 u)).val a=0 ∧
       (ab (k+3) (insertNth (α:=fun _ =>UI) j.castSucc 1 u)).val b=0:=by
       have b2:∀(n:ℕ) (r:Fin (n+1)) (v:aq (n+1)),(v r:ℝ)=1 ->
        r.val < n->∃ a b:Fin (n+2),a ≠ b∧(ab (n+1) v).val a=0∧(ab (n+1) v).val b=0:=by
        intro n;induction n with
        | zero=>intro r _ _ hlt;omega
        | succ n ih' =>
         intro r v hv hlt
         refine Fin.cases (motive:=fun r=>(v r:ℝ)=1->r.val < n+1->_) ?_ ?_ r hv hlt
         . intro hv0 _
           exact⟨⟨1,by omega⟩,⟨2,by omega⟩,by intro h;simp[Fin.ext_iff] at h,
            by change (1-(v 0:ℝ))*_ =0;rw[hv0];ring,
            by change (1-(v 0:ℝ))*_ =0;rw[hv0];ring⟩
         . intro r' hv' hlt';obtain⟨a,b,hab,ha,hb⟩:=ih' r' (fun q=>v q.succ) hv' (Nat.lt_of_succ_lt_succ hlt')
           exact⟨a.succ,b.succ,fun h=>hab (kA _ h),
            by change (1-(v 0:ℝ))*(ab (n+1) (fun q=>v q.succ)).val a=0;rw[ha,mul_zero],
            by change (1-(v 0:ℝ))*(ab (n+1) (fun q=>v q.succ)).val b=0;rw[hb,mul_zero]⟩
       exact b2 (k+2) j.castSucc _ h1 j.isLt
      obtain⟨a,b,hab,ha,hb⟩:=L
      let s:=ab (k+3) (insertNth (α:=fun _ =>UI) j.castSucc 1 u)
      obtain⟨r,hr⟩:=bo s a ha;obtain⟨b',hb'⟩:=ka hab.symm
      have hr0:r.val b'=0:=by
       have a1:=ju (fun x:Δ (k+3)=>x.val b) hr
       rw[<- hb',dj] at a1;rw[<- hb'] at hb;exact a1.trans hb
      obtain⟨v,hv⟩:=bo r b' hr0;change Hσ (s,1)=x0;rw[<- hr,hσ_face a r 1,<- hv,hHtop_face (bb a σ) b' v 1,hH1]
    have K:aJ G (Fin.last (k+2)) 1 A (jI rfl)=Φtop (bb (Fin.last (k+3)) σ):=by
     apply ax.ext;intro u;change Hσ (ab (k+3) (insertNth (α:=fun _ =>UI) (Fin.last (k+2)) 1 u),1) =
      Htop (bb (Fin.last (k+3)) σ) (ab (k+2) u,1)
     rw[F (k+2) u,hσ_face]
    have f1:Ψ (ak (k+2) (single σ 1)) =
     ∑ x:Fin (k+2),(-1:ℤ)^x.val•bI.mk (Φtop (bb x.castSucc.castSucc σ)) +
     ((-1:ℤ)^(k+2)•bI.mk (Φtop (bb (Fin.last (k+2)).castSucc σ)) +
      (-1:ℤ)^(k+3)•bI.mk (Φtop (bb (Fin.last (k+3)) σ))):=by
     rw[bdry_single,map_sum,sum_univ_castSucc,sum_univ_castSucc,add_assoc];congr 1
     . refine jN rfl fun x _ =>?_;simp[Ψ,val_castSucc]
     . congr 1 <;> simp[Ψ,val_castSucc,val_last]
    have f2:- ∑ j:Fin (k+3),(-1:ℤ)^j.val •
     (bI.mk (aJ G j 1 A (jI rfl))-bI.mk (aJ G j 0 A (jH rfl))) =
     ∑ x:Fin (k+2),(-1:ℤ)^x.val•bI.mk (Φtop (bb x.castSucc.castSucc σ)) +
     ((-1:ℤ)^(k+2)•bI.mk (Φtop (bb (Fin.last (k+2)).castSucc σ)) +
      (-1:ℤ)^(k+3)•bI.mk (Φtop (bb (Fin.last (k+3)) σ))):=by
     rw[<- sum_neg_distrib,sum_univ_castSucc];congr 1
     . refine jN rfl fun x _ =>?_;rw[P x,aV x.castSucc,val_castSucc,zero_sub,smul_neg,neg_neg]
     . rw[val_last,K,aV (Fin.last (k+2)),smul_sub,neg_sub];rw[pow_succ (-1:ℤ) (k+2),mul_neg_one,neg_zsmul,sub_eq_add_neg]
    rw[f1,f2]
   exact b1.trans (by rw[hcb,neg_zero])
  have hΨ_zero:Ψ z=0:=by
   rw[hαeq,<- sum_single α,Finsupp.sum,map_sum,map_sum]
   refine jO fun σ _ =>?_
   rw[show single σ (α σ)=(α σ)•single σ 1 by simp,map_smul,map_smul,hΨ_bdry,smul_zero]
  have hΨ_f:Ψ z=bI.mk ⟨fS.comp (ab (k+2)),fun _ ht=>cp _ (a4 ht)⟩:=by
   simp only[z,Ψ,map_sub,linearCombination_single,one_smul]
   have e1:Φtop fS=⟨fS.comp (ab (k+2)),fun _ ht=>cp _ (a4 ht)⟩:=by apply ax.ext;intro t;exact hHtop_f fS rfl _ 1
   have e2:Φtop (c (k+2))=ax.const (k+2) x0:=by apply ax.ext;intro t;exact hHtop_c (c (k+2)) rfl _ 1
   rw[e1,e2];change _-(0:bI X (k+2) x0)=_;rw[sub_zero]
  exact bI.exact (hΨ_f.symm.trans hΨ_zero)
 let e:=eg (k+2)
 let fS:C(Δ (k+2),X):=f.toFun.comp ⟨e.val.symm,e.val.symm.continuous⟩
 have cp (s:Δ (k+2)) (hs:∃ i,s.val i=0):fS s=x0:=by
  change f.toFun (e.val.symm s)=x0
  exact f.map_bdry (e.val.symm s) ((e.property (e.val.symm s)).mpr (by rw[e.val.apply_symm_apply];exact hs))
 obtain⟨H,h0,h1,hb⟩:=dr fS cp (dU fS cp)
 refine⟨⟨fun p=>H (e.val p.1,p.2),H.continuous.comp ((e.val.continuous.comp h8).prodMk h9)⟩,
  fun t=>by simpa[fS] using h0 (e.val t),
  fun t=>h1 (e.val t),
  fun t u ht=>hb (e.val t) u ((e.property t).mp ht)⟩
def aG {N:ℕ} (δ:ℝ) (c:(Fin N->ℤ)×Finset (Fin N)):Set (g6 (Fin N)):=
 {x | ∀ i:Fin N,
  if i∈c.2 then (c.1 i:ℝ)*δ<=x i∧x i<=((c.1 i:ℝ)+1)*δ
  else x i=(c.1 i:ℝ)*δ}
lemma cF {N:ℕ} (δ:ℝ) (c:(Fin N->ℤ)×Finset (Fin N)) :
 IsClosed (aG δ c):=by
 have:aG δ c=⋂ i:Fin N,
  {x:g6 (Fin N) |
   if i∈c.2 then (c.1 i:ℝ)*δ<=x i∧x i<=((c.1 i:ℝ)+1)*δ
   else x i=(c.1 i:ℝ)*δ}:=by ext x;simp[aG]
 rw[this];refine isClosed_iInter fun i=>?_
 have hc:Continuous (fun x:g6 (Fin N)=>x i):=iB 2 _ i
 split_ifs
 . exact (isClosed_le h6 hc).inter (isClosed_le hc h6)
 . exact iT hc h6
lemma ds {N:ℕ} (δ:ℝ) (a:Fin N->ℤ) :
 aG δ (a,∅)={WithLp.toLp 2 fun i=>(a i:ℝ)*δ}:=by
 ext x;simp[aG,PiLp.ext_iff]
lemma fs {N:ℕ} (δ:ℝ) (S:Finset ((Fin N->ℤ)×Finset (Fin N))) : (⋃ c∈S,⋃ (_:c.2.card<=0),aG δ c).Finite:=
 S.finite_toSet.biUnion fun c _ =>finite_iUnion fun h=>by
  have d:c=(c.1,∅):=iq rfl (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h));rw[d,ds];exact finite_singleton _
theorem cX (W:Type) [g5 W] [CompactSpace W] [Nonempty W] (N:ℕ) (ι:C(W,g6 (Fin N))) (V:Set (g6 (Fin N))) (hV:IsOpen V) (aU:∀ w:W,ι w∈V) (r:C(↥V,W)) (gx:∀ w:W,r ⟨ι w,aU w⟩=w) (gn:∀ k:ℕ,bt W (k+1)) :
 ContractibleSpace W:=by
 classical
 let H:=g6 (Fin N)
 let w0:W:=Classical.arbitrary W
 obtain⟨η,hη_pos,hη_sub⟩:=lebesgue_number_lemma_of_metric (isCompact_range ι.continuous)
  (c:=fun _:Unit=>V) (fun _ =>hV) (fun _ ⟨w,hw⟩=>hw▸iK.mpr ⟨(),aU w⟩)
 let δ:ℝ:=η / (sqrt N+1)
 have hδ_pos:0 < δ:=by positivity
 have hδ_ball (w:W) (x:H) (hx:∀ i,|x i-(ι w) i|<=δ):x∈V:=by
  obtain⟨_,hsub⟩:=hη_sub (ι w) ⟨w,rfl⟩
  refine hsub ?_;rw[mem_ball,dist_eq_norm]
  have hsq:‖x - ι w‖ ^ 2<=(N:ℝ)*δ ^ 2:=by
   rw[norm_sq_eq]
   calc ∑ i:Fin N,‖(x - ι w) i‖ ^ 2
       <= ∑ _i:Fin N,δ ^ 2:=kE fun i _ =>by have :=hx i;rw[norm_eq_abs];exact pow_le_pow_left₀ (jB _) this 2
     _ =(N:ℝ)*δ ^ 2:=by simp
  have hlt:sqrt N*δ < η:=by
   dsimp only[δ];rw[mul_div_assoc',div_lt_iff₀ (by positivity)]
   nlinarith [Real.sqrt_nonneg N,hη_pos]
  have hle:‖x - ι w‖<=sqrt N*δ:=by
   have:(sqrt N*δ)^2=(N:ℝ)*δ ^ 2:=by rw[mul_pow,sq_sqrt (Nat.cast_nonneg N)]
   nlinarith [iD (x - ι w),jg (Real.sqrt_nonneg N) (jw hδ_pos)]
  exact jz hle hlt
 obtain⟨R,hR⟩:=(isCompact_range ι.continuous).isBounded.subset_closedBall (0:H)
 let M:ℤ:=⌈R / δ⌉+1
 let gA:Finset (Fin N->ℤ):=Fintype.piFinset fun _ =>Finset.Icc (-M) M
 let A:Finset (Fin N->ℤ):=gA.filter fun a=>∃ w:W,∀ i,(a i:ℝ)*δ<=(ι w) i∧(ι w) i<=((a i:ℝ)+1)*δ
 have eR (w:W):∃ a∈A,ι w∈aG δ (a,Finset.univ):=by
  let a:Fin N->ℤ:=fun i=>⌊(ι w) i / δ⌋
  have dX (i:Fin N):(a i:ℝ)*δ<=(ι w) i∧(ι w) i<=((a i:ℝ)+1)*δ:=⟨(le_div_iff₀ hδ_pos).mp (Int.floor_le _),jw ((div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one _))⟩
  have eU:a∈gA:=Fintype.mem_piFinset.mpr fun i=>by
   have eL:|(ι w) i|<=R:=by
    have h1:‖ι w‖<=R:=by simpa[mem_closedBall,io] using hR ⟨w,rfl⟩
    have h2:|(ι w) i|<=‖ι w‖:=by simpa[kq] using PiLp.norm_apply_le (ι w) i
    exact jx h2 h1
   have hdiv_hi:(ι w) i / δ<=R / δ:=div_le_div_of_nonneg_right (le_of_abs_le eL) (jw hδ_pos)
   have hdiv_lo:- (R / δ)<=(ι w) i / δ:=by rw[<- neg_div];exact div_le_div_of_nonneg_right (by linarith [neg_le_of_abs_le eL]) (jw hδ_pos)
   refine Finset.mem_Icc.mpr ⟨?_,?_⟩
   . exact Int.le_floor.mpr (by dsimp only[M];push_cast;linarith [Int.le_ceil (R / δ)])
   . exact jw (by
      have:(⌊(ι w) i / δ⌋:ℝ) < (M:ℝ):=by dsimp only[M];push_cast;linarith [Int.floor_le ((ι w) i / δ),Int.le_ceil (R / δ)]
      exact_mod_cast this)
  exact⟨a,kj.mpr ⟨eU,w,dX⟩,fun i=>by simp[dX i]⟩
 have c1 (a:Fin N->ℤ) (ha:a∈A):aG δ (a,Finset.univ)⊆V:=by
  obtain⟨_,w,hw⟩:=kj.mp ha;intro x hx;refine hδ_ball w x fun i=>?_
  have hi:(a i:ℝ)*δ<=x i∧x i<=((a i:ℝ)+1)*δ:=by simpa[aG] using hx i
  have hwi:=hw i
  exact abs_le.mpr ⟨by linarith [hi.1,hwi.2],by linarith [hi.2,hwi.1]⟩
 let q:Finset ((Fin N->ℤ)×Finset (Fin N)):=
  A.biUnion fun a=>(Finset.univ:Finset (Finset (Fin N)×(Fin N->Bool))).image
   fun ⟨F,s⟩=>(fun i=>if i∈F then a i else if s i then a i+1 else a i,F)
 have v (c:(Fin N->ℤ)×Finset (Fin N)) (hc:c∈q):aG δ c⊆V:=by
  obtain⟨a,ha,hc'⟩:=Finset.mem_biUnion.mp hc;obtain⟨⟨F,s⟩,_,rfl⟩:=ix.mp hc'
  refine Subset.trans ?_ (c1 a ha);intro x hx i;have hi:=hx i;simp only[Finset.mem_univ,↓reduceIte]
  by_cases hF:i∈F
  . simpa[hF] using hi
  . simp only[hF,↓reduceIte] at hi
    cases hs:s i <;> simp[hs] at hi <;> rw[hi] <;> constructor <;> linarith
 have D (c:(Fin N->ℤ)×Finset (Fin N)) (hc:c∈q)
  (i:Fin N) (hi:i∈c.2) (b:Bool) :
  (Function.update c.1 i (if b then c.1 i+1 else c.1 i),c.2.erase i)∈q:=by
  obtain⟨a,ha,hc'⟩:=Finset.mem_biUnion.mp hc;obtain⟨⟨F,s⟩,_,rfl⟩:=ix.mp hc'
  refine Finset.mem_biUnion.mpr ⟨a,ha,ix.mpr ⟨(F.erase i,Function.update s i b),g9 _,?_⟩⟩
  ext j
  . by_cases hji:j=i
    . subst hji;cases b <;> simp[hi]
    . by_cases hjF:j∈F <;> simp[hji,hjF]
  . simp
 have aV (c₁ c₂:(Fin N->ℤ)×Finset (Fin N)) (hne:c₁ ≠ c₂) (T:c₁.2.card=c₂.2.card)
  (x:H) (h1:x∈aG δ c₁) (h2:x∈aG δ c₂) :
  ∃ i∈c₁.2,x i=(c₁.1 i:ℝ)*δ∨x i=((c₁.1 i:ℝ)+1)*δ:=by
  by_contra hno;push Not at hno
  have O (i:Fin N) (hi:i∈c₁.2):(c₁.1 i:ℝ)*δ < x i∧x i < ((c₁.1 i:ℝ)+1)*δ:=by
   have gb:(c₁.1 i:ℝ)*δ<=x i∧x i<=((c₁.1 i:ℝ)+1)*δ:=by simpa[aG,hi] using h1 i
   exact⟨lt_of_le_of_ne gb.1 (Ne.symm (hno i hi).1),lt_of_le_of_ne gb.2 (hno i hi).2⟩
  have b2:c₁.2⊆c₂.2:=fun i hi=>by
   by_contra hni
   have heq:x i=(c₂.1 i:ℝ)*δ:=by simpa[hni] using h2 i
   have ⟨a,b⟩:=O i hi;rw[heq] at a b
   have fR:(c₁.1 i:ℝ) < (c₂.1 i:ℝ):=by nlinarith
   have eV:(c₂.1 i:ℝ) < (c₁.1 i:ℝ)+1:=by nlinarith
   have:c₁.1 i < c₂.1 i:=by exact_mod_cast fR
   have:c₂.1 i < c₁.1 i+1:=by exact_mod_cast eV
   omega
  have cp:c₁.2=c₂.2:=Finset.eq_of_subset_of_card_le b2 (le_of_eq T.symm)
  have go:c₁.1=c₂.1:=funext fun i=>by
   by_cases hi:i∈c₁.2
   . have gb:=O i hi
     have gB:(c₂.1 i:ℝ)*δ<=x i∧x i<=((c₂.1 i:ℝ)+1)*δ:=by simpa[aG,<- cp,hi] using h2 i
     have fR:(c₁.1 i:ℝ) < (c₂.1 i:ℝ)+1:=by nlinarith [gb.1,gB.2]
     have eV:(c₂.1 i:ℝ) < (c₁.1 i:ℝ)+1:=by nlinarith [gB.1,gb.2]
     have h1z:c₁.1 i < c₂.1 i+1:=by exact_mod_cast fR
     have h2z:c₂.1 i < c₁.1 i+1:=by exact_mod_cast eV
     omega
   . have e1:x i=(c₁.1 i:ℝ)*δ:=by simpa[hi] using h1 i
     have e2:x i=(c₂.1 i:ℝ)*δ:=by simpa[<- cp,hi] using h2 i
     have:(c₁.1 i:ℝ)=(c₂.1 i:ℝ):=mul_right_cancel₀ (jt hδ_pos) (e1.symm.trans e2)
     exact_mod_cast this
  exact hne (iq go cp)
 let Skel (d:ℕ):Set H:=⋃ c∈q.filter (fun c=>c.2.card<=d),aG δ c
 have cq (d:ℕ):IsClosed (Skel d):=isClosed_biUnion_finset fun c _ =>cF δ c
 have E (d:ℕ):Skel d⊆V:=fun x hx=>by
  obtain⟨c,hc,hxc⟩:=iL.mp hx;exact v c (kj.mp hc).1 hxc
 have e0:∀ d:ℕ,∃ Hd:C(↥(Skel d)×UI,W),
  (∀ x:↥(Skel d),Hd (x,0)=r ⟨x.val,E d x.property⟩) ∧
  (∀ x:↥(Skel d),Hd (x,1)=w0):=by
  intro d;induction d with
  | zero =>
   have gp (x:↥(Skel 0)):∃ γ:C(UI,W),γ 0=r ⟨x.val,E 0 x.property⟩∧γ 1=w0:=by
    let g:C(↥(ar 1),W):=
     ⟨fun t=>if (t.val 0:ℝ)=0 then r ⟨x.val,E 0 x.property⟩ else w0,
      continuous_def.mpr fun U _ =>isClosed_compl_iff.mp <| by
       have fS:(ar 1).Finite:=by
        refine ((finite_singleton (fun _:Fin 1=>(1:UI))).insert (fun _ =>0)).subset ?_;rintro t ⟨i,hi⟩;rw[eq_zero i] at hi
        rcases hi with h | h <;> [left;right] <;> exact funext fun j=>by rw[eq_zero j];exact ip h
       have:Finite ↥(ar 1):=fS.to_subtype
       exact (Set.toFinite _).isClosed⟩
    obtain⟨G,hG⟩:=gn 0 g
    refine⟨G.comp ⟨fun s _ =>s,ia fun _ =>ic⟩,?_,?_⟩
    . simpa[g] using hG ⟨fun _ =>0,0,jH rfl⟩
    . simpa[g] using hG ⟨fun _ =>1,0,jI rfl⟩
   choose γ hγ0 hγ1 using gp
   have fS:(Skel 0).Finite:=(fs δ q).subset (by
    intro x hx;obtain⟨c,hc,hxc⟩:=iL.mp hx;obtain⟨h1,h2⟩:=kj.mp hc;exact iL.mpr ⟨c,h1,iK.mpr ⟨h2,hxc⟩⟩)
   have:Finite ↥(Skel 0):=fS.to_subtype
   have:DiscreteTopology ↥(Skel 0):=discreteTopology_iff_isOpen_singleton.mpr fun x =>isClosed_compl_iff.mp ((Set.toFinite ({x}ᶜ:Set ↥(Skel 0))).isClosed)
   have gq:Continuous (fun p:↥(Skel 0)×UI=>γ p.1 p.2):=continuous_prod_of_discrete_left.mpr fun x=>(γ x).continuous
   exact⟨⟨fun p=>γ p.1 p.2,gq⟩,hγ0,hγ1⟩
  | succ d ih =>
   obtain⟨Hd,hHd0,hHd1⟩:=ih
   have bV (c:(Fin N->ℤ)×Finset (Fin N)) (hc:c∈q) (T:c.2.card=d+1) :
    ∃ Hc:C(↥(aG δ c)×UI,W),
     (∀ x,Hc (x,0)=r ⟨x.val,v c hc x.property⟩) ∧
     (∀ x,Hc (x,1)=w0) ∧
     (∀ x s (hxs:x.val∈Skel d),Hc (x,s)=Hd (⟨x.val,hxs⟩,s)):=by
    let eqv:Fin (d+1) ≃ ↥c.2:=c.2.equivFinOfCardEq T |>.symm
    let L (u:aq (d+1)):H:=WithLp.toLp 2 fun i =>
     if hi:i∈c.2 then (c.1 i:ℝ)*δ+(u (eqv.symm ⟨i,hi⟩):ℝ)*δ else (c.1 i:ℝ)*δ
    have B (u:aq (d+1)):L u∈aG δ c:=fun i=>by
     simp only[L];split_ifs with hi
     . have hu:=(u (eqv.symm ⟨i,hi⟩)).property
       exact⟨by nlinarith [hu.1,hδ_pos],by nlinarith [hu.2,hδ_pos]⟩
     . rfl
    have X:Continuous L:=(WithLp.linearEquiv 2 ℝ (Fin N->ℝ)).symm.toContinuousLinearEquiv.continuous.comp
     (ia fun i=>by
      split_ifs with hi
      . exact h6.add ((hZ.comp (h7 _)).mul h6)
      . exact h6)
    let K (x:↥(aG δ c)):aq (d+1):=fun j =>ae ((x.val (eqv j).val-(c.1 (eqv j).val:ℝ)*δ) / δ)
    have b1:Continuous K:=ia fun j =>ad.comp ((((iB 2 (fun _:Fin N=>ℝ) (eqv j).val).comp hZ).sub h6).div_const δ)
    have P (x:↥(aG δ c)):L (K x)=x.val:=by
     ext i;simp only[L];split_ifs with hi
     . have hxy:(c.1 i:ℝ)*δ<=x.val i∧x.val i<=((c.1 i:ℝ)+1)*δ:=by simpa[hi] using x.property i
       have heq:(eqv (eqv.symm ⟨i,hi⟩)).val=i:=ju Subtype.val (eqv.apply_symm_apply ⟨i,hi⟩)
       dsimp only[K];rw[heq,clampI_of_mem (div_nonneg (by linarith [hxy.1]) (le_of_lt hδ_pos))
        ((div_le_one hδ_pos).mpr (by linarith [hxy.2])),div_mul_cancel₀ _ (jt hδ_pos)];ring
     . exact (by simpa[hi] using x.property i:x.val i=_).symm
    have hdec_enc (u:aq (d+1)):K ⟨L u,B u⟩=u:=by
     funext j;apply ip;dsimp only[K,L];simp only[(eqv j).property,↓reduceDIte,add_sub_cancel_left]
     rw[mul_div_cancel_right₀ _ (ne_of_gt hδ_pos),show eqv.symm ⟨(eqv j).val,(eqv j).property⟩=j from eqv.symm_apply_apply j];change (ae (u j:ℝ):ℝ)=(u j:ℝ);exact i3 (u j).2.1 (u j).2.2
    let init (t:aq (d+2)):aq (d+1):=fun j=>t j.castSucc
    let last (t:aq (d+2)):UI:=t (Fin.last (d+1))
    have I (t:aq (d+2)) (ht:init t∈ar (d+1)):L (init t)∈Skel d:=by
     obtain⟨j,hj⟩:=ht
     let i:=(eqv j).val
     have hi:i∈c.2:=(eqv j).property;rcases hj with h0 | h1
     . refine jP (kj.mpr ⟨D c hc i hi false,?_⟩) ?_
       . rw[Finset.card_erase_of_mem hi,T];omega
       . intro l;by_cases hli:l=i
         . subst hli;simp only[L,hi,↓reduceDIte,update_self,Bool.false_eq_true,↓reduceIte,mem_erase,ne_eq,not_true_eq_false,false_and]
           have Z:(init t j:ℝ)=0:=h0;rw[show eqv.symm ⟨i,hi⟩=j from eqv.symm_apply_apply j,Z];ring
         . have :=B (init t) l;simpa[hli] using this
     . refine jP (kj.mpr ⟨D c hc i hi true,?_⟩) ?_
       . rw[Finset.card_erase_of_mem hi,T];omega
       . intro l;by_cases hli:l=i
         . subst hli;simp only[L,hi,↓reduceDIte,update_self,↓reduceIte,mem_erase,ne_eq,not_true_eq_false,false_and]
           have Z:(init t j:ℝ)=1:=h1;rw[show eqv.symm ⟨i,hi⟩=j from eqv.symm_apply_apply j,Z];push_cast;ring
         . have :=B (init t) l;simpa[hli] using this
    let a1 (t:↥(ar (d+2))):W:=
     if (last t.val:ℝ)=0 then r ⟨L (init t.val),v c hc (B _)⟩
     else if (last t.val:ℝ)=1 then w0
     else if hs:L (init t.val)∈Skel d then Hd (⟨L (init t.val),hs⟩,last t.val)
     else w0
    have dV:Continuous a1:=by
     let S0:Set ↥(ar (d+2)):={t | (last t.val:ℝ)=0}
     let S1:Set ↥(ar (d+2)):={t | (last t.val:ℝ)=1}
     let SB:Set ↥(ar (d+2)):={t | init t.val∈ar (d+1)}
     have gl:IsClosed S0:=iT (hZ.comp ((h7 _).comp hZ)) h6
     have gr:IsClosed S1:=iT (hZ.comp ((h7 _).comp hZ)) h6
     have gv:IsClosed SB:=(d1 (d+1)).preimage
      ((ia fun j:Fin (d+1)=>(h7 j.castSucc).comp hZ))
     have f0:S0∪S1∪SB=univ:=by
      ext t;simp only[mem_union,mem_ofPred_eq,mem_univ,iff_true,S0,S1,SB]
      obtain⟨i,hi⟩:=t.property
      refine lastCases (fun h=>by rcases h with h0 | h1 <;> [exact jH (jH h0);exact jH (jI h1)])
       (fun j h=>jI ⟨j,h⟩) i hi
     have hc0:ContinuousOn a1 S0:=
      (r.continuous.comp ((X.comp ((ia fun j=>h7 j.castSucc).comp hZ)).subtype_mk _)).continuousOn.congr
       fun t ht=>by
        have h0:(last t.val:ℝ)=0:=ht;simp only[a1,h0,↓reduceIte];rfl
     have hc1:ContinuousOn a1 S1:=
      continuousOn_const.congr fun t ht=>by
       have h1:(last t.val:ℝ)=1:=ht
       have h0:(last t.val:ℝ) ≠ 0:=by linarith
       change (if (last t.val:ℝ)=0 then _ else if (last t.val:ℝ)=1 then w0 else _)=w0
       rw[if_neg h0,if_pos h1]
     have hcB:ContinuousOn a1 SB:=by
      have dU:ContinuousOn (fun t:↥(ar (d+2)) =>
       if hs:L (init t.val)∈Skel d then Hd (⟨L (init t.val),hs⟩,last t.val) else w0) SB:=by
       have gy:Continuous (fun t:↥SB=>(⟨L (init t.val.val),I t.val.val t.property⟩,last t.val.val):↥SB->↥(Skel d)×UI):=
        ((X.comp ((ia fun j:Fin (d+1)=>h7 j.castSucc).comp (hZ.comp hZ))).subtype_mk _).prodMk
         ((h7 (Fin.last (d+1))).comp (hZ.comp hZ))
       have h:=Hd.continuous.comp gy;rw[continuousOn_iff_continuous_domRestrict]
       exact h.congr fun t=>by simp[I t.val.val t.property]
      exact dU.congr fun t ht=>by
       have aU:L (init t.val)∈Skel d:=I t.val ht;dsimp only;rw[dif_pos aU]
       change (if (last t.val:ℝ)=0 then r ⟨L (init t.val),v c hc (B _)⟩
        else if (last t.val:ℝ)=1 then w0
        else if hs:L (init t.val)∈Skel d then Hd (⟨L (init t.val),hs⟩,last t.val) else w0) =
        Hd (⟨L (init t.val),aU⟩,last t.val)
       split_ifs with h0 h1
       . rw[show last t.val=0 from Subtype.ext h0,hHd0]
       . rw[show last t.val=1 from Subtype.ext h1,hHd1]
       . rfl
     rw[<- continuousOn_univ,<- f0];exact (hc0.union_of_isClosed hc1 gl gr).union_of_isClosed hcB (gl.union gr) gv
    obtain⟨G,hG⟩:=gn (d+1) ⟨a1,dV⟩
    refine⟨⟨fun p=>G (snoc (K p.1) p.2),G.continuous.comp (ia fun i =>
     lastCases (motive:=fun i=>Continuous (fun p:↥(aG δ c)×UI=>snoc (α:=fun _ =>UI) (K p.1) p.2 i))
      (by simpa using h9)
      (fun j=>by
       have gw:Continuous (fun p:↥(aG δ c)×UI=>K p.1 j):=(h7 j).comp (b1.comp h8)
       exact gw.congr fun p=>(jT (α:=fun _ =>UI) p.2 (K p.1) j).symm) i)⟩,?_,?_,?_⟩
    . intro x
      have a2:snoc (K x) (0:UI)∈ar (d+2):=⟨Fin.last (d+1),jH (by simp)⟩
      have :=hG ⟨_,a2⟩
      simpa[a1,init,last,P] using this
    . intro x
      have a2:snoc (K x) (1:UI)∈ar (d+2):=⟨Fin.last (d+1),jI (by simp)⟩
      have :=hG ⟨_,a2⟩
      simpa[a1,init,last] using this
    . intro x s hxs
      have hbd:K x∈ar (d+1):=by
       obtain⟨c',hc',hxc'⟩:=iL.mp hxs
       have hle:c'.2.card<=d:=(kj.mp hc').2
       by_contra hnb
       have O (i:Fin N) (hi:i∈c.2):(c.1 i:ℝ)*δ < x.val i∧x.val i < ((c.1 i:ℝ)+1)*δ:=by
        have hxy:(c.1 i:ℝ)*δ<=x.val i∧x.val i<=((c.1 i:ℝ)+1)*δ:=by simpa[hi] using x.property i
        have hj:=not_exists.mp hnb (eqv.symm ⟨i,hi⟩)
        push Not at hj
        have gz:(K x (eqv.symm ⟨i,hi⟩):ℝ)=(x.val i-(c.1 i:ℝ)*δ) / δ:=by
         simp only[K,show (eqv (eqv.symm ⟨i,hi⟩)).val=i from congrArg Subtype.val (eqv.apply_symm_apply ⟨i,hi⟩)]
         exact i3 (jh (by linarith [hxy.1]) (jw hδ_pos)) ((div_le_one hδ_pos).mpr (by linarith [hxy.2]))
        rw[gz] at hj
        exact⟨lt_of_le_of_ne hxy.1 fun he=>hj.1 (by rw[<- he];simp),lt_of_le_of_ne hxy.2 fun he=>hj.2 (by rw[he];field_simp[ne_of_gt hδ_pos];ring)⟩
       have b2:c.2⊆c'.2:=fun i hi=>by
        by_contra hni;have heq:x.val i=(c'.1 i:ℝ)*δ:=by simpa[hni] using hxc' i
        have ⟨a,b⟩:=O i hi;rw[heq] at a b
        have:c.1 i < c'.1 i:=by exact_mod_cast (by nlinarith:(c.1 i:ℝ) < (c'.1 i:ℝ))
        have:c'.1 i < c.1 i+1:=by exact_mod_cast (by nlinarith:(c'.1 i:ℝ) < (c.1 i:ℝ)+1)
        omega
       have :=Finset.card_le_card b2;omega
      have a2:snoc (K x) s∈ar (d+2):=by obtain⟨j,hj⟩:=hbd;exact⟨j.castSucc,by simpa using hj⟩
      have :=hG ⟨_,a2⟩
      have gs:init (snoc (K x) s)=K x:=funext fun j=>by simp[init]
      have gm:last (snoc (K x) s)=s:=by simp[last]
      change G (snoc (K x) s)=Hd (⟨x.val,hxs⟩,s);rw[this]
      have gu:last (snoc (K x) s)=s:=gm
      have bU:L (init (snoc (K x) s))=x.val:=by rw[gs,P]
      change (if (last (snoc (K x) s):ℝ)=0 then r ⟨L (init (snoc (K x) s)),v c hc (B _)⟩
       else if (last (snoc (K x) s):ℝ)=1 then w0
       else if hs:L (init (snoc (K x) s))∈Skel d then Hd (⟨L (init (snoc (K x) s)),hs⟩,last (snoc (K x) s)) else w0)=Hd (⟨x.val,hxs⟩,s)
      rw[gu];split_ifs with h0 h1 hs'
      . rw[show s=0 from Subtype.ext h0,hHd0];exact ju r (ip (by simp[init,P]))
      . rw[show s=1 from Subtype.ext h1,hHd1]
      . exact ju Hd (iq (ip bU) rfl)
      . exact (hs' (bU▸hxs)).elim
   let n:=q.filter fun c=>c.2.card=d+1
   have Y:Skel (d+1)=Skel d∪⋃ c∈n,aG δ c:=by
    ext x;simp only[Skel,n,mem_union,mem_iUnion,mem_filter]
    constructor
    . rintro⟨c,⟨hc,hle⟩,hxc⟩
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      . exact jI ⟨c,⟨hc,heq⟩,hxc⟩
      . exact jH ⟨c,⟨hc,Nat.le_of_lt_succ hlt⟩,hxc⟩
    . rintro (⟨c,⟨hc,hle⟩,hxc⟩ | ⟨c,⟨hc,heq⟩,hxc⟩)
      . exact⟨c,⟨hc,Nat.le_succ_of_le hle⟩,hxc⟩
      . exact⟨c,⟨hc,le_of_eq heq⟩,hxc⟩
   choose Hc hHc0 hHc1 hHc_skel using fun (c:↥n) =>bV c.val (kj.mp c.property).1 (kj.mp c.property).2
   have f1 (c₁ c₂:↥n) (x:H) (h1:x∈aG δ c₁.val) (h2:x∈aG δ c₂.val) (s:UI) :
    Hc c₁ (⟨x,h1⟩,s)=Hc c₂ (⟨x,h2⟩,s):=by
    by_cases he:c₁=c₂
    . subst he;rfl
    . have hne:c₁.val ≠ c₂.val:=fun h=>he (ip h)
      have T:c₁.val.2.card=c₂.val.2.card:=by rw[(mem_filter.mp c₁.property).2,(mem_filter.mp c₂.property).2]
      obtain⟨i,hi,hbi⟩:=aV c₁.val c₂.val hne T x h1 h2
      have hxs:x∈Skel d:=by
       rcases hbi with h0 | h1'
       . refine jP (kj.mpr ⟨D c₁.val (kj.mp c₁.property).1 i hi false,?_⟩) ?_
         . rw[Finset.card_erase_of_mem hi,(mem_filter.mp c₁.property).2];omega
         . intro l;by_cases hli:l=i
           . subst hli;simpa[hi] using h0
           . simpa[hli] using h1 l
       . refine jP (kj.mpr ⟨D c₁.val (kj.mp c₁.property).1 i hi true,?_⟩) ?_
         . rw[Finset.card_erase_of_mem hi,(mem_filter.mp c₁.property).2];omega
         . intro l;by_cases hli:l=i
           . subst hli;simpa[hi] using h1'
           . simpa[hli] using h1 l
      rw[hHc_skel c₁ ⟨x,h1⟩ s hxs,hHc_skel c₂ ⟨x,h2⟩ s hxs]
   let Hnext (p:↥(Skel (d+1))×UI):W:=
    if hs:p.1.val∈Skel d then Hd (⟨p.1.val,hs⟩,p.2)
    else
     have hex:∃ c:↥n,p.1.val∈aG δ c.val:=by
      have aU:p.1.val∈Skel d∪⋃ c∈n,aG δ c:=Y▸p.1.property;rcases aU with h | h
      . exact (hs h).elim
      . obtain⟨c,hc,hxc⟩:=iL.mp h;exact⟨⟨c,hc⟩,hxc⟩
     Hc hex.choose (⟨p.1.val,hex.choose_spec⟩,p.2)
   have cU:Continuous Hnext:=by
    have cV:ContinuousOn Hnext {p | p.1.val∈Skel d}:=by
     have:Continuous (fun p:↥{p:↥(Skel (d+1))×UI | p.1.val∈Skel d}=>Hd (⟨p.val.1.val,p.property⟩,p.val.2)):=Hd.continuous.comp ((hZ.comp (h8.comp hZ)).subtype_mk _ |>.prodMk (h9.comp hZ))
     rw[continuousOn_iff_continuous_domRestrict]
     exact this.congr fun p=>by
      show Hd (⟨p.val.1.val,p.property⟩,p.val.2)=Hnext p.val;dsimp only[Hnext];rw[dif_pos (show p.val.1.val∈Skel d from p.property)]
    have c0 (c:↥n):ContinuousOn Hnext {p | p.1.val∈aG δ c.val}:=by
     have:Continuous (fun p:↥{p:↥(Skel (d+1))×UI | p.1.val∈aG δ c.val}=>Hc c (⟨p.val.1.val,p.property⟩,p.val.2)):=(Hc c).continuous.comp ((hZ.comp (h8.comp hZ)).subtype_mk _ |>.prodMk (h9.comp hZ))
     rw[continuousOn_iff_continuous_domRestrict]
     exact this.congr fun p=>by
      show Hc c (⟨p.val.1.val,p.property⟩,p.val.2)=Hnext p.val
      dsimp only[Hnext];by_cases hs:p.val.1.val∈Skel d
      . rw[dif_pos hs];exact hHc_skel c ⟨p.val.1.val,p.property⟩ p.val.2 hs
      . rw[dif_neg hs];exact f1 c _ p.val.1.val p.property _ p.val.2
    have f2 (s:Finset ↥n):ContinuousOn Hnext ({p | p.1.val∈Skel d}∪⋃ c∈s,{p | p.1.val∈aG δ c.val}):=by
     induction s using kb with
     | empty=>simpa using cV
     | insert c s hc ih =>
      rw[Finset.set_biUnion_insert,<- union_assoc,union_right_comm];exact ih.union_of_isClosed (c0 c)
       (((cq d).preimage (hZ.comp h8)).union
        (isClosed_biUnion_finset fun c' _ =>(cF δ c'.val).preimage (hZ.comp h8)))
       ((cF δ c.val).preimage (hZ.comp h8))
    have f0:({p:↥(Skel (d+1))×UI | p.1.val∈Skel d}∪⋃ c∈(Finset.univ:Finset ↥n),{p | p.1.val∈aG δ c.val})=univ:=by
     ext p;simp only[mem_union,mem_iUnion,Finset.mem_univ,mem_ofPred_eq,mem_univ,iff_true]
     have aU:p.1.val∈Skel d∪⋃ c∈n,aG δ c:=Y▸p.1.property;rcases aU with h | h
     . exact jH h
     . obtain⟨c,hc,hxc⟩:=iL.mp h;exact jI ⟨⟨c,hc⟩,trivial,hxc⟩
    rw[<- continuousOn_univ,<- f0];exact f2 Finset.univ
   refine⟨⟨Hnext,cU⟩,?_,?_⟩
   . intro x;change Hnext (x,0)=_;dsimp only[Hnext];split_ifs with hs <;> [exact hHd0 _;exact hHc0 _ _]
   . intro x;change Hnext (x,1)=_;dsimp only[Hnext];split_ifs with hs <;> [exact hHd1 _;exact hHc1 _ _]
 obtain⟨HN,hHN0,hHN1⟩:=e0 N
 have hι_skel (w:W):ι w∈Skel N:=by
  obtain⟨a,ha,hwa⟩:=eR w
  refine jP (kj.mpr ⟨?_,by simp⟩) hwa
  refine Finset.mem_biUnion.mpr ⟨a,ha,ix.mpr ⟨(Finset.univ,fun _ =>false),g9 _,by simp⟩⟩
 rw[contractible_iff_id_nullhomotopic]
 refine⟨w0,⟨⟨fun p=>HN (⟨ι p.2,hι_skel p.2⟩,p.1),
  HN.continuous.comp (((ι.continuous.comp h9).subtype_mk fun p=>hι_skel p.2).prodMk h8)⟩,
  fun w=>by simpa[gx w] using hHN0 ⟨ι w,hι_skel w⟩,
  fun w=>by simpa using hHN1 ⟨ι w,hι_skel w⟩⟩⟩
end
end HeliumPoincareH3
theorem OMA.solution:OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H1_R1.H3:=by
 intro M _ _ _ _ _ _ _ ⟨e⟩
 obtain⟨p₀⟩:=(by infer_instance:Nonempty M)
 obtain⟨f,hf,hf0,_⟩:=HeliumPoincareH3.eu M p₀
 refine⟨f,hf,?_⟩
 let Wset:Set M:=(f '' Metric.ball (0:HeliumPoincareH3.E4) 1)ᶜ
 let W:=↥Wset
 let Pset:Set M:=({p₀}:Set M)ᶜ
 have:Nonempty W:=by
  have hnot:(f '' Metric.ball (0:HeliumPoincareH3.E4) 1) ≠ Set.univ:=fun huniv=>by
   have hcomp:IsCompact (Metric.ball (0:HeliumPoincareH3.E4) 1):=hf.isInducing.isCompact_iff.mpr (huniv▸isCompact_univ)
   have hcl_eq:closure (Metric.ball (0:HeliumPoincareH3.E4) 1)=Metric.ball (0:HeliumPoincareH3.E4) 1:=hcomp.isClosed.closure_eq
   rw[closure_ball (0:HeliumPoincareH3.E4) (by norm_num)] at hcl_eq
   have h1:(EuclideanSpace.single 0 (1:ℝ):HeliumPoincareH3.E4)∈Metric.closedBall 0 1:=by simp[Metric.mem_closedBall,dist_zero_right]
   rw[hcl_eq] at h1;simp[Metric.mem_ball,dist_zero_right] at h1
  obtain⟨y,hy⟩:=Set.nonempty_compl.mpr hnot;exact⟨⟨y,hy⟩⟩
 have hW_comp:CompactSpace W:=isCompact_iff_compactSpace.mp (hf.isOpenMap _ Metric.isOpen_ball).isClosed_compl.isCompact;obtain⟨N,ιM,UM,rM,hUM_o,hmemM,hretM⟩:=HeliumPoincareH3.ev M
 let ιW:C(W,EuclideanSpace ℝ (Fin N)):=ιM.comp ⟨Subtype.val,continuous_subtype_val⟩
 let V:Set (EuclideanSpace ℝ (Fin N)):={x | ∃ hx:x∈UM,rM ⟨x,hx⟩∈Pset}
 have hV_o:IsOpen V:=by
  have:V=Subtype.val '' (rM⁻¹' Pset):=by ext x;simp[V]
  rw[this];exact hUM_o.isOpenMap_subtype_val _ (isClosed_singleton.isOpen_compl.preimage rM.continuous)
 have hmemW (w:W):ιW w∈V:=⟨hmemM w.val,by
  change rM ⟨ιM w.val,hmemM w.val⟩∈Pset
  rw[hretM w.val];intro h;exact w.property ⟨0,Metric.mem_ball_self zero_lt_one,by simpa[hf0] using h.symm⟩⟩
 let rW:C(↥V,W):=
  ⟨fun x=>HeliumPoincareH3.dk f hf 0 (by norm_num) ⟨rM ⟨x.val,x.property.1⟩,fun h=>x.property.2 (by simpa[hf0] using h)⟩,
   (HeliumPoincareH3.dk f hf 0 (by norm_num)).continuous.comp
    ((rM.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)⟩
 have hretW (w:W):rW ⟨ιW w,hmemW w⟩=w:=Subtype.ext <| by
  change (HeliumPoincareH3.dk f hf 0 (by norm_num) ⟨rM ⟨ιM w.val,hmemM w.val⟩,_⟩).val=w.val
  have hr:=hretM w.val
  have hne:w.val ≠ f 0:=by intro h;exact w.property ⟨0,Metric.mem_ball_self zero_lt_one,h.symm⟩
  have hne':rM ⟨ιM w.val,hmemM w.val⟩ ≠ f 0:=hr.symm▸hne
  have heq:(⟨rM ⟨ιM w.val,hmemM w.val⟩,hne'⟩:↥(({f 0}:Set M)ᶜ))=⟨w.val,hne⟩:=Subtype.ext hr
  exact (congrArg (fun z=>(HeliumPoincareH3.dk f hf 0 (by norm_num) z).val) heq).trans
   (HeliumPoincareH3.c6 f hf 0 (by norm_num) w.val w.property hne)
 have hM_ext (m:ℕ) (hm1:1<=m) (hm4:m < 4):HeliumPoincareH3.bt M (m+1):=by
  refine HeliumPoincareH3.dD e (by omega) ?_
  have hS:HeliumPoincareH3.bt (HeliumPoincareH3.cw 4) (m-1+2):=
   HeliumPoincareH3.ca (k:=m-1) fun x₀ φ =>
    HeliumPoincareH3.d9 (by omega) (by omega) x₀ φ
  rwa[show m-1+2=m+1 by omega] at hS
 have hW_ext_low (m:ℕ) (hm:m<=2):HeliumPoincareH3.bt W (m+1):=by
  cases m with
  | zero =>
   intro g
   have hpc:PathConnectedSpace M:=⟨⟨p₀⟩,fun a b=>by
    let S:Set M:={y | Joined a y}
    have hopen_j (y:M):∃ U:Set M,IsOpen U∧y∈U∧∀ z∈U,Joined y z:=by
     let ch:=chartAt HeliumPoincareH3.E4 y
     have hy:ch y∈ch.target:=ch.map_source (mem_chart_source _ y);obtain⟨δ,hδ,hsub⟩:=Metric.isOpen_iff.mp ch.open_target _ hy
     refine⟨ch.symm '' Metric.ball (ch y) δ,ch.isOpen_image_symm_of_subset_target Metric.isOpen_ball hsub,⟨ch y,Metric.mem_ball_self hδ,ch.left_inv (mem_chart_source _ y)⟩,?_⟩;rintro _ ⟨u,hu,rfl⟩
     refine⟨⟨⟨fun t=>ch.symm ((1-(t:ℝ))•ch y+(t:ℝ)•u),
      (ch.continuousOn_symm.mono hsub).comp_continuous
       (((continuous_const.sub continuous_subtype_val).smul continuous_const).add (continuous_subtype_val.smul continuous_const))
       fun t=>convex_ball (ch y) δ (Metric.mem_ball_self hδ) hu (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩,
      by simp[ch.left_inv (mem_chart_source _ y)],by simp⟩⟩
    have hcl:IsClopen S:=⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun y hy=>by
     obtain⟨U,hUo,hyU,hj⟩:=hopen_j y;exact⟨U,fun z hz haz=>hy (haz.trans (hj z hz).symm),hUo,hyU⟩),
     isOpen_iff_forall_mem_open.mpr fun y hy=>by
      obtain⟨U,hUo,hyU,hj⟩:=hopen_j y;exact⟨U,fun z hz=>hy.trans (hj z hz),hUo,hyU⟩⟩
    have hU:=hcl.eq_univ ⟨a,Joined.refl a⟩;exact show b∈S from hU.symm▸Set.mem_univ b⟩
   obtain⟨p⟩:=hpc.joined (g ⟨fun _ =>0,0,Or.inl rfl⟩).val (g ⟨fun _ =>1,0,Or.inr rfl⟩).val
   let GM:C(HeliumPoincareH3.aq 1,M):=⟨fun t=>p (t 0),p.continuous.comp (continuous_apply 0)⟩
   obtain⟨G,hG⟩:=HeliumPoincareH3.ee f hf (by omega) GM fun t ⟨i,hi⟩=>by
    have hi0:i=0:=Fin.eq_zero i;subst hi0;rcases hi with h0 | h1
    . have:t=fun _ =>0:=funext fun j=>by rw[Fin.eq_zero j];exact Subtype.ext h0
      rw[this];change p 0∈Wset;rw[p.source];exact (g _).property
    . have:t=fun _ =>1:=funext fun j=>by rw[Fin.eq_zero j];exact Subtype.ext h1
      rw[this];change p 1∈Wset;rw[p.target];exact (g _).property
   refine⟨G,fun t=>Subtype.ext ?_⟩
   rw[hG t.val t.property];obtain⟨i,hi⟩:=t.property;have hi0:i=0:=Fin.eq_zero i;subst hi0;rcases hi with h0 | h1
   . have he:t=⟨fun _ =>0,0,Or.inl rfl⟩:=Subtype.ext (funext fun j=>by rw[Fin.eq_zero j];exact Subtype.ext h0)
     rw[he];exact p.source
   . have he:t=⟨fun _ =>1,0,Or.inr rfl⟩:=Subtype.ext (funext fun j=>by rw[Fin.eq_zero j];exact Subtype.ext h1)
     rw[he];exact p.target
  | succ m' =>
   intro g
   obtain⟨GM,hGM⟩:=hM_ext (m'+1) (by omega) (by omega)
    ⟨fun t=>(g t).val,continuous_subtype_val.comp g.continuous⟩
   obtain⟨G,hG⟩:=HeliumPoincareH3.ee f hf (by omega) GM fun t ht=>by rw[hGM ⟨t,ht⟩];exact (g ⟨t,ht⟩).property
   exact⟨G,fun t=>Subtype.ext ((hG t.val t.property).trans (hGM t))⟩
 have hH_van:∀ k:ℕ,Subsingleton (HeliumPoincareH3.ag W ∅ (k+1)):=
  HeliumPoincareH3.eZ e (hM_ext 1 le_rfl (by omega)) f hf
 have hW_ext_all:∀ k:ℕ,HeliumPoincareH3.bt W (k+1):=by
  intro k;induction k using Nat.strong_induction_on with
  | h k ih =>
   by_cases hlow:k<=2
   . exact hW_ext_low k hlow
   . obtain⟨k',rfl⟩:∃ k',k=k'+3:=⟨k-3,by omega⟩
     exact HeliumPoincareH3.ca (k:=k'+2)
      (HeliumPoincareH3.fO (k:=k'+1) (fun j hj=>ih j (by omega)) (hH_van (k'+2)))
 exact HeliumPoincareH3.cX W N ιW V hV_o hmemW rW hretW hW_ext_all
