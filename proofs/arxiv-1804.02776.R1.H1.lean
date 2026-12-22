-- Credit: @walterreade
import OMAReductions.R_arxiv_1804_02776_R1
namespace H1Proof
open Finset (sum_congr mem_filter mem_univ sum_comm mul_sum sum_mul sum_add_distrib sum_sub_distrib card_pos sum_const sum_ite sum_filter sum_bij card_bij sum_le_sum mem_image mem_inter univ_inter filter_mem_eq_inter card_univ sum_neg_distrib sum_div sum_eq_single sum_subset sum_singleton mem_singleton card_filter)
open OMA.S_arxiv_1804_02776 (OrderedTuple)
open scoped BigOperators
open Classical
abbrev P (n:ℕ):=OMA.S_arxiv_1804_02776.Permutation n
abbrev sgn {n:ℕ} (σ:P n):ℝ:=OMA.S_arxiv_1804_02776.permutationSign σ
lemma qlz {n:ℕ}:sgn (1:P n)=1:=OMA.R_arxiv_1804_02776_R1.permutationSign_one
lemma vC {n:ℕ} (σ:P n):(sgn σ)^2=1:=OMA.R_arxiv_1804_02776_R1.permutationSign_sq σ
lemma qS {n:ℕ} (g h:P n):sgn (g*h)=sgn g*sgn h :=
 OMA.R_arxiv_1804_02776_R1.permutationSign_mul g h
lemma zW {n:ℕ} (σ:P n):sgn σ⁻¹=sgn σ:=OMA.R_arxiv_1804_02776_R1.permutationSign_inv σ
lemma qbw {n:ℕ} {i j:Fin n} (hij:i≠j):sgn (Equiv.swap i j)=-1 :=
 OMA.R_arxiv_1804_02776_R1.permutationSign_swap hij
lemma wh {n:ℕ} (σ:P n) (F:P n→ ℝ):(∑ g,F (g*σ))=∑ g,F g :=
 Equiv.sum_comp (Equiv.mulRight σ) F
lemma zA {n:ℕ} (σ:P n) (F:P n→ ℝ):(∑ g,F (σ*g))=∑ g,F g :=
 Equiv.sum_comp (Equiv.mulLeft σ) F
lemma qY {n:ℕ} (α:P n) (a:Fin n):α⁻¹ (α a)=a :=
 Equiv.symm_apply_apply α a
lemma vz {n:ℕ} (α:P n) (a:Fin n):α (α⁻¹ a)=a :=
 Equiv.apply_symm_apply α a
lemma vO {n:ℕ} (τ:P n) (i k:Fin n):τ⁻¹ i=k↔τ k=i:=by
 constructor
 ·intro h;rw [← h,vz]
 ·intro h;rw [← h,qY]
def qhe {α β:Type*} (e:α≃β):Equiv.Perm α →* Equiv.Perm β where
 toFun:=Equiv.permCongr e
 map_one':=by ext x;simp
 map_mul' a b:=by ext x;simp
def q2 {V:Type*} [Fintype V] (f g:V→ ℝ):ℝ:=∑ v,f v*g v
def q5 {V:Type*} [Fintype V] (f:V→ ℝ):ℝ:=∑ v,(f v)^2
def wr {n:ℕ} (f:P n→ ℝ):Prop :=
 (∑ g,f g)=0∧(∑ g,sgn g*f g)=0
def opR {n:ℕ} (w:P n→ ℝ) (f:P n→ ℝ):P n→ ℝ :=
 fun g=>∑ σ,w σ*f (g*σ)
def qy {n:ℕ} (σ:P n):ℕ :=
 (Finset.univ.filter (fun i:Fin n=>σ i=i)).card
def vu {n:ℕ} (σ:P n):ℕ:=σ.support.card
def q3 {n:ℕ} (σ:P n):Finset (P n) :=
 Finset.univ.filter (fun π:P n=>π.cycleType=σ.cycleType)
noncomputable def q1 {n:ℕ} (σ:P n):P n→ ℝ :=
 fun π=>if π∈q3 σ then (1:ℝ)/((q3 σ).card:ℝ) else 0
def qO (n:ℕ) (σ:P n) (μ:ℝ):Prop :=
 ∀ f:P n→ ℝ,wr f→ |q2 f (opR (q1 σ) f)|≤ μ*q5 f
def vp (n:ℕ) (σ:P n) (γ:ℝ):Prop :=
 ∀ f:P n→ ℝ,wr f→ q2 f (opR (q1 σ) f)≤ (1 - γ)*q5 f
lemma wb {V:Type*} [Fintype V] (f:V→ ℝ):q2 f f=q5 f:=by
 unfold q2 q5
 exact sum_congr rfl (fun v _=>(sq (f v)).symm)
lemma vt {V:Type*} [Fintype V] (f g:V→ ℝ):q2 f g=q2 g f:=by
 unfold q2
 exact sum_congr rfl (fun v _=>mul_comm (f v) (g v))
lemma vD {V:Type*} [Fintype V] (f:V→ ℝ):0≤ q5 f :=
 Finset.sum_nonneg (fun v _=>sq_nonneg (f v))
lemma qct {V:Type*} [Fintype V] (f:V→ ℝ) :
  q5 f=0↔∀ v,f v=0:=by
 unfold q5
 rw [Finset.sum_eq_zero_iff_of_nonneg (fun v _=>sq_nonneg (f v))]
 constructor
 ·intro h v
  exact sq_eq_zero_iff.mp (h v (mem_univ v))
 ·intro h v _
  simp [h v]
lemma zb {V:Type*} [Fintype V] (f₁ f₂ g:V→ ℝ) :
  q2 (fun v=>f₁ v+f₂ v) g=q2 f₁ g+q2 f₂ g:=by
 unfold q2
 rw [← sum_add_distrib]
 exact sum_congr rfl (fun v _=>add_mul _ _ _)
lemma vX {V:Type*} [Fintype V] (f g₁ g₂:V→ ℝ) :
  q2 f (fun v=>g₁ v+g₂ v)=q2 f g₁+q2 f g₂:=by
 rw [vt,zb,vt g₁,vt g₂]
lemma vF {V:Type*} [Fintype V] (f₁ f₂ g:V→ ℝ) :
  q2 (fun v=>f₁ v - f₂ v) g=q2 f₁ g - q2 f₂ g:=by
 unfold q2
 rw [← sum_sub_distrib]
 exact sum_congr rfl (fun v _=>sub_mul _ _ _)
lemma wB {V:Type*} [Fintype V] (f g₁ g₂:V→ ℝ) :
  q2 f (fun v=>g₁ v - g₂ v)=q2 f g₁ - q2 f g₂:=by
 rw [vt,vF,vt g₁,vt g₂]
lemma wS {V:Type*} [Fintype V] (c:ℝ) (f g:V→ ℝ) :
  q2 (fun v=>c*f v) g=c*q2 f g:=by
 unfold q2
 rw [mul_sum]
 exact sum_congr rfl (fun v _=>mul_assoc _ _ _)
lemma wf {V:Type*} [Fintype V] (c:ℝ) (f g:V→ ℝ) :
  q2 f (fun v=>c*g v)=c*q2 f g:=by
 rw [vt,wS,vt]
lemma qjn {V:Type*} [Fintype V] (f g:V→ ℝ) :
  (q2 f g)^2≤ q5 f*q5 g:=by
 unfold q2 q5
 exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
lemma zX {V:Type*} [Fintype V] (f g:V→ ℝ) :
  q5 (fun v=>f v+g v)=q5 f+2*q2 f g+q5 g:=by
 rw [← wb,zb,vX,vX,
  wb,wb,vt g f]
 ring
lemma qhr {V:Type*} [Fintype V] (f g:V→ ℝ) :
  q5 (fun v=>f v - g v)=q5 f - 2*q2 f g+q5 g:=by
 rw [← wb,vF,wB,wB,
  wb,wb,vt g f]
 ring
lemma qea {V:Type*} [Fintype V] (c:ℝ) (f:V→ ℝ) :
  q5 (fun v=>c*f v)=c^2*q5 f:=by
 rw [← wb,wS,wf,wb]
 ring
lemma vb {n:ℕ} (σ:P n):qy σ+vu σ=n:=by
 unfold qy vu
 have h1:Disjoint (Finset.univ.filter (fun i:Fin n=>σ i=i)) σ.support:=by
  rw [Finset.disjoint_left]
  intro i hi hmem
  rw [mem_filter] at hi
  rw [Equiv.Perm.mem_support] at hmem
  exact hmem hi.2
 have h0:Finset.univ.filter (fun i:Fin n=>σ i=i)∪σ.support=Finset.univ:=by
  ext i
  simp only [Finset.mem_union,mem_filter,mem_univ,true_and,
   Equiv.Perm.mem_support,iff_true]
  exact eq_or_ne (σ i) i
 rw [← Finset.card_union_of_disjoint h1,h0,card_univ,Fintype.card_fin]
lemma qhf {n:ℕ} (σ:P n):σ∈q3 σ:=by
 simp [q3]
lemma qdi {n:ℕ} (σ:P n):0< (q3 σ).card :=
 card_pos.mpr ⟨σ,qhf σ⟩
lemma qcy {n:ℕ} {σ τ:P n} (h:σ.cycleType=τ.cycleType) :
  q3 σ=q3 τ:=by
 simp [q3,h]
lemma vc {n:ℕ} {σ τ:P n} (h:σ.cycleType=τ.cycleType) :
  q1 σ=q1 τ:=by
 unfold q1
 rw [qcy h]
lemma qcz {n:ℕ} {σ τ:P n} {μ:ℝ}
  (h:σ.cycleType=τ.cycleType) (hb:qO n σ μ):qO n τ μ:=by
 unfold qO at hb ⊢
 rwa [← vc h]
lemma wY {n:ℕ} {σ τ:P n} {γ:ℝ}
  (h:σ.cycleType=τ.cycleType) (hb:vp n σ γ):vp n τ γ:=by
 unfold vp at hb ⊢
 rwa [← vc h]
lemma qla {n:ℕ} (σ π:P n):0≤ q1 σ π:=by
 unfold q1
 split_ifs
 ·positivity
 ·exact le_rfl
lemma wL {n:ℕ} (σ:P n):(∑ π,q1 σ π)=1:=by
 unfold q1
 rw [← sum_filter]
 have h0:Finset.univ.filter (fun π=>π∈q3 σ)=q3 σ:=by
  ext π;simp
 rw [h0,sum_const,nsmul_eq_mul]
 have h1:((q3 σ).card:ℝ)≠0:=Nat.cast_ne_zero.mpr (qdi σ).ne'
 field_simp [h1]
lemma qfa {n:ℕ} (σ π:P n):q1 σ π=q1 σ π⁻¹:=by
 unfold q1 q3
 have h:(π⁻¹).cycleType=π.cycleType:=Equiv.Perm.cycleType_inv π
 simp [h]
lemma qkm {n:ℕ} (σ π τ:P n):q1 σ (τ*π*τ⁻¹)=q1 σ π:=by
 unfold q1 q3
 have h:(τ*π*τ⁻¹).cycleType=π.cycleType:=Equiv.Perm.cycleType_conj
 simp [h]
lemma vq {n:ℕ} {σ:P n} {μ:ℝ} (h:qO n σ μ) :
  vp n σ (1 - μ):=by
 intro f hf
 have h1:=(le_abs_self (q2 f (opR (q1 σ) f))).trans (h f hf)
 linarith
lemma qkn {n:ℕ} (w:P n→ ℝ) (f₁ f₂:P n→ ℝ) :
  opR w (fun g=>f₁ g+f₂ g)=fun g=>opR w f₁ g+opR w f₂ g:=by
 ext g;unfold opR
 rw [← sum_add_distrib]
 exact sum_congr rfl (fun σ _=>mul_add _ _ _)
lemma qko {n:ℕ} (w:P n→ ℝ) (f₁ f₂:P n→ ℝ) :
  opR w (fun g=>f₁ g - f₂ g)=fun g=>opR w f₁ g - opR w f₂ g:=by
 ext g;unfold opR
 rw [← sum_sub_distrib]
 exact sum_congr rfl (fun σ _=>mul_sub _ _ _)
lemma qga {n:ℕ} (w:P n→ ℝ) (c:ℝ) (f:P n→ ℝ) :
  opR w (fun g=>c*f g)=fun g=>c*opR w f g:=by
 ext g;unfold opR
 rw [mul_sum]
 exact sum_congr rfl (fun σ _=>by ring)
lemma qkk {n:ℕ} {w:P n→ ℝ} (h1:∀ σ,w σ=w σ⁻¹) (f h:P n→ ℝ) :
  q2 f (opR w h)=q2 (opR w f) h:=by
 unfold q2 opR
 simp_rw [mul_sum,sum_mul]
 rw [sum_comm]
 conv_lhs =>
  rw [← Equiv.sum_comp (Equiv.inv (P n)) (fun σ=>∑ g,f g*(w σ*h (g*σ)))]
 have h0:∀ σ:P n,
   (∑ g,f g*(w σ⁻¹*h (g*σ⁻¹)))=∑ g,w σ*f (g*σ)*h g:=by
  intro σ
  conv_lhs =>
   rw [← Equiv.sum_comp (Equiv.mulRight σ) (fun g=>f g*(w σ⁻¹*h (g*σ⁻¹)))]
  refine sum_congr rfl (fun g _=>?_)
  change f (g*σ)*(w σ⁻¹*h (g*σ*σ⁻¹))=w σ*f (g*σ)*h g
  rw [mul_inv_cancel_right,← h1 σ]
  ring
 simp_rw [Equiv.inv_apply,h0]
 rw [sum_comm]
lemma qkb {n:ℕ} {f₁ f₂:P n→ ℝ} (h₁:wr f₁) (h₂:wr f₂) :
  wr (fun g=>f₁ g+f₂ g):=by
 constructor
 ·rw [sum_add_distrib,h₁.1,h₂.1,add_zero]
 ·simp_rw [mul_add]
  rw [sum_add_distrib,h₁.2,h₂.2,add_zero]
lemma qkc {n:ℕ} {f₁ f₂:P n→ ℝ} (h₁:wr f₁) (h₂:wr f₂) :
  wr (fun g=>f₁ g - f₂ g):=by
 constructor
 ·rw [sum_sub_distrib,h₁.1,h₂.1,sub_zero]
 ·simp_rw [mul_sub]
  rw [sum_sub_distrib,h₁.2,h₂.2,sub_zero]
lemma qdf {n:ℕ} (c:ℝ) {f:P n→ ℝ} (hf:wr f) :
  wr (fun g=>c*f g):=by
 constructor
 ·rw [← mul_sum,hf.1,mul_zero]
 ·have h1:(∑ g,sgn g*(c*f g))=c*∑ g,sgn g*f g:=by
   rw [mul_sum]
   exact sum_congr rfl (fun g _=>by ring)
  rw [h1,hf.2,mul_zero]
lemma qgb {n:ℕ} (w:P n→ ℝ) {f:P n→ ℝ} (hf:wr f) :
  wr (opR w f):=by
 constructor
 ·unfold opR
  rw [sum_comm]
  refine Finset.sum_eq_zero (fun σ _=>?_)
  rw [← mul_sum,wh σ f,hf.1,mul_zero]
 ·unfold opR
  simp_rw [mul_sum]
  rw [sum_comm]
  refine Finset.sum_eq_zero (fun σ _=>?_)
  have h0:(∑ g,sgn g*(w σ*f (g*σ))) =
    w σ*sgn σ*∑ g,sgn (g*σ)*f (g*σ):=by
   rw [mul_sum]
   refine sum_congr rfl (fun g _=>?_)
   rw [qS g σ]
   have hs:=vC σ
   calc sgn g*(w σ*f (g*σ))
    _=w σ*(sgn σ)^2*(sgn g*f (g*σ)):=by rw [hs];ring
    _=w σ*sgn σ*(sgn g*sgn σ*f (g*σ)):=by ring
  rw [h0,wh σ (fun g=>sgn g*f g),hf.2,mul_zero]
lemma qfl {n:ℕ} {w:P n→ ℝ} (h14:∀ σ,w σ=w σ⁻¹)
  {μ:ℝ} (hμ:0≤ μ)
  (h9:∀ f:P n→ ℝ,wr f→ |q2 f (opR w f)|≤ μ*q5 f)
  (f:P n→ ℝ) (hf:wr f) :
  q5 (opR w f)≤ μ^2*q5 f:=by
 let h:=opR w f
 have hh:wr h:=qgb w hf
 by_cases hh0:q5 h=0
 ·rw [hh0];exact mul_nonneg (sq_nonneg μ) (vD f)
 by_cases hf0:q5 f=0
 ·have hfz:=(qct f).mp hf0
  have hhz:∀ g,h g=0:=fun g=>by simp [h,opR,hfz]
  rw [(qct h).mpr hhz,hf0,mul_zero]
 have h6:0< q5 f:=lt_of_le_of_ne (vD f) (Ne.symm hf0)
 have h5:0< q5 h:=lt_of_le_of_ne (vD h) (Ne.symm hh0)
 let a:ℝ:=Real.sqrt (q5 h)
 let b:ℝ:=Real.sqrt (q5 f)
 have h8:0< a:=Real.sqrt_pos.mpr h5
 have h7:0< b:=Real.sqrt_pos.mpr h6
 have h10:a^2=q5 h:=Real.sq_sqrt h5.le
 have h11:b^2=q5 f:=Real.sq_sqrt h6.le
 let u₁:P n→ ℝ:=fun g=>a*f g+b*h g
 let u₂:P n→ ℝ:=fun g=>a*f g - b*h g
 have hu₁:wr u₁:=qkb (qdf a hf) (qdf b hh)
 have hu₂:wr u₂:=qkc (qdf a hf) (qdf b hh)
 have h13:q2 u₁ (opR w u₁) - q2 u₂ (opR w u₂)=4*a*b*q5 h:=by
  have hop₁:opR w u₁=fun g=>a*h g+b*opR w h g:=by
   dsimp [u₁,h];rw [qkn,qga,qga]
  have hop₂:opR w u₂=fun g=>a*h g - b*opR w h g:=by
   dsimp [u₂,h];rw [qko,qga,qga]
  rw [hop₁,hop₂]
  dsimp [u₁,u₂]
  simp only [zb,vX,vF,wB,
   wS,wf]
  have h4:q2 f (opR w h)=q5 h:=by
   rw [qkk h14 f h]
   exact wb h
  have hhh:q2 h h=q5 h:=wb h
  rw [h4,hhh]
  ring
 have h0:q5 u₁+q5 u₂=4*q5 h*q5 f:=by
  dsimp [u₁,u₂]
  rw [zX,qhr,qea,qea,h10,h11]
  ring
 have hbd₁:=h9 u₁ hu₁
 have hbd₂:=h9 u₂ hu₂
 have h3:q2 u₁ (opR w u₁) - q2 u₂ (opR w u₂) ≤
   μ*(q5 u₁+q5 u₂):=by
  have h1:=le_abs_self (q2 u₁ (opR w u₁))
  have h2:=neg_le_abs (q2 u₂ (opR w u₂))
  linarith
 rw [h13,h0] at h3
 have hab:a*b≤ μ*b^2:=by
  rw [h11]
  nlinarith
 have h12:a≤ μ*b:=by nlinarith
 calc q5 h=a^2:=h10.symm
  _≤ (μ*b)^2:=by nlinarith
  _=μ^2*b^2:=by ring
  _=μ^2*q5 f:=by rw [h11]
lemma qep {n:ℕ} {w:P n→ ℝ} (hw1:(∑ σ,w σ)=1)
  {f:P n→ ℝ} (hf1:q5 f=1) :
  (∑ σ,w σ*∑ g,(f (g*σ) - 1*f g)^2)/2=1 - q2 f (opR w f):=by
 have h0:∀ σ:P n,
   (∑ g,(f (g*σ) - 1*f g)^2)=2 - 2*∑ g,f g*f (g*σ):=by
  intro σ
  have h2:∀ g:P n,
    (f (g*σ) - 1*f g)^2=(f (g*σ))^2+(f g)^2 - 2*(f g*f (g*σ)):=by
   intro g;ring
  simp_rw [h2]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [wh σ (fun g=>(f g)^2)]
  change q5 f+q5 f - 2*∑ g,f g*f (g*σ)=_
  rw [hf1]
  ring
 simp_rw [h0]
 have h1:(∑ σ,w σ*(2 - 2*∑ g,f g*f (g*σ))) =
   2*(∑ σ,w σ) - 2*q2 f (opR w f):=by
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  congr 1
  ·rw [mul_sum]
   exact sum_congr rfl (fun σ _=>mul_comm _ _)
  ·unfold q2 opR
   simp_rw [mul_sum]
   rw [sum_comm]
   refine sum_congr rfl (fun σ _=>?_)
   refine sum_congr rfl (fun g _=>by ring)
 rw [h1,hw1]
 ring
lemma wc {n:ℕ} (σ:P n) (Φ:P n→ ℝ) :
  (∑ π,q1 σ π*Φ π)=(1/(n.factorial:ℝ))*∑ τ:P n,Φ (τ*σ*τ⁻¹):=by
 let φ:P n→ P n:=fun τ=>τ*σ*τ⁻¹
 let M:ℕ:=(Finset.univ.filter (fun τ:P n=>φ τ=σ)).card
 have h1:∀ π∈q3 σ,(Finset.univ.filter (fun τ:P n=>φ τ=π)).card=M:=by
  intro π hπ
  rw [q3,mem_filter] at hπ
  have h9:IsConj σ π:=(Equiv.Perm.isConj_iff_cycleType_eq).mpr hπ.2.symm
  rw [isConj_iff] at h9
  obtain ⟨c,hc⟩:=h9
  symm
  refine card_bij (fun τ _=>c*τ) ?_ ?_ ?_
  ·intro τ hτ
   rw [mem_filter] at hτ ⊢
   refine ⟨mem_univ _,?_⟩
   change c*τ*σ*(c*τ)⁻¹=π
   have hτ':τ*σ*τ⁻¹=σ:=hτ.2
   calc c*τ*σ*(c*τ)⁻¹
    _=c*(τ*σ*τ⁻¹)*c⁻¹:=by group
    _=c*σ*c⁻¹:=by rw [hτ']
    _=π:=hc
  ·intro τ₁ _ τ₂ _ heq
   exact mul_left_cancel heq
  ·intro τ' hτ'
   rw [mem_filter] at hτ'
   refine ⟨c⁻¹*τ',?_,by simp⟩
   rw [mem_filter]
   refine ⟨mem_univ _,?_⟩
   change c⁻¹*τ'*σ*(c⁻¹*τ')⁻¹=σ
   have hτ'':τ'*σ*τ'⁻¹=π:=hτ'.2
   calc c⁻¹*τ'*σ*(c⁻¹*τ')⁻¹
    _=c⁻¹*(τ'*σ*τ'⁻¹)*c:=by group
    _=c⁻¹*π*c:=by rw [hτ'']
    _=c⁻¹*(c*σ*c⁻¹)*c:=by rw [← hc]
    _=σ:=by group
 have h3:∀ π∉q3 σ,(Finset.univ.filter (fun τ:P n=>φ τ=π)).card=0:=by
  intro π hπ
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro τ _ hφ
  apply hπ
  rw [q3,mem_filter]
  refine ⟨mem_univ _,?_⟩
  rw [← hφ]
  exact Equiv.Perm.cycleType_conj
 have h0:∀ Ψ:P n→ ℝ,(∑ τ:P n,Ψ (φ τ))=(M:ℝ)*∑ π∈q3 σ,Ψ π:=by
  intro Ψ
  rw [← Finset.sum_fiberwise_of_maps_to (fun τ _=>mem_univ (φ τ)) (fun τ=>Ψ (φ τ))]
  rw [← sum_subset (Finset.subset_univ (q3 σ))]
  ·rw [mul_sum]
   refine sum_congr rfl (fun π hπ=>?_)
   rw [sum_congr rfl (fun τ hτ=>by rw [(mem_filter.mp hτ).2]),
    sum_const,h1 π hπ,nsmul_eq_mul]
  ·intro π _ hπ
   have h11:Finset.univ.filter (fun τ:P n=>φ τ=π)=∅ :=
    Finset.card_eq_zero.mp (h3 π hπ)
   rw [h11,Finset.sum_empty]
 have h5:(n.factorial:ℝ)=(M:ℝ)*((q3 σ).card:ℝ):=by
  have h2:=h0 (fun _=>(1:ℝ))
  simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
   nsmul_eq_mul,mul_one] at h2
  exact h2
 have h4:(n.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 have h6:((q3 σ).card:ℝ)≠0:=Nat.cast_ne_zero.mpr (qdi σ).ne'
 have h10:(∑ π,q1 σ π*Φ π)=(1/((q3 σ).card:ℝ))*∑ π∈q3 σ,Φ π:=by
  unfold q1
  rw [mul_sum]
  rw [← sum_subset (Finset.subset_univ (q3 σ))]
  ·refine sum_congr rfl (fun π hπ=>by simp [hπ])
  ·intro π _ hπ;simp [hπ]
 rw [h10,h0 Φ]
 have h7:(M:ℝ)/(n.factorial:ℝ)=1/((q3 σ).card:ℝ):=by
  rw [h5]
  have h8:(M:ℝ)≠0:=by
   intro hM0
   rw [hM0,zero_mul] at h5
   exact h4 h5
  field_simp [h6,h8]
 calc (1/((q3 σ).card:ℝ))*∑ π∈q3 σ,Φ π
  _=((M:ℝ)/(n.factorial:ℝ))*∑ π∈q3 σ,Φ π:=by rw [h7]
  _=(1/(n.factorial:ℝ))*((M:ℝ)*∑ π∈q3 σ,Φ π):=by ring
lemma zR {n:ℕ} {w:P n→ ℝ}
  (h2:∀ σ τ,w (τ*σ*τ⁻¹)=w σ) (Φ:P n→ ℝ) :
  (∑ σ,w σ*Φ σ)=∑ σ,w σ*∑ π,q1 σ π*Φ π:=by
 simp_rw [wc]
 have h1:(∑ σ,w σ*((1/(n.factorial:ℝ))*∑ τ:P n,Φ (τ*σ*τ⁻¹))) =
   (1/(n.factorial:ℝ))*∑ τ:P n,∑ σ:P n,w σ*Φ (τ*σ*τ⁻¹):=by
  simp_rw [← mul_assoc,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun τ _=>?_)
  refine sum_congr rfl (fun σ _=>by ring)
 rw [h1]
 have h0:∀ τ:P n,(∑ σ:P n,w σ*Φ (τ*σ*τ⁻¹))=∑ σ:P n,w σ*Φ σ:=by
  intro τ
  let e:P n≃P n :=
   {
    toFun:=fun σ=>τ⁻¹*σ*τ
    invFun:=fun σ=>τ*σ*τ⁻¹
    left_inv:=fun σ=>by group
    right_inv:=fun σ=>by group }
  conv_lhs=>rw [← Equiv.sum_comp e (fun σ=>w σ*Φ (τ*σ*τ⁻¹))]
  refine sum_congr rfl (fun σ _=>?_)
  have he1:τ*(τ⁻¹*σ*τ)*τ⁻¹=σ:=by group
  have hw1:w (τ⁻¹*σ*τ)=w σ:=by
   have:=h2 σ τ⁻¹
   simpa using this
  change w (τ⁻¹*σ*τ)*Φ (τ*(τ⁻¹*σ*τ)*τ⁻¹)=w σ*Φ σ
  rw [he1,hw1]
 simp_rw [h0,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
  nsmul_eq_mul]
 have h3:(n.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 field_simp [h3]
lemma qdj {n:ℕ} (a b:Fin n) :
  (Finset.univ.filter (fun τ:P n=>τ a=b)).card=(n - 1).factorial:=by
 cases n with
 | zero=>exact Fin.elim0 a
 | succ m =>
  simp only [Nat.add_sub_cancel]
  let Sa:Finset (Fin (m+1)):=Finset.univ.erase a
  have hSa:Fintype.card {x:Fin (m+1) // x∈Sa}=m:=by
   rw [Fintype.card_coe,Finset.card_erase_of_mem (mem_univ a),
    card_univ,Fintype.card_fin]
   omega
  let e_a:Fin m≃{x:Fin (m+1) // x∈Sa}:=Fintype.equivOfCardEq (by rw [Fintype.card_fin,hSa])
  have h0:(Finset.univ.filter (fun τ:P (m+1)=>τ a=b)).card =
    Fintype.card (P m):=by
   let α:P (m+1):=Equiv.swap a b
   have hα:α a=b:=Equiv.swap_apply_left a b
   symm
   refine card_bij
    (fun (η:P m) _=>α*Equiv.Perm.ofSubtype ((Equiv.permCongr e_a) η)) ?_ ?_ ?_
   ·intro η _
    rw [mem_filter]
    refine ⟨mem_univ _,?_⟩
    change α (Equiv.Perm.ofSubtype ((Equiv.permCongr e_a) η) a)=b
    have h3:Equiv.Perm.ofSubtype ((Equiv.permCongr e_a) η) a=a :=
     Equiv.Perm.ofSubtype_apply_of_not_mem ((Equiv.permCongr e_a) η) (by simp [Sa])
    rw [h3,hα]
   ·intro η₁ _ η₂ _ heq
    have h1:=mul_left_cancel heq
    have h2:=Equiv.Perm.ofSubtype_injective h1
    exact (Equiv.permCongr e_a).injective h2
   ·intro τ hτ
    rw [mem_filter] at hτ
    let τ₀:P (m+1):=α⁻¹*τ
    have hτ₀a:τ₀ a=a:=by
     change α⁻¹ (τ a)=a
     rw [hτ.2,← hα,qY]
    let sub:Equiv.Perm {x:Fin (m+1) // x∈Sa} :=
     {
      toFun:=fun x=>⟨τ₀ x.1,by
       have hx:=Finset.ne_of_mem_erase x.2
       exact Finset.mem_erase.mpr ⟨fun h=>hx (τ₀.injective (h.trans hτ₀a.symm)),mem_univ _⟩⟩
      invFun:=fun x=>⟨τ₀⁻¹ x.1,by
       have hx:=Finset.ne_of_mem_erase x.2
       exact Finset.mem_erase.mpr ⟨fun h=>hx (by
        have h1:=congr_arg τ₀ h;rw [vz,hτ₀a] at h1;exact h1),mem_univ _⟩⟩
      left_inv:=fun x=>Subtype.ext (by simp)
      right_inv:=fun x=>Subtype.ext (by simp) }
    refine ⟨(Equiv.permCongr e_a).symm sub,mem_univ _,?_⟩
    simp only [Equiv.apply_symm_apply]
    have hof:Equiv.Perm.ofSubtype sub=τ₀:=by
     refine Equiv.Perm.ext (fun x=>?_)
     by_cases hx:x∈Sa
     ·rw [Equiv.Perm.ofSubtype_apply_of_mem sub hx];rfl
     ·rw [Equiv.Perm.ofSubtype_apply_of_not_mem sub hx]
      have hxa:x=a:=by simpa [Sa] using hx
      subst hxa;exact hτ₀a.symm
    rw [hof]
    simp [τ₀]
  rw [h0,Fintype.card_perm,Fintype.card_fin]
lemma qbf {n:ℕ} {a₁ a₂ b₁ b₂:Fin n} (ha:a₁≠a₂) (hb:b₁≠b₂) :
  (Finset.univ.filter (fun τ:P n=>τ a₁=b₁∧τ a₂=b₂)).card=(n - 2).factorial:=by
 have hn2:2≤ n:=by
  have hle:({a₁,a₂}:Finset (Fin n)).card≤ n:=by
   simpa using Finset.card_le_univ ({a₁,a₂}:Finset (Fin n))
  rw [Finset.card_pair ha] at hle
  exact hle
 obtain ⟨m,rfl⟩:∃ m,n=m+2:=⟨n - 2,by omega⟩
 simp only [Nat.add_sub_cancel]
 let u:OrderedTuple 2 (m+2) :=
  ⟨fun i=>if i.val=0 then a₁ else a₂,by
   intro i j hij
   fin_cases i <;> fin_cases j <;> simp_all⟩
 let v:OrderedTuple 2 (m+2) :=
  ⟨fun i=>if i.val=0 then b₁ else b₂,by
   intro i j hij
   fin_cases i <;> fin_cases j <;> simp_all⟩
 obtain ⟨α,hα⟩:=OMA.R_arxiv_1804_02776_R1.exists_perm_tupleAction u v
 have hα₁:α a₁=b₁:=by
  have:=congr_fun (congr_arg DFunLike.coe hα) ⟨0,by omega⟩
  simpa [OMA.S_arxiv_1804_02776.tupleAction,u,v] using this
 have hα₂:α a₂=b₂:=by
  have:=congr_fun (congr_arg DFunLike.coe hα) ⟨1,by omega⟩
  simpa [OMA.S_arxiv_1804_02776.tupleAction,u,v] using this
 let Sfs:Finset (Fin (m+2)):=Finset.univ.filter (fun x=>x≠a₁∧x≠a₂)
 have h0:Fintype.card {x:Fin (m+2) // x∈Sfs}=m:=by
  rw [Fintype.card_coe]
  have h2:Sfs=Finset.univ \ {a₁,a₂}:=by ext x;simp [Sfs,not_or]
  rw [h2,Finset.card_sdiff_of_subset (Finset.subset_univ _),card_univ,Fintype.card_fin,
   Finset.card_pair ha]
  omega
 let eS:Fin m≃{x:Fin (m+2) // x∈Sfs}:=Fintype.equivOfCardEq (by rw [Fintype.card_fin,h0])
 have h3:(Finset.univ.filter (fun τ:P (m+2)=>τ a₁=b₁∧τ a₂=b₂)).card =
   Fintype.card (P m):=by
  symm
  refine card_bij
   (fun (η:P m) _=>α*Equiv.Perm.ofSubtype ((Equiv.permCongr eS) η)) ?_ ?_ ?_
  ·intro η _
   rw [mem_filter]
   refine ⟨mem_univ _,?_,?_⟩
   ·change α (Equiv.Perm.ofSubtype ((Equiv.permCongr eS) η) a₁)=b₁
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [Sfs]),hα₁]
   ·change α (Equiv.Perm.ofSubtype ((Equiv.permCongr eS) η) a₂)=b₂
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [Sfs]),hα₂]
  ·intro η₁ _ η₂ _ heq
   exact (Equiv.permCongr eS).injective (Equiv.Perm.ofSubtype_injective (mul_left_cancel heq))
  ·intro τ hτ
   rw [mem_filter] at hτ
   let τ₀:P (m+2):=α⁻¹*τ
   have hτ₀₁:τ₀ a₁=a₁:=by
    change α⁻¹ (τ a₁)=a₁;rw [hτ.2.1,← hα₁,qY]
   have hτ₀₂:τ₀ a₂=a₂:=by
    change α⁻¹ (τ a₂)=a₂;rw [hτ.2.2,← hα₂,qY]
   let sub:Equiv.Perm {x:Fin (m+2) // x∈Sfs} :=
    {
     toFun:=fun x=>⟨τ₀ x.1,by
      have hx:=(mem_filter.mp x.2).2
      exact mem_filter.mpr ⟨mem_univ _,
       fun h=>hx.1 (τ₀.injective (h.trans hτ₀₁.symm)),
       fun h=>hx.2 (τ₀.injective (h.trans hτ₀₂.symm))⟩⟩
     invFun:=fun x=>⟨τ₀⁻¹ x.1,by
      have hx:=(mem_filter.mp x.2).2
      exact mem_filter.mpr ⟨mem_univ _,
       fun h=>hx.1 (by have h1:=congr_arg τ₀ h;rw [vz,hτ₀₁] at h1;exact h1),
       fun h=>hx.2 (by have h1:=congr_arg τ₀ h;rw [vz,hτ₀₂] at h1;exact h1)⟩⟩
     left_inv:=fun x=>Subtype.ext (by simp)
     right_inv:=fun x=>Subtype.ext (by simp) }
   refine ⟨(Equiv.permCongr eS).symm sub,mem_univ _,?_⟩
   simp only [Equiv.apply_symm_apply]
   have hof:Equiv.Perm.ofSubtype sub=τ₀:=by
    refine Equiv.Perm.ext (fun x=>?_)
    by_cases hx:x∈Sfs
    ·rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx];rfl
    ·rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
     simp only [Sfs,mem_filter,mem_univ,true_and,not_and_or,not_not] at hx
     rcases hx with rfl | rfl
     ·exact hτ₀₁.symm
     ·exact hτ₀₂.symm
   rw [hof]
   simp [τ₀]
 rw [h3,Fintype.card_perm,Fintype.card_fin]
lemma qeq {n:ℕ} (σ:P n) (i:Fin n) :
  (Finset.univ.filter (fun τ:P n=>(τ*σ*τ⁻¹) i=i)).card =
   qy σ*(n - 1).factorial:=by
 have h3:(Finset.univ.filter (fun τ:P n=>(τ*σ*τ⁻¹) i=i)).card =
   ∑ k:Fin n,(Finset.univ.filter (fun τ:P n=>τ⁻¹ i=k∧(τ*σ*τ⁻¹) i=i)).card:=by
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun τ:P n=>τ⁻¹ i)
   (t:=Finset.univ) (fun _ _=>mem_univ _)]
  refine sum_congr rfl (fun k _=>?_)
  congr 1;ext τ;simp only [mem_filter,mem_univ,true_and];exact and_comm
 rw [h3]
 have h0:∀ k:Fin n,
   (Finset.univ.filter (fun τ:P n=>τ⁻¹ i=k∧(τ*σ*τ⁻¹) i=i)).card =
    if σ k=k then (n - 1).factorial else 0:=by
  intro k
  by_cases hk:σ k=k
  ·rw [if_pos hk]
   have heq:Finset.univ.filter (fun τ:P n=>τ⁻¹ i=k∧(τ*σ*τ⁻¹) i=i) =
     Finset.univ.filter (fun τ:P n=>τ k=i):=by
    ext τ
    simp only [mem_filter,mem_univ,true_and]
    constructor
    ·intro ⟨h1,_⟩;exact (vO τ i k).mp h1
    ·intro h1
     have h1':τ⁻¹ i=k:=(vO τ i k).mpr h1
     refine ⟨h1',?_⟩
     change τ (σ (τ⁻¹ i))=i
     rw [h1',hk,h1]
   rw [heq,qdj]
  ·rw [if_neg hk,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
   intro τ _ ⟨h1,h2⟩
   apply hk
   have h1':τ k=i:=(vO τ i k).mp h1
   change τ (σ (τ⁻¹ i))=i at h2
   rw [h1] at h2
   exact τ.injective (h2.trans h1'.symm)
 simp_rw [h0,← sum_filter,sum_const,smul_eq_mul]
 rfl
lemma qfm {n:ℕ} (σ:P n) {i j:Fin n} (hij:i≠j) :
  (Finset.univ.filter (fun τ:P n=>(τ*σ*τ⁻¹) i=j)).card =
   vu σ*(n - 2).factorial:=by
 have h3:(Finset.univ.filter (fun τ:P n=>(τ*σ*τ⁻¹) i=j)).card =
   ∑ k:Fin n,(Finset.univ.filter (fun τ:P n=>τ⁻¹ i=k∧(τ*σ*τ⁻¹) i=j)).card:=by
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun τ:P n=>τ⁻¹ i)
   (t:=Finset.univ) (fun _ _=>mem_univ _)]
  refine sum_congr rfl (fun k _=>?_)
  congr 1;ext τ;simp only [mem_filter,mem_univ,true_and];exact and_comm
 rw [h3]
 have h0:∀ k:Fin n,
   (Finset.univ.filter (fun τ:P n=>τ⁻¹ i=k∧(τ*σ*τ⁻¹) i=j)).card =
    if σ k≠k then (n - 2).factorial else 0:=by
  intro k
  by_cases hk:σ k≠k
  ·rw [if_pos hk]
   have heq:Finset.univ.filter (fun τ:P n=>τ⁻¹ i=k∧(τ*σ*τ⁻¹) i=j) =
     Finset.univ.filter (fun τ:P n=>τ k=i∧τ (σ k)=j):=by
    ext τ
    simp only [mem_filter,mem_univ,true_and]
    constructor
    ·intro ⟨h1,h2⟩
     have h1':τ k=i:=(vO τ i k).mp h1
     change τ (σ (τ⁻¹ i))=j at h2
     rw [h1] at h2
     exact ⟨h1',h2⟩
    ·intro ⟨h1,h2⟩
     have h1':τ⁻¹ i=k:=(vO τ i k).mpr h1
     refine ⟨h1',?_⟩
     change τ (σ (τ⁻¹ i))=j
     rw [h1',h2]
   rw [heq,qbf (Ne.symm hk) hij]
  ·rw [if_neg hk,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
   intro τ _ ⟨h1,h2⟩
   have h4:σ k=k:=not_ne_iff.mp hk
   have h1':τ k=i:=(vO τ i k).mp h1
   change τ (σ (τ⁻¹ i))=j at h2
   rw [h1,h4,h1'] at h2
   exact hij h2
 simp_rw [h0,← sum_filter,sum_const,smul_eq_mul]
 congr 1
lemma qgc {n:ℕ} (hn2:2≤ n) (σ:P n) (f:Fin n→ ℝ)
  (hf0:(∑ i,f i)=0) (i:Fin n) :
  (∑ π,q1 σ π*f (π i))=(((qy σ:ℝ) - 1)/((n:ℝ) - 1))*f i:=by
 rw [wc]
 have hsum_τ:(∑ τ:P n,f ((τ*σ*τ⁻¹) i)) =
   ∑ j:Fin n,((Finset.univ.filter (fun τ:P n=>(τ*σ*τ⁻¹) i=j)).card:ℝ)*f j:=by
  rw [← Finset.sum_fiberwise_of_maps_to (fun τ _=>mem_univ ((τ*σ*τ⁻¹) i))
   (fun τ=>f ((τ*σ*τ⁻¹) i))]
  refine sum_congr rfl (fun j _=>?_)
  rw [sum_congr rfl (fun τ hτ=>by rw [(mem_filter.mp hτ).2]),
   sum_const,nsmul_eq_mul]
 rw [hsum_τ]
 have h4:(∑ j:Fin n,((Finset.univ.filter (fun τ:P n=>(τ*σ*τ⁻¹) i=j)).card:ℝ)*f j) =
   ((qy σ*(n - 1).factorial:ℕ):ℝ)*f i +
    ((vu σ*(n - 2).factorial:ℕ):ℝ)*∑ j∈Finset.univ.erase i,f j:=by
  rw [← Finset.add_sum_erase _ _ (mem_univ i),qeq]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl (fun j hj=>?_)
  have hij:i≠j:=(Finset.ne_of_mem_erase hj).symm
  rw [qfm σ hij]
 have h3:(∑ j∈Finset.univ.erase i,f j)=-f i:=by
  have h1:=Finset.add_sum_erase Finset.univ f (mem_univ i)
  linarith
 rw [h4,h3]
 have hfs:(qy σ:ℝ)+(vu σ:ℝ)=(n:ℝ):=by
  exact_mod_cast vb σ
 have h9:((n - 1).factorial:ℝ)=((n:ℝ) - 1)*((n - 2).factorial:ℝ):=by
  obtain ⟨m,rfl⟩:∃ m,n=m+2:=⟨n - 2,by omega⟩
  simp only [Nat.add_sub_cancel,Nat.add_sub_cancel_right]
  have h:(m+1).factorial=(m+1)*m.factorial:=Nat.factorial_succ m
  push_cast [h]
  ring
 have h6:(n.factorial:ℝ)=(n:ℝ)*((n:ℝ) - 1)*((n - 2).factorial:ℝ):=by
  obtain ⟨m,rfl⟩:∃ m,n=m+2:=⟨n - 2,by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1:(m+2).factorial=(m+2)*(m+1).factorial:=Nat.factorial_succ (m+1)
  have h2:(m+1).factorial=(m+1)*m.factorial:=Nat.factorial_succ m
  push_cast [h1,h2]
  ring
 have h8:(n:ℝ)≠0:=by positivity
 have h5:((n:ℝ) - 1)≠0:=by
  have:(2:ℝ)≤ (n:ℝ):=by exact_mod_cast hn2
  linarith
 have h0:((n - 2).factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
 push_cast
 rw [h9,h6]
 have h7:(vu σ:ℝ)=(n:ℝ) - (qy σ:ℝ):=by linarith
 rw [h7]
 field_simp [h8,h5,h0]
 ring
lemma qid {n:ℕ} (hn2:2≤ n) (w:P n→ ℝ)
  (hw:∀ σ,0≤ w σ) (hw1:(∑ σ,w σ)=1)
  (h7:∀ σ τ,w (τ*σ*τ⁻¹)=w σ) :
  OMA.S_arxiv_1804_02776.tupleGap 1 w false =
   ∑ σ,w σ*((vu σ:ℝ)/((n:ℝ) - 1)):=by
 let e1:Fin n≃OrderedTuple 1 n :=
  {
   toFun:=fun i=>⟨fun _=>i,fun a b _=>Subsingleton.elim a b⟩
   invFun:=fun v=>v ⟨0,by omega⟩
   left_inv:=fun i=>rfl
   right_inv:=fun v=>by
    refine Function.Embedding.ext (fun a=>?_)
    have ha:a=⟨0,by omega⟩:=Subsingleton.elim _ _
    rw [ha];rfl }
 have h2:∀ (σ:P n) (i:Fin n),
   OMA.S_arxiv_1804_02776.tupleAction σ (e1 i)=e1 (σ i):=by
  intro σ i;ext a;rfl
 have h0:∀ f:OrderedTuple 1 n→ ℝ,
   (∑ v,(f v)^2)=1→ (∑ v,f v)=0 →
   (∑ σ,w σ*∑ v,(f (OMA.S_arxiv_1804_02776.tupleAction σ v) - 1*f v)^2)/2 =
    ∑ σ,w σ*((vu σ:ℝ)/((n:ℝ) - 1)):=by
  intro f hf1 hf0
  let g:Fin n→ ℝ:=fun i=>f (e1 i)
  have hg1:(∑ i:Fin n,(g i)^2)=1:=by
   simpa [g] using Equiv.sum_comp e1 (fun v=>(f v)^2) |>.trans hf1
  have hg0:(∑ i:Fin n,g i)=0:=by
   simpa [g] using Equiv.sum_comp e1 f |>.trans hf0
  have h4:∀ σ:P n,
    (∑ v,(f (OMA.S_arxiv_1804_02776.tupleAction σ v) - 1*f v)^2) =
     2 - 2*∑ i:Fin n,g i*g (σ i):=by
   intro σ
   rw [← Equiv.sum_comp e1 (fun v=>(f (OMA.S_arxiv_1804_02776.tupleAction σ v) - 1*f v)^2)]
   simp_rw [h2]
   have h10:∀ i:Fin n,(g (σ i) - 1*g i)^2=(g (σ i))^2+(g i)^2 - 2*(g i*g (σ i)):=by
    intro i;ring
   change (∑ i:Fin n,(g (σ i) - 1*g i)^2)=_
   simp_rw [h10]
   rw [sum_sub_distrib,sum_add_distrib,← mul_sum,
    Equiv.sum_comp σ (fun i=>(g i)^2),hg1]
   ring
  simp_rw [h4]
  have h6:(∑ σ,w σ*(2 - 2*∑ i:Fin n,g i*g (σ i))) =
    2 - 2*∑ σ,w σ*∑ i:Fin n,g i*g (σ i):=by
   simp_rw [mul_sub]
   rw [sum_sub_distrib]
   congr 1
   ·rw [← sum_mul,hw1];ring
   ·rw [mul_sum]
    exact sum_congr rfl (fun σ _=>by ring)
  rw [h6]
  rw [zR h7 (fun σ=>∑ i:Fin n,g i*g (σ i))]
  have h3:∀ σ:P n,
    (∑ π,q1 σ π*∑ i:Fin n,g i*g (π i))=((qy σ:ℝ) - 1)/((n:ℝ) - 1):=by
   intro σ
   simp_rw [mul_sum]
   rw [sum_comm]
   have h8:∀ i:Fin n,(∑ π,q1 σ π*(g i*g (π i))) =
     ((qy σ:ℝ) - 1)/((n:ℝ) - 1)*(g i)^2:=by
    intro i
    have h1:(∑ π,q1 σ π*(g i*g (π i)))=g i*∑ π,q1 σ π*g (π i):=by
     rw [mul_sum]
     exact sum_congr rfl (fun π _=>by ring)
    rw [h1,qgc hn2 σ g hg0 i]
    ring
   simp_rw [h8,← mul_sum,hg1,mul_one]
  simp_rw [h3]
  have h9:(2 - 2*∑ σ,w σ*(((qy σ:ℝ) - 1)/((n:ℝ) - 1)))/2 =
    ∑ σ,w σ*(1 - ((qy σ:ℝ) - 1)/((n:ℝ) - 1)):=by
   simp_rw [mul_sub,mul_one]
   rw [sum_sub_distrib,hw1]
   ring
  rw [h9]
  refine sum_congr rfl (fun σ _=>?_)
  congr 1
  have hfs:(qy σ:ℝ)+(vu σ:ℝ)=(n:ℝ):=by
   exact_mod_cast vb σ
  have h5:((n:ℝ) - 1)≠0:=by
   have:(2:ℝ)≤ (n:ℝ):=by exact_mod_cast hn2
   linarith
  field_simp [h5]
  linarith
 unfold OMA.S_arxiv_1804_02776.tupleGap OMA.S_arxiv_1804_02776.gap
 obtain ⟨f₀,hf₀1,hf₀0⟩ :=
  OMA.R_arxiv_1804_02776_R1.exists_tuple_admissible (le_refl 1) (by omega) hn2
 have hS:{r:ℝ | ∃ f:OrderedTuple 1 n→ ℝ,
   (∑ v,(f v)^2)=1∧(∑ v,f v)=0 ∧
   r=(∑ σ,w σ*∑ v,(f (OMA.S_arxiv_1804_02776.tupleAction σ v) - 1*f v)^2)/2} =
   {∑ σ,w σ*((vu σ:ℝ)/((n:ℝ) - 1))}:=by
  ext r
  simp only [Set.mem_setOf_eq,Set.mem_singleton_iff]
  constructor
  ·rintro ⟨f,hf1,hf0,rfl⟩
   exact h0 f hf1 hf0
  ·intro hr
   exact ⟨f₀,hf₀1,hf₀0,hr.trans (h0 f₀ hf₀1 hf₀0).symm⟩
 simp only [Bool.false_eq_true,↓reduceIte]
 rw [hS,csInf_singleton]
lemma qaz {n:ℕ} (hn3:3≤ n) (w:P n→ ℝ)
  (hw:∀ σ,0≤ w σ) (hw0:w 1=0) (hw1:(∑ σ,w σ)=1)
  (h3:∀ σ τ,w (τ*σ*τ⁻¹)=w σ)
  (h5:∀ σ:P n,σ≠1→ vp n σ ((vu σ:ℝ)/(2*((n:ℝ) - 1)))) :
  (1/2:ℝ)*OMA.S_arxiv_1804_02776.tupleGap 1 w false ≤
   OMA.S_arxiv_1804_02776.regularGap w:=by
 rw [qid (by omega) w hw hw1 h3]
 unfold OMA.S_arxiv_1804_02776.regularGap OMA.S_arxiv_1804_02776.gap
 obtain ⟨f₀,hf₀1,hf₀adm⟩:=OMA.R_arxiv_1804_02776_R1.exists_regular_admissible hn3
 have hne:({r:ℝ | ∃ f:P n→ ℝ,(∑ g,(f g)^2)=1 ∧
   ((∑ g,f g)=0∧(∑ g,sgn g*f g)=0) ∧
   r=(∑ σ,w σ*∑ g,(f (g*σ) - 1*f g)^2)/2}).Nonempty :=
  ⟨_,f₀,hf₀1,hf₀adm,rfl⟩
 refine le_csInf hne ?_
 rintro r ⟨f,hf1,hfadm,rfl⟩
 change q5 f=1 at hf1
 rw [qep hw1 hf1]
 have h0:q2 f (opR w f)=∑ σ,w σ*q2 f (opR (q1 σ) f):=by
  have h1:q2 f (opR w f)=∑ σ,w σ*∑ g,f g*f (g*σ):=by
   unfold q2 opR
   simp_rw [mul_sum]
   rw [sum_comm]
   refine sum_congr rfl (fun σ _=>?_)
   refine sum_congr rfl (fun g _=>by ring)
  rw [h1,zR h3]
  refine sum_congr rfl (fun σ _=>?_)
  congr 1
  unfold q2 opR
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun g _=>?_)
  refine sum_congr rfl (fun π _=>by ring)
 rw [h0]
 have hle:(∑ σ,w σ*q2 f (opR (q1 σ) f)) ≤
   ∑ σ,w σ*(1 - (vu σ:ℝ)/(2*((n:ℝ) - 1))):=by
  refine sum_le_sum (fun σ _=>?_)
  by_cases hσ:σ=1
  ·subst hσ;simp [hw0]
  ·have hb:=h5 σ hσ f hfadm
   rw [hf1,mul_one] at hb
   exact mul_le_mul_of_nonneg_left hb (hw σ)
 have h6:1 - ∑ σ,w σ*(1 - (vu σ:ℝ)/(2*((n:ℝ) - 1))) =
   (1/2:ℝ)*∑ σ,w σ*((vu σ:ℝ)/((n:ℝ) - 1)):=by
  have h4:∀ σ,w σ*(1 - (vu σ:ℝ)/(2*((n:ℝ) - 1))) =
    w σ - w σ*((vu σ:ℝ)/(2*((n:ℝ) - 1))):=fun σ=>by ring
  simp_rw [h4]
  rw [sum_sub_distrib,hw1,mul_sum]
  have h2:(∑ σ,w σ*((vu σ:ℝ)/(2*((n:ℝ) - 1)))) =
    ∑ σ,(1/2:ℝ)*(w σ*((vu σ:ℝ)/((n:ℝ) - 1))):=by
   refine sum_congr rfl (fun σ _=>?_)
   have hn1:((n:ℝ) - 1)≠0:=by
    have:(3:ℝ)≤ (n:ℝ):=by exact_mod_cast hn3
    linarith
   field_simp [hn1]
  rw [h2];ring
 linarith
def vy (n:ℕ):Fin n≃{x:Fin (n+1) // x≠Fin.last n} where
 toFun i:=⟨i.castSucc,Fin.castSucc_ne_last i⟩
 invFun x:=⟨x.1.val,by
  have hlt:x.1.val< n+1:=x.1.isLt
  have hne:x.1.val≠n:=fun h=>x.2 (Fin.ext h)
  omega⟩
 left_inv i:=by ext;rfl
 right_inv x:=by ext;rfl
def qF {n:ℕ}:P n →* P (n+1) :=
 Equiv.Perm.ofSubtype.comp (qhe (vy n))
lemma qdu {n:ℕ} (τ:P n) :
 qF τ=τ.extendDomain (vy n):=rfl
lemma zJ {n:ℕ} (τ:P n) :
  qF τ (Fin.last n)=Fin.last n :=
 Equiv.Perm.ofSubtype_apply_of_not_mem ((Equiv.permCongr (vy n)) τ) (by intro h;exact h rfl)
lemma qjo {n:ℕ} (τ:P n) (i:Fin n) :
  qF τ i.castSucc=(τ i).castSucc:=by
 change Equiv.Perm.ofSubtype ((Equiv.permCongr (vy n)) τ) i.castSucc=(τ i).castSucc
 rw [Equiv.Perm.ofSubtype_apply_of_mem ((Equiv.permCongr (vy n)) τ) (Fin.castSucc_ne_last i)]
 rfl
lemma qcu {n:ℕ}:Function.Injective (@qF n):=by
 intro a b h
 exact (Equiv.permCongr (vy n)).injective (Equiv.Perm.ofSubtype_injective h)
lemma qiw {n:ℕ} (τ:P n) :
  Equiv.Perm.sign (qF τ)=Equiv.Perm.sign τ:=by
 change Equiv.Perm.sign (Equiv.Perm.ofSubtype ((Equiv.permCongr (vy n)) τ))=_
 rw [Equiv.Perm.sign_ofSubtype]
 exact Equiv.Perm.sign_permCongr (vy n) τ
lemma qjh {n:ℕ} (τ:P n):sgn (qF τ)=sgn τ:=by
 unfold sgn OMA.S_arxiv_1804_02776.permutationSign
 rw [qiw]
lemma qcv {n:ℕ} (τ:P n):(qF τ).cycleType=τ.cycleType:=by
 rw [qdu]
 exact Equiv.Perm.cycleType_extendDomain (vy n)
def qa {n:ℕ} (k:Fin (n+1)) (τ:P n):P (n+1) :=
 Equiv.swap k (Fin.last n)*qF τ*Equiv.swap k (Fin.last n)
lemma qbr {n:ℕ} (k:Fin (n+1)) (τ₁ τ₂:P n) :
  qa k (τ₁*τ₂)=qa k τ₁*qa k τ₂:=by
 unfold qa
 rw [map_mul]
 have hsq:Equiv.swap k (Fin.last n)*Equiv.swap k (Fin.last n)=1 :=
  Equiv.swap_mul_self k (Fin.last n)
 calc Equiv.swap k (Fin.last n)*(qF τ₁*qF τ₂)*Equiv.swap k (Fin.last n)
  _=Equiv.swap k (Fin.last n)*qF τ₁ *
   (Equiv.swap k (Fin.last n)*Equiv.swap k (Fin.last n)) *
   qF τ₂*Equiv.swap k (Fin.last n):=by rw [hsq];group
  _=(Equiv.swap k (Fin.last n)*qF τ₁*Equiv.swap k (Fin.last n)) *
   (Equiv.swap k (Fin.last n)*qF τ₂*Equiv.swap k (Fin.last n)):=by group
lemma qji {n:ℕ} (k:Fin (n+1)):qa k 1=1:=by
 unfold qa
 rw [map_one,mul_one,Equiv.swap_mul_self]
lemma qcg {n:ℕ} (k:Fin (n+1)) (τ:P n) :
  qa k τ k=k:=by
 change Equiv.swap k (Fin.last n) (qF τ (Equiv.swap k (Fin.last n) k))=k
 rw [Equiv.swap_apply_left,zJ,Equiv.swap_apply_right]
lemma qgr {n:ℕ} (k:Fin (n+1)):Function.Injective (qa k):=by
 intro τ₁ τ₂ h
 unfold qa at h
 exact qcu (mul_left_cancel (mul_right_cancel h))
lemma qgo {n:ℕ} (k:Fin (n+1)) (τ:P n):sgn (qa k τ)=sgn τ:=by
 unfold qa
 rw [qS,qS,qjh]
 have hsq:=vC (Equiv.swap k (Fin.last n))
 calc sgn (Equiv.swap k (Fin.last n))*sgn τ*sgn (Equiv.swap k (Fin.last n))
  _=(sgn (Equiv.swap k (Fin.last n)))^2*sgn τ:=by ring
  _=sgn τ:=by rw [hsq,one_mul]
lemma ws {n:ℕ} (k:Fin (n+1)) (h:P (n+1)) :
  (∃ τ:P n,qa k τ=h)↔h k=k:=by
 constructor
 ·rintro ⟨τ,rfl⟩;exact qcg k τ
 ·intro hk
  let h₀:P (n+1):=Equiv.swap k (Fin.last n)*h*Equiv.swap k (Fin.last n)
  have hh₀:h₀ (Fin.last n)=Fin.last n:=by
   change Equiv.swap k (Fin.last n) (h (Equiv.swap k (Fin.last n) (Fin.last n)))=Fin.last n
   rw [Equiv.swap_apply_right,hk,Equiv.swap_apply_left]
  let sub:Equiv.Perm {x:Fin (n+1) // x≠Fin.last n} :=
   {
    toFun:=fun x=>⟨h₀ x.1,fun hx=>x.2 (h₀.injective (hx.trans hh₀.symm))⟩
    invFun:=fun x=>⟨h₀⁻¹ x.1,fun hx=>x.2 (by
     have h1:=congr_arg h₀ hx;rw [vz,hh₀] at h1;exact h1)⟩
    left_inv:=fun x=>Subtype.ext (by simp)
    right_inv:=fun x=>Subtype.ext (by simp) }
  refine ⟨(Equiv.permCongr (vy n)).symm sub,?_⟩
  have hof:qF ((Equiv.permCongr (vy n)).symm sub)=h₀:=by
   change Equiv.Perm.ofSubtype ((Equiv.permCongr (vy n))
    ((Equiv.permCongr (vy n)).symm sub))=h₀
   rw [Equiv.apply_symm_apply]
   refine Equiv.Perm.ext (fun x=>?_)
   by_cases hx:x=Fin.last n
   ·subst hx;rw [Equiv.Perm.ofSubtype_apply_of_not_mem sub (by intro h;exact h rfl),hh₀]
   ·rw [Equiv.Perm.ofSubtype_apply_of_mem sub hx];rfl
  unfold qa
  rw [hof]
  dsimp [h₀]
  have hsq:=Equiv.swap_mul_self k (Fin.last n)
  calc Equiv.swap k (Fin.last n)*(Equiv.swap k (Fin.last n)*h*Equiv.swap k (Fin.last n)) *
    Equiv.swap k (Fin.last n)
   _=(Equiv.swap k (Fin.last n)*Equiv.swap k (Fin.last n))*h *
     (Equiv.swap k (Fin.last n)*Equiv.swap k (Fin.last n)):=by group
   _=h:=by rw [hsq];group
lemma qbx {n:ℕ} (σ:P n) (Φ:P (n+1)→ ℝ) :
  (∑ π,q1 (qF σ) π*Φ π) =
   (1/((n+1:ℕ):ℝ))*∑ k:Fin (n+1),∑ ρ:P n,q1 σ ρ*Φ (qa k ρ):=by
 rw [wc]
 simp_rw [wc]
 let fMap:Fin (n+1) × P n→ P (n+1):=fun p=>Equiv.swap p.1 (Fin.last n)*qF p.2
 have h2:Function.Bijective fMap:=by
  constructor
  ·rintro ⟨k₁,η₁⟩ ⟨k₂,η₂⟩ heq
   have hk:k₁=k₂:=by
    have h1:=congr_arg (fun g:P (n+1)=>g (Fin.last n)) heq
    change Equiv.swap k₁ (Fin.last n) (qF η₁ (Fin.last n)) =
     Equiv.swap k₂ (Fin.last n) (qF η₂ (Fin.last n)) at h1
    rwa [zJ,zJ,
     Equiv.swap_apply_right,Equiv.swap_apply_right] at h1
   subst hk
   have hη:η₁=η₂:=qcu (mul_left_cancel heq)
   subst hη
   rfl
  ·intro τ
   let k:=τ (Fin.last n)
   let h:=Equiv.swap k (Fin.last n)*τ
   have hh:h (Fin.last n)=Fin.last n:=by
    change Equiv.swap k (Fin.last n) (τ (Fin.last n))=Fin.last n
    exact Equiv.swap_apply_left k (Fin.last n)
   obtain ⟨η,hη⟩:=(ws (Fin.last n) h).mpr hh
   have hη':qF η=h:=by
    rw [← hη];unfold qa;rw [Equiv.swap_self]
    change qF η=1*qF η*1;simp
   refine ⟨(k,η),?_⟩
   dsimp [fMap]
   rw [hη']
   dsimp [h]
   rw [← mul_assoc,Equiv.swap_mul_self,one_mul]
 let e:Fin (n+1) × P n≃P (n+1):=Equiv.ofBijective fMap h2
 rw [← Equiv.sum_comp e (fun τ=>Φ (τ*qF σ*τ⁻¹)),Fintype.sum_prod_type]
 have h0:∀ (k:Fin (n+1)) (η:P n),
   e (k,η)*qF σ*(e (k,η))⁻¹=qa k (η*σ*η⁻¹):=by
  intro k η
  change (Equiv.swap k (Fin.last n)*qF η)*qF σ *
    (Equiv.swap k (Fin.last n)*qF η)⁻¹=qa k (η*σ*η⁻¹)
  unfold qa
  rw [map_mul,map_mul,map_inv,mul_inv_rev,Equiv.swap_inv]
  group
 simp_rw [h0]
 have h3:((n+1).factorial:ℝ)=((n+1:ℕ):ℝ)*(n.factorial:ℝ):=by
  exact_mod_cast Nat.factorial_succ n
 rw [h3]
 simp_rw [← mul_sum]
 ring
noncomputable def qe {n:ℕ} (k:Fin (n+1)) (f:P (n+1)→ ℝ):P (n+1)→ ℝ :=
 fun g=>(1/(n.factorial:ℝ))*∑ h:P n,f (g*qa k h)
noncomputable def qc {n:ℕ} (k:Fin (n+1)) (f:P (n+1)→ ℝ):P (n+1)→ ℝ :=
 fun g=>(1/(n.factorial:ℝ))*∑ h:P n,sgn h*f (g*qa k h)
noncomputable def qw {n:ℕ} (k:Fin (n+1)) (f:P (n+1)→ ℝ):P (n+1)→ ℝ :=
 fun g=>f g - qe k f g - qc k f g
lemma qac {n:ℕ} (hn2:2≤ n):(∑ h:P n,sgn h)=0:=by
 let a:Fin n:=⟨0,by omega⟩
 let b:Fin n:=⟨1,by omega⟩
 have hab:a≠b:=fun h=>by have:=congr_arg Fin.val h;dsimp [a,b] at this;omega
 have heq:(∑ h:P n,sgn h)=-(∑ h:P n,sgn h):=by
  conv_lhs=>rw [← zA (Equiv.swap a b) (fun h=>sgn h)]
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun h _=>?_)
  rw [qS,qbw hab]
  ring
 linarith
lemma wv {n:ℕ} (k:Fin (n+1)) (f:P (n+1)→ ℝ)
  (g:P (n+1)) (τ:P n) :
  qe k f (g*qa k τ)=qe k f g:=by
 unfold qe
 congr 1
 have h0:∀ h:P n,g*qa k τ*qa k h=g*qa k (τ*h):=fun h=>by
  rw [mul_assoc,qbr]
 simp_rw [h0]
 exact zA τ (fun h=>f (g*qa k h))
lemma wO {n:ℕ} (k:Fin (n+1)) (f:P (n+1)→ ℝ)
  (g:P (n+1)) (τ:P n) :
  qc k f (g*qa k τ)=sgn τ*qc k f g:=by
 unfold qc
 have h0:∀ h:P n,g*qa k τ*qa k h=g*qa k (τ*h):=fun h=>by
  rw [mul_assoc,qbr]
 simp_rw [h0]
 have h1:(∑ h:P n,sgn h*f (g*qa k (τ*h))) =
   sgn τ*∑ h:P n,sgn (τ*h)*f (g*qa k (τ*h)):=by
  rw [mul_sum]
  refine sum_congr rfl (fun h _=>?_)
  rw [qS]
  have hsq:=vC τ
  calc sgn h*f (g*qa k (τ*h))
   _=(sgn τ)^2*(sgn h*f (g*qa k (τ*h))):=by rw [hsq,one_mul]
   _=sgn τ*(sgn τ*sgn h*f (g*qa k (τ*h))):=by ring
 rw [h1,zA τ (fun h=>sgn h*f (g*qa k h))]
 ring
lemma qak {n:ℕ} (k:Fin (n+1)) (f:P (n+1)→ ℝ) (g:P (n+1)) :
  qe k f g =
   (1/(n.factorial:ℝ))*∑ g'∈Finset.univ.filter (fun x:P (n+1)=>x k=g k),f g':=by
 unfold qe
 congr 1
 refine sum_bij (fun (h:P n) _=>g*qa k h) ?_ ?_ ?_ ?_
 ·intro h _
  rw [mem_filter]
  refine ⟨mem_univ _,?_⟩
  change g (qa k h k)=g k
  rw [qcg]
 ·intro h₁ _ h₂ _ heq
  exact qgr k (mul_left_cancel heq)
 ·intro g' hg'
  rw [mem_filter] at hg'
  have h0:(g⁻¹*g') k=k:=by
   change g⁻¹ (g' k)=k
   rw [hg'.2,qY]
  obtain ⟨h,hh⟩:=(ws k (g⁻¹*g')).mpr h0
  refine ⟨h,mem_univ h,?_⟩
  rw [hh,mul_inv_cancel_left]
 ·intro h _;rfl
lemma ww {n:ℕ} (k:Fin (n+1)) (f:P (n+1)→ ℝ)
  (g:P (n+1)) :
  qc k f g=sgn g*qe k (fun x=>sgn x*f x) g:=by
 unfold qc qe
 have h1:(∑ h:P n,sgn (g*qa k h)*f (g*qa k h)) =
   sgn g*∑ h:P n,sgn h*f (g*qa k h):=by
  rw [mul_sum]
  refine sum_congr rfl (fun h _=>?_)
  rw [qS,qgo]
  ring
 rw [h1]
 have hsq:=vC g
 calc (1/(n.factorial:ℝ))*∑ h:P n,sgn h*f (g*qa k h)
  _=(sgn g)^2*((1/(n.factorial:ℝ))*∑ h:P n,sgn h*f (g*qa k h)):=by
   rw [hsq,one_mul]
  _=sgn g*((1/(n.factorial:ℝ))*(sgn g*∑ h:P n,sgn h*f (g*qa k h))):=by
   ring
lemma vw {n:ℕ} (hn3:3≤ n) (k j:Fin (n+1))
  (f₁ f₂:P (n+1)→ ℝ) :
  q2 (qe k f₁) (qc j f₂)=0:=by
 let S:Finset (Fin (n+1)):=Finset.univ.filter (fun x=>x≠k∧x≠j)
 have h4:2≤ S.card:=by
  have h6:S=Finset.univ \ {k,j}:=by
   ext x;simp [S,not_or]
  rw [h6]
  have h1:=Finset.card_sdiff_add_card_inter (Finset.univ:Finset (Fin (n+1))) {k,j}
  have h2:({k,j}:Finset (Fin (n+1))).card≤ 2:=Finset.card_le_two
  have h3:(Finset.univ∩({k,j}:Finset (Fin (n+1)))).card≤ 2 :=
   (Finset.card_le_card Finset.inter_subset_right).trans h2
  simp only [card_univ,Fintype.card_fin] at h1
  omega
 obtain ⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (by omega:1< S.card)
 rw [mem_filter] at ha hb
 let t:P (n+1):=Equiv.swap a b
 have htk:t k=k:=Equiv.swap_apply_of_ne_of_ne ha.2.1.symm hb.2.1.symm
 have htj:t j=j:=Equiv.swap_apply_of_ne_of_ne ha.2.2.symm hb.2.2.symm
 obtain ⟨tk,htk_eq⟩:=(ws k t).mpr htk
 obtain ⟨tj,htj_eq⟩:=(ws j t).mpr htj
 have h5:sgn t=-1:=OMA.R_arxiv_1804_02776_R1.permutationSign_swap hab
 have h0:sgn tj=-1:=by
  rw [← qgo j tj,htj_eq,h5]
 have heq:q2 (qe k f₁) (qc j f₂) =
   -q2 (qe k f₁) (qc j f₂):=by
  unfold q2
  conv_lhs =>
   rw [← Equiv.sum_comp (Equiv.mulRight t)
    (fun g=>qe k f₁ g*qc j f₂ g)]
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun g _=>?_)
  change qe k f₁ (g*t)*qc j f₂ (g*t)=_
  rw [← htk_eq,wv,htk_eq,← htj_eq,wO,h0]
  ring
 linarith
lemma wG {n:ℕ} (k:Fin (n+1)) (f:P (n+1)→ ℝ) :
  q2 f (qe k f)=q5 (qe k f):=by
 have h0:∀ g:P (n+1),
   (∑ h:P n,qe k f (g*qa k h)*f (g*qa k h)) =
    (n.factorial:ℝ)*(qe k f g)^2:=by
  intro g
  simp_rw [wv]
  rw [← mul_sum]
  have h3:(n.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  unfold qe
  field_simp [h3]
 have h1:(n.factorial:ℝ)*q5 (qe k f) =
   (n.factorial:ℝ)*q2 f (qe k f):=by
  unfold q2 q5
  rw [mul_sum]
  simp_rw [← h0]
  rw [sum_comm]
  have h2:∀ h:P n,
    (∑ g:P (n+1),qe k f (g*qa k h)*f (g*qa k h)) =
     ∑ g:P (n+1),f g*qe k f g:=by
   intro h
   rw [wh (qa k h) (fun g=>qe k f g*f g)]
   exact sum_congr rfl (fun g _=>mul_comm _ _)
  simp_rw [h2,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
   nsmul_eq_mul]
 have h3:(n.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 exact mul_left_cancel₀ h3 h1.symm
lemma zm {n:ℕ} (k:Fin (n+1)) (f:P (n+1)→ ℝ) :
  q2 f (qc k f)=q5 (qc k f):=by
 let fn:P (n+1)→ ℝ:=fun x=>sgn x*f x
 have h1:q2 f (qc k f)=q2 fn (qe k fn):=by
  unfold q2
  refine sum_congr rfl (fun g _=>?_)
  rw [ww]
  dsimp [fn]
  ring
 have h2:q5 (qc k f)=q5 (qe k fn):=by
  unfold q5
  refine sum_congr rfl (fun g _=>?_)
  rw [ww,mul_pow,
   OMA.R_arxiv_1804_02776_R1.permutationSign_sq g,one_mul]
 rw [h1,h2]
 exact wG k fn
lemma zZ {n:ℕ} (hn3:3≤ n) (k:Fin (n+1)) (f:P (n+1)→ ℝ) :
  q2 (qw k f) (qe k f)=0:=by
 unfold qw
 rw [vF,vF,wG,wb,
  vt (qc k f),vw hn3 k k f f]
 ring
lemma zK {n:ℕ} (hn3:3≤ n) (k:Fin (n+1)) (f:P (n+1)→ ℝ) :
  q2 (qw k f) (qc k f)=0:=by
 unfold qw
 rw [vF,vF,zm,wb,
  vw hn3 k k f f]
 ring
lemma qie {n:ℕ} (hn3:3≤ n) (k:Fin (n+1)) (f:P (n+1)→ ℝ) :
  q5 (qw k f)=q5 f - q5 (qe k f) - q5 (qc k f):=by
 have h0:q5 f =
   q5 (fun g=>qw k f g+(qe k f g+qc k f g)):=by
  congr 1;ext g;unfold qw;ring
 rw [zX,zX,vX,zZ hn3,
  zK hn3,vw hn3] at h0
 linarith
lemma qgd {n:ℕ} (hn2:2≤ n) (k:Fin (n+1)) (f:P (n+1)→ ℝ)
  (g:P (n+1)) :
  wr (fun h:P n=>qw k f (g*qa k h)):=by
 have hs0:(∑ h:P n,sgn h)=0:=qac hn2
 have h0:(n.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 constructor
 ·unfold qw
  simp_rw [wv,wO]
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,
   Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,← sum_mul,hs0,zero_mul,sub_zero]
  unfold qe
  field_simp [h0]
  ring
 ·unfold qw
  simp_rw [wv,wO,mul_sub]
  rw [sum_sub_distrib,sum_sub_distrib]
  have h1:(∑ h:P n,sgn h*qe k f g)=0:=by
   rw [← sum_mul,hs0,zero_mul]
  have h2:(∑ h:P n,sgn h*(sgn h*qc k f g)) =
    (n.factorial:ℝ)*qc k f g:=by
   have hsq:∀ h:P n,sgn h*(sgn h*qc k f g)=qc k f g:=by
    intro h
    have:=OMA.R_arxiv_1804_02776_R1.permutationSign_sq h
    calc sgn h*(sgn h*qc k f g)
     _=(sgn h)^2*qc k f g:=by ring
     _=qc k f g:=by rw [this,one_mul]
   simp_rw [hsq,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul]
  rw [h1,sub_zero,h2]
  unfold qc
  field_simp [h0]
  ring
lemma qal {n:ℕ} (hn2:2≤ n) (f:P (n+1)→ ℝ)
  (hf0:(∑ g,f g)=0) :
  let M:Fin (n+1)→ Fin (n+1)→ ℝ :=
   fun k x=>∑ g∈Finset.univ.filter (fun g:P (n+1)=>g k=x),f g
  let F:P (n+1)→ ℝ:=fun g=>∑ k:Fin (n+1),M k (g k)
  q2 f F=∑ k:Fin (n+1),∑ x:Fin (n+1),(M k x)^2 ∧
  q5 F=((n - 1).factorial:ℝ)*((n+1:ℕ):ℝ) *
   ∑ k:Fin (n+1),∑ x:Fin (n+1),(M k x)^2:=by
 intro M F
 have h11:∀ k:Fin (n+1),(∑ x:Fin (n+1),M k x)=0:=by
  intro k
  dsimp [M]
  rw [Finset.sum_fiberwise_of_maps_to (fun g _=>mem_univ (g k)) f]
  exact hf0
 have h9:∀ x:Fin (n+1),(∑ k:Fin (n+1),M k x)=0:=by
  intro x
  dsimp [M]
  have h1:(∑ k:Fin (n+1),∑ g∈Finset.univ.filter (fun g:P (n+1)=>g k=x),f g) =
    ∑ k:Fin (n+1),∑ g:P (n+1),if g k=x then f g else 0 :=
   sum_congr rfl (fun k _=>sum_filter _ _)
  rw [h1,sum_comm]
  have h2:∀ g:P (n+1),(∑ k:Fin (n+1),if g k=x then f g else 0)=f g:=by
   intro g
   have heq:∀ k:Fin (n+1),(g k=x)↔(k=g⁻¹ x):=fun k =>
    (vO g x k).symm.trans eq_comm
   simp_rw [heq]
   simp [Finset.sum_ite_eq']
  simp_rw [h2]
  exact hf0
 constructor
 ·unfold q2
  dsimp [F]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun k _=>?_)
  rw [← Finset.sum_fiberwise_of_maps_to (fun g _=>mem_univ (g k)) (fun g=>f g*M k (g k))]
  refine sum_congr rfl (fun x _=>?_)
  rw [sum_congr rfl (fun g hg=>by rw [(mem_filter.mp hg).2]),
   ← sum_mul,sq]
 ·unfold q5
  dsimp [F]
  have h13:∀ g:P (n+1),
    (∑ k:Fin (n+1),M k (g k))^2 =
     ∑ k:Fin (n+1),∑ j:Fin (n+1),M k (g k)*M j (g j):=by
   intro g
   rw [sq,sum_mul]
   refine sum_congr rfl (fun k _=>mul_sum _ _ _)
  simp_rw [h13]
  rw [sum_comm]
  have hsw:(∑ k:Fin (n+1),∑ g:P (n+1),∑ j:Fin (n+1),M k (g k)*M j (g j)) =
    ∑ k:Fin (n+1),∑ j:Fin (n+1),∑ g:P (n+1),M k (g k)*M j (g j) :=
   sum_congr rfl (fun k _=>sum_comm)
  rw [hsw]
  have h6:∀ k:Fin (n+1),
    (∑ g:P (n+1),M k (g k)*M k (g k)) =
     (n.factorial:ℝ)*∑ x:Fin (n+1),(M k x)^2:=by
   intro k
   rw [← Finset.sum_fiberwise_of_maps_to (fun (g:P (n+1)) _=>mem_univ (g k))
    (fun (g:P (n+1))=>M k (g k)*M k (g k))]
   rw [mul_sum]
   refine sum_congr rfl (fun x _=>?_)
   rw [sum_congr rfl (fun g hg=>by rw [(mem_filter.mp hg).2]),
    sum_const,qdj k x,Nat.add_sub_cancel,nsmul_eq_mul,sq]
  have h14:∀ k j:Fin (n+1),k≠j →
    (∑ g:P (n+1),M k (g k)*M j (g j)) =
     -((n - 1).factorial:ℝ)*∑ x:Fin (n+1),M k x*M j x:=by
   intro k j hkj
   have h7:(∑ g:P (n+1),M k (g k)*M j (g j)) =
     ∑ x:Fin (n+1),∑ y∈Finset.univ.erase x,
      ((n - 1).factorial:ℝ)*(M k x*M j y):=by
    rw [← Finset.sum_fiberwise_of_maps_to (fun (g:P (n+1)) _=>mem_univ (g k))
     (fun (g:P (n+1))=>M k (g k)*M j (g j))]
    refine sum_congr rfl (fun x _=>?_)
    rw [← Finset.sum_fiberwise_of_maps_to (t:=Finset.univ.erase x) (g:=fun g:P (n+1)=>g j)]
    ·refine sum_congr rfl (fun y hy=>?_)
     have hxy:x≠y:=(Finset.ne_of_mem_erase hy).symm
     have h8:(Finset.univ.filter (fun g:P (n+1)=>g k=x)).filter
       (fun g:P (n+1)=>g j=y) =
       Finset.univ.filter (fun g:P (n+1)=>g k=x∧g j=y):=by
      ext g;simp
     rw [h8]
     rw [sum_congr rfl (fun g hg=>by
      have:=(mem_filter.mp hg).2
      rw [this.1,this.2])]
     rw [sum_const,qbf hkj hxy,nsmul_eq_mul]
     have h12:n+1 - 2=n - 1:=by omega
     rw [h12]
    ·intro g hg
     rw [mem_filter] at hg
     rw [Finset.mem_erase]
     exact ⟨fun heq=>hkj (g.injective (hg.2.trans heq.symm)),mem_univ _⟩
   rw [h7]
   have h4:∀ x:Fin (n+1),
     (∑ y∈Finset.univ.erase x,((n - 1).factorial:ℝ)*(M k x*M j y)) =
      -((n - 1).factorial:ℝ)*(M k x*M j x):=by
    intro x
    have h1:(∑ y∈Finset.univ.erase x,((n - 1).factorial:ℝ)*(M k x*M j y)) =
      ((n - 1).factorial:ℝ)*M k x*∑ y∈Finset.univ.erase x,M j y:=by
     rw [mul_sum]
     exact sum_congr rfl (fun y _=>by ring)
    rw [h1]
    have he:(∑ y∈Finset.univ.erase x,M j y)=-M j x:=by
     have:=Finset.add_sum_erase Finset.univ (M j) (mem_univ x)
     linarith [h11 j]
    rw [he];ring
   simp_rw [h4,← mul_sum]
  have h3:∀ k:Fin (n+1),
    (∑ j:Fin (n+1),∑ g:P (n+1),M k (g k)*M j (g j)) =
     (n.factorial:ℝ)*(∑ x,(M k x)^2) -
      ((n - 1).factorial:ℝ)*∑ j∈Finset.univ.erase k,∑ x,M k x*M j x:=by
   intro k
   rw [← Finset.add_sum_erase _ _ (mem_univ k),h6 k]
   have her:(∑ j∈Finset.univ.erase k,∑ g:P (n+1),M k (g k)*M j (g j)) =
     -((n - 1).factorial:ℝ)*∑ j∈Finset.univ.erase k,∑ x,M k x*M j x:=by
    rw [mul_sum]
    refine sum_congr rfl (fun j hj=>h14 k j (Finset.ne_of_mem_erase hj).symm)
   rw [her];ring
  simp_rw [h3]
  rw [sum_sub_distrib,← mul_sum,← mul_sum]
  have h0:(∑ k:Fin (n+1),∑ j∈Finset.univ.erase k,∑ x:Fin (n+1),M k x*M j x) =
    -(∑ k:Fin (n+1),∑ x:Fin (n+1),(M k x)^2):=by
   have h5:∀ k:Fin (n+1),
     (∑ j∈Finset.univ.erase k,∑ x:Fin (n+1),M k x*M j x) =
      -(∑ x:Fin (n+1),(M k x)^2):=by
    intro k
    rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun x _=>?_)
    rw [← mul_sum]
    have he:(∑ j∈Finset.univ.erase k,M j x)=-M k x:=by
     have:=Finset.add_sum_erase Finset.univ (fun j=>M j x) (mem_univ k)
     linarith [h9 x]
    rw [he];ring
   simp_rw [h5,sum_neg_distrib]
  rw [h0]
  have h10:(n.factorial:ℝ)=(n:ℝ)*((n - 1).factorial:ℝ):=by
   obtain ⟨m,rfl⟩:∃ m,n=m+1:=⟨n - 1,by omega⟩
   simp only [Nat.add_sub_cancel]
   exact_mod_cast Nat.factorial_succ m
  rw [h10]
  push_cast
  ring
lemma qfb {n:ℕ} (hn3:3≤ n) {f:P (n+1)→ ℝ} (hf:wr f) :
  (1/((n+1:ℕ):ℝ)) *
    ∑ k:Fin (n+1),(q5 (qe k f)+q5 (qc k f)) ≤
   (1/(n:ℝ))*q5 f:=by
 let fn:P (n+1)→ ℝ:=fun g=>sgn g*f g
 let Fp:P (n+1)→ ℝ:=fun g=>(n.factorial:ℝ)*∑ k:Fin (n+1),qe k f g
 let Fm:P (n+1)→ ℝ:=fun g=>(n.factorial:ℝ)*∑ k:Fin (n+1),qc k f g
 let Mp:Fin (n+1)→ Fin (n+1)→ ℝ :=
  fun k x=>∑ g∈Finset.univ.filter (fun g:P (n+1)=>g k=x),f g
 let Mm:Fin (n+1)→ Fin (n+1)→ ℝ :=
  fun k x=>∑ g∈Finset.univ.filter (fun g:P (n+1)=>g k=x),fn g
 have h5:(0:ℝ)< (n.factorial:ℝ):=Nat.cast_pos.mpr (Nat.factorial_pos n)
 have h11:Fp=fun g=>∑ k:Fin (n+1),Mp k (g k):=by
  ext g;dsimp [Fp,Mp]
  rw [mul_sum]
  refine sum_congr rfl (fun k _=>?_)
  rw [qak]
  field_simp [h5.ne']
 have h9:Fm=fun g=>sgn g*∑ k:Fin (n+1),Mm k (g k):=by
  ext g;dsimp [Fm,Mm]
  rw [mul_sum,mul_sum]
  refine sum_congr rfl (fun k _=>?_)
  rw [ww,qak]
  field_simp [h5.ne']
  ring
 obtain ⟨hFp_in,hFp_nm⟩:=qal (by omega) f hf.1
 obtain ⟨hFm_in0,hFm_nm0⟩:=qal (by omega) fn hf.2
 have h0:q2 f Fp=(n.factorial:ℝ)*∑ k:Fin (n+1),q5 (qe k f):=by
  dsimp [Fp]
  rw [wf]
  congr 1
  unfold q2
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun k _=>wG k f)
 have h3:q2 f Fm=(n.factorial:ℝ)*∑ k:Fin (n+1),q5 (qc k f):=by
  dsimp [Fm]
  rw [wf]
  congr 1
  unfold q2
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun k _=>zm k f)
 have h7:q5 Fp =
   ((n - 1).factorial:ℝ)*((n+1:ℕ):ℝ)*q2 f Fp:=by
  rw [h11,hFp_nm,← hFp_in]
 have h6:q5 Fm =
   ((n - 1).factorial:ℝ)*((n+1:ℕ):ℝ)*q2 f Fm:=by
  have h1:q5 Fm=q5 (fun g:P (n+1)=>∑ k:Fin (n+1),Mm k (g k)):=by
   rw [h9]
   unfold q5
   refine sum_congr rfl (fun g _=>?_)
   rw [mul_pow,vC g,one_mul]
  have h2:q2 f Fm=q2 fn (fun g:P (n+1)=>∑ k:Fin (n+1),Mm k (g k)):=by
   rw [h9]
   unfold q2
   refine sum_congr rfl (fun g _=>by dsimp [fn];ring)
  rw [h1,h2,hFm_nm0,← hFm_in0]
 have h16:q2 Fp Fm=0:=by
  dsimp [Fp,Fm]
  rw [wS,wf]
  have h17:q2 (fun g=>∑ k,qe k f g) (fun g=>∑ j,qc j f g)=0:=by
   unfold q2
   simp_rw [sum_mul,mul_sum]
   rw [sum_comm]
   refine Finset.sum_eq_zero (fun k _=>?_)
   rw [sum_comm]
   refine Finset.sum_eq_zero (fun j _=>vw hn3 k j f f)
  rw [h17,mul_zero,mul_zero]
 let c:ℝ:=((n - 1).factorial:ℝ)*((n+1:ℕ):ℝ)
 have h12:0< c:=by
  dsimp [c]
  have h1:(0:ℝ)< ((n - 1).factorial:ℝ):=Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2:(0:ℝ)< ((n+1:ℕ):ℝ):=by positivity
  positivity
 let F:P (n+1)→ ℝ:=fun g=>Fp g+Fm g
 have h13:q2 f F=q2 f Fp+q2 f Fm:=vX f Fp Fm
 have h15:q5 F=c*q2 f F:=by
  dsimp [F]
  rw [zX,h16,h7,h6,h13]
  dsimp [c];ring
 have hcs:q2 f F≤ c*q5 f:=by
  have hnn:0≤ q5 (fun g=>f g - c⁻¹*F g):=vD _
  rw [qhr,wf,qea,h15] at hnn
  have h14:q5 f - 2*(c⁻¹*q2 f F)+c⁻¹^2*(c*q2 f F) =
    q5 f - q2 f F/c:=by
   field_simp [h12.ne'];ring
  rw [h14] at hnn
  have h20:q2 f F/c≤ q5 f:=by linarith
  have h19:=(div_le_iff₀ h12).mp h20
  linarith
 rw [h13,h0,h3,← mul_add,← sum_add_distrib] at hcs
 have h18:(n.factorial:ℝ)=(n:ℝ)*((n - 1).factorial:ℝ):=by
  obtain ⟨m,rfl⟩:∃ m,n=m+1:=⟨n - 1,by omega⟩
  simp only [Nat.add_sub_cancel]
  exact_mod_cast Nat.factorial_succ m
 have h10:(0:ℝ)< (n:ℝ):=by positivity
 have h8:(0:ℝ)< ((n+1:ℕ):ℝ):=by positivity
 have h4:(0:ℝ)< ((n - 1).factorial:ℝ):=Nat.cast_pos.mpr (Nat.factorial_pos _)
 dsimp [c] at hcs
 rw [h18] at hcs
 have h20:(∑ k:Fin (n+1),(q5 (qe k f)+q5 (qc k f))) ≤
   (((n+1:ℕ):ℝ)/(n:ℝ))*q5 f:=by
  have h1:(n:ℝ)*∑ k:Fin (n+1),(q5 (qe k f)+q5 (qc k f)) ≤
    ((n+1:ℕ):ℝ)*q5 f:=by nlinarith
  rw [div_mul_eq_mul_div,le_div_iff₀ h10]
  linarith
 calc (1/((n+1:ℕ):ℝ)) *
    ∑ k:Fin (n+1),(q5 (qe k f)+q5 (qc k f))
  _≤ (1/((n+1:ℕ):ℝ))*((((n+1:ℕ):ℝ)/(n:ℝ))*q5 f) :=
   mul_le_mul_of_nonneg_left h20 (by positivity)
  _=(1/(n:ℝ))*q5 f:=by field_simp [h8.ne']
lemma qhv {n:ℕ} (hn3:3≤ n) (k:Fin (n+1)) (σ:P n) (f:P (n+1)→ ℝ) :
  (∑ ρ:P n,q1 σ ρ*∑ g:P (n+1),f g*f (g*qa k ρ)) =
   q5 (qe k f)+sgn σ*q5 (qc k f) +
    (1/(n.factorial:ℝ))*∑ g:P (n+1),
     q2 (fun h:P n=>qw k f (g*qa k h))
      (opR (q1 σ) (fun h:P n=>qw k f (g*qa k h))):=by
 let T:(P (n+1)→ ℝ)→ (P (n+1)→ ℝ) :=
  fun v g=>∑ ρ:P n,q1 σ ρ*v (g*qa k ρ)
 have h14:(∑ ρ:P n,q1 σ ρ*∑ g:P (n+1),f g*f (g*qa k ρ)) =
   q2 f (T f):=by
  unfold q2;dsimp [T]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun ρ _=>?_)
  refine sum_congr rfl (fun g _=>by ring)
 rw [h14]
 have h4:T (qe k f)=qe k f:=by
  ext g;dsimp [T]
  simp_rw [wv,← sum_mul,wL,one_mul]
 have h0:T (qc k f)=fun g=>sgn σ*qc k f g:=by
  ext g;dsimp [T]
  simp_rw [wO]
  have h12:∀ ρ:P n,q1 σ ρ*(sgn ρ*qc k f g) =
    q1 σ ρ*(sgn σ*qc k f g):=by
   intro ρ
   by_cases hρ:ρ∈q3 σ
   ·rw [q3,mem_filter] at hρ
    have h15:=(Equiv.Perm.isConj_iff_cycleType_eq).mpr hρ.2.symm
    rw [isConj_iff] at h15
    obtain ⟨c,rfl⟩:=h15
    have hs:sgn (c*σ*c⁻¹)=sgn σ:=by
     rw [qS,qS,zW]
     have hsq:=vC c
     calc sgn c*sgn σ*sgn c=(sgn c)^2*sgn σ:=by ring
      _=sgn σ:=by rw [hsq,one_mul]
    rw [hs]
   ·simp [q1,hρ]
  simp_rw [h12,← sum_mul,wL,one_mul]
 have h5:∀ u v:P (n+1)→ ℝ,q2 u (T v)=q2 (T u) v:=by
  intro u v
  unfold q2;dsimp [T]
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  conv_lhs =>
   rw [← Equiv.sum_comp (Equiv.inv (P n)) (fun ρ=>∑ g,u g*(q1 σ ρ*v (g*qa k ρ)))]
  have hin:∀ ρ:P n,
    (∑ g:P (n+1),u g*(q1 σ ρ⁻¹*v (g*qa k ρ⁻¹))) =
     ∑ g:P (n+1),q1 σ ρ*u (g*qa k ρ)*v g:=by
   intro ρ
   conv_lhs =>
    rw [← Equiv.sum_comp (Equiv.mulRight (qa k ρ))
     (fun g=>u g*(q1 σ ρ⁻¹*v (g*qa k ρ⁻¹)))]
   refine sum_congr rfl (fun g _=>?_)
   change u (g*qa k ρ)*(q1 σ ρ⁻¹*v (g*qa k ρ*qa k ρ⁻¹))=_
   rw [mul_assoc,← qbr,mul_inv_cancel,qji,mul_one,← qfa]
   ring
  simp_rw [Equiv.inv_apply,hin]
  rw [sum_comm]
 have h10:∀ u v:P (n+1)→ ℝ,T (fun g=>u g+v g)=fun g=>T u g+T v g:=by
  intro u v;ext g;dsimp [T]
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun ρ _=>mul_add _ _ _)
 have h11:f=fun g=>qw k f g+(qe k f g+qc k f g):=by
  ext g;unfold qw;ring
 have h16:T f=fun g=>T (qw k f) g +
   (qe k f g+sgn σ*qc k f g):=by
  have h1:T f=T (fun g=>qw k f g+(qe k f g+qc k f g)) :=
   congr_arg T h11
  rw [h1,h10 (qw k f) (fun g=>qe k f g+qc k f g),
   h10 (qe k f) (qc k f),h4,h0]
 have h8:q2 (qe k f) (T (qw k f))=0:=by
  rw [h5,h4,vt]
  exact zZ hn3 k f
 have h2:q2 (qc k f) (T (qw k f))=0:=by
  rw [h5,h0,wS,vt,zK hn3 k f,mul_zero]
 have h3:q2 (qw k f) (qe k f)=0:=zZ hn3 k f
 have h9:q2 (qw k f) (qc k f)=0:=zK hn3 k f
 have h6:q2 (qe k f) (qc k f)=0 :=
  vw hn3 k k f f
 have h7:q2 f (T f) =
   q5 (qe k f)+sgn σ*q5 (qc k f) +
    q2 (qw k f) (T (qw k f)):=by
  have h17:q2 f (T f) =
    q2 (fun g=>qw k f g+(qe k f g+qc k f g))
     (fun g=>T (qw k f) g+(qe k f g+sgn σ*qc k f g)):=by
   rw [← h16]
   exact congr_arg (fun u=>q2 u (T f)) h11
  rw [h17]
  simp only [zb,vX,wf,
   h8,h2,h3,h9,h6,vt (qc k f) (qe k f),
   wb]
  ring
 rw [h7]
 congr 1
 have h19:(n.factorial:ℝ)*q2 (qw k f) (T (qw k f)) =
   ∑ g:P (n+1),
    q2 (fun h:P n=>qw k f (g*qa k h))
     (opR (q1 σ) (fun h:P n=>qw k f (g*qa k h))):=by
  unfold q2 opR;dsimp [T]
  have h20:∀ g:P (n+1),
    (∑ h:P n,qw k f (g*qa k h) *
     ∑ ρ:P n,q1 σ ρ*qw k f (g*qa k (h*ρ))) =
    ∑ h:P n,qw k f (g*qa k h) *
     ∑ ρ:P n,q1 σ ρ*qw k f (g*qa k h*qa k ρ):=by
   intro g
   refine sum_congr rfl (fun h _=>?_)
   exact congr_arg (fun x=>qw k f (g*qa k h)*x)
    (sum_congr rfl (fun ρ _=>by rw [qbr,mul_assoc]))
  simp_rw [h20]
  rw [sum_comm]
  have h13:∀ h:P n,
    (∑ g:P (n+1),qw k f (g*qa k h) *
     ∑ ρ:P n,q1 σ ρ*qw k f (g*qa k h*qa k ρ)) =
    ∑ g:P (n+1),qw k f g *
     ∑ ρ:P n,q1 σ ρ*qw k f (g*qa k ρ):=fun h =>
   Equiv.sum_comp (Equiv.mulRight (qa k h))
    (fun g=>qw k f g*∑ ρ:P n,q1 σ ρ*qw k f (g*qa k ρ))
  simp_rw [h13,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
   nsmul_eq_mul]
 have h18:(n.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 rw [← h19]
 field_simp [h18]
lemma qca {n:ℕ} (hn3:3≤ n) (σ:P n) {γ:ℝ} (hγ:0≤ γ)
  (hb:vp n σ γ) :
  vp (n+1) (qF σ) (((n - 1:ℝ)/(n:ℝ))*γ):=by
 intro f hf
 have h9:q2 f (opR (q1 (qF σ)) f) =
   (1/((n+1:ℕ):ℝ))*∑ k:Fin (n+1),
    ∑ ρ:P n,q1 σ ρ*∑ g:P (n+1),f g*f (g*qa k ρ):=by
  have h1:q2 f (opR (q1 (qF σ)) f) =
    ∑ π,q1 (qF σ) π*∑ g:P (n+1),f g*f (g*π):=by
   unfold q2 opR
   simp_rw [mul_sum]
   rw [sum_comm]
   refine sum_congr rfl (fun π _=>?_)
   exact sum_congr rfl (fun g _=>by ring)
  rw [h1,qbx]
 rw [h9]
 have h8:∀ k:Fin (n+1),
   (∑ ρ:P n,q1 σ ρ*∑ g:P (n+1),f g*f (g*qa k ρ)) ≤
    (1 - γ)*q5 f+γ*(q5 (qe k f)+q5 (qc k f)):=by
  intro k
  rw [qhv hn3 k σ f]
  have h4:(1/(n.factorial:ℝ))*∑ g:P (n+1),
     q2 (fun h:P n=>qw k f (g*qa k h))
      (opR (q1 σ) (fun h:P n=>qw k f (g*qa k h))) ≤
    (1 - γ)*q5 (qw k f):=by
   have h6:(∑ g:P (n+1),
      q2 (fun h:P n=>qw k f (g*qa k h))
       (opR (q1 σ) (fun h:P n=>qw k f (g*qa k h)))) ≤
     ∑ g:P (n+1),(1 - γ)*q5 (fun h:P n=>qw k f (g*qa k h)) :=
    sum_le_sum (fun g _=>hb _ (qgd (by omega) k f g))
   have h0:(∑ g:P (n+1),q5 (fun h:P n=>qw k f (g*qa k h))) =
     (n.factorial:ℝ)*q5 (qw k f):=by
    unfold q5
    rw [sum_comm]
    have h12:∀ h:P n,(∑ g:P (n+1),(qw k f (g*qa k h))^2) =
      ∑ g:P (n+1),(qw k f g)^2:=fun h =>
     Equiv.sum_comp (Equiv.mulRight (qa k h)) (fun g=>(qw k f g)^2)
    simp_rw [h12,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
     nsmul_eq_mul]
   rw [← mul_sum,h0] at h6
   have h13:(0:ℝ)< (n.factorial:ℝ):=Nat.cast_pos.mpr (Nat.factorial_pos n)
   calc (1/(n.factorial:ℝ))*_
    _≤ (1/(n.factorial:ℝ))*((1 - γ)*((n.factorial:ℝ)*q5 (qw k f))) :=
     mul_le_mul_of_nonneg_left h6 (by positivity)
    _=(1 - γ)*q5 (qw k f):=by field_simp [h13.ne']
  have h7:sgn σ≤ 1:=by
   unfold sgn OMA.S_arxiv_1804_02776.permutationSign
   split_ifs <;> norm_num
  have h10:sgn σ*q5 (qc k f)≤ q5 (qc k f):=by
   nlinarith [vD (qc k f)]
  rw [qie hn3 k f] at h4
  linarith
 have h6:(1/((n+1:ℕ):ℝ))*∑ k:Fin (n+1),
    ∑ ρ:P n,q1 σ ρ*∑ g:P (n+1),f g*f (g*qa k ρ) ≤
   (1 - γ)*q5 f +
    γ*((1/((n+1:ℕ):ℝ)) *
     ∑ k:Fin (n+1),(q5 (qe k f)+q5 (qc k f))):=by
  have h1:=sum_le_sum (fun k (_:k∈Finset.univ)=>h8 k)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
   ← mul_sum] at h1
  have h5:(0:ℝ)< ((n+1:ℕ):ℝ):=by positivity
  have h2:=mul_le_mul_of_nonneg_left h1 (by positivity:(0:ℝ)≤ 1/((n+1:ℕ):ℝ))
  have h3:(1/((n+1:ℕ):ℝ)) *
    (((n+1:ℕ):ℝ)*((1 - γ)*q5 f) +
     γ*∑ k:Fin (n+1),(q5 (qe k f)+q5 (qc k f))) =
    (1 - γ)*q5 f +
     γ*((1/((n+1:ℕ):ℝ)) *
      ∑ k:Fin (n+1),(q5 (qe k f)+q5 (qc k f))):=by
   field_simp [h5.ne']
  linarith
 have h16:=qfb hn3 hf
 have h14:=mul_le_mul_of_nonneg_left h16 hγ
 have h11:(n:ℝ)≠0:=by positivity
 have h15:(1 - γ)*q5 f+γ*((1/(n:ℝ))*q5 f) =
   (1 - ((n - 1:ℝ)/(n:ℝ))*γ)*q5 f:=by
  field_simp [h11];ring
 linarith
lemma qcr {n:ℕ} (σ:P (n+1)) (h0:0< qy σ) :
  ∃ τ:P n,(qF τ).cycleType=σ.cycleType:=by
 unfold qy at h0
 obtain ⟨k,hk⟩:=card_pos.mp h0
 rw [mem_filter] at hk
 obtain ⟨τ,hτ⟩:=(ws k σ).mpr hk.2
 refine ⟨τ,?_⟩
 rw [← hτ]
 unfold qa
 have h1:(Equiv.swap k (Fin.last n)*qF τ*Equiv.swap k (Fin.last n)).cycleType =
   (qF τ).cycleType:=by
  have heq:Equiv.swap k (Fin.last n)=(Equiv.swap k (Fin.last n))⁻¹:=(Equiv.swap_inv _ _).symm
  conv_lhs=>rw [heq]
  exact Equiv.Perm.cycleType_conj
 exact h1.symm
lemma qfn {k n:ℕ} (hk4:4≤ k) (hkn:k≤ n)
  (σ:P n) (τ:P k) (hct:σ.cycleType=τ.cycleType) {γ:ℝ} (hγ:0≤ γ)
  (hb:vp k τ γ) :
  vp n σ ((((k:ℝ) - 1)/((n:ℝ) - 1))*γ):=by
 induction n,hkn using Nat.le_induction with
 | base =>
  have hk1:((k:ℝ) - 1)≠0:=by
   have:(4:ℝ)≤ (k:ℝ):=by exact_mod_cast hk4
   linarith
  rw [div_self hk1,one_mul]
  exact wY hct.symm hb
 | succ m hkm ih =>
  have hm3:3≤ m:=by omega
  have h3:vu σ=vu τ:=by
   unfold vu
   rw [← Equiv.Perm.sum_cycleType σ,← Equiv.Perm.sum_cycleType τ,hct]
  have h0:0< qy σ:=by
   have h1:=vb σ
   have h2:=vb τ
   omega
  obtain ⟨σ',hσ'⟩:=qcr σ h0
  have hσ'ct:σ'.cycleType=τ.cycleType:=by
   rw [← qcv σ',hσ',hct]
  have hih:=ih σ' hσ'ct
  have h7:=qca hm3 σ' (by
   have hk':(4:ℝ)≤ (k:ℝ):=by exact_mod_cast hk4
   have hm':(3:ℝ)≤ (m:ℝ):=by exact_mod_cast hm3
   exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hγ) hih
  have h7':=wY hσ' h7
  have h6:(m:ℝ)≠0:=by positivity
  have h5:((m:ℝ) - 1)≠0:=by
   have:(3:ℝ)≤ (m:ℝ):=by exact_mod_cast hm3
   linarith
  have h8:((m - 1:ℝ)/(m:ℝ))*((((k:ℝ) - 1)/((m:ℝ) - 1))*γ) =
    (((k:ℝ) - 1)/(((m+1:ℕ):ℝ) - 1))*γ:=by
   push_cast
   field_simp [h6,h5]
   ring
  rwa [h8] at h7'
lemma qjp {k n:ℕ} (hk:k≤ n)
  (u v:OrderedTuple k n) :
  (Finset.univ.filter (fun τ:P n=>∀ r:Fin k,τ (u r)=v r)).card=(n - k).factorial:=by
 obtain ⟨m,rfl⟩:∃ m,n=m+k:=⟨n - k,by omega⟩
 simp only [Nat.add_sub_cancel_right]
 obtain ⟨α,hα⟩:=OMA.R_arxiv_1804_02776_R1.exists_perm_tupleAction u v
 have hα_apply:∀ r:Fin k,α (u r)=v r:=fun r=>by
  have:=congr_fun (congr_arg DFunLike.coe hα) r
  simpa [OMA.S_arxiv_1804_02776.tupleAction] using this
 let U:Finset (Fin (m+k)):=Finset.univ.image u
 have h0:U.card=k:=by
  rw [Finset.card_image_of_injective _ u.injective,card_univ,Fintype.card_fin]
 let Sfs:Finset (Fin (m+k)):=Finset.univ \ U
 have h2:Fintype.card {x:Fin (m+k) // x∈Sfs}=m:=by
  rw [Fintype.card_coe,Finset.card_sdiff_of_subset (Finset.subset_univ U),
   card_univ,Fintype.card_fin,h0]
  omega
 let eS:Fin m≃{x:Fin (m+k) // x∈Sfs} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,h2])
 have h4:(Finset.univ.filter (fun τ:P (m+k)=>∀ r:Fin k,τ (u r)=v r)).card =
   Fintype.card (P m):=by
  symm
  refine card_bij
   (fun (η:P m) _=>α*Equiv.Perm.ofSubtype ((Equiv.permCongr eS) η)) ?_ ?_ ?_
  ·intro η _
   rw [mem_filter]
   refine ⟨mem_univ _,fun r=>?_⟩
   change α (Equiv.Perm.ofSubtype ((Equiv.permCongr eS) η) (u r))=v r
   have h5:u r∉Sfs:=by
    simp [Sfs,U]
   rw [Equiv.Perm.ofSubtype_apply_of_not_mem ((Equiv.permCongr eS) η) h5,hα_apply r]
  ·intro η₁ _ η₂ _ heq
   exact (Equiv.permCongr eS).injective (Equiv.Perm.ofSubtype_injective (mul_left_cancel heq))
  ·intro τ hτ
   rw [mem_filter] at hτ
   let τ₀:P (m+k):=α⁻¹*τ
   have hτ₀_fix:∀ r:Fin k,τ₀ (u r)=u r:=fun r=>by
    change α⁻¹ (τ (u r))=u r
    rw [hτ.2 r,← hα_apply r,qY]
   have hτ₀_mem:∀ x,x∈Sfs→ τ₀ x∈Sfs:=by
    intro x hx
    simp only [Sfs,Finset.mem_sdiff,mem_univ,true_and,U,mem_image] at hx ⊢
    rintro ⟨r,hr⟩
    apply hx
    exact ⟨r,τ₀.injective ((hτ₀_fix r).trans hr)⟩
   have hτ₀_inv_mem:∀ x,x∈Sfs→ τ₀⁻¹ x∈Sfs:=by
    intro x hx
    simp only [Sfs,Finset.mem_sdiff,mem_univ,true_and,U,mem_image] at hx ⊢
    rintro ⟨r,hr⟩
    apply hx
    have h1:=congr_arg τ₀ hr
    rw [vz,hτ₀_fix r] at h1
    exact ⟨r,h1⟩
   let sub:Equiv.Perm {x:Fin (m+k) // x∈Sfs} :=
    {
     toFun:=fun x=>⟨τ₀ x.1,hτ₀_mem x.1 x.2⟩
     invFun:=fun x=>⟨τ₀⁻¹ x.1,hτ₀_inv_mem x.1 x.2⟩
     left_inv:=fun x=>Subtype.ext (qY τ₀ x.1)
     right_inv:=fun x=>Subtype.ext (vz τ₀ x.1) }
   refine ⟨(Equiv.permCongr eS).symm sub,mem_univ _,?_⟩
   simp only [Equiv.apply_symm_apply]
   have hof:Equiv.Perm.ofSubtype sub=τ₀:=by
    refine Equiv.Perm.ext (fun x=>?_)
    by_cases hx:x∈Sfs
    ·rw [Equiv.Perm.ofSubtype_apply_of_mem sub hx];rfl
    ·rw [Equiv.Perm.ofSubtype_apply_of_not_mem sub hx]
     have h3:x∈U:=by
      by_contra hnu
      exact hx (Finset.mem_sdiff.mpr ⟨mem_univ x,hnu⟩)
     rw [mem_image] at h3
     obtain ⟨r,_,rfl⟩:=h3
     exact (hτ₀_fix r).symm
   rw [hof]
   simp [τ₀]
 rw [h4,Fintype.card_perm,Fintype.card_fin]
def vG (n k:ℕ):Fin n≃{x:Fin (n+k) // x.val< n} where
 toFun i:=⟨⟨i.val,by omega⟩,i.isLt⟩
 invFun x:=⟨x.1.val,x.2⟩
 left_inv i:=by ext;rfl
 right_inv x:=by ext;rfl
def qp {n k:ℕ}:P n →* P (n+k) :=
 Equiv.Perm.ofSubtype.comp (qhe (vG n k))
lemma vL {n k:ℕ} (τ:P n) {x:Fin (n+k)} (hx:n≤ x.val) :
  qp τ x=x :=
 Equiv.Perm.ofSubtype_apply_of_not_mem ((Equiv.permCongr (vG n k)) τ) (by omega)
lemma qgs {n k:ℕ} (τ:P n) {x:Fin (n+k)} (hx:x.val< n) :
  (qp τ x).val=(τ ⟨x.val,hx⟩).val:=by
 change (Equiv.Perm.ofSubtype ((Equiv.permCongr (vG n k)) τ) x).val=_
 rw [Equiv.Perm.ofSubtype_apply_of_mem ((Equiv.permCongr (vG n k)) τ) hx]
 rfl
lemma qch {n k:ℕ}:Function.Injective (@qp n k):=fun a b h =>
 (Equiv.permCongr (vG n k)).injective (Equiv.Perm.ofSubtype_injective h)
lemma qif {n k:ℕ} (τ:P n) :
  Equiv.Perm.sign (@qp n k τ)=Equiv.Perm.sign τ:=by
 change Equiv.Perm.sign (Equiv.Perm.ofSubtype ((Equiv.permCongr (vG n k)) τ))=_
 rw [Equiv.Perm.sign_ofSubtype]
 exact Equiv.Perm.sign_permCongr (vG n k) τ
lemma qix {n k:ℕ} (τ:P n):sgn (@qp n k τ)=sgn τ:=by
 unfold sgn OMA.S_arxiv_1804_02776.permutationSign
 rw [qif]
lemma qge {n k:ℕ} (τ:P n):(@qp n k τ).cycleType=τ.cycleType :=
 Equiv.Perm.cycleType_extendDomain (vG n k)
def qes (n k:ℕ):OrderedTuple k (n+k) :=
 ⟨fun r=>⟨n+r.val,by omega⟩,fun a b h=>Fin.ext (by
  have hv:=congr_arg Fin.val h;dsimp at hv;omega)⟩
def qs (n k:ℕ):P (n+k) :=
 if hk:0< k then
  {
   toFun:=fun x =>
    if h:n≤ x.val then ⟨n+(x.val - n+1) % k,by
     have:=Nat.mod_lt (x.val - n+1) hk;omega⟩ else x
   invFun:=fun x =>
    if h:n≤ x.val then ⟨n+(x.val - n+k - 1) % k,by
     have:=Nat.mod_lt (x.val - n+k - 1) hk;omega⟩ else x
   left_inv:=fun x=>by
    by_cases h:n≤ x.val
    ·simp only [h,↓reduceDIte]
     have hge:n≤ n+(x.val - n+1) % k:=Nat.le_add_right _ _
     simp only [hge,↓reduceDIte]
     ext
     have hlt:x.val - n< k:=by omega
     have h0:((x.val - n+1) % k+k - 1) % k=x.val - n:=by
      have h1:(x.val - n+1) % k+k - 1=(x.val - n+1) % k+(k - 1):=by omega
      rw [h1,Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
      have h2:x.val - n+1+(k - 1)=x.val - n+k:=by omega
      rw [h2,Nat.add_mod_right,Nat.mod_eq_of_lt hlt]
     dsimp
     rw [Nat.add_sub_cancel_left,h0]
     omega
    ·simp [h]
   right_inv:=fun x=>by
    by_cases h:n≤ x.val
    ·simp only [h,↓reduceDIte]
     have hge:n≤ n+(x.val - n+k - 1) % k:=Nat.le_add_right _ _
     simp only [hge,↓reduceDIte]
     ext
     have hlt:x.val - n< k:=by omega
     have h0:((x.val - n+k - 1) % k+1) % k=x.val - n:=by
      rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
      have h2:x.val - n+k - 1+1=x.val - n+k:=by omega
      rw [h2,Nat.add_mod_right,Nat.mod_eq_of_lt hlt]
     dsimp
     rw [Nat.add_sub_cancel_left,h0]
     omega
    ·simp [h] }
 else 1
lemma wQ {n k:ℕ} {x:Fin (n+k)} (hx:x.val< n) :
  qs n k x=x:=by
 unfold qs
 split_ifs with hk
 ·have h0:¬ n≤ x.val:=by omega
  simp [h0]
 ·rfl
lemma wR {n k:ℕ} (hk:0< k) {x:Fin (n+k)} (hx:n≤ x.val) :
  (qs n k x).val=n+(x.val - n+1) % k:=by
 unfold qs
 simp [hk,hx]
lemma zS {n k:ℕ} (τ:P n) :
  qs n k*qp τ=qp τ*qs n k:=by
 refine Equiv.Perm.ext (fun x=>?_)
 change qs n k (qp τ x)=qp τ (qs n k x)
 by_cases hx:x.val< n
 ·have hlt:(qp τ x).val< n:=by rw [qgs τ hx];exact (τ ⟨x.val,hx⟩).isLt
  rw [wQ hlt,wQ hx]
 ·have hge:n≤ x.val:=by omega
  rw [vL τ hge]
  by_cases hk:0< k
  ·have h0:n≤ (qs n k x).val:=by rw [wR hk hge];omega
   rw [vL τ h0]
  ·have hk0:k=0:=by omega
   subst hk0;simp [qs,vL τ hge]
lemma qci {n k:ℕ} (τ:P n) :
  Equiv.Perm.Disjoint (qs n k) (qp τ):=by
 intro x
 by_cases hx:x.val< n
 ·left;exact wQ hx
 ·right;exact vL τ (by omega)
lemma qdk {n k:ℕ} (hk:2≤ k):(qs n k).IsCycle:=by
 refine ⟨⟨n,by omega⟩,?_,?_⟩
 ·intro heq
  have h1:=congr_arg Fin.val heq
  rw [wR (by omega) (le_refl n)] at h1
  have h3:1 % k=1:=Nat.mod_eq_of_lt (by omega)
  simp only [Nat.sub_self,zero_add,h3] at h1
  omega
 ·intro y hy
  have h4:∀ m:ℕ,∀ z:Fin (n+k),n≤ z.val →
    ((qs n k^m) z).val=n+(z.val - n+m) % k:=by
   intro m
   induction m with
   | zero =>
    intro z hz;simp only [pow_zero,Equiv.Perm.coe_one,id_eq,add_zero]
    have hlt:z.val - n< k:=by omega
    rw [Nat.mod_eq_of_lt hlt];omega
   | succ m ih =>
    intro z hz
    rw [pow_succ',Equiv.Perm.coe_mul,Function.comp_apply]
    have hge:n≤ ((qs n k^m) z).val:=by rw [ih z hz];omega
    rw [wR (by omega) hge,ih z hz]
    have h1:n+(z.val - n+m) % k - n=(z.val - n+m) % k:=by omega
    rw [h1,Nat.add_mod,Nat.mod_mod,← Nat.add_mod,add_assoc]
  have h2:n≤ y.val:=by
   by_contra hlt;exact hy (wQ (by omega))
  let m:ℕ:=y.val - n
  refine ⟨(m:ℤ),?_⟩
  rw [zpow_natCast]
  ext
  change ((qs n k^m) ⟨n,by omega⟩).val=y.val
  rw [h4 m ⟨n,by omega⟩ (le_refl n)]
  dsimp [m]
  have h0:y.val - n< k:=by omega
  rw [Nat.sub_self,zero_add,Nat.mod_eq_of_lt h0]
  omega
lemma qbg {n k:ℕ} (hk:2≤ k):(qs n k).support.card=k:=by
 have h0:(qs n k).support=Finset.univ.filter (fun x:Fin (n+k)=>n≤ x.val):=by
  ext x
  simp only [Equiv.Perm.mem_support,mem_filter,mem_univ,true_and]
  constructor
  ·intro hne;by_contra hlt;exact hne (wQ (by omega))
  ·intro hge heq
   have h1:=congr_arg Fin.val heq
   rw [wR (by omega) hge] at h1
   have hlt:x.val - n< k:=by omega
   by_cases htop:x.val - n+1< k
   ·rw [Nat.mod_eq_of_lt htop] at h1;omega
   ·have htop':x.val - n+1=k:=by omega
    rw [htop',Nat.mod_self] at h1;omega
 rw [h0]
 have h3:(Finset.univ.filter (fun x:Fin (n+k)=>n≤ x.val)).card=(Finset.univ:Finset (Fin k)).card:=by
  symm
  refine card_bij (fun (r:Fin k) _=>⟨n+r.val,by omega⟩) ?_ ?_ ?_
  ·intro r _;simp
  ·intro r₁ _ r₂ _ h;exact Fin.ext (by have:=congr_arg Fin.val h;dsimp at this;omega)
  ·intro x hx
   rw [mem_filter] at hx
   refine ⟨⟨x.val - n,by omega⟩,mem_univ _,?_⟩
   ext;dsimp;omega
 rw [h3,card_univ,Fintype.card_fin]
lemma qba {n k:ℕ} (hk:2≤ k) (τ:P n) :
  (qs n k*qp τ).cycleType=k ::ₘ τ.cycleType:=by
 rw [(qci τ).cycleType_mul,
  (qdk hk).cycleType,qbg hk,qge]
 simp
noncomputable def qn {n k:ℕ} (v:OrderedTuple k (n+k)):P (n+k) :=
 Classical.choose (OMA.R_arxiv_1804_02776_R1.exists_perm_tupleAction (qes n k) v)
lemma wi {n k:ℕ} (v:OrderedTuple k (n+k)) (r:Fin k) :
  qn v ⟨n+r.val,by omega⟩=v r:=by
 have h:=Classical.choose_spec
  (OMA.R_arxiv_1804_02776_R1.exists_perm_tupleAction (qes n k) v)
 have h1:=congr_fun (congr_arg DFunLike.coe h) r
 exact h1
noncomputable def q7 {n k:ℕ} (v:OrderedTuple k (n+k))
  (τ:P n):P (n+k) :=
 qn v*qp τ*(qn v)⁻¹
noncomputable def qf {n k:ℕ} (v:OrderedTuple k (n+k)):P (n+k) :=
 qn v*qs n k*(qn v)⁻¹
lemma zF {n k:ℕ} (v:OrderedTuple k (n+k)) (τ₁ τ₂:P n) :
  q7 v (τ₁*τ₂)=q7 v τ₁*q7 v τ₂:=by
 unfold q7;rw [map_mul];group
lemma qfo {n k:ℕ} (v:OrderedTuple k (n+k)) :
  q7 v 1=1:=by
 unfold q7;rw [map_one];group
lemma qgf {n k:ℕ} (v:OrderedTuple k (n+k)) :
  Function.Injective (q7 v):=fun a b h =>
 qch (mul_left_cancel (mul_right_cancel h))
lemma qfp {n k:ℕ} (v:OrderedTuple k (n+k)) (τ:P n) :
  sgn (q7 v τ)=sgn τ:=by
 unfold q7
 rw [qS,qS,zW,qix]
 have hsq:=vC (qn v)
 calc sgn (qn v)*sgn τ*sgn (qn v)=(sgn (qn v))^2*sgn τ:=by ring
  _=sgn τ:=by rw [hsq,one_mul]
lemma qbm {n k:ℕ} (v:OrderedTuple k (n+k))
  (τ:P n) (r:Fin k) :
  q7 v τ (v r)=v r:=by
 change qn v (qp τ ((qn v)⁻¹ (v r)))=v r
 rw [← wi v r,qY,vL τ (by dsimp;omega)]
lemma wo {n k:ℕ} (v:OrderedTuple k (n+k))
  (τ:P n) :
  qf v*q7 v τ=q7 v τ*qf v:=by
 unfold qf q7
 calc qn v*qs n k*(qn v)⁻¹ *
    (qn v*qp τ*(qn v)⁻¹)
  _=qn v*(qs n k*qp τ)*(qn v)⁻¹:=by group
  _=qn v*(qp τ*qs n k)*(qn v)⁻¹:=by
   rw [zS]
  _=qn v*qp τ*(qn v)⁻¹ *
    (qn v*qs n k*(qn v)⁻¹):=by group
lemma qam {n k:ℕ} (h:P (n+k)) :
  (∃ τ:P n,qp τ=h)↔∀ r:Fin k,h ⟨n+r.val,by omega⟩=⟨n+r.val,by omega⟩:=by
 constructor
 ·rintro ⟨τ,rfl⟩ r;exact vL τ (by dsimp;omega)
 ·intro hfix
  have h3:∀ x:Fin (n+k),x.val< n→ (h x).val< n:=by
   intro x hx
   by_contra hge
   have hge':n≤ (h x).val:=by omega
   let r:Fin k:=⟨(h x).val - n,by omega⟩
   have hr:(⟨n+r.val,by omega⟩:Fin (n+k))=h x:=by ext;dsimp [r];omega
   have h1:h (h x)=h x:=by rw [← hr,hfix r]
   have h2:=h.injective h1
   rw [← h2] at hx
   omega
  have h0:∀ x:Fin (n+k),x.val< n→ (h⁻¹ x).val< n:=by
   intro x hx
   let y:Fin (n+k):=h⁻¹ x
   change y.val< n
   by_contra hge
   have hge':n≤ y.val:=by omega
   have hlt':y.val< n+k:=y.isLt
   let r:Fin k:=⟨y.val - n,by omega⟩
   have hr:(⟨n+r.val,by omega⟩:Fin (n+k))=y:=by ext;dsimp [r];omega
   have h1:h y=y:=by rw [← hr,hfix r]
   have h2:h y=x:=vz h x
   rw [h2] at h1
   rw [← h1] at hge'
   omega
  let sub:Equiv.Perm {x:Fin (n+k) // x.val< n} :=
   {
    toFun:=fun x=>⟨h x.1,h3 x.1 x.2⟩
    invFun:=fun x=>⟨h⁻¹ x.1,h0 x.1 x.2⟩
    left_inv:=fun x=>Subtype.ext (qY h x.1)
    right_inv:=fun x=>Subtype.ext (vz h x.1) }
  refine ⟨(Equiv.permCongr (vG n k)).symm sub,?_⟩
  change Equiv.Perm.ofSubtype ((Equiv.permCongr (vG n k))
   ((Equiv.permCongr (vG n k)).symm sub))=h
  rw [Equiv.apply_symm_apply]
  refine Equiv.Perm.ext (fun x=>?_)
  by_cases hx:x.val< n
  ·rw [Equiv.Perm.ofSubtype_apply_of_mem sub hx];rfl
  ·rw [Equiv.Perm.ofSubtype_apply_of_not_mem sub hx]
   let r:Fin k:=⟨x.val - n,by omega⟩
   have hr:(⟨n+r.val,by omega⟩:Fin (n+k))=x:=by ext;dsimp [r];omega
   rw [← hr,hfix r]
lemma qeb {n k:ℕ} (v:OrderedTuple k (n+k))
  (h:P (n+k)) :
  (∃ τ:P n,q7 v τ=h)↔∀ r:Fin k,h (v r)=v r:=by
 constructor
 ·rintro ⟨τ,rfl⟩ r;exact qbm v τ r
 ·intro hfix
  let h₀:P (n+k):=(qn v)⁻¹*h*qn v
  have hh₀:∀ r:Fin k,h₀ ⟨n+r.val,by omega⟩=⟨n+r.val,by omega⟩:=fun r=>by
   change (qn v)⁻¹ (h (qn v ⟨n+r.val,by omega⟩))=⟨n+r.val,by omega⟩
   rw [wi v r,hfix r,← wi v r,qY]
  obtain ⟨τ,hτ⟩:=(qam h₀).mpr hh₀
  refine ⟨τ,?_⟩
  unfold q7
  rw [hτ]
  dsimp [h₀]
  group
lemma qcs {n k:ℕ} (σ:P n) (Φ:P (n+k)→ ℝ) :
  (∑ π,q1 (qs n k*qp σ) π*Φ π) =
   (1/(Fintype.card (OrderedTuple k (n+k)):ℝ)) *
    ∑ v:OrderedTuple k (n+k),
     ∑ ρ:P n,q1 σ ρ*Φ (qf v*q7 v ρ):=by
 rw [wc]
 simp_rw [wc]
 let fMap:OrderedTuple k (n+k) × P n→ P (n+k) :=
  fun p=>qn p.1*qp p.2
 have h3:Function.Bijective fMap:=by
  constructor
  ·rintro ⟨v₁,η₁⟩ ⟨v₂,η₂⟩ heq
   have hv:v₁=v₂:=by
    refine Function.Embedding.ext (fun r=>?_)
    have h1:=congr_arg (fun g:P (n+k)=>g ⟨n+r.val,by omega⟩) heq
    change qn v₁ (qp η₁ ⟨n+r.val,by omega⟩) =
     qn v₂ (qp η₂ ⟨n+r.val,by omega⟩) at h1
    rwa [vL η₁ (by dsimp;omega),vL η₂ (by dsimp;omega),
     wi v₁ r,wi v₂ r] at h1
   subst hv
   have hη:η₁=η₂:=qch (mul_left_cancel heq)
   subst hη
   rfl
  ·intro τ
   let v:OrderedTuple k (n+k) :=
    OMA.S_arxiv_1804_02776.tupleAction τ (qes n k)
   let h:P (n+k):=(qn v)⁻¹*τ
   have hh:∀ r:Fin k,h ⟨n+r.val,by omega⟩=⟨n+r.val,by omega⟩:=fun r=>by
    change (qn v)⁻¹ (τ ⟨n+r.val,by omega⟩)=⟨n+r.val,by omega⟩
    have hv:v r=τ ⟨n+r.val,by omega⟩:=rfl
    rw [← hv,← wi v r,qY]
   obtain ⟨η,hη⟩:=(qam h).mpr hh
   refine ⟨(v,η),?_⟩
   dsimp [fMap]
   rw [hη]
   dsimp [h]
   group
 let e:OrderedTuple k (n+k) × P n≃P (n+k) :=
  Equiv.ofBijective fMap h3
 have h0:((n+k).factorial:ℝ) =
   (Fintype.card (OrderedTuple k (n+k)):ℝ)*(n.factorial:ℝ):=by
  have hc:Fintype.card (OrderedTuple k (n+k) × P n) =
    Fintype.card (P (n+k)):=Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_perm,Fintype.card_fin,
   Fintype.card_fin] at hc
  exact_mod_cast hc.symm
 rw [← Equiv.sum_comp e (fun τ=>Φ (τ*(qs n k*qp σ)*τ⁻¹)),
  Fintype.sum_prod_type]
 have h2:∀ (v:OrderedTuple k (n+k)) (η:P n),
   e (v,η)*(qs n k*qp σ)*(e (v,η))⁻¹ =
    qf v*q7 v (η*σ*η⁻¹):=by
  intro v η
  change (qn v*qp η)*(qs n k*qp σ) *
    (qn v*qp η)⁻¹=_
  unfold qf q7
  rw [map_mul,map_mul,map_inv,mul_inv_rev]
  calc qn v*qp η*(qs n k*qp σ) *
     ((qp η)⁻¹*(qn v)⁻¹)
   _=qn v*((qp η*qs n k)*qp σ*(qp η)⁻¹) *
     (qn v)⁻¹:=by group
   _=qn v*((qs n k*qp η)*qp σ*(qp η)⁻¹) *
     (qn v)⁻¹:=by rw [zS]
   _=qn v*qs n k*(qn v)⁻¹ *
     (qn v*(qp η*qp σ*(qp η)⁻¹)*(qn v)⁻¹):=by
    group
 simp_rw [h2,← mul_sum]
 rw [h0]
 ring
noncomputable def qi {n k:ℕ} (v:OrderedTuple k (n+k))
  (f:P (n+k)→ ℝ):P (n+k)→ ℝ :=
 fun g=>(1/(n.factorial:ℝ))*∑ h:P n,f (g*q7 v h)
noncomputable def q9 {n k:ℕ} (v:OrderedTuple k (n+k))
  (f:P (n+k)→ ℝ):P (n+k)→ ℝ :=
 fun g=>(1/(n.factorial:ℝ))*∑ h:P n,sgn h*f (g*q7 v h)
noncomputable def qt {n k:ℕ} (v:OrderedTuple k (n+k))
  (f:P (n+k)→ ℝ):P (n+k)→ ℝ :=
 fun g=>f g - qi v f g - q9 v f g
noncomputable def qan (n k:ℕ) (f:P (n+k)→ ℝ):P (n+k)→ ℝ :=
 fun g=>(1/(Fintype.card (OrderedTuple k (n+k)):ℝ)) *
  ∑ v:OrderedTuple k (n+k),qi v f (g*qf v)
noncomputable def qao (n k:ℕ) (f:P (n+k)→ ℝ):P (n+k)→ ℝ :=
 fun g=>(1/(Fintype.card (OrderedTuple k (n+k)):ℝ)) *
  ∑ v:OrderedTuple k (n+k),q9 v f (g*qf v)
lemma vV {n k:ℕ} (v:OrderedTuple k (n+k))
  (f:P (n+k)→ ℝ) (g:P (n+k)) (τ:P n) :
  qi v f (g*q7 v τ)=qi v f g:=by
 unfold qi;congr 1
 have h0:∀ h:P n,g*q7 v τ*q7 v h=g*q7 v (τ*h):=fun h=>by
  rw [mul_assoc,zF]
 simp_rw [h0]
 exact zA τ (fun h=>f (g*q7 v h))
lemma vP {n k:ℕ} (v:OrderedTuple k (n+k))
  (f:P (n+k)→ ℝ) (g:P (n+k)) (τ:P n) :
  q9 v f (g*q7 v τ)=sgn τ*q9 v f g:=by
 unfold q9
 have h0:∀ h:P n,g*q7 v τ*q7 v h=g*q7 v (τ*h):=fun h=>by
  rw [mul_assoc,zF]
 simp_rw [h0]
 have h1:(∑ h:P n,sgn h*f (g*q7 v (τ*h))) =
   sgn τ*∑ h:P n,sgn (τ*h)*f (g*q7 v (τ*h)):=by
  rw [mul_sum]
  refine sum_congr rfl (fun h _=>?_)
  rw [qS];have hsq:=vC τ
  calc sgn h*f (g*q7 v (τ*h))
   _=(sgn τ)^2*(sgn h*f (g*q7 v (τ*h))):=by rw [hsq,one_mul]
   _=sgn τ*(sgn τ*sgn h*f (g*q7 v (τ*h))):=by ring
 rw [h1,zA τ (fun h=>sgn h*f (g*q7 v h))]
 ring
lemma qap {n k:ℕ} (v:OrderedTuple k (n+k))
  (f:P (n+k)→ ℝ) (g:P (n+k)) :
  qi v (fun x=>f (x*qf v)) g=qi v f (g*qf v):=by
 unfold qi;congr 1
 refine sum_congr rfl (fun h _=>?_)
 dsimp only
 rw [mul_assoc,← wo v h,← mul_assoc]
lemma qad {n k:ℕ} (v:OrderedTuple k (n+k))
  (f:P (n+k)→ ℝ) (g:P (n+k)) :
  q9 v (fun x=>f (x*qf v)) g=q9 v f (g*qf v):=by
 unfold q9;congr 1
 refine sum_congr rfl (fun h _=>?_)
 dsimp only
 rw [mul_assoc,← wo v h,← mul_assoc]
lemma qaq {n k:ℕ} (v:OrderedTuple k (n+k))
  (f₁ f₂:P (n+k)→ ℝ) :
  q2 f₁ (qi v f₂)=q2 (qi v f₁) f₂:=by
 unfold q2 qi
 have hl:(∑ g:P (n+k),f₁ g*((1/(n.factorial:ℝ))*∑ h:P n,f₂ (g*q7 v h))) =
   (1/(n.factorial:ℝ))*∑ g:P (n+k),∑ h:P n,f₁ g*f₂ (g*q7 v h):=by
  rw [mul_sum];refine sum_congr rfl (fun g _=>?_)
  rw [mul_sum,mul_sum,mul_sum]
  exact sum_congr rfl (fun h _=>by ring)
 have hr:(∑ g:P (n+k),((1/(n.factorial:ℝ))*∑ h:P n,f₁ (g*q7 v h))*f₂ g) =
   (1/(n.factorial:ℝ))*∑ g:P (n+k),∑ h:P n,f₁ (g*q7 v h)*f₂ g:=by
  rw [mul_sum];refine sum_congr rfl (fun g _=>?_)
  rw [mul_sum,sum_mul,mul_sum];exact sum_congr rfl (fun h _=>by ring)
 rw [hl,hr];congr 1
 rw [sum_comm]
 conv_lhs =>
  rw [← Equiv.sum_comp (Equiv.inv (P n)) (fun h=>∑ g,f₁ g*f₂ (g*q7 v h))]
 have hin:∀ h:P n,(∑ g:P (n+k),f₁ g*f₂ (g*q7 v h⁻¹)) =
   ∑ g:P (n+k),f₁ (g*q7 v h)*f₂ g:=by
  intro h
  rw [← wh (q7 v h) (fun g=>f₁ g*f₂ (g*q7 v h⁻¹))]
  refine sum_congr rfl (fun g _=>?_)
  rw [mul_assoc,← zF,mul_inv_cancel,qfo,mul_one]
 simp_rw [Equiv.inv_apply,hin]
 rw [sum_comm]
lemma qcb {n k:ℕ} (v:OrderedTuple k (n+k))
  (f:P (n+k)→ ℝ) (g:P (n+k)) :
  q9 v f g=sgn g*qi v (fun x=>sgn x*f x) g:=by
 unfold q9 qi
 have h1:(∑ h:P n,sgn (g*q7 v h)*f (g*q7 v h)) =
   sgn g*∑ h:P n,sgn h*f (g*q7 v h):=by
  rw [mul_sum]
  refine sum_congr rfl (fun h _=>?_)
  rw [qS,qfp];ring
 rw [h1]
 have hsq:=vC g
 calc (1/(n.factorial:ℝ))*∑ h:P n,sgn h*f (g*q7 v h)
  _=(sgn g)^2*((1/(n.factorial:ℝ))*∑ h:P n,sgn h*f (g*q7 v h)):=by
   rw [hsq,one_mul]
  _=sgn g*((1/(n.factorial:ℝ))*(sgn g*∑ h:P n,sgn h*f (g*q7 v h))):=by
   ring
lemma qcw {n k:ℕ} (v:OrderedTuple k (n+k))
  (f₁ f₂:P (n+k)→ ℝ) :
  q2 f₁ (q9 v f₂)=q2 (q9 v f₁) f₂:=by
 have h1:q2 f₁ (q9 v f₂) =
   q2 (fun g=>sgn g*f₁ g) (qi v (fun g=>sgn g*f₂ g)):=by
  unfold q2;refine sum_congr rfl (fun g _=>by rw [qcb];ring)
 have h2:q2 (q9 v f₁) f₂ =
   q2 (qi v (fun g=>sgn g*f₁ g)) (fun g=>sgn g*f₂ g):=by
  unfold q2;refine sum_congr rfl (fun g _=>by rw [qcb];ring)
 rw [h1,h2,qaq]
lemma ve {n k:ℕ} (hn2:2≤ n)
  (v:OrderedTuple k (n+k)) (f₁ f₂:P (n+k)→ ℝ) :
  q2 (qi v f₁) (q9 v f₂)=0:=by
 let a:Fin n:=⟨0,by omega⟩
 let b:Fin n:=⟨1,by omega⟩
 have hab:a≠b:=fun h=>by have:=congr_arg Fin.val h;dsimp [a,b] at this;omega
 have heq:q2 (qi v f₁) (q9 v f₂) =
   -q2 (qi v f₁) (q9 v f₂):=by
  unfold q2
  conv_lhs =>
   rw [← wh (q7 v (Equiv.swap a b))
    (fun g=>qi v f₁ g*q9 v f₂ g)]
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun g _=>?_)
  rw [vV,vP,qbw hab];ring
 linarith
lemma qcx {n k:ℕ} (v:OrderedTuple k (n+k))
  (f:P (n+k)→ ℝ) :
  qi v (qi v f)=qi v f:=by
 ext g
 change (1/(n.factorial:ℝ))*∑ h:P n,qi v f (g*q7 v h)=qi v f g
 simp only [vV,sum_const,card_univ,Fintype.card_perm,
  Fintype.card_fin,nsmul_eq_mul]
 have h0:(n.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 field_simp [h0]
lemma qcj {n k:ℕ} (v:OrderedTuple k (n+k))
  (f:P (n+k)→ ℝ) :
  q9 v (q9 v f)=q9 v f:=by
 ext g
 change (1/(n.factorial:ℝ))*∑ h:P n,sgn h*q9 v f (g*q7 v h) =
  q9 v f g
 have hsq:∀ h:P n,sgn h*q9 v f (g*q7 v h)=q9 v f g:=fun h=>by
  rw [vP]
  have:=vC h
  calc sgn h*(sgn h*q9 v f g)=(sgn h)^2*q9 v f g:=by ring
   _=q9 v f g:=by rw [this,one_mul]
 simp only [hsq,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
 have h0:(n.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 field_simp [h0]
lemma qgt {n k:ℕ} (hn2:2≤ n)
  (v:OrderedTuple k (n+k)) (f:P (n+k)→ ℝ) :
  q5 (qt v f)≤ q5 f:=by
 have hp:q2 (qt v f) (qi v f)=0:=by
  unfold qt
  rw [vF,vF,vt (q9 v f),
   ve hn2,vt f,qaq,qcx]
  ring
 have hm:q2 (qt v f) (q9 v f)=0:=by
  unfold qt
  rw [vF,vF,ve hn2,
   vt f,qcw,qcj]
  ring
 have h0:q5 f =
   q5 (fun g=>qt v f g+(qi v f g+q9 v f g)):=by
  congr 1;ext g;unfold qt;ring
 rw [zX,zX,vX,hp,hm,
  ve hn2] at h0
 linarith [vD (qi v f),vD (q9 v f)]
lemma qfq {n k:ℕ} (hn2:2≤ n)
  (v:OrderedTuple k (n+k)) (f:P (n+k)→ ℝ) (g:P (n+k)) :
  wr (fun h:P n=>qt v f (g*q7 v h)):=by
 have hs0:(∑ h:P n,sgn h)=0:=qac hn2
 have h0:(n.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 constructor
 ·unfold qt
  simp_rw [vV,vP]
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,
   Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,← sum_mul,hs0,zero_mul,sub_zero]
  unfold qi;field_simp [h0];ring
 ·unfold qt
  simp_rw [vV,vP,mul_sub]
  rw [sum_sub_distrib,sum_sub_distrib]
  have h1:(∑ h:P n,sgn h*qi v f g)=0:=by rw [← sum_mul,hs0,zero_mul]
  have h2:(∑ h:P n,sgn h*(sgn h*q9 v f g)) =
    (n.factorial:ℝ)*q9 v f g:=by
   have hsq:∀ h:P n,sgn h*(sgn h*q9 v f g)=q9 v f g:=fun h=>by
    have:=vC h
    calc sgn h*(sgn h*q9 v f g)=(sgn h)^2*q9 v f g:=by ring
     _=q9 v f g:=by rw [this,one_mul]
   simp_rw [hsq,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [h1,sub_zero,h2]
  unfold q9;field_simp [h0];ring
lemma qiy {n k:ℕ} (hn2:2≤ n) (σ:P n) {μ:ℝ} (hμ:0≤ μ)
  (hb:qO n σ μ) (f:P (n+k)→ ℝ) :
  |q2 f (opR (q1 (qs n k*qp σ)) f)| ≤
   |q2 f (qan n k f)+sgn σ*q2 f (qao n k f)|+μ*q5 f:=by
 let N:ℝ:=Fintype.card (OrderedTuple k (n+k))
 have h23:0< N:=by
  dsimp [N]
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨qes n k⟩)
 have h6:q2 f (opR (q1 (qs n k*qp σ)) f) =
   (1/N)*∑ v:OrderedTuple k (n+k),
    ∑ ρ:P n,q1 σ ρ*∑ g:P (n+k),f g*f (g*(qf v*q7 v ρ)):=by
  have h1:q2 f (opR (q1 (qs n k*qp σ)) f) =
    ∑ π,q1 (qs n k*qp σ) π*∑ g:P (n+k),f g*f (g*π):=by
   unfold q2 opR
   simp_rw [mul_sum];rw [sum_comm]
   exact sum_congr rfl (fun π _=>sum_congr rfl (fun g _=>by ring))
  rw [h1,qcs]
 have h21:∀ v:OrderedTuple k (n+k),
   (∑ ρ:P n,q1 σ ρ*∑ g:P (n+k),f g*f (g*(qf v*q7 v ρ))) =
    q2 f (fun g=>qi v f (g*qf v)) +
    sgn σ*q2 f (fun g=>q9 v f (g*qf v)) +
    q2 (fun g=>qt v f (g*(qf v)⁻¹))
     (fun g=>∑ ρ:P n,q1 σ ρ*qt v f (g*q7 v ρ)):=by
  intro v
  let fc:P (n+k)→ ℝ:=fun g=>f (g*qf v)
  let T:(P (n+k)→ ℝ)→ (P (n+k)→ ℝ) :=
   fun u g=>∑ ρ:P n,q1 σ ρ*u (g*q7 v ρ)
  have h27:(∑ ρ:P n,q1 σ ρ*∑ g:P (n+k),f g*f (g*(qf v*q7 v ρ))) =
    q2 f (T fc):=by
   unfold q2;dsimp [T,fc]
   simp_rw [mul_sum];rw [sum_comm]
   refine sum_congr rfl (fun g _=>sum_congr rfl (fun ρ _=>?_))
   rw [mul_assoc,wo v ρ,← mul_assoc];ring
  rw [h27]
  have hTp:T (qi v fc)=qi v fc:=by
   ext g;dsimp [T]
   simp_rw [vV,← sum_mul,wL,one_mul]
  have hTm:T (q9 v fc)=fun g=>sgn σ*q9 v fc g:=by
   ext g;dsimp [T];simp_rw [vP]
   have h20:∀ ρ:P n,q1 σ ρ*(sgn ρ*q9 v fc g) =
     q1 σ ρ*(sgn σ*q9 v fc g):=by
    intro ρ
    by_cases hρ:ρ∈q3 σ
    ·rw [q3,mem_filter] at hρ
     have h26:=(Equiv.Perm.isConj_iff_cycleType_eq).mpr hρ.2.symm
     rw [isConj_iff] at h26;obtain ⟨c,rfl⟩:=h26
     have hs:sgn (c*σ*c⁻¹)=sgn σ:=by
      rw [qS,qS,zW];have hsq:=vC c
      calc sgn c*sgn σ*sgn c=(sgn c)^2*sgn σ:=by ring
       _=sgn σ:=by rw [hsq,one_mul]
     rw [hs]
    ·simp [q1,hρ]
   simp_rw [h20,← sum_mul,wL,one_mul]
  have h10:∀ u₁ u₂:P (n+k)→ ℝ,q2 u₁ (T u₂)=q2 (T u₁) u₂:=by
   intro u₁ u₂;unfold q2;dsimp [T]
   simp_rw [mul_sum,sum_mul];rw [sum_comm]
   conv_lhs =>
    rw [← Equiv.sum_comp (Equiv.inv (P n)) (fun ρ=>∑ g,u₁ g*(q1 σ ρ*u₂ (g*q7 v ρ)))]
   have hin:∀ ρ:P n,
     (∑ g:P (n+k),u₁ g*(q1 σ ρ⁻¹*u₂ (g*q7 v ρ⁻¹))) =
      ∑ g:P (n+k),q1 σ ρ*u₁ (g*q7 v ρ)*u₂ g:=by
    intro ρ
    rw [← wh (q7 v ρ) (fun g=>u₁ g*(q1 σ ρ⁻¹*u₂ (g*q7 v ρ⁻¹)))]
    refine sum_congr rfl (fun g _=>?_)
    rw [mul_assoc,← zF,mul_inv_cancel,qfo,mul_one,← qfa];ring
   simp_rw [Equiv.inv_apply,hin];rw [sum_comm]
  have h14:∀ u₁ u₂:P (n+k)→ ℝ,T (fun g=>u₁ g+u₂ g)=fun g=>T u₁ g+T u₂ g:=by
   intro u₁ u₂;ext g;dsimp [T]
   rw [← sum_add_distrib]
   exact sum_congr rfl (fun ρ _=>mul_add _ _ _)
  have h12:fc=fun g=>qt v fc g+(qi v fc g+q9 v fc g):=by
   ext g;unfold qt;ring
  have h24:T fc=fun g=>T (qt v fc) g +
    (qi v fc g+sgn σ*q9 v fc g):=by
   have h1:T fc=T (fun g=>qt v fc g+(qi v fc g+q9 v fc g)) :=
    congr_arg T h12
   rw [h1,h14 (qt v fc) (fun g=>qi v fc g+q9 v fc g),
    h14 (qi v fc) (q9 v fc),hTp,hTm]
  have h17:q2 (qi v f) (T (qt v fc))=0:=by
   rw [h10]
   have h32:T (qi v f)=qi v f:=by
    ext g;dsimp [T];simp_rw [vV,← sum_mul,wL,one_mul]
   rw [h32]
   unfold qt
   rw [wB,wB,qaq,qcx,
    ve hn2]
   ring
  have h18:q2 (q9 v f) (T (qt v fc))=0:=by
   rw [h10]
   have h29:T (q9 v f)=fun g=>sgn σ*q9 v f g:=by
    ext g;dsimp [T];simp_rw [vP]
    have h20:∀ ρ:P n,q1 σ ρ*(sgn ρ*q9 v f g) =
      q1 σ ρ*(sgn σ*q9 v f g):=by
     intro ρ
     by_cases hρ:ρ∈q3 σ
     ·rw [q3,mem_filter] at hρ
      have h26:=(Equiv.Perm.isConj_iff_cycleType_eq).mpr hρ.2.symm
      rw [isConj_iff] at h26;obtain ⟨c,rfl⟩:=h26
      have hs:sgn (c*σ*c⁻¹)=sgn σ:=by
       rw [qS,qS,zW];have hsq:=vC c
       calc sgn c*sgn σ*sgn c=(sgn c)^2*sgn σ:=by ring
        _=sgn σ:=by rw [hsq,one_mul]
      rw [hs]
     ·simp [q1,hρ]
    simp_rw [h20,← sum_mul,wL,one_mul]
   rw [h29,wS]
   unfold qt
   rw [wB,wB,qcw,qcj,
    vt (q9 v f) (qi v fc),
    ve hn2]
   ring
  have hfp:qi v fc=fun g=>qi v f (g*qf v) :=
   funext (qap v f)
  have hfm:q9 v fc=fun g=>q9 v f (g*qf v) :=
   funext (qad v f)
  have h11:qt v fc=fun g=>qt v f (g*qf v):=by
   ext g;unfold qt;dsimp [fc];rw [qap,qad]
  have h5:q2 (qt v f) (T (qt v fc)) =
    q2 (fun g=>qt v f (g*(qf v)⁻¹)) (T (qt v f)):=by
   rw [h11]
   unfold q2;dsimp [T]
   rw [← wh (qf v)⁻¹
    (fun g=>qt v f g*∑ ρ:P n,q1 σ ρ*qt v f (g*q7 v ρ*qf v))]
   refine sum_congr rfl (fun g _=>?_)
   exact congr_arg (fun x=>qt v f (g*(qf v)⁻¹)*x)
    (sum_congr rfl (fun ρ _=>congr_arg (fun y=>q1 σ ρ*qt v f y) (by
     rw [mul_assoc,← wo v ρ,← mul_assoc,inv_mul_cancel_right])))
  have h16:f=fun g=>qt v f g+(qi v f g+q9 v f g):=by
   ext g;unfold qt;ring
  have h25:q2 f (T fc) =
    q2 f (qi v fc)+sgn σ*q2 f (q9 v fc) +
    q2 (qt v f) (T (qt v fc)):=by
   rw [h24,vX,vX,wf]
   have hrf:q2 f (T (qt v fc))=q2 (qt v f) (T (qt v fc)):=by
    have h1:q2 f (T (qt v fc)) =
      q2 (fun g=>qt v f g+(qi v f g+q9 v f g))
       (T (qt v fc)):=congr_arg (fun u=>q2 u (T (qt v fc))) h16
    rw [h1,zb,zb,h17,h18];ring
   linarith
  rw [h25,hfp,hfm,h5]
 have h4:∀ v:OrderedTuple k (n+k),
   |q2 (fun g=>qt v f (g*(qf v)⁻¹))
     (fun g=>∑ ρ:P n,q1 σ ρ*qt v f (g*q7 v ρ))| ≤
    μ*q5 f:=by
  intro v
  let q:=qt v f
  let Tq:P (n+k)→ ℝ:=fun g=>∑ ρ:P n,q1 σ ρ*q (g*q7 v ρ)
  have hcs:=qjn (fun g=>q (g*(qf v)⁻¹)) Tq
  have h0:q5 (fun g=>q (g*(qf v)⁻¹))=q5 q :=
   wh (qf v)⁻¹ (fun g=>(q g)^2)
  have h8:q5 Tq≤ μ^2*q5 q:=by
   have h13:(n.factorial:ℝ)*q5 Tq =
     ∑ g:P (n+k),q5 (opR (q1 σ) (fun h:P n=>q (g*q7 v h))):=by
    unfold q5 opR;dsimp [Tq]
    have h33:∀ g:P (n+k),
      (∑ h:P n,(∑ ρ:P n,q1 σ ρ*q (g*q7 v (h*ρ)))^2) =
      ∑ h:P n,(∑ ρ:P n,q1 σ ρ*q (g*q7 v h*q7 v ρ))^2:=by
     intro g;refine sum_congr rfl (fun h _=>?_)
     exact congr_arg (fun x=>x^2)
      (sum_congr rfl (fun ρ _=>by rw [zF,mul_assoc]))
    simp_rw [h33]
    rw [sum_comm]
    have h22:∀ h:P n,
      (∑ g:P (n+k),(∑ ρ:P n,q1 σ ρ*q (g*q7 v h*q7 v ρ))^2) =
       ∑ g:P (n+k),(∑ ρ:P n,q1 σ ρ*q (g*q7 v ρ))^2:=fun h =>
     wh (q7 v h) (fun g=>(∑ ρ:P n,q1 σ ρ*q (g*q7 v ρ))^2)
    simp_rw [h22,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
   have h15:(n.factorial:ℝ)*q5 q =
     ∑ g:P (n+k),q5 (fun h:P n=>q (g*q7 v h)):=by
    unfold q5;rw [sum_comm]
    have h22:∀ h:P n,(∑ g:P (n+k),(q (g*q7 v h))^2) =
      ∑ g:P (n+k),(q g)^2:=fun h=>wh (q7 v h) (fun g=>(q g)^2)
    simp_rw [h22,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
   have h9:(∑ g:P (n+k),q5 (opR (q1 σ) (fun h:P n=>q (g*q7 v h)))) ≤
     ∑ g:P (n+k),μ^2*q5 (fun h:P n=>q (g*q7 v h)) :=
    sum_le_sum (fun g _ =>
     qfl (qfa σ) hμ hb _ (qfq hn2 v f g))
   rw [← mul_sum,← h13,← h15] at h9
   have h28:(0:ℝ)< (n.factorial:ℝ):=Nat.cast_pos.mpr (Nat.factorial_pos n)
   nlinarith
  rw [h0] at hcs
  have h19:(q2 (fun g=>q (g*(qf v)⁻¹)) Tq)^2≤ (μ*q5 q)^2:=by
   calc (q2 (fun g=>q (g*(qf v)⁻¹)) Tq)^2
    _≤ q5 q*q5 Tq:=hcs
    _≤ q5 q*(μ^2*q5 q):=mul_le_mul_of_nonneg_left h8 (vD q)
    _=(μ*q5 q)^2:=by ring
  have h30:|q2 (fun g=>q (g*(qf v)⁻¹)) Tq|≤ μ*q5 q:=by
   have h1:=sq_le_sq.mp h19
   rwa [abs_of_nonneg (mul_nonneg hμ (vD q))] at h1
  exact h30.trans (mul_le_mul_of_nonneg_left (qgt hn2 v f) hμ)
 rw [h6]
 simp_rw [h21]
 rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add]
 have hBp:(1/N)*∑ v:OrderedTuple k (n+k),
    q2 f (fun g=>qi v f (g*qf v))=q2 f (qan n k f):=by
  unfold q2 qan;dsimp [N]
  simp_rw [mul_sum];rw [sum_comm]
  exact sum_congr rfl (fun g _=>sum_congr rfl (fun v _=>by ring))
 have hBm:(1/N)*∑ v:OrderedTuple k (n+k),
    sgn σ*q2 f (fun g=>q9 v f (g*qf v)) =
   sgn σ*q2 f (qao n k f):=by
  unfold q2 qao;dsimp [N]
  simp_rw [mul_sum];rw [sum_comm]
  exact sum_congr rfl (fun g _=>sum_congr rfl (fun v _=>by ring))
 rw [hBp,hBm]
 have h31:=abs_add_le (q2 f (qan n k f)+sgn σ*q2 f (qao n k f))
  ((1/N)*∑ v:OrderedTuple k (n+k),
   q2 (fun g=>qt v f (g*(qf v)⁻¹))
    (fun g=>∑ ρ:P n,q1 σ ρ*qt v f (g*q7 v ρ)))
 have h7:|(1/N)*∑ v:OrderedTuple k (n+k),
   q2 (fun g=>qt v f (g*(qf v)⁻¹))
    (fun g=>∑ ρ:P n,q1 σ ρ*qt v f (g*q7 v ρ))|≤ μ*q5 f:=by
  rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤ 1/N)]
  have h1:=(Finset.abs_sum_le_sum_abs _ Finset.univ).trans
   (sum_le_sum (fun v (_:v∈Finset.univ)=>h4 v))
  rw [sum_const,card_univ,nsmul_eq_mul] at h1
  change (1/N)*_≤ _
  have h2:=mul_le_mul_of_nonneg_left h1 (by positivity:(0:ℝ)≤ 1/N)
  have h3:(1/N)*(N*(μ*q5 f))=μ*q5 f:=by field_simp [h23.ne']
  linarith
 linarith
end H1Proof
namespace Mod4
open Finset (sum_congr mem_filter mem_univ sum_comm mul_sum sum_mul sum_add_distrib sum_sub_distrib card_pos sum_const sum_ite sum_filter sum_bij card_bij sum_le_sum mem_image mem_inter univ_inter filter_mem_eq_inter card_univ sum_neg_distrib sum_div sum_eq_single sum_subset sum_singleton mem_singleton card_filter)
open OMA.S_arxiv_1804_02776 (OrderedTuple)
open scoped BigOperators
open Classical
section GRepBasics
variable {G:Type*} [Group G] [Fintype G]
def qW {V:Type*} [AddCommGroup V] [Module ℂ V] (ρ:G →* Module.End ℂ V)
  (W:Submodule ℂ V):Prop :=
 ∀ g:G,∀ v∈W,ρ g v∈W
def q6 {V:Type*} [AddCommGroup V] [Module ℂ V] (ρ:G →* Module.End ℂ V)
  (W:Submodule ℂ V) (hW:qW ρ W):G →* Module.End ℂ W where
 toFun g :=
  {
   toFun:=fun v=>⟨ρ g v.1,hW g v.1 v.2⟩
   map_add':=fun u v=>Subtype.ext (map_add (ρ g) u.1 v.1)
   map_smul':=fun c v=>Subtype.ext (map_smul (ρ g) c v.1) }
 map_one':=by ext v;simp
 map_mul' g h:=by ext v;simp
def qx {V:Type*} [AddCommGroup V] [Module ℂ V] (ρ:G →* Module.End ℂ V):Prop :=
 Nontrivial V∧∀ W:Submodule ℂ V,qW ρ W→ W=⊥∨W=⊤
def qj {V₁ V₂:Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (ρ₁:G →* Module.End ℂ V₁) (ρ₂:G →* Module.End ℂ V₂):Prop :=
 ∃ e:V₁ ≃ₗ[ℂ] V₂,∀ g:G,∀ v:V₁,e (ρ₁ g v)=ρ₂ g (e v)
lemma qdp {V:Type*} [AddCommGroup V] [Module ℂ V] (ρ:G →* Module.End ℂ V) :
  qj ρ ρ :=
 ⟨LinearEquiv.refl ℂ V,fun _ _=>rfl⟩
lemma qk {V₁ V₂:Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] {ρ₁:G →* Module.End ℂ V₁} {ρ₂:G →* Module.End ℂ V₂}
  (h:qj ρ₁ ρ₂):qj ρ₂ ρ₁:=by
 obtain ⟨e,he⟩:=h
 refine ⟨e.symm,fun g v=>?_⟩
 apply e.injective
 rw [e.apply_symm_apply,he g (e.symm v),e.apply_symm_apply]
lemma qR {V₁ V₂ V₃:Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃]
  {ρ₁:G →* Module.End ℂ V₁} {ρ₂:G →* Module.End ℂ V₂} {ρ₃:G →* Module.End ℂ V₃}
  (h12:qj ρ₁ ρ₂) (h23:qj ρ₂ ρ₃):qj ρ₁ ρ₃:=by
 obtain ⟨e1,he1⟩:=h12
 obtain ⟨e2,he2⟩:=h23
 exact ⟨e1.trans e2,fun g v=>by simp [he1,he2]⟩
noncomputable def q0 {V:Type*} [AddCommGroup V] [Module ℂ V]
  (ρ:G →* Module.End ℂ V) (g:G):ℂ :=
 LinearMap.trace ℂ V (ρ g)
lemma qdv {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:G →* Module.End ℂ V) :
  q0 ρ 1=(Module.finrank ℂ V:ℂ):=by
 unfold q0;rw [map_one,LinearMap.trace_one]
lemma wx {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:G →* Module.End ℂ V) (c g:G) :
  q0 ρ (c*g*c⁻¹)=q0 ρ g:=by
 unfold q0
 rw [ρ.map_mul,ρ.map_mul,LinearMap.trace_mul_comm,← mul_assoc,← ρ.map_mul,inv_mul_cancel,
  ρ.map_one,one_mul]
lemma qdt {V V₁ V₂:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
  {ρ:G →* Module.End ℂ V} {ρ₁:G →* Module.End ℂ V₁} {ρ₂:G →* Module.End ℂ V₂}
  (e:V ≃ₗ[ℂ] V₁ × V₂) (he:∀ g v,e (ρ g v)=(ρ₁ g (e v).1,ρ₂ g (e v).2)) (g:G) :
  q0 ρ g=q0 ρ₁ g+q0 ρ₂ g:=by
 unfold q0
 have h0:ρ g=e.symm.conj ((ρ₁ g).prodMap (ρ₂ g)):=by
  apply LinearMap.ext;intro v
  simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_symm]
  apply e.injective
  rw [e.apply_symm_apply,he g v]
  rfl
 rw [h0,LinearMap.trace_conj',LinearMap.trace_prodMap']
lemma qq {V₁ V₂:Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
  {ρ₁:G →* Module.End ℂ V₁} {ρ₂:G →* Module.End ℂ V₂}
  (h:qj ρ₁ ρ₂):q0 ρ₁=q0 ρ₂:=by
 obtain ⟨e,he⟩:=h
 ext g
 unfold q0
 have h0:ρ₂ g=e.conj (ρ₁ g):=by
  ext v
  simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [he g (e.symm v),e.apply_symm_apply]
 rw [h0,LinearMap.trace_conj']
noncomputable def ql (f h:G→ ℂ):ℂ :=
 ((Fintype.card G:ℂ))⁻¹*∑ g:G,f g*h g⁻¹
lemma wM (f h:G→ ℂ):ql f h=ql h f:=by
 unfold ql;congr 1
 rw [← Equiv.sum_comp (Equiv.inv G) (fun g=>f g*h g⁻¹)]
 exact sum_congr rfl (fun g _=>by simp [mul_comm])
lemma vm (f₁ f₂ h:G→ ℂ) :
  ql (fun g=>f₁ g+f₂ g) h=ql f₁ h+ql f₂ h:=by
 unfold ql
 simp_rw [add_mul,sum_add_distrib,mul_add]
lemma wj (f h₁ h₂:G→ ℂ) :
  ql f (fun g=>h₁ g+h₂ g)=ql f h₁+ql f h₂:=by
 rw [wM,vm,wM h₁,wM h₂]
lemma qjy {V:Type*} [AddCommGroup V] [Module ℂ V]
  (ρ:G →* Module.End ℂ V) (W:Submodule ℂ V) (hW:qW ρ W) :
  ∃ W':Submodule ℂ V,qW ρ W'∧IsCompl W W':=by
 obtain ⟨U,hU⟩:=Submodule.exists_isCompl W
 let π:V →ₗ[ℂ] V:=W.subtype.comp (W.projectionOnto U hU)
 have hπ_mem:∀ v,π v∈W:=fun v=>(W.projectionOnto U hU v).2
 have hπ_id:∀ w∈W,π w=w:=fun w hw=>by
  change (W.projectionOnto U hU w:V)=w
  exact congr_arg Subtype.val (Submodule.projectionOnto_apply_left hU ⟨w,hw⟩)
 let cG:ℂ:=(Fintype.card G:ℂ)
 have hcG:cG≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
 let P:V →ₗ[ℂ] V:=cG⁻¹•∑ g:G,(ρ g) ∘ₗ π ∘ₗ (ρ g⁻¹)
 have h2:∀ v,P v∈W:=by
  intro v
  dsimp [P]
  rw [LinearMap.sum_apply]
  exact W.smul_mem _ (W.sum_mem (fun g _=>hW g _ (hπ_mem _)))
 have h3:∀ w∈W,P w=w:=by
  intro w hw
  dsimp [P]
  rw [LinearMap.sum_apply]
  have h4:∀ g:G,((ρ g) ∘ₗ π ∘ₗ (ρ g⁻¹)) w=w:=fun g=>by
   simp only [LinearMap.comp_apply]
   rw [hπ_id _ (hW g⁻¹ w hw)]
   change (ρ g*ρ g⁻¹) w=w
   rw [← map_mul,mul_inv_cancel,map_one];rfl
  simp_rw [h4,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  rw [smul_smul,inv_mul_cancel₀ hcG,one_smul]
 have h0:∀ h:G,∀ v:V,P (ρ h v)=ρ h (P v):=by
  intro h v
  dsimp [P]
  simp only [LinearMap.sum_apply,map_smul,map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g=>((ρ g) ∘ₗ π ∘ₗ (ρ g⁻¹)) (ρ h v))]
  refine sum_congr rfl (fun g _=>?_)
  simp only [Equiv.coe_mulLeft,LinearMap.comp_apply]
  have h1:ρ (h*g)⁻¹ (ρ h v)=ρ g⁻¹ v:=by
   change (ρ (h*g)⁻¹*ρ h) v=_
   rw [← map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  rw [h1]
  change (ρ (h*g)) _=(ρ h*ρ g) _
  rw [map_mul]
 refine ⟨LinearMap.ker P,?_,?_⟩
 ·intro g v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [h0 g v,hv,map_zero]
 ·constructor
  ·rw [disjoint_iff,Submodule.eq_bot_iff]
   intro v ⟨hvW,hvK⟩
   change v∈LinearMap.ker P at hvK
   rw [LinearMap.mem_ker] at hvK
   rw [h3 v hvW] at hvK
   exact hvK
  ·rw [codisjoint_iff,Submodule.eq_top_iff']
   intro v
   have hv:v=P v+(v - P v):=by abel
   rw [hv]
   refine Submodule.add_mem_sup (h2 v) ?_
   rw [LinearMap.mem_ker,map_sub,h3 _ (h2 v),sub_self]
lemma zj {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:G →* Module.End ℂ V) {W W':Submodule ℂ V}
  (hW:qW ρ W) (hW':qW ρ W') (hC:IsCompl W W') (g:G) :
  q0 ρ g=q0 (q6 ρ W hW) g+q0 (q6 ρ W' hW') g:=by
 let e:(W × W') ≃ₗ[ℂ] V:=Submodule.prodEquivOfIsCompl W W' hC
 have h0:ρ g=e.conj ((q6 ρ W hW g).prodMap (q6 ρ W' hW' g)):=by
  ext v
  simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe]
  obtain ⟨⟨w,hw⟩,⟨w',hw'⟩,rfl⟩:∃ x:W,∃ y:W',e (x,y)=v :=
   ⟨(e.symm v).1,(e.symm v).2,by simp⟩
  simp only [LinearEquiv.symm_apply_apply,LinearMap.prodMap_apply]
  change ρ g (w+w')=ρ g w+ρ g w'
  exact map_add (ρ g) w w'
 unfold q0
 rw [h0,LinearMap.trace_conj',LinearMap.trace_prodMap']
lemma qfc {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (P:Module.End ℂ V) (hP:P*P=P) :
  LinearMap.trace ℂ V P=(Module.finrank ℂ (LinearMap.range P):ℂ):=by
 have hC:IsCompl (LinearMap.range P) (LinearMap.ker P):=by
  constructor
  ·rw [disjoint_iff,Submodule.eq_bot_iff]
   intro v ⟨hvR,hvK⟩
   obtain ⟨u,rfl⟩:=hvR
   change P u∈LinearMap.ker P at hvK
   rw [LinearMap.mem_ker] at hvK
   have h1:P (P u)=P u:=congr_fun (congr_arg DFunLike.coe hP) u
   rw [h1] at hvK;exact hvK
  ·rw [codisjoint_iff,Submodule.eq_top_iff']
   intro v
   have hv:v=P v+(v - P v):=by abel
   rw [hv]
   refine Submodule.add_mem_sup ⟨v,rfl⟩ ?_
   rw [LinearMap.mem_ker,map_sub]
   have h1:P (P v)=P v:=congr_fun (congr_arg DFunLike.coe hP) v
   rw [h1,sub_self]
 let e:(LinearMap.range P × LinearMap.ker P) ≃ₗ[ℂ] V :=
  Submodule.prodEquivOfIsCompl _ _ hC
 have h0:P=e.conj ((LinearMap.id:Module.End ℂ (LinearMap.range P)).prodMap
   (0:Module.End ℂ (LinearMap.ker P))):=by
  ext v
  obtain ⟨⟨w,u,rfl⟩,⟨k,hk⟩,rfl⟩:∃ x:LinearMap.range P,∃ y:LinearMap.ker P,e (x,y)=v :=
   ⟨(e.symm v).1,(e.symm v).2,by simp⟩
  simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
   LinearEquiv.symm_apply_apply,LinearMap.prodMap_apply,LinearMap.id_apply,LinearMap.zero_apply]
  change P (P u+k)=P u+0
  rw [map_add,LinearMap.mem_ker.mp hk,add_zero,add_zero]
  exact congr_fun (congr_arg DFunLike.coe hP) u
 conv_lhs=>rw [h0]
 rw [LinearMap.trace_conj',LinearMap.trace_prodMap',LinearMap.trace_id,map_zero,add_zero]
lemma wX {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:G →* Module.End ℂ V) [Nontrivial V] :
  ∃ (W:Submodule ℂ V) (hW:qW ρ W),qx (q6 ρ W hW):=by
 have h3:∀ d:ℕ,∀ W:Submodule ℂ V,(hW:qW ρ W)→ W≠⊥ →
   Module.finrank ℂ W≤ d →
   ∃ (U:Submodule ℂ V) (hU:qW ρ U),U≤ W∧qx (q6 ρ U hU):=by
  intro d
  induction d with
  | zero =>
   intro W _ hne hle
   exfalso
   obtain ⟨w,hw,hw0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
   have h4:0< Module.finrank ℂ W :=
    (Module.finrank_pos_iff (R:=ℂ) (M:=W)).mpr ⟨⟨⟨w,hw⟩,0,fun h=>hw0 (congr_arg Subtype.val h)⟩⟩
   omega
  | succ d ih =>
   intro W hW hne hle
   by_cases hirr:∀ U:Submodule ℂ V,qW ρ U→ U≤ W→ U=⊥∨U=W
   ·refine ⟨W,hW,le_refl W,?_,?_⟩
    ·obtain ⟨w,hw,hw0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
     exact ⟨⟨⟨w,hw⟩,0,fun h=>hw0 (congr_arg Subtype.val h)⟩⟩
    ·intro U' hU'
     let U:Submodule ℂ V:=U'.map W.subtype
     have h2:U≤ W:=by
      rintro _ ⟨x,_,rfl⟩;exact x.2
     have h1:qW ρ U:=by
      rintro g _ ⟨x,hx,rfl⟩
      exact ⟨q6 ρ W hW g x,hU' g x hx,rfl⟩
     rcases hirr U h1 h2 with hbot | htop
     ·left
      rw [Submodule.eq_bot_iff]
      intro x hx
      have:(x:V)∈(⊥:Submodule ℂ V):=by rw [← hbot];exact ⟨x,hx,rfl⟩
      exact Subtype.ext this
     ·right
      rw [Submodule.eq_top_iff']
      intro x
      have hxU:(x:V)∈U:=by rw [htop];exact x.2
      obtain ⟨y,hy,hyx⟩:=hxU
      have:y=x:=Subtype.ext hyx
      rwa [← this]
   ·push Not at hirr
    obtain ⟨U,h1,h2,hU_ne_bot,hU_ne_W⟩:=hirr
    have hlt:Module.finrank ℂ U< Module.finrank ℂ W:=by
     have hle':=Submodule.finrank_mono h2
     rcases eq_or_lt_of_le hle' with heq | hlt
     ·exfalso
      exact hU_ne_W (Submodule.eq_of_le_of_finrank_eq h2 heq)
     ·exact hlt
    obtain ⟨U₀,hU₀_inv,hU₀_le,hU₀_irr⟩:=ih U h1 hU_ne_bot (by omega)
    exact ⟨U₀,hU₀_inv,hU₀_le.trans h2,hU₀_irr⟩
 have h0:(⊤:Submodule ℂ V)≠⊥:=by
  intro h
  obtain ⟨v,hv⟩:=exists_ne (0:V)
  have:v∈(⊥:Submodule ℂ V):=by rw [← h];trivial
  exact hv this
 obtain ⟨U,hU,_,hirr⟩:=h3 (Module.finrank ℂ V) ⊤ (fun _ _ _=>trivial) h0
  (by simp [finrank_top])
 exact ⟨U,hU,hirr⟩
lemma qT {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:G →* Module.End ℂ V) :
  ∃ (k:ℕ) (W:Fin k→ Submodule ℂ V) (hW:∀ i,qW ρ (W i)),
   (∀ i,qx (q6 ρ (W i) (hW i))) ∧
   (∀ g:G,q0 ρ g=∑ i:Fin k,q0 (q6 ρ (W i) (hW i)) g) ∧
   Module.finrank ℂ V=∑ i:Fin k,Module.finrank ℂ (W i):=by
 have h6:∀ d:ℕ,∀ (U:Submodule ℂ V) (hU:qW ρ U),Module.finrank ℂ U≤ d →
   ∃ (k:ℕ) (W:Fin k→ Submodule ℂ V) (hW:∀ i,qW ρ (W i)),
    (∀ i,W i≤ U) ∧
    (∀ i,qx (q6 ρ (W i) (hW i))) ∧
    (∀ g:G,q0 (q6 ρ U hU) g=∑ i:Fin k,q0 (q6 ρ (W i) (hW i)) g) ∧
    Module.finrank ℂ U=∑ i:Fin k,Module.finrank ℂ (W i):=by
  intro d
  induction d with
  | zero =>
   intro U hU hle
   have hU0:Module.finrank ℂ U=0:=by omega
   have h3:Subsingleton U:=by
    rw [← Module.finrank_zero_iff (R:=ℂ) (M:=U)];exact hU0
   refine ⟨0,Fin.elim0,fun i=>i.elim0,fun i=>i.elim0,fun i=>i.elim0,?_,?_⟩
   ·intro g;simp only [Finset.univ_eq_empty,Finset.sum_empty]
    unfold q0
    have h7:q6 ρ U hU g=0:=by
     ext x;exact congr_arg Subtype.val (Subsingleton.elim (q6 ρ U hU g x) 0)
    rw [h7,map_zero]
   ·simp [hU0]
  | succ d ih =>
   intro U hU hle
   by_cases hU0:Module.finrank ℂ U=0
   ·exact ih U hU (by omega)
   ·have:Nontrivial U:=(Module.finrank_pos_iff (R:=ℂ) (M:=U)).mp (by omega)
    obtain ⟨W₁',hW₁',hirr'⟩:=wX (q6 ρ U hU)
    obtain ⟨W₂',hW₂',hC'⟩:=qjy (q6 ρ U hU) W₁' hW₁'
    let W₁:Submodule ℂ V:=W₁'.map U.subtype
    let W₂:Submodule ℂ V:=W₂'.map U.subtype
    have hW₁_le:W₁≤ U:=by rintro _ ⟨x,_,rfl⟩;exact x.2
    have hW₂_le:W₂≤ U:=by rintro _ ⟨x,_,rfl⟩;exact x.2
    have hW₁_inv:qW ρ W₁:=by
     rintro g _ ⟨x,hx,rfl⟩;exact ⟨q6 ρ U hU g x,hW₁' g x hx,rfl⟩
    have hW₂_inv:qW ρ W₂:=by
     rintro g _ ⟨x,hx,rfl⟩;exact ⟨q6 ρ U hU g x,hW₂' g x hx,rfl⟩
    have he1:qj (q6 (q6 ρ U hU) W₁' hW₁') (q6 ρ W₁ hW₁_inv):=by
     refine ⟨{
       toFun:=fun x=>⟨x.1.1,⟨x.1,x.2,rfl⟩⟩
       invFun:=fun y=>⟨⟨y.1,hW₁_le y.2⟩,by
        obtain ⟨z,hz,hzy⟩:=y.2
        have h9:(⟨y.1,hW₁_le y.2⟩:U)=z:=Subtype.ext hzy.symm
        rwa [h9]⟩
       map_add':=fun _ _=>rfl
       map_smul':=fun _ _=>rfl
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl },fun g x=>rfl⟩
    have he2:qj (q6 (q6 ρ U hU) W₂' hW₂') (q6 ρ W₂ hW₂_inv):=by
     refine ⟨{
       toFun:=fun x=>⟨x.1.1,⟨x.1,x.2,rfl⟩⟩
       invFun:=fun y=>⟨⟨y.1,hW₂_le y.2⟩,by
        obtain ⟨z,hz,hzy⟩:=y.2
        have h9:(⟨y.1,hW₂_le y.2⟩:U)=z:=Subtype.ext hzy.symm
        rwa [h9]⟩
       map_add':=fun _ _=>rfl
       map_smul':=fun _ _=>rfl
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl },fun g x=>rfl⟩
    have h5:qx (q6 ρ W₁ hW₁_inv):=by
     obtain ⟨e,he⟩:=he1
     haveI:Nontrivial W₁':=hirr'.1
     refine ⟨⟨⟨e 0,e (Classical.choose (exists_ne (0:W₁'))),fun h =>
      Classical.choose_spec (exists_ne (0:W₁')) (e.injective h.symm)⟩⟩,?_⟩
     intro Z hZ
     let Z':Submodule ℂ W₁':=Z.comap e.toLinearMap
     have hZ':qW (q6 (q6 ρ U hU) W₁' hW₁') Z':=fun g x hx=>by
      change e _∈Z;rw [he g x];exact hZ g _ hx
     rcases hirr'.2 Z' hZ' with hbot | htop
     ·left;rw [Submodule.eq_bot_iff];intro y hy
      have:e.symm y∈Z':=by change e (e.symm y)∈Z;simpa using hy
      rw [hbot] at this;exact (e.symm.map_eq_zero_iff).mp this
     ·right;rw [Submodule.eq_top_iff'];intro y
      have:e.symm y∈Z':=by rw [htop];trivial
      change e (e.symm y)∈Z at this;simpa using this
    have h0:Module.finrank ℂ U=Module.finrank ℂ W₁'+Module.finrank ℂ W₂':=by
     have:=Submodule.finrank_add_eq_of_isCompl hC'
     omega
    have h2:Module.finrank ℂ W₁'=Module.finrank ℂ W₁:=by
     obtain ⟨e,_⟩:=he1;exact e.finrank_eq
    have h1:Module.finrank ℂ W₂'=Module.finrank ℂ W₂:=by
     obtain ⟨e,_⟩:=he2;exact e.finrank_eq
    have h8:0< Module.finrank ℂ W₁':=Module.finrank_pos_iff.mpr hirr'.1
    obtain ⟨k,W,hW,hW_le,hW_irr,hW_ch,hW_dim⟩:=ih W₂ hW₂_inv (by omega)
    refine ⟨k+1,Fin.cons W₁ W,Fin.cases hW₁_inv hW,?_,?_,?_,?_⟩
    ·intro i;refine Fin.cases hW₁_le (fun j=>(hW_le j).trans hW₂_le) i
    ·intro i;refine Fin.cases h5 hW_irr i
    ·intro g
     rw [Fin.sum_univ_succ]
     have htr:=zj (q6 ρ U hU) hW₁' hW₂' hC' g
     have hc1:q0 (q6 (q6 ρ U hU) W₁' hW₁') g=q0 (q6 ρ W₁ hW₁_inv) g :=
      congr_fun (qq he1) g
     have hc2:q0 (q6 (q6 ρ U hU) W₂' hW₂') g=q0 (q6 ρ W₂ hW₂_inv) g :=
      congr_fun (qq he2) g
     rw [htr,hc1,hc2,hW_ch g]
     rfl
    ·rw [Fin.sum_univ_succ]
     change Module.finrank ℂ U=Module.finrank ℂ W₁+∑ j:Fin k,Module.finrank ℂ (W j)
     omega
 obtain ⟨k,W,hW,_,hW_irr,hW_ch,hW_dim⟩:=h6 (Module.finrank ℂ V) ⊤ (fun _ _ _=>trivial)
  (by simp [finrank_top])
 have h4:qj ρ (q6 ρ ⊤ (fun _ _ _=>trivial)) :=
  ⟨(Submodule.topEquiv:(⊤:Submodule ℂ V) ≃ₗ[ℂ] V).symm,fun g v=>rfl⟩
 refine ⟨k,W,hW,hW_irr,?_,?_⟩
 ·intro g;rw [congr_fun (qq h4) g,hW_ch g]
 ·rw [← finrank_top ℂ V,hW_dim]
lemma qje {V₁ V₂:Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  {ρ₁:G →* Module.End ℂ V₁} {ρ₂:G →* Module.End ℂ V₂}
  (h1:qx ρ₁) (h2:qx ρ₂)
  (T:V₁ →ₗ[ℂ] V₂) (hT:∀ g:G,∀ v:V₁,T (ρ₁ g v)=ρ₂ g (T v)) :
  T=0∨Function.Bijective T:=by
 have h3:qW ρ₁ (LinearMap.ker T):=fun g v hv=>by
  rw [LinearMap.mem_ker] at hv ⊢;rw [hT g v,hv,map_zero]
 have h0:qW ρ₂ (LinearMap.range T):=by
  rintro g _ ⟨v,rfl⟩;exact ⟨ρ₁ g v,hT g v⟩
 rcases h1.2 _ h3 with hk_bot | hk_top
 ·right
  have h4:Function.Injective T:=LinearMap.ker_eq_bot.mp hk_bot
  rcases h2.2 _ h0 with hr_bot | hr_top
  ·exfalso
   haveI:=h1.1
   obtain ⟨v,hv⟩:=exists_ne (0:V₁)
   have:T v∈(⊥:Submodule ℂ V₂):=by rw [← hr_bot];exact ⟨v,rfl⟩
   exact hv (h4 (by simpa using this))
  ·exact ⟨h4,LinearMap.range_eq_top.mp hr_top⟩
 ·left;exact LinearMap.ker_eq_top.mp hk_top
lemma qcc {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ:G →* Module.End ℂ V} (h:qx ρ)
  (T:Module.End ℂ V) (hT:∀ g:G,∀ v:V,T (ρ g v)=ρ g (T v)) :
  ∃ c:ℂ,T=c•LinearMap.id:=by
 haveI:=h.1
 obtain ⟨c,hc⟩:=Module.End.exists_eigenvalue T
 let S:Module.End ℂ V:=T - c•LinearMap.id
 have hS:∀ g:G,∀ v:V,S (ρ g v)=ρ g (S v):=fun g v=>by
  simp only [S,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,hT]
 have h0:¬ Function.Injective S:=by
  intro hinj
  obtain ⟨v,hv⟩:=hc.exists_hasEigenvector
  apply hv.2
  apply hinj
  simp [S,hv.apply_eq_smul]
 rcases qje h h S hS with hzero | hbij
 ·refine ⟨c,?_⟩
  exact sub_eq_zero.mp hzero
 ·exact (h0 hbij.1).elim
noncomputable def zT {V₁ V₂:Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  (ρ₁:G →* Module.End ℂ V₁) (ρ₂:G →* Module.End ℂ V₂) (A:V₁ →ₗ[ℂ] V₂):V₁ →ₗ[ℂ] V₂ :=
 ((Fintype.card G:ℂ))⁻¹•∑ g:G,(ρ₂ g) ∘ₗ A ∘ₗ (ρ₁ g⁻¹)
lemma qar {V₁ V₂:Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  (ρ₁:G →* Module.End ℂ V₁) (ρ₂:G →* Module.End ℂ V₂) (A:V₁ →ₗ[ℂ] V₂)
  (h:G) (v:V₁) :
  zT ρ₁ ρ₂ A (ρ₁ h v)=ρ₂ h (zT ρ₁ ρ₂ A v):=by
 dsimp [zT]
 simp only [LinearMap.sum_apply,map_smul,map_sum]
 congr 1
 rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g=>((ρ₂ g) ∘ₗ A ∘ₗ (ρ₁ g⁻¹)) (ρ₁ h v))]
 refine sum_congr rfl (fun g _=>?_)
 simp only [Equiv.coe_mulLeft,LinearMap.comp_apply]
 have h1:ρ₁ (h*g)⁻¹ (ρ₁ h v)=ρ₁ g⁻¹ v:=by
  change (ρ₁ (h*g)⁻¹*ρ₁ h) v=_
  rw [← map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
 rw [h1]
 change (ρ₂ (h*g)) _=(ρ₂ h*ρ₂ g) _
 rw [map_mul]
lemma qck {V₁ V₂:Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  {ρ₁:G →* Module.End ℂ V₁} {ρ₂:G →* Module.End ℂ V₂}
  (h1:qx ρ₁) (h2:qx ρ₂) (hne:¬ qj ρ₁ ρ₂) (A:V₁ →ₗ[ℂ] V₂) :
  zT ρ₁ ρ₂ A=0:=by
 rcases qje h1 h2 (zT ρ₁ ρ₂ A) (qar ρ₁ ρ₂ A) with hzero | hbij
 ·exact hzero
 ·exfalso;exact hne ⟨LinearEquiv.ofBijective _ hbij,qar ρ₁ ρ₂ A⟩
lemma qgu {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ:G →* Module.End ℂ V} (h:qx ρ) (A:Module.End ℂ V) :
  zT ρ ρ A=(LinearMap.trace ℂ V A/(Module.finrank ℂ V:ℂ))•LinearMap.id:=by
 obtain ⟨c,hc⟩:=qcc h (zT ρ ρ A) (qar ρ ρ A)
 have htr:LinearMap.trace ℂ V (zT ρ ρ A)=LinearMap.trace ℂ V A:=by
  dsimp [zT]
  rw [map_smul,map_sum]
  have h1:∀ g:G,LinearMap.trace ℂ V ((ρ g) ∘ₗ A ∘ₗ (ρ g⁻¹))=LinearMap.trace ℂ V A:=fun g=>by
   change LinearMap.trace ℂ V (ρ g*(A*ρ g⁻¹))=_
   rw [LinearMap.trace_mul_comm,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  simp_rw [h1,sum_const,card_univ,nsmul_eq_mul]
  have hcG:(Fintype.card G:ℂ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [smul_eq_mul,← mul_assoc,inv_mul_cancel₀ hcG,one_mul]
 have h2:LinearMap.trace ℂ V (zT ρ ρ A)=c*(Module.finrank ℂ V:ℂ):=by
  rw [hc,map_smul,LinearMap.trace_id,smul_eq_mul]
 have hd:(Module.finrank ℂ V:ℂ)≠0 :=
  Nat.cast_ne_zero.mpr (Module.finrank_pos_iff.mpr h.1).ne'
 have h0:c=LinearMap.trace ℂ V A/(Module.finrank ℂ V:ℂ):=by
  rw [eq_div_iff hd,← h2,htr]
 rw [hc,h0]
lemma qiz {V₁ V₂:Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  {ρ₁:G →* Module.End ℂ V₁} {ρ₂:G →* Module.End ℂ V₂}
  (h1:qx ρ₁) (h2:qx ρ₂) (hne:¬ qj ρ₁ ρ₂)
  (ℓ₁:V₁ →ₗ[ℂ] ℂ) (ℓ₂:V₂ →ₗ[ℂ] ℂ) (u:V₁) (w:V₂) :
  ((Fintype.card G:ℂ))⁻¹*∑ g:G,ℓ₂ (ρ₂ g w)*ℓ₁ (ρ₁ g⁻¹ u)=0:=by
 let A:V₁ →ₗ[ℂ] V₂:=ℓ₁.smulRight w
 have h0:=qck h1 h2 hne A
 have h3:=congr_arg (fun f:V₁ →ₗ[ℂ] V₂=>ℓ₂ (f u)) h0
 simp only [zT,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,
  LinearMap.zero_apply,map_smul,map_sum,map_zero,smul_eq_mul] at h3
 rw [← h3]
 congr 1
 refine sum_congr rfl (fun g _=>?_)
 dsimp [A]
 rw [map_smul,map_smul,smul_eq_mul];ring
lemma qec {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ:G →* Module.End ℂ V} (h:qx ρ)
  (ℓ₁ ℓ₂:V →ₗ[ℂ] ℂ) (u w:V) :
  ((Fintype.card G:ℂ))⁻¹*∑ g:G,ℓ₂ (ρ g w)*ℓ₁ (ρ g⁻¹ u) =
   ℓ₁ w*ℓ₂ u/(Module.finrank ℂ V:ℂ):=by
 let A:Module.End ℂ V:=ℓ₁.smulRight w
 have h3:LinearMap.trace ℂ V A=ℓ₁ w:=by
  let b:=Module.finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace,Matrix.diag,LinearMap.toMatrix_apply,A,LinearMap.smulRight_apply,
   map_smul,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul]
  have h0:(∑ i,ℓ₁ (b i)*(b.repr w) i)=ℓ₁ (∑ i,(b.repr w i)•b i):=by
   rw [map_sum];refine sum_congr rfl (fun i _=>by rw [map_smul,smul_eq_mul];ring)
  rw [h0,Module.Basis.sum_repr]
 have h4:=qgu h A
 have h2:=congr_arg (fun f:Module.End ℂ V=>ℓ₂ (f u)) h4
 simp only [zT,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,
  LinearMap.id_apply,map_smul,map_sum,smul_eq_mul,h3] at h2
 have h1:((Fintype.card G:ℂ))⁻¹*∑ g:G,ℓ₂ (ρ g w)*ℓ₁ (ρ g⁻¹ u) =
   ((Fintype.card G:ℂ))⁻¹*∑ g:G,ℓ₂ (ρ g (A (ρ g⁻¹ u))):=by
  congr 1;refine sum_congr rfl (fun g _=>?_)
  dsimp [A];rw [map_smul,map_smul,smul_eq_mul];ring
 rw [h1,h2];ring
lemma qv {V₁ V₂:Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
  {ρ₁:G →* Module.End ℂ V₁} {ρ₂:G →* Module.End ℂ V₂}
  (h1:qx ρ₁) (h2:qx ρ₂) (hne:¬ qj ρ₁ ρ₂) :
  ql (q0 ρ₂) (q0 ρ₁)=0:=by
 let b₁:=Module.finBasis ℂ V₁
 let b₂:=Module.finBasis ℂ V₂
 unfold ql q0
 have htr:∀ g:G,LinearMap.trace ℂ V₂ (ρ₂ g)*LinearMap.trace ℂ V₁ (ρ₁ g⁻¹) =
   ∑ i,∑ j,b₂.coord i (ρ₂ g (b₂ i))*b₁.coord j (ρ₁ g⁻¹ (b₁ j)):=fun g=>by
  rw [LinearMap.trace_eq_matrix_trace ℂ b₂,LinearMap.trace_eq_matrix_trace ℂ b₁]
  simp only [Matrix.trace,Matrix.diag,LinearMap.toMatrix_apply,Module.Basis.coord_apply]
  rw [sum_mul];refine sum_congr rfl (fun i _=>mul_sum _ _ _)
 simp_rw [htr]
 rw [sum_comm]
 rw [sum_congr rfl (fun i _=>sum_comm)]
 rw [mul_sum]
 refine Finset.sum_eq_zero (fun i _=>?_)
 rw [mul_sum]
 refine Finset.sum_eq_zero (fun j _=>?_)
 exact qiz h1 h2 hne (b₁.coord j) (b₂.coord i) (b₁ j) (b₂ i)
lemma qr {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ:G →* Module.End ℂ V} (h:qx ρ) :
  ql (q0 ρ) (q0 ρ)=1:=by
 let b:=Module.finBasis ℂ V
 unfold ql q0
 have htr:∀ g:G,LinearMap.trace ℂ V (ρ g)*LinearMap.trace ℂ V (ρ g⁻¹) =
   ∑ i,∑ j,b.coord i (ρ g (b i))*b.coord j (ρ g⁻¹ (b j)):=fun g=>by
  rw [LinearMap.trace_eq_matrix_trace ℂ b,LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace,Matrix.diag,LinearMap.toMatrix_apply,Module.Basis.coord_apply]
  rw [sum_mul];refine sum_congr rfl (fun i _=>mul_sum _ _ _)
 simp_rw [htr]
 rw [sum_comm]
 rw [sum_congr rfl (fun i _=>sum_comm)]
 rw [mul_sum]
 have h1:∀ i,((Fintype.card G:ℂ))⁻¹*∑ j,∑ g:G,
   b.coord i (ρ g (b i))*b.coord j (ρ g⁻¹ (b j))=(1:ℂ)/(Module.finrank ℂ V:ℂ):=by
  intro i
  rw [mul_sum]
  have h0:∀ j,((Fintype.card G:ℂ))⁻¹*∑ g:G,
    b.coord i (ρ g (b i))*b.coord j (ρ g⁻¹ (b j)) =
    if j=i then (1:ℂ)/(Module.finrank ℂ V:ℂ) else 0:=fun j=>by
   rw [qec h (b.coord j) (b.coord i) (b j) (b i)]
   simp only [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
   by_cases hji:j=i
   ·subst hji;simp
   ·have hij:i≠j:=Ne.symm hji;simp [hji,hij]
  simp only [h0,Finset.sum_ite_eq',mem_univ,↓reduceIte]
 simp_rw [h1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 have hd:(Module.finrank ℂ V:ℂ)≠0 :=
  Nat.cast_ne_zero.mpr (Module.finrank_pos_iff.mpr h.1).ne'
 field_simp [hd]
lemma qM {V U:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  (ρ:G →* Module.End ℂ V) {τ:G →* Module.End ℂ U} (hτ:qx τ) :
  ∃ m:ℕ,ql (q0 ρ) (q0 τ)=(m:ℂ) ∧
   (0< m↔∃ (W:Submodule ℂ V) (hW:qW ρ W),qj (q6 ρ W hW) τ):=by
 obtain ⟨k,W,hW,hW_irr,hW_ch,_⟩:=qT ρ
 have h4:ql (q0 ρ) (q0 τ) =
   ∑ i:Fin k,ql (q0 (q6 ρ (W i) (hW i))) (q0 τ):=by
  unfold ql
  simp_rw [hW_ch,sum_mul]
  rw [sum_comm,mul_sum]
 have h3:∀ i:Fin k,ql (q0 (q6 ρ (W i) (hW i))) (q0 τ) =
   if qj (q6 ρ (W i) (hW i)) τ then 1 else 0:=fun i=>by
  split_ifs with heq
  ·rw [qq heq,qr hτ]
  ·exact qv hτ (hW_irr i) (fun h=>heq (qk h))
 rw [h4]
 simp_rw [h3]
 let S:=Finset.univ.filter (fun i:Fin k=>qj (q6 ρ (W i) (hW i)) τ)
 refine ⟨S.card,?_,?_⟩
 ·rw [Finset.sum_boole]
 ·constructor
  ·intro hpos
   obtain ⟨i,hi⟩:=card_pos.mp hpos
   exact ⟨W i,hW i,(mem_filter.mp hi).2⟩
  ·rintro ⟨Z,hZ,hZeq⟩
   by_contra h0
   have hS0:S.card=0:=by omega
   have h2:ql (q0 ρ) (q0 τ)=0:=by
    rw [h4];simp_rw [h3];rw [Finset.sum_boole];change (S.card:ℂ)=0;simp [hS0]
   obtain ⟨Z',hZ',hC⟩:=qjy ρ Z hZ
   have hch:q0 ρ=fun g=>q0 (q6 ρ Z hZ) g+q0 (q6 ρ Z' hZ') g :=
    funext (zj ρ hZ hZ' hC)
   rw [hch,vm,qq hZeq,qr hτ] at h2
   obtain ⟨k',W',hW',hW'_irr,hW'_ch,_⟩:=qT (q6 ρ Z' hZ')
   have h4':ql (q0 (q6 ρ Z' hZ')) (q0 τ) =
     ∑ i:Fin k',if qj (q6 (q6 ρ Z' hZ') (W' i) (hW' i)) τ then (1:ℂ) else 0:=by
    unfold ql
    simp_rw [hW'_ch,sum_mul]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl (fun i _=>?_)
    change ql (q0 (q6 (q6 ρ Z' hZ') (W' i) (hW' i))) (q0 τ)=_
    split_ifs with heq
    ·rw [qq heq,qr hτ]
    ·exact qv hτ (hW'_irr i) (fun h=>heq (qk h))
   rw [h4',Finset.sum_boole] at h2
   have hre:=congr_arg Complex.re h2
   simp at hre
   linarith [Nat.cast_nonneg (α:=ℝ) (Finset.filter (fun i:Fin k'=>qj (q6 (q6 ρ Z' hZ') (W' i) (hW' i)) τ) Finset.univ).card]
lemma ze {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:G →* Module.End ℂ V) (h1:ql (q0 ρ) (q0 ρ)=1) :
  qx ρ:=by
 obtain ⟨k,W,hW,hW_irr,hW_ch,hW_dim⟩:=qT ρ
 have h4:k≠0:=by
  intro hk0;subst hk0
  have h0:q0 ρ=0:=funext (fun g=>by simp [hW_ch g])
  rw [h0] at h1;simp [ql] at h1
 have h5:k=1:=by
  by_contra hk1
  have hk2:2≤ k:=by omega
  have h7:ql (q0 ρ) (q0 ρ) =
    ∑ i:Fin k,∑ j:Fin k,ql (q0 (q6 ρ (W i) (hW i))) (q0 (q6 ρ (W j) (hW j))):=by
   unfold ql
   have h8:∀ g:G,q0 ρ g*q0 ρ g⁻¹ =
     ∑ i:Fin k,∑ j:Fin k,q0 (q6 ρ (W i) (hW i)) g*q0 (q6 ρ (W j) (hW j)) g⁻¹:=fun g=>by
    rw [hW_ch g,hW_ch g⁻¹,sum_mul]
    exact sum_congr rfl (fun i _=>mul_sum _ _ _)
   simp_rw [h8]
   rw [sum_comm]
   rw [sum_congr rfl (fun i _=>sum_comm)]
   rw [mul_sum];refine sum_congr rfl (fun i _=>mul_sum _ _ _)
  have h6:∀ i j:Fin k,(ql (q0 (q6 ρ (W i) (hW i))) (q0 (q6 ρ (W j) (hW j)))).re ≥
    if i=j then 1 else 0:=fun i j=>by
   by_cases heq:qj (q6 ρ (W i) (hW i)) (q6 ρ (W j) (hW j))
   ·rw [qq heq,qr (hW_irr j)]
    split_ifs <;> simp
   ·rw [qv (hW_irr j) (hW_irr i) (fun h=>heq (qk h))]
    have hne:i≠j:=fun h=>by subst h;exact heq (qdp _)
    simp [hne]
  have h10:(ql (q0 ρ) (q0 ρ)).re=1:=by rw [h1];simp
  rw [h7,Complex.re_sum] at h10
  have hge:(k:ℝ)≤ ∑ i:Fin k,(∑ j:Fin k,
    ql (q0 (q6 ρ (W i) (hW i))) (q0 (q6 ρ (W j) (hW j)))).re:=by
   have h1':(k:ℝ)=∑ i:Fin k,∑ j:Fin k,if i=j then (1:ℝ) else 0:=by
    simp [Finset.sum_ite_eq]
   rw [h1']
   refine sum_le_sum (fun i _=>?_)
   rw [Complex.re_sum]
   exact sum_le_sum (fun j _=>h6 i j)
  have h9:(2:ℝ)≤ (k:ℝ):=by exact_mod_cast hk2
  linarith
 subst h5
 have h2:Module.finrank ℂ (W 0)=Module.finrank ℂ V:=by
  rw [hW_dim,Fin.sum_univ_one]
 have h3:W 0=⊤ :=
  Submodule.eq_top_of_finrank_eq h2
 have he:qj (q6 ρ (W 0) (hW 0)) ρ:=by
  refine ⟨{
      toFun:=fun x=>x.1
      invFun:=fun v=>⟨v,by rw [h3];trivial⟩
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl },fun g x=>rfl⟩
 obtain ⟨e,he'⟩:=he
 haveI:Nontrivial (W 0):=(hW_irr 0).1
 refine ⟨⟨⟨e 0,e (Classical.choose (exists_ne (0:W 0))),fun h =>
  Classical.choose_spec (exists_ne (0:W 0)) (e.injective h.symm)⟩⟩,?_⟩
 intro Z hZ
 let Z':Submodule ℂ (W 0):=Z.comap e.toLinearMap
 have hZ':qW (q6 ρ (W 0) (hW 0)) Z':=fun g x hx=>by
  change e _∈Z;rw [he' g x];exact hZ g _ hx
 rcases (hW_irr 0).2 Z' hZ' with hbot | htop
 ·left;rw [Submodule.eq_bot_iff];intro v hv
  have:e.symm v∈Z':=by change e (e.symm v)∈Z;simpa using hv
  rw [hbot] at this;exact (e.symm.map_eq_zero_iff).mp this
 ·right;rw [Submodule.eq_top_iff'];intro v
  have:e.symm v∈Z':=by rw [htop];trivial
  change e (e.symm v)∈Z at this;simpa using this
def vk:G →* Module.End ℂ (G→ ℂ) where
 toFun g :=
  {
   toFun:=fun f x=>f (g⁻¹*x)
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl }
 map_one':=by ext f x;simp
 map_mul' g h:=by ext f x;simp [mul_assoc]
lemma qja (g:G) :
  q0 (vk (G:=G)) g=if g=1 then (Fintype.card G:ℂ) else 0:=by
 let b:=Pi.basisFun ℂ G
 unfold q0
 rw [LinearMap.trace_eq_matrix_trace ℂ b]
 simp only [Matrix.trace,Matrix.diag]
 have h0:∀ x:G,(LinearMap.toMatrix b b (vk g)) x x=if g=1 then 1 else 0:=fun x=>by
  rw [LinearMap.toMatrix_apply]
  change (Pi.single x (1:ℂ):G→ ℂ) (g⁻¹*x)=_
  rw [Pi.single_apply]
  have h1:g⁻¹*x=x↔g=1:=by
   constructor
   ·intro h;have:=mul_right_cancel (h.trans (one_mul x).symm);exact inv_eq_one.mp this
   ·intro h;subst h;simp
  simp [h1]
 simp_rw [h0]
 split_ifs with hg
 ·simp
 ·simp
lemma qbn {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:G →* Module.End ℂ V) :
  ql (q0 (vk (G:=G))) (q0 ρ)=(Module.finrank ℂ V:ℂ):=by
 unfold ql
 simp only [qja,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,↓reduceIte,
  inv_one,qdv]
 have hcG:(Fintype.card G:ℂ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
 field_simp [hcG]
lemma zC {r:ℕ}
  {Vs:Fin r→ Type} [∀ i,AddCommGroup (Vs i)] [∀ i,Module ℂ (Vs i)]
  [∀ i,FiniteDimensional ℂ (Vs i)]
  (ρs:∀ i:Fin r,G →* Module.End ℂ (Vs i))
  (h12:∀ i,qx (ρs i))
  (hpw:∀ i j,i≠j→ ¬ qj (ρs i) (ρs j))
  (h11:(∑ i:Fin r,(Module.finrank ℂ (Vs i))^2)=Fintype.card G)
  {U:Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  (τ:G →* Module.End ℂ U) (hτ:qx τ) :
  ∃ i:Fin r,qj τ (ρs i):=by
 by_contra hnone
 push Not at hnone
 obtain ⟨k,W,hW,hW_irr,hW_ch,hW_dim⟩:=qT (vk (G:=G))
 have h0:Module.finrank ℂ (G→ ℂ)=Fintype.card G:=by simp
 let S:Fin r→ Finset (Fin k):=fun i =>
  Finset.univ.filter (fun j:Fin k=>qj (q6 vk (W j) (hW j)) (ρs i))
 let Sτ:Finset (Fin k) :=
  Finset.univ.filter (fun j:Fin k=>qj (q6 vk (W j) (hW j)) τ)
 have h6:∀ i:Fin r,(S i).card=Module.finrank ℂ (Vs i):=by
  intro i
  have h1:=qbn (ρs i)
  have h2:ql (q0 (vk (G:=G))) (q0 (ρs i))=((S i).card:ℂ):=by
   unfold ql
   simp_rw [hW_ch,sum_mul]
   rw [sum_comm,mul_sum]
   have h10:∀ j:Fin k,((Fintype.card G:ℂ))⁻¹*∑ g:G,
     q0 (q6 vk (W j) (hW j)) g*q0 (ρs i) g⁻¹ =
     if qj (q6 vk (W j) (hW j)) (ρs i) then (1:ℂ) else 0:=fun j=>by
    change ql (q0 (q6 vk (W j) (hW j))) (q0 (ρs i))=_
    split_ifs with heq
    ·rw [qq heq,qr (h12 i)]
    ·exact qv (h12 i) (hW_irr j) (fun h=>heq (qk h))
   simp_rw [h10,Finset.sum_boole];rfl
  have h3:((S i).card:ℂ)=(Module.finrank ℂ (Vs i):ℂ):=h2.symm.trans h1
  exact Nat.cast_injective h3
 have hSτ_card:Sτ.card=Module.finrank ℂ U:=by
  have h1:=qbn τ
  have h2:ql (q0 (vk (G:=G))) (q0 τ)=(Sτ.card:ℂ):=by
   unfold ql
   simp_rw [hW_ch,sum_mul]
   rw [sum_comm,mul_sum]
   have h10:∀ j:Fin k,((Fintype.card G:ℂ))⁻¹*∑ g:G,
     q0 (q6 vk (W j) (hW j)) g*q0 τ g⁻¹ =
     if qj (q6 vk (W j) (hW j)) τ then (1:ℂ) else 0:=fun j=>by
    change ql (q0 (q6 vk (W j) (hW j))) (q0 τ)=_
    split_ifs with heq
    ·rw [qq heq,qr hτ]
    ·exact qv hτ (hW_irr j) (fun h=>heq (qk h))
   simp_rw [h10,Finset.sum_boole];rfl
  exact Nat.cast_injective (h2.symm.trans h1)
 have h5:Set.PairwiseDisjoint (Finset.univ:Finset (Fin r)) S:=by
  intro i _ i' _ hne
  change Disjoint (S i) (S i')
  rw [Finset.disjoint_left]
  intro j hj hj'
  exact hpw i i' hne (qR (qk (mem_filter.mp hj).2)
   (mem_filter.mp hj').2)
 have hdisj_τ:Disjoint (Finset.univ.biUnion S) Sτ:=by
  rw [Finset.disjoint_left]
  intro j hj hjτ
  rw [Finset.mem_biUnion] at hj
  obtain ⟨i,_,hji⟩:=hj
  exact hnone i (qR (qk (mem_filter.mp hjτ).2)
   (mem_filter.mp hji).2)
 have h7:(∑ j∈Finset.univ.biUnion S∪Sτ,Module.finrank ℂ (W j)) ≤
   ∑ j:Fin k,Module.finrank ℂ (W j) :=
  Finset.sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)
 rw [Finset.sum_union hdisj_τ,Finset.sum_biUnion h5] at h7
 have h4:∀ i:Fin r,(∑ j∈S i,Module.finrank ℂ (W j))=(Module.finrank ℂ (Vs i))^2:=by
  intro i
  have h8:∀ j∈S i,Module.finrank ℂ (W j)=Module.finrank ℂ (Vs i):=fun j hj=>by
   obtain ⟨e,_⟩:=(mem_filter.mp hj).2
   exact e.finrank_eq
  rw [sum_congr rfl h8,sum_const,smul_eq_mul,h6 i,sq]
 have hSτ_sum:(∑ j∈Sτ,Module.finrank ℂ (W j))=(Module.finrank ℂ U)^2:=by
  have h8:∀ j∈Sτ,Module.finrank ℂ (W j)=Module.finrank ℂ U:=fun j hj=>by
   obtain ⟨e,_⟩:=(mem_filter.mp hj).2
   exact e.finrank_eq
  rw [sum_congr rfl h8,sum_const,smul_eq_mul,hSτ_card,sq]
 simp_rw [h4] at h7
 rw [hSτ_sum,h11,← hW_dim,h0] at h7
 have h9:0< Module.finrank ℂ U:=Module.finrank_pos_iff.mpr hτ.1
 nlinarith
lemma qfd (E:Submodule ℂ (G→ ℂ))
  (h3:∀ g:G,∀ f∈E,(fun x=>f (x*g))∈E)
  (W:Submodule ℂ (G→ ℂ)) (h10:W≤ E) (h9:qW (vk (G:=G)) W)
  (h7:qx (q6 (vk (G:=G)) W h9)) :
  (Module.finrank ℂ W)^2≤ Module.finrank ℂ E:=by
 let d:=Module.finrank ℂ W
 let b:Module.Basis (Fin d) ℂ W:=Module.finBasis ℂ W
 let ev:G→ (W →ₗ[ℂ] ℂ):=fun h =>
  {
   toFun:=fun f=>f.1 h
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl }
 have h4:Submodule.span ℂ (Set.range ev)=⊤:=by
  by_contra hne
  let S:=Submodule.span ℂ (Set.range ev)
  have hlt:Module.finrank ℂ S< Module.finrank ℂ (W →ₗ[ℂ] ℂ):=by
   rw [← finrank_top ℂ (W →ₗ[ℂ] ℂ)]
   exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  let Φ:W →ₗ[ℂ] (S →ₗ[ℂ] ℂ) :=
   {
    toFun:=fun f =>
     {
      toFun:=fun ℓ=>ℓ.1 f
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
    map_add':=fun f₁ f₂=>by ext ℓ;exact map_add ℓ.1 f₁ f₂
    map_smul':=fun c f=>by ext ℓ;exact map_smul ℓ.1 c f }
  have h2:Module.finrank ℂ (S →ₗ[ℂ] ℂ)< Module.finrank ℂ W:=by
   rw [Module.finrank_linearMap,Module.finrank_self,mul_one]
   rw [Module.finrank_linearMap,Module.finrank_self,mul_one] at hlt
   exact hlt
  have h5:LinearMap.ker Φ≠⊥:=by
   intro hbot
   have hle:=LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
   omega
  obtain ⟨f,hfK,hf0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h5
  apply hf0
  ext h
  have h17:ev h∈S:=Submodule.subset_span ⟨h,rfl⟩
  have h0:=congr_arg (fun ψ:S →ₗ[ℂ] ℂ=>ψ ⟨ev h,h17⟩) (LinearMap.mem_ker.mp hfK)
  exact h0
 have h6:∀ i:Fin d,∃ c:G→ ℂ,∀ f:W,b.coord i f=∑ h:G,c h*f.1 h:=by
  intro i
  have h17:b.coord i∈Submodule.span ℂ (Set.range ev):=by rw [h4];trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at h17
  obtain ⟨c,hc⟩:=h17
  refine ⟨fun h=>c h,fun f=>?_⟩
  rw [← hc,LinearMap.sum_apply]
  refine sum_congr rfl (fun h _=>rfl)
 let M:Fin d × Fin d→ (G→ ℂ):=fun p g=>b.coord p.1 (q6 vk W h9 g⁻¹ (b p.2))
 have h8:∀ p:Fin d × Fin d,M p∈E:=by
  rintro ⟨i,j⟩
  obtain ⟨c,hc⟩:=h6 i
  have h16:M (i,j)=∑ h:G,c h•(fun g=>(b j).1 (g*h)):=by
   ext g
   simp only [M,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   rw [hc]
   refine sum_congr rfl (fun h _=>?_)
   change c h*(b j).1 (g⁻¹⁻¹*h)=c h*(b j).1 (g*h)
   rw [inv_inv]
  rw [h16]
  exact E.sum_mem (fun h _=>E.smul_mem (c h) (h3 h (b j).1 (h10 (b j).2)))
 have h15:LinearIndependent ℂ (fun p:Fin d × Fin d=>(⟨M p,h8 p⟩:E)):=by
  rw [Fintype.linearIndependent_iff]
  intro α hα p₀
  rcases p₀ with ⟨i₀,j₀⟩
  have h12:(∑ p:Fin d × Fin d,α p•M p)=0:=by
   have h1:=congr_arg Subtype.val hα
   simpa using h1
  have h11:((Fintype.card G:ℂ))⁻¹*∑ g:G,
    (∑ p:Fin d × Fin d,α p*M p g)*M (j₀,i₀) g⁻¹=0:=by
   have hpt:∀ g:G,(∑ p:Fin d × Fin d,α p*M p g)=0:=fun g=>by
    have:=congr_fun h12 g
    simpa [Finset.sum_apply] using this
   simp [hpt]
  simp_rw [sum_mul] at h11
  rw [sum_comm,mul_sum] at h11
  have h14:∀ p:Fin d × Fin d,
    ((Fintype.card G:ℂ))⁻¹*∑ g:G,α p*M p g*M (j₀,i₀) g⁻¹ =
     if p=(i₀,j₀) then α (i₀,j₀)/(d:ℂ) else 0:=by
   rintro ⟨i,j⟩
   have h13:((Fintype.card G:ℂ))⁻¹*∑ g:G,α (i,j)*M (i,j) g*M (j₀,i₀) g⁻¹ =
     α (i,j)*(((Fintype.card G:ℂ))⁻¹*∑ g:G,
      b.coord j₀ (q6 vk W h9 g (b i₀)) *
      b.coord i (q6 vk W h9 g⁻¹ (b j))):=by
    rw [mul_sum,mul_sum,mul_sum]
    refine sum_congr rfl (fun g _=>?_)
    dsimp [M];rw [inv_inv];ring
   rw [h13,qec h7 (b.coord i) (b.coord j₀) (b j) (b i₀)]
   simp only [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,Prod.mk.injEq]
   by_cases hi:i=i₀ <;> by_cases hj:j=j₀
   ·subst hi hj;simp [d,div_eq_mul_inv]
   ·subst hi;simp [hj,Ne.symm hj]
   ·subst hj;simp [hi,Ne.symm hi]
   ·simp [hi,hj,Ne.symm hi,Ne.symm hj]
  simp only [h14,Finset.sum_ite_eq',mem_univ,↓reduceIte] at h11
  have hd:(d:ℂ)≠0:=Nat.cast_ne_zero.mpr (Module.finrank_pos_iff.mpr h7.1).ne'
  exact (div_eq_zero_iff.mp h11).resolve_right hd
 have hle:=h15.fintype_card_le_finrank
 simp only [Fintype.card_prod,Fintype.card_fin,← sq] at hle
 exact hle
end GRepBasics
section FourierIdempotents
lemma qbo {r:ℕ} (hr:0< r) {a:ℤ} (h7:¬ (r:ℤ) ∣ a) :
  (∑ k:Fin r,(Complex.exp (2*Real.pi*Complex.I/(r:ℂ))^a)^k.val)=0:=by
 let ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I/(r:ℂ))
 let w:ℂ:=ζ^a
 have hwr:w^r=1:=by
  dsimp [w,ζ]
  rw [← zpow_natCast,← zpow_mul,← Complex.exp_int_mul]
  have hr0:(r:ℂ)≠0:=Nat.cast_ne_zero.mpr hr.ne'
  have heq:((a*(r:ℤ):ℤ):ℂ)*(2*Real.pi*Complex.I/(r:ℂ)) =
    (a:ℂ)*(2*Real.pi*Complex.I):=by
   push_cast;field_simp [hr0]
  rw [heq,Complex.exp_int_mul_two_pi_mul_I]
 have h0:w≠1:=by
  intro h1
  dsimp [w,ζ] at h1
  rw [← Complex.exp_int_mul,Complex.exp_eq_one_iff] at h1
  obtain ⟨m,hm⟩:=h1
  have hpi:(2*(Real.pi:ℂ)*Complex.I)≠0:=by
   refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
   exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr0:(r:ℂ)≠0:=Nat.cast_ne_zero.mpr hr.ne'
  have h2:((a:ℂ)/(r:ℂ))*(2*Real.pi*Complex.I) =
    (m:ℂ)*(2*Real.pi*Complex.I):=by
   rw [← hm];ring
  have h3:(a:ℂ)/(r:ℂ)=(m:ℂ):=mul_right_cancel₀ hpi h2
  have h4:(a:ℂ)=(m:ℂ)*(r:ℂ):=(div_eq_iff hr0).mp h3
  have h5:a=m*(r:ℤ):=by
   have hre:=congr_arg Complex.re h4
   simp only [Complex.intCast_re,Complex.mul_re,Complex.intCast_im,mul_zero,sub_zero,
    Complex.natCast_re,Complex.natCast_im] at hre
   exact_mod_cast hre
  exact h7 ⟨m,by rw [h5,mul_comm]⟩
 have h6:(w - 1)*∑ k:Fin r,w^k.val=w^r - 1:=by
  rw [Fin.sum_univ_eq_sum_range (fun k=>w^k) r]
  simpa [mul_comm] using geom_sum_mul w r
 rw [hwr,sub_self] at h6
 exact (mul_eq_zero.mp h6).resolve_left (sub_ne_zero.mpr h0)
lemma qfe {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (A:Module.End ℂ V) {r:ℕ} (hr:0< r) (hAr:A^r=1) :
  LinearMap.trace ℂ V (A^(r - 1))=star (LinearMap.trace ℂ V A):=by
 let ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I/(r:ℂ))
 have hζr:ζ^r=1:=by
  dsimp [ζ];rw [← Complex.exp_nat_mul]
  have hr0:(r:ℂ)≠0:=Nat.cast_ne_zero.mpr hr.ne'
  rw [show (r:ℂ)*(2*Real.pi*Complex.I/(r:ℂ))=2*Real.pi*Complex.I by field_simp [hr0]]
  exact Complex.exp_two_pi_mul_I
 have hζ_ne:ζ≠0:=Complex.exp_ne_zero _
 have hstar_ζ:star ζ=ζ⁻¹:=by
  dsimp [ζ]
  rw [← Complex.exp_conj,← Complex.exp_neg]
  congr 1
  simp only [map_div₀,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_natCast]
  ring
 let P:Fin r→ Module.End ℂ V:=fun k =>
  ((r:ℂ))⁻¹•∑ j:Fin r,(ζ⁻¹)^(k.val*j.val)•A^j.val
 have h0:∀ k:Fin r,P k*P k=P k:=by
  intro k
  dsimp [P]
  rw [smul_mul_smul_comm,sum_mul]
  have h4:∀ j₁:Fin r,
    ((ζ⁻¹)^(k.val*j₁.val)•A^j₁.val)*(∑ j₂:Fin r,(ζ⁻¹)^(k.val*j₂.val)•A^j₂.val) =
    ∑ t:Fin r,(ζ⁻¹)^(k.val*t.val)•A^t.val:=by
   intro j₁
   rw [mul_sum]
   let e:Fin r≃Fin r :=
    {
     toFun:=fun j₂=>⟨(j₁.val+j₂.val) % r,Nat.mod_lt _ hr⟩
     invFun:=fun t=>⟨(t.val+r - j₁.val) % r,Nat.mod_lt _ hr⟩
     left_inv:=fun j₂=>Fin.ext (by
      dsimp only
      have h1:(j₁.val+j₂.val) % r+r - j₁.val=(j₁.val+j₂.val) % r+(r - j₁.val):=by omega
      rw [h1,Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
      have h2:j₁.val+j₂.val+(r - j₁.val)=j₂.val+r:=by omega
      rw [h2,Nat.add_mod_right,Nat.mod_eq_of_lt j₂.isLt])
     right_inv:=fun t=>Fin.ext (by
      dsimp only
      rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
      have h2:j₁.val+(t.val+r - j₁.val)=t.val+r:=by omega
      rw [h2,Nat.add_mod_right,Nat.mod_eq_of_lt t.isLt]) }
   rw [← Equiv.sum_comp e.symm]
   refine sum_congr rfl (fun t _=>?_)
   have h8:(j₁.val+(e.symm t).val) % r=t.val:=congr_arg Fin.val (e.apply_symm_apply t)
   have h9:j₁.val+(e.symm t).val=r*((j₁.val+(e.symm t).val)/r)+t.val:=by
    rw [← h8];exact (Nat.div_add_mod _ _).symm
   rw [smul_mul_smul_comm,← pow_add,← pow_add,← mul_add,h9]
   have hAp:A^(r*((j₁.val+(e.symm t).val)/r)+t.val)=A^t.val:=by
    rw [pow_add,pow_mul,hAr,one_pow,one_mul]
   have hζp:(ζ⁻¹)^(k.val*(r*((j₁.val+(e.symm t).val)/r)+t.val)) =
     (ζ⁻¹)^(k.val*t.val):=by
    rw [mul_add,pow_add,show k.val*(r*((j₁.val+(e.symm t).val)/r)) =
      r*(k.val*((j₁.val+(e.symm t).val)/r)) by ring,pow_mul,inv_pow,hζr,inv_one,
     one_pow,one_mul]
   rw [hAp,hζp]
  simp_rw [h4,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,
   smul_smul]
  have hr0:(r:ℂ)≠0:=Nat.cast_ne_zero.mpr hr.ne'
  congr 1;field_simp [hr0]
 have h3:∀ s:Fin r,(∑ k:Fin r,(ζ^(k.val*s.val))•P k)=A^s.val:=by
  intro s
  dsimp [P]
  simp_rw [smul_smul,Finset.smul_sum]
  rw [sum_comm]
  have h4:∀ j:Fin r,
    (∑ k:Fin r,(ζ^(k.val*s.val)*((r:ℂ))⁻¹)•((ζ⁻¹)^(k.val*j.val)•A^j.val)) =
    if j=s then A^s.val else 0:=by
   intro j
   simp_rw [smul_smul,← Finset.sum_smul]
   have h5:(∑ k:Fin r,ζ^(k.val*s.val)*((r:ℂ))⁻¹*(ζ⁻¹)^(k.val*j.val)) =
     ((r:ℂ))⁻¹*∑ k:Fin r,(ζ^((s.val:ℤ) - (j.val:ℤ)))^k.val:=by
    rw [mul_sum]
    refine sum_congr rfl (fun k _=>?_)
    rw [← zpow_natCast (ζ^((s.val:ℤ) - (j.val:ℤ))),← zpow_mul,sub_mul,zpow_sub₀ hζ_ne,
     inv_pow]
    have h1:(s.val:ℤ)*(k.val:ℤ)=((k.val*s.val:ℕ):ℤ):=by push_cast;ring
    have h2:(j.val:ℤ)*(k.val:ℤ)=((k.val*j.val:ℕ):ℤ):=by push_cast;ring
    rw [h1,h2,zpow_natCast,zpow_natCast];ring
   rw [h5]
   split_ifs with hjs
   ·subst hjs
    simp only [sub_self,zpow_zero,one_pow,sum_const,card_univ,
     Fintype.card_fin,nsmul_eq_mul,mul_one]
    have hr0:(r:ℂ)≠0:=Nat.cast_ne_zero.mpr hr.ne'
    rw [inv_mul_cancel₀ hr0,one_smul]
   ·have h6:¬ (r:ℤ) ∣ ((s.val:ℤ) - (j.val:ℤ)):=by
     rintro ⟨q,hq⟩
     have hne:(s.val:ℤ)≠(j.val:ℤ):=fun h=>hjs (Fin.ext (by omega)).symm
     have hs:=s.isLt;have hj:=j.isLt
     have hq0:q=0:=by nlinarith
     rw [hq0,mul_zero] at hq
     omega
    rw [qbo hr h6,mul_zero,zero_smul]
  simp only [h4,Finset.sum_ite_eq',mem_univ,↓reduceIte]
 by_cases hr1:r=1
 ·subst hr1
  simp only [Nat.sub_self,pow_zero]
  rw [pow_one] at hAr
  rw [hAr,LinearMap.trace_one,star_natCast]
 ·have hA1:A=∑ k:Fin r,(ζ^k.val)•P k:=by
   have h:=h3 ⟨1,by omega⟩
   simpa using h.symm
  have h7:A^(r - 1)=∑ k:Fin r,((ζ⁻¹)^k.val)•P k:=by
   have h:=h3 ⟨r - 1,by omega⟩
   rw [← h]
   refine sum_congr rfl (fun k _=>?_)
   congr 1
   have h1:ζ^(k.val*(r - 1))*ζ^k.val=1:=by
    rw [← pow_add,show k.val*(r - 1)+k.val=r*k.val by
     have:1≤ r:=hr;zify [this];ring,pow_mul,hζr,one_pow]
   rw [inv_pow]
   exact eq_inv_of_mul_eq_one_left h1
  rw [h7,hA1,map_sum,map_sum,star_sum]
  refine sum_congr rfl (fun k _=>?_)
  rw [LinearMap.map_smul (LinearMap.trace ℂ V) ((ζ⁻¹)^k.val) (P k),
   LinearMap.map_smul (LinearMap.trace ℂ V) (ζ^k.val) (P k),
   smul_eq_mul,smul_eq_mul,qfc (P k) (h0 k),
   star_mul',star_natCast,star_pow,hstar_ζ,mul_comm]
lemma qdl {G:Type*} [Group G] [Fintype G]
  {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:G →* Module.End ℂ V) (g:G) :
  q0 ρ g⁻¹=star (q0 ρ g):=by
 let r:=orderOf g
 have hr:0< r:=orderOf_pos g
 have hgr:g^r=1:=pow_orderOf_eq_one g
 have h0:g⁻¹=g^(r - 1):=by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ',Nat.sub_add_cancel hr,hgr]
 unfold q0
 rw [h0,map_pow]
 exact qfe (ρ g) hr (by rw [← map_pow,hgr,map_one])
lemma qff {m:ℕ}
  {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:Equiv.Perm (Fin m) →* Module.End ℂ V) (g:Equiv.Perm (Fin m)) :
  (q0 ρ g).im=0:=by
 have h0:IsConj g g⁻¹ :=
  Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv g).symm
 rw [isConj_iff] at h0
 obtain ⟨c,hc⟩:=h0
 have heq:q0 ρ g⁻¹=q0 ρ g:=by rw [← hc,wx]
 rw [qdl] at heq
 have him:=congr_arg Complex.im heq
 simp only [Complex.star_def,Complex.conj_im] at him
 linarith
lemma qfr {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:Equiv.Perm (Fin 7) →* Module.End ℂ V) (hρ:qx ρ) :
  Module.finrank ℂ V≠10∧Module.finrank ℂ V≠11:=by
 let g₇:Equiv.Perm (Fin 7) :=
  {
   toFun:=fun x=>⟨(x.val+1) % 7,Nat.mod_lt _ (by omega)⟩
   invFun:=fun x=>⟨(x.val+6) % 7,Nat.mod_lt _ (by omega)⟩
   left_inv:=fun x=>Fin.ext (by have:=x.isLt;dsimp;omega)
   right_inv:=fun x=>Fin.ext (by have:=x.isLt;dsimp;omega) }
 have h26:∀ k:ℕ,∀ x:Fin 7,((g₇^k) x).val=(x.val+k) % 7:=by
  intro k
  induction k with
  | zero=>intro x;simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
   intro x
   rw [pow_succ',Equiv.Perm.coe_mul,Function.comp_apply]
   change (((g₇^k) x).val+1) % 7=_
   rw [ih x];omega
 have hg7:g₇^7=1:=by
  ext x;rw [h26 7 x];simp [Nat.mod_eq_of_lt x.isLt]
 have h7:∀ j:Fin 7,j.val≠0→ (g₇^j.val).cycleType={7}:=by
  intro j hj
  have his:(g₇^j.val).IsCycle:=by
   refine ⟨0,?_,?_⟩
   ·intro h;have:=congr_arg Fin.val h;rw [h26] at this;have:=j.isLt;simp at this;omega
   ·intro y _
    let inv7:ℕ→ ℕ:=fun a=>match a with
     | 1=>1 | 2=>4 | 3=>5 | 4=>2 | 5=>3 | 6=>6 | _=>0
    have h27:∀ a:Fin 7,a.val≠0→ (inv7 a.val*a.val) % 7=1:=by decide
    let t:ℕ:=y.val*inv7 j.val
    have ht:(t*j.val) % 7=y.val:=by
     dsimp [t]
     rw [mul_assoc,Nat.mul_mod,h27 j hj,mul_one,Nat.mod_mod,Nat.mod_eq_of_lt y.isLt]
    refine ⟨(t:ℤ),?_⟩
    rw [zpow_natCast,← pow_mul]
    ext;rw [h26];simp only [Fin.val_zero,zero_add];rw [mul_comm,ht]
  rw [his.cycleType]
  have h22:(g₇^j.val).support=Finset.univ:=by
   ext x;simp only [Equiv.Perm.mem_support,mem_univ,iff_true]
   intro h;have:=congr_arg Fin.val h;rw [h26] at this;have:=j.isLt;have:=x.isLt;omega
  rw [h22,card_univ,Fintype.card_fin]
 have h4:∀ j:Fin 7,j.val≠0→ q0 ρ (g₇^j.val)=q0 ρ g₇:=by
  intro j hj
  have h1:=h7 ⟨1,by omega⟩ (by simp)
  rw [pow_one] at h1
  have h25:IsConj g₇ (g₇^j.val) :=
   Equiv.Perm.isConj_iff_cycleType_eq.mpr (by rw [h1,h7 j hj])
  rw [isConj_iff] at h25;obtain ⟨c,hc⟩:=h25
  rw [← hc,wx]
 let ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I/7)
 have hζ7:ζ^7=1:=by
  dsimp [ζ];rw [← Complex.exp_nat_mul]
  push_cast
  rw [show (7:ℂ)*(2*Real.pi*Complex.I/7)=2*Real.pi*Complex.I by ring]
  exact Complex.exp_two_pi_mul_I
 let A:Module.End ℂ V:=ρ g₇
 have hA7:A^7=1:=by rw [← map_pow,hg7,map_one]
 let P0:Module.End ℂ V:=((7:ℂ))⁻¹•∑ j:Fin 7,A^j.val
 let P1:Module.End ℂ V:=((7:ℂ))⁻¹•∑ j:Fin 7,(ζ⁻¹)^j.val•A^j.val
 have h15:P0*P0=P0:=by
  dsimp [P0];rw [smul_mul_smul_comm,sum_mul]
  have h18:∀ j₁:Fin 7,A^j₁.val*∑ j₂:Fin 7,A^j₂.val=∑ t:Fin 7,A^t.val:=by
   intro j₁;rw [mul_sum]
   let e:Fin 7≃Fin 7 :=
    {
     toFun:=fun j₂=>⟨(j₁.val+j₂.val) % 7,Nat.mod_lt _ (by omega)⟩
     invFun:=fun t=>⟨(t.val+7 - j₁.val) % 7,Nat.mod_lt _ (by omega)⟩
     left_inv:=fun j₂=>Fin.ext (by have:=j₁.isLt;have:=j₂.isLt;dsimp;omega)
     right_inv:=fun t=>Fin.ext (by have:=j₁.isLt;have:=t.isLt;dsimp;omega) }
   rw [← Equiv.sum_comp e.symm]
   refine sum_congr rfl (fun t _=>?_)
   rw [← pow_add]
   have h29:(j₁.val+(e.symm t).val) % 7=t.val:=congr_arg Fin.val (e.apply_symm_apply t)
   have h31:j₁.val+(e.symm t).val=7*((j₁.val+(e.symm t).val)/7)+t.val:=by
    rw [← h29];exact (Nat.div_add_mod _ _).symm
   rw [h31,pow_add,pow_mul,hA7,one_pow,one_mul]
  simp_rw [h18,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  congr 1;norm_num
 have h19:P1*P1=P1:=by
  dsimp [P1];rw [smul_mul_smul_comm,sum_mul]
  have h18:∀ j₁:Fin 7,
    ((ζ⁻¹)^j₁.val•A^j₁.val)*(∑ j₂:Fin 7,(ζ⁻¹)^j₂.val•A^j₂.val) =
    ∑ t:Fin 7,(ζ⁻¹)^t.val•A^t.val:=by
   intro j₁;rw [mul_sum]
   let e:Fin 7≃Fin 7 :=
    {
     toFun:=fun j₂=>⟨(j₁.val+j₂.val) % 7,Nat.mod_lt _ (by omega)⟩
     invFun:=fun t=>⟨(t.val+7 - j₁.val) % 7,Nat.mod_lt _ (by omega)⟩
     left_inv:=fun j₂=>Fin.ext (by have:=j₁.isLt;have:=j₂.isLt;dsimp;omega)
     right_inv:=fun t=>Fin.ext (by have:=j₁.isLt;have:=t.isLt;dsimp;omega) }
   rw [← Equiv.sum_comp e.symm]
   refine sum_congr rfl (fun t _=>?_)
   rw [smul_mul_smul_comm,← pow_add,← pow_add]
   have h29:(j₁.val+(e.symm t).val) % 7=t.val:=congr_arg Fin.val (e.apply_symm_apply t)
   have h31:j₁.val+(e.symm t).val=7*((j₁.val+(e.symm t).val)/7)+t.val:=by
    rw [← h29];exact (Nat.div_add_mod _ _).symm
   rw [h31,pow_add,pow_add,pow_mul,pow_mul,hA7,inv_pow,hζ7,inv_one,one_pow,one_pow,
    one_mul,one_mul]
  simp_rw [h18,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  congr 1;norm_num
 let m₀:ℕ:=Module.finrank ℂ (LinearMap.range P0)
 let m₁:ℕ:=Module.finrank ℂ (LinearMap.range P1)
 have h30:LinearMap.trace ℂ V P0=(m₀:ℂ):=qfc P0 h15
 have h28:LinearMap.trace ℂ V P1=(m₁:ℂ):=qfc P1 h19
 have h11:(m₀:ℂ)=((7:ℂ))⁻¹*((Module.finrank ℂ V:ℂ)+6*q0 ρ g₇):=by
  rw [← h30];dsimp [P0];rw [map_smul,map_sum,smul_eq_mul];congr 1
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,LinearMap.trace_one]
  have h23:(∑ i:Fin 6,LinearMap.trace ℂ V (A^(i.succ).val))=6*q0 ρ g₇:=by
   have ht:∀ i:Fin 6,LinearMap.trace ℂ V (A^(i.succ).val)=q0 ρ g₇:=fun i=>by
    dsimp [A];rw [← map_pow];exact h4 i.succ (Nat.succ_ne_zero _)
   simp_rw [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];norm_num
  rw [h23]
 have hζ_sum:(∑ i:Fin 6,(ζ⁻¹)^(i.succ).val)=-1:=by
  have h0:=qbo (r:=7) (by omega) (a:=-1) (by omega)
  rw [Fin.sum_univ_succ] at h0
  simp only [Fin.val_zero,pow_zero,zpow_neg_one] at h0
  have h1:(∑ i:Fin 6,(ζ⁻¹)^(i.succ).val)=-(1:ℂ):=eq_neg_of_add_eq_zero_right h0
  exact h1
 have h6:(m₁:ℂ)=((7:ℂ))⁻¹*((Module.finrank ℂ V:ℂ) - q0 ρ g₇):=by
  rw [← h28];dsimp [P1];rw [map_smul,map_sum,smul_eq_mul];congr 1
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_smul,LinearMap.trace_one]
  have h23:(∑ i:Fin 6,LinearMap.trace ℂ V ((ζ⁻¹)^(i.succ).val•A^(i.succ).val)) =
    -q0 ρ g₇:=by
   have ht:∀ i:Fin 6,LinearMap.trace ℂ V ((ζ⁻¹)^(i.succ).val•A^(i.succ).val) =
     (ζ⁻¹)^(i.succ).val*q0 ρ g₇:=fun i=>by
    rw [map_smul,smul_eq_mul];dsimp [A];rw [← map_pow]
    change (ζ⁻¹)^(i.succ).val*q0 ρ (g₇^(i.succ).val)=_
    rw [h4 i.succ (Nat.succ_ne_zero _)];rfl
   simp_rw [ht,← sum_mul,hζ_sum];ring
  rw [h23];ring
 have h2:q0 ρ g₇=((m₀:ℤ) - (m₁:ℤ):ℂ):=by
  push_cast;rw [h11,h6];ring
 have h14:(Module.finrank ℂ V:ℤ)=7*(m₁:ℤ)+((m₀:ℤ) - (m₁:ℤ)):=by
  have h1:((Module.finrank ℂ V:ℂ):ℂ)=(7:ℂ)*(m₁:ℂ)+((m₀:ℂ) - (m₁:ℂ)):=by
   rw [h11,h6];ring
  have hre:=congr_arg Complex.re h1
  simp only [Complex.natCast_re,Complex.add_re,Complex.mul_re,Complex.sub_re,
   Complex.natCast_im,mul_zero,sub_zero,Complex.re_ofNat,Complex.im_ofNat] at hre
  exact_mod_cast hre
 let C7:Finset (Equiv.Perm (Fin 7)):=Finset.univ.filter (fun g=>g.cycleType={7})
 have h8:C7.card=720:=by
  have h:=Equiv.Perm.card_of_cycleType_singleton (α:=Fin 7) (n:=7) (by omega) (by simp)
  simpa [C7,Nat.factorial] using h
 have h20:=qr hρ
 have h10:(∑ g:Equiv.Perm (Fin 7),(q0 ρ g).re^2)=5040:=by
  unfold ql at h20
  have h17:(Fintype.card (Equiv.Perm (Fin 7)):ℂ)=5040:=by
   simp [Fintype.card_perm,Nat.factorial]
  rw [h17] at h20
  have h1:(∑ g:Equiv.Perm (Fin 7),q0 ρ g*q0 ρ g⁻¹)=5040:=by
   have:=congr_arg (fun z:ℂ=>(5040:ℂ)*z) h20
   simpa using this
  have hre:=congr_arg Complex.re h1
  rw [Complex.re_sum] at hre
  have h21:∀ g:Equiv.Perm (Fin 7),(q0 ρ g*q0 ρ g⁻¹).re=(q0 ρ g).re^2:=by
   intro g
   rw [qdl,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    qff]
   ring
  simp_rw [h21] at hre
  simpa using hre
 have h12:(∑ g∈C7,(q0 ρ g).re^2)≤ 5040:=by
  rw [← h10]
  exact Finset.sum_le_univ_sum_of_nonneg (fun g=>sq_nonneg _)
 have h13:∀ g∈C7,(q0 ρ g).re=(((m₀:ℤ) - (m₁:ℤ):ℤ):ℝ):=by
  intro g hg
  have h1:=h7 ⟨1,by omega⟩ (by simp);rw [pow_one] at h1
  have h25:IsConj g₇ g :=
   Equiv.Perm.isConj_iff_cycleType_eq.mpr (by rw [h1,(mem_filter.mp hg).2])
  rw [isConj_iff] at h25;obtain ⟨c,hc⟩:=h25
  rw [← hc,wx,h2]
  simp
 rw [sum_congr rfl (fun g hg=>congr_arg (·^2) (h13 g hg)),
  sum_const,h8,nsmul_eq_mul] at h12
 let z:ℤ:=(m₀:ℤ) - (m₁:ℤ)
 have h24:720*z^2≤ 5040:=by
  have h':((720*z^2:ℤ):ℝ)≤ ((5040:ℤ):ℝ):=by
   push_cast;simpa [z] using h12
  exact Int.cast_le.mp h'
 have h24':z*z≤ 7:=by
  have:720*(z*z)=720*z^2:=by ring
  omega
 have h5:-2≤ z∧z≤ 2:=by
  constructor
  ·by_contra h
   have h3:3≤ -z:=by omega
   have h9:9≤ (-z)*(-z):=mul_le_mul h3 h3 (by omega) (by omega)
   have hsq:(-z)*(-z)=z*z:=by ring
   omega
  ·by_contra h
   have h3:3≤ z:=by omega
   have h9:9≤ z*z:=mul_le_mul h3 h3 (by omega) (by omega)
   omega
 constructor <;> intro hd <;> omega
end FourierIdempotents
section ExplicitSymReps
def sgnC {m:ℕ} (g:Equiv.Perm (Fin m)):ℂ:=((Equiv.Perm.sign g:ℤ):ℂ)
lemma qhw {m:ℕ}:sgnC (1:Equiv.Perm (Fin m))=1:=by simp [sgnC]
lemma qgg {m:ℕ} (g h:Equiv.Perm (Fin m)):sgnC (g*h)=sgnC g*sgnC h:=by
 simp [sgnC,map_mul]
lemma qjq {m:ℕ} (g:Equiv.Perm (Fin m)):sgnC g⁻¹=sgnC g:=by
 simp [sgnC,map_inv]
lemma qjb {m:ℕ} (g:Equiv.Perm (Fin m)):sgnC g*sgnC g=1:=by
 rw [← qgg]
 have h:Equiv.Perm.sign (g*g)=1:=by rw [map_mul];exact Units.ext (by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h1 | h1 <;> simp [h1])
 simp [sgnC,h]
lemma qjf {m:ℕ} {a b:Fin m} (hab:a≠b):sgnC (Equiv.swap a b)=-1:=by
 simp [sgnC,Equiv.Perm.sign_swap hab]
def vl (m:ℕ):Equiv.Perm (Fin m) →* Module.End ℂ ℂ where
 toFun _:=LinearMap.id
 map_one':=rfl
 map_mul' _ _:=rfl
def zv (m:ℕ):Equiv.Perm (Fin m) →* Module.End ℂ ℂ where
 toFun g:=sgnC g•LinearMap.id
 map_one':=by simp [qhw,Module.End.one_eq_id]
 map_mul' g h:=by ext;simp [qgg,mul_comm]
def qo {m:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V]
  (ρ:Equiv.Perm (Fin m) →* Module.End ℂ V):Equiv.Perm (Fin m) →* Module.End ℂ V where
 toFun g:=sgnC g•ρ g
 map_one':=by simp [qhw]
 map_mul' g h:=by ext v;simp [qgg,smul_smul,mul_comm]
lemma zk (m:ℕ) (g:Equiv.Perm (Fin m)):q0 (vl m) g=1:=by
 simp [q0,vl]
lemma zc {m:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:Equiv.Perm (Fin m) →* Module.End ℂ V) (g:Equiv.Perm (Fin m)) :
  q0 (qo ρ) g=sgnC g*q0 ρ g:=by
 simp [q0,qo]
lemma vs (m:ℕ):qx (vl m):=by
 refine ⟨inferInstance,fun W _=>?_⟩
 by_cases h:W=⊥
 ·left;exact h
 ·right
  obtain ⟨w,hw,hw0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [Submodule.eq_top_iff']
  intro x
  have hx:x=(x*w⁻¹)•w:=by simp [hw0]
  rw [hx];exact W.smul_mem _ hw
lemma qfs (m:ℕ):qx (zv m):=by
 refine ⟨inferInstance,fun W _=>?_⟩
 by_cases h:W=⊥
 ·left;exact h
 ·right
  obtain ⟨w,hw,hw0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [Submodule.eq_top_iff']
  intro x
  have hx:x=(x*w⁻¹)•w:=by simp [hw0]
  rw [hx];exact W.smul_mem _ hw
lemma qB {m:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V]
  {ρ:Equiv.Perm (Fin m) →* Module.End ℂ V} (h:qx ρ):qx (qo ρ):=by
 refine ⟨h.1,fun W hW=>h.2 W (fun g v hv=>?_)⟩
 have h1:sgnC g•ρ g v∈W:=hW g v hv
 have h2:=W.smul_mem (sgnC g) h1
 rwa [smul_smul,qjb,one_smul] at h2
lemma qV {m:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V]
  (ρ:Equiv.Perm (Fin m) →* Module.End ℂ V):qo (qo ρ)=ρ:=by
 ext g v;simp [qo,smul_smul,qjb]
lemma vn {m:ℕ} {V₁ V₂:Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  {ρ₁:Equiv.Perm (Fin m) →* Module.End ℂ V₁} {ρ₂:Equiv.Perm (Fin m) →* Module.End ℂ V₂}
  (h:qj ρ₁ ρ₂):qj (qo ρ₁) (qo ρ₂):=by
 obtain ⟨e,he⟩:=h
 exact ⟨e,fun g v=>by simp [qo,he]⟩
lemma qC {m:ℕ} (g:Equiv.Perm (Fin m)) (x y:Fin m) :
  g⁻¹ x=y↔g y=x:=by
 constructor
 ·intro h;rw [← h];exact Equiv.apply_symm_apply g x
 ·intro h;rw [← h];exact Equiv.symm_apply_apply g y
def vi {m:ℕ} (g:Equiv.Perm (Fin m)):ℕ :=
 (Finset.univ.filter (fun x:Fin m=>g x=x)).card
def c2C {m:ℕ} (g:Equiv.Perm (Fin m)):ℕ :=
 (Finset.univ.filter (fun p:Fin m × Fin m=>p.1< p.2∧g p.1=p.2∧g p.2=p.1)).card
lemma qgh (m:ℕ):vi (1:Equiv.Perm (Fin m))=m:=by
 simp [vi]
lemma qjz (m:ℕ):c2C (1:Equiv.Perm (Fin m))=0:=by
 simp only [c2C,Finset.card_eq_zero,Finset.filter_eq_empty_iff,mem_univ,true_implies]
 intro p ⟨hlt,h1,_⟩
 exact ne_of_lt hlt (by simpa using h1)
lemma qet {m:ℕ} {a b:Fin m} (hab:a≠b):vi (Equiv.swap a b)=m - 2:=by
 unfold vi
 have hf:Finset.univ.filter (fun x:Fin m=>Equiv.swap a b x=x) =
   (Finset.univ:Finset (Fin m)) \ {a,b}:=by
  ext x;simp only [mem_filter,mem_univ,true_and,Finset.mem_sdiff,
   Finset.mem_insert,mem_singleton,not_or]
  constructor
  ·intro hx;constructor
   ·intro hxa;subst hxa;rw [Equiv.swap_apply_left] at hx;exact hab hx.symm
   ·intro hxb;subst hxb;rw [Equiv.swap_apply_right] at hx;exact hab hx
  ·rintro ⟨h1,h2⟩;exact Equiv.swap_apply_of_ne_of_ne h1 h2
 rw [hf,Finset.card_sdiff_of_subset (Finset.subset_univ _),card_univ,Fintype.card_fin,
  Finset.card_pair hab]
lemma qhx {m:ℕ} {a b:Fin m} (hab:a≠b):c2C (Equiv.swap a b)=1:=by
 unfold c2C
 let p₀:Fin m × Fin m:=if a< b then (a,b) else (b,a)
 have h4:p₀.1< p₀.2:=by
  dsimp [p₀];split_ifs with h
  ·exact h
  ·exact lt_of_le_of_ne (not_lt.mp h) hab.symm
 have hf:Finset.univ.filter (fun p:Fin m × Fin m =>
   p.1< p.2∧Equiv.swap a b p.1=p.2∧Equiv.swap a b p.2=p.1)={p₀}:=by
  ext ⟨i,j⟩
  simp only [mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  ·rintro ⟨hij,h1,_⟩
   have h0:i=a∨i=b:=by
    by_contra hnot;push Not at hnot
    rw [Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2] at h1
    exact ne_of_lt hij h1
   rcases h0 with hi | hi
   ·rw [hi,Equiv.swap_apply_left] at h1
    have h2:a< b:=by rw [← hi,h1];exact hij
    rw [hi,← h1];dsimp [p₀];simp [h2]
   ·rw [hi,Equiv.swap_apply_right] at h1
    have h3:b< a:=by rw [← hi,h1];exact hij
    have hna:¬ a< b:=not_lt.mpr (le_of_lt h3)
    rw [hi,← h1];dsimp [p₀];simp [hna]
  ·intro h
   have hi:i=p₀.1:=congr_arg Prod.fst h
   have hj:j=p₀.2:=congr_arg Prod.snd h
   rw [hi,hj]
   exact ⟨h4,by dsimp [p₀];split_ifs <;> simp,by dsimp [p₀];split_ifs <;> simp⟩
 rw [hf,Finset.card_singleton]
lemma wy {m k:ℕ} (hk:k≤ m) :
  (∑ g:Equiv.Perm (Fin m),(vi g).descFactorial k)=m.factorial:=by
 have h2:∀ g:Equiv.Perm (Fin m),
   (vi g).descFactorial k =
    (Finset.univ.filter (fun u:OrderedTuple k m =>
      ∀ r:Fin k,g (u r)=u r)).card:=by
  intro g
  let F:Finset (Fin m):=Finset.univ.filter (fun x:Fin m=>g x=x)
  have h0:Fintype.card (Fin k ↪ {x:Fin m // x∈F})=F.card.descFactorial k:=by
   rw [Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_fin]
  rw [show vi g=F.card from rfl,← h0,← card_univ]
  refine card_bij
   (fun (e:Fin k ↪ {x:Fin m // x∈F}) _ =>
    ⟨fun r=>(e r).1,fun a b h=>e.injective (Subtype.ext h)⟩) ?_ ?_ ?_
  ·intro e _;rw [mem_filter];refine ⟨mem_univ _,fun r=>(mem_filter.mp (e r).2).2⟩
  ·intro e₁ _ e₂ _ h;ext r
   exact congr_arg Fin.val (congr_arg (fun u:OrderedTuple k m=>u r) h)
  ·intro u hu
   rw [mem_filter] at hu
   let e:Fin k ↪ {x:Fin m // x∈F} :=
    ⟨fun r=>⟨u r,mem_filter.mpr ⟨mem_univ _,hu.2 r⟩⟩,
     fun a b h=>u.injective (congr_arg Subtype.val h)⟩
   exact ⟨e,mem_univ _,by ext r;rfl⟩
 simp_rw [h2]
 have h3:(∑ g:Equiv.Perm (Fin m),
   (Finset.univ.filter (fun u:OrderedTuple k m =>
    ∀ r:Fin k,g (u r)=u r)).card) =
   ∑ u:OrderedTuple k m,
    (Finset.univ.filter (fun g:Equiv.Perm (Fin m)=>∀ r:Fin k,g (u r)=u r)).card:=by
  simp_rw [card_filter]
  rw [sum_comm]
 rw [h3]
 let u₀:OrderedTuple k m :=
  ⟨fun r=>⟨r.val,by omega⟩,fun a b h=>Fin.ext (by simpa using congr_arg Fin.val h)⟩
 have h1:∀ u:OrderedTuple k m,
   (Finset.univ.filter (fun g:Equiv.Perm (Fin m)=>∀ r:Fin k,g (u r)=u r)).card =
   (Finset.univ.filter (fun g:Equiv.Perm (Fin m) =>
    OMA.S_arxiv_1804_02776.tupleAction g u₀=u)).card:=by
  intro u
  obtain ⟨α,hα⟩:=OMA.R_arxiv_1804_02776_R1.exists_perm_tupleAction u₀ u
  refine card_bij (fun g _=>g*α) ?_ ?_ ?_
  ·intro g hg
   rw [mem_filter] at hg ⊢
   refine ⟨mem_univ _,?_⟩
   apply Function.Embedding.ext;intro r
   change g (α (u₀ r))=u r
   have hαr:α (u₀ r)=u r:=congr_fun (congr_arg DFunLike.coe hα) r
   rw [hαr,hg.2 r]
  ·intro g₁ _ g₂ _ h;exact mul_right_cancel h
  ·intro τ hτ
   rw [mem_filter] at hτ
   refine ⟨τ*α⁻¹,mem_filter.mpr ⟨mem_univ _,fun r=>?_⟩,by group⟩
   change τ (α⁻¹ (u r))=u r
   have hαr:α (u₀ r)=u r:=congr_fun (congr_arg DFunLike.coe hα) r
   have hτr:τ (u₀ r)=u r:=congr_fun (congr_arg DFunLike.coe hτ.2) r
   rw [(qC α (u r) (u₀ r)).mpr hαr,hτr]
 simp_rw [h1]
 have h4:=Finset.card_eq_sum_card_fiberwise
  (s:=(Finset.univ:Finset (Equiv.Perm (Fin m))))
  (t:=(Finset.univ:Finset (OrderedTuple k m)))
  (f:=fun g=>OMA.S_arxiv_1804_02776.tupleAction g u₀)
  (fun _ _=>mem_univ _)
 rw [← h4,card_univ,Fintype.card_perm,Fintype.card_fin]
lemma qhg {m:ℕ} (hm:4≤ m) :
  (∑ g:Equiv.Perm (Fin m),((vi g:ℂ)*((vi g:ℂ) - 1))^2)=7*(m.factorial:ℂ):=by
 have h0:∀ n:ℕ,((n:ℂ)*((n:ℂ) - 1))^2 =
   ((n.descFactorial 4:ℕ):ℂ)+4*((n.descFactorial 3:ℕ):ℂ) +
    2*((n.descFactorial 2:ℕ):ℂ):=by
  intro n
  have hd2:((n.descFactorial 2:ℕ):ℂ)=(n:ℂ)*((n:ℂ) - 1):=by
   rcases n with _ | n <;> simp [Nat.descFactorial] <;> ring
  have hd3:((n.descFactorial 3:ℕ):ℂ)=(n:ℂ)*((n:ℂ) - 1)*((n:ℂ) - 2):=by
   rcases n with _ | _ | n <;> simp [Nat.descFactorial] <;> ring
  have hd4:((n.descFactorial 4:ℕ):ℂ) =
    (n:ℂ)*((n:ℂ) - 1)*((n:ℂ) - 2)*((n:ℂ) - 3):=by
   rcases n with _ | _ | _ | n <;> simp [Nat.descFactorial] <;> ring
  rw [hd2,hd3,hd4];ring
 simp_rw [h0,sum_add_distrib,← mul_sum,← Nat.cast_sum]
 rw [wy (by omega:4≤ m),wy (by omega:3≤ m),
  wy (by omega:2≤ m)]
 ring
lemma qgv {m:ℕ} (hm:2≤ m) :
  (∑ g:Equiv.Perm (Fin m),((vi g:ℂ) - 1)^2)=(m.factorial:ℂ):=by
 have h0:∀ n:ℕ,((n:ℂ) - 1)^2 =
   ((n.descFactorial 2:ℕ):ℂ) - ((n.descFactorial 1:ℕ):ℂ)+1:=by
  intro n
  have hd1:((n.descFactorial 1:ℕ):ℂ)=(n:ℂ):=by simp [Nat.descFactorial]
  have hd2:((n.descFactorial 2:ℕ):ℂ)=(n:ℂ)*((n:ℂ) - 1):=by
   rcases n with _ | n <;> simp [Nat.descFactorial] <;> ring
  rw [hd1,hd2];ring
 simp_rw [h0,sum_add_distrib,sum_sub_distrib,← Nat.cast_sum]
 rw [wy (by omega:2≤ m),wy (by omega:1≤ m),
  sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,mul_one]
 ring
def wH (m:ℕ):Equiv.Perm (Fin m) →* Module.End ℂ (Fin m→ ℂ) where
 toFun g :=
  {
   toFun:=fun v i=>v (g⁻¹ i)
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl }
 map_one':=by ext v i;simp
 map_mul' g h:=by ext v i;simp [mul_assoc]
lemma vH (m:ℕ) (g:Equiv.Perm (Fin m)):q0 (wH m) g=(vi g:ℂ):=by
 let b:=Pi.basisFun ℂ (Fin m)
 unfold q0
 rw [LinearMap.trace_eq_matrix_trace ℂ b]
 simp only [Matrix.trace,Matrix.diag]
 have h0:∀ i:Fin m,(LinearMap.toMatrix b b (wH m g)) i i =
   if g i=i then (1:ℂ) else 0:=fun i=>by
  rw [LinearMap.toMatrix_apply]
  simp only [b,Pi.basisFun_repr,Pi.basisFun_apply,wH,MonoidHom.coe_mk,OneHom.coe_mk,
   LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,qC]
 simp_rw [h0,Finset.sum_boole];rfl
def vd (m:ℕ):Submodule ℂ (Fin m→ ℂ) where
 carrier:={v | (∑ i:Fin m,v i)=0}
 add_mem':=fun {u v} hu hv=>by
  change (∑ i:Fin m,(u i+v i))=0
  rw [sum_add_distrib,show (∑ i,u i)=0 from hu,show (∑ i,v i)=0 from hv,add_zero]
 zero_mem':=by simp
 smul_mem':=fun c {v} hv=>by
  change (∑ i:Fin m,c*v i)=0
  rw [← mul_sum,show (∑ i,v i)=0 from hv,mul_zero]
lemma qft (m:ℕ):qW (wH m) (vd m):=fun g v hv=>by
 change (∑ i:Fin m,v (g⁻¹ i))=0
 rw [Equiv.sum_comp g⁻¹ v]
 exact hv
def qK (m:ℕ):Equiv.Perm (Fin m) →* Module.End ℂ (vd m) :=
 q6 (wH m) (vd m) (qft m)
def qcl (m:ℕ):Submodule ℂ (Fin m→ ℂ) where
 carrier:={v | ∃ c:ℂ,v=fun _=>c}
 add_mem':=by rintro _ _ ⟨c₁,rfl⟩ ⟨c₂,rfl⟩;exact ⟨c₁+c₂,rfl⟩
 zero_mem':=⟨0,rfl⟩
 smul_mem':=by rintro a _ ⟨c,rfl⟩;exact ⟨a*c,rfl⟩
lemma qed (m:ℕ):qW (wH m) (qcl m):=by
 rintro g _ ⟨c,rfl⟩;exact ⟨c,rfl⟩
lemma zh {m:ℕ} (hm:1≤ m):IsCompl (vd m) (qcl m):=by
 have hm0:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 constructor
 ·rw [disjoint_iff,Submodule.eq_bot_iff]
  rintro v ⟨hv1,⟨c,rfl⟩⟩
  change (∑ _:Fin m,c)=0 at hv1
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hv1
  have hc:c=0:=(mul_eq_zero.mp hv1).resolve_left hm0
  subst hc;rfl
 ·rw [codisjoint_iff,Submodule.eq_top_iff']
  intro v
  let c:ℂ:=((m:ℂ))⁻¹*∑ i:Fin m,v i
  have hv:v=(fun i=>v i - c)+(fun _=>c):=by ext i;simp
  rw [hv]
  refine Submodule.add_mem_sup ?_ ⟨c,rfl⟩
  change (∑ i:Fin m,(v i - c))=0
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp [c];field_simp [hm0];ring
lemma qee {m:ℕ} (hm:1≤ m) :
  qj (q6 (wH m) (qcl m) (qed m)) (vl m):=by
 let i₀:Fin m:=⟨0,by omega⟩
 refine ⟨{
   toFun:=fun v=>v.1 i₀
   invFun:=fun c=>⟨fun _=>c,⟨c,rfl⟩⟩
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl
   left_inv:=fun ⟨_,c,rfl⟩=>rfl
   right_inv:=fun _=>rfl },fun g ⟨_,c,rfl⟩=>rfl⟩
lemma vN {m:ℕ} (hm:1≤ m) (g:Equiv.Perm (Fin m)) :
  q0 (qK m) g=(vi g:ℂ) - 1:=by
 have htr:=zj (wH m) (qft m) (qed m)
  (zh hm) g
 rw [vH,congr_fun (qq (qee hm)) g,
  zk] at htr
 change (vi g:ℂ)=q0 (qK m) g+1 at htr
 linear_combination -htr
lemma zL {m:ℕ} (hm:1≤ m):Module.finrank ℂ (vd m)=m - 1:=by
 have h1:=qdv (qK m)
 rw [vN hm,qgh] at h1
 have h2:(Module.finrank ℂ (vd m):ℂ)=((m - 1:ℕ):ℂ):=by
  rw [Nat.cast_sub hm,Nat.cast_one];exact h1.symm
 exact Nat.cast_injective h2
lemma vf {m:ℕ} (hm:2≤ m):qx (qK m):=by
 apply ze
 unfold ql
 have h1:∀ g:Equiv.Perm (Fin m),q0 (qK m) g*q0 (qK m) g⁻¹ =
   ((vi g:ℂ) - 1)^2:=fun g=>by
  have h0:IsConj g g⁻¹ :=
   Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv g).symm
  rw [isConj_iff] at h0;obtain ⟨c,hc⟩:=h0
  rw [← hc,wx,vN (by omega),sq]
 simp_rw [h1,qgv hm]
 rw [Fintype.card_perm,Fintype.card_fin]
 have hf:(m.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
 exact inv_mul_cancel₀ hf
def wk (m:ℕ):Equiv.Perm (Fin m) →* Module.End ℂ (Fin m × Fin m→ ℂ) where
 toFun g :=
  {
   toFun:=fun A p=>A (g⁻¹ p.1,g⁻¹ p.2)
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl }
 map_one':=by ext A p;simp
 map_mul' g h:=by ext A p;simp [mul_assoc]
def wn (m:ℕ):Submodule ℂ (Fin m × Fin m→ ℂ) where
 carrier:={A | (∀ i,A (i,i)=0)∧(∀ i j,A (i,j)=A (j,i))}
 add_mem':=fun {A B} ⟨h1,h2⟩ ⟨h3,h4⟩=>⟨fun i=>by simp [h1 i,h3 i],fun i j=>by simp [h2 i j,h4 i j]⟩
 zero_mem':=⟨fun _=>rfl,fun _ _=>rfl⟩
 smul_mem':=fun c {A} ⟨h1,h2⟩=>⟨fun i=>by simp [h1 i],fun i j=>by simp [h2 i j]⟩
def wN (m:ℕ):Submodule ℂ (Fin m × Fin m→ ℂ) where
 carrier:={A | ∀ i j,A (i,j)=-A (j,i)}
 add_mem':=fun {A B} h1 h2 i j=>by simp [h1 i j,h2 i j];ring
 zero_mem':=fun _ _=>by simp
 smul_mem':=fun c {A} h1 i j=>by simp [h1 i j]
lemma zD (m:ℕ):qW (wk m) (wn m):=fun g A ⟨h1,h2⟩ =>
 ⟨fun i=>h1 (g⁻¹ i),fun i j=>h2 (g⁻¹ i) (g⁻¹ j)⟩
lemma qae (m:ℕ):qW (wk m) (wN m):=fun g A h1 i j =>
 h1 (g⁻¹ i) (g⁻¹ j)
abbrev S2 (m:ℕ):={p:Fin m × Fin m // p.1< p.2}
def qgp (m:ℕ):(S2 m→ ℂ) ≃ₗ[ℂ] wn m where
 toFun c :=
  ⟨fun p=>if h:p.1< p.2 then c ⟨p,h⟩ else if h':p.2< p.1 then c ⟨(p.2,p.1),h'⟩ else 0,
   ⟨fun i=>by simp,fun i j=>by
    by_cases h1:i< j
    ·have h2:¬ j< i:=not_lt.mpr (le_of_lt h1);simp [h1,h2]
    ·by_cases h2:j< i
     ·simp [h1,h2]
     ·have hij:i=j:=le_antisymm (not_lt.mp h2) (not_lt.mp h1);subst hij;simp⟩⟩
 invFun A p:=A.1 p.1
 map_add' c₁ c₂:=by ext ⟨i,j⟩;dsimp;split_ifs <;> simp
 map_smul' a c:=by ext ⟨i,j⟩;dsimp;split_ifs <;> simp
 left_inv c:=by ext ⟨⟨i,j⟩,hij⟩;simp [hij]
 right_inv A:=by
  ext ⟨i,j⟩;dsimp
  split_ifs with h1 h2
  ·rfl
  ·exact (A.2.2 i j).symm
  ·have hij:i=j:=le_antisymm (not_lt.mp h2) (not_lt.mp h1);subst hij;exact (A.2.1 i).symm
def qfu (m:ℕ):(S2 m→ ℂ) ≃ₗ[ℂ] wN m where
 toFun c :=
  ⟨fun p=>if h:p.1< p.2 then c ⟨p,h⟩ else if h':p.2< p.1 then -c ⟨(p.2,p.1),h'⟩ else 0,
   fun i j=>by
     by_cases h1:i< j
     ·have h2:¬ j< i:=not_lt.mpr (le_of_lt h1);simp [h1,h2]
     ·by_cases h2:j< i
      ·simp [h1,h2]
      ·have hij:i=j:=le_antisymm (not_lt.mp h2) (not_lt.mp h1);subst hij;simp⟩
 invFun A p:=A.1 p.1
 map_add' c₁ c₂:=by ext ⟨i,j⟩;dsimp;split_ifs <;> simp [add_comm]
 map_smul' a c:=by ext ⟨i,j⟩;dsimp;split_ifs <;> simp
 left_inv c:=by ext ⟨⟨i,j⟩,hij⟩;simp [hij]
 right_inv A:=by
  ext ⟨i,j⟩;dsimp
  split_ifs with h1 h2
  · rfl
  · have:=A.2 i j;linear_combination -this
  · have hij:i=j:=le_antisymm (not_lt.mp h2) (not_lt.mp h1);subst hij
    have:=A.2 i i
    have h0:A.1 (i,i)+A.1 (i,i)=0:=by linear_combination this
    have h2':(2:ℂ)*A.1 (i,i)=0:=by linear_combination h0
    exact ((mul_eq_zero.mp h2').resolve_left two_ne_zero).symm
lemma qaa {m:ℕ} (g:Equiv.Perm (Fin m)) :
  ((Finset.univ.filter (fun p:Fin m × Fin m=>p.1< p.2∧g p.1=p.1∧g p.2=p.2)).card:ℂ) =
   (vi g:ℂ)*((vi g:ℂ) - 1)/2:=by
 let F:Finset (Fin m):=Finset.univ.filter (fun x:Fin m=>g x=x)
 have h7:2*(Finset.univ.filter (fun p:Fin m × Fin m=>p.1< p.2∧g p.1=p.1∧g p.2=p.2)).card =
   F.card*(F.card - 1):=by
  let S_lt:=Finset.univ.filter (fun p:Fin m × Fin m=>p.1< p.2∧g p.1=p.1∧g p.2=p.2)
  let S_gt:=Finset.univ.filter (fun p:Fin m × Fin m=>p.2< p.1∧g p.1=p.1∧g p.2=p.2)
  have h3:S_gt.card=S_lt.card:=by
   refine card_bij (fun p _=>(p.2,p.1)) ?_ ?_ ?_
   ·intro p hp;simp only [S_lt,S_gt,mem_filter,mem_univ,true_and] at hp ⊢
    exact ⟨hp.1,hp.2.2,hp.2.1⟩
   ·intro p₁ _ p₂ _ h;exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
   ·intro p hp;refine ⟨(p.2,p.1),?_,rfl⟩
    simp only [S_lt,S_gt,mem_filter,mem_univ,true_and] at hp ⊢
    exact ⟨hp.1,hp.2.2,hp.2.1⟩
  have h5:Disjoint S_lt S_gt:=by
   rw [Finset.disjoint_left];intro p h1 h2
   have:=(mem_filter.mp h1).2.1
   have:=(mem_filter.mp h2).2.1
   omega
  have h4:S_lt∪S_gt=(F ×ˢ F) \ F.image (fun x=>(x,x)):=by
   ext ⟨i,j⟩
   simp only [S_lt,S_gt,F,Finset.mem_union,mem_filter,mem_univ,true_and,
    Finset.mem_sdiff,Finset.mem_product,mem_image,Prod.mk.injEq]
   constructor
   ·rintro (⟨hlt,hi,hj⟩ | ⟨hgt,hi,hj⟩)
    ·exact ⟨⟨hi,hj⟩,fun ⟨x,_,h1,h2⟩=>ne_of_lt hlt (h1.symm.trans h2)⟩
    ·exact ⟨⟨hi,hj⟩,fun ⟨x,_,h1,h2⟩=>ne_of_gt hgt (h1.symm.trans h2)⟩
   ·rintro ⟨⟨hi,hj⟩,hne⟩
    have hij:i≠j:=fun h=>hne ⟨i,hi,rfl,h⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    ·left;exact ⟨hlt,hi,hj⟩
    ·right;exact ⟨hgt,hi,hj⟩
  have h9:F.image (fun x=>(x,x))⊆F ×ˢ F:=by
   intro p hp;obtain ⟨x,hx,rfl⟩:=mem_image.mp hp
   exact Finset.mem_product.mpr ⟨hx,hx⟩
  have h6:(F.image (fun x=>(x,x))).card=F.card :=
   Finset.card_image_of_injective F (fun _ _ h=>congr_arg Prod.fst h)
  have h0:(S_lt∪S_gt).card=2*S_lt.card:=by
   rw [Finset.card_union_of_disjoint h5,h3,two_mul]
  rw [h4,Finset.card_sdiff_of_subset h9,Finset.card_product,h6] at h0
  have h8:F.card*F.card - F.card=F.card*(F.card - 1):=by
   cases hc:F.card with
   | zero=>simp
   | succ n =>
    rw [Nat.add_sub_cancel]
    have hsq:(n+1)*(n+1)=(n+1)*n+(n+1):=by ring
    omega
  change 2*S_lt.card=F.card*(F.card - 1)
  omega
 have h1:(2:ℂ)*((Finset.univ.filter (fun p:Fin m × Fin m=>p.1< p.2∧g p.1=p.1∧g p.2=p.2)).card:ℂ) =
   (vi g:ℂ)*((vi g:ℂ) - 1):=by
  have h2:((2*(Finset.univ.filter (fun p:Fin m × Fin m=>p.1< p.2∧g p.1=p.1∧g p.2=p.2)).card:ℕ):ℂ) =
    ((F.card*(F.card - 1):ℕ):ℂ):=congr_arg Nat.cast h7
  push_cast at h2
  rw [h2]
  change ((F.card:ℂ)*(((F.card - 1:ℕ):ℂ)))=(F.card:ℂ)*((F.card:ℂ) - 1)
  cases hc:F.card with
  | zero=>simp
  | succ n=>push_cast;ring
 linear_combination h1/2
lemma qhh (m:ℕ) (g:Equiv.Perm (Fin m)) :
  q0 (q6 (wk m) (wn m) (zD m)) g =
   (vi g:ℂ)*((vi g:ℂ) - 1)/2+(c2C g:ℂ):=by
 let e:=qgp m
 let b:=(Pi.basisFun ℂ (S2 m)).map e
 unfold q0
 rw [LinearMap.trace_eq_matrix_trace ℂ b]
 simp only [Matrix.trace,Matrix.diag]
 have h3:∀ p:S2 m,(LinearMap.toMatrix b b (q6 (wk m) (wn m) (zD m) g)) p p =
   if (g p.1.1=p.1.1∧g p.1.2=p.1.2)∨(g p.1.1=p.1.2∧g p.1.2=p.1.1) then (1:ℂ) else 0:=by
  intro ⟨⟨i,j⟩,hij⟩
  rw [LinearMap.toMatrix_apply]
  have h5:(b.repr (q6 (wk m) (wn m) (zD m) g (b ⟨(i,j),hij⟩))) ⟨(i,j),hij⟩ =
    (e (Pi.single ⟨(i,j),hij⟩ (1:ℂ))).1 (g⁻¹ i,g⁻¹ j):=by
   simp [b,e,qgp,q6,wk]
  rw [h5]
  change (if h:g⁻¹ i< g⁻¹ j then (Pi.single ⟨(i,j),hij⟩ (1:ℂ):S2 m→ ℂ) ⟨(g⁻¹ i,g⁻¹ j),h⟩
   else if h':g⁻¹ j< g⁻¹ i then (Pi.single ⟨(i,j),hij⟩ (1:ℂ):S2 m→ ℂ) ⟨(g⁻¹ j,g⁻¹ i),h'⟩ else 0)=_
  by_cases hc1:g i=i∧g j=j
  ·have hi:g⁻¹ i=i:=(qC g i i).mpr hc1.1
   have hj:g⁻¹ j=j:=(qC g j j).mpr hc1.2
   have hlt:g⁻¹ i< g⁻¹ j:=by rw [hi,hj];exact hij
   rw [dif_pos hlt,Pi.single_apply,if_pos (Subtype.ext (Prod.ext hi hj)),if_pos (Or.inl hc1)]
  ·by_cases hc2:g i=j∧g j=i
   ·have hi:g⁻¹ j=i:=(qC g j i).mpr hc2.1
    have hj:g⁻¹ i=j:=(qC g i j).mpr hc2.2
    have hlt:g⁻¹ j< g⁻¹ i:=by rw [hi,hj];exact hij
    have h7:¬ g⁻¹ i< g⁻¹ j:=not_lt.mpr (le_of_lt hlt)
    rw [dif_neg h7,dif_pos hlt,Pi.single_apply,if_pos (Subtype.ext (Prod.ext hi hj)),
     if_pos (Or.inr hc2)]
   ·rw [if_neg (not_or.mpr ⟨hc1,hc2⟩)]
    split_ifs with h1 h2
    ·rw [Pi.single_apply,if_neg]
     intro heq
     have hp:=congr_arg Subtype.val heq
     exact hc1 ⟨(qC g i i).mp (congr_arg Prod.fst hp),
      (qC g j j).mp (congr_arg Prod.snd hp)⟩
    ·rw [Pi.single_apply,if_neg]
     intro heq
     have hp:=congr_arg Subtype.val heq
     exact hc2 ⟨(qC g j i).mp (congr_arg Prod.fst hp),
      (qC g i j).mp (congr_arg Prod.snd hp)⟩
    ·rfl
 simp_rw [h3]
 let S1:=Finset.univ.filter (fun p:Fin m × Fin m=>p.1< p.2∧g p.1=p.1∧g p.2=p.2)
 let S2f:=Finset.univ.filter (fun p:Fin m × Fin m=>p.1< p.2∧g p.1=p.2∧g p.2=p.1)
 have h0:(∑ p:S2 m,
   if (g p.1.1=p.1.1∧g p.1.2=p.1.2)∨(g p.1.1=p.1.2∧g p.1.2=p.1.1) then (1:ℂ) else 0) =
   (S1.card:ℂ)+(S2f.card:ℂ):=by
  rw [Finset.sum_boole]
  have h4:Disjoint S1 S2f:=by
   rw [Finset.disjoint_left];intro p h1 h2
   have hlt:=(mem_filter.mp h1).2.1
   have ha:=(mem_filter.mp h1).2.2.1
   have hb:=(mem_filter.mp h2).2.2.1
   exact ne_of_lt hlt (ha.symm.trans hb)
  have h6:(Finset.univ.filter (fun p:S2 m =>
    (g p.1.1=p.1.1∧g p.1.2=p.1.2)∨(g p.1.1=p.1.2∧g p.1.2=p.1.1))).card =
    (S1∪S2f).card:=by
   refine card_bij (fun p _=>p.1) ?_ ?_ ?_
   ·intro p hp;rw [mem_filter] at hp
    rw [Finset.mem_union]
    rcases hp.2 with h1 | h2
    ·left;exact mem_filter.mpr ⟨mem_univ _,p.2,h1⟩
    ·right;exact mem_filter.mpr ⟨mem_univ _,p.2,h2⟩
   ·intro p₁ _ p₂ _ h;exact Subtype.ext h
   ·intro p hp;rw [Finset.mem_union] at hp
    rcases hp with h1 | h2
    ·rw [mem_filter] at h1
     exact ⟨⟨p,h1.2.1⟩,mem_filter.mpr ⟨mem_univ _,Or.inl h1.2.2⟩,rfl⟩
    ·rw [mem_filter] at h2
     exact ⟨⟨p,h2.2.1⟩,mem_filter.mpr ⟨mem_univ _,Or.inr h2.2.2⟩,rfl⟩
  rw [h6,Finset.card_union_of_disjoint h4,Nat.cast_add]
 rw [h0,qaa];rfl
lemma qhy (m:ℕ) (g:Equiv.Perm (Fin m)) :
  q0 (q6 (wk m) (wN m) (qae m)) g =
   (vi g:ℂ)*((vi g:ℂ) - 1)/2 - (c2C g:ℂ):=by
 let e:=qfu m
 let b:=(Pi.basisFun ℂ (S2 m)).map e
 unfold q0
 rw [LinearMap.trace_eq_matrix_trace ℂ b]
 simp only [Matrix.trace,Matrix.diag]
 have h0:∀ p:S2 m,(LinearMap.toMatrix b b (q6 (wk m) (wN m) (qae m) g)) p p =
   (if g p.1.1=p.1.1∧g p.1.2=p.1.2 then (1:ℂ) else 0) -
   (if g p.1.1=p.1.2∧g p.1.2=p.1.1 then (1:ℂ) else 0):=by
  intro ⟨⟨i,j⟩,hij⟩
  rw [LinearMap.toMatrix_apply]
  have h4:(b.repr (q6 (wk m) (wN m) (qae m) g (b ⟨(i,j),hij⟩))) ⟨(i,j),hij⟩ =
    (e (Pi.single ⟨(i,j),hij⟩ (1:ℂ))).1 (g⁻¹ i,g⁻¹ j):=by
   simp [b,e,qfu,q6,wk]
  rw [h4]
  change (if h:g⁻¹ i< g⁻¹ j then (Pi.single ⟨(i,j),hij⟩ (1:ℂ):S2 m→ ℂ) ⟨(g⁻¹ i,g⁻¹ j),h⟩
   else if h':g⁻¹ j< g⁻¹ i then -(Pi.single ⟨(i,j),hij⟩ (1:ℂ):S2 m→ ℂ) ⟨(g⁻¹ j,g⁻¹ i),h'⟩ else 0)=_
  by_cases hc1:g i=i∧g j=j
  ·have hi:g⁻¹ i=i:=(qC g i i).mpr hc1.1
   have hj:g⁻¹ j=j:=(qC g j j).mpr hc1.2
   have hlt:g⁻¹ i< g⁻¹ j:=by rw [hi,hj];exact hij
   have h3:¬ (g i=j∧g j=i):=fun ⟨h,_⟩=>ne_of_lt hij (hc1.1.symm.trans h)
   rw [dif_pos hlt,Pi.single_apply,if_pos (Subtype.ext (Prod.ext hi hj)),
    if_pos hc1,if_neg h3,sub_zero]
  ·by_cases hc2:g i=j∧g j=i
   ·have hi:g⁻¹ j=i:=(qC g j i).mpr hc2.1
    have hj:g⁻¹ i=j:=(qC g i j).mpr hc2.2
    have hlt:g⁻¹ j< g⁻¹ i:=by rw [hi,hj];exact hij
    have h5:¬ g⁻¹ i< g⁻¹ j:=not_lt.mpr (le_of_lt hlt)
    rw [dif_neg h5,dif_pos hlt,Pi.single_apply,if_pos (Subtype.ext (Prod.ext hi hj)),
     if_neg hc1,if_pos hc2,zero_sub]
   ·rw [if_neg hc1,if_neg hc2,sub_self]
    split_ifs with h1 h2
    ·rw [Pi.single_apply,if_neg]
     intro heq
     have hp:=congr_arg Subtype.val heq
     exact hc1 ⟨(qC g i i).mp (congr_arg Prod.fst hp),
      (qC g j j).mp (congr_arg Prod.snd hp)⟩
    ·rw [Pi.single_apply,if_neg,neg_zero]
     intro heq
     have hp:=congr_arg Subtype.val heq
     exact hc2 ⟨(qC g j i).mp (congr_arg Prod.fst hp),
      (qC g i j).mp (congr_arg Prod.snd hp)⟩
    ·rfl
 simp_rw [h0,sum_sub_distrib,Finset.sum_boole]
 have h1:(Finset.univ.filter (fun p:S2 m=>g p.1.1=p.1.1∧g p.1.2=p.1.2)).card =
   (Finset.univ.filter (fun p:Fin m × Fin m=>p.1< p.2∧g p.1=p.1∧g p.2=p.2)).card:=by
  refine card_bij (fun p _=>p.1)
   (fun p hp=>mem_filter.mpr ⟨mem_univ _,p.2,(mem_filter.mp hp).2⟩)
   (fun _ _ _ _ h=>Subtype.ext h)
   (fun p hp=>⟨⟨p,(mem_filter.mp hp).2.1⟩,
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.2⟩,rfl⟩)
 have h2:(Finset.univ.filter (fun p:S2 m=>g p.1.1=p.1.2∧g p.1.2=p.1.1)).card=c2C g:=by
  refine card_bij (fun p _=>p.1)
   (fun p hp=>mem_filter.mpr ⟨mem_univ _,p.2,(mem_filter.mp hp).2⟩)
   (fun _ _ _ _ h=>Subtype.ext h)
   (fun p hp=>⟨⟨p,(mem_filter.mp hp).2.1⟩,
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.2⟩,rfl⟩)
 rw [h1,h2,qaa]
def wC (m:ℕ):wn m →ₗ[ℂ] (Fin m→ ℂ) where
 toFun A i:=∑ j:Fin m,A.1 (i,j)
 map_add' A B:=by ext i;simp [sum_add_distrib]
 map_smul' c A:=by ext i;simp [← mul_sum]
def wD (m:ℕ):Submodule ℂ (Fin m × Fin m→ ℂ) where
 carrier:={A | (∀ i,A (i,i)=0)∧(∀ i j,A (i,j)=A (j,i))∧(∀ i,(∑ j:Fin m,A (i,j))=0)}
 add_mem':=fun {A B} ⟨h1,h2,h3⟩ ⟨h4,h5,h6⟩ =>
  ⟨fun i=>by simp [h1 i,h4 i],fun i j=>by simp [h2 i j,h5 i j],
   fun i=>by change (∑ j,(A (i,j)+B (i,j)))=0;rw [sum_add_distrib,h3 i,h6 i,add_zero]⟩
 zero_mem':=⟨fun _=>rfl,fun _ _=>rfl,fun _=>by simp⟩
 smul_mem':=fun c {A} ⟨h1,h2,h3⟩ =>
  ⟨fun i=>by simp [h1 i],fun i j=>by simp [h2 i j],
   fun i=>by change (∑ j,c*A (i,j))=0;rw [← mul_sum,h3 i,mul_zero]⟩
lemma qig (m:ℕ):qW (wk m) (wD m):=fun g A ⟨h1,h2,h3⟩ =>
 ⟨fun i=>h1 (g⁻¹ i),fun i j=>h2 (g⁻¹ i) (g⁻¹ j),fun i=>by
  change (∑ j:Fin m,A (g⁻¹ i,g⁻¹ j))=0
  rw [Equiv.sum_comp g⁻¹ (fun j=>A (g⁻¹ i,j))]
  exact h3 (g⁻¹ i)⟩
def qz (m:ℕ):Equiv.Perm (Fin m) →* Module.End ℂ (wD m) :=
 q6 (wk m) (wD m) (qig m)
lemma wE {m:ℕ} (hm:3≤ m) (g:Equiv.Perm (Fin m)) :
  q0 (qz m) g=(vi g:ℂ)*((vi g:ℂ) - 3)/2+(c2C g:ℂ):=by
 let ρS:=q6 (wk m) (wn m) (zD m)
 have hm1:((m:ℂ) - 1)≠0:=by
  have:((m - 1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  rwa [Nat.cast_sub (by omega:1≤ m),Nat.cast_one] at this
 have hm2:((m:ℂ) - 2)≠0:=by
  have:((m - 2:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  rwa [Nat.cast_sub (by omega:2≤ m),Nat.cast_ofNat] at this
 let invV:(Fin m→ ℂ)→ Fin m→ ℂ:=fun w i =>
  (w i - (∑ j:Fin m,w j)/(2*((m:ℂ) - 1)))/((m:ℂ) - 2)
 let liftS:(Fin m→ ℂ)→ Fin m × Fin m→ ℂ:=fun w p =>
  if p.1=p.2 then 0 else invV w p.1+invV w p.2
 have h6:∀ w:Fin m→ ℂ,(∑ j:Fin m,invV w j)=(∑ j:Fin m,w j)/(2*((m:ℂ) - 1)):=fun w=>by
  dsimp [invV]
  rw [← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [hm1,hm2];ring
 have h2:∀ w:Fin m→ ℂ,∀ i:Fin m,(∑ j:Fin m,liftS w (i,j))=w i:=fun w i=>by
  dsimp [liftS]
  have h7:(∑ j:Fin m,if i=j then (0:ℂ) else invV w i+invV w j) =
    (∑ j:Fin m,(invV w i+invV w j)) - (invV w i+invV w i):=by
   have h1:∀ j:Fin m,(if i=j then (0:ℂ) else invV w i+invV w j) =
      (invV w i+invV w j) - if j=i then invV w i+invV w i else 0:=fun j=>by
    by_cases h:i=j
    · subst h;simp
    · simp [h,Ne.symm h]
   simp_rw [h1,sum_sub_distrib];simp
  rw [h7,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
   nsmul_eq_mul,h6 w]
  dsimp [invV];field_simp [hm1,hm2];ring
 have h4:∀ w:Fin m→ ℂ,liftS w∈wn m:=fun w =>
  ⟨fun i=>by simp [liftS],fun i j=>by
   dsimp [liftS];by_cases h:i=j
   ·subst h;simp
   ·simp [h,Ne.symm h,add_comm]⟩
 have h5:∀ w₁ w₂:Fin m→ ℂ,liftS (w₁+w₂)=liftS w₁+liftS w₂:=fun w₁ w₂=>by
  ext ⟨i,j⟩
  dsimp [liftS,invV]
  simp only [Pi.add_apply,sum_add_distrib]
  split_ifs <;> ring
 have h0:∀ (c:ℂ) (w:Fin m→ ℂ),liftS (c•w)=c•liftS w:=fun c w=>by
  ext ⟨i,j⟩
  dsimp [liftS,invV]
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum]
  split_ifs <;> ring
 have h3:∀ (h:Equiv.Perm (Fin m)) (w:Fin m→ ℂ),
   liftS ((wH m) h w)=(wk m) h (liftS w):=fun h w=>by
  ext ⟨i,j⟩
  dsimp [liftS,invV,wH,wk]
  have h8:(∑ k:Fin m,w (h.symm k))=∑ k:Fin m,w k:=Equiv.sum_comp h.symm w
  rw [h8]
  have h9:i=j↔h.symm i=h.symm j:=⟨fun e=>congr_arg h.symm e,fun e=>h.symm.injective e⟩
  simp only [h9]
 let e:wn m ≃ₗ[ℂ] wD m × (Fin m→ ℂ) :=
  {
   toFun:=fun A =>
    (⟨A.1 - liftS (wC m A),
      ⟨fun i=>by simp [A.2.1 i,(h4 _).1 i],
       fun i j=>by simp [A.2.2 i j,(h4 _).2 i j],
       fun i=>by
        change (∑ j:Fin m,(A.1 (i,j) - liftS (wC m A) (i,j)))=0
        rw [sum_sub_distrib,h2];exact sub_self _⟩⟩,
     wC m A)
   invFun:=fun p =>
    ⟨p.1.1+liftS p.2,(wn m).add_mem ⟨p.1.2.1,p.1.2.2.1⟩ (h4 p.2)⟩
   map_add':=fun A B=>by
    apply Prod.ext
    · apply Subtype.ext;simp only [map_add,h5];ext x;simp;ring
    · exact map_add (wC m) A B
   map_smul':=fun c A=>by
    apply Prod.ext
    · apply Subtype.ext
      change (c•A.1) - liftS (wC m (c•A))=c•(A.1 - liftS (wC m A))
      rw [map_smul,h0,smul_sub]
    · exact map_smul (wC m) c A
   left_inv:=fun A=>by apply Subtype.ext;ext x;simp
   right_inv:=fun ⟨B,w⟩=>by
    have h10:wC m ⟨B.1+liftS w,(wn m).add_mem ⟨B.2.1,B.2.2.1⟩ (h4 w)⟩=w:=by
      ext i
      change (∑ j:Fin m,(B.1 (i,j)+liftS w (i,j)))=w i
      rw [sum_add_distrib,B.2.2.2 i,zero_add,h2]
    apply Prod.ext
    · apply Subtype.ext
      change (B.1+liftS w) - liftS (wC m ⟨B.1+liftS w,_⟩)=B.1
      rw [h10];ext x;simp
    · exact h10 }
 have he:∀ (h:Equiv.Perm (Fin m)) (A:wn m),
   e (ρS h A)=((qz m) h (e A).1,(wH m) h (e A).2):=fun h A=>by
  have h10:wC m (ρS h A)=(wH m) h (wC m A):=by
   ext i
   change (∑ j:Fin m,A.1 (h⁻¹ i,h⁻¹ j))=∑ j:Fin m,A.1 (h⁻¹ i,j)
   exact Equiv.sum_comp h⁻¹ (fun j=>A.1 (h⁻¹ i,j))
  apply Prod.ext
  ·apply Subtype.ext
   change (wk m) h A.1 - liftS (wC m (ρS h A))=(wk m) h (A.1 - liftS (wC m A))
   rw [h10,h3,map_sub]
  ·exact h10
 have htr:=qdt e he g
 rw [qhh,vH] at htr
 linear_combination -htr
lemma vo {m:ℕ} (hm:3≤ m):Module.finrank ℂ (wD m)=m*(m - 3)/2:=by
 have h1:=qdv (qz m)
 rw [wE hm,qgh,qjz] at h1
 have h2:((2*Module.finrank ℂ (wD m):ℕ):ℂ)=((m*(m - 3):ℕ):ℂ):=by
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hm];push_cast
  linear_combination -2*h1
 have h3:2*Module.finrank ℂ (wD m)=m*(m - 3):=Nat.cast_injective h2
 omega
def vY (m:ℕ):wN m →ₗ[ℂ] vd m where
 toFun A :=
  ⟨fun i=>∑ j:Fin m,A.1 (i,j),by
   change (∑ i:Fin m,∑ j:Fin m,A.1 (i,j))=0
   have h0:(∑ i:Fin m,∑ j:Fin m,A.1 (i,j))=-(∑ i:Fin m,∑ j:Fin m,A.1 (i,j)):=by
    conv_lhs=>rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun i _=>?_)
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun j _=>A.2 j i)
   have h2:(2:ℂ)*∑ i:Fin m,∑ j:Fin m,A.1 (i,j)=0:=by linear_combination h0
   exact (mul_eq_zero.mp h2).resolve_left two_ne_zero⟩
 map_add' A B:=Subtype.ext (by ext i;simp [sum_add_distrib])
 map_smul' c A:=Subtype.ext (by ext i;simp [← mul_sum])
def zw (m:ℕ):Submodule ℂ (Fin m × Fin m→ ℂ) where
 carrier:={A | (∀ i j,A (i,j)=-A (j,i))∧(∀ i,(∑ j:Fin m,A (i,j))=0)}
 add_mem':=fun {A B} ⟨h1,h2⟩ ⟨h3,h4⟩ =>
  ⟨fun i j=>by simp [h1 i j,h3 i j];ring,
   fun i=>by change (∑ j,(A (i,j)+B (i,j)))=0;rw [sum_add_distrib,h2 i,h4 i,add_zero]⟩
 zero_mem':=⟨fun _ _=>by simp,fun _=>by simp⟩
 smul_mem':=fun c {A} ⟨h1,h2⟩ =>
  ⟨fun i j=>by simp [h1 i j],
   fun i=>by change (∑ j,c*A (i,j))=0;rw [← mul_sum,h2 i,mul_zero]⟩
lemma qih (m:ℕ):qW (wk m) (zw m):=fun g A ⟨h1,h2⟩ =>
 ⟨fun i j=>h1 (g⁻¹ i) (g⁻¹ j),fun i=>by
  change (∑ j:Fin m,A (g⁻¹ i,g⁻¹ j))=0
  rw [Equiv.sum_comp g⁻¹ (fun j=>A (g⁻¹ i,j))]
  exact h2 (g⁻¹ i)⟩
def qD (m:ℕ):Equiv.Perm (Fin m) →* Module.End ℂ (zw m) :=
 q6 (wk m) (zw m) (qih m)
lemma wp {m:ℕ} (hm:2≤ m) (g:Equiv.Perm (Fin m)) :
  q0 (qD m) g=((vi g:ℂ) - 1)*((vi g:ℂ) - 2)/2 - (c2C g:ℂ):=by
 let ρK:=q6 (wk m) (wN m) (qae m)
 have hm0:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 let liftK:vd m→ Fin m × Fin m→ ℂ:=fun w p=>(w.1 p.1 - w.1 p.2)/(m:ℂ)
 have h1:∀ w:vd m,∀ i:Fin m,(∑ j:Fin m,liftK w (i,j))=w.1 i:=fun w i=>by
  dsimp [liftK]
  rw [← sum_div,sum_sub_distrib,sum_const,card_univ,
   Fintype.card_fin,nsmul_eq_mul,w.2,sub_zero,mul_div_cancel_left₀ _ hm0]
 have h3:∀ w:vd m,liftK w∈wN m:=fun w i j=>by
  dsimp [liftK];ring
 have h2:∀ w₁ w₂:vd m,liftK (w₁+w₂)=liftK w₁+liftK w₂:=fun w₁ w₂=>by
  ext ⟨i,j⟩
  change ((w₁.1 i+w₂.1 i) - (w₁.1 j+w₂.1 j))/(m:ℂ) =
   (w₁.1 i - w₁.1 j)/(m:ℂ)+(w₂.1 i - w₂.1 j)/(m:ℂ)
  ring
 have h0:∀ (c:ℂ) (w:vd m),liftK (c•w)=c•liftK w:=fun c w=>by
  ext ⟨i,j⟩
  change (c*w.1 i - c*w.1 j)/(m:ℂ)=c*((w.1 i - w.1 j)/(m:ℂ))
  ring
 have h4:∀ (h:Equiv.Perm (Fin m)) (w:vd m),
   liftK ((qK m) h w)=(wk m) h (liftK w):=fun h w=>by
  ext ⟨i,j⟩;rfl
 let e:wN m ≃ₗ[ℂ] zw m × vd m :=
  {
   toFun:=fun A =>
    (⟨A.1 - liftK (vY m A),
      ⟨fun i j=>by
        change A.1 (i,j) - liftK (vY m A) (i,j)=-(A.1 (j,i) - liftK (vY m A) (j,i))
        rw [A.2 i j,h3 _ i j];ring,
       fun i=>by
        change (∑ j:Fin m,(A.1 (i,j) - liftK (vY m A) (i,j)))=0
        rw [sum_sub_distrib,h1];exact sub_self _⟩⟩,
     vY m A)
   invFun:=fun p =>
    ⟨p.1.1+liftK p.2,(wN m).add_mem p.1.2.1 (h3 p.2)⟩
   map_add':=fun A B=>by
    apply Prod.ext
    · apply Subtype.ext;simp only [map_add,h2];ext x;simp;ring
    · exact map_add (vY m) A B
   map_smul':=fun c A=>by
    apply Prod.ext
    · apply Subtype.ext
      change (c•A.1) - liftK (vY m (c•A))=c•(A.1 - liftK (vY m A))
      rw [map_smul,h0,smul_sub]
    · exact map_smul (vY m) c A
   left_inv:=fun A=>by apply Subtype.ext;ext x;simp
   right_inv:=fun ⟨B,w⟩=>by
    have h5:vY m ⟨B.1+liftK w,(wN m).add_mem B.2.1 (h3 w)⟩=w:=by
      apply Subtype.ext;ext i
      change (∑ j:Fin m,(B.1 (i,j)+liftK w (i,j)))=w.1 i
      rw [sum_add_distrib,B.2.2 i,zero_add,h1]
    apply Prod.ext
    · apply Subtype.ext
      change (B.1+liftK w) - liftK (vY m ⟨B.1+liftK w,_⟩)=B.1
      rw [h5];ext x;simp
    · exact h5 }
 have he:∀ (h:Equiv.Perm (Fin m)) (A:wN m),
   e (ρK h A)=((qD m) h (e A).1,(qK m) h (e A).2):=fun h A=>by
  have h5:vY m (ρK h A)=(qK m) h (vY m A):=by
   apply Subtype.ext;ext i
   change (∑ j:Fin m,A.1 (h⁻¹ i,h⁻¹ j))=∑ j:Fin m,A.1 (h⁻¹ i,j)
   exact Equiv.sum_comp h⁻¹ (fun j=>A.1 (h⁻¹ i,j))
  apply Prod.ext
  ·apply Subtype.ext
   change (wk m) h A.1 - liftK (vY m (ρK h A))=(wk m) h (A.1 - liftK (vY m A))
   rw [h5,h4,map_sub]
  ·exact h5
 have htr:=qdt e he g
 rw [qhy,vN (by omega)] at htr
 linear_combination -htr
lemma wt {m:ℕ} (hm:2≤ m) :
  Module.finrank ℂ (zw m)=(m - 1)*(m - 2)/2:=by
 have h1:=qdv (qD m)
 rw [wp hm,qgh,qjz] at h1
 have h2:((2*Module.finrank ℂ (zw m):ℕ):ℂ)=(((m - 1)*(m - 2):ℕ):ℂ):=by
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega:1≤ m),Nat.cast_sub hm];push_cast
  linear_combination -2*h1
 have h3:2*Module.finrank ℂ (zw m)=(m - 1)*(m - 2):=Nat.cast_injective h2
 omega
lemma vA {m:ℕ} (hm:4≤ m) :
  qx (qz m)∧qx (qD m) ∧
   ¬ qj (qz m) (qD m) ∧
   ¬ qj (qz m) (vl m)∧¬ qj (qz m) (qK m) ∧
   ¬ qj (qD m) (vl m)∧¬ qj (qD m) (qK m):=by
 let χ₂:Equiv.Perm (Fin m)→ ℂ:=fun g=>(vi g:ℂ)*((vi g:ℂ) - 1)
 have hχ₂_eq:∀ g,χ₂ g=q0 (vl m) g+q0 (qK m) g+q0 (qK m) g +
   q0 (qz m) g+q0 (qD m) g:=fun g=>by
  rw [zk,vN (by omega),wE (by omega),wp (by omega)]
  dsimp [χ₂];ring
 have h19:ql χ₂ χ₂=7:=by
  unfold ql
  have h20:∀ g:Equiv.Perm (Fin m),χ₂ g*χ₂ g⁻¹=((vi g:ℂ)*((vi g:ℂ) - 1))^2:=by
   intro g
   have h24:IsConj g g⁻¹ :=
    Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv g).symm
   rw [isConj_iff] at h24;obtain ⟨c,hc⟩:=h24
   have h28:vi g⁻¹=vi g:=by
    have h1:=wx (wH m) c g
    rw [hc,vH,vH] at h1
    exact Nat.cast_injective h1
   dsimp [χ₂];rw [h28,sq]
  simp_rw [h20,qhg hm]
  rw [Fintype.card_perm,Fintype.card_fin]
  have hf:(m.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hf]
 obtain ⟨ks,Ws,hWs,hWs_irr,hWs_ch,hWs_dim⟩:=qT (qz m)
 obtain ⟨ka,Wa,hWa,hWa_irr,hWa_ch,hWa_dim⟩:=qT (qD m)
 have h12:1≤ ks:=by
  by_contra h0;have h31:ks=0:=by omega
  subst h31;simp only [Finset.univ_eq_empty,Finset.sum_empty] at hWs_dim
  have hfr:=vo (m:=m) (by omega)
  rw [hfr] at hWs_dim
  have h4:4*1≤ m*(m - 3):=Nat.mul_le_mul hm (by omega)
  omega
 have h10:1≤ ka:=by
  by_contra h0;have h29:ka=0:=by omega
  subst h29;simp only [Finset.univ_eq_empty,Finset.sum_empty] at hWa_dim
  have hfr:=wt (m:=m) (by omega)
  rw [hfr] at hWa_dim
  have h6:3*2≤ (m - 1)*(m - 2):=Nat.mul_le_mul (by omega) (by omega)
  omega
 have h2:¬ qj (vl m) (qK m):=by
  intro h;obtain ⟨e,_⟩:=h
  have h1:=e.finrank_eq
  rw [Module.finrank_self,zL (by omega)] at h1;omega
 obtain ⟨mt_s,hmt_s,_⟩:=qM (qz m) (vs m)
 obtain ⟨mt_a,hmt_a,_⟩:=qM (qD m) (vs m)
 obtain ⟨ms_s,hms_s,_⟩:=qM (qz m) (vf (by omega))
 obtain ⟨ms_a,hms_a,_⟩:=qM (qD m) (vf (by omega))
 have h3:∀ {V₁ V₂:Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
   [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
   (ρ₁:Equiv.Perm (Fin m) →* Module.End ℂ V₁) (ρ₂:Equiv.Perm (Fin m) →* Module.End ℂ V₂),
   ∃ n:ℕ,ql (q0 ρ₁) (q0 ρ₂)=(n:ℂ):=by
  intro V₁ V₂ _ _ _ _ _ _ ρ₁ ρ₂
  obtain ⟨k₁,W₁,hW₁,hW₁_irr,hW₁_ch,_⟩:=qT ρ₁
  obtain ⟨k₂,W₂,hW₂,hW₂_irr,hW₂_ch,_⟩:=qT ρ₂
  have h30:ql (q0 ρ₁) (q0 ρ₂) =
    ∑ i:Fin k₁,∑ j:Fin k₂,
     if qj (q6 ρ₁ (W₁ i) (hW₁ i)) (q6 ρ₂ (W₂ j) (hW₂ j)) then (1:ℂ) else 0:=by
   unfold ql
   have hm1:∀ g,q0 ρ₁ g*q0 ρ₂ g⁻¹ =
     ∑ i:Fin k₁,∑ j:Fin k₂,
      q0 (q6 ρ₁ (W₁ i) (hW₁ i)) g*q0 (q6 ρ₂ (W₂ j) (hW₂ j)) g⁻¹:=fun g=>by
    rw [hW₁_ch g,hW₂_ch g⁻¹,sum_mul]
    exact sum_congr rfl (fun i _=>mul_sum _ _ _)
   simp_rw [hm1]
   rw [sum_comm,sum_congr rfl (fun i _=>sum_comm),mul_sum]
   refine sum_congr rfl (fun i _=>?_)
   rw [mul_sum]
   refine sum_congr rfl (fun j _=>?_)
   change ql (q0 (q6 ρ₁ (W₁ i) (hW₁ i))) (q0 (q6 ρ₂ (W₂ j) (hW₂ j)))=_
   split_ifs with heq
   ·rw [qq heq,qr (hW₂_irr j)]
   ·exact qv (hW₂_irr j) (hW₁_irr i) (fun h=>heq (qk h))
  rw [h30]
  refine ⟨∑ i:Fin k₁,(Finset.univ.filter (fun j:Fin k₂ =>
   qj (q6 ρ₁ (W₁ i) (hW₁ i)) (q6 ρ₂ (W₂ j) (hW₂ j)))).card,?_⟩
  push_cast
  exact sum_congr rfl (fun i _=>by rw [Finset.sum_boole])
 obtain ⟨nss,hnss⟩:=h3 (qz m) (qz m)
 obtain ⟨naa,hnaa⟩:=h3 (qD m) (qD m)
 obtain ⟨nsa,hnsa⟩:=h3 (qz m) (qD m)
 have h9:1≤ nss:=by
  have h1:=qM (qz m) (hWs_irr ⟨0,h12⟩)
  obtain ⟨m0,hm0,hiff⟩:=h1
  have h11:0< m0:=hiff.mpr ⟨Ws ⟨0,h12⟩,hWs ⟨0,h12⟩,qdp _⟩
  have h5:(m0:ℕ)≤ nss:=by
   have h30:ql (q0 (qz m)) (q0 (qz m)) =
     ∑ i:Fin ks,ql (q0 (qz m)) (q0 (q6 (qz m) (Ws i) (hWs i))):=by
    unfold ql
    have h32:∀ g,q0 (qz m) g*q0 (qz m) g⁻¹ =
      ∑ i:Fin ks,q0 (qz m) g*q0 (q6 (qz m) (Ws i) (hWs i)) g⁻¹:=fun g=>by
     rw [hWs_ch g⁻¹,mul_sum]
    simp_rw [h32];rw [sum_comm,mul_sum]
   have hre:=congr_arg Complex.re (hnss.symm.trans h30)
   rw [Complex.natCast_re,Complex.re_sum] at hre
   have h8:∀ i:Fin ks,0≤ (ql (q0 (qz m)) (q0 (q6 (qz m) (Ws i) (hWs i)))).re:=fun i=>by
    obtain ⟨mi,hmi,_⟩:=qM (qz m) (hWs_irr i)
    rw [hmi,Complex.natCast_re];exact Nat.cast_nonneg mi
   have hle:=Finset.single_le_sum (fun i _=>h8 i) (mem_univ (⟨0,h12⟩:Fin ks))
   rw [hm0,Complex.natCast_re,← hre] at hle
   exact_mod_cast hle
  omega
 have h7:1≤ naa:=by
  obtain ⟨m0,hm0,hiff⟩:=qM (qD m) (hWa_irr ⟨0,h10⟩)
  have h11:0< m0:=hiff.mpr ⟨Wa ⟨0,h10⟩,hWa ⟨0,h10⟩,qdp _⟩
  have h5:m0≤ naa:=by
   have h30:ql (q0 (qD m)) (q0 (qD m)) =
     ∑ i:Fin ka,ql (q0 (qD m)) (q0 (q6 (qD m) (Wa i) (hWa i))):=by
    unfold ql
    have h32:∀ g,q0 (qD m) g*q0 (qD m) g⁻¹ =
      ∑ i:Fin ka,q0 (qD m) g*q0 (q6 (qD m) (Wa i) (hWa i)) g⁻¹:=fun g=>by
     rw [hWa_ch g⁻¹,mul_sum]
    simp_rw [h32];rw [sum_comm,mul_sum]
   have hre:=congr_arg Complex.re (hnaa.symm.trans h30)
   rw [Complex.natCast_re,Complex.re_sum] at hre
   have h8:∀ i:Fin ka,0≤ (ql (q0 (qD m)) (q0 (q6 (qD m) (Wa i) (hWa i)))).re:=fun i=>by
    obtain ⟨mi,hmi,_⟩:=qM (qD m) (hWa_irr i)
    rw [hmi,Complex.natCast_re];exact Nat.cast_nonneg mi
   have hle:=Finset.single_le_sum (fun i _=>h8 i) (mem_univ (⟨0,h10⟩:Fin ka))
   rw [hm0,Complex.natCast_re,← hre] at hle
   exact_mod_cast hle
  omega
 have h25:(7:ℂ)=5+2*((mt_s:ℂ)+(mt_a:ℂ))+4*((ms_s:ℂ)+(ms_a:ℂ)) +
   (nss:ℂ)+2*(nsa:ℂ)+(naa:ℂ):=by
  rw [← h19]
  have h27:χ₂=fun g=>(q0 (vl m) g+(q0 (qK m) g+q0 (qK m) g)) +
    (q0 (qz m) g+q0 (qD m) g):=funext (fun g=>by rw [hχ₂_eq g];ring)
  rw [h27]
  simp only [vm,wj,
   qr (vs m),qr (vf (by omega:2≤ m)),
   qv (vs m) (vf (by omega:2≤ m)) h2,
   qv (vf (by omega:2≤ m)) (vs m)
    (fun h=>h2 (qk h)),
   wM (q0 (vl m)) (q0 (qz m)),
   wM (q0 (vl m)) (q0 (qD m)),
   wM (q0 (qK m)) (q0 (qz m)),
   wM (q0 (qK m)) (q0 (qD m)),
   wM (q0 (qD m)) (q0 (qz m)),
   hmt_s,hmt_a,hms_s,hms_a,hnss,hnaa,hnsa]
  ring
 have h26:7=5+2*(mt_s+mt_a)+4*(ms_s+ms_a)+nss+2*nsa+naa:=by
  have h':((7:ℕ):ℂ)=((5+2*(mt_s+mt_a)+4*(ms_s+ms_a)+nss+2*nsa+naa:ℕ):ℂ):=by
   push_cast;exact h25
  exact Nat.cast_injective h'
 have h22:nss=1:=by omega
 have h23:naa=1:=by omega
 have h21:nsa=0:=by omega
 have h13:mt_s=0:=by omega
 have h18:mt_a=0:=by omega
 have h14:ms_s=0:=by omega
 have h17:ms_a=0:=by omega
 have h15:qx (qz m):=ze _ (by rw [hnss,h22];simp)
 have h16:qx (qD m):=ze _ (by rw [hnaa,h23];simp)
 refine ⟨h15,h16,?_,?_,?_,?_,?_⟩
 ·intro h;rw [qq h,qr h16,h21] at hnsa;norm_num at hnsa
 ·intro h;rw [qq h,qr (vs m),h13] at hmt_s;norm_num at hmt_s
 ·intro h;rw [qq h,qr (vf (by omega)),h14] at hms_s;norm_num at hms_s
 ·intro h;rw [qq h,qr (vs m),h18] at hmt_a;norm_num at hmt_a
 ·intro h;rw [qq h,qr (vf (by omega)),h17] at hms_a;norm_num at hms_a
noncomputable def qd {m:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V]
  (ρ:Equiv.Perm (Fin m) →* Module.End ℂ V):Module.End ℂ V :=
 ∑ p:S2 m,ρ (Equiv.swap p.1.1 p.1.2)
lemma zG {m:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V]
  (ρ:Equiv.Perm (Fin m) →* Module.End ℂ V) (g:Equiv.Perm (Fin m)) (v:V) :
  qd ρ (ρ g v)=ρ g (qd ρ v):=by
 dsimp [qd]
 simp only [LinearMap.sum_apply,map_sum]
 let e:S2 m≃S2 m :=
  {
   toFun:=fun p=>⟨(min (g p.1.1) (g p.1.2),max (g p.1.1) (g p.1.2)),
    lt_of_le_of_ne (min_le_max) (fun h=>ne_of_lt p.2 (g.injective (by
     rcases le_total (g p.1.1) (g p.1.2) with hle | hle
     ·simpa [min_eq_left hle,max_eq_right hle] using h
     ·simpa [min_eq_right hle,max_eq_left hle] using h.symm)))⟩
   invFun:=fun p=>⟨(min (g⁻¹ p.1.1) (g⁻¹ p.1.2),max (g⁻¹ p.1.1) (g⁻¹ p.1.2)),
    lt_of_le_of_ne (min_le_max) (fun h=>ne_of_lt p.2 (g⁻¹.injective (by
     rcases le_total (g⁻¹ p.1.1) (g⁻¹ p.1.2) with hle | hle
     ·simpa [min_eq_left hle,max_eq_right hle] using h
     ·simpa [min_eq_right hle,max_eq_left hle] using h.symm)))⟩
   left_inv:=fun ⟨⟨i,j⟩,hij⟩=>Subtype.ext (by
    rcases le_total (g i) (g j) with hle | hle
    ·simp [min_eq_left hle,max_eq_right hle,min_eq_left (le_of_lt hij),max_eq_right (le_of_lt hij)]
    ·simp [min_eq_right hle,max_eq_left hle,min_eq_right (le_of_lt hij),max_eq_left (le_of_lt hij)])
   right_inv:=fun ⟨⟨i,j⟩,hij⟩=>Subtype.ext (by
    rcases le_total (g.symm i) (g.symm j) with hle | hle
    ·simp [min_eq_left hle,max_eq_right hle,min_eq_left (le_of_lt hij),max_eq_right (le_of_lt hij)]
    ·simp [min_eq_right hle,max_eq_left hle,min_eq_right (le_of_lt hij),max_eq_left (le_of_lt hij)]) }
 rw [← Equiv.sum_comp e]
 refine sum_congr rfl (fun p _=>?_)
 have h0:Equiv.swap (e p).1.1 (e p).1.2=g*Equiv.swap p.1.1 p.1.2*g⁻¹:=by
  have h1:Equiv.swap (e p).1.1 (e p).1.2=Equiv.swap (g p.1.1) (g p.1.2):=by
   dsimp [e]
   rcases le_total (g p.1.1) (g p.1.2) with hle | hle
   ·rw [min_eq_left hle,max_eq_right hle]
   ·rw [min_eq_right hle,max_eq_left hle,Equiv.swap_comm]
  rw [h1]
  ext x
  simp only [Equiv.Perm.coe_mul,Function.comp_apply]
  by_cases hx1:x=g p.1.1
  ·subst hx1;simp
  ·by_cases hx2:x=g p.1.2
   ·subst hx2;simp
   ·have h1':g⁻¹ x≠p.1.1:=fun h=>hx1 ((qC g x p.1.1).mp h).symm
    have h2':g⁻¹ x≠p.1.2:=fun h=>hx2 ((qC g x p.1.2).mp h).symm
    rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2,Equiv.swap_apply_of_ne_of_ne h1' h2']
    exact congr_arg Fin.val ((qC g x (g⁻¹ x)).mp rfl).symm
 change (ρ (Equiv.swap (e p).1.1 (e p).1.2)*ρ g) v=(ρ g*ρ (Equiv.swap p.1.1 p.1.2)) v
 rw [← map_mul,← map_mul,h0,inv_mul_cancel_right]
lemma qka (m:ℕ):Fintype.card (S2 m)=m*(m - 1)/2:=by
 have h:=qaa (1:Equiv.Perm (Fin m))
 rw [qgh] at h
 have h0:Fintype.card (S2 m) =
   (Finset.univ.filter (fun p:Fin m × Fin m=>p.1< p.2∧(1:Equiv.Perm (Fin m)) p.1=p.1 ∧
    (1:Equiv.Perm (Fin m)) p.2=p.2)).card:=by
  rw [← card_univ]
  refine card_bij (fun p _=>p.1)
   (fun p _=>mem_filter.mpr ⟨mem_univ _,p.2,rfl,rfl⟩)
   (fun _ _ _ _ heq=>Subtype.ext heq)
   (fun p hp=>⟨⟨p,(mem_filter.mp hp).2.1⟩,mem_univ _,rfl⟩)
 rw [← h0] at h
 have h2:((2*Fintype.card (S2 m):ℕ):ℂ)=((m*(m - 1):ℕ):ℂ):=by
  cases m with
  | zero=>simp at h ⊢
  | succ n=>push_cast at h ⊢;linear_combination 2*h
 have h3:2*Fintype.card (S2 m)=m*(m - 1):=Nat.cast_injective h2
 omega
lemma zl {m:ℕ} {a b:Fin m} (hab:a≠b) :
  (Equiv.swap a b).cycleType={2}:=by
 rw [(Equiv.Perm.isCycle_swap hab).cycleType,Equiv.Perm.card_support_swap hab]
lemma zq {m:ℕ} (hm:2≤ m) {V:Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ:Equiv.Perm (Fin m) →* Module.End ℂ V} (hρ:qx ρ) :
  qd ρ =
   (((m*(m - 1)/2:ℕ):ℂ)*q0 ρ (Equiv.swap ⟨0,by omega⟩ ⟨1,by omega⟩) /
    (Module.finrank ℂ V:ℂ))•LinearMap.id:=by
 obtain ⟨c,hc⟩:=qcc hρ (qd ρ) (zG ρ)
 have h1:LinearMap.trace ℂ V (qd ρ)=c*(Module.finrank ℂ V:ℂ):=by
  rw [hc,map_smul,LinearMap.trace_id,smul_eq_mul]
 have h2:LinearMap.trace ℂ V (qd ρ) =
   ((m*(m - 1)/2:ℕ):ℂ)*q0 ρ (Equiv.swap ⟨0,by omega⟩ ⟨1,by omega⟩):=by
  dsimp [qd];rw [map_sum]
  have hm0:0< m:=by omega
  have hm1:1< m:=by omega
  have h0:∀ p:S2 m,LinearMap.trace ℂ V (ρ (Equiv.swap p.1.1 p.1.2)) =
    q0 ρ (Equiv.swap ⟨0,hm0⟩ ⟨1,hm1⟩):=fun p=>by
   have hc0:IsConj (Equiv.swap (⟨0,hm0⟩:Fin m) ⟨1,hm1⟩) (Equiv.swap p.1.1 p.1.2):=by
    rw [Equiv.Perm.isConj_iff_cycleType_eq,
     zl (by intro h;have:=congr_arg Fin.val h;simp at this),
     zl (ne_of_lt p.2)]
   rw [isConj_iff] at hc0;obtain ⟨u,hu⟩:=hc0
   change q0 ρ (Equiv.swap p.1.1 p.1.2)=_
   rw [← hu,wx]
  simp_rw [h0]
  rw [sum_const,card_univ,qka,nsmul_eq_mul]
 have hd:(Module.finrank ℂ V:ℂ)≠0 :=
  Nat.cast_ne_zero.mpr (Module.finrank_pos_iff.mpr hρ.1).ne'
 rw [hc];congr 1
 rw [eq_div_iff hd,← h1,h2]
lemma qE {m:ℕ} {V₁ V₂:Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  {ρ₁:Equiv.Perm (Fin m) →* Module.End ℂ V₁} {ρ₂:Equiv.Perm (Fin m) →* Module.End ℂ V₂}
  (h:qj ρ₁ ρ₂) {c:ℂ} (hc:qd ρ₁=c•LinearMap.id) :
  qd ρ₂=c•LinearMap.id:=by
 obtain ⟨e,he⟩:=h
 ext v
 have h1:qd ρ₂ v=e (qd ρ₁ (e.symm v)):=by
  dsimp [qd]
  simp only [LinearMap.sum_apply,map_sum]
  refine sum_congr rfl (fun p _=>?_)
  rw [he _ (e.symm v),e.apply_symm_apply]
 rw [h1,hc]
 simp
lemma vx {m:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V]
  (ρ:Equiv.Perm (Fin m) →* Module.End ℂ V) :
  qd (qo ρ)=-qd ρ:=by
 ext v
 dsimp [qd,qo]
 simp only [LinearMap.sum_apply,LinearMap.neg_apply,LinearMap.smul_apply,← sum_neg_distrib]
 refine sum_congr rfl (fun p _=>?_)
 rw [qjf (ne_of_lt p.2),neg_one_smul]
lemma zE (m:ℕ):qd (vl m)=((m*(m - 1)/2:ℕ):ℂ)•LinearMap.id:=by
 ext x;dsimp [qd,vl]
 simp [sum_const,qka]
lemma qby (m:ℕ):qd (zv m)=-((m*(m - 1)/2:ℕ):ℂ)•LinearMap.id:=by
 have h:zv m=qo (vl m):=by ext g x;simp [zv,qo,vl]
 rw [h,vx,zE,neg_smul]
lemma vK {m:ℕ} (hm:3≤ m) :
  qd (qK m)=((m:ℂ)*((m:ℂ) - 3)/2)•LinearMap.id:=by
 rw [zq (by omega) (vf (by omega))]
 rw [vN (by omega),qet (by intro h;have:=congr_arg Fin.val h;simp at this),
  zL (by omega)]
 congr 1
 have h2:(2:ℂ)*((m*(m - 1)/2:ℕ):ℂ)=(m:ℂ)*((m:ℂ) - 1):=by
  have h1:2 ∣ m*(m - 1):=by
   rcases Nat.even_or_odd m with ⟨k,rfl⟩ | ⟨k,rfl⟩
   ·exact ⟨k*(k+k - 1),by ring⟩
   ·refine ⟨(2*k+1)*k,?_⟩;rw [Nat.add_sub_cancel];ring
  have h3:2*(m*(m - 1)/2)=m*(m - 1):=Nat.mul_div_cancel' h1
  have h0:((2*(m*(m - 1)/2):ℕ):ℂ)=((m*(m - 1):ℕ):ℂ):=congr_arg Nat.cast h3
  push_cast at h0;rw [Nat.cast_sub (by omega:1≤ m)] at h0;simpa using h0
 have hm1:((m - 1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 rw [Nat.cast_sub (by omega:2≤ m),Nat.cast_sub (by omega:1≤ m)] at *
 field_simp [hm1]
 linear_combination ((m:ℂ) - 3)*h2
lemma wu {m:ℕ} (hm:4≤ m) :
  qd (qz m)=(((m:ℂ) - 1)*((m:ℂ) - 4)/2)•LinearMap.id:=by
 rw [zq (by omega) (vA hm).1]
 rw [wE (by omega),qet (by intro h;have:=congr_arg Fin.val h;simp at this),
  qhx (by intro h;have:=congr_arg Fin.val h;simp at this),vo (by omega)]
 congr 1
 have h2a:(2:ℂ)*((m*(m - 1)/2:ℕ):ℂ)=(m:ℂ)*((m:ℂ) - 1):=by
  have h1:2 ∣ m*(m - 1):=by
   rcases Nat.even_or_odd m with ⟨k,rfl⟩ | ⟨k,rfl⟩
   ·exact ⟨k*(k+k - 1),by ring⟩
   ·refine ⟨(2*k+1)*k,?_⟩;rw [Nat.add_sub_cancel];ring
  have h0:((2*(m*(m - 1)/2):ℕ):ℂ)=((m*(m - 1):ℕ):ℂ) :=
   congr_arg Nat.cast (Nat.mul_div_cancel' h1)
  push_cast at h0;rw [Nat.cast_sub (by omega:1≤ m)] at h0;simpa using h0
 have h2b:(2:ℂ)*((m*(m - 3)/2:ℕ):ℂ)=(m:ℂ)*((m:ℂ) - 3):=by
  have h1:2 ∣ m*(m - 3):=by
   rcases Nat.even_or_odd m with ⟨k,rfl⟩ | ⟨k,rfl⟩
   ·exact ⟨k*(k+k - 3),by ring⟩
   ·refine ⟨(2*k+1)*(k - 1),?_⟩
    have h2:2*k+1 - 3=2*(k - 1):=by omega
    rw [h2];ring
  have h0:((2*(m*(m - 3)/2):ℕ):ℂ)=((m*(m - 3):ℕ):ℂ) :=
   congr_arg Nat.cast (Nat.mul_div_cancel' h1)
  push_cast at h0;rw [Nat.cast_sub (by omega:3≤ m)] at h0;simpa using h0
 have hd0:((m*(m - 3)/2:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (by
  have:4*1≤ m*(m - 3):=Nat.mul_le_mul hm (by omega)
  omega)
 rw [Nat.cast_sub (by omega:2≤ m)]
 rw [div_eq_iff hd0]
 have h4:(4:ℂ)*(((m:ℂ) - 1)*((m:ℂ) - 4)/2*((m*(m - 3)/2:ℕ):ℂ)) =
   (4:ℂ)*(((m*(m - 1)/2:ℕ):ℂ)*(((m:ℂ) - 2)*((m:ℂ) - 2 - 3)/2+1)):=by
  linear_combination (((m:ℂ) - 1)*((m:ℂ) - 4))*h2b -
   (((m:ℂ) - 2)*((m:ℂ) - 5)+2)*h2a
 linear_combination -h4/4
lemma zi {m:ℕ} (hm:4≤ m) :
  qd (qD m)=((m:ℂ)*((m:ℂ) - 5)/2)•LinearMap.id:=by
 rw [zq (by omega) (vA hm).2.1]
 rw [wp (by omega),qet (by intro h;have:=congr_arg Fin.val h;simp at this),
  qhx (by intro h;have:=congr_arg Fin.val h;simp at this),wt (by omega)]
 congr 1
 have h2a:(2:ℂ)*((m*(m - 1)/2:ℕ):ℂ)=(m:ℂ)*((m:ℂ) - 1):=by
  have h3:2 ∣ m*(m - 1):=by
   rcases Nat.even_or_odd m with ⟨k,rfl⟩ | ⟨k,rfl⟩
   ·exact ⟨k*(k+k - 1),by ring⟩
   ·refine ⟨(2*k+1)*k,?_⟩;rw [Nat.add_sub_cancel];ring
  have h2:((2*(m*(m - 1)/2):ℕ):ℂ)=((m*(m - 1):ℕ):ℂ) :=
   congr_arg Nat.cast (Nat.mul_div_cancel' h3)
  push_cast at h2;rw [Nat.cast_sub (by omega:1≤ m)] at h2;simpa using h2
 have h2b:(2:ℂ)*(((m - 1)*(m - 2)/2:ℕ):ℂ)=((m:ℂ) - 1)*((m:ℂ) - 2):=by
  have h3:2 ∣ (m - 1)*(m - 2):=by
   rcases Nat.even_or_odd m with ⟨k,rfl⟩ | ⟨k,rfl⟩
   ·refine ⟨(k+k - 1)*(k - 1),?_⟩
    have h5:k+k - 2=2*(k - 1):=by omega
    rw [h5];ring
   ·refine ⟨k*(2*k - 1),?_⟩
    have h0:2*k+1 - 1=2*k:=by omega
    have h1:2*k+1 - 2=2*k - 1:=by omega
    rw [h0,h1];ring
  have h2:((2*((m - 1)*(m - 2)/2):ℕ):ℂ)=(((m - 1)*(m - 2):ℕ):ℂ) :=
   congr_arg Nat.cast (Nat.mul_div_cancel' h3)
  push_cast at h2
  rw [Nat.cast_sub (by omega:1≤ m),Nat.cast_sub (by omega:2≤ m)] at h2
  simpa using h2
 have hd0:(((m - 1)*(m - 2)/2:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (by
  have:3*2≤ (m - 1)*(m - 2):=Nat.mul_le_mul (by omega) (by omega)
  omega)
 rw [Nat.cast_sub (by omega:2≤ m)]
 rw [div_eq_iff hd0]
 have h4:(4:ℂ)*((m:ℂ)*((m:ℂ) - 5)/2*(((m - 1)*(m - 2)/2:ℕ):ℂ)) =
   (4:ℂ)*(((m*(m - 1)/2:ℕ):ℂ)*(((m:ℂ) - 2 - 1)*((m:ℂ) - 2 - 2)/2 - 1)):=by
  linear_combination ((m:ℂ)*((m:ℂ) - 5))*h2b -
   (((m:ℂ) - 3)*((m:ℂ) - 4) - 2)*h2a
 linear_combination -h4/4
lemma qhi {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:Equiv.Perm (Fin 4) →* Module.End ℂ V) (hρ:qx ρ) :
  qd ρ=(6:ℂ)•LinearMap.id∨qd ρ=(-6:ℂ)•LinearMap.id ∨
  qd ρ=(2:ℂ)•LinearMap.id∨qd ρ=(-2:ℂ)•LinearMap.id ∨
  qd ρ=(0:ℂ)•LinearMap.id:=by
 let Vs:Fin 5→ Type:=fun i=>match i with
  | ⟨0,_⟩=>ℂ | ⟨1,_⟩=>ℂ | ⟨2,_⟩=>vd 4 | ⟨3,_⟩=>vd 4 | ⟨4,_⟩=>wD 4
 letI:∀ i:Fin 5,AddCommGroup (Vs i):=fun i=>by
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩=>dsimp [Vs];infer_instance
 letI:∀ i:Fin 5,Module ℂ (Vs i):=fun i=>by
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩=>dsimp [Vs];infer_instance
 letI:∀ i:Fin 5,FiniteDimensional ℂ (Vs i):=fun i=>by
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩=>dsimp [Vs];infer_instance
 let ρs:∀ i:Fin 5,Equiv.Perm (Fin 4) →* Module.End ℂ (Vs i):=fun i =>
  match i with
  | ⟨0,_⟩=>vl 4
  | ⟨1,_⟩=>zv 4
  | ⟨2,_⟩=>qK 4
  | ⟨3,_⟩=>qo (qK 4)
  | ⟨4,_⟩=>qz 4
 have h4:∀ i:Fin 5,qx (ρs i):=fun i=>by
  fin_cases i
  ·exact vs 4
  ·exact qfs 4
  ·exact vf (by omega)
  ·exact qB (vf (by omega))
  ·exact (vA (by omega)).1
 have hsc:∀ i:Fin 5,qd (ρs i) =
   ((![(6:ℤ),-6,2,-2,0] i:ℤ):ℂ)•LinearMap.id:=fun i=>by
  fin_cases i
  ·simpa [ρs] using zE 4
  ·simpa [ρs] using qby 4
  ·convert vK (m:=4) (by omega) using 2;norm_num
  ·rw [show ρs 3=qo (qK 4) from rfl,vx,vK (by omega),
    ← neg_smul]
   congr 1;norm_num
  ·convert wu (m:=4) (by omega) using 2;norm_num
 have hpw:∀ i j:Fin 5,i≠j→ ¬ qj (ρs i) (ρs j):=fun i j hij heq=>by
  have h1:=qE heq (hsc i)
  rw [hsc j] at h1
  haveI:=(h4 j).1
  obtain ⟨v,hv⟩:=exists_ne (0:Vs j)
  have h2:(((![(6:ℤ),-6,2,-2,0] i:ℤ):ℂ) - ((![(6:ℤ),-6,2,-2,0] j:ℤ):ℂ))•v=0:=by
   rw [sub_smul,sub_eq_zero]
   exact (congr_arg (fun f:Module.End ℂ (Vs j)=>f v) h1).symm
  have h3:![(6:ℤ),-6,2,-2,0] i=![(6:ℤ),-6,2,-2,0] j :=
   Int.cast_injective (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv))
  have h5:∀ a b:Fin 5,![(6:ℤ),-6,2,-2,0] a=![(6:ℤ),-6,2,-2,0] b→ a=b:=by
   decide
  exact hij (h5 i j h3)
 have h0:(∑ i:Fin 5,(Module.finrank ℂ (Vs i))^2)=Fintype.card (Equiv.Perm (Fin 4)):=by
  rw [Fin.sum_univ_five,Fintype.card_perm,Fintype.card_fin]
  change (Module.finrank ℂ ℂ)^2+(Module.finrank ℂ ℂ)^2 +
   (Module.finrank ℂ (vd 4))^2+(Module.finrank ℂ (vd 4))^2 +
   (Module.finrank ℂ (wD 4))^2=Nat.factorial 4
  rw [Module.finrank_self,zL (by omega),vo (by omega)]
  decide
 obtain ⟨i,hi⟩:=zC ρs h4 hpw h0 ρ hρ
 have h1:=qE (qk hi) (hsc i)
 fin_cases i <;> simp_all
lemma zs {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:Equiv.Perm (Fin 5) →* Module.End ℂ V) (hρ:qx ρ) :
  qj ρ (vl 5)∨qj ρ (zv 5) ∨
  qj ρ (qK 5)∨qj ρ (qo (qK 5)) ∨
  qj ρ (qz 5)∨qj ρ (qo (qz 5)) ∨
  qj ρ (qD 5):=by
 let Vs:Fin 7→ Type:=fun i=>match i with
  | ⟨0,_⟩=>ℂ | ⟨1,_⟩=>ℂ | ⟨2,_⟩=>vd 5 | ⟨3,_⟩=>vd 5
  | ⟨4,_⟩=>wD 5 | ⟨5,_⟩=>wD 5 | ⟨6,_⟩=>zw 5
 letI:∀ i:Fin 7,AddCommGroup (Vs i):=fun i=>by
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩=>dsimp [Vs];infer_instance
 letI:∀ i:Fin 7,Module ℂ (Vs i):=fun i=>by
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩=>dsimp [Vs];infer_instance
 letI:∀ i:Fin 7,FiniteDimensional ℂ (Vs i):=fun i=>by
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩=>dsimp [Vs];infer_instance
 let ρs:∀ i:Fin 7,Equiv.Perm (Fin 5) →* Module.End ℂ (Vs i):=fun i =>
  match i with
  | ⟨0,_⟩=>vl 5
  | ⟨1,_⟩=>zv 5
  | ⟨2,_⟩=>qK 5
  | ⟨3,_⟩=>qo (qK 5)
  | ⟨4,_⟩=>qz 5
  | ⟨5,_⟩=>qo (qz 5)
  | ⟨6,_⟩=>qD 5
 have h4:∀ i:Fin 7,qx (ρs i):=fun i=>by
  fin_cases i
  ·exact vs 5
  ·exact qfs 5
  ·exact vf (by omega)
  ·exact qB (vf (by omega))
  ·exact (vA (by omega)).1
  ·exact qB (vA (by omega)).1
  ·exact (vA (by omega)).2.1
 have hsc:∀ i:Fin 7,qd (ρs i) =
   ((![(10:ℤ),-10,5,-5,2,-2,0] i:ℤ):ℂ)•LinearMap.id:=fun i=>by
  fin_cases i
  ·simpa [ρs] using zE 5
  ·simpa [ρs] using qby 5
  ·convert vK (m:=5) (by omega) using 2;norm_num
  ·rw [show ρs 3=qo (qK 5) from rfl,vx,vK (by omega),
    ← neg_smul]
   congr 1;norm_num
  ·convert wu (m:=5) (by omega) using 2;norm_num
  ·rw [show ρs 5=qo (qz 5) from rfl,vx,wu (by omega),
    ← neg_smul]
   congr 1;norm_num
  ·convert zi (m:=5) (by omega) using 2;norm_num
 have hpw:∀ i j:Fin 7,i≠j→ ¬ qj (ρs i) (ρs j):=fun i j hij heq=>by
  have h1:=qE heq (hsc i)
  rw [hsc j] at h1
  haveI:=(h4 j).1
  obtain ⟨v,hv⟩:=exists_ne (0:Vs j)
  have h2:(((![(10:ℤ),-10,5,-5,2,-2,0] i:ℤ):ℂ) -
    ((![(10:ℤ),-10,5,-5,2,-2,0] j:ℤ):ℂ))•v=0:=by
   rw [sub_smul,sub_eq_zero]
   exact (congr_arg (fun f:Module.End ℂ (Vs j)=>f v) h1).symm
  have h3:![(10:ℤ),-10,5,-5,2,-2,0] i=![(10:ℤ),-10,5,-5,2,-2,0] j :=
   Int.cast_injective (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv))
  have h5:∀ a b:Fin 7,![(10:ℤ),-10,5,-5,2,-2,0] a =
    ![(10:ℤ),-10,5,-5,2,-2,0] b→ a=b:=by
   decide
  exact hij (h5 i j h3)
 have h0:(∑ i:Fin 7,(Module.finrank ℂ (Vs i))^2)=Fintype.card (Equiv.Perm (Fin 5)):=by
  rw [Fin.sum_univ_seven,Fintype.card_perm,Fintype.card_fin]
  change (Module.finrank ℂ ℂ)^2+(Module.finrank ℂ ℂ)^2 +
   (Module.finrank ℂ (vd 5))^2+(Module.finrank ℂ (vd 5))^2 +
   (Module.finrank ℂ (wD 5))^2+(Module.finrank ℂ (wD 5))^2 +
   (Module.finrank ℂ (zw 5))^2=Nat.factorial 5
  rw [Module.finrank_self,zL (by omega),vo (by omega),
   wt (by omega)]
  decide
 obtain ⟨i,hi⟩:=zC ρs h4 hpw h0 ρ hρ
 fin_cases i <;> simp_all [ρs]
end ExplicitSymReps
section JucysMurphyDimBound
def dimBound:ℕ→ ℕ
 | 0=>1
 | 1=>1
 | 2=>1
 | 3=>1
 | 4=>1
 | 5=>5
 | 6=>5
 | 7=>14
 | 8=>14
 | m+9=>min ((m+9)*(m+6)/2) (2*dimBound (m+7))
lemma qhj:∀ m:ℕ,5≤ m→ dimBound m≤ dimBound (m+1):=by
 intro m hm
 have h0:∀ k:ℕ,5≤ k→ k≤ m→ dimBound k≤ dimBound (k+1):=by
  intro k hk _
  induction k using Nat.strongRecOn with
  | ind k ih =>
   match k with
   | 5=>decide
   | 6=>decide
   | 7=>decide
   | 8=>decide
   | 9=>decide
   | 10=>decide
   | n+11 =>
    simp only [dimBound]
    have h1:(n+11)*(n+8)/2≤ (n+12)*(n+9)/2:=by
     have:(n+11)*(n+8)≤ (n+12)*(n+9):=Nat.mul_le_mul (by omega) (by omega)
     omega
    have h2:dimBound (n+9)≤ dimBound (n+10):=ih (n+9) (by omega) (by omega) (by omega)
    exact min_le_min h1 (Nat.mul_le_mul_left 2 h2)
 exact h0 m hm (le_refl m)
def zx (m:ℕ):Fin m≃{x:Fin (m+1) // x.val< m} where
 toFun i:=⟨i.castSucc,i.isLt⟩
 invFun x:=⟨x.1.val,x.2⟩
 left_inv i:=Fin.ext rfl
 right_inv x:=Subtype.ext (Fin.ext rfl)
def qjj {α β:Type*} (e:α≃β):Equiv.Perm α →* Equiv.Perm β where
 toFun:=Equiv.permCongr e
 map_one':=by ext x;simp
 map_mul' a b:=by ext x;simp
def qU {m:ℕ}:Equiv.Perm (Fin m) →* Equiv.Perm (Fin (m+1)) :=
 Equiv.Perm.ofSubtype.comp (qjj (zx m))
lemma vj {m:ℕ} (h:Equiv.Perm (Fin m)) :
  qU h (Fin.last m)=Fin.last m :=
 Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp)
lemma qI {m:ℕ} (h:Equiv.Perm (Fin m)) (i:Fin m) :
  qU h i.castSucc=(h i).castSucc:=by
 change Equiv.Perm.ofSubtype (Equiv.permCongr (zx m) h) i.castSucc=(h i).castSucc
 rw [Equiv.Perm.ofSubtype_apply_of_mem (Equiv.permCongr (zx m) h) (show i.castSucc.val< m from i.isLt)]
 rfl
lemma qgi {m:ℕ}:Function.Injective (@qU m):=fun _ _ h =>
 (Equiv.permCongr (zx m)).injective (Equiv.Perm.ofSubtype_injective h)
lemma qaf {m:ℕ} (a b:Fin m) :
  qU (Equiv.swap a b)=Equiv.swap a.castSucc b.castSucc:=by
 ext x
 refine Fin.lastCases ?_ (fun i=>?_) x
 ·rw [vj,
   Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm]
 ·rw [qI]
  by_cases h1:i=a
  ·subst h1;simp
  ·by_cases h2:i=b
   ·subst h2;simp
   ·have h1':i.castSucc≠a.castSucc:=fun h=>h1 (Fin.castSucc_inj.mp h)
    have h2':i.castSucc≠b.castSucc:=fun h=>h2 (Fin.castSucc_inj.mp h)
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2,Equiv.swap_apply_of_ne_of_ne h1' h2']
lemma zy {m:ℕ} (h:Equiv.Perm (Fin m)):sgnC (qU h)=sgnC h:=by
 unfold sgnC
 change ((Equiv.Perm.sign (Equiv.Perm.ofSubtype (Equiv.permCongr (zx m) h)):ℤ):ℂ)=_
 rw [Equiv.Perm.sign_ofSubtype,Equiv.Perm.sign_permCongr]
lemma zz {m:ℕ} (h:Equiv.Perm (Fin m)):vi (qU h)=vi h+1:=by
 unfold vi
 have h0:(Finset.univ.filter (fun x:Fin (m+1)=>qU h x=x)).card =
   ((Finset.univ.filter (fun i:Fin m=>h i=i)).image Fin.castSucc∪{Fin.last m}).card:=by
  congr 1;ext x
  simp only [mem_filter,mem_univ,true_and,Finset.mem_union,mem_image,
   mem_singleton]
  refine Fin.lastCases ?_ (fun i=>?_) x
  ·simp [vj]
  ·simp only [qI,Fin.castSucc_inj,Fin.castSucc_ne_last,or_false]
   exact ⟨fun hi=>⟨i,hi,rfl⟩,fun ⟨j,hj,hji⟩=>by rwa [← hji]⟩
 rw [h0,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ (Fin.castSucc_injective m),
  Finset.card_singleton]
 rw [Finset.disjoint_singleton_right,mem_image]
 rintro ⟨i,_,hi⟩
 exact Fin.castSucc_ne_last i hi
lemma qbb {m:ℕ} (h:Equiv.Perm (Fin m)):c2C (qU h)=c2C h:=by
 unfold c2C
 refine card_bij (fun p _=>(⟨p.1.val,by
   have hp:=(mem_filter.mp (by assumption:p∈_)).2
   exact lt_of_lt_of_le hp.1 (Nat.lt_succ_iff.mp p.2.isLt)⟩,
  ⟨p.2.val,by
   by_contra hge
   have h4:p.2=Fin.last m:=Fin.ext (by have:=p.2.isLt;rw [Fin.val_last];omega)
   have hp:=(mem_filter.mp (by assumption:p∈_)).2
   rw [h4,vj] at hp
   exact ne_of_lt hp.1 hp.2.2.symm⟩)) ?_ ?_ ?_
 ·intro ⟨a,b⟩ hab
  rw [mem_filter] at hab ⊢
  have h3:b.val< m:=by
   by_contra hge
   have h4:b=Fin.last m:=Fin.ext (by have:=b.isLt;rw [Fin.val_last];omega)
   rw [h4,vj] at hab
   exact ne_of_lt hab.2.1 hab.2.2.2.symm
  have h5:a.val< m:=lt_trans hab.2.1 h3
  have h0:a=(⟨a.val,h5⟩:Fin m).castSucc:=Fin.ext rfl
  have h6:b=(⟨b.val,h3⟩:Fin m).castSucc:=Fin.ext rfl
  have h1:=hab.2.2.1;have h2:=hab.2.2.2
  rw [h0,qI,h6,Fin.castSucc_inj] at h1
  rw [h6,qI,h0,Fin.castSucc_inj] at h2
  exact ⟨mem_univ _,hab.2.1,h1,h2⟩
 ·intro ⟨a₁,b₁⟩ _ ⟨a₂,b₂⟩ _ heq
  have h1:a₁.val=a₂.val:=congr_arg (fun p:Fin m × Fin m=>p.1.val) heq
  have h2:b₁.val=b₂.val:=congr_arg (fun p:Fin m × Fin m=>p.2.val) heq
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)
 ·intro ⟨i,j⟩ hij
  rw [mem_filter] at hij
  refine ⟨(i.castSucc,j.castSucc),?_,by ext <;> rfl⟩
  rw [mem_filter]
  refine ⟨mem_univ _,hij.2.1,?_,?_⟩
  ·rw [qI,hij.2.2.1]
  ·rw [qI,hij.2.2.2]
lemma qef {m:ℕ} (g:Equiv.Perm (Fin (m+1))) :
  (∃ h:Equiv.Perm (Fin m),qU h=g)↔g (Fin.last m)=Fin.last m:=by
 constructor
 ·rintro ⟨h,rfl⟩;exact vj h
 ·intro hfix
  have hlt:∀ x:Fin (m+1),x.val< m→ (g x).val< m:=fun x hx=>by
   by_contra hge
   have h1:g x=Fin.last m:=Fin.ext (by have:=(g x).isLt;rw [Fin.val_last];omega)
   have h2:x=Fin.last m:=g.injective (h1.trans hfix.symm)
   rw [h2] at hx;simp at hx
  have h0:∀ x:Fin (m+1),x.val< m→ (g⁻¹ x).val< m:=fun x hx=>by
   by_contra hge
   have h1:g⁻¹ x=Fin.last m:=Fin.ext (by have:=(g⁻¹ x).isLt;rw [Fin.val_last];omega)
   have h2:x=Fin.last m:=by
    have:=(qC g x (Fin.last m)).mp h1
    rw [hfix] at this;exact this.symm
   rw [h2] at hx;simp at hx
  let sub:Equiv.Perm {x:Fin (m+1) // x.val< m} :=
   {
    toFun:=fun x=>⟨g x.1,hlt x.1 x.2⟩
    invFun:=fun x=>⟨g⁻¹ x.1,h0 x.1 x.2⟩
    left_inv:=fun x=>Subtype.ext (Equiv.symm_apply_apply g x.1)
    right_inv:=fun x=>Subtype.ext (Equiv.apply_symm_apply g x.1) }
  refine ⟨(Equiv.permCongr (zx m)).symm sub,?_⟩
  change Equiv.Perm.ofSubtype (Equiv.permCongr (zx m) ((Equiv.permCongr (zx m)).symm sub))=g
  rw [Equiv.apply_symm_apply]
  ext x
  by_cases hx:x.val< m
  ·rw [Equiv.Perm.ofSubtype_apply_of_mem sub hx];rfl
  ·rw [Equiv.Perm.ofSubtype_apply_of_not_mem sub hx]
   have h1:x=Fin.last m:=Fin.ext (by have:=x.isLt;rw [Fin.val_last];omega)
   rw [h1,hfix]
def q8 {m:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V]
  (ρ:Equiv.Perm (Fin (m+1)) →* Module.End ℂ V):Equiv.Perm (Fin m) →* Module.End ℂ V :=
 ρ.comp qU
lemma zf {m:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V]
 (ρ:Equiv.Perm (Fin (m+1)) →* Module.End ℂ V) (h:Equiv.Perm (Fin m)) :
 q0 (q8 ρ) h=q0 ρ (qU h):=rfl
lemma qeu {m:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V]
  (ρ:Equiv.Perm (Fin (m+1)) →* Module.End ℂ V) :
  q8 (qo ρ)=qo (q8 ρ):=by
 ext h v;simp [q8,qo,zy]
lemma qfv {m:ℕ} (Φ:Equiv.Perm (Fin (m+1))→ ℂ)
  (hΦ:∀ c g,Φ (c*g*c⁻¹)=Φ g) :
  (∑ g:Equiv.Perm (Fin (m+1)),(vi g:ℂ)*Φ g) =
   ((m+1:ℕ):ℂ)*∑ h:Equiv.Perm (Fin m),Φ (qU h):=by
 have h5:∀ g:Equiv.Perm (Fin (m+1)),(vi g:ℂ)*Φ g =
   ∑ a:Fin (m+1),if g a=a then Φ g else 0:=fun g=>by
  have h1:(∑ a:Fin (m+1),if g a=a then Φ g else 0) =
    (∑ a:Fin (m+1),if g a=a then (1:ℂ) else 0)*Φ g:=by
   rw [sum_mul];exact sum_congr rfl (fun a _=>by split_ifs <;> simp)
  rw [h1,Finset.sum_boole];rfl
 simp_rw [h5]
 rw [sum_comm]
 have h0:∀ a:Fin (m+1),
   (∑ g:Equiv.Perm (Fin (m+1)),if g a=a then Φ g else 0) =
    ∑ h:Equiv.Perm (Fin m),Φ (qU h):=by
  intro a
  let c:Equiv.Perm (Fin (m+1)):=Equiv.swap a (Fin.last m)
  rw [← Equiv.sum_comp (Equiv.permCongr c) (fun g=>if g a=a then Φ g else 0)]
  have h4:∀ g:Equiv.Perm (Fin (m+1)),
    (if (Equiv.permCongr c g) a=a then Φ (Equiv.permCongr c g) else 0) =
    if g (Fin.last m)=Fin.last m then Φ g else 0:=fun g=>by
   have h2:Equiv.permCongr c g=c*g*c⁻¹:=by
    ext x;simp [Equiv.permCongr_apply,Equiv.Perm.coe_mul]
   rw [h2,hΦ c g]
   have h3:(c*g*c⁻¹) a=a↔g (Fin.last m)=Fin.last m:=by
    change c (g (c⁻¹ a))=a↔_
    have hc1:c⁻¹ a=Fin.last m:=by simp [c]
    rw [hc1]
    constructor
    ·intro h;have:=congr_arg (⇑c⁻¹) h;simp [c] at this;exact this
    ·intro h;rw [h];simp [c]
   simp only [h3]
  simp_rw [h4]
  rw [← sum_filter]
  symm
  refine sum_bij (fun h _=>qU h) ?_ ?_ ?_ (fun _ _=>rfl)
  ·intro h _;exact mem_filter.mpr ⟨mem_univ _,vj h⟩
  ·intro h₁ _ h₂ _ heq;exact qgi heq
  ·intro g hg
   obtain ⟨h,rfl⟩:=(qef g).mpr (mem_filter.mp hg).2
   exact ⟨h,mem_univ _,rfl⟩
 simp_rw [h0,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
lemma qkp {m:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:Equiv.Perm (Fin (m+1)) →* Module.End ℂ V) :
  ql (q0 (q8 ρ)) (q0 (vl m)) =
   ql (q0 ρ) (q0 (wH (m+1))):=by
 unfold ql
 simp_rw [zk,mul_one,zf,vH]
 have h0:∀ g:Equiv.Perm (Fin (m+1)),q0 ρ g*(vi g⁻¹:ℂ)=(vi g:ℂ)*q0 ρ g:=by
  intro g
  have hc:IsConj g g⁻¹:=Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv g).symm
  rw [isConj_iff] at hc;obtain ⟨u,hu⟩:=hc
  have hf:vi g⁻¹=vi g:=by
   have:=wx (wH (m+1)) u g;rw [hu,vH,vH] at this
   exact Nat.cast_injective this
  rw [hf,mul_comm]
 simp_rw [h0,qfv (q0 ρ) (wx ρ)]
 rw [Fintype.card_perm,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin,Nat.factorial_succ]
 push_cast
 have hm1:((m:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero m
 have hmf:(m.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
 field_simp [hm1,hmf]
lemma qkq {m:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:Equiv.Perm (Fin (m+1)) →* Module.End ℂ V) :
  ql (q0 (q8 ρ)) (q0 (wH m)) =
   ql (q0 ρ) (fun g=>(vi g:ℂ)*((vi g:ℂ) - 1)):=by
 unfold ql
 have h0:∀ {k:ℕ} (g:Equiv.Perm (Fin k)),vi g⁻¹=vi g:=fun g=>by
  have hc:IsConj g g⁻¹:=Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv g).symm
  rw [isConj_iff] at hc;obtain ⟨u,hu⟩:=hc
  have:=wx (wH _) u g;rw [hu,vH,vH] at this
  exact Nat.cast_injective this
 have hΦ_conj:∀ c g:Equiv.Perm (Fin (m+1)),
   (((vi (c*g*c⁻¹):ℂ) - 1)*q0 ρ (c*g*c⁻¹))=((vi g:ℂ) - 1)*q0 ρ g:=by
  intro c g
  have hf:(vi (c*g*c⁻¹):ℂ)=(vi g:ℂ):=by
   have:=wx (wH (m+1)) c g;rwa [vH,vH] at this
  rw [hf,wx]
 have h2:(∑ g:Equiv.Perm (Fin (m+1)),q0 ρ g*((vi g⁻¹:ℂ)*((vi g⁻¹:ℂ) - 1))) =
   ((m+1:ℕ):ℂ)*∑ h:Equiv.Perm (Fin m),q0 (q8 ρ) h*q0 (wH m) h⁻¹:=by
  have h1:(∑ g:Equiv.Perm (Fin (m+1)),q0 ρ g*((vi g⁻¹:ℂ)*((vi g⁻¹:ℂ) - 1))) =
    ∑ g:Equiv.Perm (Fin (m+1)),(vi g:ℂ)*(((vi g:ℂ) - 1)*q0 ρ g) :=
   sum_congr rfl (fun g _=>by rw [h0 g];ring)
  rw [h1,qfv _ hΦ_conj]
  congr 1
  refine sum_congr rfl (fun h _=>?_)
  rw [zz,zf,vH,h0 h]
  push_cast;ring
 rw [h2,Fintype.card_perm,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin,Nat.factorial_succ]
 push_cast
 have hm1:((m:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero m
 have hmf:(m.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
 field_simp [hm1,hmf]
def zH (m:ℕ) {V:Type*} [AddCommGroup V] [Module ℂ V]
  (ρ:Equiv.Perm (Fin m) →* Module.End ℂ V):Prop :=
 qj ρ (vl m)∨qj ρ (zv m) ∨
 qj ρ (qK m)∨qj ρ (qo (qK m))
def zn (m:ℕ) {V:Type*} [AddCommGroup V] [Module ℂ V]
 (ρ:Equiv.Perm (Fin m) →* Module.End ℂ V):Prop:=¬ zH m ρ
lemma qev {m:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V]
  {ρ:Equiv.Perm (Fin m) →* Module.End ℂ V} (h:zn m ρ):zn m (qo ρ):=by
 intro hs
 apply h
 have h0:qo (vl m)=zv m:=by ext g x;simp [qo,vl,zv]
 have h5:qo (zv m)=vl m:=by
  rw [← h0,qV]
 rcases hs with h1 | h2 | h3 | h4
 ·right;left;have:=vn h1;rwa [qV,h0] at this
 ·left;have:=vn h2;rwa [qV,h5] at this
 ·right;right;right;have:=vn h3;rwa [qV] at this
 ·right;right;left;have:=vn h4;rwa [qV,qV] at this
lemma qcm {m:ℕ} (hm:3≤ m) {V:Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ:Equiv.Perm (Fin (m+1)) →* Module.End ℂ V}
  (hρ:qx ρ) (h15:zn (m+1) ρ)
  {W:Submodule ℂ V} (hW:qW (q8 ρ) W) (hsh:zH m (q6 (q8 ρ) W hW)) :
  qj ρ (qz (m+1))∨qj ρ (qD (m+1)) ∨
  qj ρ (qo (qz (m+1)))∨qj ρ (qo (qD (m+1))):=by
 have h14:∀ (ρ':Equiv.Perm (Fin (m+1)) →* Module.End ℂ V),qx ρ'→ zn (m+1) ρ' →
   ∀ (W':Submodule ℂ V) (hW':qW (q8 ρ') W'),
   (qj (q6 (q8 ρ') W' hW') (vl m) ∨
    qj (q6 (q8 ρ') W' hW') (qK m)) →
   qj ρ' (qz (m+1))∨qj ρ' (qD (m+1)):=by
  intro ρ' hρ' h15' W' hW' hcase
  have h0:¬ qj ρ' (vl (m+1)):=fun h=>h15' (Or.inl h)
  have h6:¬ qj ρ' (qK (m+1)):=fun h=>h15' (Or.inr (Or.inr (Or.inl h)))
  have h7:ql (q0 ρ') (q0 (wH (m+1)))=0:=by
   have h9:q0 (wH (m+1))=fun g=>q0 (vl (m+1)) g+q0 (qK (m+1)) g :=
     funext (fun g=>by rw [vH,zk,vN (by omega)];ring)
   rw [h9,wj,
     qv (vs _) hρ' (fun h=>h0 (qk h)),
     qv (vf (by omega)) hρ' (fun h=>h6 (qk h)),add_zero]
  rcases hcase with htr | hst
  ·
   exfalso
   obtain ⟨k,hk,hiff⟩:=qM (q8 ρ') (vs m)
   have h11:0< k:=hiff.mpr ⟨W',hW',htr⟩
   rw [qkp,h7] at hk
   have hk0:k=0:=by simpa using hk.symm
   omega
  ·
   obtain ⟨k_t,hk_t,_⟩:=qM (q8 ρ') (vs m)
   obtain ⟨k_s,hk_s,hiff_s⟩:=qM (q8 ρ') (vf (by omega))
   have h8:0< k_s:=hiff_s.mpr ⟨W',hW',hst⟩
   have h12:q0 (wH m)=fun g=>q0 (vl m) g+q0 (qK m) g :=
     funext (fun g=>by rw [vH,zk,vN (by omega)];ring)
   have h16:ql (q0 (q8 ρ')) (q0 (wH m))=(k_t:ℂ)+(k_s:ℂ):=by
     rw [h12,wj,hk_t,hk_s]
   rw [qkq] at h16
   have h10:(fun g:Equiv.Perm (Fin (m+1))=>(vi g:ℂ)*((vi g:ℂ) - 1)) =
      fun g=>(q0 (vl (m+1)) g+(q0 (qK (m+1)) g+q0 (qK (m+1)) g)) +
       (q0 (qz (m+1)) g+q0 (qD (m+1)) g) :=
     funext (fun g=>by
      rw [zk,vN (by omega),wE (by omega),wp (by omega)]
      ring)
   rw [h10,wj,wj,wj,wj,
     qv (vs _) hρ' (fun h=>h0 (qk h)),
     qv (vf (by omega)) hρ' (fun h=>h6 (qk h)),
     add_zero,add_zero,zero_add] at h16
   by_contra hneither
   push Not at hneither
   have h5:=vA (m:=m+1) (by omega)
   rw [qv h5.1 hρ' (fun h=>hneither.1 (qk h)),
     qv h5.2.1 hρ' (fun h=>hneither.2 (qk h)),add_zero] at h16
   have h13:k_t+k_s=0:=Nat.cast_injective (by push_cast;exact h16.symm)
   omega
 rcases hsh with h1 | h2 | h3 | h4
 ·rcases h14 ρ hρ h15 W hW (Or.inl h1) with hs | ha
  ·exact Or.inl hs
  ·exact Or.inr (Or.inl ha)
 ·have hW':qW (q8 (qo ρ)) W:=by
   rw [qeu];intro g v hv;exact W.smul_mem _ (hW g v hv)
  have htr:qj (q6 (q8 (qo ρ)) W hW') (vl m):=by
   have h1:=vn h2
   have h17:qo (zv m)=vl m:=by
     ext g x;simp [qo,zv,vl,smul_smul,qjb]
   rw [h17] at h1
   exact qR ⟨LinearEquiv.refl ℂ W,fun g v=>by simp [q8,qo,q6,zy]⟩ h1
  rcases h14 (qo ρ) (qB hρ) (qev h15) W hW' (Or.inl htr) with hs | ha
  ·right;right;left;have:=vn hs;rwa [qV] at this
  ·right;right;right;have:=vn ha;rwa [qV] at this
 ·rcases h14 ρ hρ h15 W hW (Or.inr h3) with hs | ha
  ·exact Or.inl hs
  ·exact Or.inr (Or.inl ha)
 ·have hW':qW (q8 (qo ρ)) W:=by
   rw [qeu];intro g v hv;exact W.smul_mem _ (hW g v hv)
  have hst:qj (q6 (q8 (qo ρ)) W hW') (qK m):=by
   have h1:=vn h4
   rw [qV] at h1
   exact qR ⟨LinearEquiv.refl ℂ W,fun g v=>by simp [q8,qo,q6,zy]⟩ h1
  rcases h14 (qo ρ) (qB hρ) (qev h15) W hW' (Or.inr hst) with hs | ha
  ·right;right;left;have:=vn hs;rwa [qV] at this
  ·right;right;right;have:=vn ha;rwa [qV] at this
lemma wP {m:ℕ} (hm:3≤ m) {V:Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ:Equiv.Perm (Fin (m+1)) →* Module.End ℂ V}
  (hρ:qx ρ) (h0:zn (m+1) ρ)
  {W:Submodule ℂ V} (hW:qW (q8 ρ) W) (hsh:zH m (q6 (q8 ρ) W hW)) :
  (m+1)*(m - 2)/2≤ Module.finrank ℂ V:=by
 rcases qcm hm hρ h0 hW hsh with h | h | h | h
 ·obtain ⟨e,_⟩:=h;rw [e.finrank_eq,vo (by omega)]
  have:m+1 - 3=m - 2:=by omega
  rw [this]
 ·obtain ⟨e,_⟩:=h;rw [e.finrank_eq,wt (by omega)]
  have h1:m+1 - 1=m:=by omega
  have h2:m+1 - 2=m - 1:=by omega
  rw [h1,h2]
  have hle:(m+1)*(m - 2)≤ m*(m - 1):=by
   have:(m+1)*(m - 2)+2=m*(m - 1):=by zify [show 2≤ m by omega,show 1≤ m by omega];ring
   omega
  exact Nat.div_le_div_right hle
 ·obtain ⟨e,_⟩:=h;rw [e.finrank_eq,vo (by omega)]
  have:m+1 - 3=m - 2:=by omega
  rw [this]
 ·obtain ⟨e,_⟩:=h;rw [e.finrank_eq,wt (by omega)]
  have h1:m+1 - 1=m:=by omega
  have h2:m+1 - 2=m - 1:=by omega
  rw [h1,h2]
  have hle:(m+1)*(m - 2)≤ m*(m - 1):=by
   have:(m+1)*(m - 2)+2=m*(m - 1):=by zify [show 2≤ m by omega,show 1≤ m by omega];ring
   omega
  exact Nat.div_le_div_right hle
lemma qas {m:ℕ} (hm:2≤ m) {V:Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ:Equiv.Perm (Fin (m+2)) →* Module.End ℂ V}
  (hρ:qx ρ) (h23:zn (m+2) ρ) (h28:qx (q8 ρ))
  {c₂ c₁:ℂ} (hc₂:qd ρ=c₂•LinearMap.id)
  (hc₁:qd (q8 ρ)=c₁•LinearMap.id) :
  ∃ (Vp Vm:Submodule ℂ V) (hVp:qW (q8 (q8 ρ)) Vp) (hVm:qW (q8 (q8 ρ)) Vm),
   Vp≠⊥∧Vm≠⊥∧IsCompl Vp Vm ∧
   qd (q6 (q8 (q8 ρ)) Vp hVp)=(2*c₁ - c₂+1)•LinearMap.id ∧
   qd (q6 (q8 (q8 ρ)) Vm hVm)=(2*c₁ - c₂ - 1)•LinearMap.id:=by
 let a_last:Fin (m+2):=Fin.last (m+1)
 let a_prev:Fin (m+2):=(Fin.last m).castSucc
 have h16:a_prev≠a_last:=Fin.castSucc_ne_last _
 let t:Module.End ℂ V:=ρ (Equiv.swap a_prev a_last)
 have h22:t*t=1:=by
  dsimp [t];rw [← map_mul,Equiv.swap_mul_self,map_one]
 have h7:∀ h:Equiv.Perm (Fin m),∀ v:V,
   t (q8 (q8 ρ) h v)=q8 (q8 ρ) h (t v):=by
  intro h v
  change (ρ (Equiv.swap a_prev a_last)*ρ (qU (qU h))) v =
   (ρ (qU (qU h))*ρ (Equiv.swap a_prev a_last)) v
  rw [← map_mul,← map_mul]
  congr 2
  apply Equiv.Perm.ext;intro x
  simp only [Equiv.Perm.coe_mul,Function.comp_apply]
  refine Fin.lastCases ?_ (fun y=>Fin.lastCases ?_ (fun i=>?_) y) x
  ·change Equiv.swap a_prev a_last (qU (qU h) a_last) =
    qU (qU h) (Equiv.swap a_prev a_last a_last)
   rw [vj,Equiv.swap_apply_right,
    show a_prev=(Fin.last m).castSucc from rfl,qI,vj]
  ·change Equiv.swap a_prev a_last (qU (qU h) a_prev) =
    qU (qU h) (Equiv.swap a_prev a_last a_prev)
   rw [Equiv.swap_apply_left,vj,
    show a_prev=(Fin.last m).castSucc from rfl,qI,
    vj,Equiv.swap_apply_left]
  ·have h1:i.castSucc.castSucc≠a_prev:=fun hh =>
    Fin.castSucc_ne_last i (Fin.castSucc_inj.mp hh)
   have h2:i.castSucc.castSucc≠a_last:=Fin.castSucc_ne_last _
   have h3:(h i).castSucc.castSucc≠a_prev:=fun hh =>
    Fin.castSucc_ne_last (h i) (Fin.castSucc_inj.mp hh)
   have h4:(h i).castSucc.castSucc≠a_last:=Fin.castSucc_ne_last _
   rw [qI,qI,
    Equiv.swap_apply_of_ne_of_ne h3 h4,Equiv.swap_apply_of_ne_of_ne h1 h2,
    qI,qI]
 have hJM:qd (q8 (q8 ρ))=(2*c₁ - c₂)•LinearMap.id+t:=by
  have h12:qd ρ - qd (q8 ρ) =
    t+∑ i:Fin m,ρ (Equiv.swap i.castSucc.castSucc a_last):=by
   have h13:qd ρ=qd (q8 ρ) +
     ∑ y:Fin (m+1),ρ (Equiv.swap y.castSucc a_last):=by
    dsimp [qd,q8]
    let A:=Finset.univ.filter (fun p:S2 (m+2)=>p.1.2≠a_last)
    let B:=Finset.univ.filter (fun p:S2 (m+2)=>p.1.2=a_last)
    have h21:Disjoint A B:=by
     rw [Finset.disjoint_left];intro p h1 h2
     exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have h18:A∪B=Finset.univ:=by
     ext p;simp only [A,B,Finset.mem_union,mem_filter,mem_univ,true_and]
     exact iff_true_intro (ne_or_eq _ _)
    rw [← h18,Finset.sum_union h21]
    congr 1
    ·symm
     refine sum_bij (fun p _=>⟨(p.1.1.castSucc,p.1.2.castSucc),p.2⟩) ?_ ?_ ?_ ?_
     ·intro p _;exact mem_filter.mpr ⟨mem_univ _,Fin.castSucc_ne_last _⟩
     ·intro p₁ _ p₂ _ heq
      exact Subtype.ext (Prod.ext (Fin.castSucc_inj.mp (congr_arg Prod.fst (congr_arg Subtype.val heq)))
       (Fin.castSucc_inj.mp (congr_arg Prod.snd (congr_arg Subtype.val heq))))
     ·intro p hp
      have hne:=(mem_filter.mp hp).2
      have h24:p.1.2.val< m+1:=by
       have:=p.1.2.isLt;have:p.1.2.val≠m+1:=fun h=>hne (Fin.ext h);omega
      have h26:p.1.1.val< m+1:=lt_trans p.2 h24
      exact ⟨⟨(⟨p.1.1.val,h26⟩,⟨p.1.2.val,h24⟩),p.2⟩,mem_univ _,by ext <;> rfl⟩
     ·intro p _;rw [qaf]
    ·symm
     refine sum_bij (fun y _=>⟨(y.castSucc,a_last),y.isLt⟩) ?_ ?_ ?_ (fun _ _=>rfl)
     ·intro y _;exact mem_filter.mpr ⟨mem_univ _,rfl⟩
     ·intro y₁ _ y₂ _ heq
      exact Fin.castSucc_inj.mp (congr_arg Prod.fst (congr_arg Subtype.val heq))
     ·intro p hp
      have heq:=(mem_filter.mp hp).2
      have h26:p.1.1.val< m+1:=by
       have hlt:=p.2;rw [heq] at hlt;exact hlt
      refine ⟨⟨p.1.1.val,h26⟩,mem_univ _,Subtype.ext (Prod.ext (Fin.ext rfl) heq.symm)⟩
   rw [h13,add_sub_cancel_left,Fin.sum_univ_castSucc,add_comm]
  have h11:qd (q8 ρ) - qd (q8 (q8 ρ)) =
    ∑ i:Fin m,ρ (Equiv.swap i.castSucc.castSucc a_prev):=by
   have h13:qd (q8 ρ)=qd (q8 (q8 ρ)) +
     ∑ i:Fin m,ρ (Equiv.swap i.castSucc.castSucc a_prev):=by
    dsimp [qd,q8]
    let A:=Finset.univ.filter (fun p:S2 (m+1)=>p.1.2≠Fin.last m)
    let B:=Finset.univ.filter (fun p:S2 (m+1)=>p.1.2=Fin.last m)
    have h21:Disjoint A B:=by
     rw [Finset.disjoint_left];intro p h1 h2
     exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have h18:A∪B=Finset.univ:=by
     ext p;simp only [A,B,Finset.mem_union,mem_filter,mem_univ,true_and]
     exact iff_true_intro (ne_or_eq _ _)
    rw [← h18,Finset.sum_union h21]
    congr 1
    ·symm
     refine sum_bij (fun p _=>⟨(p.1.1.castSucc,p.1.2.castSucc),p.2⟩) ?_ ?_ ?_ ?_
     ·intro p _;exact mem_filter.mpr ⟨mem_univ _,Fin.castSucc_ne_last _⟩
     ·intro p₁ _ p₂ _ heq
      exact Subtype.ext (Prod.ext (Fin.castSucc_inj.mp (congr_arg Prod.fst (congr_arg Subtype.val heq)))
       (Fin.castSucc_inj.mp (congr_arg Prod.snd (congr_arg Subtype.val heq))))
     ·intro p hp
      have hne:=(mem_filter.mp hp).2
      have h24:p.1.2.val< m:=by
       have:=p.1.2.isLt;have:p.1.2.val≠m:=fun h=>hne (Fin.ext h);omega
      have h26:p.1.1.val< m:=lt_trans p.2 h24
      exact ⟨⟨(⟨p.1.1.val,h26⟩,⟨p.1.2.val,h24⟩),p.2⟩,mem_univ _,by ext <;> rfl⟩
     ·intro p _;simp only [MonoidHom.comp_apply,qaf]
    ·symm
     refine sum_bij (fun i _=>⟨(i.castSucc,Fin.last m),i.isLt⟩) ?_ ?_ ?_ ?_
     ·intro i _;exact mem_filter.mpr ⟨mem_univ _,rfl⟩
     ·intro i₁ _ i₂ _ heq
      exact Fin.castSucc_inj.mp (congr_arg Prod.fst (congr_arg Subtype.val heq))
     ·intro p hp
      have heq:=(mem_filter.mp hp).2
      have h26:p.1.1.val< m:=by have hlt:=p.2;rw [heq] at hlt;exact hlt
      refine ⟨⟨p.1.1.val,h26⟩,mem_univ _,Subtype.ext (Prod.ext (Fin.ext rfl) heq.symm)⟩
     ·intro i _;simp only [MonoidHom.comp_apply,qaf];rfl
   rw [h13,add_sub_cancel_left]
  have h0:t*(∑ i:Fin m,ρ (Equiv.swap i.castSucc.castSucc a_last))*t =
    ∑ i:Fin m,ρ (Equiv.swap i.castSucc.castSucc a_prev):=by
   rw [mul_sum,sum_mul]
   refine sum_congr rfl (fun i _=>?_)
   dsimp [t];rw [← map_mul,← map_mul];congr 1
   ext x
   simp only [Equiv.Perm.coe_mul,Function.comp_apply]
   have h1:i.castSucc.castSucc≠a_prev:=fun hh=>Fin.castSucc_ne_last i (Fin.castSucc_inj.mp hh)
   have h2:i.castSucc.castSucc≠a_last:=Fin.castSucc_ne_last _
   by_cases hx1:x=i.castSucc.castSucc
   ·subst hx1
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2,Equiv.swap_apply_left,Equiv.swap_apply_right,
     Equiv.swap_apply_left]
   ·by_cases hx2:x=a_prev
    ·subst hx2
     rw [Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne h1 h2,
      Equiv.swap_apply_right]
    ·by_cases hx3:x=a_last
     ·subst hx3
      rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne h1.symm h16,
       Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hx1 hx2]
     ·rw [Equiv.swap_apply_of_ne_of_ne hx2 hx3,Equiv.swap_apply_of_ne_of_ne hx1 hx3,
       Equiv.swap_apply_of_ne_of_ne hx2 hx3,Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  have h6:(∑ i:Fin m,ρ (Equiv.swap i.castSucc.castSucc a_last)) =
    (c₂ - c₁)•LinearMap.id - t:=by
   rw [hc₂,hc₁,← sub_smul] at h12
   exact eq_sub_of_add_eq' h12.symm
  have h5:qd (q8 ρ) - qd (q8 (q8 ρ)) =
    (c₂ - c₁)•LinearMap.id - t:=by
   rw [h11,← h0,h6,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,
    Module.End.one_eq_id.symm,mul_one,h22,one_mul]
  rw [hc₁] at h5
  ext v
  have hv:=congr_arg (fun f:Module.End ℂ V=>f v) h5
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.add_apply] at hv ⊢
  have h25:qd (q8 (q8 ρ)) v=(2*c₁ - c₂)•v+t v +
    ((c₂ - c₁)•v - t v - (c₁•v - qd (q8 (q8 ρ)) v)):=by module
  rw [h25,hv,sub_self,add_zero]
 let Vp:Submodule ℂ V:=LinearMap.ker (t - LinearMap.id)
 let Vm:Submodule ℂ V:=LinearMap.ker (t+LinearMap.id)
 have hVp:qW (q8 (q8 ρ)) Vp:=fun h v hv=>by
  rw [LinearMap.mem_ker] at hv ⊢
  simp only [LinearMap.sub_apply,LinearMap.id_apply] at hv ⊢
  rw [h7 h v,← map_sub,hv,map_zero]
 have hVm:qW (q8 (q8 ρ)) Vm:=fun h v hv=>by
  rw [LinearMap.mem_ker] at hv ⊢
  simp only [LinearMap.add_apply,LinearMap.id_apply] at hv ⊢
  rw [h7 h v,← map_add,hv,map_zero]
 have hC:IsCompl Vp Vm:=by
  constructor
  ·rw [disjoint_iff,Submodule.eq_bot_iff]
   intro v ⟨hp,hm⟩
   change v∈Vp at hp;change v∈Vm at hm
   simp only [Vp,Vm,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.id_apply] at hp hm
   have h2:(2:ℂ)•v=0:=by
    have:(2:ℂ)•v=(t v+v) - (t v - v):=by module
    rw [this,hm,hp,sub_self]
   exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  ·rw [codisjoint_iff,Submodule.eq_top_iff']
   intro v
   have hv:v=((1/2:ℂ)•(v+t v))+((1/2:ℂ)•(v - t v)):=by module
   rw [hv]
   refine Submodule.add_mem_sup ?_ ?_
   ·simp only [Vp,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,map_smul,map_add]
    have htt:t (t v)=v:=congr_fun (congr_arg DFunLike.coe h22) v
    rw [htt];module
   ·simp only [Vm,LinearMap.mem_ker,LinearMap.add_apply,LinearMap.id_apply,map_smul,map_sub]
    have htt:t (t v)=v:=congr_fun (congr_arg DFunLike.coe h22) v
    rw [htt];module
 have h15:Vp≠⊥:=by
  intro hbot
  have h8:Vm=⊤:=by
   have:=hC.sup_eq_top;rwa [hbot,bot_sup_eq] at this
  have h17:t=-LinearMap.id:=by
   ext v
   have hv:v∈Vm:=by rw [h8];trivial
   simp only [Vm,LinearMap.mem_ker,LinearMap.add_apply,LinearMap.id_apply] at hv
   simp only [LinearMap.neg_apply,LinearMap.id_apply]
   exact eq_neg_of_add_eq_zero_left hv
  have h27:∀ g:Equiv.Perm (Fin (m+2)),ρ g=sgnC g•LinearMap.id:=by
   intro g
   induction g using Equiv.Perm.swap_induction_on with
   | one=>simp [qhw,Module.End.one_eq_id]
   | swap_mul f a b hab ih =>
    have hc0:IsConj (Equiv.swap a_prev a_last) (Equiv.swap a b):=by
     rw [Equiv.Perm.isConj_iff_cycleType_eq,zl h16,zl hab]
    rw [isConj_iff] at hc0;obtain ⟨u,hu⟩:=hc0
    have hsw:ρ (Equiv.swap a b)=-LinearMap.id:=by
     rw [← hu,map_mul,map_mul,show ρ (Equiv.swap a_prev a_last)=t from rfl,h17]
     ext v;simp
    rw [map_mul,qgg,qjf hab,hsw,ih]
    ext v;simp
  haveI:=hρ.1
  obtain ⟨v₀,hv₀⟩:=exists_ne (0:V)
  let L:Submodule ℂ V:=Submodule.span ℂ {v₀}
  have h20:qW ρ L:=fun g v hv=>by
   rw [h27 g,LinearMap.smul_apply,LinearMap.id_apply];exact L.smul_mem _ hv
  have h10:L=⊤:=(hρ.2 L h20).resolve_left (fun h=>by
   have:v₀∈(⊥:Submodule ℂ V):=by rw [← h];exact Submodule.subset_span rfl
   exact hv₀ this)
  apply h23;right;left
  refine ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ V v₀) ⟨?_,?_⟩).symm,fun g v=>?_⟩
  ·intro a b hab
   simp only [LinearMap.toSpanSingleton_apply] at hab
   exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,sub_eq_zero];exact hab)).resolve_right hv₀)
  ·intro v
   have hv:v∈L:=by rw [h10];trivial
   rw [Submodule.mem_span_singleton] at hv
   exact hv
  ·rw [h27 g,LinearMap.smul_apply,LinearMap.id_apply,map_smul];rfl
 have h14:Vm≠⊥:=by
  intro hbot
  have h9:Vp=⊤:=by
   have:=hC.sup_eq_top;rwa [hbot,sup_bot_eq] at this
  have h19:t=LinearMap.id:=by
   ext v
   have hv:v∈Vp:=by rw [h9];trivial
   simp only [Vp,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply] at hv
   exact sub_eq_zero.mp hv
  have h27:∀ g:Equiv.Perm (Fin (m+2)),ρ g=LinearMap.id:=by
   intro g
   induction g using Equiv.Perm.swap_induction_on with
   | one=>simp [Module.End.one_eq_id]
   | swap_mul f a b hab ih =>
    have hc0:IsConj (Equiv.swap a_prev a_last) (Equiv.swap a b):=by
     rw [Equiv.Perm.isConj_iff_cycleType_eq,zl h16,zl hab]
    rw [isConj_iff] at hc0;obtain ⟨u,hu⟩:=hc0
    have hsw:ρ (Equiv.swap a b)=LinearMap.id:=by
     rw [← hu,map_mul,map_mul,show ρ (Equiv.swap a_prev a_last)=t from rfl,h19]
     ext v;simp
    rw [map_mul,hsw,ih];ext v;simp
  haveI:=hρ.1
  obtain ⟨v₀,hv₀⟩:=exists_ne (0:V)
  let L:Submodule ℂ V:=Submodule.span ℂ {v₀}
  have h20:qW ρ L:=fun g v hv=>by
   rw [h27 g,LinearMap.id_apply];exact hv
  have h10:L=⊤:=(hρ.2 L h20).resolve_left (fun h=>by
   have:v₀∈(⊥:Submodule ℂ V):=by rw [← h];exact Submodule.subset_span rfl
   exact hv₀ this)
  apply h23;left
  refine ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ V v₀) ⟨?_,?_⟩).symm,fun g v=>?_⟩
  ·intro a b hab
   simp only [LinearMap.toSpanSingleton_apply] at hab
   exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,sub_eq_zero];exact hab)).resolve_right hv₀)
  ·intro v
   have hv:v∈L:=by rw [h10];trivial
   rw [Submodule.mem_span_singleton] at hv
   exact hv
  ·rw [h27 g,LinearMap.id_apply];rfl
 refine ⟨Vp,Vm,hVp,hVm,h15,h14,hC,?_,?_⟩
 ·ext ⟨v,hv⟩
  have h1:(qd (q6 (q8 (q8 ρ)) Vp hVp) ⟨v,hv⟩:V) =
    qd (q8 (q8 ρ)) v:=by
   dsimp [qd];simp only [LinearMap.sum_apply,Submodule.coe_sum];rfl
  rw [h1,hJM]
  have htv:t v=v:=sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,Submodule.coe_smul_of_tower,htv]
  module
 ·ext ⟨v,hv⟩
  have h1:(qd (q6 (q8 (q8 ρ)) Vm hVm) ⟨v,hv⟩:V) =
    qd (q8 (q8 ρ)) v:=by
   dsimp [qd];simp only [LinearMap.sum_apply,Submodule.coe_sum];rfl
  rw [h1,hJM]
  have htv:t v=-v:=eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hv)
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,Submodule.coe_smul_of_tower,htv]
  module
lemma qZ {m:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V]
  {ρ:Equiv.Perm (Fin m) →* Module.End ℂ V} {c:ℂ} (hc:qd ρ=c•LinearMap.id)
  (W:Submodule ℂ V) (hW:qW ρ W) :
  qd (q6 ρ W hW)=c•LinearMap.id:=by
 ext ⟨v,hv⟩
 have h1:(qd (q6 ρ W hW) ⟨v,hv⟩:V)=qd ρ v:=by
  dsimp [qd];simp only [LinearMap.sum_apply,Submodule.coe_sum];rfl
 rw [h1,hc];rfl
lemma va {V:Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
  {a b:ℂ} (h:(a•LinearMap.id:Module.End ℂ V)=b•LinearMap.id):a=b:=by
 obtain ⟨v,hv⟩:=exists_ne (0:V)
 have h1:(a - b)•v=0:=by
  rw [sub_smul,sub_eq_zero]
  exact congr_arg (fun f:Module.End ℂ V=>f v) h
 exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv)
lemma qfg {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ:Equiv.Perm (Fin 5) →* Module.End ℂ V} (hρ:qx ρ) (h0:zn 5 ρ) :
  Module.finrank ℂ V=5∨Module.finrank ℂ V=6:=by
 rcases zs ρ hρ with h1 | h2 | h3 | h4 | h5 | h6 | h7
 ·exact (h0 (Or.inl h1)).elim
 ·exact (h0 (Or.inr (Or.inl h2))).elim
 ·exact (h0 (Or.inr (Or.inr (Or.inl h3)))).elim
 ·exact (h0 (Or.inr (Or.inr (Or.inr h4)))).elim
 ·left;obtain ⟨e,_⟩:=h5;rw [e.finrank_eq,vo (by omega)]
 ·left;obtain ⟨e,_⟩:=h6;rw [e.finrank_eq,vo (by omega)]
 ·right;obtain ⟨e,_⟩:=h7;rw [e.finrank_eq,wt (by omega)]
lemma qhs {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ:Equiv.Perm (Fin 6) →* Module.End ℂ V} (hρ:qx ρ) (h10:zn 6 ρ) :
  Module.finrank ℂ V=5∨9≤ Module.finrank ℂ V:=by
 obtain ⟨k,W,hW,hW_irr,_,hW_dim⟩:=qT (q8 ρ)
 by_cases hsh:∃ i:Fin k,zH 5 (q6 (q8 ρ) (W i) (hW i))
 ·obtain ⟨i,hi⟩:=hsh
  right
  have:=wP (m:=5) (by omega) hρ h10 (hW i) hi
  omega
 ·push Not at hsh
  have h0:∀ i:Fin k,5≤ Module.finrank ℂ (W i):=fun i=>by
   rcases qfg (hW_irr i) (hsh i) with h5 | h6 <;> omega
  by_cases hk1:k=1
  ·subst hk1
   rw [Fin.sum_univ_one] at hW_dim
   have h13:W 0=⊤:=Submodule.eq_top_of_finrank_eq hW_dim.symm
   have he:qj (q8 ρ) (q6 (q8 ρ) (W 0) (hW 0)) :=
    ⟨{
      toFun:=fun v=>⟨v,by rw [h13];trivial⟩
      invFun:=fun x=>x.1
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl },fun _ _=>rfl⟩
   have h8:qx (q8 ρ):=by
    obtain ⟨e,he'⟩:=he
    haveI:=(hW_irr 0).1
    refine ⟨⟨⟨e.symm 0,e.symm (Classical.choose (exists_ne (0:W 0))),fun h =>
     Classical.choose_spec (exists_ne (0:W 0)) (e.symm.injective h.symm)⟩⟩,fun Z hZ=>?_⟩
    let Z':Submodule ℂ (W 0):=Z.map e.toLinearMap
    have hZ':qW (q6 (q8 ρ) (W 0) (hW 0)) Z':=by
     rintro g _ ⟨x,hx,rfl⟩;exact ⟨q8 ρ g x,hZ g x hx,he' g x⟩
    rcases (hW_irr 0).2 Z' hZ' with hbot | h13'
    ·left;rw [Submodule.eq_bot_iff];intro v hv
     have:e v∈(⊥:Submodule ℂ (W 0)):=by rw [← hbot];exact ⟨v,hv,rfl⟩
     exact e.map_eq_zero_iff.mp this
    ·right;rw [Submodule.eq_top_iff'];intro v
     have:e v∈Z':=by rw [h13'];trivial
     obtain ⟨u,hu,huv⟩:=this;rwa [← e.injective huv]
   rcases qfg (hW_irr 0) (hsh 0) with h5 | h6
   ·left;omega
   ·
    exfalso
    have h12:qj (q8 ρ) (qD 5):=by
     rcases zs (q8 ρ) h8 with h1 | h2 | h3 | h4 | h5' | h6' | h7
     · exact (hsh 0 (Or.inl (qR (qk he) h1))).elim
     · exact (hsh 0 (Or.inr (Or.inl (qR (qk he) h2)))).elim
     · exact (hsh 0 (Or.inr (Or.inr (Or.inl (qR (qk he) h3))))).elim
     · exact (hsh 0 (Or.inr (Or.inr (Or.inr (qR (qk he) h4))))).elim
     · obtain ⟨e',_⟩:=h5';have:=e'.finrank_eq;rw [vo (by omega)] at this;omega
     · obtain ⟨e',_⟩:=h6';have:=e'.finrank_eq;rw [vo (by omega)] at this;omega
     · exact h7
    have hc1:qd (q8 ρ)=(0:ℂ)•LinearMap.id:=by
     have:=qE (qk h12) (zi (m:=5) (by omega))
     convert this using 2;norm_num
    have h11:q0 ρ (Equiv.swap ⟨0,by omega⟩ ⟨1,by omega⟩)=0:=by
     have hsw:Equiv.swap (⟨0,by omega⟩:Fin 6) ⟨1,by omega⟩ =
        qU (Equiv.swap ⟨0,by omega⟩ ⟨1,by omega⟩):=by
       rw [qaf];rfl
     rw [hsw,← zf,congr_fun (qq h12) _,
       wp (by omega),qet (by intro h;have:=congr_arg Fin.val h;simp at this),
       qhx (by intro h;have:=congr_arg Fin.val h;simp at this)]
     norm_num
    have hc2:qd ρ=(0:ℂ)•LinearMap.id:=by
     rw [zq (by omega) hρ,h11];simp
    obtain ⟨Vp,_,hVp,_,hVp_ne,_,_,hCp,_⟩ :=
     qas (m:=4) (by omega) hρ h10 h8 hc2 hc1
    have:Nontrivial Vp:=by
     obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hVp_ne
     exact ⟨⟨⟨v,hv⟩,0,fun h=>hv0 (congr_arg Subtype.val h)⟩⟩
    obtain ⟨U,hU,hU_irr⟩:=wX (q6 (q8 (q8 ρ)) Vp hVp)
    have hCU:=qZ hCp U hU
    haveI:=hU_irr.1
    rcases qhi (q6 (q6 (q8 (q8 ρ)) Vp hVp) U hU) hU_irr with
     h | h | h | h | h <;>
     (have heq:=va (hCU.symm.trans h);norm_num at heq)
  ·right
   have h9:k≠0:=by
    intro hk0;subst hk0;simp at hW_dim
    have h14:0< Module.finrank ℂ V:=Module.finrank_pos_iff.mpr hρ.1
    omega
   have hk2:2≤ k:=by omega
   have hge:5*k≤ ∑ i:Fin k,Module.finrank ℂ (W i):=by
    calc 5*k=∑ _:Fin k,5:=by simp [mul_comm]
     _≤ ∑ i:Fin k,Module.finrank ℂ (W i):=sum_le_sum (fun i _=>h0 i)
   omega
lemma qht.{u} {V:Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ:Equiv.Perm (Fin 7) →* Module.End ℂ V} (hρ:qx ρ) (h19:zn 7 ρ) :
  14≤ Module.finrank ℂ V:=by
 obtain ⟨k,W,hW,hW_irr,_,hW_dim⟩:=qT (q8 ρ)
 by_cases hsh:∃ i:Fin k,zH 6 (q6 (q8 ρ) (W i) (hW i))
 ·obtain ⟨i,hi⟩:=hsh
  have:=wP (m:=6) (by omega) hρ h19 (hW i) hi
  omega
 ·push Not at hsh
  have h17:∀ i:Fin k,Module.finrank ℂ (W i)=5∨9≤ Module.finrank ℂ (W i) :=
   fun i=>qhs (hW_irr i) (hsh i)
  have h13:=qfr ρ hρ
  by_cases hk1:k=1
  ·subst hk1
   rw [Fin.sum_univ_one] at hW_dim
   have h24:W 0=⊤:=Submodule.eq_top_of_finrank_eq hW_dim.symm
   have he:qj (q8 ρ) (q6 (q8 ρ) (W 0) (hW 0)) :=
    ⟨{
      toFun:=fun v=>⟨v,by rw [h24];trivial⟩
      invFun:=fun x=>x.1
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl },fun _ _=>rfl⟩
   have h10:qx (q8 ρ):=by
    obtain ⟨e,he'⟩:=he
    haveI:=(hW_irr 0).1
    refine ⟨⟨⟨e.symm 0,e.symm (Classical.choose (exists_ne (0:W 0))),fun h =>
     Classical.choose_spec (exists_ne (0:W 0)) (e.symm.injective h.symm)⟩⟩,fun Z hZ=>?_⟩
    let Z':Submodule ℂ (W 0):=Z.map e.toLinearMap
    have hZ':qW (q6 (q8 ρ) (W 0) (hW 0)) Z':=by
     rintro g _ ⟨x,hx,rfl⟩;exact ⟨q8 ρ g x,hZ g x hx,he' g x⟩
    rcases (hW_irr 0).2 Z' hZ' with hbot | h24'
    ·left;rw [Submodule.eq_bot_iff];intro v hv
     have:e v∈(⊥:Submodule ℂ (W 0)):=by rw [← hbot];exact ⟨v,hv,rfl⟩
     exact e.map_eq_zero_iff.mp this
    ·right;rw [Submodule.eq_top_iff'];intro v
     have:e v∈Z':=by rw [h24'];trivial
     obtain ⟨u,hu,huv⟩:=this;rwa [← e.injective huv]
   obtain ⟨c₂,hc₂⟩:=qcc hρ (qd ρ) (zG ρ)
   obtain ⟨c₁,hc₁⟩:=qcc h10 (qd (q8 ρ)) (zG (q8 ρ))
   obtain ⟨Vp,Vm,hVp,hVm,hVp_ne,hVm_ne,hC,hCp,hCm⟩ :=
    qas (m:=5) (by omega) hρ h19 h10 hc₂ hc₁
   have h15:∀ {U:Type u} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
     (τ:Equiv.Perm (Fin 5) →* Module.End ℂ U) (hτ:qx τ) {c:ℂ},
     qd τ=c•LinearMap.id →
     (c=10∨c=-10∨c=5∨c=-5∨(c=2∧Module.finrank ℂ U=5) ∨
       (c=-2∧Module.finrank ℂ U=5)∨(c=0∧Module.finrank ℂ U=6)):=by
    intro U _ _ _ τ hτ c hc
    haveI:=hτ.1
    rcases zs τ hτ with h1 | h2 | h3 | h4 | h5 | h6 | h7
    ·left;have:=qE (qk h1) (zE 5)
     have h':=va (hc.symm.trans this);norm_num at h';exact h'
    ·right;left;have:=qE (qk h2) (qby 5)
     have h':=va (hc.symm.trans this);norm_num at h';exact h'
    ·right;right;left
     have:=qE (qk h3) (vK (m:=5) (by omega))
     have h':=va (hc.symm.trans this);norm_num at h';exact h'
    ·right;right;right;left
     have ht:qd (qo (qK 5))=(-5:ℂ)•LinearMap.id:=by
       rw [vx,vK (by omega)]
       have h5:((5:ℕ):ℂ)*(((5:ℕ):ℂ) - 3)/2=5:=by norm_num
       rw [h5];ext v;simp
     have:=qE (qk h4) ht
     exact va (hc.symm.trans this)
    ·right;right;right;right;left
     have:=qE (qk h5) (wu (m:=5) (by omega))
     have h':=va (hc.symm.trans this);norm_num at h'
     obtain ⟨e',_⟩:=h5;exact ⟨h',by rw [e'.finrank_eq,vo (by omega)]⟩
    ·right;right;right;right;right;left
     have ht:qd (qo (qz 5))=(-2:ℂ)•LinearMap.id:=by
       rw [vx,wu (by omega)]
       have h2:(((5:ℕ):ℂ) - 1)*(((5:ℕ):ℂ) - 4)/2=2:=by norm_num
       rw [h2];ext v;simp
     have:=qE (qk h6) ht
     obtain ⟨e',_⟩:=h6
     exact ⟨va (hc.symm.trans this),by rw [e'.finrank_eq,vo (by omega)]⟩
    ·right;right;right;right;right;right
     have:=qE (qk h7) (zi (m:=5) (by omega))
     have h':=va (hc.symm.trans this);norm_num at h'
     obtain ⟨e',_⟩:=h7;exact ⟨h',by rw [e'.finrank_eq,wt (by omega)]⟩
   obtain ⟨kp,Wp,hWp,hWp_irr,_,hWp_dim⟩:=qT (q6 (q8 (q8 ρ)) Vp hVp)
   obtain ⟨km,Wm,hWm,hWm_irr,_,hWm_dim⟩:=qT (q6 (q8 (q8 ρ)) Vm hVm)
   have h11:1≤ kp:=by
    by_contra h0;have hk0:kp=0:=by omega
    subst hk0;simp only [Finset.univ_eq_empty,Finset.sum_empty] at hWp_dim
    obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hVp_ne
    have h25:0< Module.finrank ℂ Vp :=
     (Module.finrank_pos_iff (R:=ℂ) (M:=Vp)).mpr ⟨⟨⟨v,hv⟩,0,fun h=>hv0 (congr_arg Subtype.val h)⟩⟩
    omega
   have h12:1≤ km:=by
    by_contra h0;have hk0:km=0:=by omega
    subst hk0;simp only [Finset.univ_eq_empty,Finset.sum_empty] at hWm_dim
    obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hVm_ne
    have h25:0< Module.finrank ℂ Vm :=
     (Module.finrank_pos_iff (R:=ℂ) (M:=Vm)).mpr ⟨⟨⟨v,hv⟩,0,fun h=>hv0 (congr_arg Subtype.val h)⟩⟩
    omega
   have hp0:=h15 _ (hWp_irr ⟨0,h11⟩) (qZ hCp (Wp ⟨0,h11⟩) (hWp ⟨0,h11⟩))
   have hm0:=h15 _ (hWm_irr ⟨0,h12⟩) (qZ hCm (Wm ⟨0,h12⟩) (hWm ⟨0,h12⟩))
   have h8:Module.finrank ℂ V=Module.finrank ℂ Vp+Module.finrank ℂ Vm :=
    (Submodule.finrank_add_eq_of_isCompl hC).symm
   have h18:(2*c₁ - c₂+1=2∧2*c₁ - c₂ - 1=0) ∨
     (2*c₁ - c₂+1=0∧2*c₁ - c₂ - 1=-2):=by
    have h20:(2*c₁ - c₂+1) - (2*c₁ - c₂ - 1)=2:=by ring
    rcases hp0 with hp | hp | hp | hp | ⟨hp,_⟩ | ⟨hp,_⟩ | ⟨hp,_⟩ <;>
    rcases hm0 with hm | hm | hm | hm | ⟨hm,_⟩ | ⟨hm,_⟩ | ⟨hm,_⟩ <;>
    (try rw [hp,hm] at h20;try norm_num at h20;try simp [hp,hm])
   rcases h18 with ⟨hp2,hm0'⟩ | ⟨hp0',hm2⟩
   ·have h22:∀ i:Fin kp,Module.finrank ℂ (Wp i)=5:=fun i=>by
     have h:=h15 _ (hWp_irr i) (qZ hCp (Wp i) (hWp i))
     rw [hp2] at h;rcases h with h | h | h | h | ⟨_,hd⟩ | ⟨h,_⟩ | ⟨h,_⟩
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact hd
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
    have h26:∀ i:Fin km,Module.finrank ℂ (Wm i)=6:=fun i=>by
     have h:=h15 _ (hWm_irr i) (qZ hCm (Wm i) (hWm i))
     rw [hm0'] at h;rcases h with h | h | h | h | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,hd⟩
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact hd
    simp_rw [h22,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hWp_dim
    simp_rw [h26,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hWm_dim
    rcases eq_or_lt_of_le h11 with h1 | h2
    ·rcases eq_or_lt_of_le h12 with h3 | h4 <;> omega
    ·omega
   ·have h23:∀ i:Fin kp,Module.finrank ℂ (Wp i)=6:=fun i=>by
     have h:=h15 _ (hWp_irr i) (qZ hCp (Wp i) (hWp i))
     rw [hp0'] at h;rcases h with h | h | h | h | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,hd⟩
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact hd
    have h21:∀ i:Fin km,Module.finrank ℂ (Wm i)=5:=fun i=>by
     have h:=h15 _ (hWm_irr i) (qZ hCm (Wm i) (hWm i))
     rw [hm2] at h;rcases h with h | h | h | h | ⟨h,_⟩ | ⟨_,hd⟩ | ⟨h,_⟩
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact absurd h (by norm_num)
     · exact hd
     · exact absurd h (by norm_num)
    simp_rw [h23,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hWp_dim
    simp_rw [h21,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hWm_dim
    rcases eq_or_lt_of_le h11 with h1 | h2
    ·rcases eq_or_lt_of_le h12 with h3 | h4 <;> omega
    ·omega
  ·
   have h14:k≠0:=by
    intro hk0;subst hk0;simp at hW_dim
    have h25:0< Module.finrank ℂ V:=Module.finrank_pos_iff.mpr hρ.1
    omega
   have hk2:2≤ k:=by omega
   by_cases hk3:3≤ k
   ·have hge:5*k≤ ∑ i:Fin k,Module.finrank ℂ (W i):=by
     calc 5*k=∑ _:Fin k,5:=by simp [mul_comm]
       _≤ ∑ i:Fin k,Module.finrank ℂ (W i):=sum_le_sum (fun i _=>by
        rcases h17 i with h5 | h9 <;> omega)
    omega
   ·have h16:k=2:=by omega
    subst h16
    rw [Fin.sum_univ_two] at hW_dim
    rcases h17 0 with h0 | h0 <;> rcases h17 1 with h1 | h1 <;> omega
lemma qju {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ:Equiv.Perm (Fin 8) →* Module.End ℂ V} (hρ:qx ρ) (h2:zn 8 ρ) :
  14≤ Module.finrank ℂ V:=by
 obtain ⟨k,W,hW,hW_irr,_,hW_dim⟩:=qT (q8 ρ)
 by_cases hsh:∃ i:Fin k,zH 7 (q6 (q8 ρ) (W i) (hW i))
 ·obtain ⟨i,hi⟩:=hsh
  have:=wP (m:=7) (by omega) hρ h2 (hW i) hi
  omega
 ·push Not at hsh
  have h1:0< k:=by
   by_contra h0;have hk0:k=0:=by omega
   subst hk0;simp only [Finset.univ_eq_empty,Finset.sum_empty] at hW_dim
   have h3:0< Module.finrank ℂ V:=Module.finrank_pos_iff.mpr hρ.1
   omega
  have h0:=qht (hW_irr ⟨0,h1⟩) (hsh ⟨0,h1⟩)
  have hle:=Finset.single_le_sum (fun i _=>Nat.zero_le (Module.finrank ℂ (W i)))
   (mem_univ (⟨0,h1⟩:Fin k))
  omega
lemma vU {k:ℕ} {V U:Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  {ρ:Equiv.Perm (Fin k) →* Module.End ℂ V}
  {Vp Vm:Submodule ℂ V} (hVp:qW ρ Vp) (hVm:qW ρ Vm)
  (hC:IsCompl Vp Vm) {a:ℂ}
  (hCp:qd (q6 ρ Vp hVp)=(a+1)•LinearMap.id)
  (hCm:qd (q6 ρ Vm hVm)=(a - 1)•LinearMap.id)
  (τ:Equiv.Perm (Fin k) →* Module.End ℂ U) (hτ:qx τ) {c:ℂ}
  (hc:qd τ=c•LinearMap.id)
  (h4:ql (q0 ρ) (q0 τ)=1) :
  c=a+1∨c=a - 1:=by
 have hch:q0 ρ=fun g =>
   q0 (q6 ρ Vp hVp) g+q0 (q6 ρ Vm hVm) g :=
  funext (zj ρ hVp hVm hC)
 rw [hch,vm] at h4
 obtain ⟨mp,hmp,hiffp⟩:=qM (q6 ρ Vp hVp) hτ
 obtain ⟨mm,hmm,hiffm⟩:=qM (q6 ρ Vm hVm) hτ
 rw [hmp,hmm] at h4
 have h3:mp+mm=1:=Nat.cast_injective (by push_cast;exact h4)
 haveI:=hτ.1
 by_cases hmp_pos:0< mp
 ·left
  obtain ⟨W,hW,hWeq⟩:=hiffp.mp hmp_pos
  have h1':=qZ hCp W hW
  have h2':=qE hWeq h1'
  exact va (hc.symm.trans h2')
 ·right
  have h0:0< mm:=by omega
  obtain ⟨W,hW,hWeq⟩:=hiffm.mp h0
  have h1':=qZ hCm W hW
  have h2':=qE hWeq h1'
  exact va (hc.symm.trans h2')
lemma qag {a x y:ℂ} {d:ℕ} (hd:5≤ d)
  (hx:x=a+1∨x=a - 1) (hy:y=a+1∨y=a - 1)
  (h3:y - x=(d:ℂ)∨x - y=(d:ℂ)):False:=by
 have hxy:y - x=0∨y - x=2∨y - x=-2:=by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  ·left;ring
  ·right;right;ring
  ·right;left;ring
  ·left;ring
 have h1:∀ s:ℂ,s=(d:ℂ)∨s=-(d:ℂ)→ s≠0∧s≠2∧s≠-2:=by
  intro s hs
  refine ⟨?_,?_,?_⟩
  ·intro h0;rcases hs with h | h <;> rw [h0] at h
   ·have:d=0:=Nat.cast_eq_zero.mp h.symm;omega
   ·have:(d:ℂ)=0:=by linear_combination h
    have:d=0:=Nat.cast_eq_zero.mp this;omega
  ·intro h2;rcases hs with h | h <;> rw [h2] at h
   ·have:(d:ℂ)=((2:ℕ):ℂ):=by simpa using h.symm
    have:d=2:=Nat.cast_injective this;omega
   ·have:((d+2:ℕ):ℂ)=0:=by push_cast;linear_combination h
    have:d+2=0:=Nat.cast_eq_zero.mp this;omega
  ·intro hm2;rcases hs with h | h <;> rw [hm2] at h
   ·have:((d+2:ℕ):ℂ)=0:=by push_cast;linear_combination -h
    have:d+2=0:=Nat.cast_eq_zero.mp this;omega
   ·have:(d:ℂ)=((2:ℕ):ℂ):=by push_cast;linear_combination h
    have:d=2:=Nat.cast_injective this;omega
 have hs:y - x=(d:ℂ)∨y - x=-(d:ℂ):=by
  rcases h3 with h | h
  ·exact Or.inl h
  ·exact Or.inr (by linear_combination -h)
 obtain ⟨h0,h2,hm2⟩:=h1 (y - x) hs
 rcases hxy with h | h | h <;> contradiction
lemma qgj {k:ℕ} (hk:7≤ k) {V:Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ₁:Equiv.Perm (Fin (k+1)) →* Module.End ℂ V}
  (h1:qj ρ₁ (qz (k+1))∨qj ρ₁ (qD (k+1)) ∨
     qj ρ₁ (qo (qz (k+1)))∨qj ρ₁ (qo (qD (k+1))))
  {Vp Vm:Submodule ℂ V} (hVp:qW (q8 ρ₁) Vp) (hVm:qW (q8 ρ₁) Vm)
  (hC:IsCompl Vp Vm) {a:ℂ}
  (hCp:qd (q6 (q8 ρ₁) Vp hVp)=(a+1)•LinearMap.id)
  (hCm:qd (q6 (q8 ρ₁) Vm hVm)=(a - 1)•LinearMap.id):False:=by
 obtain ⟨hs_irr,ha_irr,_,_,hs_std_ne,_,ha_std_ne⟩:=vA (m:=k) (by omega)
 have h0:=vf (m:=k) (by omega)
 rcases h1 with hs | ha | hts | hta
 ·
  have hch:q0 (q8 ρ₁)=fun g=>q0 (qz k) g+q0 (qK k) g:=by
   ext g
   rw [zf,congr_fun (qq hs) _,wE (by omega),
    zz,qbb,wE (by omega),vN (by omega)]
   push_cast;ring
  have h6:ql (q0 (q8 ρ₁)) (q0 (qz k))=1:=by
   rw [hch,vm,qr hs_irr,
    qv hs_irr h0 hs_std_ne,add_zero]
  have h5:ql (q0 (q8 ρ₁)) (q0 (qK k))=1:=by
   rw [hch,vm,qv h0 hs_irr (fun h=>hs_std_ne (qk h)),
    qr h0,zero_add]
  have hc1:=vU hVp hVm hC hCp hCm (qz k) hs_irr (wu (by omega)) h6
  have hc2:=vU hVp hVm hC hCp hCm (qK k) h0 (vK (by omega)) h5
  exact qag (d:=k - 2) (by omega) hc1 hc2 (Or.inl (by rw [Nat.cast_sub (by omega)];ring))
 ·
  have hch:q0 (q8 ρ₁)=fun g=>q0 (qD k) g+q0 (qK k) g:=by
   ext g
   rw [zf,congr_fun (qq ha) _,wp (by omega),
    zz,qbb,wp (by omega),vN (by omega)]
   push_cast;ring
  have h7:ql (q0 (q8 ρ₁)) (q0 (qD k))=1:=by
   rw [hch,vm,qr ha_irr,
    qv ha_irr h0 ha_std_ne,add_zero]
  have h5:ql (q0 (q8 ρ₁)) (q0 (qK k))=1:=by
   rw [hch,vm,
    qv h0 ha_irr (fun h=>ha_std_ne (qk h)),
    qr h0,zero_add]
  have hc1:=vU hVp hVm hC hCp hCm (qD k) ha_irr (zi (by omega)) h7
  have hc2:=vU hVp hVm hC hCp hCm (qK k) h0 (vK (by omega)) h5
  exact qag (d:=k) (by omega) hc1 hc2 (Or.inl (by ring))
 ·
  have hch:q0 (q8 ρ₁)=fun g =>
    q0 (qo (qz k)) g+q0 (qo (qK k)) g:=by
   ext g
   rw [zf,congr_fun (qq hts) _,zc,zy,
    wE (by omega),zz,qbb,
    zc,zc,wE (by omega),vN (by omega)]
   push_cast;ring
  have hne:¬ qj (qo (qz k)) (qo (qK k)):=fun h=>by
   have:=vn h;rw [qV,qV] at this
   exact hs_std_ne this
  have h6:ql (q0 (q8 ρ₁)) (q0 (qo (qz k)))=1:=by
   rw [hch,vm,qr (qB hs_irr),
    qv (qB hs_irr) (qB h0) hne,add_zero]
  have h5:ql (q0 (q8 ρ₁)) (q0 (qo (qK k)))=1:=by
   rw [hch,vm,
    qv (qB h0) (qB hs_irr) (fun h=>hne (qk h)),
    qr (qB h0),zero_add]
  have h4:qd (qo (qz k))=(-(((k:ℂ) - 1)*((k:ℂ) - 4)/2))•LinearMap.id:=by
   rw [vx,wu (by omega)];ext v;simp
  have h2:qd (qo (qK k))=(-((k:ℂ)*((k:ℂ) - 3)/2))•LinearMap.id:=by
   rw [vx,vK (by omega)];ext v;simp
  have hc1:=vU hVp hVm hC hCp hCm _ (qB hs_irr) h4 h6
  have hc2:=vU hVp hVm hC hCp hCm _ (qB h0) h2 h5
  exact qag (d:=k - 2) (by omega) hc1 hc2 (Or.inr (by rw [Nat.cast_sub (by omega)];ring))
 ·
  have hch:q0 (q8 ρ₁)=fun g =>
    q0 (qo (qD k)) g+q0 (qo (qK k)) g:=by
   ext g
   rw [zf,congr_fun (qq hta) _,zc,zy,
    wp (by omega),zz,qbb,
    zc,zc,wp (by omega),vN (by omega)]
   push_cast;ring
  have hne:¬ qj (qo (qD k)) (qo (qK k)):=fun h=>by
   have:=vn h;rw [qV,qV] at this
   exact ha_std_ne this
  have h7:ql (q0 (q8 ρ₁)) (q0 (qo (qD k)))=1:=by
   rw [hch,vm,qr (qB ha_irr),
    qv (qB ha_irr) (qB h0) hne,add_zero]
  have h5:ql (q0 (q8 ρ₁)) (q0 (qo (qK k)))=1:=by
   rw [hch,vm,
    qv (qB h0) (qB ha_irr) (fun h=>hne (qk h)),
    qr (qB h0),zero_add]
  have h3:qd (qo (qD k))=(-((k:ℂ)*((k:ℂ) - 5)/2))•LinearMap.id:=by
   rw [vx,zi (by omega)];ext v;simp
  have h2:qd (qo (qK k))=(-((k:ℂ)*((k:ℂ) - 3)/2))•LinearMap.id:=by
   rw [vx,vK (by omega)];ext v;simp
  have hc1:=vU hVp hVm hC hCp hCm _ (qB ha_irr) h3 h7
  have hc2:=vU hVp hVm hC hCp hCm _ (qB h0) h2 h5
  exact qag (d:=k) (by omega) hc1 hc2 (Or.inr (by ring))
theorem qhn:∀ m:ℕ,5≤ m →
  ∀ {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
   {ρ:Equiv.Perm (Fin m) →* Module.End ℂ V},
   qx ρ→ zn m ρ→ dimBound m≤ Module.finrank ℂ V:=by
 intro m
 induction m using Nat.strongRecOn with
 | ind m ih =>
  intro hm V _ _ _ ρ hρ hdeep
  match m with
  | 5=>rcases qfg hρ hdeep with h | h <;> simp [dimBound,h]
  | 6=>rcases qhs hρ hdeep with h | h <;> simp [dimBound] <;> omega
  | 7=>have:=qht hρ hdeep;simp [dimBound];omega
  | 8=>have:=qju hρ hdeep;simp [dimBound];omega
  | n+9 =>
   obtain ⟨k,W,hW,hW_irr,_,hW_dim⟩:=qT (q8 ρ)
   by_cases hsh:∃ i:Fin k,zH (n+8) (q6 (q8 ρ) (W i) (hW i))
   ·obtain ⟨i,hi⟩:=hsh
    have hle:=wP (m:=n+8) (by omega) hρ hdeep (hW i) hi
    simp only [dimBound]
    exact (min_le_left _ _).trans (by simpa using hle)
   ·push Not at hsh
    by_cases hk1:k=1
    ·subst hk1
     rw [Fin.sum_univ_one] at hW_dim
     have h18:W 0=⊤:=Submodule.eq_top_of_finrank_eq hW_dim.symm
     have he:qj (q8 ρ) (q6 (q8 ρ) (W 0) (hW 0)) :=
      ⟨{
        toFun:=fun v=>⟨v,by rw [h18];trivial⟩
        invFun:=fun x=>x.1
        map_add':=fun _ _=>rfl
        map_smul':=fun _ _=>rfl
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl },fun _ _=>rfl⟩
     have h7:qx (q8 ρ):=by
      obtain ⟨e,he'⟩:=he
      haveI:=(hW_irr 0).1
      refine ⟨⟨⟨e.symm 0,e.symm (Classical.choose (exists_ne (0:W 0))),fun h =>
       Classical.choose_spec (exists_ne (0:W 0)) (e.symm.injective h.symm)⟩⟩,fun Z hZ=>?_⟩
      let Z':Submodule ℂ (W 0):=Z.map e.toLinearMap
      have hZ':qW (q6 (q8 ρ) (W 0) (hW 0)) Z':=by
       rintro g _ ⟨x,hx,rfl⟩;exact ⟨q8 ρ g x,hZ g x hx,he' g x⟩
      rcases (hW_irr 0).2 Z' hZ' with hbot | h18'
      ·left;rw [Submodule.eq_bot_iff];intro v hv
       have:e v∈(⊥:Submodule ℂ (W 0)):=by rw [← hbot];exact ⟨v,hv,rfl⟩
       exact e.map_eq_zero_iff.mp this
      ·right;rw [Submodule.eq_top_iff'];intro v
       have:e v∈Z':=by rw [h18'];trivial
       obtain ⟨u,hu,huv⟩:=this;rwa [← e.injective huv]
     have h0:zn (n+8) (q8 ρ):=fun hs=>by
      apply hsh 0
      rcases hs with h1 | h2 | h3 | h4
      ·exact Or.inl (qR (qk he) h1)
      ·exact Or.inr (Or.inl (qR (qk he) h2))
      ·exact Or.inr (Or.inr (Or.inl (qR (qk he) h3)))
      ·exact Or.inr (Or.inr (Or.inr (qR (qk he) h4)))
     obtain ⟨c₂,hc₂⟩:=qcc hρ (qd ρ) (zG ρ)
     obtain ⟨c₁,hc₁⟩:=qcc h7 (qd (q8 ρ)) (zG (q8 ρ))
     obtain ⟨Vp,Vm,hVp,hVm,hVp_ne,hVm_ne,hC,hCp,hCm⟩ :=
      qas (m:=n+7) (by omega) hρ hdeep h7 hc₂ hc₁
     have h12:∀ (U:Submodule ℂ V) (hU:qW (q8 (q8 ρ)) U),
       ¬ zH (n+7) (q6 (q8 (q8 ρ)) U hU):=fun U hU hUsh=>by
      have h4:=qcm (m:=n+7) (by omega) h7 h0 hU hUsh
      exact qgj (k:=n+7) (by omega) h4 hVp hVm hC hCp hCm
     have h13:Nontrivial Vp:=by
      obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hVp_ne
      exact ⟨⟨⟨v,hv⟩,0,fun h=>hv0 (congr_arg Subtype.val h)⟩⟩
     have h10:Nontrivial Vm:=by
      obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hVm_ne
      exact ⟨⟨⟨v,hv⟩,0,fun h=>hv0 (congr_arg Subtype.val h)⟩⟩
     obtain ⟨Up',hUp',hUp'_irr⟩:=wX (q6 (q8 (q8 ρ)) Vp hVp)
     obtain ⟨Um',hUm',hUm'_irr⟩:=wX (q6 (q8 (q8 ρ)) Vm hVm)
     let Up:Submodule ℂ V:=Up'.map Vp.subtype
     let Um:Submodule ℂ V:=Um'.map Vm.subtype
     have h9:qW (q8 (q8 ρ)) Up:=by
      rintro g _ ⟨x,hx,rfl⟩;exact ⟨q6 (q8 (q8 ρ)) Vp hVp g x,hUp' g x hx,rfl⟩
     have h8:qW (q8 (q8 ρ)) Um:=by
      rintro g _ ⟨x,hx,rfl⟩;exact ⟨q6 (q8 (q8 ρ)) Vm hVm g x,hUm' g x hx,rfl⟩
     have h22:qj (q6 (q6 (q8 (q8 ρ)) Vp hVp) Up' hUp')
       (q6 (q8 (q8 ρ)) Up h9) :=
      ⟨{
        toFun:=fun (x:Up')=>⟨x.1.1,⟨x.1,x.2,rfl⟩⟩
        invFun:=fun (y:Up)=>⟨⟨y.1,by rcases y.2 with ⟨z,_,hz⟩;rw [← hz];exact z.2⟩,by
         rcases y.2 with ⟨z,hz,hzy⟩
         have h20:(⟨y.1,by rw [← hzy];exact z.2⟩:Vp)=z:=Subtype.ext hzy.symm
         rwa [h20]⟩
        map_add':=fun _ _=>rfl
        map_smul':=fun _ _=>rfl
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl },fun _ _=>rfl⟩
     have h19:qj (q6 (q6 (q8 (q8 ρ)) Vm hVm) Um' hUm')
       (q6 (q8 (q8 ρ)) Um h8) :=
      ⟨{
        toFun:=fun (x:Um')=>⟨x.1.1,⟨x.1,x.2,rfl⟩⟩
        invFun:=fun (y:Um)=>⟨⟨y.1,by rcases y.2 with ⟨z,_,hz⟩;rw [← hz];exact z.2⟩,by
         rcases y.2 with ⟨z,hz,hzy⟩
         have h20:(⟨y.1,by rw [← hzy];exact z.2⟩:Vm)=z:=Subtype.ext hzy.symm
         rwa [h20]⟩
        map_add':=fun _ _=>rfl
        map_smul':=fun _ _=>rfl
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl },fun _ _=>rfl⟩
     have h5:zn (n+7) (q6 (q6 (q8 (q8 ρ)) Vp hVp) Up' hUp'):=fun hs=>by
      apply h12 Up h9
      rcases hs with h1 | h2 | h3 | h4
      ·exact Or.inl (qR (qk h22) h1)
      ·exact Or.inr (Or.inl (qR (qk h22) h2))
      ·exact Or.inr (Or.inr (Or.inl (qR (qk h22) h3)))
      ·exact Or.inr (Or.inr (Or.inr (qR (qk h22) h4)))
     have h6:zn (n+7) (q6 (q6 (q8 (q8 ρ)) Vm hVm) Um' hUm'):=fun hs=>by
      apply h12 Um h8
      rcases hs with h1 | h2 | h3 | h4
      ·exact Or.inl (qR (qk h19) h1)
      ·exact Or.inr (Or.inl (qR (qk h19) h2))
      ·exact Or.inr (Or.inr (Or.inl (qR (qk h19) h3)))
      ·exact Or.inr (Or.inr (Or.inr (qR (qk h19) h4)))
     have hdp:=ih (n+7) (by omega) (by omega) hUp'_irr h5
     have hdm:=ih (n+7) (by omega) (by omega) hUm'_irr h6
     have h15:Module.finrank ℂ Up'≤ Module.finrank ℂ Vp:=Submodule.finrank_le Up'
     have h14:Module.finrank ℂ Um'≤ Module.finrank ℂ Vm:=Submodule.finrank_le Um'
     have h17:=Submodule.finrank_add_eq_of_isCompl hC
     simp only [dimBound]
     exact (min_le_right _ _).trans (by omega)
    ·
     have h11:k≠0:=by
      intro hk0;subst hk0;simp at hW_dim
      have h23:0< Module.finrank ℂ V:=Module.finrank_pos_iff.mpr hρ.1
      omega
     have hk2:2≤ k:=by omega
     have h21:∀ i:Fin k,dimBound (n+8)≤ Module.finrank ℂ (W i) :=
      fun i=>ih (n+8) (by omega) (by omega) (hW_irr i) (hsh i)
     have h16:=qhj (n+7) (by omega)
     have hge:2*dimBound (n+7)≤ Module.finrank ℂ V:=by
      rw [hW_dim]
      calc 2*dimBound (n+7)≤ k*dimBound (n+8):=Nat.mul_le_mul hk2 h16
       _=∑ _:Fin k,dimBound (n+8):=by simp
       _≤ ∑ i:Fin k,Module.finrank ℂ (W i):=sum_le_sum (fun i _=>h21 i)
     simp only [dimBound]
     exact (min_le_right _ _).trans hge
theorem qeg {m:ℕ} (hm:5≤ m)
  (E:Submodule ℂ (Equiv.Perm (Fin m)→ ℂ))
  (h29:E≠⊥)
  (h15:qW (vk (G:=Equiv.Perm (Fin m))) E)
  (h10:∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (x*g))∈E)
  (h7:∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then f g else 0)=0)
  (h6:∀ f∈E,∀ a b:Fin m,
   (∑ g:Equiv.Perm (Fin m),if g a=b then sgnC g*f g else 0)=0) :
  (dimBound m)^2≤ Module.finrank ℂ E:=by
 have h12:∃ d:ℕ,∃ W:Submodule ℂ (Equiv.Perm (Fin m)→ ℂ),
   W≤ E∧W≠⊥∧qW vk W∧Module.finrank ℂ W=d :=
  ⟨Module.finrank ℂ E,E,le_refl E,h29,h15,rfl⟩
 let d₀:=Nat.find h12
 obtain ⟨W,hW_le,hW_ne,hW_inv,hW_dim⟩:=Nat.find_spec h12
 have h19:qx (q6 vk W hW_inv):=by
  have h25:Nontrivial W:=by
   obtain ⟨f,hf,hf0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
   exact ⟨⟨⟨f,hf⟩,0,fun h=>hf0 (congr_arg Subtype.val h)⟩⟩
  refine ⟨h25,fun Z hZ=>?_⟩
  by_cases hZb:Z=⊥
  ·exact Or.inl hZb
  ·right
   let Z_up:Submodule ℂ (Equiv.Perm (Fin m)→ ℂ):=Z.map W.subtype
   have h14:Z_up≤ W:=by rintro _ ⟨x,_,rfl⟩;exact x.2
   have h26:Z_up≠⊥:=by
    obtain ⟨x,hx,hx0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hZb
    intro hbot
    have:x.1∈(⊥:Submodule ℂ (Equiv.Perm (Fin m)→ ℂ)):=by rw [← hbot];exact ⟨x,hx,rfl⟩
    exact hx0 (Subtype.ext this)
   have h22:qW vk Z_up:=by
    rintro g _ ⟨x,hx,rfl⟩;exact ⟨q6 vk W hW_inv g x,hZ g x hx,rfl⟩
   have h20:Module.finrank ℂ Z_up=Module.finrank ℂ Z :=
    (Submodule.equivMapOfInjective W.subtype (Submodule.subtype_injective W) Z).finrank_eq.symm
   have h31:d₀≤ Module.finrank ℂ Z_up :=
    Nat.find_min' h12 ⟨Z_up,h14.trans hW_le,h26,h22,rfl⟩
   have h27:Module.finrank ℂ Z≤ Module.finrank ℂ W:=Submodule.finrank_le Z
   exact Submodule.eq_top_of_finrank_eq (by omega)
 have h5:∀ (f:Equiv.Perm (Fin m)→ ℂ) (α:Fin m→ Fin m→ ℂ),
   f∈E→ (∀ g,f g=∑ a:Fin m,∑ b:Fin m,α a b*if g a=b then 1 else 0)→ f=0:=by
  intro f α hfE hf_eq
  have h28:(∑ g:Equiv.Perm (Fin m),star (f g)*f g)=0:=by
   have h23:∀ g,star (f g)=∑ a:Fin m,∑ b:Fin m,star (α a b)*if g a=b then 1 else 0:=fun g=>by
    rw [hf_eq g,star_sum]
    refine sum_congr rfl (fun a _=>?_)
    rw [star_sum]
    refine sum_congr rfl (fun b _=>?_)
    rw [star_mul'];split_ifs <;> simp [mul_comm]
   simp_rw [h23,sum_mul]
   rw [sum_comm]
   refine Finset.sum_eq_zero (fun a _=>?_)
   rw [sum_comm]
   refine Finset.sum_eq_zero (fun b _=>?_)
   have h24:∀ g:Equiv.Perm (Fin m),
     star (α a b)*(if g a=b then (1:ℂ) else 0)*f g =
      star (α a b)*if g a=b then f g else 0:=fun g=>by split_ifs <;> simp
   simp_rw [h24,← mul_sum,h7 f hfE a b,mul_zero]
  have h32:=congr_arg Complex.re h28
  rw [Complex.re_sum,Complex.zero_re] at h32
  have hnn:∀ g:Equiv.Perm (Fin m),0≤ (star (f g)*f g).re:=fun g=>by
   rw [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
   nlinarith [sq_nonneg (f g).re,sq_nonneg (f g).im]
  ext g
  have hg0:(star (f g)*f g).re=0 :=
   (Finset.sum_eq_zero_iff_of_nonneg (fun x _=>hnn x)).mp h32 g (mem_univ g)
  rw [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im] at hg0
  apply Complex.ext
  ·simp only [Pi.zero_apply,Complex.zero_re];nlinarith [sq_nonneg (f g).re,sq_nonneg (f g).im]
  ·simp only [Pi.zero_apply,Complex.zero_im];nlinarith [sq_nonneg (f g).re,sq_nonneg (f g).im]
 have h0:∀ (f:Equiv.Perm (Fin m)→ ℂ) (α:Fin m→ Fin m→ ℂ),
   f∈E→ (∀ g,f g=sgnC g*∑ a:Fin m,∑ b:Fin m,α a b*if g a=b then 1 else 0)→ f=0:=by
  intro f α hfE hf_eq
  have h8:∀ g:Equiv.Perm (Fin m),star (sgnC g)=sgnC g:=fun g=>by
   simp [sgnC]
  have h28:(∑ g:Equiv.Perm (Fin m),star (f g)*f g)=0:=by
   have h23:∀ g,star (f g) =
     sgnC g*∑ a:Fin m,∑ b:Fin m,star (α a b)*if g a=b then 1 else 0:=fun g=>by
    rw [hf_eq g,star_mul',h8,star_sum]
    congr 1;refine sum_congr rfl (fun a _=>?_)
    rw [star_sum];refine sum_congr rfl (fun b _=>?_)
    rw [star_mul'];split_ifs <;> simp [mul_comm]
   have h30:∀ g,star (f g)*f g =
     ∑ a:Fin m,∑ b:Fin m,star (α a b)*if g a=b then sgnC g*f g else 0:=fun g=>by
    rw [h23 g,mul_comm (sgnC g),mul_assoc,sum_mul]
    refine sum_congr rfl (fun a _=>?_)
    rw [sum_mul]
    refine sum_congr rfl (fun b _=>by split_ifs <;> ring)
   simp_rw [h30]
   rw [sum_comm]
   refine Finset.sum_eq_zero (fun a _=>?_)
   rw [sum_comm]
   refine Finset.sum_eq_zero (fun b _=>?_)
   rw [← mul_sum,h6 f hfE a b,mul_zero]
  have h32:=congr_arg Complex.re h28
  rw [Complex.re_sum,Complex.zero_re] at h32
  have hnn:∀ g:Equiv.Perm (Fin m),0≤ (star (f g)*f g).re:=fun g=>by
   rw [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
   nlinarith [sq_nonneg (f g).re,sq_nonneg (f g).im]
  ext g
  have hg0:(star (f g)*f g).re=0 :=
   (Finset.sum_eq_zero_iff_of_nonneg (fun x _=>hnn x)).mp h32 g (mem_univ g)
  rw [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im] at hg0
  apply Complex.ext
  ·simp only [Pi.zero_apply,Complex.zero_re];nlinarith [sq_nonneg (f g).re,sq_nonneg (f g).im]
  ·simp only [Pi.zero_apply,Complex.zero_im];nlinarith [sq_nonneg (f g).re,sq_nonneg (f g).im]
 have h11:zn m (q6 vk W hW_inv):=by
  haveI:=h19.1
  obtain ⟨f,hf0⟩:=exists_ne (0:W)
  have h18:f.1≠0:=fun h=>hf0 (Subtype.ext h)
  rintro (h1 | h2 | h3 | h4)
  ·
   obtain ⟨e,he⟩:=h1
   have h9:∀ g:Equiv.Perm (Fin m),f.1 g=f.1 1:=fun g=>by
    have hfg:(q6 vk W hW_inv g⁻¹ f).1 1=f.1 g:=by
     change f.1 ((g⁻¹)⁻¹*1)=f.1 g;simp
    have h33:q6 vk W hW_inv g⁻¹ f=f:=by
     apply e.injective;rw [he];rfl
    rw [← hfg,h33]
   apply h18
   refine h5 f.1 (fun a _=>if a=⟨0,by omega⟩ then f.1 1 else 0) (hW_le f.2) (fun g=>?_)
   rw [h9 g]
   have h1':(∑ a:Fin m,∑ b:Fin m,(if a=⟨0,by omega⟩ then f.1 1 else 0)*if g a=b then 1 else 0) =
     ∑ b:Fin m,f.1 1*if g ⟨0,by omega⟩=b then 1 else 0:=by
    rw [sum_eq_single ⟨0,by omega⟩]
    ·simp
    ·intro a _ ha;simp [ha]
    ·intro h;exact (h (mem_univ _)).elim
   rw [h1',← mul_sum];simp
  ·
   obtain ⟨e,he⟩:=h2
   have h17:∀ g:Equiv.Perm (Fin m),f.1 g=sgnC g*f.1 1:=fun g=>by
    have hfg:(q6 vk W hW_inv g⁻¹ f).1 1=f.1 g:=by
     change f.1 ((g⁻¹)⁻¹*1)=f.1 g;simp
    have h33:q6 vk W hW_inv g⁻¹ f=sgnC g•f:=by
     apply e.injective;rw [he,map_smul];simp [zv,qjq]
    rw [← hfg,h33];rfl
   apply h18
   refine h0 f.1 (fun a _=>if a=⟨0,by omega⟩ then f.1 1 else 0) (hW_le f.2) (fun g=>?_)
   rw [h17 g];congr 1
   have h1':(∑ a:Fin m,∑ b:Fin m,(if a=⟨0,by omega⟩ then f.1 1 else 0)*if g a=b then 1 else 0) =
     ∑ b:Fin m,f.1 1*if g ⟨0,by omega⟩=b then 1 else 0:=by
    rw [sum_eq_single ⟨0,by omega⟩]
    ·simp
    ·intro a _ ha;simp [ha]
    ·intro h;exact (h (mem_univ _)).elim
   rw [h1',← mul_sum];simp
  ·
   obtain ⟨e,he⟩:=h3
   let ev1:vd m →ₗ[ℂ] ℂ :=
    {
     toFun:=fun v=>(e.symm v).1 1
     map_add':=fun u v=>by simp
     map_smul':=fun c v=>by simp }
   let proj:(Fin m→ ℂ) →ₗ[ℂ] vd m :=
    (vd m).projectionOnto (qcl m) (zh (by omega))
   let ψ:(Fin m→ ℂ) →ₗ[ℂ] ℂ:=ev1.comp proj
   have hψ_std:∀ v:vd m,ψ v.1=ev1 v:=fun v =>
    congr_arg ev1 (Submodule.projectionOnto_apply_left (zh (by omega)) v)
   let c:Fin m→ ℂ:=fun a=>ψ (Pi.single a 1)
   have hψ_eq:∀ v:Fin m→ ℂ,ψ v=∑ a:Fin m,c a*v a:=fun v=>by
    have hv:v=∑ a:Fin m,v a•Pi.single a (1:ℂ):=by
     ext i;simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs=>rw [hv]
    rw [map_sum]
    refine sum_congr rfl (fun a _=>by rw [map_smul,smul_eq_mul];dsimp [c];ring)
   apply h18
   refine h5 f.1 (fun a b=>c a*(e f).1 b) (hW_le f.2) (fun g=>?_)
   have hfg:f.1 g=ev1 (e (q6 vk W hW_inv g⁻¹ f)):=by
    dsimp [ev1];rw [e.symm_apply_apply];change f.1 g=f.1 ((g⁻¹)⁻¹*1);simp
   rw [hfg,he,← hψ_std,hψ_eq]
   refine sum_congr rfl (fun a _=>?_)
   change c a*(e f).1 ((g⁻¹)⁻¹ a)=∑ b:Fin m,c a*(e f).1 b*if g a=b then 1 else 0
   rw [inv_inv]
   have h13:(∑ b:Fin m,c a*(e f).1 b*if g a=b then (1:ℂ) else 0) =
     c a*(e f).1 (g a):=by
    rw [sum_eq_single (g a)]
    ·simp
    ·intro b _ hba;simp [hba.symm]
    ·intro h;exact (h (mem_univ _)).elim
   exact h13.symm
  ·
   obtain ⟨e,he⟩:=h4
   let ev1:vd m →ₗ[ℂ] ℂ :=
    {
     toFun:=fun v=>(e.symm v).1 1
     map_add':=fun u v=>by simp
     map_smul':=fun c v=>by simp }
   let proj:(Fin m→ ℂ) →ₗ[ℂ] vd m :=
    (vd m).projectionOnto (qcl m) (zh (by omega))
   let ψ:(Fin m→ ℂ) →ₗ[ℂ] ℂ:=ev1.comp proj
   have hψ_std:∀ v:vd m,ψ v.1=ev1 v:=fun v =>
    congr_arg ev1 (Submodule.projectionOnto_apply_left (zh (by omega)) v)
   let c:Fin m→ ℂ:=fun a=>ψ (Pi.single a 1)
   have hψ_eq:∀ v:Fin m→ ℂ,ψ v=∑ a:Fin m,c a*v a:=fun v=>by
    have hv:v=∑ a:Fin m,v a•Pi.single a (1:ℂ):=by
     ext i;simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs=>rw [hv]
    rw [map_sum]
    refine sum_congr rfl (fun a _=>by rw [map_smul,smul_eq_mul];dsimp [c];ring)
   apply h18
   refine h0 f.1 (fun a b=>c a*(e f).1 b) (hW_le f.2) (fun g=>?_)
   have hfg:f.1 g=ev1 (e (q6 vk W hW_inv g⁻¹ f)):=by
    dsimp [ev1];rw [e.symm_apply_apply];change f.1 g=f.1 ((g⁻¹)⁻¹*1);simp
   rw [hfg,he]
   change ev1 (sgnC g⁻¹•qK m g⁻¹ (e f))=_
   rw [map_smul,smul_eq_mul,qjq,← hψ_std,hψ_eq]
   congr 1
   refine sum_congr rfl (fun a _=>?_)
   change c a*(e f).1 ((g⁻¹)⁻¹ a)=∑ b:Fin m,c a*(e f).1 b*if g a=b then 1 else 0
   rw [inv_inv]
   have h13:(∑ b:Fin m,c a*(e f).1 b*if g a=b then (1:ℂ) else 0) =
     c a*(e f).1 (g a):=by
    rw [sum_eq_single (g a)]
    ·simp
    ·intro b _ hba;simp [hba.symm]
    ·intro h;exact (h (mem_univ _)).elim
   exact h13.symm
 have h16:dimBound m≤ Module.finrank ℂ W:=qhn m hm h19 h11
 have h21:(Module.finrank ℂ W)^2≤ Module.finrank ℂ E :=
  qfd E h10 W hW_le hW_inv h19
 exact (Nat.pow_le_pow_left h16 2).trans h21
end JucysMurphyDimBound
end Mod4
namespace Mod5
open Finset (sum_congr mem_filter mem_univ sum_comm mul_sum sum_mul sum_add_distrib sum_sub_distrib card_pos sum_const sum_ite sum_filter sum_bij card_bij sum_le_sum mem_image mem_inter univ_inter filter_mem_eq_inter card_univ sum_neg_distrib sum_div sum_eq_single sum_subset sum_singleton mem_singleton card_filter)
open OMA.S_arxiv_1804_02776 (OrderedTuple)
open H1Proof
open Mod4 (dimBound sgnC)
open scoped BigOperators
open Classical
lemma qfw {m:ℕ} (g:P m):(sgn g:ℂ)=sgnC g:=by
 unfold sgn OMA.S_arxiv_1804_02776.permutationSign sgnC
 rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]
lemma vQ {α:Type*} (g:Equiv.Perm α) (x:α):g⁻¹ (g x)=x :=
 Equiv.symm_apply_apply g x
lemma vE {α:Type*} (g:Equiv.Perm α) (x:α):g (g⁻¹ x)=x :=
 Equiv.apply_symm_apply g x
lemma qeh {m:ℕ} (hm:5≤ m):0< dimBound m:=by
 induction m using Nat.strong_induction_on with
 | h t ih =>
  match t with
  | 0 | 1 | 2 | 3 | 4=>omega
  | 5 | 6 | 7 | 8=>dsimp [dimBound];omega
  | r+9 =>
   dsimp [dimBound]
   have h1:0< (r+9)*(r+6)/2:=by
    have:2≤ (r+9)*(r+6):=by nlinarith
    omega
   exact lt_min h1 (Nat.mul_pos (by omega) (ih (r+7) (by omega) (by omega)))
lemma zB {m k:ℕ} (hkm:k≤ m) :
  m.descFactorial k*(m - k).factorial=m.factorial:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  rw [Nat.descFactorial_succ,mul_assoc]
  have h0:m - k=(m - (k+1))+1:=by omega
  rw [h0,Nat.factorial_succ] at ih
  calc (m - k)*(m.descFactorial k*(m - (k+1)).factorial)
    = m.descFactorial k*((m - (k+1)+1)*(m - (k+1)).factorial):=by rw [← h0];ring
   _=m.factorial:=ih (by omega)
section SpectralTraceBounds
variable (h0:∀ (m:ℕ),5≤ m →
 ∀ (E:Submodule ℂ (Equiv.Perm (Fin m)→ ℂ)),
  E≠⊥ →
  (∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (g⁻¹*x))∈E) →
  (∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (x*g))∈E) →
  (∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then f g else 0)=0) →
  (∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then sgnC g*f g else 0)=0) →
  (dimBound m)^2≤ Module.finrank ℂ E)
abbrev qP (m:ℕ):=EuclideanSpace ℝ (P m)
def toH {m:ℕ} (f:P m→ ℝ):qP m:=(WithLp.equiv 2 (P m→ ℝ)).symm f
def qh {m:ℕ} (f:qP m):P m→ ℝ:=(WithLp.equiv 2 (P m→ ℝ)) f
lemma qL {m:ℕ} (f g:qP m) :
  inner ℝ f g=q2 (qh f) (qh g):=by
 rw [PiLp.inner_apply]
 unfold q2 qh
 refine sum_congr rfl (fun x _=>by simp [mul_comm])
lemma qei {m:ℕ} (f:qP m) :
  inner ℝ f f=q5 (qh f):=by
 rw [qL];unfold q2 q5
 exact sum_congr rfl (fun x _=>(sq _).symm)
def qb {m:ℕ} (w:P m→ ℝ):Module.End ℝ (qP m) where
 toFun f:=toH (opR w (qh f))
 map_add' f g:=by ext x;simp [toH,qh,opR,mul_add,sum_add_distrib]
 map_smul' c f:=by
  ext x;simp only [toH,qh,opR,WithLp.equiv_symm_apply,RingHom.id_apply,
   WithLp.equiv_apply,PiLp.smul_apply,smul_eq_mul]
  rw [mul_sum];exact sum_congr rfl (fun π _=>by ring)
lemma vr {m:ℕ} {w:P m→ ℝ} (hw:∀ π,w π⁻¹=w π) :
  (qb w).IsSymmetric:=by
 intro f g
 rw [qL,qL]
 unfold q2
 change (∑ x,(∑ π,w π*qh f (x*π))*qh g x) =
  ∑ x,qh f x*∑ π,w π*qh g (x*π)
 simp_rw [sum_mul,mul_sum]
 rw [sum_comm]
 rw [← Equiv.sum_comp (Equiv.inv (P m)) (fun π=>∑ x,w π*qh f (x*π)*qh g x)]
 have hin:∀ π:P m,(∑ x:P m,w π⁻¹*qh f (x*π⁻¹)*qh g x) =
   ∑ x:P m,qh f x*(w π*qh g (x*π)):=fun π=>by
  rw [← Equiv.sum_comp (Equiv.mulRight π) (fun x=>w π⁻¹*qh f (x*π⁻¹)*qh g x)]
  refine sum_congr rfl (fun x _=>?_)
  change w π⁻¹*qh f (x*π*π⁻¹)*qh g (x*π)=_
  rw [mul_inv_cancel_right,hw π];ring
 simp_rw [Equiv.inv_apply,hin]
 rw [sum_comm]
def qdg {m:ℕ} (w₁ w₂:P m→ ℝ):P m→ ℝ:=fun x=>∑ r:P m,w₁ r*w₂ (r⁻¹*x)
lemma qfh {m:ℕ} (w₁ w₂:P m→ ℝ) :
  qb w₁ ∘ₗ qb w₂=qb (qdg w₁ w₂):=by
 ext f g
 change (∑ π,w₁ π*∑ ρ,w₂ ρ*qh f (g*π*ρ)) =
  ∑ x,(∑ r,w₁ r*w₂ (r⁻¹*x))*qh f (g*x)
 simp_rw [mul_sum,sum_mul]
 conv_rhs=>rw [sum_comm]
 refine sum_congr rfl (fun r _=>?_)
 rw [← Equiv.sum_comp (Equiv.mulLeft r) (fun x=>w₁ r*w₂ (r⁻¹*x)*qh f (g*x))]
 refine sum_congr rfl (fun ρ _=>?_)
 simp only [Equiv.coe_mulLeft,inv_mul_cancel_left,mul_assoc]
lemma qjr {m:ℕ} (w:P m→ ℝ) :
  LinearMap.trace ℝ (qP m) (qb w)=(m.factorial:ℝ)*w 1:=by
 let b:Module.Basis (P m) ℝ (qP m):=EuclideanSpace.basisFun (P m) ℝ |>.toBasis
 rw [LinearMap.trace_eq_matrix_trace ℝ b]
 simp only [Matrix.trace,Matrix.diag]
 have h0:∀ g:P m,(LinearMap.toMatrix b b (qb w)) g g=w 1:=fun g=>by
  rw [LinearMap.toMatrix_apply]
  have h1:(b.repr (qb w (b g))) g=∑ π:P m,w π*(if g*π=g then (1:ℝ) else 0):=by
   simp [b,qb,toH,qh,opR,EuclideanSpace.basisFun_apply,Pi.single_apply,eq_comm]
  rw [h1]
  have h2:∀ π:P m,g*π=g↔π=1:=fun π =>
   ⟨fun h=>mul_left_cancel (h.trans (mul_one g).symm),fun h=>by rw [h,mul_one]⟩
  simp_rw [h2]
  rw [sum_eq_single 1]
  ·simp
  ·intro π _ hπ;simp [hπ]
  ·intro h;exact (h (mem_univ _)).elim
 simp_rw [h0,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
lemma qah {m:ℕ} {w:P m→ ℝ} (hw:∀ π,w π⁻¹=w π) :
  LinearMap.trace ℝ (qP m) (qb w^2)=(m.factorial:ℝ)*∑ π:P m,(w π)^2:=by
 rw [sq,show qb w*qb w=qb w ∘ₗ qb w from rfl,qfh,qjr]
 congr 1;unfold qdg
 refine sum_congr rfl (fun r _=>by rw [mul_one,hw r,sq])
lemma qho {m:ℕ} {w:P m→ ℝ} (hw:∀ π,w π⁻¹=w π) :
  LinearMap.trace ℝ (qP m) (qb w^4) =
   (m.factorial:ℝ)*∑ x:P m,(qdg w w x)^2:=by
 have h4:qb w^4=qb (qdg w w)^2:=by
  rw [show (4:ℕ)=2*2 from rfl,pow_mul]
  congr 1
  rw [sq,show qb w*qb w=qb w ∘ₗ qb w from rfl,qfh]
 have h0:∀ x:P m,qdg w w x⁻¹=qdg w w x:=fun x=>by
  unfold qdg
  rw [← Equiv.sum_comp (Equiv.mulLeft x⁻¹) (fun r=>w r*w (r⁻¹*x⁻¹))]
  refine sum_congr rfl (fun s _=>?_)
  simp only [Equiv.coe_mulLeft]
  have h1:(x⁻¹*s)⁻¹*x⁻¹=s⁻¹:=by group
  have h2:x⁻¹*s=(s⁻¹*x)⁻¹:=by group
  rw [h1,h2,hw s,hw (s⁻¹*x),mul_comm]
 rw [h4,qah h0]
def qkl (m:ℕ):Submodule ℝ (qP m) where
 carrier:={f | wr (qh f)}
 add_mem':=fun {f g} ⟨hf1,hf2⟩ ⟨hg1,hg2⟩ =>
  ⟨by change (∑ x,(qh f x+qh g x))=0;rw [sum_add_distrib,hf1,hg1,add_zero],
   by
    change (∑ x,sgn x*(qh f x+qh g x))=0
    simp_rw [mul_add];rw [sum_add_distrib,hf2,hg2,add_zero]⟩
 zero_mem':=⟨by simp [qh],by simp [qh]⟩
 smul_mem':=fun c {f} ⟨hf1,hf2⟩ =>
  ⟨by change (∑ x,c*qh f x)=0;rw [← mul_sum,hf1,mul_zero],
   by
    change (∑ x,sgn x*(c*qh f x))=0
    have:∀ x,sgn x*(c*qh f x)=c*(sgn x*qh f x):=fun _=>by ring
    simp_rw [this,← mul_sum,hf2,mul_zero]⟩
def vg (m:ℕ):Submodule ℝ (qP m) where
 carrier:={f | (∀ a b:Fin m,(∑ g:P m,if g a=b then qh f g else 0)=0) ∧
       (∀ a b:Fin m,(∑ g:P m,if g a=b then sgn g*qh f g else 0)=0)}
 add_mem':=fun {f g} ⟨hf1,hf2⟩ ⟨hg1,hg2⟩ =>
  ⟨fun a b=>by
    have h:∀ x:P m,(if x a=b then qh f x+qh g x else 0) =
      (if x a=b then qh f x else 0)+(if x a=b then qh g x else 0) :=
     fun x=>by split_ifs <;> simp
    change (∑ x,if x a=b then qh f x+qh g x else 0)=0
    simp_rw [h,sum_add_distrib,hf1 a b,hg1 a b,add_zero],
   fun a b=>by
    have h:∀ x:P m,(if x a=b then sgn x*(qh f x+qh g x) else 0) =
      (if x a=b then sgn x*qh f x else 0)+(if x a=b then sgn x*qh g x else 0) :=
     fun x=>by split_ifs <;> ring
    change (∑ x,if x a=b then sgn x*(qh f x+qh g x) else 0)=0
    simp_rw [h,sum_add_distrib,hf2 a b,hg2 a b,add_zero]⟩
 zero_mem':=⟨fun _ _=>by simp [qh],fun _ _=>by simp [qh]⟩
 smul_mem':=fun c {f} ⟨hf1,hf2⟩ =>
  ⟨fun a b=>by
    have h:∀ x:P m,(if x a=b then c*qh f x else 0) =
      c*(if x a=b then qh f x else 0):=fun x=>by split_ifs <;> ring
    change (∑ x,if x a=b then c*qh f x else 0)=0
    simp_rw [h,← mul_sum,hf1 a b,mul_zero],
   fun a b=>by
    have h:∀ x:P m,(if x a=b then sgn x*(c*qh f x) else 0) =
      c*(if x a=b then sgn x*qh f x else 0):=fun x=>by split_ifs <;> ring
    change (∑ x,if x a=b then sgn x*(c*qh f x) else 0)=0
    simp_rw [h,← mul_sum,hf2 a b,mul_zero]⟩
lemma qgq {m:ℕ} (hm:1≤ m):vg m≤ qkl m:=by
 intro f ⟨hf1,hf2⟩
 let a₀:Fin m:=⟨0,by omega⟩
 constructor
 ·have h0:(∑ g:P m,qh f g)=∑ b:Fin m,∑ g:P m,if g a₀=b then qh f g else 0:=by
   rw [sum_comm];refine sum_congr rfl (fun g _=>by simp)
  rw [h0];exact Finset.sum_eq_zero (fun b _=>hf1 a₀ b)
 ·have h0:(∑ g:P m,sgn g*qh f g) =
    ∑ b:Fin m,∑ g:P m,if g a₀=b then sgn g*qh f g else 0:=by
   rw [sum_comm];refine sum_congr rfl (fun g _=>by simp)
  rw [h0];exact Finset.sum_eq_zero (fun b _=>hf2 a₀ b)
lemma qcf
  (h17:∀ (m:ℕ),5≤ m →
   ∀ (E:Submodule ℂ (Equiv.Perm (Fin m)→ ℂ)),
    E≠⊥ →
    (∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (g⁻¹*x))∈E) →
    (∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (x*g))∈E) →
    (∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then f g else 0)=0) →
    (∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then sgnC g*f g else 0)=0) →
    (dimBound m)^2≤ Module.finrank ℂ E)
  {m:ℕ} (hm:5≤ m) {w:P m→ ℝ}
  (h8:∀ c π:P m,w (c*π*c⁻¹)=w π)
  (lam:ℝ) (v₀:qP m) (hv₀_mem:v₀∈vg m) (hv₀_ne:v₀≠0)
  (hv₀_eig:qb w v₀=lam•v₀) :
  (dimBound m)^2≤ Module.finrank ℝ (Submodule.comap (vg m).subtype
   (LinearMap.ker (qb w - lam•LinearMap.id))):=by
 let ER:Submodule ℝ (P m→ ℝ) :=
  {
   carrier:={f | toH f∈vg m∧opR w f=fun g=>lam*f g}
   add_mem':=fun {f₁ f₂} ⟨h1w,h1e⟩ ⟨h2w,h2e⟩ =>
    ⟨by simpa [toH] using (vg m).add_mem h1w h2w,by
      ext g;unfold opR;simp only [Pi.add_apply,mul_add,sum_add_distrib]
      change opR w f₁ g+opR w f₂ g=_
      rw [congr_fun h1e g,congr_fun h2e g]⟩
   zero_mem':=⟨by simpa [toH] using (vg m).zero_mem,by ext g;simp [opR]⟩
   smul_mem':=fun c {f} ⟨hw,he⟩ =>
    ⟨by simpa [toH] using (vg m).smul_mem c hw,by
      ext g;unfold opR;simp only [Pi.smul_apply,smul_eq_mul]
      have h1:(∑ π,w π*(c*f (g*π)))=c*opR w f g:=by
        unfold opR;rw [mul_sum];exact sum_congr rfl (fun π _=>by ring)
      rw [h1,congr_fun he g];ring⟩ }
 let EC:Submodule ℂ (P m→ ℂ) :=
  {
   carrier:={f | (fun g=>(f g).re)∈ER∧(fun g=>(f g).im)∈ER}
   add_mem':=fun {f₁ f₂} ⟨h1r,h1i⟩ ⟨h2r,h2i⟩=>⟨ER.add_mem h1r h2r,ER.add_mem h1i h2i⟩
   zero_mem':=⟨ER.zero_mem,ER.zero_mem⟩
   smul_mem':=fun c {f} ⟨hr,hi⟩=>by
    constructor
    ·have hre:(fun g=>((c•f) g).re)=c.re•(fun g=>(f g).re) - c.im•(fun g=>(f g).im):=by
       ext g;simp [Complex.mul_re]
     rw [hre];exact ER.sub_mem (ER.smul_mem c.re hr) (ER.smul_mem c.im hi)
    ·have him:(fun g=>((c•f) g).im)=c.re•(fun g=>(f g).im)+c.im•(fun g=>(f g).re):=by
       ext g;simp [Complex.mul_im]
     rw [him];exact ER.add_mem (ER.smul_mem c.re hi) (ER.smul_mem c.im hr) }
 have h6:∀ h:P m,∀ f∈ER,(fun x=>f (h⁻¹*x))∈ER:=by
  intro h f ⟨hfw,hfe⟩
  constructor
  ·constructor
   ·intro a b
    change (∑ g:P m,if g a=b then f (h⁻¹*g) else 0)=0
    rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g=>if g a=b then f (h⁻¹*g) else 0)]
    have h21:(∑ g:P m,if ((Equiv.mulLeft h) g) a=b then f (h⁻¹*(Equiv.mulLeft h) g) else 0) =
       ∑ g:P m,if g a=h⁻¹ b then f g else 0:=by
     refine sum_congr rfl (fun g _=>?_)
     change (if (h*g) a=b then f (h⁻¹*(h*g)) else 0)=_
     rw [inv_mul_cancel_left]
     have h19:(h*g) a=b↔g a=h⁻¹ b:=by
       change h (g a)=b↔g a=h⁻¹ b
       constructor
       · intro hh;rw [← hh];exact (vQ h _).symm
       · intro hh;rw [hh];exact vE h _
     simp only [h19]
    rw [h21];exact hfw.1 a (h⁻¹ b)
   ·intro a b
    change (∑ g:P m,if g a=b then sgn g*f (h⁻¹*g) else 0)=0
    rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g=>if g a=b then sgn g*f (h⁻¹*g) else 0)]
    have h21:(∑ g:P m,if ((Equiv.mulLeft h) g) a=b then sgn ((Equiv.mulLeft h) g)*f (h⁻¹*(Equiv.mulLeft h) g) else 0) =
       sgn h*∑ g:P m,if g a=h⁻¹ b then sgn g*f g else 0:=by
     rw [mul_sum]
     refine sum_congr rfl (fun g _=>?_)
     change (if (h*g) a=b then sgn (h*g)*f (h⁻¹*(h*g)) else 0)=_
     rw [inv_mul_cancel_left,qS]
     have h19:(h*g) a=b↔g a=h⁻¹ b:=by
       change h (g a)=b↔g a=h⁻¹ b
       constructor
       · intro hh;rw [← hh];exact (vQ h _).symm
       · intro hh;rw [hh];exact vE h _
     simp only [h19];split_ifs <;> ring
    have h2:(∑ g:P m,if g a=h⁻¹ b then sgn g*f g else 0)=0:=hfw.2 a (h⁻¹ b)
    rw [h21,h2,mul_zero]
  ·ext g;unfold opR
   have:(∑ π,w π*f (h⁻¹*(g*π)))=∑ π,w π*f ((h⁻¹*g)*π) :=
    sum_congr rfl (fun π _=>by rw [mul_assoc])
   rw [this];exact congr_fun hfe (h⁻¹*g)
 have h3:∀ h:P m,∀ f∈ER,(fun x=>f (x*h))∈ER:=by
  intro h f ⟨hfw,hfe⟩
  constructor
  ·constructor
   ·intro a b
    change (∑ g:P m,if g a=b then f (g*h) else 0)=0
    rw [← Equiv.sum_comp (Equiv.mulRight h⁻¹) (fun g=>if g a=b then f (g*h) else 0)]
    have h21:(∑ g:P m,if ((Equiv.mulRight h⁻¹) g) a=b then f ((Equiv.mulRight h⁻¹) g*h) else 0) =
       ∑ g:P m,if g (h⁻¹ a)=b then f g else 0:=by
     refine sum_congr rfl (fun g _=>?_)
     change (if (g*h⁻¹) a=b then f (g*h⁻¹*h) else 0)=_
     rw [inv_mul_cancel_right];rfl
    rw [h21];exact hfw.1 (h⁻¹ a) b
   ·intro a b
    change (∑ g:P m,if g a=b then sgn g*f (g*h) else 0)=0
    rw [← Equiv.sum_comp (Equiv.mulRight h⁻¹) (fun g=>if g a=b then sgn g*f (g*h) else 0)]
    have h21:(∑ g:P m,if ((Equiv.mulRight h⁻¹) g) a=b then sgn ((Equiv.mulRight h⁻¹) g)*f ((Equiv.mulRight h⁻¹) g*h) else 0) =
       sgn h*∑ g:P m,if g (h⁻¹ a)=b then sgn g*f g else 0:=by
     rw [mul_sum]
     refine sum_congr rfl (fun g _=>?_)
     change (if (g*h⁻¹) a=b then sgn (g*h⁻¹)*f (g*h⁻¹*h) else 0)=_
     rw [inv_mul_cancel_right,qS,zW]
     change (if g (h⁻¹ a)=b then _ else _)=_
     split_ifs <;> ring
    have h2:(∑ g:P m,if g (h⁻¹ a)=b then sgn g*f g else 0)=0:=hfw.2 (h⁻¹ a) b
    rw [h21,h2,mul_zero]
  ·ext g;unfold opR
   have h7:(∑ π:P m,w π*f (g*π*h))=∑ π:P m,w π*f (g*h*π):=by
    let eConj:P m≃P m :=
     {
       toFun:=fun π=>h*π*h⁻¹
       invFun:=fun π=>h⁻¹*π*h
       left_inv:=fun π=>by group
       right_inv:=fun π=>by group }
    rw [← Equiv.sum_comp eConj (fun π=>w π*f (g*π*h))]
    refine sum_congr rfl (fun π _=>?_)
    change w (h*π*h⁻¹)*f (g*(h*π*h⁻¹)*h)=_
    rw [h8 h π];congr 2;group
   rw [h7];exact congr_fun hfe (g*h)
 have h11:EC≠⊥:=by
  intro hbot
  let f₀:P m→ ℂ:=fun g=>(qh v₀ g:ℂ)
  have hf₀_mem:f₀∈EC:=by
   refine ⟨⟨by simpa [toH,qh,f₀] using hv₀_mem,?_⟩,by convert ER.zero_mem using 1;ext g;simp [f₀]⟩
   ext g
   have h1:=congr_arg (fun u:qP m=>qh u g) hv₀_eig
   simpa [qb,toH,qh,f₀] using h1
  rw [hbot] at hf₀_mem
  apply hv₀_ne;ext g
  have h0:=congr_fun hf₀_mem g
  exact Complex.ofReal_eq_zero.mp h0
 have h5:∀ g:P m,∀ f∈EC,(fun x=>f (g⁻¹*x))∈EC :=
  fun g f ⟨hr,hi⟩=>⟨h6 g _ hr,h6 g _ hi⟩
 have h4:∀ g:P m,∀ f∈EC,(fun x=>f (x*g))∈EC :=
  fun g f ⟨hr,hi⟩=>⟨h3 g _ hr,h3 g _ hi⟩
 have h14:∀ f∈EC,∀ a b:Fin m,(∑ g:P m,if g a=b then f g else 0)=0:=by
  intro f ⟨hr,hi⟩ a b
  apply Complex.ext
  ·rw [Complex.re_sum,Complex.zero_re]
   have h1:∀ g:P m,(if g a=b then f g else 0).re=if g a=b then (f g).re else 0 :=
    fun g=>by split_ifs <;> simp
   simp_rw [h1];exact hr.1.1 a b
  ·rw [Complex.im_sum,Complex.zero_im]
   have h1:∀ g:P m,(if g a=b then f g else 0).im=if g a=b then (f g).im else 0 :=
    fun g=>by split_ifs <;> simp
   simp_rw [h1];exact hi.1.1 a b
 have h13:∀ f∈EC,∀ a b:Fin m,(∑ g:P m,if g a=b then sgnC g*f g else 0)=0:=by
  intro f ⟨hr,hi⟩ a b
  apply Complex.ext
  ·rw [Complex.re_sum,Complex.zero_re]
   have h1:∀ g:P m,(if g a=b then sgnC g*f g else 0).re =
     if g a=b then sgn g*(f g).re else 0:=fun g=>by
    split_ifs <;> simp [← qfw]
   simp_rw [h1];exact hr.1.2 a b
  ·rw [Complex.im_sum,Complex.zero_im]
   have h1:∀ g:P m,(if g a=b then sgnC g*f g else 0).im =
     if g a=b then sgn g*(f g).im else 0:=fun g=>by
    split_ifs <;> simp [← qfw]
   simp_rw [h1];exact hi.1.2 a b
 have h10:=h17 m hm EC h11 h5 h4 h14 h13
 have h9:Module.finrank ℂ EC=Module.finrank ℝ ER:=by
  let d:=Module.finrank ℝ ER
  let bR:Module.Basis (Fin d) ℝ ER:=Module.finBasis ℝ ER
  let bC:Fin d→ EC:=fun i =>
   ⟨fun g=>((bR i).1 g:ℂ),⟨by simpa using (bR i).2,by convert ER.zero_mem using 1;ext g;simp⟩⟩
  have hli:LinearIndependent ℂ bC:=by
   rw [Fintype.linearIndependent_iff]
   intro c hc i
   have h18:(∑ j:Fin d,c j•(bC j).1)=0:=by
    have h:=congr_arg Subtype.val hc
    simpa [Submodule.coe_sum,Submodule.coe_smul_of_tower] using h
   have hre:(∑ j:Fin d,(c j).re•bR j)=0:=by
    apply Subtype.ext;ext g
    have h1:=congr_arg Complex.re (congr_fun h18 g)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Complex.re_sum,
     Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
     Pi.zero_apply,Complex.zero_re,bC] at h1
    simpa [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply] using h1
   have him:(∑ j:Fin d,(c j).im•bR j)=0:=by
    apply Subtype.ext;ext g
    have h1:=congr_arg Complex.im (congr_fun h18 g)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Complex.im_sum,
     Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,
     Pi.zero_apply,Complex.zero_im,bC] at h1
    simpa [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply] using h1
   have hcr:(c i).re=0:=Fintype.linearIndependent_iff.mp bR.linearIndependent _ hre i
   have hci:(c i).im=0:=Fintype.linearIndependent_iff.mp bR.linearIndependent _ him i
   exact Complex.ext hcr hci
  have hsp:⊤≤ Submodule.span ℂ (Set.range bC):=by
   intro f _
   let fr:ER:=⟨fun g=>(f.1 g).re,f.2.1⟩
   let fi:ER:=⟨fun g=>(f.1 g).im,f.2.2⟩
   have hfr:=bR.sum_repr fr
   have hfi:=bR.sum_repr fi
   have h16:f=∑ j:Fin d,(((bR.repr fr j:ℂ)+(bR.repr fi j:ℂ)*Complex.I))•bC j:=by
    apply Subtype.ext;ext g
    have hgr:=congr_fun (congr_arg Subtype.val hfr) g
    have hgi:=congr_fun (congr_arg Subtype.val hfi) g
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,
     smul_eq_mul,bC] at hgr hgi ⊢
    apply Complex.ext
    ·rw [Complex.re_sum]
     have h15:∀ j:Fin d,(((bR.repr fr j:ℂ)+(bR.repr fi j:ℂ)*Complex.I)*((bR j).1 g:ℂ)).re =
         bR.repr fr j*(bR j).1 g:=fun j=>by
       simp [Complex.mul_re,Complex.add_re]
     simp_rw [h15];exact hgr.symm
    ·rw [Complex.im_sum]
     have h15:∀ j:Fin d,(((bR.repr fr j:ℂ)+(bR.repr fi j:ℂ)*Complex.I)*((bR j).1 g:ℂ)).im =
         bR.repr fi j*(bR j).1 g:=fun j=>by
       simp [Complex.mul_im,Complex.add_im]
     simp_rw [h15];exact hgi.symm
   rw [h16]
   exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  have h20:Module.Basis (Fin d) ℂ EC:=Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis h20,Fintype.card_fin]
 have h12:Module.finrank ℝ ER=Module.finrank ℝ (Submodule.comap (vg m).subtype
   (LinearMap.ker (qb w - lam•LinearMap.id))):=by
  let e:ER ≃ₗ[ℝ] Submodule.comap (vg m).subtype (LinearMap.ker (qb w - lam•LinearMap.id)) :=
   {
    toFun:=fun f=>⟨⟨toH f.1,f.2.1⟩,by
     rw [Submodule.mem_comap,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
       LinearMap.id_apply,sub_eq_zero]
     ext g;exact congr_fun f.2.2 g⟩
    invFun:=fun u=>⟨qh u.1.1,⟨by simpa [toH,qh] using u.1.2,by
     have hu:=u.2
     rw [Submodule.mem_comap,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
       LinearMap.id_apply,sub_eq_zero] at hu
     ext g;exact congr_arg (fun v:qP m=>qh v g) hu⟩⟩
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  exact e.finrank_eq
 rw [h9,h12] at h10;exact h10
def vR (m:ℕ):qP m:=toH (fun _=>(1:ℝ))
def vS (m:ℕ):qP m:=toH (fun g=>sgn g)
def zt {m:ℕ} (a b:Fin m):qP m:=toH (fun g=>if g a=b then (1:ℝ) else 0)
def wT {m:ℕ} (a b:Fin m):qP m:=toH (fun g=>if g a=b then sgn g else 0)
def qcn (m:ℕ):Submodule ℝ (qP m) :=
 Submodule.span ℝ (Set.range (fun p:Fin m × Fin m=>zt p.1 p.2))
def qbc (m:ℕ):Submodule ℝ (qP m) :=
 Submodule.span ℝ (Set.range (fun p:Fin m × Fin m=>wT p.1 p.2))
lemma qbp {m:ℕ} {w:P m→ ℝ} (hw:∀ π,w π⁻¹=w π) (k:ℕ) :
  (qb w^k).IsSymmetric:=by
 induction k with
 | zero =>
  intro x y;simp [Module.End.one_eq_id]
 | succ k ih =>
  intro x y
  calc inner ℝ ((qb w^(k+1)) x) y
    = inner ℝ (qb w ((qb w^k) x)) y:=by rw [pow_succ',Module.End.mul_apply]
   _=inner ℝ ((qb w^k) x) (qb w y):=vr hw _ _
   _=inner ℝ x ((qb w^k) (qb w y)):=ih _ _
   _=inner ℝ x ((qb w^(k+1)) y):=by rw [pow_succ,Module.End.mul_apply]
lemma wz {m:ℕ} (x y:vg m) (r:ℝ) :
  inner ℝ x (r•y)=r*inner ℝ x y:=by
 change inner ℝ x.1 (r•y.1)=r*inner ℝ x.1 y.1
 exact real_inner_smul_right x.1 y.1 r
lemma zd {m:ℕ} (x y:vg m) (r:ℝ) :
  inner ℝ (r•x) y=r*inner ℝ x y:=by
 change inner ℝ (r•x.1) y.1=r*inner ℝ x.1 y.1
 exact real_inner_smul_left x.1 y.1 r
lemma qac {m:ℕ} (hm:2≤ m):(∑ g:P m,sgn g)=0:=by
 let t:P m:=Equiv.swap ⟨0,by omega⟩ ⟨1,by omega⟩
 have ht:sgn t=-1:=qbw (by intro h;have:=congr_arg Fin.val h;simp at this)
 have h1:(∑ g:P m,sgn g)=∑ g:P m,sgn (t*g) :=
  (Equiv.sum_comp (Equiv.mulLeft t) (fun g=>sgn g)).symm
 have h2:(∑ g:P m,sgn (t*g))=-(∑ g:P m,sgn g):=by
  simp_rw [qS,ht,neg_one_mul,sum_neg_distrib]
 linarith
lemma qii {m:ℕ}:inner ℝ (vR m) (vR m)=(m.factorial:ℝ):=by
 rw [qL];unfold q2 vR qh toH
 simp [Fintype.card_perm,Fintype.card_fin]
lemma qij {m:ℕ}:inner ℝ (vS m) (vS m)=(m.factorial:ℝ):=by
 rw [qL];unfold q2 vS qh toH
 have h:∀ g:P m,sgn g*sgn g=1:=fun g=>by rw [← sq,vC]
 simp [h,Fintype.card_perm,Fintype.card_fin]
lemma qew {m:ℕ} (hm:2≤ m):inner ℝ (vR m) (vS m)=0:=by
 rw [qL];unfold q2 vR vS qh toH
 simp [qac hm]
lemma qjv {m:ℕ} (w:P m→ ℝ) :
  qb w (vR m)=(∑ π:P m,w π)•vR m:=by
 ext g;simp [qb,vR,toH,qh,opR]
lemma qjw {m:ℕ} (w:P m→ ℝ) :
  qb w (vS m)=(∑ π:P m,sgn π*w π)•vS m:=by
 ext g
 change (∑ π:P m,w π*sgn (g*π))=(∑ π:P m,sgn π*w π)*sgn g
 rw [sum_mul]
 exact sum_congr rfl (fun π _=>by rw [qS];ring)
lemma qex {m:ℕ} (w:P m→ ℝ) (k:ℕ) :
  (qb w^k) (vR m)=(∑ π:P m,w π)^k•vR m:=by
 induction k with
 | zero=>simp [Module.End.one_eq_id]
 | succ k ih =>
  rw [pow_succ',Module.End.mul_apply,ih,map_smul,qjv,smul_smul,mul_comm,← pow_succ']
lemma qey {m:ℕ} (w:P m→ ℝ) (k:ℕ) :
  (qb w^k) (vS m)=(∑ π:P m,sgn π*w π)^k•vS m:=by
 induction k with
 | zero=>simp [Module.End.one_eq_id]
 | succ k ih =>
  rw [pow_succ',Module.End.mul_apply,ih,map_smul,qjw,smul_smul,mul_comm,← pow_succ']
lemma vZ {m:ℕ} (w:P m→ ℝ) {f:qP m} (hf:f∈vg m) :
  qb w f∈vg m:=by
 constructor
 ·intro a b
  change (∑ g:P m,if g a=b then ∑ π:P m,w π*qh f (g*π) else 0)=0
  have h1:∀ g:P m,(if g a=b then ∑ π:P m,w π*qh f (g*π) else 0) =
    ∑ π:P m,w π*if g a=b then qh f (g*π) else 0:=fun g=>by
   split_ifs <;> simp
  simp_rw [h1];rw [sum_comm]
  refine Finset.sum_eq_zero (fun π _=>?_)
  rw [← mul_sum]
  have h2:(∑ g:P m,if g a=b then qh f (g*π) else 0)=0:=by
   rw [← Equiv.sum_comp (Equiv.mulRight π⁻¹) (fun g=>if g a=b then qh f (g*π) else 0)]
   have h0:(∑ g:P m,if ((Equiv.mulRight π⁻¹) g) a=b then qh f ((Equiv.mulRight π⁻¹) g*π) else 0) =
     ∑ g:P m,if g (π⁻¹ a)=b then qh f g else 0:=by
    refine sum_congr rfl (fun g _=>?_)
    change (if (g*π⁻¹) a=b then qh f (g*π⁻¹*π) else 0)=_
    rw [inv_mul_cancel_right];rfl
   rw [h0];exact hf.1 (π⁻¹ a) b
  rw [h2,mul_zero]
 ·intro a b
  change (∑ g:P m,if g a=b then sgn g*∑ π:P m,w π*qh f (g*π) else 0)=0
  have h1:∀ g:P m,(if g a=b then sgn g*∑ π:P m,w π*qh f (g*π) else 0) =
    ∑ π:P m,(w π*sgn π)*if g a=b then sgn (g*π)*qh f (g*π) else 0:=fun g=>by
   split_ifs
   ·rw [mul_sum]
    refine sum_congr rfl (fun π _=>?_)
    calc sgn g*(w π*qh f (g*π))
      = w π*(sgn π)^2*(sgn g*qh f (g*π)):=by rw [vC];ring
     _=w π*sgn π*(sgn (g*π)*qh f (g*π)):=by rw [qS];ring
   ·simp
  simp_rw [h1];rw [sum_comm]
  refine Finset.sum_eq_zero (fun π _=>?_)
  rw [← mul_sum]
  have h2:(∑ g:P m,if g a=b then sgn (g*π)*qh f (g*π) else 0)=0:=by
   rw [← Equiv.sum_comp (Equiv.mulRight π⁻¹) (fun g=>if g a=b then sgn (g*π)*qh f (g*π) else 0)]
   have h0:(∑ g:P m,if ((Equiv.mulRight π⁻¹) g) a=b then sgn ((Equiv.mulRight π⁻¹) g*π)*qh f ((Equiv.mulRight π⁻¹) g*π) else 0) =
     ∑ g:P m,if g (π⁻¹ a)=b then sgn g*qh f g else 0:=by
    refine sum_congr rfl (fun g _=>?_)
    change (if (g*π⁻¹) a=b then sgn (g*π⁻¹*π)*qh f (g*π⁻¹*π) else 0)=_
    rw [inv_mul_cancel_right];rfl
   rw [h0];exact hf.2 (π⁻¹ a) b
  rw [h2,mul_zero]
lemma wI {m:ℕ} (w:P m→ ℝ) (k:ℕ) {f:qP m} (hf:f∈vg m) :
  (qb w^k) f∈vg m:=by
 induction k with
 | zero=>simpa [Module.End.one_eq_id] using hf
 | succ k ih=>rw [pow_succ',Module.End.mul_apply];exact vZ w ih
lemma qgk {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S:Module.End ℝ E} (hS:S.IsSymmetric)
  (U:Submodule ℝ E) (hU:∀ x∈U,S x∈U) :
  LinearMap.trace ℝ E S =
   LinearMap.trace ℝ U (S.restrict hU) +
   LinearMap.trace ℝ (Uᗮ) (S.restrict (fun y hy=>by
    rw [Submodule.mem_orthogonal] at hy ⊢
    intro x hx;rw [← hS x y];exact hy (S x) (hU x hx))):=by
 have h0:∀ y∈Uᗮ,S y∈Uᗮ:=fun y hy=>by
  rw [Submodule.mem_orthogonal] at hy ⊢
  intro x hx;rw [← hS x y];exact hy (S x) (hU x hx)
 have hC:IsCompl U Uᗮ:=U.isCompl_orthogonal
 let e:(U × Uᗮ) ≃ₗ[ℝ] E:=Submodule.prodEquivOfIsCompl U Uᗮ hC
 have h1:S=e.conj ((S.restrict hU).prodMap (S.restrict h0)):=by
  apply LinearMap.ext;intro v
  simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe]
  have hv:e (e.symm v)=v:=e.apply_symm_apply v
  conv_lhs=>rw [← hv]
  rcases e.symm v with ⟨u,w⟩
  exact map_add S u.1 w.1
 conv_lhs=>rw [h1]
 rw [LinearMap.trace_conj',LinearMap.trace_prodMap']
lemma wq
  (h32:∀ (m:ℕ),5≤ m →
   ∀ (E:Submodule ℂ (Equiv.Perm (Fin m)→ ℂ)),
    E≠⊥ →
    (∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (g⁻¹*x))∈E) →
    (∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (x*g))∈E) →
    (∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then f g else 0)=0) →
    (∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then sgnC g*f g else 0)=0) →
    (dimBound m)^2≤ Module.finrank ℂ E)
  {m:ℕ} (hm:5≤ m) {w:P m→ ℝ}
  (h28:∀ π,w π⁻¹=w π) (h19:∀ c π,w (c*π*c⁻¹)=w π)
  (p:ℕ) (hp:1≤ p) {M:ℝ} (hM:0≤ M)
  (htr:LinearMap.trace ℝ (qP m) (qb w^(2*p)) -
    (∑ π:P m,w π)^(2*p) - (∑ π:P m,sgn π*w π)^(2*p) ≤
    ((dimBound m:ℝ)^2)*M^(2*p)) :
  ∀ f:qP m,f∈vg m→ |inner ℝ f (qb w f)|≤ M*inner ℝ f f:=by
 let S:Module.End ℝ (qP m):=qb w^(2*p)
 have h30:S.IsSymmetric:=qbp h28 (2*p)
 let L12:Submodule ℝ (qP m):=(ℝ ∙ vR m) ⊔ (ℝ ∙ vS m)
 let U:Submodule ℝ (qP m):=vg m ⊔ L12
 have h7:∀ v∈vg m,inner ℝ (vR m) v=0:=fun v hv=>by
  have hv':=qgq (by omega) hv
  rw [qL];unfold q2
  change (∑ g:P m,(1:ℝ)*qh v g)=0
  simp_rw [one_mul];exact hv'.1
 have h5:∀ v∈vg m,inner ℝ (vS m) v=0:=fun v hv=>by
  have hv':=qgq (by omega) hv
  rw [qL];unfold q2
  change (∑ g:P m,sgn g*qh v g)=0
  exact hv'.2
 have h41:∀ x∈U,S x∈U:=by
  intro x hx
  obtain ⟨u,hu,y,hy,rfl⟩:=Submodule.mem_sup.mp hx
  obtain ⟨y1,hy1,y2,hy2,rfl⟩:=Submodule.mem_sup.mp hy
  obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hy1
  obtain ⟨b,rfl⟩:=Submodule.mem_span_singleton.mp hy2
  rw [map_add,map_add,map_smul,map_smul,qex,qey,smul_smul,smul_smul]
  exact Submodule.add_mem_sup (wI w (2*p) hu)
   (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
 have h4:∀ y∈Uᗮ,S y∈Uᗮ:=fun y hy=>by
  rw [Submodule.mem_orthogonal] at hy ⊢
  intro x hx;rw [← h30 x y];exact hy (S x) (h41 x hx)
 have h3:0≤ LinearMap.trace ℝ (Uᗮ) (S.restrict h4):=by
  let bU:=stdOrthonormalBasis ℝ (Uᗮ)
  rw [LinearMap.trace_eq_sum_inner _ bU]
  refine Finset.sum_nonneg (fun i _=>?_)
  change 0≤ inner ℝ (bU i:qP m) ((qb w^(2*p)) (bU i:qP m))
  have h39:=qbp h28 p
  rw [two_mul,pow_add,Module.End.mul_apply,← h39]
  exact real_inner_self_nonneg
 have h8:(0:ℝ)< (m.factorial:ℝ):=Nat.cast_pos.mpr (Nat.factorial_pos m)
 have h33:LinearMap.trace ℝ U (S.restrict h41) =
   LinearMap.trace ℝ (vg m) (S.restrict (fun x hx=>wI w (2*p) hx)) +
   (∑ π:P m,w π)^(2*p)+(∑ π:P m,sgn π*w π)^(2*p):=by
  let l1:ℝ:=(∑ π:P m,w π)^(2*p)
  let l2:ℝ:=(∑ π:P m,sgn π*w π)^(2*p)
  let fE:(vg m × (ℝ × ℝ)) →ₗ[ℝ] U :=
   {
    toFun:=fun q=>⟨q.1.1+q.2.1•vR m+q.2.2•vS m,by
     rw [add_assoc]
     exact Submodule.add_mem_sup q.1.2
      (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
       (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))⟩
    map_add':=fun p q=>by apply Subtype.ext;simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,add_smul];module
    map_smul':=fun c p=>by apply Subtype.ext;simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,smul_eq_mul,RingHom.id_apply,smul_add,smul_smul] }
  have h22:Function.Bijective fE:=by
   constructor
   ·intro p q hpq
    have h38:(p.1.1 - q.1.1)+(p.2.1 - q.2.1)•vR m+(p.2.2 - q.2.2)•vS m=0:=by
     have h:=congr_arg Subtype.val hpq
     dsimp [fE] at h
     have h0:(p.1.1+p.2.1•vR m+p.2.2•vS m) - (q.1.1+q.2.1•vR m+q.2.2•vS m)=0 :=
      sub_eq_zero.mpr h
     rw [← h0];module
    have ha:p.2.1 - q.2.1=0:=by
     have h:=congr_arg (inner ℝ (vR m)) h38
     rw [inner_zero_right,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
      h7 _ ((vg m).sub_mem p.1.2 q.1.2),qii,qew (by omega)] at h
     nlinarith
    have hb:p.2.2 - q.2.2=0:=by
     have h:=congr_arg (inner ℝ (vS m)) h38
     have hse:inner ℝ (vS m) (vR m)=0:=by rw [real_inner_comm];exact qew (by omega)
     rw [inner_zero_right,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
      h5 _ ((vg m).sub_mem p.1.2 q.1.2),hse,qij] at h
     nlinarith
    have hw0:p.1.1 - q.1.1=0:=by rw [ha,hb,zero_smul,zero_smul,add_zero,add_zero] at h38;exact h38
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hw0)) (Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb))
   ·intro ⟨x,hx⟩
    obtain ⟨u,hu,y,hy,rfl⟩:=Submodule.mem_sup.mp hx
    obtain ⟨y1,hy1,y2,hy2,rfl⟩:=Submodule.mem_sup.mp hy
    obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hy1
    obtain ⟨b,rfl⟩:=Submodule.mem_span_singleton.mp hy2
    exact ⟨(⟨u,hu⟩,(a,b)),Subtype.ext (by dsimp [fE];rw [add_assoc])⟩
  let eU:(vg m × (ℝ × ℝ)) ≃ₗ[ℝ] U:=LinearEquiv.ofBijective fE h22
  let SW:Module.End ℝ (vg m):=S.restrict (fun x hx=>wI w (2*p) hx)
  let SR:Module.End ℝ (ℝ × ℝ):=(l1•LinearMap.id).prodMap (l2•LinearMap.id)
  have h34:S.restrict h41=eU.conj (SW.prodMap SR):=by
   apply LinearMap.ext;intro x
   simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe]
   have hx:eU (eU.symm x)=x:=eU.apply_symm_apply x
   conv_lhs=>rw [← hx]
   rcases eU.symm x with ⟨u,a,b⟩
   apply Subtype.ext
   change S (u.1+a•vR m+b•vS m)=S u.1+(l1*a)•vR m+(l2*b)•vS m
   rw [map_add,map_add,map_smul,map_smul,qex,qey,smul_smul,smul_smul]
   simp [l1,l2,mul_comm]
  rw [h34,LinearMap.trace_conj',LinearMap.trace_prodMap',LinearMap.trace_prodMap']
  simp only [map_smul,LinearMap.trace_id,Module.finrank_self,Nat.cast_one,smul_eq_mul,mul_one,
   l1,l2,add_assoc]
  rfl
 let T:Module.End ℝ (vg m):=(qb w).restrict (fun x hx=>vZ w hx)
 have h23:T.IsSymmetric:=fun x y=>vr h28 x.1 y.1
 have h24:T^(2*p)=S.restrict (fun x hx=>wI w (2*p) hx):=by
  have h36:∀ k:ℕ,T^k=(qb w^k).restrict (fun x hx=>wI w k hx):=by
   intro k;induction k with
   | zero=>apply LinearMap.ext;rintro ⟨x,hx⟩;rfl
   | succ k ih =>
    apply LinearMap.ext;rintro ⟨x,hx⟩;apply Subtype.ext
    rw [pow_succ',Module.End.mul_apply,ih]
    change qb w ((qb w^k) x)=(qb w^(k+1)) x
    rw [pow_succ',Module.End.mul_apply]
  exact h36 (2*p)
 have h14:LinearMap.trace ℝ (vg m) (T^(2*p))≤ ((dimBound m:ℝ)^2)*M^(2*p):=by
  have h25:=qgk h30 U h41
  rw [h24];linarith
 let d:=Module.finrank ℝ (vg m)
 let b:OrthonormalBasis (Fin d) ℝ (vg m):=h23.eigenvectorBasis rfl
 let ev:Fin d→ ℝ:=h23.eigenvalues rfl
 have h37:∀ i:Fin d,T (b i)=ev i•b i:=fun i=>h23.apply_eigenvectorBasis rfl i
 have h10:∀ (k:ℕ) (i:Fin d),(T^k) (b i)=(ev i)^k•b i:=by
  intro k i;induction k with
  | zero=>simp [Module.End.one_eq_id]
  | succ k ih=>rw [pow_succ',Module.End.mul_apply,ih,map_smul,h37 i,smul_smul,mul_comm,← pow_succ']
 have h13:∀ i j:Fin d,inner ℝ (b i) (b j)=if i=j then 1 else 0 :=
  orthonormal_iff_ite.mp b.orthonormal
 have h26:LinearMap.trace ℝ (vg m) (T^(2*p))=∑ i:Fin d,(ev i)^(2*p):=by
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine sum_congr rfl (fun i _=>?_)
  rw [h10 (2*p) i,wz,h13 i i,if_pos rfl,mul_one]
 have h9:(0:ℝ)< (dimBound m:ℝ)^2 :=
  pow_pos (Nat.cast_pos.mpr (qeh hm)) 2
 have h27:∀ i₀:Fin d,|ev i₀|≤ M:=by
  intro i₀
  let lam:=ev i₀
  have hv₀_ne:(b i₀:qP m)≠0:=by
   intro h0
   have h1:b i₀=0:=Subtype.ext h0
   have h35:=b.orthonormal.1 i₀
   rw [h1,norm_zero] at h35
   exact zero_ne_one h35
  have hv₀_eig:qb w (b i₀:qP m)=lam•(b i₀:qP m) :=
   congr_arg Subtype.val (h37 i₀)
  have h20:=qcf h32 hm h19 lam (b i₀:qP m)
   (b i₀).2 hv₀_ne hv₀_eig
  have h16:Module.End.eigenspace T lam =
    Submodule.comap (vg m).subtype (LinearMap.ker (qb w - lam•LinearMap.id)):=by
   ext ⟨v,hv⟩
   simp only [Module.End.mem_eigenspace_iff,Submodule.mem_comap,Submodule.coe_subtype,
    LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero]
   exact ⟨fun h=>congr_arg Subtype.val h,fun h=>Subtype.ext h⟩
  have h12:(dimBound m)^2≤ (Finset.univ.filter (fun i:Fin d=>ev i=lam)).card:=by
   have hc:=h23.card_filter_eigenvalues_eq rfl lam
   change (Finset.univ.filter (fun i:Fin d=>ev i=lam)).card=Module.finrank ℝ (Module.End.eigenspace T lam) at hc
   rw [hc,h16];exact h20
  have h21:((dimBound m:ℝ)^2)*lam^(2*p)≤ ∑ i:Fin d,(ev i)^(2*p):=by
   have hnn:∀ i:Fin d,0≤ (ev i)^(2*p):=fun i=>by
    rw [pow_mul];exact pow_nonneg (sq_nonneg _) p
   calc ((dimBound m:ℝ)^2)*lam^(2*p)
     ≤ ((Finset.univ.filter (fun i:Fin d=>ev i=lam)).card:ℝ)*lam^(2*p) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h12) (by rw [pow_mul];exact pow_nonneg (sq_nonneg _) p)
    _=∑ i∈Finset.univ.filter (fun i:Fin d=>ev i=lam),(ev i)^(2*p):=by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl (fun i hi=>by rw [(mem_filter.mp hi).2])
    _≤ ∑ i:Fin d,(ev i)^(2*p) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _=>hnn i)
  have h17:|lam|^(2*p)≤ M^(2*p):=by
   have h1:((dimBound m:ℝ)^2)*lam^(2*p)≤ ((dimBound m:ℝ)^2)*M^(2*p) :=
    h21.trans (h26 ▸ h14)
   have h2:lam^(2*p)≤ M^(2*p):=le_of_mul_le_mul_left h1 h9
   have h40:|lam|^(2*p)=lam^(2*p):=by rw [pow_mul,sq_abs,← pow_mul]
   rwa [h40]
  by_contra hlt
  push Not at hlt
  have h15:M^(2*p)< |lam|^(2*p):=pow_lt_pow_left₀ hlt hM (by omega)
  linarith
 intro f hf
 let x:vg m:=⟨f,hf⟩
 have h31:x=∑ i:Fin d,(b.repr x i)•b i:=(b.sum_repr x).symm
 have h29:T x=∑ i:Fin d,(ev i*b.repr x i)•b i:=by
  conv_lhs=>rw [h31]
  rw [map_sum]
  refine sum_congr rfl (fun i _=>by rw [map_smul,h37 i,smul_smul,mul_comm])
 have h6:inner ℝ f (qb w f)=∑ i:Fin d,ev i*(b.repr x i)^2:=by
  change inner ℝ x (T x)=_
  rw [h29]
  conv_lhs=>arg 2;rw [h31]
  rw [sum_inner]
  refine sum_congr rfl (fun i _=>?_)
  rw [inner_sum]
  simp_rw [zd,wz,h13]
  have h18:(∑ j:Fin d,b.repr x i*(ev j*b.repr x j*if i=j then 1 else 0)) =
    ev i*(b.repr x i)^2:=by
   rw [sum_eq_single i]
   ·rw [if_pos rfl];ring
   ·intro j _ hji;rw [if_neg (Ne.symm hji)];ring
   ·intro h;exact (h (mem_univ _)).elim
  exact h18
 have h11:inner ℝ f f=∑ i:Fin d,(b.repr x i)^2:=by
  change inner ℝ x x=_
  conv_lhs=>rw [h31]
  rw [sum_inner]
  refine sum_congr rfl (fun i _=>?_)
  rw [inner_sum]
  simp_rw [zd,wz,h13]
  have h18:(∑ j:Fin d,b.repr x i*(b.repr x j*if i=j then 1 else 0))=(b.repr x i)^2:=by
   rw [sum_eq_single i]
   ·rw [if_pos rfl,mul_one,sq]
   ·intro j _ hji;rw [if_neg (Ne.symm hji)];ring
   ·intro h;exact (h (mem_univ _)).elim
  exact h18
 rw [h6,h11,mul_sum]
 calc |∑ i:Fin d,ev i*(b.repr x i)^2|
   ≤ ∑ i:Fin d,|ev i*(b.repr x i)^2|:=Finset.abs_sum_le_sum_abs _ _
  _≤ ∑ i:Fin d,M*(b.repr x i)^2:=by
    refine sum_le_sum (fun i _=>?_)
    rw [abs_mul,abs_of_nonneg (sq_nonneg (b.repr x i))]
    exact mul_le_mul_of_nonneg_right (h27 i) (sq_nonneg _)
lemma qH {m:ℕ}:vg m=(qcn m ⊔ qbc m)ᗮ:=by
 ext f
 rw [Submodule.mem_orthogonal]
 constructor
 ·intro ⟨hf1,hf2⟩ u hu
  obtain ⟨u1,hu1,u2,hu2,rfl⟩:=Submodule.mem_sup.mp hu
  rw [inner_add_left]
  have h1:inner ℝ u1 f=0:=by
   refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy=>by rw [inner_add_left,hx,hy,add_zero])
    (fun c x _ hx=>by rw [inner_smul_left,hx,mul_zero]) hu1
   rintro _ ⟨⟨a,b⟩,rfl⟩
   rw [qL];unfold q2
   change (∑ g:P m,(if g a=b then (1:ℝ) else 0)*qh f g)=0
   have:∀ g:P m,(if g a=b then (1:ℝ) else 0)*qh f g=if g a=b then qh f g else 0 :=
    fun g=>by split_ifs <;> simp
   simp_rw [this];exact hf1 a b
  have h2:inner ℝ u2 f=0:=by
   refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy=>by rw [inner_add_left,hx,hy,add_zero])
    (fun c x _ hx=>by rw [inner_smul_left,hx,mul_zero]) hu2
   rintro _ ⟨⟨a,b⟩,rfl⟩
   rw [qL];unfold q2
   change (∑ g:P m,(if g a=b then sgn g else 0)*qh f g)=0
   have:∀ g:P m,(if g a=b then sgn g else 0)*qh f g=if g a=b then sgn g*qh f g else 0 :=
    fun g=>by split_ifs <;> simp
   simp_rw [this];exact hf2 a b
  rw [h1,h2,add_zero]
 ·intro hf
  constructor
  ·intro a b
   have h:=hf (zt a b) (Submodule.mem_sup_left (Submodule.subset_span ⟨(a,b),rfl⟩))
   rw [qL] at h;unfold q2 at h
   change (∑ g:P m,(if g a=b then (1:ℝ) else 0)*qh f g)=0 at h
   have h1:∀ g:P m,(if g a=b then (1:ℝ) else 0)*qh f g=if g a=b then qh f g else 0 :=
    fun g=>by split_ifs <;> simp
   simp_rw [h1] at h;exact h
  ·intro a b
   have h:=hf (wT a b) (Submodule.mem_sup_right (Submodule.subset_span ⟨(a,b),rfl⟩))
   rw [qL] at h;unfold q2 at h
   change (∑ g:P m,(if g a=b then sgn g else 0)*qh f g)=0 at h
   have h1:∀ g:P m,(if g a=b then sgn g else 0)*qh f g=if g a=b then sgn g*qh f g else 0 :=
    fun g=>by split_ifs <;> simp
   simp_rw [h1] at h;exact h
lemma vM {m:ℕ} (hm:4≤ m) :
  ∀ u∈qcn m,∀ v∈qbc m,inner ℝ u v=0:=by
 intro u hu v hv
 refine Submodule.span_induction ?_ (by simp)
  (fun x y _ _ hx hy=>by rw [inner_add_left,hx,hy,add_zero])
  (fun c x _ hx=>by rw [inner_smul_left,hx,mul_zero]) hu
 rintro _ ⟨⟨a₁,b₁⟩,rfl⟩
 refine Submodule.span_induction ?_ (by simp)
  (fun x y _ _ hx hy=>by rw [inner_add_right,hx,hy,add_zero])
  (fun c x _ hx=>by rw [inner_smul_right,hx,mul_zero]) hv
 rintro _ ⟨⟨a₂,b₂⟩,rfl⟩
 rw [qL];unfold q2 zt wT qh toH
 have h1:(Finset.univ \ ({a₁,a₂}:Finset (Fin m))).card≥ 2:=by
  rw [Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
  have hle:({a₁,a₂}:Finset (Fin m)).card≤ 2:=Finset.card_le_two
  omega
 obtain ⟨c,hc,d,hd,hcd⟩:=Finset.one_lt_card.mp (by omega:1< (Finset.univ \ ({a₁,a₂}:Finset (Fin m))).card)
 have h6:c≠a₁:=fun h=>(Finset.mem_sdiff.mp hc).2 (by simp [h])
 have h5:c≠a₂:=fun h=>(Finset.mem_sdiff.mp hc).2 (by simp [h])
 have h8:d≠a₁:=fun h=>(Finset.mem_sdiff.mp hd).2 (by simp [h])
 have h7:d≠a₂:=fun h=>(Finset.mem_sdiff.mp hd).2 (by simp [h])
 let t:P m:=Equiv.swap c d
 have h0:sgn t=-1:=qbw hcd
 have h4:t a₁=a₁:=Equiv.swap_apply_of_ne_of_ne h6.symm h8.symm
 have h3:t a₂=a₂:=Equiv.swap_apply_of_ne_of_ne h5.symm h7.symm
 let S:=∑ g:P m,(if g a₁=b₁ then (1:ℝ) else 0)*(if g a₂=b₂ then sgn g else 0)
 have h2:S=-S:=by
  dsimp [S]
  conv_lhs=>rw [← Equiv.sum_comp (Equiv.mulRight t)]
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun g _=>?_)
  simp only [Equiv.coe_mulRight,Equiv.Perm.coe_mul,Function.comp_apply,h4,h3,qS,h0]
  split_ifs <;> ring
 change S=0;linarith
lemma qai {m:ℕ} (hm:1≤ m):vR m∈qcn m:=by
 have heq:vR m=∑ b:Fin m,zt ⟨0,by omega⟩ b:=by
  ext g;simp [vR,zt,toH,qh,PiLp.toLp_apply,Finset.sum_apply]
 rw [heq]
 exact Submodule.sum_mem _ (fun b _=>Submodule.subset_span ⟨(⟨0,by omega⟩,b),rfl⟩)
lemma wU {m:ℕ} (hm:1≤ m):vS m∈qbc m:=by
 have heq:vS m=∑ b:Fin m,wT ⟨0,by omega⟩ b:=by
  ext g;simp [vS,wT,toH,qh,PiLp.toLp_apply,Finset.sum_apply]
 rw [heq]
 exact Submodule.sum_mem _ (fun b _=>Submodule.subset_span ⟨(⟨0,by omega⟩,b),rfl⟩)
lemma zM {m:ℕ} (σ π:P m):q1 σ π⁻¹=q1 σ π:=by
 unfold q1 q3
 simp only [mem_filter,mem_univ,true_and,Equiv.Perm.cycleType_inv]
lemma qdh {m:ℕ} (σ c π:P m):q1 σ (c*π*c⁻¹)=q1 σ π:=by
 unfold q1 q3
 have hc:(c*π*c⁻¹).cycleType=π.cycleType:=by
  rw [← Equiv.Perm.isConj_iff_cycleType_eq,isConj_iff]
  exact ⟨c⁻¹,by group⟩
 simp only [mem_filter,mem_univ,true_and,hc]
lemma qat {m:ℕ} (σ:P m):0< (q3 σ).card :=
 card_pos.mpr ⟨σ,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
lemma qco {m:ℕ} (σ:P m):(∑ π:P m,q1 σ π)=1:=by
 unfold q1
 rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
 have hne:((q3 σ).card:ℝ)≠0:=Nat.cast_ne_zero.mpr (qat σ).ne'
 field_simp [hne]
lemma qbh {m:ℕ} {σ π:P m} (h:π∈q3 σ):sgn π=sgn σ:=by
 have hc:IsConj π σ:=Equiv.Perm.isConj_iff_cycleType_eq.mpr (mem_filter.mp h).2
 rw [isConj_iff] at hc;obtain ⟨u,hu⟩:=hc
 rw [← hu,qS,qS,zW]
 symm
 calc sgn u*sgn π*sgn u=(sgn u)^2*sgn π:=by ring
  _=sgn π:=by rw [vC,one_mul]
lemma qfx {m:ℕ} (σ:P m):(∑ π:P m,sgn π*q1 σ π)=sgn σ:=by
 have h:∀ π:P m,sgn π*q1 σ π=sgn σ*q1 σ π:=fun π=>by
  unfold q1;split_ifs with hp
  ·rw [qbh hp]
  ·simp
 simp_rw [h,← mul_sum,qco,mul_one]
lemma qda {m:ℕ} {σ π:P m} (h:π∈q3 σ) :
  qy π=qy σ:=by
 have hc:IsConj π σ:=Equiv.Perm.isConj_iff_cycleType_eq.mpr (mem_filter.mp h).2
 rw [isConj_iff] at hc;obtain ⟨u,rfl⟩:=hc
 unfold qy
 refine card_bij (fun i _=>u i) ?_ ?_ ?_
 ·intro i hi
  rw [mem_filter] at hi ⊢
  refine ⟨mem_univ _,?_⟩
  change u (π (u⁻¹ (u i)))=u i
  rw [vQ,hi.2]
 ·intro i₁ _ i₂ _ h12;exact u.injective h12
 ·intro j hj
  rw [mem_filter] at hj
  refine ⟨u⁻¹ j,mem_filter.mpr ⟨mem_univ _,?_⟩,vE u j⟩
  have h1:=hj.2
  change u (π (u⁻¹ j))=j at h1
  apply u.injective;rw [h1,vE]
lemma qgw {m:ℕ} (hm:2≤ m) (σ:P m) (a c:Fin m) :
  (∑ π:P m,if π a=c then q1 σ π else 0) =
   if c=a then (qy σ:ℝ)/(m:ℝ)
   else ((m:ℝ) - (qy σ:ℝ))/((m:ℝ)*((m:ℝ) - 1)):=by
 have h6:∀ x y:Fin m,
   (∑ π:P m,if π x=x then q1 σ π else 0) =
    ∑ π:P m,if π y=y then q1 σ π else 0:=fun x y=>by
  let u:P m:=Equiv.swap x y
  let eC:P m≃P m :=
   {
    toFun:=fun π=>u*π*u⁻¹
    invFun:=fun π=>u⁻¹*π*u
    left_inv:=fun π=>by group
    right_inv:=fun π=>by group }
  rw [← Equiv.sum_comp eC (fun π=>if π x=x then q1 σ π else 0)]
  refine sum_congr rfl (fun π _=>?_)
  change (if (u*π*u⁻¹) x=x then q1 σ (u*π*u⁻¹) else 0)=_
  rw [qdh]
  have h9:(u*π*u⁻¹) x=x↔π y=y:=by
   change u (π (u⁻¹ x))=x↔π y=y
   have hux:u⁻¹ x=y:=by simp [u]
   rw [hux]
   constructor
   ·intro h;have:=congr_arg (⇑(u⁻¹:P m)) h;simp [u] at this;exact this
   ·intro h;rw [h];simp [u]
  simp only [h9]
 have h0:(∑ π:P m,if π a=a then q1 σ π else 0)=(qy σ:ℝ)/(m:ℝ):=by
  have h7:(∑ x:Fin m,∑ π:P m,if π x=x then q1 σ π else 0)=(qy σ:ℝ):=by
   rw [sum_comm]
   have hin:∀ π:P m,(∑ x:Fin m,if π x=x then q1 σ π else 0)=(qy σ:ℝ)*q1 σ π:=fun π=>by
    have h1:(∑ x:Fin m,if π x=x then q1 σ π else 0)=(qy π:ℝ)*q1 σ π:=by
     unfold qy
     rw [← sum_filter,sum_const,nsmul_eq_mul]
    rw [h1];unfold q1;split_ifs with hp
    ·rw [qda hp]
    ·simp
   simp_rw [hin,← mul_sum,qco,mul_one]
  have h5:(∑ x:Fin m,∑ π:P m,if π x=x then q1 σ π else 0) =
    (m:ℝ)*∑ π:P m,if π a=a then q1 σ π else 0:=by
   simp_rw [h6 _ a,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hm0:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  rw [eq_div_iff hm0,mul_comm,← h5,h7]
 by_cases hca:c=a
 ·subst hca;simp [h0]
 ·simp only [hca,↓reduceIte]
  have h11:∀ y:Fin m,y≠a →
    (∑ π:P m,if π a=y then q1 σ π else 0) =
     ∑ π:P m,if π a=c then q1 σ π else 0:=fun y hy=>by
   let u:P m:=Equiv.swap y c
   have hua:u a=a:=Equiv.swap_apply_of_ne_of_ne hy.symm (Ne.symm hca)
   have h8:u⁻¹ a=a:=by simp [u,Equiv.swap_apply_of_ne_of_ne hy.symm (Ne.symm hca)]
   let eC:P m≃P m :=
    {
     toFun:=fun π=>u*π*u⁻¹
     invFun:=fun π=>u⁻¹*π*u
     left_inv:=fun π=>by group
     right_inv:=fun π=>by group }
   rw [← Equiv.sum_comp eC (fun π=>if π a=y then q1 σ π else 0)]
   refine sum_congr rfl (fun π _=>?_)
   change (if (u*π*u⁻¹) a=y then q1 σ (u*π*u⁻¹) else 0)=_
   rw [qdh]
   have h9:(u*π*u⁻¹) a=y↔π a=c:=by
    change u (π (u⁻¹ a))=y↔π a=c
    rw [h8]
    constructor
    ·intro h;have:=congr_arg (⇑(u⁻¹:P m)) h;simp [u] at this;exact this
    ·intro h;rw [h];simp [u]
   simp only [h9]
  have h10:(∑ y:Fin m,∑ π:P m,if π a=y then q1 σ π else 0)=1:=by
   rw [sum_comm]
   have h1:∀ π:P m,(∑ y:Fin m,if π a=y then q1 σ π else 0)=q1 σ π:=fun π=>by simp
   simp_rw [h1,qco]
  have h3:(∑ y:Fin m,∑ π:P m,if π a=y then q1 σ π else 0) =
    (∑ π:P m,if π a=a then q1 σ π else 0) +
    ∑ y∈Finset.univ.erase a,∑ π:P m,if π a=y then q1 σ π else 0:=by
   rw [← Finset.add_sum_erase _ _ (mem_univ a)]
  have h2:(∑ y∈Finset.univ.erase a,∑ π:P m,if π a=y then q1 σ π else 0) =
    ((m:ℝ) - 1)*∑ π:P m,if π a=c then q1 σ π else 0:=by
   have h4:(∑ y∈Finset.univ.erase a,∑ π:P m,if π a=y then q1 σ π else 0) =
     ∑ _∈Finset.univ.erase a,∑ π:P m,if π a=c then q1 σ π else 0 :=
    sum_congr rfl (fun y hy=>h11 y (Finset.mem_erase.mp hy).1)
   rw [h4,sum_const,Finset.card_erase_of_mem (mem_univ a),
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega:1≤ m),Nat.cast_one]
  rw [h3,h0,h2] at h10
  have hm0:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  have hm1:(m:ℝ) - 1≠0:=by
   have:(2:ℝ)≤ (m:ℝ):=by exact_mod_cast hm
   linarith
  field_simp [hm0,hm1] at h10 ⊢
  linarith
lemma qcd {m:ℕ} (hm:2≤ m) (σ:P m) (a b:Fin m) :
  qb (q1 σ) (zt a b) =
   (((qy σ:ℝ) - 1)/((m:ℝ) - 1))•zt a b +
   (((m:ℝ) - (qy σ:ℝ))/((m:ℝ)*((m:ℝ) - 1)))•vR m:=by
 ext g
 change (∑ π:P m,q1 σ π*(if (g*π) a=b then (1:ℝ) else 0)) =
  (((qy σ:ℝ) - 1)/((m:ℝ) - 1))*(if g a=b then 1 else 0) +
  (((m:ℝ) - (qy σ:ℝ))/((m:ℝ)*((m:ℝ) - 1)))*1
 have h1:∀ π:P m,q1 σ π*(if (g*π) a=b then (1:ℝ) else 0) =
   if π a=g⁻¹ b then q1 σ π else 0:=fun π=>by
  have h0:(g*π) a=b↔π a=g⁻¹ b:=by
   change g (π a)=b↔π a=g⁻¹ b
   constructor
   ·intro h;rw [← h];exact (Equiv.symm_apply_apply g _).symm
   ·intro h;rw [h];exact Equiv.apply_symm_apply g _
  simp only [h0];split_ifs <;> simp
 simp_rw [h1,qgw hm σ a (g⁻¹ b)]
 have h0:g⁻¹ b=a↔g a=b:=by
  constructor
  ·intro h;rw [← h];exact Equiv.apply_symm_apply g b
  ·intro h;rw [← h];exact Equiv.symm_apply_apply g a
 have hm0:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 have hm1:(m:ℝ) - 1≠0:=by
  have:(2:ℝ)≤ (m:ℝ):=by exact_mod_cast hm
  linarith
 simp only [h0]
 by_cases hga:g a=b
 ·simp only [hga,↓reduceIte,mul_one];field_simp [hm0,hm1];ring
 ·simp only [hga,↓reduceIte,mul_zero,zero_add,mul_one]
lemma qfi {m:ℕ} (hm:2≤ m) (σ:P m) (a b:Fin m) :
  qb (q1 σ) (wT a b) =
   (sgn σ*(((qy σ:ℝ) - 1)/((m:ℝ) - 1)))•wT a b +
   (sgn σ*(((m:ℝ) - (qy σ:ℝ))/((m:ℝ)*((m:ℝ) - 1))))•vS m:=by
 ext g
 have h0:=congr_arg (fun v:qP m=>qh v g) (qcd hm σ a b)
 have h3:qh (qb (q1 σ) (wT a b)) g =
   sgn σ*sgn g*qh (qb (q1 σ) (zt a b)) g:=by
  change (∑ π:P m,q1 σ π*if (g*π) a=b then sgn (g*π) else 0) =
   sgn σ*sgn g*∑ π:P m,q1 σ π*if (g*π) a=b then (1:ℝ) else 0
  rw [mul_sum]
  refine sum_congr rfl (fun π _=>?_)
  unfold q1;split_ifs with h1 h2
  ·rw [qS,qbh h1];ring
  ·simp
  ·simp
  ·simp
 change qh (qb (q1 σ) (wT a b)) g=_
 rw [h3,h0]
 simp only [zt,wT,vR,vS,qh,toH,PiLp.add_apply,PiLp.smul_apply,
  WithLp.equiv_apply,WithLp.equiv_symm_apply,smul_eq_mul]
 split_ifs <;> ring
lemma zI {m:ℕ} (hm:4≤ m) (σ:P m) {M:ℝ} (hM:0≤ M)
  (hU1:|((qy σ:ℝ) - 1)/((m:ℝ) - 1)|≤ M)
  (h24:∀ f:qP m,f∈vg m→ |inner ℝ f (qb (q1 σ) f)|≤ M*inner ℝ f f) :
  qO m σ M:=by
 intro f hf
 let x:qP m:=toH f
 have h6:x∈qkl m:=hf
 have hC:IsCompl (vg m) (qcn m ⊔ qbc m):=by
  rw [qH]
  exact (qcn m ⊔ qbc m).isCompl_orthogonal.symm
 have h30:x∈vg m ⊔ (qcn m ⊔ qbc m):=by rw [hC.sup_eq_top];trivial
 obtain ⟨xd,hxd,xu,hxu,hx_eq⟩:=Submodule.mem_sup.mp h30
 obtain ⟨xp,hxp,xm,hxm,rfl⟩:=Submodule.mem_sup.mp hxu
 let α:ℝ:=((qy σ:ℝ) - 1)/((m:ℝ) - 1)
 have h19:∃ c:ℝ,qb (q1 σ) xp=α•xp+c•vR m:=by
  refine Submodule.span_induction ?_ ⟨0,by simp⟩
   (fun u v _ _ ⟨c1,h1⟩ ⟨c2,h2⟩=>⟨c1+c2,by rw [map_add,h1,h2,smul_add,add_smul];module⟩)
   (fun r u _ ⟨c,hc⟩=>⟨r*c,by rw [map_smul,hc];module⟩)
   hxp
  rintro _ ⟨⟨a,b⟩,rfl⟩
  exact ⟨((m:ℝ) - (qy σ:ℝ))/((m:ℝ)*((m:ℝ) - 1)),qcd (by omega) σ a b⟩
 have h22:∃ c:ℝ,qb (q1 σ) xm=(sgn σ*α)•xm+c•vS m:=by
  refine Submodule.span_induction ?_ ⟨0,by simp⟩
   (fun u v _ _ ⟨c1,h1⟩ ⟨c2,h2⟩=>⟨c1+c2,by rw [map_add,h1,h2,smul_add,add_smul];module⟩)
   (fun r u _ ⟨c,hc⟩=>⟨r*c,by rw [map_smul,hc];module⟩)
   hxm
  rintro _ ⟨⟨a,b⟩,rfl⟩
  exact ⟨sgn σ*(((m:ℝ) - (qy σ:ℝ))/((m:ℝ)*((m:ℝ) - 1))),qfi (by omega) σ a b⟩
 obtain ⟨cp,hcp⟩:=h19
 obtain ⟨cm,hcm⟩:=h22
 have h28:inner ℝ xd xp=0:=by
  rw [qH,Submodule.mem_orthogonal] at hxd
  rw [real_inner_comm];exact hxd xp (Submodule.mem_sup_left hxp)
 have h29:inner ℝ xd xm=0:=by
  rw [qH,Submodule.mem_orthogonal] at hxd
  rw [real_inner_comm];exact hxd xm (Submodule.mem_sup_right hxm)
 have h31:inner ℝ xp xm=0:=vM hm xp hxp xm hxm
 have h7:inner ℝ xp (vR m)=0:=by
  have h18:inner ℝ x (vR m)=0:=by
   rw [qL];unfold q2
   change (∑ g:P m,qh x g*1)=0
   simp_rw [mul_one];exact h6.1
  have h12:inner ℝ xd (vR m)=0:=by
   rw [qH,Submodule.mem_orthogonal] at hxd
   rw [real_inner_comm];exact hxd (vR m) (Submodule.mem_sup_left (qai (by omega)))
  have h14:inner ℝ xm (vR m)=0:=by
   rw [real_inner_comm];exact vM hm (vR m) (qai (by omega)) xm hxm
  rw [← hx_eq,inner_add_left,inner_add_left,h12,h14] at h18;linarith
 have h5:inner ℝ xm (vS m)=0:=by
  have h21:inner ℝ x (vS m)=0:=by
   rw [qL];unfold q2
   change (∑ g:P m,qh x g*sgn g)=0
   have:∀ g:P m,qh x g*sgn g=sgn g*qh x g:=fun _=>mul_comm _ _
   simp_rw [this];exact h6.2
  have h8:inner ℝ xd (vS m)=0:=by
   rw [qH,Submodule.mem_orthogonal] at hxd
   rw [real_inner_comm];exact hxd (vS m) (Submodule.mem_sup_right (wU (by omega)))
  have h10:inner ℝ xp (vS m)=0 :=
   vM hm xp hxp (vS m) (wU (by omega))
  rw [← hx_eq,inner_add_left,inner_add_left,h8,h10] at h21;linarith
 have h23:inner ℝ (qb (q1 σ) xd) xp=0:=by
  have h32:=vZ (q1 σ) hxd
  rw [qH,Submodule.mem_orthogonal] at h32
  rw [real_inner_comm];exact h32 xp (Submodule.mem_sup_left hxp)
 have h27:inner ℝ (qb (q1 σ) xd) xm=0:=by
  have h32:=vZ (q1 σ) hxd
  rw [qH,Submodule.mem_orthogonal] at h32
  rw [real_inner_comm];exact h32 xm (Submodule.mem_sup_right hxm)
 have h9:inner ℝ xd (qb (q1 σ) xp)=0:=by
  rw [← vr (zM σ)];exact h23
 have h15:inner ℝ xd (qb (q1 σ) xm)=0:=by
  rw [← vr (zM σ)];exact h27
 have h13:inner ℝ xp (qb (q1 σ) xm)=0:=by
  rw [hcm,inner_add_right,inner_smul_right,inner_smul_right,h31,
   vM hm xp hxp (vS m) (wU (by omega))];ring
 have h11:inner ℝ xm (qb (q1 σ) xp)=0:=by
  rw [← vr (zM σ),real_inner_comm];exact h13
 have h0:inner ℝ x x=inner ℝ xd xd+inner ℝ xp xp+inner ℝ xm xm:=by
  rw [← hx_eq]
  simp only [inner_add_left,inner_add_right]
  rw [real_inner_comm xd xp,real_inner_comm xd xm,real_inner_comm xp xm,h28,h29,h31];ring
 have h3:inner ℝ x (qb (q1 σ) x) =
   inner ℝ xd (qb (q1 σ) xd)+α*inner ℝ xp xp+(sgn σ*α)*inner ℝ xm xm:=by
  rw [← hx_eq,map_add,map_add]
  simp only [inner_add_left,inner_add_right]
  rw [real_inner_comm (qb (q1 σ) xd) xp,real_inner_comm (qb (q1 σ) xd) xm,
   h9,h15,h23,h27,h13,h11]
  have h17:inner ℝ xp (qb (q1 σ) xp)=α*inner ℝ xp xp:=by
   rw [hcp,inner_add_right,inner_smul_right,inner_smul_right,h7];ring
  have h16:inner ℝ xm (qb (q1 σ) xm)=(sgn σ*α)*inner ℝ xm xm:=by
   rw [hcm,inner_add_right,inner_smul_right,inner_smul_right,h5];ring
  rw [h17,h16];ring
 have h1:q2 f (opR (q1 σ) f)=inner ℝ x (qb (q1 σ) x):=by
  rw [qL];rfl
 have h2:q5 f=inner ℝ x x:=by
  rw [qei];rfl
 rw [h1,h2,h3,h0]
 have h25:=h24 xd hxd
 have h4:|sgn σ|=1:=by
  have hsq:=vC σ
  have:|sgn σ|^2=1:=by rw [sq_abs,hsq]
  nlinarith [abs_nonneg (sgn σ)]
 have h20:|α*inner ℝ xp xp|≤ M*inner ℝ xp xp:=by
  rw [abs_mul,abs_of_nonneg real_inner_self_nonneg]
  exact mul_le_mul_of_nonneg_right hU1 real_inner_self_nonneg
 have h26:|(sgn σ*α)*inner ℝ xm xm|≤ M*inner ℝ xm xm:=by
  rw [abs_mul,abs_mul,h4,one_mul,abs_of_nonneg real_inner_self_nonneg]
  exact mul_le_mul_of_nonneg_right hU1 real_inner_self_nonneg
 calc |inner ℝ xd (qb (q1 σ) xd)+α*inner ℝ xp xp+(sgn σ*α)*inner ℝ xm xm|
   ≤ |inner ℝ xd (qb (q1 σ) xd)+α*inner ℝ xp xp|+|(sgn σ*α)*inner ℝ xm xm| :=
    abs_add_le _ _
  _≤ |inner ℝ xd (qb (q1 σ) xd)|+|α*inner ℝ xp xp|+|(sgn σ*α)*inner ℝ xm xm|:=by
    linarith [abs_add_le (inner ℝ xd (qb (q1 σ) xd)) (α*inner ℝ xp xp)]
  _≤ M*inner ℝ xd xd+M*inner ℝ xp xp+M*inner ℝ xm xm:=by linarith
  _=M*(inner ℝ xd xd+inner ℝ xp xp+inner ℝ xm xm):=by ring
theorem qej
  (h2:∀ (m:ℕ),5≤ m →
   ∀ (E:Submodule ℂ (Equiv.Perm (Fin m)→ ℂ)),
    E≠⊥ →
    (∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (g⁻¹*x))∈E) →
    (∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (x*g))∈E) →
    (∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then f g else 0)=0) →
    (∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then sgnC g*f g else 0)=0) →
    (dimBound m)^2≤ Module.finrank ℂ E)
  {m:ℕ} (hm:5≤ m) (σ:P m) {M:ℝ} (hM:0≤ M)
  (hU1:|((qy σ:ℝ) - 1)/((m:ℝ) - 1)|≤ M)
  (h3:(m.factorial:ℝ)/((q3 σ).card:ℝ) - 2≤ ((dimBound m:ℝ)^2)*M^2) :
  qO m σ M:=by
 refine zI (by omega) σ hM hU1 ?_
 refine wq h2 hm (zM σ) (qdh σ) 1 (by omega) hM ?_
 rw [show 2*1=2 from rfl,qah (zM σ),qco,qfx,one_pow,vC]
 have h0:(∑ π:P m,(q1 σ π)^2)=1/((q3 σ).card:ℝ):=by
  have h1:∀ π:P m,(q1 σ π)^2=if π∈q3 σ then (1/((q3 σ).card:ℝ))^2 else 0 :=
   fun π=>by unfold q1;split_ifs <;> simp
  simp_rw [h1,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have hne:((q3 σ).card:ℝ)≠0:=Nat.cast_ne_zero.mpr (qat σ).ne'
  field_simp [hne]
 rw [h0,mul_one_div];linarith
theorem qhz
  (h0:∀ (m:ℕ),5≤ m →
   ∀ (E:Submodule ℂ (Equiv.Perm (Fin m)→ ℂ)),
    E≠⊥ →
    (∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (g⁻¹*x))∈E) →
    (∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (x*g))∈E) →
    (∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then f g else 0)=0) →
    (∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then sgnC g*f g else 0)=0) →
    (dimBound m)^2≤ Module.finrank ℂ E)
  {m:ℕ} (hm:5≤ m) (σ:P m) {M:ℝ} (hM:0≤ M)
  (hU1:|((qy σ:ℝ) - 1)/((m:ℝ) - 1)|≤ M)
  (h1:(m.factorial:ℝ)*(∑ x:P m,(qdg (q1 σ) (q1 σ) x)^2) - 2 ≤
    ((dimBound m:ℝ)^2)*M^4) :
  qO m σ M:=by
 refine zI (by omega) σ hM hU1 ?_
 refine wq h0 hm (zM σ) (qdh σ) 2 (by omega) hM ?_
 rw [show 2*2=4 from rfl,qho (zM σ),qco,qfx,one_pow]
 have hs4:(sgn σ)^4=1:=by
  rw [show (4:ℕ)=2*2 from rfl,pow_mul,vC,one_pow]
 rw [hs4];linarith
def qu {k:ℕ} (r:Fin k):Fin k:=⟨(r.val+1) % k,Nat.mod_lt _ r.pos⟩
def zo {k:ℕ} (d r:Fin k):Fin k:=⟨(r.val+d.val) % k,Nat.mod_lt _ r.pos⟩
abbrev qJ (k m:ℕ):=OrderedTuple k m
noncomputable def q4 (k m:ℕ) (π:P m):Finset (qJ k m) :=
 Finset.univ.filter (fun v=>∀ r:Fin k,π (v.1 r)=v.1 (qu r))
noncomputable def qg (n k:ℕ):P (n+k)→ ℝ :=
 fun π=>((q4 k (n+k) π).card:ℝ)/((n+k).factorial:ℝ)
noncomputable def qG (n k:ℕ):P (n+k)→ ℝ :=
 fun π=>((-1:ℝ)^(k - 1)*sgn π)*qg n k π
lemma zp {m:ℕ} (S:Finset (Fin m)) (f:Fin m→ Fin m)
  (hf:Set.InjOn f S) :
  (Finset.univ.filter (fun π:P m=>∀ x∈S,π x=f x)).card=(m - S.card).factorial:=by
 let T:Finset (Fin m):=S.image f
 have h5:T.card=S.card:=Finset.card_image_of_injOn hf
 have h0:Fintype.card {x:Fin m // x∉S}=Fintype.card {y:Fin m // y∉T}:=by
  have h1:Fintype.card {x:Fin m // x∉S}=(Sᶜ:Finset (Fin m)).card:=by
   rw [Fintype.card_subtype];congr 1;ext x;simp
  have h2:Fintype.card {y:Fin m // y∉T}=(Tᶜ:Finset (Fin m)).card:=by
   rw [Fintype.card_subtype];congr 1;ext y;simp
  rw [h1,h2,Finset.card_compl,Finset.card_compl,h5]
 let eComp:{x:Fin m // x∉S}≃{y:Fin m // y∉T}:=Fintype.equivOfCardEq h0
 let fwd:Fin m→ Fin m:=fun x=>if hx:x∈S then f x else (eComp ⟨x,hx⟩).1
 have h4:Function.Injective fwd:=by
  intro x₁ x₂ h
  dsimp [fwd] at h
  split_ifs at h with h1 h2 h2
  ·exact hf h1 h2 h
  ·exfalso;exact (eComp ⟨x₂,h2⟩).2 (h ▸ Finset.mem_image_of_mem f h1)
  ·exfalso;exact (eComp ⟨x₁,h1⟩).2 (h.symm ▸ Finset.mem_image_of_mem f h2)
  ·exact congr_arg Subtype.val (eComp.injective (Subtype.ext h))
 let π₀:P m:=Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp h4)
 have hπ₀_on:∀ x∈S,π₀ x=f x:=fun x hx=>by
  change fwd x=f x;simp [fwd,hx]
 have h3:Fintype.card {x:Fin m // x∉S}=m - S.card:=by
  rw [Fintype.card_subtype]
  have hEq:Finset.univ.filter (fun x:Fin m=>x∉S)=Sᶜ:=by ext x;simp
  rw [hEq,Finset.card_compl,Fintype.card_fin]
 rw [← h3,← Fintype.card_perm]
 symm
 refine card_bij (fun τ _=>π₀*Equiv.Perm.ofSubtype τ) ?_ ?_ ?_
 ·intro τ _
  rw [mem_filter];refine ⟨mem_univ _,fun x hx=>?_⟩
  change π₀ (Equiv.Perm.ofSubtype τ x)=f x
  rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp [hx]),hπ₀_on x hx]
 ·intro τ₁ _ τ₂ _ h
  exact Equiv.Perm.ofSubtype_injective (mul_left_cancel h)
 ·intro π hπ
  have h8:∀ x∈S,(π₀⁻¹*π) x=x:=fun x hx=>by
   change π₀⁻¹ (π x)=x
   rw [(mem_filter.mp hπ).2 x hx,← hπ₀_on x hx,vQ]
  have h7:∀ x:Fin m,x∉S→ (π₀⁻¹*π) x∉S:=fun x hx hmem=>by
   have h1:=h8 ((π₀⁻¹*π) x) hmem
   have h2:((π₀⁻¹*π) x)=x:=(π₀⁻¹*π).injective h1
   exact hx (h2 ▸ hmem)
  have h6:∀ x:Fin m,x∉S→ (π₀⁻¹*π)⁻¹ x∉S:=fun x hx hmem=>by
   have h1:=h8 ((π₀⁻¹*π)⁻¹ x) hmem
   rw [vE] at h1
   exact hx (h1 ▸ hmem)
  let τ:Equiv.Perm {x:Fin m // x∉S} :=
   {
    toFun:=fun x=>⟨(π₀⁻¹*π) x.1,h7 x.1 x.2⟩
    invFun:=fun x=>⟨(π₀⁻¹*π)⁻¹ x.1,h6 x.1 x.2⟩
    left_inv:=fun x=>Subtype.ext (vQ _ x.1)
    right_inv:=fun x=>Subtype.ext (vE _ x.1) }
  refine ⟨τ,mem_univ _,?_⟩
  apply Equiv.Perm.ext;intro x
  change π₀ (Equiv.Perm.ofSubtype τ x)=π x
  by_cases hx:x∈S
  ·rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ (show ¬ (x∉S) by simp [hx]),hπ₀_on x hx,
    (mem_filter.mp hπ).2 x hx]
  ·rw [Equiv.Perm.ofSubtype_apply_of_mem τ hx]
   change π₀ ((π₀⁻¹*π) x)=π x
   change π₀ (π₀⁻¹ (π x))=π x
   exact vE π₀ (π x)
lemma qhu {k m:ℕ}:Fintype.card (qJ k m)=m.descFactorial k:=by
 let e:qJ k m≃(Fin k ↪ Fin m) :=
  {
   toFun:=fun v=>⟨v.1,v.2⟩
   invFun:=fun v=>⟨v.1,v.2⟩
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl }
 rw [Fintype.card_congr e,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
lemma zN {k m:ℕ} (hkm:k≤ m) :
  Fintype.card (qJ k m)*(m - k).factorial=m.factorial:=by
 rw [qhu,zB hkm]
lemma zU {k m:ℕ} (v:qJ k m) :
  (Finset.univ.filter (fun π:P m=>v∈q4 k m π)).card=(m - k).factorial:=by
 let S:Finset (Fin m):=Finset.univ.image v.1
 have h2:S.card=k:=by rw [Finset.card_image_of_injective _ v.2,card_univ,Fintype.card_fin]
 let f:Fin m→ Fin m:=fun x =>
  if hx:∃ r:Fin k,v.1 r=x then v.1 (qu (Classical.choose hx)) else x
 have h5:∀ r:Fin k,f (v.1 r)=v.1 (qu r):=fun r=>by
  have hex:∃ r':Fin k,v.1 r'=v.1 r:=⟨r,rfl⟩
  simp only [f,dif_pos hex]
  have hch:Classical.choose hex=r:=v.2 (Classical.choose_spec hex)
  rw [hch]
 have h0:Function.Injective (@qu k):=by
  intro a b hab
  have h4:=congr_arg Fin.val hab
  dsimp [qu] at h4
  have ha:=a.isLt;have hb:=b.isLt
  by_cases ha':a.val+1< k <;> by_cases hb':b.val+1< k
  ·rw [Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb'] at h4;exact Fin.ext (by omega)
  ·have:b.val+1=k:=by omega
   rw [Nat.mod_eq_of_lt ha',this,Nat.mod_self] at h4;omega
  ·have:a.val+1=k:=by omega
   rw [this,Nat.mod_self,Nat.mod_eq_of_lt hb'] at h4;omega
  ·exact Fin.ext (by omega)
 have h1:Set.InjOn f S:=by
  intro x₁ hx₁ x₂ hx₂ heq
  obtain ⟨r₁,_,rfl⟩:=mem_image.mp hx₁
  obtain ⟨r₂,_,rfl⟩:=mem_image.mp hx₂
  rw [h5 r₁,h5 r₂] at heq
  rw [h0 (v.2 heq)]
 have h3:Finset.univ.filter (fun π:P m=>v∈q4 k m π) =
   Finset.univ.filter (fun π:P m=>∀ x∈S,π x=f x):=by
  ext π
  simp only [mem_filter,mem_univ,true_and,q4]
  constructor
  ·intro h x hx
   obtain ⟨r,_,rfl⟩:=mem_image.mp hx
   rw [h5 r];exact h r
  ·intro h r
   rw [← h5 r];exact h (v.1 r) (Finset.mem_image_of_mem _ (mem_univ r))
 rw [h3,zp S f h1,h2]
lemma qhk {k m:ℕ} (π:P m) :
  (q4 k m π⁻¹).card=(q4 k m π).card:=by
 let revIdx:Fin k→ Fin k:=fun r=>⟨k - 1 - r.val,by have:=r.isLt;omega⟩
 have h4:∀ r:Fin k,revIdx (revIdx r)=r:=fun r=>Fin.ext (by dsimp [revIdx];have:=r.isLt;omega)
 have h3:Function.Injective revIdx:=Function.LeftInverse.injective h4
 have h0:∀ r:Fin k,qu (revIdx (qu r))=revIdx r:=fun r=>by
  apply Fin.ext;dsimp [qu,revIdx]
  have hr:=r.isLt
  by_cases h:r.val+1< k
  ·rw [Nat.mod_eq_of_lt h,show k - 1 - (r.val+1)+1=k - 1 - r.val by omega,
    Nat.mod_eq_of_lt (by omega)]
  ·have hk1:r.val+1=k:=by omega
   rw [hk1,Nat.mod_self,Nat.sub_zero,show k - 1+1=k by omega,Nat.mod_self];omega
 refine card_bij (fun v _=>⟨fun r=>v.1 (revIdx r),v.2.comp h3⟩) ?_ ?_ ?_
 ·intro v hv
  rw [q4,mem_filter] at hv ⊢
  refine ⟨mem_univ _,fun r=>?_⟩
  have h1:=hv.2 (revIdx (qu r))
  rw [h0 r] at h1
  have h2:=congr_arg (⇑π) h1
  rw [vE] at h2
  exact h2.symm
 ·intro v₁ _ v₂ _ heq
  apply Function.Embedding.ext;intro r
  have h:=congr_fun (congr_arg DFunLike.coe heq) (revIdx r)
  simpa [h4 r] using h
 ·intro v hv
  rw [q4,mem_filter] at hv
  refine ⟨⟨fun r=>v.1 (revIdx r),v.2.comp h3⟩,?_,by apply Function.Embedding.ext;intro r;simp [h4 r]⟩
  rw [q4,mem_filter]
  refine ⟨mem_univ _,fun r=>?_⟩
  have h1:=hv.2 (revIdx (qu r))
  rw [h0 r] at h1
  have h2:=congr_arg (⇑π⁻¹) h1
  rw [vQ] at h2
  exact h2.symm
lemma qgx {k m:ℕ} (c π:P m) :
  (q4 k m (c*π*c⁻¹)).card=(q4 k m π).card:=by
 refine card_bij (fun v _=>⟨fun r=>c⁻¹ (v.1 r),c⁻¹.injective.comp v.2⟩) ?_ ?_ ?_
 ·intro v hv
  rw [q4,mem_filter] at hv ⊢
  refine ⟨mem_univ _,fun r=>?_⟩
  have h1:=hv.2 r
  change c (π (c⁻¹ (v.1 r)))=v.1 (qu r) at h1
  apply c.injective;rw [h1,vE]
 ·intro v₁ _ v₂ _ heq
  apply Function.Embedding.ext;intro r
  exact c⁻¹.injective (congr_fun (congr_arg DFunLike.coe heq) r)
 ·intro v hv
  rw [q4,mem_filter] at hv
  refine ⟨⟨fun r=>c (v.1 r),c.injective.comp v.2⟩,?_,by apply Function.Embedding.ext;intro r;exact vQ c (v.1 r)⟩
  rw [q4,mem_filter]
  refine ⟨mem_univ _,fun r=>?_⟩
  change c (π (c⁻¹ (c (v.1 r))))=c (v.1 (qu r))
  rw [vQ,hv.2 r]
lemma qau {n k:ℕ} (π:P (n+k)):qg n k π⁻¹=qg n k π:=by
 unfold qg;rw [qhk]
lemma qdq {n k:ℕ} (c π:P (n+k)):qg n k (c*π*c⁻¹)=qg n k π:=by
 unfold qg;rw [qgx]
lemma qbs {n k:ℕ} (π:P (n+k)):qG n k π⁻¹=qG n k π:=by
 unfold qG;rw [zW,qau]
lemma qjc {n k:ℕ} (c π:P (n+k)):qG n k (c*π*c⁻¹)=qG n k π:=by
 unfold qG;rw [qdq]
 have hs:sgn (c*π*c⁻¹)=sgn π:=by
  rw [qS,qS,zW]
  calc sgn c*sgn π*sgn c=(sgn c)^2*sgn π:=by ring
   _=sgn π:=by rw [vC,one_mul]
 rw [hs]
lemma qek {n k:ℕ}:(∑ π:P (n+k),qg n k π)=1:=by
 unfold qg
 rw [← sum_div]
 have h0:(∑ π:P (n+k),((q4 k (n+k) π).card:ℝ))=((n+k).factorial:ℝ):=by
  have h3:(∑ π:P (n+k),(q4 k (n+k) π).card)=(n+k).factorial:=by
   have h1:(∑ π:P (n+k),(q4 k (n+k) π).card) =
     ∑ π:P (n+k),∑ v:qJ k (n+k),if v∈q4 k (n+k) π then 1 else 0:=by
    refine sum_congr rfl (fun π _=>by rw [Finset.sum_boole,filter_mem_eq_inter,univ_inter];simp)
   rw [h1,sum_comm]
   have h2:∀ v:qJ k (n+k),(∑ π:P (n+k),if v∈q4 k (n+k) π then 1 else 0)=n.factorial:=fun v=>by
    rw [Finset.sum_boole,Nat.cast_id]
    simpa [Nat.add_sub_cancel] using zU v
   simp_rw [h2,sum_const,card_univ,smul_eq_mul]
   simpa [Nat.add_sub_cancel] using zN (k:=k) (m:=n+k) (by omega)
  exact_mod_cast h3
 rw [h0,div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
lemma qel {n k:ℕ} (hn:2≤ n) :
  (∑ π:P (n+k),sgn π*qg n k π)=0:=by
 unfold qg
 have h1:(∑ π:P (n+k),sgn π*(((q4 k (n+k) π).card:ℝ)/((n+k).factorial:ℝ))) =
   (1/((n+k).factorial:ℝ)) *
    ∑ v:qJ k (n+k),∑ π:P (n+k),if v∈q4 k (n+k) π then sgn π else 0:=by
  conv_rhs=>rw [sum_comm,mul_sum]
  refine sum_congr rfl (fun π _=>?_)
  have h2:(∑ v:qJ k (n+k),if v∈q4 k (n+k) π then sgn π else 0) =
    ((q4 k (n+k) π).card:ℝ)*sgn π:=by
   rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  rw [h2];ring
 rw [h1]
 suffices hzero:∀ v:qJ k (n+k),(∑ π:P (n+k),if v∈q4 k (n+k) π then sgn π else 0)=0 by
  rw [Finset.sum_eq_zero (fun v _=>hzero v),mul_zero]
 intro v
 let S:Finset (Fin (n+k)):=Finset.univ.image v.1
 have h5:(Sᶜ:Finset (Fin (n+k))).card≥ 2:=by
  rw [Finset.card_compl,Fintype.card_fin,Finset.card_image_of_injective _ v.2,card_univ,Fintype.card_fin]
  omega
 obtain ⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (by omega:1< (Sᶜ:Finset (Fin (n+k))).card)
 have h4:∀ r:Fin k,v.1 r≠a:=fun r hr =>
  (Finset.mem_compl.mp ha) (hr ▸ Finset.mem_image_of_mem _ (mem_univ r))
 have h0:∀ r:Fin k,v.1 r≠b:=fun r hr =>
  (Finset.mem_compl.mp hb) (hr ▸ Finset.mem_image_of_mem _ (mem_univ r))
 let t:P (n+k):=Equiv.swap a b
 have h3:sgn t=-1:=qbw hab
 let sumV:=∑ π:P (n+k),if v∈q4 k (n+k) π then sgn π else 0
 have h7:sumV=-sumV:=by
  dsimp [sumV]
  conv_lhs=>rw [← Equiv.sum_comp (Equiv.mulRight t)]
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun π _=>?_)
  change (if v∈q4 k (n+k) (π*t) then sgn (π*t) else 0)=_
  have h6:v∈q4 k (n+k) (π*t)↔v∈q4 k (n+k) π:=by
   simp only [q4,mem_filter,mem_univ,true_and]
   refine forall_congr' (fun r=>?_)
   change π (t (v.1 r))=v.1 (qu r)↔_
   rw [Equiv.swap_apply_of_ne_of_ne (h4 r) (h0 r)]
  simp only [h6,qS,h3];split_ifs <;> ring
 change sumV=0;linarith
lemma qjk {n k:ℕ} (hn:2≤ n):(∑ π:P (n+k),qG n k π)=0:=by
 unfold qG
 have h1:(∑ π:P (n+k),(-1:ℝ)^(k - 1)*sgn π*qg n k π) =
   (-1:ℝ)^(k - 1)*∑ π:P (n+k),sgn π*qg n k π:=by
  rw [mul_sum];exact sum_congr rfl (fun π _=>by ring)
 rw [h1,qel hn,mul_zero]
lemma qhp {n k:ℕ}:(∑ π:P (n+k),sgn π*qG n k π)=(-1:ℝ)^(k - 1):=by
 unfold qG
 have h1:(∑ π:P (n+k),sgn π*((-1:ℝ)^(k - 1)*sgn π*qg n k π)) =
   (-1:ℝ)^(k - 1)*∑ π:P (n+k),qg n k π:=by
  rw [mul_sum]
  refine sum_congr rfl (fun π _=>?_)
  calc sgn π*((-1:ℝ)^(k - 1)*sgn π*qg n k π)
    = (-1:ℝ)^(k - 1)*(sgn π)^2*qg n k π:=by ring
   _=(-1:ℝ)^(k - 1)*qg n k π:=by rw [vC,mul_one]
 rw [h1,qek,mul_one]
lemma qfy {k m:ℕ} (hk:2≤ k) (hkm:2*k≤ m) :
  (∑ π:P m,(q4 k m π).card^2)=(k+1)*m.factorial:=by
 have h29:(∑ π:P m,(q4 k m π).card^2) =
   ∑ p:qJ k m × qJ k m,
    (Finset.univ.filter (fun π:P m=>p.1∈q4 k m π∧p.2∈q4 k m π)).card:=by
  have h1:∀ π:P m,(q4 k m π).card^2 =
    ∑ p:qJ k m × qJ k m,if p.1∈q4 k m π∧p.2∈q4 k m π then 1 else 0:=fun π=>by
   rw [sq,Fintype.sum_prod_type]
   have hin:∀ v₁:qJ k m,
      (∑ v₂:qJ k m,if v₁∈q4 k m π∧v₂∈q4 k m π then 1 else 0) =
       if v₁∈q4 k m π then (q4 k m π).card else 0:=fun v₁=>by
    by_cases h:v₁∈q4 k m π
    · simp [h,Finset.sum_boole,filter_mem_eq_inter,univ_inter]
    · simp [h]
   simp_rw [hin,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
  simp_rw [h1];rw [sum_comm]
  refine sum_congr rfl (fun p _=>by rw [Finset.sum_boole,Nat.cast_id])
 rw [h29]
 let isDisj:qJ k m × qJ k m→ Prop:=fun p =>
  Disjoint (Finset.univ.image p.1.1) (Finset.univ.image p.2.1)
 let isShift:qJ k m × qJ k m→ Prop:=fun p =>
  ∃ d:Fin k,∀ r:Fin k,p.2.1 r=p.1.1 (zo d r)
 let A:=Finset.univ.filter isDisj
 let B:=Finset.univ.filter isShift
 have h5:Disjoint A B:=by
  rw [Finset.disjoint_left];intro p hpA hpB
  have hD:isDisj p:=(mem_filter.mp hpA).2
  obtain ⟨d,hd⟩:=(mem_filter.mp hpB).2
  let r₀:Fin k:=⟨0,by omega⟩
  have h19:p.2.1 r₀∈Finset.univ.image p.1.1:=by
   rw [hd r₀];exact Finset.mem_image_of_mem _ (mem_univ _)
  have h13:p.2.1 r₀∈Finset.univ.image p.2.1:=Finset.mem_image_of_mem _ (mem_univ r₀)
  exact Finset.disjoint_left.mp hD h19 h13
 have h8:∀ p:qJ k m × qJ k m,p∉A∪B →
   (Finset.univ.filter (fun π:P m=>p.1∈q4 k m π∧p.2∈q4 k m π)).card=0:=by
  intro p hp
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro π _ ⟨h1,h2⟩
  have h1':∀ r:Fin k,π (p.1.1 r)=p.1.1 (qu r):=(mem_filter.mp h1).2
  have h2':∀ r:Fin k,π (p.2.1 r)=p.2.1 (qu r):=(mem_filter.mp h2).2
  have h14:¬ isDisj p:=fun h=>hp (Finset.mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have h25:¬ isShift p:=fun h=>hp (Finset.mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  rw [Finset.not_disjoint_iff] at h14
  obtain ⟨x,hx1,hx2⟩:=h14
  obtain ⟨r₁,_,rfl⟩:=mem_image.mp hx1
  obtain ⟨r₂,_,hr2⟩:=mem_image.mp hx2
  have h16:∀ t:ℕ,
    p.2.1 ⟨(r₂.val+t) % k,Nat.mod_lt _ (by omega)⟩ =
    p.1.1 ⟨(r₁.val+t) % k,Nat.mod_lt _ (by omega)⟩:=by
   intro t;induction t with
   | zero =>
    simp only [Nat.add_zero]
    have he1:(⟨r₂.val % k,Nat.mod_lt _ (by omega)⟩:Fin k)=r₂:=Fin.ext (Nat.mod_eq_of_lt r₂.isLt)
    have he2:(⟨r₁.val % k,Nat.mod_lt _ (by omega)⟩:Fin k)=r₁:=Fin.ext (Nat.mod_eq_of_lt r₁.isLt)
    rw [he1,he2,hr2]
   | succ t ih =>
    have h21:=congr_arg (⇑π) ih
    rw [h2',h1'] at h21
    have he1:qu (⟨(r₂.val+t) % k,Nat.mod_lt _ (by omega)⟩:Fin k) =
       ⟨(r₂.val+(t+1)) % k,Nat.mod_lt _ (by omega)⟩:=by
      apply Fin.ext;dsimp [qu];rw [Nat.mod_add_mod,add_assoc]
    have he2:qu (⟨(r₁.val+t) % k,Nat.mod_lt _ (by omega)⟩:Fin k) =
       ⟨(r₁.val+(t+1)) % k,Nat.mod_lt _ (by omega)⟩:=by
      apply Fin.ext;dsimp [qu];rw [Nat.mod_add_mod,add_assoc]
    rwa [he1,he2] at h21
  apply h25
  refine ⟨⟨(r₁.val+k - r₂.val) % k,Nat.mod_lt _ (by omega)⟩,fun r=>?_⟩
  have ht:=h16 (r.val+k - r₂.val)
  have hl:(⟨(r₂.val+(r.val+k - r₂.val)) % k,Nat.mod_lt _ (by omega)⟩:Fin k)=r:=by
   apply Fin.ext;simp only [Fin.val_mk]
   have:r₂.val+(r.val+k - r₂.val)=r.val+k:=by have:=r₂.isLt;omega
   rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt r.isLt]
  have hr:(⟨(r₁.val+(r.val+k - r₂.val)) % k,Nat.mod_lt _ (by omega)⟩:Fin k) =
    zo ⟨(r₁.val+k - r₂.val) % k,Nat.mod_lt _ (by omega)⟩ r:=by
   apply Fin.ext;dsimp [zo]
   rw [Nat.add_mod_mod]
   congr 1;have:=r₂.isLt;omega
  rwa [hl,hr] at ht
 rw [← sum_subset (Finset.subset_univ (A∪B)) (fun p _ hp=>h8 p hp),Finset.sum_union h5]
 have h17:(∑ p∈A,(Finset.univ.filter (fun π:P m=>p.1∈q4 k m π∧p.2∈q4 k m π)).card) =
   m.factorial:=by
  have h23:∀ p∈A,
    (Finset.univ.filter (fun π:P m=>p.1∈q4 k m π∧p.2∈q4 k m π)).card =
    (m - 2*k).factorial:=by
   intro p hp
   have hD:Disjoint (Finset.univ.image p.1.1) (Finset.univ.image p.2.1):=(mem_filter.mp hp).2
   let S₁:=Finset.univ.image p.1.1
   let S₂:=Finset.univ.image p.2.1
   let S:=S₁∪S₂
   have h12:S.card=2*k:=by
    rw [Finset.card_union_of_disjoint hD,Finset.card_image_of_injective _ p.1.2,
      Finset.card_image_of_injective _ p.2.2,card_univ,Fintype.card_fin];omega
   let f:Fin m→ Fin m:=fun x =>
    if h1:∃ r:Fin k,p.1.1 r=x then p.1.1 (qu (Classical.choose h1))
    else if h2:∃ r:Fin k,p.2.1 r=x then p.2.1 (qu (Classical.choose h2))
    else x
   have hf1:∀ r:Fin k,f (p.1.1 r)=p.1.1 (qu r):=fun r=>by
    have hex:∃ r':Fin k,p.1.1 r'=p.1.1 r:=⟨r,rfl⟩
    simp only [f,dif_pos hex]
    rw [p.1.2 (Classical.choose_spec hex)]
   have hf2:∀ r:Fin k,f (p.2.1 r)=p.2.1 (qu r):=fun r=>by
    have h18:¬ ∃ r':Fin k,p.1.1 r'=p.2.1 r:=by
      rintro ⟨r',hr'⟩
      exact Finset.disjoint_left.mp hD (hr' ▸ Finset.mem_image_of_mem _ (mem_univ r'))
       (Finset.mem_image_of_mem _ (mem_univ r))
    have hex:∃ r':Fin k,p.2.1 r'=p.2.1 r:=⟨r,rfl⟩
    simp only [f,dif_neg h18,dif_pos hex]
    rw [p.2.2 (Classical.choose_spec hex)]
   have h0:Function.Injective (@qu k):=by
    intro a b hab
    have h28:=congr_arg Fin.val hab;dsimp [qu] at h28
    have ha:=a.isLt;have hb:=b.isLt
    by_cases ha':a.val+1< k <;> by_cases hb':b.val+1< k
    · rw [Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb'] at h28;exact Fin.ext (by omega)
    · have:b.val+1=k:=by omega
      rw [Nat.mod_eq_of_lt ha',this,Nat.mod_self] at h28;omega
    · have:a.val+1=k:=by omega
      rw [this,Nat.mod_self,Nat.mod_eq_of_lt hb'] at h28;omega
    · exact Fin.ext (by omega)
   have h10:Set.InjOn f S:=by
    intro x₁ hx₁ x₂ hx₂ heq
    rcases Finset.mem_union.mp hx₁ with h1 | h1 <;> rcases Finset.mem_union.mp hx₂ with h2 | h2
    · obtain ⟨r₁,_,rfl⟩:=mem_image.mp h1
      obtain ⟨r₂,_,rfl⟩:=mem_image.mp h2
      rw [hf1,hf1] at heq;rw [h0 (p.1.2 heq)]
    · obtain ⟨r₁,_,rfl⟩:=mem_image.mp h1
      obtain ⟨r₂,_,rfl⟩:=mem_image.mp h2
      rw [hf1,hf2] at heq
      exfalso;exact Finset.disjoint_left.mp hD (Finset.mem_image_of_mem _ (mem_univ (qu r₁)))
       (heq ▸ Finset.mem_image_of_mem _ (mem_univ (qu r₂)))
    · obtain ⟨r₁,_,rfl⟩:=mem_image.mp h1
      obtain ⟨r₂,_,rfl⟩:=mem_image.mp h2
      rw [hf2,hf1] at heq
      exfalso;exact Finset.disjoint_left.mp hD (heq.symm ▸ Finset.mem_image_of_mem _ (mem_univ (qu r₂)))
       (Finset.mem_image_of_mem _ (mem_univ (qu r₁)))
    · obtain ⟨r₁,_,rfl⟩:=mem_image.mp h1
      obtain ⟨r₂,_,rfl⟩:=mem_image.mp h2
      rw [hf2,hf2] at heq;rw [h0 (p.2.2 heq)]
   have h26:Finset.univ.filter (fun π:P m=>p.1∈q4 k m π∧p.2∈q4 k m π) =
      Finset.univ.filter (fun π:P m=>∀ x∈S,π x=f x):=by
    ext π
    simp only [mem_filter,mem_univ,true_and,q4]
    constructor
    · rintro ⟨h1,h2⟩ x hx
      rcases Finset.mem_union.mp hx with hm1 | hm2
      ·obtain ⟨r,_,rfl⟩:=mem_image.mp hm1;rw [hf1];exact h1 r
      ·obtain ⟨r,_,rfl⟩:=mem_image.mp hm2;rw [hf2];exact h2 r
    · intro h
      exact ⟨fun r=>by rw [← hf1];exact h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_univ r))),
         fun r=>by rw [← hf2];exact h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_univ r)))⟩
   rw [h26,zp S f h10,h12]
  rw [sum_congr rfl h23,sum_const,smul_eq_mul]
  have h7:A.card=Fintype.card (qJ (2*k) m):=by
   symm
   refine card_bij (fun v _ =>
    (⟨fun r=>v.1 ⟨r.val,by omega⟩,fun a b hab=>Fin.ext (by have:=congr_arg Fin.val (v.2 hab);simpa using this)⟩,
     ⟨fun r=>v.1 ⟨k+r.val,by omega⟩,fun a b hab=>Fin.ext (by have:=congr_arg Fin.val (v.2 hab);simp at this;omega)⟩))
    ?_ ?_ ?_
   ·intro v _
    rw [mem_filter];refine ⟨mem_univ _,?_⟩
    dsimp [isDisj];rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨r₁,_,rfl⟩:=mem_image.mp hx1
    obtain ⟨r₂,_,hr2⟩:=mem_image.mp hx2
    have heq:=congr_arg Fin.val (v.2 hr2)
    simp at heq;have:=r₁.isLt;omega
   ·intro v₁ _ v₂ _ heq
    apply Function.Embedding.ext;intro i
    by_cases hi:i.val< k
    · have h:=congr_fun (congr_arg DFunLike.coe (congr_arg Prod.fst heq)) ⟨i.val,hi⟩
      simpa using h
    · have h:=congr_fun (congr_arg DFunLike.coe (congr_arg Prod.snd heq)) ⟨i.val - k,by have:=i.isLt;omega⟩
      have h15:(⟨k+(i.val - k),by have:=i.isLt;omega⟩:Fin (2*k))=i :=
       Fin.ext (by simp only [Fin.val_mk];omega)
      simpa [h15] using h
   ·intro ⟨v₁,v₂⟩ hp
    have hD:Disjoint (Finset.univ.image v₁.1) (Finset.univ.image v₂.1):=(mem_filter.mp hp).2
    let w:Fin (2*k)→ Fin m:=fun i =>
      if hi:i.val< k then v₁.1 ⟨i.val,hi⟩ else v₂.1 ⟨i.val - k,by have:=i.isLt;omega⟩
    have h11:Function.Injective w:=by
      intro i j hij
      dsimp [w] at hij
      split_ifs at hij with hi hj hj
      ·exact Fin.ext (by have:=congr_arg Fin.val (v₁.2 hij);simpa using this)
      ·exfalso
       have h1:v₁.1 ⟨i.val,hi⟩∈Finset.univ.image v₁.1 :=
        Finset.mem_image_of_mem _ (mem_univ (⟨i.val,hi⟩:Fin k))
       have h2:v₁.1 ⟨i.val,hi⟩∈Finset.univ.image v₂.1:=by
        have hEq:v₁.1 ⟨i.val,hi⟩=v₂.1 ⟨j.val - k,by have:=j.isLt;omega⟩:=hij
        rw [hEq];exact Finset.mem_image_of_mem _ (mem_univ (⟨j.val - k,by have:=j.isLt;omega⟩:Fin k))
       exact Finset.disjoint_left.mp hD h1 h2
      ·exfalso
       have h1:v₁.1 ⟨j.val,hj⟩∈Finset.univ.image v₁.1 :=
        Finset.mem_image_of_mem _ (mem_univ (⟨j.val,hj⟩:Fin k))
       have h2:v₁.1 ⟨j.val,hj⟩∈Finset.univ.image v₂.1:=by
        have hEq:v₁.1 ⟨j.val,hj⟩=v₂.1 ⟨i.val - k,by have:=i.isLt;omega⟩:=hij.symm
        rw [hEq];exact Finset.mem_image_of_mem _ (mem_univ (⟨i.val - k,by have:=i.isLt;omega⟩:Fin k))
       exact Finset.disjoint_left.mp hD h1 h2
      ·exact Fin.ext (by have:=congr_arg Fin.val (v₂.2 hij);simp at this;omega)
    refine ⟨⟨w,h11⟩,mem_univ _,Prod.ext ?_ ?_⟩
    · apply Function.Embedding.ext;intro r;simp [w,r.isLt]
    · apply Function.Embedding.ext;intro r
      have h27:¬ (k+r.val< k):=by omega
      simp [w,h27]
  rw [h7,zN hkm]
 have h20:(∑ p∈B,(Finset.univ.filter (fun π:P m=>p.1∈q4 k m π∧p.2∈q4 k m π)).card) =
   k*m.factorial:=by
  have h24:∀ p∈B,
    (Finset.univ.filter (fun π:P m=>p.1∈q4 k m π∧p.2∈q4 k m π)).card =
    (m - k).factorial:=by
   intro p hp
   obtain ⟨d,hd⟩:=(mem_filter.mp hp).2
   have h26:Finset.univ.filter (fun π:P m=>p.1∈q4 k m π∧p.2∈q4 k m π) =
      Finset.univ.filter (fun π:P m=>p.1∈q4 k m π):=by
    ext π;simp only [mem_filter,mem_univ,true_and,and_iff_left_iff_imp]
    intro h1
    rw [q4,mem_filter] at h1 ⊢
    refine ⟨mem_univ _,fun r=>?_⟩
    rw [hd r,hd (qu r),h1.2 (zo d r)]
    congr 1;apply Fin.ext;dsimp [qu,zo]
    rw [Nat.mod_add_mod,Nat.mod_add_mod];congr 1;ring
   rw [h26,zU p.1]
  rw [sum_congr rfl h24,sum_const,smul_eq_mul]
  have h6:B.card=k*Fintype.card (qJ k m):=by
   have h3:∀ d:Fin k,Function.Injective (zo d):=fun d a b hab=>by
    have h28:=congr_arg Fin.val hab;dsimp [zo] at h28
    have ha:=a.isLt;have hb:=b.isLt;have hd:=d.isLt
    by_cases h1:a.val+d.val< k <;> by_cases h2:b.val+d.val< k
    · rw [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at h28;exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt h1,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h28
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt h2] at h28
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),
       Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h28
      exact Fin.ext (by omega)
   have h4:k*Fintype.card (qJ k m)=Fintype.card (Fin k × qJ k m):=by
    rw [Fintype.card_prod,Fintype.card_fin]
   rw [h4];symm
   refine card_bij (fun q _=>(q.2,⟨fun r=>q.2.1 (zo q.1 r),q.2.2.comp (h3 q.1)⟩)) ?_ ?_ ?_
   ·intro q _;exact mem_filter.mpr ⟨mem_univ _,⟨q.1,fun _=>rfl⟩⟩
   ·intro ⟨d₁,v₁⟩ _ ⟨d₂,v₂⟩ _ heq
    have hv:v₁=v₂:=congr_arg Prod.fst heq
    subst hv
    have h2:=congr_fun (congr_arg DFunLike.coe (congr_arg Prod.snd heq)) ⟨0,by omega⟩
    have h22:zo d₁ ⟨0,by omega⟩=zo d₂ ⟨0,by omega⟩:=v₁.2 h2
    have h9:d₁=d₂:=by
      apply Fin.ext
      have:=congr_arg Fin.val h22
      dsimp [zo] at this
      rwa [Nat.zero_add,Nat.zero_add,Nat.mod_eq_of_lt d₁.isLt,Nat.mod_eq_of_lt d₂.isLt] at this
    exact Prod.ext h9 rfl
   ·intro ⟨v₁,v₂⟩ hp
    obtain ⟨d,hd⟩:=(mem_filter.mp hp).2
    refine ⟨(d,v₁),mem_univ _,Prod.ext rfl (Function.Embedding.ext (fun r=>(hd r).symm))⟩
  rw [h6,mul_assoc,zN (by omega)]
 rw [h17,h20];ring
lemma qbz {n k:ℕ} (hn:k+2≤ n) :
  qdg (qg n k) (qG n k)=0:=by
 ext x
 unfold qdg qG qg
 change (∑ r:P (n+k),(((q4 k (n+k) r).card:ℝ)/((n+k).factorial:ℝ)) *
   (((-1:ℝ)^(k - 1)*sgn (r⁻¹*x))*(((q4 k (n+k) (r⁻¹*x)).card:ℝ)/((n+k).factorial:ℝ))))=0
 have h0:∀ r:P (n+k),
   (((q4 k (n+k) r).card:ℝ)/((n+k).factorial:ℝ)) *
    (((-1:ℝ)^(k - 1)*sgn (r⁻¹*x))*(((q4 k (n+k) (r⁻¹*x)).card:ℝ)/((n+k).factorial:ℝ))) =
   ((-1:ℝ)^(k - 1)*sgn x/((n+k).factorial:ℝ)^2) *
    ∑ p:qJ k (n+k) × qJ k (n+k),
     if p.1∈q4 k (n+k) r∧p.2∈q4 k (n+k) (r⁻¹*x) then sgn r else 0:=fun r=>by
  rw [qS,zW]
  have h2:(∑ p:qJ k (n+k) × qJ k (n+k),
    if p.1∈q4 k (n+k) r∧p.2∈q4 k (n+k) (r⁻¹*x) then sgn r else 0) =
    ((q4 k (n+k) r).card:ℝ)*((q4 k (n+k) (r⁻¹*x)).card:ℝ)*sgn r:=by
   rw [Fintype.sum_prod_type]
   have hin:∀ v₁:qJ k (n+k),
     (∑ v₂:qJ k (n+k),if v₁∈q4 k (n+k) r∧v₂∈q4 k (n+k) (r⁻¹*x) then sgn r else 0) =
     if v₁∈q4 k (n+k) r then ((q4 k (n+k) (r⁻¹*x)).card:ℝ)*sgn r else 0:=fun v₁=>by
    by_cases h:v₁∈q4 k (n+k) r
    ·simp only [h,true_and,if_true]
     rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    ·simp [h]
   simp_rw [hin,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
   ring
  rw [h2];ring
 simp_rw [h0,← mul_sum]
 rw [sum_comm]
 suffices hzero:∀ p:qJ k (n+k) × qJ k (n+k),
   (∑ r:P (n+k),if p.1∈q4 k (n+k) r∧p.2∈q4 k (n+k) (r⁻¹*x) then sgn r else 0)=0 by
  rw [Finset.sum_eq_zero (fun p _=>hzero p),mul_zero]
 intro ⟨v₁,v₂⟩
 let S:Finset (Fin (n+k)):=(Finset.univ.image v₁.1)∪(Finset.univ.image v₂.1)
 have h3:(Sᶜ:Finset (Fin (n+k))).card≥ 2:=by
  rw [Finset.card_compl,Fintype.card_fin]
  have hle:S.card≤ k+k:=by
   calc S.card≤ (Finset.univ.image v₁.1).card+(Finset.univ.image v₂.1).card:=Finset.card_union_le _ _
    _=k+k:=by
      rw [Finset.card_image_of_injective _ v₁.2,Finset.card_image_of_injective _ v₂.2,
       card_univ,Fintype.card_fin]
  omega
 obtain ⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (by omega:1< (Sᶜ:Finset (Fin (n+k))).card)
 have ha1:∀ j:Fin k,v₁.1 j≠a:=fun j hj =>
  (Finset.mem_compl.mp ha) (Finset.mem_union_left _ (hj ▸ Finset.mem_image_of_mem _ (mem_univ j)))
 have hb1:∀ j:Fin k,v₁.1 j≠b:=fun j hj =>
  (Finset.mem_compl.mp hb) (Finset.mem_union_left _ (hj ▸ Finset.mem_image_of_mem _ (mem_univ j)))
 have ha2:∀ j:Fin k,v₂.1 j≠a:=fun j hj =>
  (Finset.mem_compl.mp ha) (Finset.mem_union_right _ (hj ▸ Finset.mem_image_of_mem _ (mem_univ j)))
 have hb2:∀ j:Fin k,v₂.1 j≠b:=fun j hj =>
  (Finset.mem_compl.mp hb) (Finset.mem_union_right _ (hj ▸ Finset.mem_image_of_mem _ (mem_univ j)))
 let t:P (n+k):=Equiv.swap a b
 have h1:sgn t=-1:=qbw hab
 let sumP:=∑ r:P (n+k),if v₁∈q4 k (n+k) r∧v₂∈q4 k (n+k) (r⁻¹*x) then sgn r else 0
 have h6:sumP=-sumP:=by
  dsimp [sumP]
  conv_lhs=>rw [← Equiv.sum_comp (Equiv.mulRight t)]
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun r _=>?_)
  change (if v₁∈q4 k (n+k) (r*t)∧v₂∈q4 k (n+k) ((r*t)⁻¹*x) then sgn (r*t) else 0)=_
  have h4:v₁∈q4 k (n+k) (r*t)↔v₁∈q4 k (n+k) r:=by
   simp only [q4,mem_filter,mem_univ,true_and]
   refine forall_congr' (fun j=>?_)
   change r (t (v₁.1 j))=v₁.1 (qu j)↔_
   rw [Equiv.swap_apply_of_ne_of_ne (ha1 j) (hb1 j)]
  have h5:v₂∈q4 k (n+k) ((r*t)⁻¹*x)↔v₂∈q4 k (n+k) (r⁻¹*x):=by
   simp only [q4,mem_filter,mem_univ,true_and]
   refine forall_congr' (fun j=>?_)
   have hl:((r*t)⁻¹*x) (v₂.1 j)=v₂.1 (qu j)↔x (v₂.1 j)=(r*t) (v₂.1 (qu j)):=by
    change (r*t)⁻¹ (x (v₂.1 j))=v₂.1 (qu j)↔_
    constructor
    ·intro h;rw [← h,vE]
    ·intro h;rw [h,vQ]
   have hr:(r⁻¹*x) (v₂.1 j)=v₂.1 (qu j)↔x (v₂.1 j)=r (v₂.1 (qu j)):=by
    change r⁻¹ (x (v₂.1 j))=v₂.1 (qu j)↔_
    constructor
    ·intro h;rw [← h,vE]
    ·intro h;rw [h,vQ]
   rw [hl,hr]
   change x (v₂.1 j)=r (t (v₂.1 (qu j)))↔_
   rw [Equiv.swap_apply_of_ne_of_ne (ha2 (qu j)) (hb2 (qu j))]
  simp only [h4,h5,qS,h1];split_ifs <;> ring
 change sumP=0;linarith
lemma qbi {n k:ℕ} (hk:2≤ k) (hn:1≤ n) (a b:Fin (n+k)) :
  qb (qg n k) (zt a b)=(1/((n+k:ℕ):ℝ))•vR (n+k):=by
 have hm2:2≤ n+k:=by omega
 have h9:∀ c:Fin (n+k),
   (∑ π:P (n+k),if π a=c then qg n k π else 0)=1/((n+k:ℕ):ℝ):=by
  have h12:(∑ π:P (n+k),if π a=a then qg n k π else 0)=1/((n+k:ℕ):ℝ):=by
   unfold qg
   have h25:(∑ π:P (n+k),if π a=a then (q4 k (n+k) π).card else 0) =
     (n+k - 1).factorial:=by
    have h16:(∑ π:P (n+k),if π a=a then (q4 k (n+k) π).card else 0) =
      ∑ v:qJ k (n+k),(Finset.univ.filter (fun π:P (n+k)=>π a=a∧v∈q4 k (n+k) π)).card:=by
     have hl:∀ π:P (n+k),(if π a=a then (q4 k (n+k) π).card else 0) =
       ∑ v:qJ k (n+k),if π a=a∧v∈q4 k (n+k) π then 1 else 0:=fun π=>by
      by_cases h:π a=a
      ·simp [h,Finset.sum_boole,filter_mem_eq_inter,univ_inter]
      ·simp [h]
     simp_rw [hl];rw [sum_comm]
     exact sum_congr rfl (fun v _=>by rw [Finset.sum_boole,Nat.cast_id])
    rw [h16]
    let A:=Finset.univ.filter (fun v:qJ k (n+k)=>a∉Finset.univ.image v.1)
    have h28:∀ v:qJ k (n+k),v∉A →
      (Finset.univ.filter (fun π:P (n+k)=>π a=a∧v∈q4 k (n+k) π)).card=0:=by
     intro v hv
     rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
     intro π _ ⟨hpa,hvd⟩
     have h21:a∈Finset.univ.image v.1:=by
      by_contra h18;exact hv (mem_filter.mpr ⟨mem_univ _,h18⟩)
     obtain ⟨r,_,rfl⟩:=mem_image.mp h21
     have h13:=(mem_filter.mp hvd).2 r
     rw [hpa] at h13
     have h19:r=qu r:=v.2 h13
     have h23:=congr_arg Fin.val h19
     dsimp [qu] at h23
     have hr:=r.isLt
     by_cases hlt:r.val+1< k
     ·rw [Nat.mod_eq_of_lt hlt] at h23;omega
     ·have:r.val+1=k:=by omega
      rw [this,Nat.mod_self] at h23;have:=hk;omega
    rw [← sum_subset (Finset.subset_univ A) (fun v _ hv=>h28 v hv)]
    have hin:∀ v∈A,
      (Finset.univ.filter (fun π:P (n+k)=>π a=a∧v∈q4 k (n+k) π)).card =
      (n+k - (k+1)).factorial:=by
     intro v hv
     have h8:a∉Finset.univ.image v.1:=(mem_filter.mp hv).2
     let S:=insert a (Finset.univ.image v.1)
     have h10:S.card=k+1:=by
      rw [Finset.card_insert_of_notMem h8,Finset.card_image_of_injective _ v.2,
       card_univ,Fintype.card_fin]
     let f:Fin (n+k)→ Fin (n+k):=fun x =>
      if hx:∃ r:Fin k,v.1 r=x then v.1 (qu (Classical.choose hx)) else x
     have hfa:f a=a:=by
      have h18:¬ ∃ r:Fin k,v.1 r=a:=by
       rintro ⟨r,hr⟩;exact h8 (hr ▸ Finset.mem_image_of_mem _ (mem_univ r))
      simp only [f,dif_neg h18]
     have hfv:∀ r:Fin k,f (v.1 r)=v.1 (qu r):=fun r=>by
      have hex:∃ r':Fin k,v.1 r'=v.1 r:=⟨r,rfl⟩
      simp only [f,dif_pos hex];rw [v.2 (Classical.choose_spec hex)]
     have h0:Function.Injective (@qu k):=by
      intro x y hxy;have h23:=congr_arg Fin.val hxy;dsimp [qu] at h23
      have hx:=x.isLt;have hy:=y.isLt
      by_cases hx':x.val+1< k <;> by_cases hy':y.val+1< k
      ·rw [Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] at h23;exact Fin.ext (by omega)
      ·have:y.val+1=k:=by omega
       rw [Nat.mod_eq_of_lt hx',this,Nat.mod_self] at h23;omega
      ·have:x.val+1=k:=by omega
       rw [this,Nat.mod_self,Nat.mod_eq_of_lt hy'] at h23;omega
      ·exact Fin.ext (by omega)
     have h5:Set.InjOn f S:=by
      intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_insert.mp hx₁ with rfl | h1 <;> rcases Finset.mem_insert.mp hx₂ with rfl | h2
      ·rfl
      ·obtain ⟨r₂,_,rfl⟩:=mem_image.mp h2
       rw [hfa,hfv] at heq
       exfalso;exact h8 (heq ▸ Finset.mem_image_of_mem _ (mem_univ (qu r₂)))
      ·obtain ⟨r₁,_,rfl⟩:=mem_image.mp h1
       rw [hfv,hfa] at heq
       exfalso;exact h8 (heq.symm ▸ Finset.mem_image_of_mem _ (mem_univ (qu r₁)))
      ·obtain ⟨r₁,_,rfl⟩:=mem_image.mp h1
       obtain ⟨r₂,_,rfl⟩:=mem_image.mp h2
       rw [hfv,hfv] at heq;rw [h0 (v.2 heq)]
     have h17:Finset.univ.filter (fun π:P (n+k)=>π a=a∧v∈q4 k (n+k) π) =
       Finset.univ.filter (fun π:P (n+k)=>∀ x∈S,π x=f x):=by
      ext π;simp only [mem_filter,mem_univ,true_and,q4]
      constructor
      ·rintro ⟨hpa,hvd⟩ x hx
       rcases Finset.mem_insert.mp hx with rfl | h1
       ·rw [hfa];exact hpa
       ·obtain ⟨r,_,rfl⟩:=mem_image.mp h1;rw [hfv];exact hvd r
      ·intro h
       exact ⟨(h a (Finset.mem_insert_self _ _)).trans hfa,
           fun r=>(h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_univ r)))).trans (hfv r)⟩
     rw [h17,zp S f h5,h10]
    rw [sum_congr rfl hin,sum_const,smul_eq_mul]
    have h3:A.card=(n+k - 1).descFactorial k:=by
     have h4:Fintype.card {x:Fin (n+k) // x≠a}=n+k - 1:=by
      rw [Fintype.card_subtype_compl,Fintype.card_fin]
      have h1:Fintype.card {x:Fin (n+k) // x=a}=1:=Fintype.card_unique
      rw [h1]
     let e:{v:qJ k (n+k) // v∈A}≃(Fin k ↪ {x:Fin (n+k) // x≠a}) :=
      {
       toFun:=fun v =>
        ⟨fun r=>⟨v.1.1 r,fun h=>(mem_filter.mp v.2).2 (h ▸ Finset.mem_image_of_mem _ (mem_univ r))⟩,
         fun r₁ r₂ h=>v.1.2 (congr_arg Subtype.val h)⟩
       invFun:=fun g =>
        ⟨⟨fun r=>(g r).1,fun r₁ r₂ h=>g.injective (Subtype.ext h)⟩,
         mem_filter.mpr ⟨mem_univ _,fun h21=>by
          obtain ⟨r,_,hr⟩:=mem_image.mp h21;exact (g r).2 hr⟩⟩
       left_inv:=fun _=>Subtype.ext (by ext r;rfl)
       right_inv:=fun _=>by ext r;rfl }
     rw [← Fintype.card_coe,Fintype.card_congr e,Fintype.card_embedding_eq,h4,Fintype.card_fin]
    rw [h3,show n+k - (k+1)=(n+k - 1) - k by omega]
    exact zB (by omega)
   have h15:(∑ π:P (n+k),if π a=a then ((q4 k (n+k) π).card:ℝ)/((n+k).factorial:ℝ) else 0) =
     ((∑ π:P (n+k),if π a=a then (q4 k (n+k) π).card else 0:ℕ):ℝ)/((n+k).factorial:ℝ):=by
    rw [Nat.cast_sum,sum_div]
    refine sum_congr rfl (fun π _=>by split_ifs <;> simp)
   rw [h15,h25]
   have h11:(n+k).factorial=(n+k)*(n+k - 1).factorial:=by
    have h27:1≤ n+k:=by omega
    conv_lhs=>rw [← Nat.sub_add_cancel h27,Nat.factorial_succ]
    rw [Nat.sub_add_cancel h27]
   rw [h11,Nat.cast_mul]
   have h1:((n+k - 1).factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
   have h2:((n+k:ℕ):ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
   field_simp [h1,h2]
  intro c
  by_cases hca:c=a
  ·subst hca;exact h12
  ·have h22:∀ y:Fin (n+k),y≠a →
     (∑ π:P (n+k),if π a=y then qg n k π else 0) =
      ∑ π:P (n+k),if π a=c then qg n k π else 0:=fun y hy=>by
    let u:P (n+k):=Equiv.swap y c
    have h26:u⁻¹ a=a:=by simp [u,Equiv.swap_apply_of_ne_of_ne hy.symm (Ne.symm hca)]
    let eC:P (n+k)≃P (n+k) :=
     {
      toFun:=fun π=>u*π*u⁻¹
      invFun:=fun π=>u⁻¹*π*u
      left_inv:=fun π=>by group
      right_inv:=fun π=>by group }
    rw [← Equiv.sum_comp eC (fun π=>if π a=y then qg n k π else 0)]
    refine sum_congr rfl (fun π _=>?_)
    change (if (u*π*u⁻¹) a=y then qg n k (u*π*u⁻¹) else 0)=_
    rw [qdq]
    have h24:(u*π*u⁻¹) a=y↔π a=c:=by
     change u (π (u⁻¹ a))=y↔π a=c
     rw [h26]
     constructor
     ·intro h;have:=congr_arg (⇑(u⁻¹:P (n+k))) h;simp [u] at this;exact this
     ·intro h;rw [h];simp [u]
    simp only [h24]
   have h20:(∑ y:Fin (n+k),∑ π:P (n+k),if π a=y then qg n k π else 0)=1:=by
    rw [sum_comm]
    have h1:∀ π:P (n+k),(∑ y:Fin (n+k),if π a=y then qg n k π else 0)=qg n k π :=
     fun π=>by simp
    simp_rw [h1,qek]
   rw [← Finset.add_sum_erase _ _ (mem_univ a),h12] at h20
   have h6:(∑ y∈Finset.univ.erase a,∑ π:P (n+k),if π a=y then qg n k π else 0) =
     (((n+k:ℕ):ℝ) - 1)*∑ π:P (n+k),if π a=c then qg n k π else 0:=by
    have h7:(∑ y∈Finset.univ.erase a,∑ π:P (n+k),if π a=y then qg n k π else 0) =
      ∑ _∈Finset.univ.erase a,∑ π:P (n+k),if π a=c then qg n k π else 0 :=
     sum_congr rfl (fun y hy=>h22 y (Finset.mem_erase.mp hy).1)
    rw [h7,sum_const,Finset.card_erase_of_mem (mem_univ a),
     card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega:1≤ n+k),Nat.cast_one]
   rw [h6] at h20
   have hm0:((n+k:ℕ):ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
   have hm1:((n+k:ℕ):ℝ) - 1≠0:=by
    have:(2:ℝ)≤ ((n+k:ℕ):ℝ):=by exact_mod_cast hm2
    linarith
   have h20':(((n+k:ℕ):ℝ) - 1)*(∑ π:P (n+k),if π a=c then qg n k π else 0) =
     1 - 1/((n+k:ℕ):ℝ):=by linarith
   have h29:1 - 1/((n+k:ℕ):ℝ)=(((n+k:ℕ):ℝ) - 1)*(1/((n+k:ℕ):ℝ)):=by
    field_simp [hm0]
   rw [h29] at h20'
   exact mul_left_cancel₀ hm1 h20'
 ext g
 change (∑ π:P (n+k),qg n k π*(if (g*π) a=b then (1:ℝ) else 0)) =
  (1/((n+k:ℕ):ℝ))*1
 have h1:∀ π:P (n+k),qg n k π*(if (g*π) a=b then (1:ℝ) else 0) =
   if π a=g⁻¹ b then qg n k π else 0:=fun π=>by
  have h24:(g*π) a=b↔π a=g⁻¹ b:=by
   change g (π a)=b↔π a=g⁻¹ b
   constructor
   ·intro h;rw [← h];exact (vQ g _).symm
   ·intro h;rw [h];exact vE g _
  simp only [h24];split_ifs <;> simp
 simp_rw [h1,h9 (g⁻¹ b),mul_one]
lemma qav {n k:ℕ} (hn:3≤ n) (a b:Fin (n+k)) :
  qb (qg n k) (wT a b)=0:=by
 ext g
 change (∑ π:P (n+k),qg n k π*if g (π a)=b then sgn (g*π) else 0)=0
 unfold qg
 have h1:(∑ π:P (n+k),(((q4 k (n+k) π).card:ℝ)/((n+k).factorial:ℝ)) *
   if g (π a)=b then sgn (g*π) else 0) =
   (sgn g/((n+k).factorial:ℝ)) *
    ∑ v:qJ k (n+k),∑ π:P (n+k),
     if g (π a)=b∧v∈q4 k (n+k) π then sgn π else 0:=by
  conv_rhs=>rw [sum_comm,mul_sum]
  refine sum_congr rfl (fun π _=>?_)
  by_cases hga:g (π a)=b
  ·simp only [hga,↓reduceIte,true_and,qS]
   have h2:(∑ v:qJ k (n+k),if v∈q4 k (n+k) π then sgn π else 0) =
     ((q4 k (n+k) π).card:ℝ)*sgn π:=by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
   rw [h2];ring
  ·simp [hga]
 rw [h1]
 suffices hzero:∀ v:qJ k (n+k),
   (∑ π:P (n+k),if g (π a)=b∧v∈q4 k (n+k) π then sgn π else 0)=0 by
  rw [Finset.sum_eq_zero (fun v _=>hzero v),mul_zero]
 intro v
 let S:Finset (Fin (n+k)):=insert a (Finset.univ.image v.1)
 have h3:(Sᶜ:Finset (Fin (n+k))).card≥ 2:=by
  rw [Finset.card_compl,Fintype.card_fin]
  have hle:S.card≤ k+1:=by
   calc S.card≤ (Finset.univ.image v.1).card+1:=Finset.card_insert_le _ _
    _=k+1:=by rw [Finset.card_image_of_injective _ v.2,card_univ,Fintype.card_fin]
  omega
 obtain ⟨c,hc,d,hd,hcd⟩:=Finset.one_lt_card.mp (by omega:1< (Sᶜ:Finset (Fin (n+k))).card)
 have hca:a≠c:=fun h=>(Finset.mem_compl.mp hc) (h ▸ Finset.mem_insert_self _ _)
 have hda:a≠d:=fun h=>(Finset.mem_compl.mp hd) (h ▸ Finset.mem_insert_self _ _)
 have hcv:∀ r:Fin k,v.1 r≠c:=fun r hr =>
  (Finset.mem_compl.mp hc) (Finset.mem_insert_of_mem (hr ▸ Finset.mem_image_of_mem _ (mem_univ r)))
 have hdv:∀ r:Fin k,v.1 r≠d:=fun r hr =>
  (Finset.mem_compl.mp hd) (Finset.mem_insert_of_mem (hr ▸ Finset.mem_image_of_mem _ (mem_univ r)))
 let t:P (n+k):=Equiv.swap c d
 have h0:sgn t=-1:=qbw hcd
 let sumV:=∑ π:P (n+k),if g (π a)=b∧v∈q4 k (n+k) π then sgn π else 0
 have h6:sumV=-sumV:=by
  dsimp [sumV]
  conv_lhs=>rw [← Equiv.sum_comp (Equiv.mulRight t)]
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun π _=>?_)
  change (if g ((π*t) a)=b∧v∈q4 k (n+k) (π*t) then sgn (π*t) else 0)=_
  have h4:g ((π*t) a)=b↔g (π a)=b:=by
   change g (π (t a))=b↔g (π a)=b
   rw [Equiv.swap_apply_of_ne_of_ne hca hda]
  have h5:v∈q4 k (n+k) (π*t)↔v∈q4 k (n+k) π:=by
   simp only [q4,mem_filter,mem_univ,true_and]
   refine forall_congr' (fun r=>?_)
   change π (t (v.1 r))=v.1 (qu r)↔_
   rw [Equiv.swap_apply_of_ne_of_ne (hcv r) (hdv r)]
  by_cases hc':g (π a)=b∧v∈q4 k (n+k) π
  ·have hc1:g ((π*t) a)=b∧v∈q4 k (n+k) (π*t):=⟨h4.mpr hc'.1,h5.mpr hc'.2⟩
   rw [if_pos hc1,if_pos hc',qS,h0];ring
  ·have hc1:¬ (g ((π*t) a)=b∧v∈q4 k (n+k) (π*t)):=fun h=>hc' ⟨h4.mp h.1,h5.mp h.2⟩
   rw [if_neg hc1,if_neg hc'];ring
 change sumV=0;linarith
lemma qem {n k:ℕ} (hn:3≤ n) (a b:Fin (n+k)) :
  qb (qG n k) (zt a b)=0:=by
 ext g
 have h0:=congr_arg (fun v:qP (n+k)=>qh v g) (qav hn a b)
 change (∑ π:P (n+k),((-1:ℝ)^(k - 1)*sgn π*qg n k π)*if (g*π) a=b then (1:ℝ) else 0)=0
 have h1:(∑ π:P (n+k),((-1:ℝ)^(k - 1)*sgn π*qg n k π)*if (g*π) a=b then (1:ℝ) else 0) =
   ((-1:ℝ)^(k - 1)*sgn g)*∑ π:P (n+k),qg n k π*if (g*π) a=b then sgn (g*π) else 0:=by
  rw [mul_sum]
  refine sum_congr rfl (fun π _=>?_)
  split_ifs
  ·rw [qS]
   calc (-1:ℝ)^(k - 1)*sgn π*qg n k π*1
     = (-1:ℝ)^(k - 1)*(sgn g)^2*sgn π*qg n k π:=by rw [vC];ring
    _=(-1:ℝ)^(k - 1)*sgn g*(qg n k π*(sgn g*sgn π)):=by ring
  ·ring
 rw [h1]
 change ((-1:ℝ)^(k - 1)*sgn g)*qh (qb (qg n k) (wT a b)) g=0
 rw [h0];simp [qh]
lemma qdw {n k:ℕ} (hk:2≤ k) (hn:1≤ n) (a b:Fin (n+k)) :
  qb (qG n k) (wT a b)=(((-1:ℝ)^(k - 1))/((n+k:ℕ):ℝ))•vS (n+k):=by
 ext g
 have h1:=congr_arg (fun v:qP (n+k)=>qh v g) (qbi hk hn a b)
 change (∑ π:P (n+k),((-1:ℝ)^(k - 1)*sgn π*qg n k π)*if (g*π) a=b then sgn (g*π) else 0) =
  ((-1:ℝ)^(k - 1)/((n+k:ℕ):ℝ))*sgn g
 have h0:(∑ π:P (n+k),((-1:ℝ)^(k - 1)*sgn π*qg n k π)*if (g*π) a=b then sgn (g*π) else 0) =
   ((-1:ℝ)^(k - 1)*sgn g)*∑ π:P (n+k),qg n k π*if (g*π) a=b then (1:ℝ) else 0:=by
  rw [mul_sum]
  refine sum_congr rfl (fun π _=>?_)
  split_ifs
  ·rw [qS]
   calc (-1:ℝ)^(k - 1)*sgn π*qg n k π*(sgn g*sgn π)
     = (-1:ℝ)^(k - 1)*sgn g*(sgn π)^2*qg n k π:=by ring
    _=(-1:ℝ)^(k - 1)*sgn g*(qg n k π*1):=by rw [vC];ring
  ·ring
 rw [h0]
 change ((-1:ℝ)^(k - 1)*sgn g)*qh (qb (qg n k) (zt a b)) g=_
 rw [h1]
 simp only [vR,qh,toH,PiLp.smul_apply,WithLp.equiv_apply,WithLp.equiv_symm_apply,smul_eq_mul]
 ring
theorem qia
  (h45:∀ (m:ℕ),5≤ m →
   ∀ (E:Submodule ℂ (Equiv.Perm (Fin m)→ ℂ)),
    E≠⊥ →
    (∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (g⁻¹*x))∈E) →
    (∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (x*g))∈E) →
    (∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then f g else 0)=0) →
    (∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then sgnC g*f g else 0)=0) →
    (dimBound m)^2≤ Module.finrank ℂ E)
  {n k:ℕ} (hk:2≤ k) (hn:k+2≤ n) (s:ℝ) (hs:s^2=1)
  (f:P (n+k)→ ℝ) (hf:wr f) :
  |q2 f (opR (qg n k) f)+s*q2 f (opR (qG n k) f)| ≤
   (Real.sqrt (k:ℝ)/(dimBound (n+k):ℝ))*q5 f:=by
 let m:=n+k
 let M:ℝ:=Real.sqrt (k:ℝ)/(dimBound m:ℝ)
 have hM:0≤ M:=div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
 have h10:(0:ℝ)< (dimBound m:ℝ) :=
  Nat.cast_pos.mpr (qeh (by omega))
 have h57:((dimBound m:ℝ)^2)*M^2=(k:ℝ):=by
  dsimp [M]
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg k)]
  have hne:(dimBound m:ℝ)≠0:=h10.ne'
  field_simp [hne]
 have h3:(m.factorial:ℝ)*(∑ π:P m,(qg n k π)^2)=(k:ℝ)+1:=by
  unfold qg
  have h1:(∑ π:P m,(((q4 k m π).card:ℝ)/(m.factorial:ℝ))^2) =
    ((∑ π:P m,(q4 k m π).card^2:ℕ):ℝ)/(m.factorial:ℝ)^2:=by
   rw [Nat.cast_sum,sum_div]
   refine sum_congr rfl (fun π _=>by rw [div_pow,Nat.cast_pow])
  rw [h1,qfy hk (by omega),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hne:(m.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hne]
 have h6:∀ v:qP m,v∈vg m→ |inner ℝ v (qb (qg n k) v)|≤ M*inner ℝ v v:=by
  refine wq h45 (by omega) qau qdq 1 (by omega) hM ?_
  rw [show 2*1=2 from rfl,qah qau,qek,qel (by omega),
   h3,h57];norm_num
 have h5:∀ v:qP m,v∈vg m→ |inner ℝ v (qb (qG n k) v)|≤ M*inner ℝ v v:=by
  refine wq h45 (by omega) qbs qjc 1 (by omega) hM ?_
  rw [show 2*1=2 from rfl,qah qbs,qjk (by omega),qhp]
  have h38:(∑ π:P m,(qG n k π)^2)=∑ π:P m,(qg n k π)^2:=by
   refine sum_congr rfl (fun π _=>?_)
   unfold qG
   rw [mul_pow,mul_pow,vC,mul_one,← pow_mul,mul_comm (k - 1) 2,pow_mul]
   norm_num
  have h41:((-1:ℝ)^(k - 1))^2=1:=by
   rw [← pow_mul,mul_comm (k - 1) 2,pow_mul];norm_num
  rw [h38,h3,h41,h57];norm_num
 let wA:P m→ ℝ:=fun π=>qg n k π+s*qG n k π
 have h22:∀ π:P m,wA π⁻¹=wA π:=fun π=>by
  dsimp [wA];rw [qau,qbs]
 have h15:qb wA=qb (qg n k)+s•qb (qG n k):=by
  apply LinearMap.ext;intro v;ext g
  change (∑ π:P m,(qg n k π+s*qG n k π)*qh v (g*π)) =
   (∑ π:P m,qg n k π*qh v (g*π))+s*∑ π:P m,qG n k π*qh v (g*π)
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun π _=>by ring)
 have h13:qb (qg n k) ∘ₗ qb (qG n k)=0:=by
  rw [qfh,qbz hn]
  apply LinearMap.ext;intro v;ext g;simp [qb,toH,opR]
 have h9:qb (qG n k) ∘ₗ qb (qg n k)=0:=by
  apply LinearMap.ext;intro v
  have h0:∀ u:qP m,inner ℝ u (qb (qG n k) (qb (qg n k) v))=0:=fun u=>by
   rw [← vr qbs,← vr qau]
   have h1:qb (qg n k) (qb (qG n k) u)=0 :=
    congr_arg (fun L:Module.End ℝ (qP m)=>L u) h13
   rw [h1,inner_zero_left]
  have h50:=h0 (qb (qG n k) (qb (qg n k) v))
  exact inner_self_eq_zero.mp h50
 have h18:∀ v:qP m,v∈vg m→ |inner ℝ v (qb wA v)|≤ M*inner ℝ v v:=by
  let TA:Module.End ℝ (vg m):=(qb wA).restrict (fun x hx=>vZ wA hx)
  have h23:TA.IsSymmetric:=fun x y=>vr h22 x.1 y.1
  let d:=Module.finrank ℝ (vg m)
  let b:OrthonormalBasis (Fin d) ℝ (vg m):=h23.eigenvectorBasis rfl
  let ev:Fin d→ ℝ:=h23.eigenvalues rfl
  have h47:∀ i:Fin d,TA (b i)=ev i•b i:=fun i=>h23.apply_eigenvectorBasis rfl i
  have h14:∀ i j:Fin d,inner ℝ (b i) (b j)=if i=j then 1 else 0 :=
   orthonormal_iff_ite.mp b.orthonormal
  have h34:∀ i:Fin d,|ev i|≤ M:=by
   intro i
   by_cases h0:ev i=0
   ·rw [h0,abs_zero];exact hM
   ·let v:qP m:=(b i:qP m)
    have h37:v∈vg m:=(b i).2
    have h40:v≠0:=by
     intro h52
     have h1:b i=0:=Subtype.ext h52
     have h54:=b.orthonormal.1 i
     rw [h1,norm_zero] at h54;exact zero_ne_one h54
    have h27:qb (qg n k) v+s•qb (qG n k) v=ev i•v:=by
     have h1:qb wA v=ev i•v:=congr_arg Subtype.val (h47 i)
     rwa [h15,LinearMap.add_apply,LinearMap.smul_apply] at h1
    let up:=qb (qg n k) v
    let um:=qb (qG n k) v
    have h7:up≠0∨um≠0:=by
     by_contra hboth;push Not at hboth
     dsimp [up,um] at hboth
     have h52:ev i•v=0:=by rw [← h27,hboth.1,hboth.2,smul_zero,add_zero]
     rcases smul_eq_zero.mp h52 with he0 | hv0
     ·exact h0 he0
     ·exact h40 hv0
    rcases h7 with hup_ne | hum_ne
    ·have h17:qb (qg n k) up=ev i•up:=by
      have h1:=congr_arg (qb (qg n k)) h27
      rw [map_add,map_smul,map_smul] at h1
      have h46:qb (qg n k) (qb (qG n k) v)=0 :=
       congr_arg (fun L:Module.End ℝ (qP m)=>L v) h13
      rw [h46,smul_zero,add_zero] at h1;exact h1
     have hbd:=h6 up (vZ _ h37)
     rw [h17,inner_smul_right,abs_mul,abs_of_nonneg real_inner_self_nonneg] at hbd
     have h61:0< inner ℝ up up:=real_inner_self_pos.mpr hup_ne
     exact le_of_mul_le_mul_right hbd h61
    ·have h16:qb (qG n k) um=(s*ev i)•um:=by
      have h1:=congr_arg (qb (qG n k)) h27
      rw [map_add,map_smul,map_smul] at h1
      have h46:qb (qG n k) (qb (qg n k) v)=0 :=
       congr_arg (fun L:Module.End ℝ (qP m)=>L v) h9
      rw [h46,zero_add] at h1
      have h2:=congr_arg (fun u:qP m=>s•u) h1
      rw [smul_smul,← sq,hs,one_smul,smul_smul] at h2
      exact h2
     have hbd:=h5 um (vZ _ h37)
     rw [h16,inner_smul_right,abs_mul,abs_mul,abs_of_nonneg real_inner_self_nonneg] at hbd
     have h33:|s|=1:=by
      have:|s|^2=1:=by rw [sq_abs,hs]
      nlinarith [abs_nonneg s]
     rw [h33,one_mul] at hbd
     have h61:0< inner ℝ um um:=real_inner_self_pos.mpr hum_ne
     exact le_of_mul_le_mul_right hbd h61
  intro v hv
  let x:vg m:=⟨v,hv⟩
  have h44:x=∑ i:Fin d,(b.repr x i)•b i:=(b.sum_repr x).symm
  have h39:TA x=∑ i:Fin d,(ev i*b.repr x i)•b i:=by
   conv_lhs=>rw [h44]
   rw [map_sum]
   refine sum_congr rfl (fun i _=>by rw [map_smul,h47 i,smul_smul,mul_comm])
  have h8:inner ℝ v (qb wA v)=∑ i:Fin d,ev i*(b.repr x i)^2:=by
   change inner ℝ x (TA x)=_
   rw [h39]
   conv_lhs=>arg 2;rw [h44]
   rw [sum_inner]
   refine sum_congr rfl (fun i _=>?_)
   rw [inner_sum]
   simp_rw [zd,wz,h14]
   rw [sum_eq_single i]
   ·rw [if_pos rfl];ring
   ·intro j _ hji;rw [if_neg (Ne.symm hji)];ring
   ·intro h;exact (h (mem_univ _)).elim
  have h11:inner ℝ v v=∑ i:Fin d,(b.repr x i)^2:=by
   change inner ℝ x x=_
   conv_lhs=>rw [h44]
   rw [sum_inner]
   refine sum_congr rfl (fun i _=>?_)
   rw [inner_sum]
   simp_rw [zd,wz,h14]
   rw [sum_eq_single i]
   ·rw [if_pos rfl,mul_one,sq]
   ·intro j _ hji;rw [if_neg (Ne.symm hji)];ring
   ·intro h;exact (h (mem_univ _)).elim
  rw [h8,h11,mul_sum]
  calc |∑ i:Fin d,ev i*(b.repr x i)^2|
    ≤ ∑ i:Fin d,|ev i*(b.repr x i)^2|:=Finset.abs_sum_le_sum_abs _ _
   _≤ ∑ i:Fin d,M*(b.repr x i)^2:=by
     refine sum_le_sum (fun i _=>?_)
     rw [abs_mul,abs_of_nonneg (sq_nonneg (b.repr x i))]
     exact mul_le_mul_of_nonneg_right (h34 i) (sq_nonneg _)
 let x:qP m:=toH f
 have h20:x∈qkl m:=hf
 have hC:IsCompl (vg m) (qcn m ⊔ qbc m):=by
  rw [qH]
  exact (qcn m ⊔ qbc m).isCompl_orthogonal.symm
 have h58:x∈vg m ⊔ (qcn m ⊔ qbc m):=by rw [hC.sup_eq_top];trivial
 obtain ⟨xd,hxd,xu,hxu,h44⟩:=Submodule.mem_sup.mp h58
 obtain ⟨xp,hxp,xm,hxm,rfl⟩:=Submodule.mem_sup.mp hxu
 have h43:∃ c:ℝ,qb wA xp=c•vR m:=by
  refine Submodule.span_induction ?_ ⟨0,by simp⟩
   (fun u v _ _ ⟨c1,h1⟩ ⟨c2,h2⟩=>⟨c1+c2,by rw [map_add,h1,h2,add_smul]⟩)
   (fun r u _ ⟨c,hc⟩=>⟨r*c,by rw [map_smul,hc,smul_smul]⟩)
   hxp
  rintro _ ⟨⟨a,b⟩,rfl⟩
  refine ⟨1/((m:ℕ):ℝ),?_⟩
  rw [h15,LinearMap.add_apply,LinearMap.smul_apply,qbi hk (by omega) a b,
   qem (by omega) a b,smul_zero,add_zero]
 have h49:∃ c:ℝ,qb wA xm=c•vS m:=by
  refine Submodule.span_induction ?_ ⟨0,by simp⟩
   (fun u v _ _ ⟨c1,h1⟩ ⟨c2,h2⟩=>⟨c1+c2,by rw [map_add,h1,h2,add_smul]⟩)
   (fun r u _ ⟨c,hc⟩=>⟨r*c,by rw [map_smul,hc,smul_smul]⟩)
   hxm
  rintro _ ⟨⟨a,b⟩,rfl⟩
  refine ⟨s*(((-1:ℝ)^(k - 1))/((m:ℕ):ℝ)),?_⟩
  rw [h15,LinearMap.add_apply,LinearMap.smul_apply,qav (by omega) a b,
   qdw hk (by omega) a b,zero_add,smul_smul]
 obtain ⟨cp,hcp⟩:=h43
 obtain ⟨cm,hcm⟩:=h49
 have h55:inner ℝ xd xp=0:=by
  rw [qH,Submodule.mem_orthogonal] at hxd
  rw [real_inner_comm];exact hxd xp (Submodule.mem_sup_left hxp)
 have h56:inner ℝ xd xm=0:=by
  rw [qH,Submodule.mem_orthogonal] at hxd
  rw [real_inner_comm];exact hxd xm (Submodule.mem_sup_right hxm)
 have h59:inner ℝ xp xm=0:=vM (by omega) xp hxp xm hxm
 have h25:inner ℝ xp (vR m)=0:=by
  have h42:inner ℝ x (vR m)=0:=by
   rw [qL];unfold q2
   change (∑ g:P m,qh x g*1)=0
   simp_rw [mul_one];exact h20.1
  have h31:inner ℝ xd (vR m)=0:=by
   rw [qH,Submodule.mem_orthogonal] at hxd
   rw [real_inner_comm];exact hxd (vR m) (Submodule.mem_sup_left (qai (by omega)))
  have h35:inner ℝ xm (vR m)=0:=by
   rw [real_inner_comm];exact vM (by omega) (vR m) (qai (by omega)) xm hxm
  rw [← h44,inner_add_left,inner_add_left,h31,h35] at h42;linarith
 have h19:inner ℝ xm (vS m)=0:=by
  have h48:inner ℝ x (vS m)=0:=by
   rw [qL];unfold q2
   change (∑ g:P m,qh x g*sgn g)=0
   have:∀ g:P m,qh x g*sgn g=sgn g*qh x g:=fun _=>mul_comm _ _
   simp_rw [this];exact h20.2
  have h26:inner ℝ xd (vS m)=0:=by
   rw [qH,Submodule.mem_orthogonal] at hxd
   rw [real_inner_comm];exact hxd (vS m) (Submodule.mem_sup_right (wU (by omega)))
  have h29:inner ℝ xp (vS m)=0 :=
   vM (by omega) xp hxp (vS m) (wU (by omega))
  rw [← h44,inner_add_left,inner_add_left,h26,h29] at h48;linarith
 have h51:inner ℝ (qb wA xd) xp=0:=by
  have h60:=vZ wA hxd
  rw [qH,Submodule.mem_orthogonal] at h60
  rw [real_inner_comm];exact h60 xp (Submodule.mem_sup_left hxp)
 have h53:inner ℝ (qb wA xd) xm=0:=by
  have h60:=vZ wA hxd
  rw [qH,Submodule.mem_orthogonal] at h60
  rw [real_inner_comm];exact h60 xm (Submodule.mem_sup_right hxm)
 have h28:inner ℝ xd (qb wA xp)=0:=by rw [← vr h22];exact h51
 have h36:inner ℝ xd (qb wA xm)=0:=by rw [← vr h22];exact h53
 have h32:inner ℝ xp (qb wA xm)=0:=by
  rw [hcm,inner_smul_right,vM (by omega) xp hxp (vS m) (wU (by omega)),mul_zero]
 have h30:inner ℝ xm (qb wA xp)=0:=by
  rw [← vr h22,real_inner_comm];exact h32
 have h4:inner ℝ x x=inner ℝ xd xd+inner ℝ xp xp+inner ℝ xm xm:=by
  rw [← h44]
  simp only [inner_add_left,inner_add_right]
  rw [real_inner_comm xd xp,real_inner_comm xd xm,real_inner_comm xp xm,h55,h56,h59];ring
 have h12:inner ℝ x (qb wA x)=inner ℝ xd (qb wA xd):=by
  rw [← h44,map_add,map_add]
  simp only [inner_add_left,inner_add_right]
  rw [real_inner_comm (qb wA xd) xp,real_inner_comm (qb wA xd) xm,
   h28,h36,h51,h53,h32,h30,
   hcp,hcm,inner_smul_right,inner_smul_right,h25,h19];ring
 have h24:q2 f (opR (qg n k) f)+s*q2 f (opR (qG n k) f) =
   inner ℝ x (qb wA x):=by
  rw [h15,LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,inner_smul_right,
   qL,qL];rfl
 have h21:q5 f=inner ℝ x x:=by rw [qei];rfl
 rw [h24,h21,h12,h4]
 calc |inner ℝ xd (qb wA xd)|
   ≤ M*inner ℝ xd xd:=h18 xd hxd
  _≤ M*(inner ℝ xd xd+inner ℝ xp xp+inner ℝ xm xm):=by
    have h1:0≤ inner ℝ xp xp:=real_inner_self_nonneg
    have h2:0≤ inner ℝ xm xm:=real_inner_self_nonneg
    nlinarith
end SpectralTraceBounds
end Mod5
namespace Mod6Tr4
open Finset (sum_congr mem_filter mem_univ sum_comm mul_sum sum_mul sum_add_distrib sum_sub_distrib card_pos sum_const sum_ite sum_filter sum_bij card_bij sum_le_sum mem_image mem_inter univ_inter filter_mem_eq_inter card_univ sum_neg_distrib sum_div sum_eq_single sum_subset sum_singleton mem_singleton card_filter)
open H1Proof
open scoped BigOperators
open Classical
def zO (m:ℕ) (ct:Multiset ℕ):ℕ :=
 (m - ct.sum).factorial*ct.prod*∏ c∈ct.toFinset,(ct.count c).factorial
lemma wl {m:ℕ} (σ:P m) :
  (q3 σ).card*zO m σ.cycleType=m.factorial:=by
 have h:=Equiv.Perm.card_of_cycleType_mul_eq (α:=Fin m) σ.cycleType
 have h0:σ.cycleType.sum≤ Fintype.card (Fin m):=by
  rw [Equiv.Perm.sum_cycleType];exact Finset.card_le_univ σ.support
 have hge:∀ a∈σ.cycleType,2≤ a:=fun a ha=>Equiv.Perm.two_le_of_mem_cycleType ha
 rw [if_pos ⟨h0,hge⟩,Fintype.card_fin] at h
 simpa [q3,zO] using h
lemma qgl {m:ℕ} (g₀:P m) :
  (m.factorial:ℝ)*∑ x:P m,(∑ r:P m,q1 g₀ r*q1 g₀ (r⁻¹*x))^2 =
   (1/((q3 g₀).card:ℝ)^2) *
    ∑ ct∈(Finset.univ.image (fun x:P m=>x.cycleType)),
     ((Finset.univ.filter (fun r:P m=>r∈q3 g₀∧(g₀*r).cycleType=ct)).card:ℝ)^2 *
      (zO m ct:ℝ):=by
 have h7:(0:ℝ)< ((q3 g₀).card:ℝ):=by
  have h13:g₀∈q3 g₀:=mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨g₀,h13⟩)
 let f:P m→ ℕ:=fun x =>
  (Finset.univ.filter (fun r:P m=>r∈q3 g₀∧r⁻¹*x∈q3 g₀)).card
 have huu:∀ x:P m,(∑ r:P m,q1 g₀ r*q1 g₀ (r⁻¹*x)) =
   (f x:ℝ)/((q3 g₀).card:ℝ)^2:=by
  intro x
  have h11:∀ r:P m,q1 g₀ r*q1 g₀ (r⁻¹*x) =
    if r∈q3 g₀∧r⁻¹*x∈q3 g₀ then 1/((q3 g₀).card:ℝ)^2 else 0:=by
   intro r;unfold q1
   by_cases h1:r∈q3 g₀ <;> by_cases h2:r⁻¹*x∈q3 g₀
   ·simp only [h1,h2,↓reduceIte,and_self];ring
   ·simp [h1,h2]
   ·simp [h1,h2]
   ·simp [h1,h2]
  simp only [h11,sum_ite,sum_const,nsmul_eq_mul]
  dsimp [f];ring
 have h0:∀ c x:P m,f (c*x*c⁻¹)=f x:=by
  intro c x
  dsimp [f]
  refine card_bij (fun r _=>c⁻¹*r*c) ?_ ?_ ?_
  ·intro r hr
   rw [mem_filter] at hr ⊢
   refine ⟨mem_univ _,?_,?_⟩
   ·rw [q3,mem_filter]
    refine ⟨mem_univ _,?_⟩
    rw [show c⁻¹*r*c=c⁻¹*r*(c⁻¹)⁻¹ by simp]
    have hc:IsConj r (c⁻¹*r*(c⁻¹)⁻¹):=isConj_iff.mpr ⟨c⁻¹,rfl⟩
    rw [← Equiv.Perm.isConj_iff_cycleType_eq.mp hc];exact (mem_filter.mp hr.2.1).2
   ·rw [q3,mem_filter]
    refine ⟨mem_univ _,?_⟩
    have h14:(c⁻¹*r*c)⁻¹*x=c⁻¹*(r⁻¹*(c*x*c⁻¹))*(c⁻¹)⁻¹:=by group
    rw [h14]
    have hc:IsConj (r⁻¹*(c*x*c⁻¹)) (c⁻¹*(r⁻¹*(c*x*c⁻¹))*(c⁻¹)⁻¹) :=
     isConj_iff.mpr ⟨c⁻¹,rfl⟩
    rw [← Equiv.Perm.isConj_iff_cycleType_eq.mp hc];exact (mem_filter.mp hr.2.2).2
  ·intro r₁ _ r₂ _ h;exact mul_left_cancel (mul_right_cancel h)
  ·intro r hr
   rw [mem_filter] at hr
   refine ⟨c*r*c⁻¹,?_,by group⟩
   rw [mem_filter]
   refine ⟨mem_univ _,?_,?_⟩
   ·rw [q3,mem_filter]
    refine ⟨mem_univ _,?_⟩
    have hc:IsConj r (c*r*c⁻¹):=isConj_iff.mpr ⟨c,rfl⟩
    rw [← Equiv.Perm.isConj_iff_cycleType_eq.mp hc];exact (mem_filter.mp hr.2.1).2
   ·rw [q3,mem_filter]
    refine ⟨mem_univ _,?_⟩
    have h14:(c*r*c⁻¹)⁻¹*(c*x*c⁻¹)=c*(r⁻¹*x)*c⁻¹:=by group
    rw [h14]
    have hc:IsConj (r⁻¹*x) (c*(r⁻¹*x)*c⁻¹):=isConj_iff.mpr ⟨c,rfl⟩
    rw [← Equiv.Perm.isConj_iff_cycleType_eq.mp hc];exact (mem_filter.mp hr.2.2).2
 have h3:∀ ct∈Finset.univ.image (fun x:P m=>x.cycleType),
   ∀ x₀:P m,x₀.cycleType=ct →
   ((Finset.univ.filter (fun x:P m=>x.cycleType=ct)).card:ℕ)*f x₀ =
    (q3 g₀).card *
     (Finset.univ.filter (fun r:P m=>r∈q3 g₀∧(g₀*r).cycleType=ct)).card:=by
  intro ct _ x₀ hx₀
  let K:=Finset.univ.filter (fun x:P m=>x.cycleType=ct)
  have h5:∀ x∈K,f x=f x₀:=fun x hx=>by
   have h10:=Equiv.Perm.isConj_iff_cycleType_eq.mpr
    ((mem_filter.mp hx).2.trans hx₀.symm).symm
   rw [isConj_iff] at h10;obtain ⟨c,rfl⟩:=h10
   exact h0 c x₀
  have h12:K.card*f x₀=∑ x∈K,f x:=by
   rw [sum_congr rfl h5,sum_const,smul_eq_mul]
  rw [h12]
  have h4:(∑ x∈K,f x) =
    ∑ r₁∈q3 g₀,(Finset.univ.filter (fun r₂:P m=>r₂∈q3 g₀∧(r₁*r₂).cycleType=ct)).card:=by
   have h1:(∑ x∈K,f x) =
     ∑ x∈K,∑ r₁∈q3 g₀,if r₁⁻¹*x∈q3 g₀ then 1 else 0:=by
    refine sum_congr rfl (fun x _=>?_)
    dsimp [f]
    rw [card_filter]
    rw [← sum_subset (Finset.subset_univ (q3 g₀))]
    ·refine sum_congr rfl (fun r hr=>by simp [hr])
    ·intro r _ hr;simp [hr]
   rw [h1,sum_comm]
   refine sum_congr rfl (fun r₁ _=>?_)
   rw [card_filter]
   have hl:(∑ x∈K,if r₁⁻¹*x∈q3 g₀ then 1 else 0) =
     ∑ x:P m,if x∈K then (if r₁⁻¹*x∈q3 g₀ then 1 else 0) else 0:=by
    rw [← sum_subset (Finset.subset_univ K)]
    ·refine sum_congr rfl (fun x hx=>by simp [hx])
    ·intro x _ hx;simp [hx]
   rw [hl,← Equiv.sum_comp (Equiv.mulLeft r₁)]
   refine sum_congr rfl (fun r₂ _=>?_)
   simp only [Equiv.coe_mulLeft,inv_mul_cancel_left,K,mem_filter,mem_univ,true_and]
   by_cases h1':(r₁*r₂).cycleType=ct <;> by_cases h2':r₂∈q3 g₀ <;> simp [h1',h2']
  rw [h4]
  have h6:∀ r₁∈q3 g₀,
    (Finset.univ.filter (fun r₂:P m=>r₂∈q3 g₀∧(r₁*r₂).cycleType=ct)).card =
    (Finset.univ.filter (fun r:P m=>r∈q3 g₀∧(g₀*r).cycleType=ct)).card:=by
   intro r₁ hr₁
   have h10:=Equiv.Perm.isConj_iff_cycleType_eq.mpr (mem_filter.mp hr₁).2.symm
   rw [isConj_iff] at h10;obtain ⟨c,rfl⟩:=h10
   refine card_bij (fun r₂ _=>c⁻¹*r₂*c) ?_ ?_ ?_
   ·intro r₂ hr₂
    rw [mem_filter] at hr₂ ⊢
    refine ⟨mem_univ _,?_,?_⟩
    ·rw [q3,mem_filter]
     refine ⟨mem_univ _,?_⟩
     have hc:IsConj r₂ (c⁻¹*r₂*(c⁻¹)⁻¹):=isConj_iff.mpr ⟨c⁻¹,rfl⟩
     rw [show c⁻¹*r₂*c=c⁻¹*r₂*(c⁻¹)⁻¹ by simp,← Equiv.Perm.isConj_iff_cycleType_eq.mp hc]
     exact (mem_filter.mp hr₂.2.1).2
    ·have h14:g₀*(c⁻¹*r₂*c)=c⁻¹*((c*g₀*c⁻¹)*r₂)*(c⁻¹)⁻¹:=by group
     rw [h14]
     have hc:IsConj ((c*g₀*c⁻¹)*r₂) (c⁻¹*((c*g₀*c⁻¹)*r₂)*(c⁻¹)⁻¹) :=
      isConj_iff.mpr ⟨c⁻¹,rfl⟩
     rw [← Equiv.Perm.isConj_iff_cycleType_eq.mp hc];exact hr₂.2.2
   ·intro a _ b _ h;exact mul_left_cancel (mul_right_cancel h)
   ·intro r hr
    rw [mem_filter] at hr
    refine ⟨c*r*c⁻¹,?_,by group⟩
    rw [mem_filter];refine ⟨mem_univ _,?_,?_⟩
    ·rw [q3,mem_filter];refine ⟨mem_univ _,?_⟩
     have hc:IsConj r (c*r*c⁻¹):=isConj_iff.mpr ⟨c,rfl⟩
     rw [← Equiv.Perm.isConj_iff_cycleType_eq.mp hc];exact (mem_filter.mp hr.2.1).2
    ·have h14:c*g₀*c⁻¹*(c*r*c⁻¹)=c*(g₀*r)*c⁻¹:=by group
     rw [h14]
     have hc:IsConj (g₀*r) (c*(g₀*r)*c⁻¹):=isConj_iff.mpr ⟨c,rfl⟩
     rw [← Equiv.Perm.isConj_iff_cycleType_eq.mp hc];exact hr.2.2
  rw [sum_congr rfl h6,sum_const,smul_eq_mul]
 simp_rw [huu]
 rw [← Finset.sum_fiberwise_of_maps_to (t:=Finset.univ.image (fun x:P m=>x.cycleType))
  (g:=fun x:P m=>x.cycleType) (fun x _=>Finset.mem_image_of_mem _ (mem_univ x))]
 rw [mul_sum,mul_sum]
 refine sum_congr rfl (fun ct hct=>?_)
 obtain ⟨x₀,_,hx₀⟩:=mem_image.mp hct
 let K:=Finset.univ.filter (fun x:P m=>x.cycleType=ct)
 have h5:∀ x∈K,((f x:ℝ)/((q3 g₀).card:ℝ)^2)^2 =
   ((f x₀:ℝ)/((q3 g₀).card:ℝ)^2)^2:=fun x hx=>by
  have h10:=Equiv.Perm.isConj_iff_cycleType_eq.mpr
   ((mem_filter.mp hx).2.trans hx₀.symm).symm
  rw [isConj_iff] at h10;obtain ⟨c,rfl⟩:=h10
  rw [h0 c x₀]
 have h8:(∑ x∈K,((f x:ℝ)/((q3 g₀).card:ℝ)^2)^2) =
   (K.card:ℝ)*((f x₀:ℝ)/((q3 g₀).card:ℝ)^2)^2:=by
  rw [sum_congr rfl h5,sum_const,nsmul_eq_mul]
 change (m.factorial:ℝ)*∑ x∈K,((f x:ℝ)/((q3 g₀).card:ℝ)^2)^2=_
 rw [h8]
 have h9:(0:ℝ)< (K.card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x₀,mem_filter.mpr ⟨mem_univ _,hx₀⟩⟩)
 have hKz:(K.card:ℝ)*(zO m ct:ℝ)=(m.factorial:ℝ):=by
  have h1:=wl x₀
  rw [hx₀] at h1
  have h2:(q3 x₀).card=K.card:=by
   congr 1;ext x;simp [q3,K,hx₀]
  rw [h2] at h1
  exact_mod_cast h1
 have h15:(K.card:ℝ)*(f x₀:ℝ)=((q3 g₀).card:ℝ) *
   ((Finset.univ.filter (fun r:P m=>r∈q3 g₀∧(g₀*r).cycleType=ct)).card:ℝ):=by
  exact_mod_cast h3 ct hct x₀ hx₀
 have h16:((q3 g₀).card:ℝ)≠0:=h7.ne'
 have h17:(K.card:ℝ)≠0:=h9.ne'
 rw [← hKz]
 have hfx:(f x₀:ℝ)=((q3 g₀).card:ℝ) *
   ((Finset.univ.filter (fun r:P m=>r∈q3 g₀∧(g₀*r).cycleType=ct)).card:ℝ) /
   (K.card:ℝ):=by
  rw [eq_div_iff h17,mul_comm];exact h15
 rw [hfx]
 field_simp [h16,h17]
def qA {m:ℕ} (g:P m):Finset (P m) :=
 Finset.univ.filter (fun h:P m=>h*g=g*h)
def qQ {m:ℕ} (g₀ r:P m):Finset (P m) :=
 (qA g₀).image (fun h:P m=>h*r*h⁻¹)
lemma qbj {m:ℕ} (g₀ r:P m) :
  (qQ g₀ r).card*(qA g₀∩qA r).card=(qA g₀).card:=by
 have h3:=Finset.card_eq_sum_card_fiberwise
  (s:=qA g₀) (t:=qQ g₀ r) (f:=fun h=>h*r*h⁻¹)
  (fun h hh=>Finset.mem_image_of_mem _ hh)
 rw [h3]
 have h1:∀ x∈qQ g₀ r,
   ((qA g₀).filter (fun h=>h*r*h⁻¹=x)).card=(qA g₀∩qA r).card:=by
  intro x hx
  obtain ⟨h₀,hh₀,rfl⟩:=mem_image.mp hx
  have hh₀_comm:h₀*g₀=g₀*h₀:=(mem_filter.mp hh₀).2
  refine card_bij (fun h _=>h₀⁻¹*h) ?_ ?_ ?_
  ·intro h hh
   rw [mem_filter] at hh
   have h0:h*g₀=g₀*h:=(mem_filter.mp hh.1).2
   rw [mem_inter,qA,qA,mem_filter,mem_filter]
   refine ⟨⟨mem_univ _,?_⟩,⟨mem_univ _,?_⟩⟩
   ·calc h₀⁻¹*h*g₀=h₀⁻¹*(h*g₀):=by group
     _=h₀⁻¹*(g₀*h):=by rw [h0]
     _=(h₀⁻¹*g₀)*h:=by group
     _=(g₀*h₀⁻¹)*h:=by
      have:h₀⁻¹*g₀=g₀*h₀⁻¹:=by
       calc h₀⁻¹*g₀=h₀⁻¹*(g₀*h₀)*h₀⁻¹:=by group
        _=h₀⁻¹*(h₀*g₀)*h₀⁻¹:=by rw [hh₀_comm]
        _=g₀*h₀⁻¹:=by group
      rw [this]
     _=g₀*(h₀⁻¹*h):=by group
   ·have h2:h*r*h⁻¹=h₀*r*h₀⁻¹:=hh.2
    calc h₀⁻¹*h*r=h₀⁻¹*(h*r*h⁻¹)*h:=by group
     _=h₀⁻¹*(h₀*r*h₀⁻¹)*h:=by rw [h2]
     _=r*(h₀⁻¹*h):=by group
  ·intro a _ b _ heq;exact mul_left_cancel heq
  ·intro u hu
   rw [mem_inter,qA,qA,mem_filter,mem_filter] at hu
   refine ⟨h₀*u,?_,by group⟩
   rw [mem_filter,qA,mem_filter]
   refine ⟨⟨mem_univ _,?_⟩,?_⟩
   ·calc h₀*u*g₀=h₀*(u*g₀):=by group
     _=h₀*(g₀*u):=by rw [hu.1.2]
     _=(h₀*g₀)*u:=by group
     _=(g₀*h₀)*u:=by rw [hh₀_comm]
     _=g₀*(h₀*u):=by group
   ·calc (h₀*u)*r*(h₀*u)⁻¹=h₀*(u*r)*u⁻¹*h₀⁻¹:=by group
     _=h₀*(r*u)*u⁻¹*h₀⁻¹:=by rw [hu.2.2]
     _=h₀*r*h₀⁻¹:=by group
 rw [sum_congr rfl h1,sum_const,smul_eq_mul]
lemma zV {m:ℕ} {g₀ r:P m} (hr:r∈q3 g₀) :
  qQ g₀ r⊆q3 g₀:=by
 intro x hx
 obtain ⟨h,_,rfl⟩:=mem_image.mp hx
 rw [q3,mem_filter] at hr ⊢
 refine ⟨mem_univ _,?_⟩
 have hc:IsConj r (h*r*h⁻¹):=isConj_iff.mpr ⟨h,rfl⟩
 rw [← Equiv.Perm.isConj_iff_cycleType_eq.mp hc,hr.2]
lemma vW {m:ℕ} {g₀ r x:P m} (hx:x∈qQ g₀ r) :
  (g₀*x).cycleType=(g₀*r).cycleType:=by
 obtain ⟨h,hh,rfl⟩:=mem_image.mp hx
 have h0:h*g₀=g₀*h:=(mem_filter.mp hh).2
 have h1:g₀*(h*r*h⁻¹)=h*(g₀*r)*h⁻¹:=by
  calc g₀*(h*r*h⁻¹)=(g₀*h)*r*h⁻¹:=by group
   _=(h*g₀)*r*h⁻¹:=by rw [h0]
   _=h*(g₀*r)*h⁻¹:=by group
 rw [h1]
 have hc:IsConj (g₀*r) (h*(g₀*r)*h⁻¹):=isConj_iff.mpr ⟨h,rfl⟩
 exact (Equiv.Perm.isConj_iff_cycleType_eq.mp hc).symm
lemma qer {m L:ℕ} (g₀:P m) (reps:Fin L→ P m) (sz:Fin L→ ℕ)
  (h11:∀ i,reps i∈q3 g₀)
  (h9:∀ i j,i≠j→ Disjoint (qQ g₀ (reps i)) (qQ g₀ (reps j)))
  (h8:∀ i,sz i≤ (qQ g₀ (reps i)).card)
  (h10:(∑ i:Fin L,sz i)=(q3 g₀).card) (ct:Multiset ℕ) :
  (Finset.univ.filter (fun r:P m=>r∈q3 g₀∧(g₀*r).cycleType=ct)).card =
   ∑ i∈Finset.univ.filter (fun i:Fin L=>(g₀*reps i).cycleType=ct),sz i:=by
 have hpw:Set.PairwiseDisjoint (Finset.univ:Finset (Fin L)) (fun i=>qQ g₀ (reps i)) :=
  fun i _ j _ hij=>h9 i j hij
 have h1:Finset.univ.biUnion (fun i=>qQ g₀ (reps i))⊆q3 g₀:=by
  intro x hx
  obtain ⟨i,_,hxi⟩:=Finset.mem_biUnion.mp hx
  exact zV (h11 i) hxi
 have h0:(Finset.univ.biUnion (fun i=>qQ g₀ (reps i))).card =
   ∑ i:Fin L,(qQ g₀ (reps i)).card:=Finset.card_biUnion hpw
 have h4:(q3 g₀).card≤ (Finset.univ.biUnion (fun i=>qQ g₀ (reps i))).card:=by
  rw [h0,← h10];exact sum_le_sum (fun i _=>h8 i)
 have h2:Finset.univ.biUnion (fun i=>qQ g₀ (reps i))=q3 g₀ :=
  Finset.eq_of_subset_of_card_le h1 h4
 have h7:∀ i:Fin L,(qQ g₀ (reps i)).card=sz i:=by
  have h6:(∑ i:Fin L,(qQ g₀ (reps i)).card)=∑ i:Fin L,sz i:=by
   rw [← h0,h2,h10]
  intro i
  by_contra hne
  have hlt:sz i< (qQ g₀ (reps i)).card:=lt_of_le_of_ne (h8 i) (Ne.symm hne)
  have h5:=Finset.sum_lt_sum (fun j _=>h8 j) ⟨i,mem_univ i,hlt⟩
  omega
 have h3:Finset.univ.filter (fun r:P m=>r∈q3 g₀∧(g₀*r).cycleType=ct) =
   (Finset.univ.filter (fun i:Fin L=>(g₀*reps i).cycleType=ct)).biUnion
    (fun i=>qQ g₀ (reps i)):=by
  ext r
  simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion]
  constructor
  ·rintro ⟨hrC,hrct⟩
   rw [← h2,Finset.mem_biUnion] at hrC
   obtain ⟨i,_,hri⟩:=hrC
   exact ⟨i,by rw [← vW hri,hrct],hri⟩
  ·rintro ⟨i,hict,hri⟩
   exact ⟨zV (h11 i) hri,(vW hri).trans hict⟩
 rw [h3,Finset.card_biUnion (hpw.subset (Finset.subset_univ _))]
 exact sum_congr rfl (fun i _=>h7 i)
def qm {m:ℕ} (cs:List (List (Fin m))):P m :=
 (cs.map List.formPerm).prod
lemma qdb {m:ℕ} (cs:List (List (Fin m))) (x:Fin m)
  (hx:∀ c∈cs,x∉c):qm cs x=x:=by
 induction cs with
 | nil=>rfl
 | cons c rest ih =>
  simp only [qm,List.map_cons,List.prod_cons,Equiv.Perm.coe_mul,Function.comp_apply]
  have h1:qm rest x=x:=ih (fun c' hc'=>hx c' (List.mem_cons_of_mem c hc'))
  change c.formPerm (qm rest x)=x
  rw [h1,List.formPerm_apply_of_notMem (hx c List.mem_cons_self)]
lemma qN {m:ℕ} (cs:List (List (Fin m)))
  (hnd:∀ c∈cs,c.Nodup)
  (h5:∀ c∈cs,2≤ c.length)
  (hpw:cs.Pairwise (fun c₁ c₂=>∀ x∈c₁,x∉c₂)) :
  (qm cs).cycleType=Multiset.ofList (cs.map List.length):=by
 induction cs with
 | nil=>simp [qm,Equiv.Perm.cycleType_one]
 | cons c rest ih =>
  simp only [qm,List.map_cons,List.prod_cons]
  have h2:c.Nodup:=hnd c List.mem_cons_self
  have h0:2≤ c.length:=h5 c List.mem_cons_self
  have h4:∀ c'∈rest,∀ x∈c,x∉c':=(List.pairwise_cons.mp hpw).1
  have h1:c.formPerm.Disjoint (qm rest):=by
   intro x
   by_cases hx:x∈c
   ·right;exact qdb rest x (fun c' hc'=>h4 c' hc' x hx)
   ·left;exact List.formPerm_apply_of_notMem hx
  have h6:c.formPerm.IsCycle:=List.isCycle_formPerm h2 h0
  have h3:c.formPerm.cycleType={c.length}:=by
   rw [h6.cycleType]
   have h7:∀ x:Fin m,c≠[x]:=fun x h=>by rw [h] at h0;simp at h0
   rw [List.support_formPerm_of_nodup c h2 h7,List.toFinset_card_of_nodup h2]
  change (c.formPerm*qm rest).cycleType=_
  rw [Equiv.Perm.Disjoint.cycleType_mul h1,h3,
   ih (fun c' hc'=>hnd c' (List.mem_cons_of_mem c hc'))
    (fun c' hc'=>h5 c' (List.mem_cons_of_mem c hc'))
    (List.pairwise_cons.mp hpw).2]
  rfl
lemma qce {m:ℕ} (g₀:P m) :
  (qA g₀).card=zO m g₀.cycleType:=by
 have h1:=Finset.card_eq_sum_card_fiberwise
  (s:=(Finset.univ:Finset (P m))) (t:=q3 g₀) (f:=fun h:P m=>h*g₀*h⁻¹)
  (fun h _=>by
   rw [Finset.mem_coe,q3,mem_filter];refine ⟨mem_univ _,?_⟩
   have hc:IsConj g₀ (h*g₀*h⁻¹):=isConj_iff.mpr ⟨h,rfl⟩
   exact (Equiv.Perm.isConj_iff_cycleType_eq.mp hc).symm)
 have h4:∀ x∈q3 g₀,
   (Finset.univ.filter (fun h:P m=>h*g₀*h⁻¹=x)).card=(qA g₀).card:=by
  intro x hx
  have h2:IsConj g₀ x:=Equiv.Perm.isConj_iff_cycleType_eq.mpr (mem_filter.mp hx).2.symm
  rw [isConj_iff] at h2;obtain ⟨h₀,rfl⟩:=h2
  refine card_bij (fun h _=>h₀⁻¹*h) ?_ ?_ ?_
  ·intro h hh
   have h5:h*g₀*h⁻¹=h₀*g₀*h₀⁻¹:=(mem_filter.mp hh).2
   rw [qA,mem_filter];refine ⟨mem_univ _,?_⟩
   calc h₀⁻¹*h*g₀=h₀⁻¹*(h*g₀*h⁻¹)*h:=by group
    _=h₀⁻¹*(h₀*g₀*h₀⁻¹)*h:=by rw [h5]
    _=g₀*(h₀⁻¹*h):=by group
  ·intro a _ b _ h;exact mul_left_cancel h
  ·intro u hu
   have h0:u*g₀=g₀*u:=(mem_filter.mp hu).2
   refine ⟨h₀*u,mem_filter.mpr ⟨mem_univ _,?_⟩,by group⟩
   calc (h₀*u)*g₀*(h₀*u)⁻¹=h₀*(u*g₀)*u⁻¹*h₀⁻¹:=by group
    _=h₀*(g₀*u)*u⁻¹*h₀⁻¹:=by rw [h0]
    _=h₀*g₀*h₀⁻¹:=by group
 rw [sum_congr rfl h4,sum_const,smul_eq_mul,card_univ,
  Fintype.card_perm,Fintype.card_fin] at h1
 have hcz:=wl g₀
 have h3:0< (q3 g₀).card :=
  card_pos.mpr ⟨g₀,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
 exact Nat.eq_of_mul_eq_mul_left h3 (h1.symm.trans hcz.symm)
def wd {m:ℕ} (g₀ r:P m):ℕ→ Fin m→ Fin m
 | 0,x=>x
 | n+1,x=>if n % 2=0 then g₀ (wd g₀ r n x) else r (wd g₀ r n x)
lemma qcp {m:ℕ} {g₀ r h:P m} (hg:h*g₀=g₀*h) (hr:h*r=r*h)
  (n:ℕ) (x:Fin m):h (wd g₀ r n x)=wd g₀ r n (h x):=by
 induction n with
 | zero=>rfl
 | succ n ih =>
  dsimp [wd]
  split_ifs
  ·have:=congr_arg (fun p:P m=>p (wd g₀ r n x)) hg
   change h (g₀ (wd g₀ r n x))=g₀ (h (wd g₀ r n x)) at this
   rw [this,ih]
  ·have:=congr_arg (fun p:P m=>p (wd g₀ r n x)) hr
   change h (r (wd g₀ r n x))=r (h (wd g₀ r n x)) at this
   rw [this,ih]
lemma qik {m t:ℕ} {g₀ r:P m} {blockOf:Fin m→ Option (Fin t)}
  (hg:∀ x,blockOf (g₀ x)=blockOf x) (hr:∀ x,blockOf (r x)=blockOf x)
  (n:ℕ) (x:Fin m):blockOf (wd g₀ r n x)=blockOf x:=by
 induction n with
 | zero=>rfl
 | succ n ih =>
  dsimp [wd]
  split_ifs
  ·rw [hg,ih]
  ·rw [hr,ih]
lemma qgm {t:ℕ} (lens:Fin t→ ℕ) :
  (Finset.univ.filter (fun π:Equiv.Perm (Fin t)=>∀ i,lens (π i)=lens i)).card =
   ∏ v∈(Finset.univ.image lens),((Finset.univ.filter (fun i:Fin t=>lens i=v)).card).factorial:=by
 let S:Finset ℕ:=Finset.univ.image lens
 let fib:(v:ℕ)→ Type:=fun v=>{i:Fin t // lens i=v}
 let e:{π:Equiv.Perm (Fin t) // ∀ i,lens (π i)=lens i} ≃
   ((v:S)→ Equiv.Perm (fib v.1)) :=
  {
   toFun:=fun ⟨π,hπ⟩ v =>
    {
      toFun:=fun ⟨i,hi⟩=>⟨π i,(hπ i).trans hi⟩
      invFun:=fun ⟨i,hi⟩=>⟨π⁻¹ i,by
        have h1:=hπ (π⁻¹ i)
        have h2:π (π⁻¹ i)=i:=Equiv.apply_symm_apply π i
        rw [h2] at h1;exact h1.symm.trans hi⟩
      left_inv:=fun ⟨i,_⟩=>Subtype.ext (Equiv.symm_apply_apply π i)
      right_inv:=fun ⟨i,_⟩=>Subtype.ext (Equiv.apply_symm_apply π i) }
   invFun:=fun f =>
    ⟨{
       toFun:=fun i=>(f ⟨lens i,Finset.mem_image_of_mem _ (mem_univ i)⟩ ⟨i,rfl⟩).1
       invFun:=fun i=>((f ⟨lens i,Finset.mem_image_of_mem _ (mem_univ i)⟩).symm ⟨i,rfl⟩).1
       left_inv:=fun i=>by
         set v:S:=⟨lens i,Finset.mem_image_of_mem _ (mem_univ i)⟩
         set y:=f v ⟨i,rfl⟩
         have hy:lens y.1=v.1:=y.2
         have hv:(⟨lens y.1,Finset.mem_image_of_mem _ (mem_univ y.1)⟩:S)=v:=Subtype.ext hy
         have h0:∀ (v':S) (heq:v'=v) (h:lens y.1=v'.1),
           ((f v').symm ⟨y.1,h⟩).1=((f v).symm y).1:=by
          rintro _ rfl _;rfl
         change ((f ⟨lens y.1,Finset.mem_image_of_mem _ (mem_univ y.1)⟩).symm ⟨y.1,rfl⟩).1=i
         rw [h0 _ hv rfl]
         exact congr_arg Subtype.val ((f v).symm_apply_apply ⟨i,rfl⟩)
       right_inv:=fun i=>by
         set v:S:=⟨lens i,Finset.mem_image_of_mem _ (mem_univ i)⟩
         set y:=(f v).symm ⟨i,rfl⟩
         have hy:lens y.1=v.1:=y.2
         have hv:(⟨lens y.1,Finset.mem_image_of_mem _ (mem_univ y.1)⟩:S)=v:=Subtype.ext hy
         have h0:∀ (v':S) (heq:v'=v) (h:lens y.1=v'.1),
           (f v' ⟨y.1,h⟩).1=(f v y).1:=by
          rintro _ rfl _;rfl
         change (f ⟨lens y.1,Finset.mem_image_of_mem _ (mem_univ y.1)⟩ ⟨y.1,rfl⟩).1=i
         rw [h0 _ hv rfl]
         exact congr_arg Subtype.val ((f v).apply_symm_apply ⟨i,rfl⟩) },
     fun i=>(f ⟨lens i,Finset.mem_image_of_mem _ (mem_univ i)⟩ ⟨i,rfl⟩).2⟩
   left_inv:=fun ⟨π,hπ⟩=>Subtype.ext (Equiv.Perm.ext (fun i=>rfl))
   right_inv:=fun f=>by
    funext ⟨v,hv⟩
    apply Equiv.Perm.ext;rintro ⟨i,hi⟩
    apply Subtype.ext
    have hv':(⟨lens i,Finset.mem_image_of_mem _ (mem_univ i)⟩:S)=⟨v,hv⟩:=Subtype.ext hi
    have h0:∀ (w:S) (heq:w=⟨v,hv⟩) (h:lens i=w.1),
        (f w ⟨i,h⟩).1=(f ⟨v,hv⟩ ⟨i,hi⟩).1:=by rintro _ rfl _;rfl
    exact h0 _ hv' rfl }
 have h1:(Finset.univ.filter (fun π:Equiv.Perm (Fin t)=>∀ i,lens (π i)=lens i)).card =
   Fintype.card {π:Equiv.Perm (Fin t) // ∀ i,lens (π i)=lens i}:=by
  rw [Fintype.card_subtype]
 rw [h1,Fintype.card_congr e,Fintype.card_pi]
 rw [Finset.prod_coe_sort S (fun v=>Fintype.card (Equiv.Perm (fib v)))]
 refine Finset.prod_congr rfl (fun v _=>?_)
 rw [Fintype.card_perm,Fintype.card_subtype]
lemma qdc {m t:ℕ} (g₀ r:P m)
  (lens:Fin t→ ℕ) (base:Fin t→ Fin m) (blockOf:Fin m→ Option (Fin t))
  (h13:Bool) (fixPt:Fin m)
  (h25:h13=true→ ∀ x:Fin m,g₀ x=x↔x=fixPt)
  (h17:∀ x:Fin m,blockOf x=none→ h13=true∧∃ n:Fin (m+1),x=wd g₀ r n.val fixPt)
  (h8:∀ x:Fin m,blockOf (g₀ x)=blockOf x∧blockOf (r x)=blockOf x)
  (h18:∀ i:Fin t,blockOf (base i)=some i)
  (h11:∀ x:Fin m,∀ i:Fin t,blockOf x=some i→ ∃ j:Fin (2*lens i),x=wd g₀ r j.val (base i))
  (h14:∀ i:Fin t,(Finset.univ.filter (fun x:Fin m=>blockOf x=some i)).card=2*lens i) :
  (qA g₀∩qA r).card ≤
   (∏ v∈(Finset.univ.image lens),((Finset.univ.filter (fun i:Fin t=>lens i=v)).card).factorial) *
   ∏ i:Fin t,(2*lens i):=by
 have h16:∀ x,blockOf (g₀ x)=blockOf x:=fun x=>(h8 x).1
 have h15:∀ x,blockOf (r x)=blockOf x:=fun x=>(h8 x).2
 have h3:∀ h∈qA g₀∩qA r,∀ x:Fin m,blockOf x=none→ h x=x:=by
  intro h hh x hbx
  have hg:h*g₀=g₀*h:=(mem_filter.mp (mem_inter.mp hh).1).2
  have hr:h*r=r*h:=(mem_filter.mp (mem_inter.mp hh).2).2
  obtain ⟨hT,n,rfl⟩:=h17 x hbx
  have hfp:h fixPt=fixPt:=by
   have h1:g₀ (h fixPt)=h fixPt:=by
    have h19:=congr_arg (fun p:P m=>p fixPt) hg
    change h (g₀ fixPt)=g₀ (h fixPt) at h19
    rw [(h25 hT fixPt).mpr rfl] at h19
    exact h19.symm
   exact (h25 hT (h fixPt)).mp h1
  rw [qcp hg hr n.val fixPt,hfp]
 have h20:∀ h∈qA g₀∩qA r,∀ i:Fin t,
   ∃ k:Fin t,∀ x:Fin m,blockOf x=some i→ blockOf (h x)=some k:=by
  intro h hh i
  have hg:h*g₀=g₀*h:=(mem_filter.mp (mem_inter.mp hh).1).2
  have hr:h*r=r*h:=(mem_filter.mp (mem_inter.mp hh).2).2
  cases hbi:blockOf (h (base i)) with
  | none =>
   exfalso
   have h1:h (h (base i))=h (base i):=h3 h hh (h (base i)) hbi
   have h2:h (base i)=base i:=h.injective h1
   rw [h2,h18 i] at hbi;cases hbi
  | some k =>
   refine ⟨k,fun x hbx=>?_⟩
   obtain ⟨j,rfl⟩:=h11 x i hbx
   rw [qcp hg hr j.val (base i),qik h16 h15,hbi]
 let PP:=Finset.univ.filter (fun π:Equiv.Perm (Fin t)=>∀ i,lens (π i)=lens i)
 have h5:∀ h∈qA g₀∩qA r,h⁻¹∈qA g₀∩qA r:=by
  intro h hh
  have hg:h*g₀=g₀*h:=(mem_filter.mp (mem_inter.mp hh).1).2
  have hr:h*r=r*h:=(mem_filter.mp (mem_inter.mp hh).2).2
  rw [mem_inter,qA,qA,mem_filter,mem_filter]
  refine ⟨⟨mem_univ _,?_⟩,⟨mem_univ _,?_⟩⟩
  ·calc h⁻¹*g₀=h⁻¹*(g₀*h)*h⁻¹:=by group
    _=h⁻¹*(h*g₀)*h⁻¹:=by rw [hg]
    _=g₀*h⁻¹:=by group
  ·calc h⁻¹*r=h⁻¹*(r*h)*h⁻¹:=by group
    _=h⁻¹*(h*r)*h⁻¹:=by rw [hr]
    _=r*h⁻¹:=by group
 have h4:∀ h∈qA g₀∩qA r,
   ∃ (π:Equiv.Perm (Fin t)) (off:∀ i:Fin t,Fin (2*lens i)),
    π∈PP∧∀ i:Fin t,h (base i)=wd g₀ r (off i).val (base (π i)):=by
  intro h hh
  let f:Fin t→ Fin t:=fun i=>Classical.choose (h20 h hh i)
  have hf:∀ i x,blockOf x=some i→ blockOf (h x)=some (f i) :=
   fun i=>Classical.choose_spec (h20 h hh i)
  have h10:Function.Injective f:=by
   intro i₁ i₂ h12
   have h1:blockOf (h (base i₁))=some (f i₁):=hf i₁ (base i₁) (h18 i₁)
   have h2:blockOf (h (base i₂))=some (f i₁):=by rw [h12];exact hf i₂ (base i₂) (h18 i₂)
   obtain ⟨k,hk⟩:=h20 h⁻¹ (h5 h hh) (f i₁)
   have hk1:blockOf (base i₁)=some k:=by
    have:=hk (h (base i₁)) h1
    have h24:h⁻¹ (h (base i₁))=base i₁:=Equiv.symm_apply_apply h _
    rwa [h24] at this
   have hk2:blockOf (base i₂)=some k:=by
    have:=hk (h (base i₂)) h2
    have h24:h⁻¹ (h (base i₂))=base i₂:=Equiv.symm_apply_apply h _
    rwa [h24] at this
   rw [h18 i₁] at hk1;rw [h18 i₂] at hk2
   exact Option.some.inj (hk1.trans hk2.symm)
  let π:Equiv.Perm (Fin t):=Equiv.ofBijective f (Finite.injective_iff_bijective.mp h10)
  have hπ_lens:∀ i:Fin t,lens (π i)=lens i:=by
   intro i
   have h21:2*lens i≤ 2*lens (π i):=by
    rw [← h14 i,← h14 (π i)]
    refine Finset.card_le_card_of_injOn (⇑h) ?_ ?_
    ·intro x hx
     rw [Finset.mem_coe,mem_filter] at hx ⊢
     exact ⟨mem_univ _,hf i x hx.2⟩
    ·intro a _ b _ hab;exact h.injective hab
   have h23:2*lens (π i)≤ 2*lens i:=by
    rw [← h14 (π i),← h14 i]
    obtain ⟨k,hk⟩:=h20 h⁻¹ (h5 h hh) (π i)
    have hki:k=i:=by
     have:=hk (h (base i)) (hf i (base i) (h18 i))
     have h24:h⁻¹ (h (base i))=base i:=Equiv.symm_apply_apply h _
     rw [h24,h18 i] at this
     exact Option.some.inj this.symm
    subst hki
    refine Finset.card_le_card_of_injOn (⇑h⁻¹) ?_ ?_
    ·intro x hx
     rw [Finset.mem_coe,mem_filter] at hx ⊢
     exact ⟨mem_univ _,hk x hx.2⟩
    ·intro a _ b _ hab;exact h⁻¹.injective hab
   omega
  have h7:∀ i:Fin t,∃ j:Fin (2*lens i),h (base i)=wd g₀ r j.val (base (π i)):=by
   intro i
   obtain ⟨j,hj⟩:=h11 (h (base i)) (π i) (hf i (base i) (h18 i))
   exact ⟨⟨j.val,by rw [← hπ_lens i];exact j.isLt⟩,hj⟩
  refine ⟨π,fun i=>Classical.choose (h7 i),
   mem_filter.mpr ⟨mem_univ _,hπ_lens⟩,
   fun i=>Classical.choose_spec (h7 i)⟩
 let Tgt:=PP ×ˢ (Finset.univ:Finset (∀ i:Fin t,Fin (2*lens i)))
 have h0:Tgt.card =
   (∏ v∈(Finset.univ.image lens),((Finset.univ.filter (fun i:Fin t=>lens i=v)).card).factorial) *
   ∏ i:Fin t,(2*lens i):=by
  rw [Finset.card_product,qgm lens,card_univ,Fintype.card_pi]
  congr 1;exact Finset.prod_congr rfl (fun i _=>Fintype.card_fin _)
 rw [← h0]
 refine Finset.card_le_card_of_injOn
  (fun h=>if hh:h∈qA g₀∩qA r then
   (Classical.choose (h4 h hh),Classical.choose (Classical.choose_spec (h4 h hh)))
   else (1,fun i=>⟨0,by
    have h22:0< (Finset.univ.filter (fun x:Fin m=>blockOf x=some i)).card :=
     card_pos.mpr ⟨base i,mem_filter.mpr ⟨mem_univ _,h18 i⟩⟩
    rw [h14 i] at h22;exact h22⟩)) ?_ ?_
 ·intro h hh
  rw [Finset.mem_coe] at hh ⊢
  simp only [dif_pos hh,Tgt,Finset.mem_product,mem_univ,and_true]
  exact (Classical.choose_spec (Classical.choose_spec (h4 h hh))).1
 ·intro h₁ hh₁ h₂ hh₂ heq
  rw [Finset.mem_coe] at hh₁ hh₂
  simp only [dif_pos hh₁,dif_pos hh₂] at heq
  have hπeq:Classical.choose (h4 h₁ hh₁)=Classical.choose (h4 h₂ hh₂) :=
   congr_arg Prod.fst heq
  have h9:Classical.choose (Classical.choose_spec (h4 h₁ hh₁)) =
    Classical.choose (Classical.choose_spec (h4 h₂ hh₂)):=congr_arg Prod.snd heq
  have h6:∀ i:Fin t,h₁ (base i)=h₂ (base i):=fun i=>by
   have h1:=(Classical.choose_spec (Classical.choose_spec (h4 h₁ hh₁))).2 i
   have h2:=(Classical.choose_spec (Classical.choose_spec (h4 h₂ hh₂))).2 i
   rw [h1,h2]
   have ho:(Classical.choose (Classical.choose_spec (h4 h₁ hh₁)) i).val =
     (Classical.choose (Classical.choose_spec (h4 h₂ hh₂)) i).val :=
    congr_arg (fun f:(∀ j:Fin t,Fin (2*lens j))=>(f i).val) h9
   have hp:base (Classical.choose (h4 h₁ hh₁) i)=base (Classical.choose (h4 h₂ hh₂) i) :=
    congr_arg (fun π:Equiv.Perm (Fin t)=>base (π i)) hπeq
   rw [ho,hp]
  have hg1:h₁*g₀=g₀*h₁:=(mem_filter.mp (mem_inter.mp hh₁).1).2
  have hr1:h₁*r=r*h₁:=(mem_filter.mp (mem_inter.mp hh₁).2).2
  have hg2:h₂*g₀=g₀*h₂:=(mem_filter.mp (mem_inter.mp hh₂).1).2
  have hr2:h₂*r=r*h₂:=(mem_filter.mp (mem_inter.mp hh₂).2).2
  apply Equiv.Perm.ext;intro x
  cases hbx:blockOf x with
  | none=>rw [h3 h₁ hh₁ x hbx,h3 h₂ hh₂ x hbx]
  | some i =>
   obtain ⟨j,rfl⟩:=h11 x i hbx
   rw [qcp hg1 hr1 j.val (base i),qcp hg2 hr2 j.val (base i),h6 i]
def qaw (x:ℕ):List ℕ→ ℕ
 | []=>0
 | y::ys=>(if y=x then 1 else 0)+qaw x ys
def qX (m:ℕ) (l:List ℕ):ℕ :=
 (m - l.sum).factorial*l.prod*(l.dedup.map (fun c=>(qaw c l).factorial)).prod
lemma qdm (x:ℕ) (l:List ℕ) :
  qaw x l=(Multiset.ofList l).count x:=by
 induction l with
 | nil=>rfl
 | cons y ys ih =>
  simp only [qaw,ih]
  rw [show Multiset.ofList (y::ys)=y ::ₘ Multiset.ofList ys from rfl,Multiset.count_cons]
  by_cases h:y=x
  ·subst h;simp [add_comm]
  ·simp [h,Ne.symm h]
lemma wm (m:ℕ) (l:List ℕ) :
  qX m l=zO m (Multiset.ofList l):=by
 unfold qX zO
 have h1:(Multiset.ofList l).sum=l.sum:=Multiset.sum_coe l
 have h0:(Multiset.ofList l).prod=l.prod:=Multiset.prod_coe l
 rw [h1,h0]
 congr 1
 have hto:(Multiset.ofList l).toFinset=l.dedup.toFinset:=by
  ext x;simp [List.mem_dedup]
 rw [hto,List.prod_toFinset _ (List.nodup_dedup l)]
 congr 1
 refine List.map_congr_left (fun c _=>?_)
 rw [qdm]
lemma wa {l₁ l₂:List ℕ}
  (hs1:l₁.Pairwise (·≤ ·)) (hs2:l₂.Pairwise (·≤ ·)) (hne:l₁≠l₂) :
  Multiset.ofList l₁≠Multiset.ofList l₂:=by
 intro heq
 apply hne
 have hp:l₁.Perm l₂:=Multiset.coe_eq_coe.mp heq
 exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2=>le_antisymm h1 h2) hs1 hs2
lemma qen {m L K:ℕ} (g₀:P m)
  (reps:Fin L→ P m) (sz:Fin L→ ℕ) (ctOf:Fin L→ List ℕ)
  (distCts:Fin K→ List ℕ)
  (h15:∀ i,reps i∈q3 g₀)
  (h9:∀ i,(g₀*reps i).cycleType=Multiset.ofList (ctOf i))
  (h7:∀ i,(ctOf i).Pairwise (·≤ ·))
  (h3:∀ j,(distCts j).Pairwise (·≤ ·))
  (h6:∀ j₁ j₂:Fin K,j₁≠j₂→ distCts j₁≠distCts j₂)
  (h8:∀ i:Fin L,∃ j:Fin K,ctOf i=distCts j)
  (h12:∀ i₁ i₂,i₁≠i₂→ Disjoint (qQ g₀ (reps i₁)) (qQ g₀ (reps i₂)))
  (h11:∀ i,sz i≤ (qQ g₀ (reps i)).card)
  (h14:(∑ i:Fin L,sz i)=(q3 g₀).card) :
  (m.factorial:ℝ)*∑ x:P m,(∑ r:P m,q1 g₀ r*q1 g₀ (r⁻¹*x))^2 =
   (1/((q3 g₀).card:ℝ)^2) *
    ∑ j:Fin K,
     (((∑ i∈Finset.univ.filter (fun i:Fin L=>ctOf i=distCts j),sz i:ℕ):ℝ)^2 *
      (qX m (distCts j):ℝ)):=by
 rw [qgl g₀]
 congr 1
 have hN:∀ ct:Multiset ℕ,
   (Finset.univ.filter (fun r:P m=>r∈q3 g₀∧(g₀*r).cycleType=ct)).card =
   ∑ i∈Finset.univ.filter (fun i:Fin L=>Multiset.ofList (ctOf i)=ct),sz i:=fun ct=>by
  have h1:=qer g₀ reps sz h15 h12 h11 h14 ct
  rw [h1];congr 1;ext i;simp [h9 i]
 simp_rw [hN]
 let Simg:=Finset.univ.image (fun x:P m=>x.cycleType)
 let Sdist:=Finset.univ.image (fun j:Fin K=>Multiset.ofList (distCts j))
 have h5:∀ ct∈Simg,ct∉Sdist →
   ((∑ i∈Finset.univ.filter (fun i:Fin L=>Multiset.ofList (ctOf i)=ct),sz i:ℕ):ℝ)^2 *
    (zO m ct:ℝ)=0:=by
  intro ct _ hnot
  have h10:Finset.univ.filter (fun i:Fin L=>Multiset.ofList (ctOf i)=ct)=∅:=by
   rw [Finset.filter_eq_empty_iff]
   intro i _ heq
   obtain ⟨j,hj⟩:=h8 i
   apply hnot
   rw [← heq,hj];exact Finset.mem_image_of_mem _ (mem_univ j)
  rw [h10,Finset.sum_empty,Nat.cast_zero,zero_pow (by omega),zero_mul]
 have h0:∀ ct∈Sdist,ct∉Simg →
   ((∑ i∈Finset.univ.filter (fun i:Fin L=>Multiset.ofList (ctOf i)=ct),sz i:ℕ):ℝ)^2 *
    (zO m ct:ℝ)=0:=by
  intro ct _ hnot
  have h10:Finset.univ.filter (fun i:Fin L=>Multiset.ofList (ctOf i)=ct)=∅:=by
   rw [Finset.filter_eq_empty_iff]
   intro i _ heq
   apply hnot
   rw [← heq,← h9 i];exact Finset.mem_image_of_mem _ (mem_univ (g₀*reps i))
  rw [h10,Finset.sum_empty,Nat.cast_zero,zero_pow (by omega),zero_mul]
 let F:Multiset ℕ→ ℝ:=fun ct =>
  ((∑ i∈Finset.univ.filter (fun i:Fin L=>Multiset.ofList (ctOf i)=ct),sz i:ℕ):ℝ)^2 *
   (zO m ct:ℝ)
 have h4:(∑ ct∈Simg,F ct)=∑ ct∈Sdist,F ct:=by
  have h1:(∑ ct∈Simg,F ct)=∑ ct∈Simg∩Sdist,F ct :=
   (sum_subset Finset.inter_subset_left (fun ct hct hni=>h5 ct hct (fun hs=>hni (mem_inter.mpr ⟨hct,hs⟩)))).symm
  have h2:(∑ ct∈Sdist,F ct)=∑ ct∈Simg∩Sdist,F ct :=
   (sum_subset Finset.inter_subset_right (fun ct hct hni=>h0 ct hct (fun hs=>hni (mem_inter.mpr ⟨hs,hct⟩)))).symm
  exact h1.trans h2.symm
 change (∑ ct∈Simg,F ct)=_
 rw [h4]
 dsimp [F]
 rw [Finset.sum_image (fun j₁ _ j₂ _ heq=>by
  by_contra hne
  exact wa (h3 j₁) (h3 j₂) (h6 j₁ j₂ hne) heq)]
 refine sum_congr rfl (fun j _=>?_)
 rw [← wm]
 have h13:Finset.univ.filter (fun i:Fin L=>Multiset.ofList (ctOf i)=Multiset.ofList (distCts j)) =
   Finset.univ.filter (fun i:Fin L=>ctOf i=distCts j):=by
  ext i
  simp only [mem_filter,mem_univ,true_and]
  constructor
  ·intro h
   by_contra hne
   exact wa (h7 i) (h3 j) hne h
  ·intro h;rw [h]
 rw [h13]
lemma qdx {m L:ℕ} (g₀:P m)
  (reps:Fin L→ P m) (sz:Fin L→ ℕ) (ctOf:Fin L→ List ℕ)
  (h7:∀ i,reps i∈q3 g₀)
  (h2:∀ i,(g₀*reps i).cycleType=Multiset.ofList (ctOf i))
  (h0:∀ i,(ctOf i).Pairwise (·≤ ·))
  (h1:∀ i₁ i₂:Fin L,i₁≠i₂→ ctOf i₁≠ctOf i₂)
  (h3:∀ i,sz i≤ (qQ g₀ (reps i)).card)
  (h6:(∑ i:Fin L,sz i)=(q3 g₀).card) :
  (m.factorial:ℝ)*∑ x:P m,(∑ r:P m,q1 g₀ r*q1 g₀ (r⁻¹*x))^2 =
   (1/((q3 g₀).card:ℝ)^2) *
    ∑ i:Fin L,((sz i:ℝ)^2*(qX m (ctOf i):ℝ)):=by
 have h4:∀ i₁ i₂,i₁≠i₂→ Disjoint (qQ g₀ (reps i₁)) (qQ g₀ (reps i₂)):=by
  intro i₁ i₂ hne
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hc1:=vW hx1
  have hc2:=vW hx2
  have hEq:Multiset.ofList (ctOf i₁)=Multiset.ofList (ctOf i₂):=by
   rw [← h2 i₁,← h2 i₂,← hc1,hc2]
  exact wa (h0 i₁) (h0 i₂) (h1 i₁ i₂ hne) hEq
 rw [qen g₀ reps sz ctOf ctOf h7 h2 h0 h0 h1 (fun i=>⟨i,rfl⟩)
  h4 h3 h6]
 congr 1
 refine sum_congr rfl (fun j _=>?_)
 have h5:Finset.univ.filter (fun i:Fin L=>ctOf i=ctOf j)={j}:=by
  ext i;simp only [mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨fun h=>by by_contra hne;exact h1 i j hne h,fun h=>by rw [h]⟩
 rw [h5,sum_singleton]
def qbd {m:ℕ} (a b:P m):Bool :=
 (List.finRange m).all (fun x=>decide (a x=b x))
lemma zP {m:ℕ} (a b:P m):qbd a b=true↔a=b:=by
 unfold qbd
 rw [List.all_eq_true]
 constructor
 ·intro h;apply Equiv.Perm.ext;intro x
  exact of_decide_eq_true (h x (List.mem_finRange x))
 ·intro h x _;subst h;exact decide_eq_true rfl
def wZ {α:Type*} (R:α→ α→ Bool):List α→ Bool
 | []=>true
 | a::l=>l.all (R a)&&wZ R l
lemma wJ {α:Type*} {R:α→ α→ Bool} {P:α→ α→ Prop}
  (hR:∀ a b,R a b=true→ P a b) :
  ∀ l:List α,wZ R l=true→ l.Pairwise P
 | [],_=>List.Pairwise.nil
 | a::l,h=>by
  simp only [wZ,Bool.and_eq_true,List.all_eq_true] at h
  exact List.pairwise_cons.mpr ⟨fun b hb=>hR a b (h.1 b hb),wJ hR l h.2⟩
def qhl {m:ℕ} (c₁ c₂:List (Fin m)):Bool :=
 c₁.all (fun x=>!(c₂.any (fun y=>decide (x=y))))
lemma qil {m:ℕ} {c₁ c₂:List (Fin m)} (h:qhl c₁ c₂=true) :
  ∀ x∈c₁,x∉c₂:=by
 unfold qhl at h
 rw [List.all_eq_true] at h
 intro x hx hmem
 have h1:=h x hx
 simp only [Bool.not_eq_true',List.any_eq_false] at h1
 exact h1 x hmem (decide_eq_true rfl)
def qki {m:ℕ} (l:List (Fin m)):Bool :=
 wZ (fun a b=>decide (a≠b)) l
lemma qjs {m:ℕ} {l:List (Fin m)} (h:qki l=true):l.Nodup :=
 wJ (fun _ _ h=>of_decide_eq_true h) l h
def vI {m:ℕ} (cs:List (List (Fin m))):Bool :=
 cs.all (fun c=>qki c&&decide (2≤ c.length))&&wZ qhl cs
lemma vh {m:ℕ} {cs:List (List (Fin m))} (h:vI cs=true) :
  (∀ c∈cs,c.Nodup)∧(∀ c∈cs,2≤ c.length) ∧
   cs.Pairwise (fun c₁ c₂=>∀ x∈c₁,x∉c₂):=by
 unfold vI at h
 simp only [Bool.and_eq_true,List.all_eq_true] at h
 exact ⟨fun c hc=>qjs (h.1 c hc).1,
    fun c hc=>of_decide_eq_true (h.1 c hc).2,
    wJ (fun _ _ h'=>qil h') cs h.2⟩
def qdz:List ℕ→ Bool
 | []=>true
 | [_]=>true
 | a::b::l=>decide (a≤ b)&&qdz (b::l)
lemma qbt:∀ l:List ℕ,qdz l=true→ l.Pairwise (·≤ ·)
 | [],_=>List.Pairwise.nil
 | [_],_=>List.pairwise_singleton _ _
 | a::b::l,h=>by
  simp only [qdz,Bool.and_eq_true] at h
  have hab:a≤ b:=of_decide_eq_true h.1
  have ih:=qbt (b::l) h.2
  refine List.pairwise_cons.mpr ⟨fun x hx=>?_,ih⟩
  rcases List.mem_cons.mp hx with rfl | hxl
  ·exact hab
  ·exact le_trans hab ((List.pairwise_cons.mp ih).1 x hxl)
def qbu (lens:List ℕ):ℕ :=
 (lens.dedup.map (fun v=>(qaw v lens).factorial)).prod*(lens.map (fun l=>2*l)).prod
lemma qib (lens:List ℕ) :
  qbu lens =
   (∏ v∈(Finset.univ.image (fun i:Fin lens.length=>lens[i])),
    ((Finset.univ.filter (fun i:Fin lens.length=>lens[i]=v)).card).factorial) *
   ∏ i:Fin lens.length,(2*lens[i]):=by
 unfold qbu
 have h5:Finset.univ.image (fun i:Fin lens.length=>lens[i])=lens.dedup.toFinset:=by
  ext v
  simp only [mem_image,mem_univ,true_and,List.mem_toFinset,List.mem_dedup]
  constructor
  ·rintro ⟨i,rfl⟩;exact List.getElem_mem i.isLt
  ·intro hv;obtain ⟨k,hk,rfl⟩:=List.getElem_of_mem hv;exact ⟨⟨k,hk⟩,rfl⟩
 have h4:∀ v:ℕ,qaw v lens =
   (Finset.univ.filter (fun i:Fin lens.length=>lens[i]=v)).card:=by
  intro v
  have h1:(Finset.univ.filter (fun i:Fin lens.length=>lens[i]=v)).card =
    (List.finRange lens.length).countP (fun i=>decide (lens[i]=v)):=by
   rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup ((List.nodup_finRange lens.length).filter _)]
   congr 1;ext i;simp
  rw [h1]
  have h0:List.map (fun i:Fin lens.length=>lens[i]) (List.finRange lens.length)=lens:=by
   apply List.ext_getElem (by simp)
   intro i h2 h3;simp
  have h2:lens.countP (fun x=>decide (x=v)) =
    (List.finRange lens.length).countP (fun i=>decide (lens[i]=v)):=by
   conv_lhs=>rw [← h0]
   rw [List.countP_map];rfl
  rw [← h2]
  clear h5 h1 h0 h2
  induction lens with
  | nil=>rfl
  | cons a l ih =>
   simp only [qaw,List.countP_cons]
   by_cases h:a=v
   ·subst h;simp [ih,add_comm]
   ·simp [h,ih]
 congr 1
 ·rw [h5,List.prod_toFinset _ (List.nodup_dedup lens)]
  congr 1;refine List.map_congr_left (fun v _=>by rw [h4 v])
 ·rw [← Fin.prod_ofFn]
  have hof:List.ofFn (fun i:Fin lens.length=>2*lens[i])=lens.map (fun l=>2*l):=by
   apply List.ext_getElem (by simp)
   intro i h1 h2;simp
  rw [hof]
structure zQ (m:ℕ) where
 rCs:List (List (Fin m))
 grCs:List (List (Fin m))
 sz:ℕ
 lens:List ℕ
 bases:List (Fin m)
 blockOf:List (Option ℕ)
def qkj {α:Type*} (l:List (Option α)) (i:ℕ):Option α :=
 match l[i]? with
 | some x=>x
 | none=>none
def wV {m:ℕ} (g₀:P m) (g0Ct:List ℕ) (centG0:ℕ)
  (h0:Bool) (fixPt:Fin m) (o:zQ m):Bool :=
 let r:=qm o.rCs
 let t:=o.lens.length
 let ct:=o.grCs.map List.length
 let bof:Fin m→ Option (Fin t):=fun x =>
  match qkj o.blockOf x.val with
  | some idx=>if h:idx< t then some ⟨idx,h⟩ else none
  | none=>none
 vI o.rCs &&
 decide (o.rCs.map List.length=g0Ct) &&
 vI o.grCs &&
 qbd (g₀*r) (qm o.grCs) &&
 qdz ct &&
 decide (o.bases.length=t) &&
 decide (o.sz*qbu o.lens≤ centG0) &&
 (List.finRange m).all (fun x =>
  decide (bof (g₀ x)=bof x)&&decide (bof (r x)=bof x) &&
  match bof x with
  | none=>h0&&(List.finRange (m+1)).any (fun n=>decide (x=wd g₀ r n.val fixPt))
  | some i=>(List.finRange (2*o.lens[i])).any (fun j =>
   match o.bases[i.val]? with
   | some b=>decide (x=wd g₀ r j.val b)
   | none=>false)) &&
 (List.finRange t).all (fun i =>
  match o.bases[i.val]? with
  | some b=>decide (bof b=some i) &&
   decide (((List.finRange m).filter (fun x=>decide (bof x=some i))).length=2*o.lens[i])
  | none=>false)
lemma za {m:ℕ} (g0Cs:List (List (Fin m)))
  (h27:Bool) (fixPt:Fin m)
  (orbits:List (zQ m)) (cSize centG0 tr4Num:ℕ)
  (h4:vI g0Cs=true)
  (h15:(if h27 then (List.finRange m).all (fun x=>decide ((qm g0Cs x=x)↔x=fixPt)) else true)=true)
  (h12:centG0=qX m (g0Cs.map List.length))
  (h6:cSize*centG0=m.factorial)
  (h0:orbits.all (wV (qm g0Cs) (g0Cs.map List.length) centG0 h27 fixPt)=true)
  (h22:wZ (fun o₁ o₂=>decide (o₁.grCs.map List.length≠o₂.grCs.map List.length)) orbits=true)
  (h20:(orbits.map (fun o=>o.sz)).sum=cSize)
  (h14:(orbits.map (fun o=>o.sz^2*qX m (o.grCs.map List.length))).sum=tr4Num) :
  (m.factorial:ℝ)*∑ x:P m,(∑ r:P m,q1 (qm g0Cs) r*q1 (qm g0Cs) (r⁻¹*x))^2 =
   (tr4Num:ℝ)/((cSize:ℝ)^2):=by
 let g₀:=qm g0Cs
 let g0Ct:=g0Cs.map List.length
 obtain ⟨hg_nd,hg_len,hg_pw⟩:=vh h4
 have h29:g₀.cycleType=Multiset.ofList g0Ct:=qN g0Cs hg_nd hg_len hg_pw
 have h3:(qA g₀).card=centG0:=by
  rw [qce,h29,← wm,h12]
 have h5:0< centG0:=by
  rw [← h3]
  exact card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,by group⟩⟩
 have h18:(q3 g₀).card=cSize:=by
  have h1:=wl g₀
  rw [h29,← wm,← h12] at h1
  exact Nat.eq_of_mul_eq_mul_right h5 (h1.trans h6.symm)
 let L:=orbits.length
 let reps:Fin L→ P m:=fun i=>qm (orbits[i]).rCs
 let sz:Fin L→ ℕ:=fun i=>(orbits[i]).sz
 let ctOf:Fin L→ List ℕ:=fun i=>(orbits[i]).grCs.map List.length
 have h13:∀ i:Fin L,wV g₀ g0Ct centG0 h27 fixPt orbits[i]=true:=fun i =>
  (List.all_eq_true.mp h0) orbits[i] (List.getElem_mem i.isLt)
 have h35:∀ i:Fin L,reps i∈q3 g₀:=fun i=>by
  have h:=h13 i
  unfold wV at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hr_nd,hr_len,hr_pw⟩:=vh h.1.1.1.1.1.1.1.1
  have h25:(orbits[i]).rCs.map List.length=g0Ct:=of_decide_eq_true h.1.1.1.1.1.1.1.2
  rw [q3,mem_filter]
  refine ⟨mem_univ _,?_⟩
  rw [qN _ hr_nd hr_len hr_pw,h25,h29]
 have h21:∀ i:Fin L,(g₀*reps i).cycleType=Multiset.ofList (ctOf i):=fun i=>by
  have h:=h13 i
  unfold wV at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hgr_nd,hgr_len,hgr_pw⟩:=vh h.1.1.1.1.1.1.2
  have h37:g₀*reps i=qm (orbits[i]).grCs:=(zP _ _).mp h.1.1.1.1.1.2
  rw [h37,qN _ hgr_nd hgr_len hgr_pw]
 have h9:∀ i:Fin L,(ctOf i).Pairwise (·≤ ·):=fun i=>by
  have h:=h13 i
  unfold wV at h
  simp only [Bool.and_eq_true] at h
  exact qbt _ h.1.1.1.1.2
 have h23:∀ i₁ i₂:Fin L,i₁≠i₂→ ctOf i₁≠ctOf i₂:=by
  have hpw:=wJ (fun _ _ h=>of_decide_eq_true h) orbits h22
  intro i₁ i₂ hne
  rw [List.pairwise_iff_getElem] at hpw
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  ·exact hpw i₁.val i₂.val i₁.isLt i₂.isLt hlt
  ·exact (hpw i₂.val i₁.val i₂.isLt i₁.isLt hgt).symm
 have h28:∀ i:Fin L,sz i≤ (qQ g₀ (reps i)).card:=fun i=>by
  have h:=h13 i
  unfold wV at h
  simp only [Bool.and_eq_true,List.all_eq_true] at h
  let o:=orbits[i]
  let t:=o.lens.length
  have h30:o.bases.length=t:=of_decide_eq_true h.1.1.1.2
  have h16:o.sz*qbu o.lens≤ centG0:=of_decide_eq_true h.1.1.2
  let lens:Fin t→ ℕ:=fun j=>o.lens[j]
  let base:Fin t→ Fin m:=fun j=>o.bases[j.val]'(by omega)
  let bof:Fin m→ Option (Fin t):=fun x =>
   match qkj o.blockOf x.val with
   | some idx=>if hlt:idx< t then some ⟨idx,hlt⟩ else none
   | none=>none
  have h36:h27=true→ ∀ x:Fin m,g₀ x=x↔x=fixPt:=fun hT x=>by
   rw [hT] at h15;simp only [↓reduceIte,List.all_eq_true] at h15
   exact of_decide_eq_true (h15 x (List.mem_finRange x))
  have h24:∀ x:Fin m,bof (g₀ x)=bof x∧bof (reps i x)=bof x:=fun x=>by
   have hx:=h.1.2 x (List.mem_finRange x)
   exact ⟨of_decide_eq_true hx.1.1,of_decide_eq_true hx.1.2⟩
  have h33:∀ x:Fin m,bof x=none→ h27=true∧∃ n:Fin (m+1),x=wd g₀ (reps i) n.val fixPt:=by
   intro x hbx
   have hx:=h.1.2 x (List.mem_finRange x)
   have hx2:=hx.2
   change (match bof x with | none=>_ | some _=>_)=true at hx2
   rw [hbx] at hx2
   simp only [Bool.and_eq_true,List.any_eq_true] at hx2
   obtain ⟨n,_,hn⟩:=hx2.2
   exact ⟨hx2.1,n,of_decide_eq_true hn⟩
  have h26:∀ x:Fin m,∀ j:Fin t,bof x=some j →
    ∃ k:Fin (2*lens j),x=wd g₀ (reps i) k.val (base j):=by
   intro x j hbx
   have hx:=h.1.2 x (List.mem_finRange x)
   have hx2:=hx.2
   change (match bof x with | none=>_ | some _=>_)=true at hx2
   rw [hbx] at hx2
   rw [List.any_eq_true] at hx2
   obtain ⟨k,_,hk⟩:=hx2
   have h38:o.bases[j.val]?=some (base j):=List.getElem?_eq_getElem (by omega)
   rw [h38] at hk
   exact ⟨k,of_decide_eq_true hk⟩
  have h31:∀ j:Fin t,bof (base j)=some j:=fun j=>by
   have hj:=h.2 j (List.mem_finRange j)
   have h38:o.bases[j.val]?=some (base j):=List.getElem?_eq_getElem (by omega)
   rw [h38] at hj
   simp only [Bool.and_eq_true] at hj
   exact of_decide_eq_true hj.1
  have h32:∀ j:Fin t,(Finset.univ.filter (fun x:Fin m=>bof x=some j)).card=2*lens j:=fun j=>by
   have hj:=h.2 j (List.mem_finRange j)
   have h38:o.bases[j.val]?=some (base j):=List.getElem?_eq_getElem (by omega)
   rw [h38] at hj
   simp only [Bool.and_eq_true] at hj
   have h17:((List.finRange m).filter (fun x=>decide (bof x=some j))).length=2*lens j :=
    of_decide_eq_true hj.2
   rw [← h17,← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
   congr 1;ext x;simp
  have h10:=qdc g₀ (reps i) lens base bof h27 fixPt
   h36 h33 h24 h31 h26 h32
  rw [← qib o.lens] at h10
  have h11:=qbj g₀ (reps i)
  rw [h3] at h11
  have h7:0< (qA g₀∩qA (reps i)).card :=
   card_pos.mpr ⟨1,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by group⟩,
    mem_filter.mpr ⟨mem_univ _,by group⟩⟩⟩
  have h19:o.sz*(qA g₀∩qA (reps i)).card ≤
    (qQ g₀ (reps i)).card*(qA g₀∩qA (reps i)).card:=by
   rw [h11]
   exact le_trans (Nat.mul_le_mul_left o.sz h10) h16
  exact Nat.le_of_mul_le_mul_right h19 h7
 have h34:(∑ i:Fin L,sz i)=(q3 g₀).card:=by
  rw [h18,← h20,← Fin.sum_ofFn]
  congr 1;apply List.ext_getElem (by simp [L]);intro i h1 h2;simp [sz]
 rw [qdx g₀ reps sz ctOf h35 h21 h9 h23 h28 h34,h18]
 have h8:(∑ i:Fin L,(sz i:ℝ)^2*(qX m (ctOf i):ℝ))=(tr4Num:ℝ):=by
  have h39:(∑ i:Fin L,sz i^2*qX m (ctOf i))=tr4Num:=by
   rw [← h14,← Fin.sum_ofFn]
   congr 1;apply List.ext_getElem (by simp [L]);intro i h1 h2;simp [sz,ctOf]
  rw [← h39,Nat.cast_sum]
  refine sum_congr rfl (fun i _=>by push_cast;rfl)
 rw [h8];ring
structure qez (m:ℕ) where
 rCs:List (List (Fin m))
 grCs:List (List (Fin m))
 sz:ℕ
def zg {m:ℕ} (tab:List (Fin m)) (x:Fin m):Fin m:=tab.getD x.val x
lemma wg {m:ℕ} (f:Fin m→ Fin m) (x:Fin m) :
  zg ((List.finRange m).map f) x=f x:=by
 unfold zg
 have hlt:x.val< ((List.finRange m).map f).length:=by simp
 rw [List.getD_eq_getElem _ _ hlt]
 simp
def wK {m:ℕ} (g₀:P m) (g0Ct:List ℕ) (centG0:ℕ)
  (centPerms:List (P m)) (o:qez m):Bool :=
 let r:=qm o.rCs
 let rTab:=(List.finRange m).map r
 let ct:=o.grCs.map List.length
 vI o.rCs &&
 decide (o.rCs.map List.length=g0Ct) &&
 vI o.grCs &&
 qbd (g₀*r) (qm o.grCs) &&
 qdz ct &&
 decide (o.sz*(centPerms.filter (fun h =>
  (List.finRange m).all (fun x=>decide (h (zg rTab x)=zg rTab (h x))))).length≤ centG0)
def qaj {m:ℕ} (centPerms:List (P m)) (o₁ o₂:qez m):Bool :=
 if o₁.grCs.map List.length=o₂.grCs.map List.length then
  let r1Tab:=(List.finRange m).map (qm o₁.rCs)
  let r2Tab:=(List.finRange m).map (qm o₂.rCs)
  centPerms.all (fun h=>!((List.finRange m).all (fun x=>decide (h (zg r1Tab x)=zg r2Tab (h x)))))
 else true
lemma qim {m:ℕ} (g0Cs:List (List (Fin m)))
  (centPerms:List (P m)) (orbits:List (qez m)) (distCts:List (List ℕ))
  (cSize centG0 tr4Num:ℕ)
  (h8:vI g0Cs=true)
  (h21:centG0=qX m (g0Cs.map List.length))
  (h11:cSize*centG0=m.factorial)
  (h13:centPerms.length=centG0)
  (h23:wZ (fun a b=>!qbd a b) centPerms=true)
  (h15:centPerms.all (fun h=>qbd (h*qm g0Cs) (qm g0Cs*h))=true)
  (h5:orbits.all (wK (qm g0Cs) (g0Cs.map List.length) centG0 centPerms)=true)
  (h0:wZ (qaj centPerms) orbits=true)
  (h6:distCts.all qdz=true)
  (h16:wZ (fun a b=>decide (a≠b)) distCts=true)
  (h3:orbits.all (fun o=>distCts.any (fun ct=>decide (o.grCs.map List.length=ct)))=true)
  (h26:(orbits.map (fun o=>o.sz)).sum=cSize)
  (h24:(distCts.map (fun ct =>
   ((orbits.filter (fun o=>decide (o.grCs.map List.length=ct))).map (fun o=>o.sz)).sum^2 *
    qX m ct)).sum=tr4Num) :
  (m.factorial:ℝ)*∑ x:P m,(∑ r:P m,q1 (qm g0Cs) r*q1 (qm g0Cs) (r⁻¹*x))^2 =
   (tr4Num:ℝ)/((cSize:ℝ)^2):=by
 let g₀:=qm g0Cs
 let g0Ct:=g0Cs.map List.length
 obtain ⟨hg_nd,hg_len,hg_pw⟩:=vh h8
 have h34:g₀.cycleType=Multiset.ofList g0Ct:=qN g0Cs hg_nd hg_len hg_pw
 have h7:(qA g₀).card=centG0:=by
  rw [qce,h34,← wm,h21]
 have h9:0< centG0:=by
  rw [← h7]
  exact card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,by group⟩⟩
 have h25:(q3 g₀).card=cSize:=by
  have h1:=wl g₀
  rw [h34,← wm,← h21] at h1
  exact Nat.eq_of_mul_eq_mul_right h9 (h1.trans h11.symm)
 have h31:centPerms.Nodup :=
  wJ (fun a b h heq=>by
   subst heq
   simp only [Bool.not_eq_true'] at h
   have:qbd a a=true:=(zP a a).mpr rfl
   rw [this] at h;exact Bool.noConfusion h) centPerms h23
 have h28:centPerms.toFinset⊆qA g₀:=by
  intro h hh
  rw [List.mem_toFinset] at hh
  rw [qA,mem_filter]
  refine ⟨mem_univ _,?_⟩
  exact (zP _ _).mp ((List.all_eq_true.mp h15) h hh)
 have h37:centPerms.toFinset=qA g₀:=by
  apply Finset.eq_of_subset_of_card_le h28
  rw [List.toFinset_card_of_nodup h31,h13,h7]
 let L:=orbits.length
 let K:=distCts.length
 let reps:Fin L→ P m:=fun i=>qm (orbits[i]).rCs
 let sz:Fin L→ ℕ:=fun i=>(orbits[i]).sz
 let ctOf:Fin L→ List ℕ:=fun i=>(orbits[i]).grCs.map List.length
 let distCt:Fin K→ List ℕ:=fun j=>distCts[j]
 have h22:∀ i:Fin L,wK g₀ g0Ct centG0 centPerms orbits[i]=true:=fun i =>
  (List.all_eq_true.mp h5) orbits[i] (List.getElem_mem i.isLt)
 have h43:∀ i:Fin L,reps i∈q3 g₀:=fun i=>by
  have h:=h22 i
  unfold wK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hr_nd,hr_len,hr_pw⟩:=vh h.1.1.1.1.1
  have h30:(orbits[i]).rCs.map List.length=g0Ct:=of_decide_eq_true h.1.1.1.1.2
  rw [q3,mem_filter]
  refine ⟨mem_univ _,?_⟩
  rw [qN _ hr_nd hr_len hr_pw,h30,h34]
 have h29:∀ i:Fin L,(g₀*reps i).cycleType=Multiset.ofList (ctOf i):=fun i=>by
  have h:=h22 i
  unfold wK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hgr_nd,hgr_len,hgr_pw⟩:=vh h.1.1.1.2
  have h44:g₀*reps i=qm (orbits[i]).grCs:=(zP _ _).mp h.1.1.2
  rw [h44,qN _ hgr_nd hgr_len hgr_pw]
 have h18:∀ i:Fin L,(ctOf i).Pairwise (·≤ ·):=fun i=>by
  have h:=h22 i
  unfold wK at h
  simp only [Bool.and_eq_true] at h
  exact qbt _ h.1.2
 have h6':∀ j:Fin K,(distCt j).Pairwise (·≤ ·):=fun j =>
  qbt _ ((List.all_eq_true.mp h6) distCts[j] (List.getElem_mem j.isLt))
 have h10:∀ j₁ j₂:Fin K,j₁≠j₂→ distCt j₁≠distCt j₂:=by
  have hpw:=wJ (fun _ _ h=>of_decide_eq_true h) distCts h16
  intro j₁ j₂ hne
  rw [List.pairwise_iff_getElem] at hpw
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  ·exact hpw j₁.val j₂.val j₁.isLt j₂.isLt hlt
  ·exact (hpw j₂.val j₁.val j₂.isLt j₁.isLt hgt).symm
 have h36:∀ i:Fin L,∃ j:Fin K,ctOf i=distCt j:=fun i=>by
  have h:=(List.all_eq_true.mp h3) orbits[i] (List.getElem_mem i.isLt)
  rw [List.any_eq_true] at h
  obtain ⟨ct,hct_mem,h30⟩:=h
  obtain ⟨idx,hidx,rfl⟩:=List.getElem_of_mem hct_mem
  exact ⟨⟨idx,hidx⟩,of_decide_eq_true h30⟩
 have h38:∀ i₁ i₂:Fin L,i₁≠i₂→ Disjoint (qQ g₀ (reps i₁)) (qQ g₀ (reps i₂)):=by
  have hpw:=wJ (fun o₁ o₂ (h:qaj centPerms o₁ o₂=true)=>h) orbits h0
  rw [List.pairwise_iff_getElem] at hpw
  have h17:∀ i₁ i₂:Fin L,i₁.val< i₂.val →
    Disjoint (qQ g₀ (reps i₁)) (qQ g₀ (reps i₂)):=fun i₁ i₂ hlt=>by
   have hd:=hpw i₁.val i₂.val i₁.isLt i₂.isLt hlt
   unfold qaj at hd
   rw [Finset.disjoint_left]
   intro x hx1 hx2
   by_cases h30:ctOf i₁=ctOf i₂
   ·rw [if_pos (show (orbits[i₁.val]).grCs.map List.length=(orbits[i₂.val]).grCs.map List.length from h30)] at hd
    rw [List.all_eq_true] at hd
    rw [qQ,mem_image] at hx1 hx2
    obtain ⟨h₁,hh1,rfl⟩:=hx1
    obtain ⟨h₂,hh2,hx2_eq⟩:=hx2
    let h:=h₂⁻¹*h₁
    have h32:h∈qA g₀:=by
     rw [qA,mem_filter] at hh1 hh2 ⊢
     refine ⟨mem_univ _,?_⟩
     have h40:h₂⁻¹*g₀=g₀*h₂⁻¹:=by
      calc h₂⁻¹*g₀=h₂⁻¹*(g₀*h₂)*h₂⁻¹:=by group
       _=h₂⁻¹*(h₂*g₀)*h₂⁻¹:=by rw [hh2.2]
       _=g₀*h₂⁻¹:=by group
     calc h*g₀=h₂⁻¹*(h₁*g₀):=by dsimp [h];group
      _=h₂⁻¹*(g₀*h₁):=by rw [hh1.2]
      _=(h₂⁻¹*g₀)*h₁:=by group
      _=(g₀*h₂⁻¹)*h₁:=by rw [h40]
      _=g₀*h:=by dsimp [h];group
    have h27:h∈centPerms:=by rw [← List.mem_toFinset,h37];exact h32
    have h41:=hd h h27
    simp only [Bool.not_eq_true'] at h41
    have h39:h*reps i₁=reps i₂*h:=by
     have:h₂*reps i₂*h₂⁻¹=h₁*reps i₁*h₁⁻¹:=hx2_eq
     calc h*reps i₁=h₂⁻¹*(h₁*reps i₁*h₁⁻¹)*h₁:=by dsimp [h];group
      _=h₂⁻¹*(h₂*reps i₂*h₂⁻¹)*h₁:=by rw [← this]
      _=reps i₂*h:=by dsimp [h];group
    have ht:(List.finRange m).all (fun x =>
      decide (h (zg ((List.finRange m).map (qm orbits[i₁.val].rCs)) x) =
       zg ((List.finRange m).map (qm orbits[i₂.val].rCs)) (h x)))=true:=by
     rw [List.all_eq_true]
     intro x _
     rw [wg,wg]
     exact decide_eq_true (congrArg (fun p:P m=>p x) h39)
    rw [ht] at h41;exact Bool.noConfusion h41
   ·have hc1:=vW hx1
    have hc2:=vW hx2
    have hEq:Multiset.ofList (ctOf i₁)=Multiset.ofList (ctOf i₂):=by
     rw [← h29 i₁,← h29 i₂,← hc1,hc2]
    exact wa (h18 i₁) (h18 i₂) h30 hEq
  intro i₁ i₂ hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  ·exact h17 i₁ i₂ hlt
  ·exact (h17 i₂ i₁ hgt).symm
 have h33:∀ i:Fin L,sz i≤ (qQ g₀ (reps i)).card:=fun i=>by
  have h:=h22 i
  unfold wK at h
  simp only [Bool.and_eq_true] at h
  have h48:sz i*(centPerms.filter (fun c =>
    (List.finRange m).all (fun x =>
     decide (c (zg ((List.finRange m).map (reps i)) x) =
      zg ((List.finRange m).map (reps i)) (c x))))).length≤ centG0 :=
   of_decide_eq_true h.2
  have h20:(qA g₀∩qA (reps i)).card =
    (centPerms.filter (fun c =>
     (List.finRange m).all (fun x =>
      decide (c (zg ((List.finRange m).map (reps i)) x) =
       zg ((List.finRange m).map (reps i)) (c x))))).length:=by
   rw [← List.toFinset_card_of_nodup (h31.filter _)]
   congr 1;ext c
   simp only [mem_inter,List.mem_toFinset,List.mem_filter,List.all_eq_true,← h37]
   rw [qA,mem_filter]
   constructor
   ·rintro ⟨hc1,_,hc2⟩
    refine ⟨hc1,fun x _=>?_⟩
    rw [wg,wg]
    exact decide_eq_true (congrArg (fun p:P m=>p x) hc2)
   ·rintro ⟨hc1,hc2⟩
    refine ⟨hc1,mem_univ _,Equiv.Perm.ext (fun x=>?_)⟩
    have hx:=hc2 x (List.mem_finRange x)
    rw [wg,wg] at hx
    exact of_decide_eq_true hx
  have h19:=qbj g₀ (reps i)
  rw [h7] at h19
  have h12:0< (qA g₀∩qA (reps i)).card :=
   card_pos.mpr ⟨1,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by group⟩,
    mem_filter.mpr ⟨mem_univ _,by group⟩⟩⟩
  rw [← h20] at h48
  exact Nat.le_of_mul_le_mul_right (by rw [h19];exact h48) h12
 have h42:(∑ i:Fin L,sz i)=(q3 g₀).card:=by
  rw [h25,← h26,← Fin.sum_ofFn]
  congr 1;apply List.ext_getElem (by simp [L]);intro i h1 h2;simp [sz]
 rw [qen g₀ reps sz ctOf distCt h43 h29 h18 h6' h10 h36 h38 h33 h42,h25]
 have h14:(∑ j:Fin K,
   (((∑ i∈Finset.univ.filter (fun i:Fin L=>ctOf i=distCt j),sz i:ℕ):ℝ)^2 *
    (qX m (distCt j):ℝ)))=(tr4Num:ℝ):=by
  have h35:∀ j:Fin K,
    (∑ i∈Finset.univ.filter (fun i:Fin L=>ctOf i=distCt j),sz i) =
     ((orbits.filter (fun o=>decide (o.grCs.map List.length=distCt j))).map (fun o=>o.sz)).sum:=by
   intro j
   have h49:((List.finRange L).filter (fun i=>decide (ctOf i=distCt j))).map (fun i=>orbits[i]) =
     orbits.filter (fun o=>decide (o.grCs.map List.length=distCt j)):=by
    have h45:(List.finRange L).map (fun i=>orbits[i])=orbits:=by
     apply List.ext_getElem (by simp [L]);intro i h1 h2;simp
    conv_rhs=>rw [← h45,List.filter_map]
    rfl
   rw [← h49,List.map_map]
   have h46:Finset.univ.filter (fun i:Fin L=>ctOf i=distCt j) =
     ((List.finRange L).filter (fun i=>decide (ctOf i=distCt j))).toFinset:=by
    ext i;simp
   rw [h46,List.sum_toFinset _ ((List.nodup_finRange L).filter _)]
   rfl
  have h47:(∑ j:Fin K,
    (∑ i∈Finset.univ.filter (fun i:Fin L=>ctOf i=distCt j),sz i)^2 *
     qX m (distCt j))=tr4Num:=by
   rw [← h24,← Fin.sum_ofFn]
   congr 1
   apply List.ext_getElem (by simp [K])
   intro j h1 h2
   simp only [List.getElem_ofFn,List.getElem_map]
   rw [h35 ⟨j,by simpa [K] using h1⟩]
   rfl
  rw [← h47,Nat.cast_sum]
  refine sum_congr rfl (fun j _=>by push_cast;rfl)
 rw [h14];ring
lemma vc {m:ℕ} {σ τ:P m} (h:σ.cycleType=τ.cycleType) :
  q1 σ=q1 τ:=by
 have hcc:q3 σ=q3 τ:=by
  ext x;simp only [q3,mem_filter,mem_univ,true_and,h]
 funext x;simp only [q1,hcc]
private def qin:List (zQ 10):=let o:=@Option.some ℕ;let z:Option ℕ:=none;[
 ⟨[[1,2],[3,4],[5,6],[7,8],[9,0]],[[0,8,6,4,2],[1,3,5,7,9]],384,[5],[0],[o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0]⟩,
 ⟨[[0,1],[3,4],[5,6],[7,8],[9,2]],[[2,8,6,4],[3,5,7,9]],240,[1,4],[0,2],[o 0,o 0,o 1,o 1,o 1,o 1,o 1,o 1,o 1,o 1]⟩,
 ⟨[[1,2],[3,0],[5,6],[7,8],[9,4]],[[0,2],[1,3],[4,8,6],[5,7,9]],160,[2,3],[0,4],[o 0,o 0,o 0,o 0,o 1,o 1,o 1,o 1,o 1,o 1]⟩,
 ⟨[[0,1],[2,3],[5,6],[7,8],[9,4]],[[4,8,6],[5,7,9]],80,[1,1,3],[0,2,4],[o 0,o 0,o 1,o 1,o 2,o 2,o 2,o 2,o 2,o 2]⟩,
 ⟨[[0,1],[3,4],[5,2],[7,8],[9,6]],[[2,4],[3,5],[6,8],[7,9]],60,[1,2,2],[0,2,6],[o 0,o 0,o 1,o 1,o 1,o 1,o 2,o 2,o 2,o 2]⟩,
 ⟨[[0,1],[2,3],[4,5],[7,8],[9,6]],[[6,8],[7,9]],20,[1,1,1,2],[0,2,4,6],[o 0,o 0,o 1,o 1,o 2,o 2,o 3,o 3,o 3,o 3]⟩,
 ⟨[[0,1],[2,3],[4,5],[6,7],[8,9]],[],1,[1,1,1,1,1],[0,2,4,6,8],[o 0,o 0,o 1,o 1,o 2,o 2,o 3,o 3,o 4,o 4]⟩]
lemma qkd (σ:P 10) (hct:σ.cycleType=Multiset.ofList [2,2,2,2,2]) :
  ((Nat.factorial 10:ℝ)*∑ x:P 10,(∑ r:P 10,q1 σ r*q1 σ (r⁻¹*x))^2) =
   (26208000:ℝ)/((945:ℝ)^2):=by
 let g0Cs:List (List (Fin 10)):=[[0,1],[2,3],[4,5],[6,7],[8,9]]
 have h0:vI g0Cs=true:=by decide
 have h4:(qm g0Cs).cycleType=Multiset.ofList [2,2,2,2,2]:=by
  obtain ⟨h1,h2,h3⟩:=vh h0
  exact qN g0Cs h1 h2 h3
 rw [vc (hct.trans h4.symm)]
 exact za g0Cs false 0 qin 945 3840 26208000
  h0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private def qio:List (zQ 12):=let o:=@Option.some ℕ;let z:Option ℕ:=none;[
 ⟨[[1,2],[3,4],[5,6],[7,8],[9,10],[11,0]],[[0,10,8,6,4,2],[1,3,5,7,9,11]],3840,[6],[0],[o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0]⟩,
 ⟨[[0,1],[3,4],[5,6],[7,8],[9,10],[11,2]],[[2,10,8,6,4],[3,5,7,9,11]],2304,[1,5],[0,2],[o 0,o 0,o 1,o 1,o 1,o 1,o 1,o 1,o 1,o 1,o 1,o 1]⟩,
 ⟨[[1,2],[3,0],[5,6],[7,8],[9,10],[11,4]],[[0,2],[1,3],[4,10,8,6],[5,7,9,11]],1440,[2,4],[0,4],[o 0,o 0,o 0,o 0,o 1,o 1,o 1,o 1,o 1,o 1,o 1,o 1]⟩,
 ⟨[[0,1],[2,3],[5,6],[7,8],[9,10],[11,4]],[[4,10,8,6],[5,7,9,11]],720,[1,1,4],[0,2,4],[o 0,o 0,o 1,o 1,o 2,o 2,o 2,o 2,o 2,o 2,o 2,o 2]⟩,
 ⟨[[1,2],[3,4],[5,0],[7,8],[9,10],[11,6]],[[0,4,2],[1,3,5],[6,10,8],[7,9,11]],640,[3,3],[0,6],[o 0,o 0,o 0,o 0,o 0,o 0,o 1,o 1,o 1,o 1,o 1,o 1]⟩,
 ⟨[[0,1],[3,4],[5,2],[7,8],[9,10],[11,6]],[[2,4],[3,5],[6,10,8],[7,9,11]],960,[1,2,3],[0,2,6],[o 0,o 0,o 1,o 1,o 1,o 1,o 2,o 2,o 2,o 2,o 2,o 2]⟩,
 ⟨[[0,1],[2,3],[4,5],[7,8],[9,10],[11,6]],[[6,10,8],[7,9,11]],160,[1,1,1,3],[0,2,4,6],[o 0,o 0,o 1,o 1,o 2,o 2,o 3,o 3,o 3,o 3,o 3,o 3]⟩,
 ⟨[[1,2],[3,0],[5,6],[7,4],[9,10],[11,8]],[[0,2],[1,3],[4,6],[5,7],[8,10],[9,11]],120,[2,2,2],[0,4,8],[o 0,o 0,o 0,o 0,o 1,o 1,o 1,o 1,o 2,o 2,o 2,o 2]⟩,
 ⟨[[0,1],[2,3],[5,6],[7,4],[9,10],[11,8]],[[4,6],[5,7],[8,10],[9,11]],180,[1,1,2,2],[0,2,4,8],[o 0,o 0,o 1,o 1,o 2,o 2,o 2,o 2,o 3,o 3,o 3,o 3]⟩,
 ⟨[[0,1],[2,3],[4,5],[6,7],[9,10],[11,8]],[[8,10],[9,11]],30,[1,1,1,1,2],[0,2,4,6,8],[o 0,o 0,o 1,o 1,o 2,o 2,o 3,o 3,o 4,o 4,o 4,o 4]⟩,
 ⟨[[0,1],[2,3],[4,5],[6,7],[8,9],[10,11]],[],1,[1,1,1,1,1,1],[0,2,4,6,8,10],[o 0,o 0,o 1,o 1,o 2,o 2,o 3,o 3,o 4,o 4,o 5,o 5]⟩]
lemma qke (σ:P 12) (hct:σ.cycleType=Multiset.ofList [2,2,2,2,2,2]) :
  ((Nat.factorial 12:ℝ)*∑ x:P 12,(∑ r:P 12,q1 σ r*q1 σ (r⁻¹*x))^2) =
   (5646412800:ℝ)/((10395:ℝ)^2):=by
 let g0Cs:List (List (Fin 12)):=[[0,1],[2,3],[4,5],[6,7],[8,9],[10,11]]
 have h0:vI g0Cs=true:=by decide
 have h4:(qm g0Cs).cycleType=Multiset.ofList [2,2,2,2,2,2]:=by
  obtain ⟨h1,h2,h3⟩:=vh h0
  exact qN g0Cs h1 h2 h3
 rw [vc (hct.trans h4.symm)]
 exact za g0Cs false 0 qio 10395 46080 5646412800
  h0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private def qip:List (zQ 14):=let o:=@Option.some ℕ;let z:Option ℕ:=none;[
 ⟨[[1,2],[3,4],[5,6],[7,8],[9,10],[11,12],[13,0]],[[0,12,10,8,6,4,2],[1,3,5,7,9,11,13]],46080,[7],[0],[o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0]⟩,
 ⟨[[0,1],[3,4],[5,6],[7,8],[9,10],[11,12],[13,2]],[[2,12,10,8,6,4],[3,5,7,9,11,13]],26880,[1,6],[0,2],[o 0,o 0,o 1,o 1,o 1,o 1,o 1,o 1,o 1,o 1,o 1,o 1,o 1,o 1]⟩,
 ⟨[[1,2],[3,0],[5,6],[7,8],[9,10],[11,12],[13,4]],[[0,2],[1,3],[4,12,10,8,6],[5,7,9,11,13]],16128,[2,5],[0,4],[o 0,o 0,o 0,o 0,o 1,o 1,o 1,o 1,o 1,o 1,o 1,o 1,o 1,o 1]⟩,
 ⟨[[0,1],[2,3],[5,6],[7,8],[9,10],[11,12],[13,4]],[[4,12,10,8,6],[5,7,9,11,13]],8064,[1,1,5],[0,2,4],[o 0,o 0,o 1,o 1,o 2,o 2,o 2,o 2,o 2,o 2,o 2,o 2,o 2,o 2]⟩,
 ⟨[[1,2],[3,4],[5,0],[7,8],[9,10],[11,12],[13,6]],[[0,4,2],[1,3,5],[6,12,10,8],[7,9,11,13]],13440,[3,4],[0,6],[o 0,o 0,o 0,o 0,o 0,o 0,o 1,o 1,o 1,o 1,o 1,o 1,o 1,o 1]⟩,
 ⟨[[0,1],[3,4],[5,2],[7,8],[9,10],[11,12],[13,6]],[[2,4],[3,5],[6,12,10,8],[7,9,11,13]],10080,[1,2,4],[0,2,6],[o 0,o 0,o 1,o 1,o 1,o 1,o 2,o 2,o 2,o 2,o 2,o 2,o 2,o 2]⟩,
 ⟨[[0,1],[2,3],[4,5],[7,8],[9,10],[11,12],[13,6]],[[6,12,10,8],[7,9,11,13]],1680,[1,1,1,4],[0,2,4,6],[o 0,o 0,o 1,o 1,o 2,o 2,o 3,o 3,o 3,o 3,o 3,o 3,o 3,o 3]⟩,
 ⟨[[0,1],[3,4],[5,6],[7,2],[9,10],[11,12],[13,8]],[[2,6,4],[3,5,7],[8,12,10],[9,11,13]],4480,[1,3,3],[0,2,8],[o 0,o 0,o 1,o 1,o 1,o 1,o 1,o 1,o 2,o 2,o 2,o 2,o 2,o 2]⟩,
 ⟨[[1,2],[3,0],[5,6],[7,4],[9,10],[11,12],[13,8]],[[0,2],[1,3],[4,6],[5,7],[8,12,10],[9,11,13]],3360,[2,2,3],[0,4,8],[o 0,o 0,o 0,o 0,o 1,o 1,o 1,o 1,o 2,o 2,o 2,o 2,o 2,o 2]⟩,
 ⟨[[0,1],[2,3],[5,6],[7,4],[9,10],[11,12],[13,8]],[[4,6],[5,7],[8,12,10],[9,11,13]],3360,[1,1,2,3],[0,2,4,8],[o 0,o 0,o 1,o 1,o 2,o 2,o 2,o 2,o 3,o 3,o 3,o 3,o 3,o 3]⟩,
 ⟨[[0,1],[2,3],[4,5],[6,7],[9,10],[11,12],[13,8]],[[8,12,10],[9,11,13]],280,[1,1,1,1,3],[0,2,4,6,8],[o 0,o 0,o 1,o 1,o 2,o 2,o 3,o 3,o 4,o 4,o 4,o 4,o 4,o 4]⟩,
 ⟨[[0,1],[3,4],[5,2],[7,8],[9,6],[11,12],[13,10]],[[2,4],[3,5],[6,8],[7,9],[10,12],[11,13]],840,[1,2,2,2],[0,2,6,10],[o 0,o 0,o 1,o 1,o 1,o 1,o 2,o 2,o 2,o 2,o 3,o 3,o 3,o 3]⟩,
 ⟨[[0,1],[2,3],[4,5],[7,8],[9,6],[11,12],[13,10]],[[6,8],[7,9],[10,12],[11,13]],420,[1,1,1,2,2],[0,2,4,6,10],[o 0,o 0,o 1,o 1,o 2,o 2,o 3,o 3,o 3,o 3,o 4,o 4,o 4,o 4]⟩,
 ⟨[[0,1],[2,3],[4,5],[6,7],[8,9],[11,12],[13,10]],[[10,12],[11,13]],42,[1,1,1,1,1,2],[0,2,4,6,8,10],[o 0,o 0,o 1,o 1,o 2,o 2,o 3,o 3,o 4,o 4,o 5,o 5,o 5,o 5]⟩,
 ⟨[[0,1],[2,3],[4,5],[6,7],[8,9],[10,11],[12,13]],[],1,[1,1,1,1,1,1,1],[0,2,4,6,8,10,12],[o 0,o 0,o 1,o 1,o 2,o 2,o 3,o 3,o 4,o 4,o 5,o 5,o 6,o 6]⟩]
set_option maxRecDepth 4096 in
lemma qkf (σ:P 14) (hct:σ.cycleType=Multiset.ofList [2,2,2,2,2,2,2]) :
  ((Nat.factorial 14:ℝ)*∑ x:P 14,(∑ r:P 14,q1 σ r*q1 σ (r⁻¹*x))^2) =
   (1219480012800:ℝ)/((135135:ℝ)^2):=by
 let g0Cs:List (List (Fin 14)):=[[0,1],[2,3],[4,5],[6,7],[8,9],[10,11],[12,13]]
 have h0:vI g0Cs=true:=by decide
 have h4:(qm g0Cs).cycleType=Multiset.ofList [2,2,2,2,2,2,2]:=by
  obtain ⟨h1,h2,h3⟩:=vh h0
  exact qN g0Cs h1 h2 h3
 rw [vc (hct.trans h4.symm)]
 exact za g0Cs false 0 qip 135135 645120 1219480012800
  h0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private def qiq:List (zQ 7):=let o:=@Option.some ℕ;let z:Option ℕ:=none;[
 ⟨[[1,2],[3,4],[5,0]],[[0,4,2],[1,3,5]],8,[3],[0],[o 0,o 0,o 0,o 0,o 0,o 0,z]⟩,
 ⟨[[0,1],[3,4],[5,2]],[[2,4],[3,5]],6,[1,2],[0,2],[o 0,o 0,o 1,o 1,o 1,o 1,z]⟩,
 ⟨[[0,1],[2,3],[4,5]],[],1,[1,1,1],[0,2,4],[o 0,o 0,o 1,o 1,o 2,o 2,z]⟩,
 ⟨[[6,0],[3,4],[5,2]],[[2,4],[3,5],[0,6,1]],12,[2],[2],[z,z,o 0,o 0,o 0,o 0,z]⟩,
 ⟨[[6,0],[2,3],[4,5]],[[0,6,1]],6,[1,1],[2,4],[z,z,o 0,o 0,o 1,o 1,z]⟩,
 ⟨[[6,0],[1,2],[4,5]],[[0,6,1,3,2]],24,[1],[4],[z,z,z,z,o 0,o 0,z]⟩,
 ⟨[[6,0],[1,2],[3,4]],[[0,6,1,3,5,4,2]],48,[],[],[z,z,z,z,z,z,z]⟩]
lemma qkg (σ:P 7) (hct:σ.cycleType=Multiset.ofList [2,2,2]) :
  ((Nat.factorial 7:ℝ)*∑ x:P 7,(∑ r:P 7,q1 σ r*q1 σ (r⁻¹*x))^2) =
   (35856:ℝ)/((105:ℝ)^2):=by
 let g0Cs:List (List (Fin 7)):=[[0,1],[2,3],[4,5]]
 have h0:vI g0Cs=true:=by decide
 have h4:(qm g0Cs).cycleType=Multiset.ofList [2,2,2]:=by
  obtain ⟨h1,h2,h3⟩:=vh h0
  exact qN g0Cs h1 h2 h3
 rw [vc (hct.trans h4.symm)]
 exact za g0Cs true 6 qiq 105 48 35856
  h0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private def qir:List (zQ 9):=let o:=@Option.some ℕ;let z:Option ℕ:=none;[
 ⟨[[1,2],[3,4],[5,6],[7,0]],[[0,6,4,2],[1,3,5,7]],48,[4],[0],[o 0,o 0,o 0,o 0,o 0,o 0,o 0,o 0,z]⟩,
 ⟨[[0,1],[3,4],[5,6],[7,2]],[[2,6,4],[3,5,7]],32,[1,3],[0,2],[o 0,o 0,o 1,o 1,o 1,o 1,o 1,o 1,z]⟩,
 ⟨[[1,2],[3,0],[5,6],[7,4]],[[0,2],[1,3],[4,6],[5,7]],12,[2,2],[0,4],[o 0,o 0,o 0,o 0,o 1,o 1,o 1,o 1,z]⟩,
 ⟨[[0,1],[2,3],[5,6],[7,4]],[[4,6],[5,7]],12,[1,1,2],[0,2,4],[o 0,o 0,o 1,o 1,o 2,o 2,o 2,o 2,z]⟩,
 ⟨[[0,1],[2,3],[4,5],[6,7]],[],1,[1,1,1,1],[0,2,4,6],[o 0,o 0,o 1,o 1,o 2,o 2,o 3,o 3,z]⟩,
 ⟨[[8,0],[3,4],[5,6],[7,2]],[[0,8,1],[2,6,4],[3,5,7]],64,[3],[2],[z,z,o 0,o 0,o 0,o 0,o 0,o 0,z]⟩,
 ⟨[[8,0],[2,3],[5,6],[7,4]],[[4,6],[5,7],[0,8,1]],48,[1,2],[2,4],[z,z,o 0,o 0,o 1,o 1,o 1,o 1,z]⟩,
 ⟨[[8,0],[2,3],[4,5],[6,7]],[[0,8,1]],8,[1,1,1],[2,4,6],[z,z,o 0,o 0,o 1,o 1,o 2,o 2,z]⟩,
 ⟨[[8,0],[1,2],[5,6],[7,4]],[[4,6],[5,7],[0,8,1,3,2]],96,[2],[4],[z,z,z,z,o 0,o 0,o 0,o 0,z]⟩,
 ⟨[[8,0],[1,2],[4,5],[6,7]],[[0,8,1,3,2]],48,[1,1],[4,6],[z,z,z,z,o 0,o 0,o 1,o 1,z]⟩,
 ⟨[[8,0],[1,2],[3,4],[6,7]],[[0,8,1,3,5,4,2]],192,[1],[6],[z,z,z,z,z,z,o 0,o 0,z]⟩,
 ⟨[[8,0],[1,2],[3,4],[5,6]],[[0,8,1,3,5,7,6,4,2]],384,[],[],[z,z,z,z,z,z,z,z,z]⟩]
lemma qis (σ:P 9) (hct:σ.cycleType=Multiset.ofList [2,2,2,2]) :
  ((Nat.factorial 9:ℝ)*∑ x:P 9,(∑ r:P 9,q1 σ r*q1 σ (r⁻¹*x))^2) =
   (4141440:ℝ)/((945:ℝ)^2):=by
 let g0Cs:List (List (Fin 9)):=[[0,1],[2,3],[4,5],[6,7]]
 have h0:vI g0Cs=true:=by decide
 have h4:(qm g0Cs).cycleType=Multiset.ofList [2,2,2,2]:=by
  obtain ⟨h1,h2,h3⟩:=vh h0
  exact qN g0Cs h1 h2 h3
 rw [vc (hct.trans h4.symm)]
 exact za g0Cs true 8 qir 945 384 4141440
  h0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private def qjx (a b c:Fin 3) (p:P 3):P 9 :=
 let s:Fin 3→ Fin 3:=fun q=>if q.val=0 then a else if q.val=1 then b else c
 {
  toFun:=fun x =>
   let q:Fin 3:=⟨x.val/3,by omega⟩
   let r:Fin 3:=⟨x.val % 3,by omega⟩
   ⟨3*(p q).val+(r.val+(s q).val) % 3,by have:=(p q).isLt;omega⟩
  invFun:=fun y =>
   let q':Fin 3:=⟨y.val/3,by omega⟩
   let r':Fin 3:=⟨y.val % 3,by omega⟩
   let q:=p.symm q'
   ⟨3*q.val+(r'.val+3 - (s q).val) % 3,by have:=q.isLt;omega⟩
  left_inv:=fun x=>by
   apply Fin.ext;dsimp only
   have hq:(3*(p ⟨x.val/3,by omega⟩).val+(x.val % 3+(s ⟨x.val/3,by omega⟩).val) % 3)/3=(p ⟨x.val/3,by omega⟩).val:=by omega
   have hr:(3*(p ⟨x.val/3,by omega⟩).val+(x.val % 3+(s ⟨x.val/3,by omega⟩).val) % 3) % 3=(x.val % 3+(s ⟨x.val/3,by omega⟩).val) % 3:=by omega
   have h0:p.symm ⟨(3*(p ⟨x.val/3,by omega⟩).val+(x.val % 3+(s ⟨x.val/3,by omega⟩).val) % 3)/3,by omega⟩=⟨x.val/3,by omega⟩:=by
    have:(⟨(3*(p ⟨x.val/3,by omega⟩).val+(x.val % 3+(s ⟨x.val/3,by omega⟩).val) % 3)/3,by omega⟩:Fin 3)=p ⟨x.val/3,by omega⟩:=Fin.ext hq
    rw [this,Equiv.symm_apply_apply]
   rw [h0,hr];dsimp only;have hs:=(s ⟨x.val/3,by omega⟩).isLt;omega
  right_inv:=fun y=>by
   apply Fin.ext;dsimp only
   set q:=p.symm ⟨y.val/3,by omega⟩
   have hq:(3*q.val+(y.val % 3+3 - (s q).val) % 3)/3=q.val:=by omega
   have hr:(3*q.val+(y.val % 3+3 - (s q).val) % 3) % 3=(y.val % 3+3 - (s q).val) % 3:=by omega
   have hpf:p ⟨(3*q.val+(y.val % 3+3 - (s q).val) % 3)/3,by omega⟩=⟨y.val/3,by omega⟩:=by
    have:(⟨(3*q.val+(y.val % 3+3 - (s q).val) % 3)/3,by omega⟩:Fin 3)=q:=Fin.ext hq
    rw [this];exact Equiv.apply_symm_apply p _
   have hsq:(⟨(3*q.val+(y.val % 3+3 - (s q).val) % 3)/3,by omega⟩:Fin 3)=q:=Fin.ext hq
   rw [hpf,hsq,hr];dsimp only;have hs:=(s q).isLt;omega }
private def qlb:List (P 3) :=
 [1,Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2,Equiv.swap 0 1*Equiv.swap 1 2,Equiv.swap 1 2*Equiv.swap 0 1]
private def qbe:List (P 9) :=
 qlb.flatMap fun p=>(List.finRange 3).flatMap fun a=>(List.finRange 3).flatMap fun b=>(List.finRange 3).map fun c=>qjx a b c p
private def qcq:List (qez 9):=[
 ⟨[[0,1,2],[3,4,5],[6,7,8]],[[0,2,1],[3,5,4],[6,8,7]],1⟩,
 ⟨[[0,1,2],[3,4,5],[6,8,7]],[[0,2,1],[3,5,4]],3⟩,
 ⟨[[0,1,2],[3,4,6],[5,7,8]],[[0,2,1],[3,5,8],[4,7,6]],27⟩,
 ⟨[[0,1,2],[3,4,6],[5,8,7]],[[0,2,1],[3,5,6,4,7]],54⟩,
 ⟨[[0,1,2],[3,5,4],[6,8,7]],[[0,2,1]],3⟩,
 ⟨[[0,1,2],[3,5,7],[4,6,8]],[[4,7],[5,8],[0,2,1]],27⟩,
 ⟨[[0,1,3],[2,4,5],[6,8,7]],[[0,2,5],[1,4,3]],27⟩,
 ⟨[[0,1,3],[2,4,6],[5,7,8]],[[0,2,5,8,3,1,4,7,6]],162⟩,
 ⟨[[0,1,3],[2,4,6],[5,8,7]],[[0,2,5,6],[1,4,7,3]],162⟩,
 ⟨[[0,1,3],[2,5,4],[6,8,7]],[[0,2,3,1,4]],54⟩,
 ⟨[[0,1,3],[2,5,7],[4,6,8]],[[5,8],[0,2,3,1,4,7]],162⟩,
 ⟨[[0,1,3],[2,5,8],[4,6,7]],[[0,2,3,1,4,7,5,6,8]],162⟩,
 ⟨[[0,1,3],[2,6,4],[5,8,7]],[[5,6],[0,2,7,3,1,4]],162⟩,
 ⟨[[0,1,3],[2,6,8],[4,5,7]],[[1,4,3],[0,2,7,5,8]],162⟩,
 ⟨[[0,1,3],[2,6,7],[4,5,8]],[[0,2,7],[1,4,3],[5,6,8]],54⟩,
 ⟨[[0,1,3],[2,6,8],[4,7,5]],[[0,2,7,3,1,4,8]],162⟩,
 ⟨[[0,1,3],[2,6,5],[4,8,7]],[[0,2,7,5],[1,4,6,3]],162⟩,
 ⟨[[0,2,1],[3,5,4],[6,8,7]],[],1⟩,
 ⟨[[0,2,1],[3,5,7],[4,6,8]],[[4,7],[5,8]],27⟩,
 ⟨[[0,2,4],[1,3,6],[5,8,7]],[[1,4],[3,7],[2,5,6]],162⟩,
 ⟨[[0,2,5],[1,3,6],[4,8,7]],[[1,4,6,2,3,7,5]],162⟩,
 ⟨[[0,2,6],[1,3,5],[4,8,7]],[[1,4,6],[2,7,5]],54⟩,
 ⟨[[0,3,6],[1,4,7],[2,5,8]],[[0,4,8],[1,5,6],[2,3,7]],18⟩,
 ⟨[[0,3,6],[1,4,8],[2,5,7]],[[0,4,6,1,5,8,2,3,7]],54⟩,
 ⟨[[0,3,7],[1,4,8],[2,6,5]],[[0,4,6,3,8,2,7,1,5]],54⟩,
 ⟨[[0,3,8],[1,4,7],[2,6,5]],[[2,7],[3,6],[0,4,8,1,5]],162⟩
]
set_option maxRecDepth 4096 in
lemma qkh (σ:P 9) (hct:σ.cycleType=Multiset.ofList [3,3,3]) :
  ((Nat.factorial 9:ℝ)*∑ x:P 9,(∑ r:P 9,q1 σ r*q1 σ (r⁻¹*x))^2) =
   (15046560:ℝ)/((2240:ℝ)^2):=by
 let g0Cs:List (List (Fin 9)):=[[0,1,2],[3,4,5],[6,7,8]]
 have h0:vI g0Cs=true:=by decide
 have h8:(qm g0Cs).cycleType=Multiset.ofList [3,3,3]:=by
  obtain ⟨h1,h2,h3⟩:=vh h0
  exact qN g0Cs h1 h2 h3
 rw [vc (hct.trans h8.symm)]
 have h1:162=qX 9 (g0Cs.map List.length):=by decide
 have h2:2240*162=Nat.factorial 9:=by decide
 have h3:qbe.length=162:=by decide
 have h4:wZ (fun a b=>!qbd a b) qbe=true:=by decide
 have h5:qbe.all (fun h=>qbd (h*qm g0Cs) (qm g0Cs*h))=true:=by decide
 have h6:qcq.all (wK (qm g0Cs) (g0Cs.map List.length) 162 qbe)=true:=by decide
 have h7:wZ (qaj qbe) qcq=true:=by decide
 exact qim g0Cs qbe qcq [[],[2,2],[2,2,3],[2,2,5],[2,6],[3],[3,3],[3,3,3],[3,5],[4,4],[5],[7],[9]] 2240 162 15046560
  h0 h1 h2 h3 h4 h5 h6 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
end Mod6Tr4
namespace Mod6DP
open Finset (sum_congr mem_filter mem_univ sum_comm mul_sum sum_mul sum_add_distrib sum_sub_distrib card_pos sum_const sum_ite sum_filter sum_bij card_bij sum_le_sum mem_image mem_inter univ_inter filter_mem_eq_inter card_univ sum_neg_distrib sum_div sum_eq_single sum_subset sum_singleton mem_singleton card_filter)
open scoped BigOperators
open H1Proof Mod6Tr4
open Mod4 (dimBound)
def wF:ℕ→ ℕ→ ℕ→ List (List ℕ)
 | 0,_,_=>[]
 | fuel+1,rem,p =>
  if rem=0 then [[]]
  else if p=0∨rem< p then []
  else (wF fuel (rem - p) p).map (p::·)++wF fuel rem (p+1)
def vJ (rem p:ℕ):List (List ℕ):=wF (2*rem+1) rem p
private def qlc:List (List ℕ × ℕ × ℕ × ℕ):=[([2,3],4000,0,0),([5],3465,0,0)]
private def qld:List (List ℕ × ℕ × ℕ × ℕ):=[([2,2,2],13565,0,0),([2,4],4899,0,0),([3,3],8000,0,0),([6],4000,0,0)]
private def qle:List (List ℕ × ℕ × ℕ × ℕ):=[([2,2,3],3351,0,0),([2,5],2021,0,0),([3,4],2259,0,0),([7],1667,0,0)]
private def qlf:List (List ℕ × ℕ × ℕ × ℕ):=[([2,2,2,2],13961,0,0),([2,2,4],3913,0,0),([2,3,3],4165,0,0),([2,6],2259,0,0),([3,5],2576,0,0),([4,4],3913,0,0),([8],1750,0,0)]
private def qlg:List (List ℕ × ℕ × ℕ × ℕ):=[([2,2,2,3],3875,2,2),([2,2,5],2284,0,0),([2,3,4],1738,0,0),([2,7],1284,0,0),([3,3,3],1924,1,0),([3,6],1482,0,0),([4,5],1572,0,0),([9],1250,0,0)]
private def qkr:List (List ℕ × ℕ × ℕ × ℕ):=[([2,2,2,2,2],4322,1,0),([2,2,2,4],4419,2,2),([2,2,3,3],3970,2,3),([2,2,6],2423,0,0),([2,3,5],1890,0,0),([2,4,4],2813,0,0),([2,8],1337,0,0),([3,3,4],2878,2,3),([3,7],1557,0,0),([4,6],1676,0,0),([5,5],2475,0,0),([10],1112,0,0)]
private def qks:List (List ℕ × ℕ × ℕ × ℕ):=[([2,2,2,2,3],4197,2,2),([2,2,2,5],2606,2,2),([2,2,3,4],2060,2,2),([2,2,7],1606,2,2),([2,3,3,3],2246,2,2),([2,3,6],1326,0,0),([2,4,5],1402,0,0),([2,9],1000,0,0),([3,3,5],2133,0,0),([3,4,4],2204,0,0),([3,8],1067,0,0),([4,7],1159,0,0),([5,6],1203,0,0),([11],1000,0,0)]
private def qkt:List (List ℕ × ℕ × ℕ × ℕ):=[([2,2,2,2,2,2],3624,1,0),([2,2,2,2,4],4681,2,2),([2,2,2,3,3],4196,2,3),([2,2,2,6],2685,2,2),([2,2,3,5],2012,0,0),([2,2,4,4],2952,0,0),([2,2,8],1459,0,0),([2,3,3,4],2059,2,3),([2,3,7],1172,0,0),([2,4,6],1256,0,0),([2,5,5],1834,0,0),([2,10],910,0,0),([3,3,3,3],2245,2,3),([3,3,6],1803,2,3),([3,4,5],1411,0,0),([3,9],926,0,0),([4,4,4],3620,0,0),([4,8],1015,0,0),([5,7],1064,0,0),([6,6],1550,0,0),([12],910,0,0)]
private def qku:List (List ℕ × ℕ × ℕ × ℕ):=[([2,2,2,2,2,3],4415,2,2),([2,2,2,2,5],2824,2,2),([2,2,2,3,4],2278,2,2),([2,2,2,7],1824,2,2),([2,2,3,3,3],2464,2,2),([2,2,3,6],1544,2,2),([2,2,4,5],1620,2,2),([2,2,9],1218,2,2),([2,3,3,5],2053,0,0),([2,3,4,4],2046,2,4),([2,3,8],1044,0,0),([2,4,7],1131,0,0),([2,5,6],1172,0,0),([2,11],834,0,0),([3,3,3,4],2232,2,4),([3,3,7],1714,0,0),([3,4,6],1288,0,0),([3,5,5],1872,0,0),([3,10],834,0,0),([4,4,5],1880,2,4),([4,9],898,0,0),([5,8],949,0,0),([6,7],974,0,0),([13],834,0,0)]
private def qkv:List (List ℕ × ℕ × ℕ × ℕ):=[([2,2,2,2,2,2,2],3234,1,0),([2,2,2,2,2,4],4582,2,4),([2,2,2,2,3,3],4380,2,2),([2,2,2,2,6],2869,2,2),([2,2,2,3,5],2196,2,2),([2,2,2,4,4],3136,2,2),([2,2,2,8],1643,2,2),([2,2,3,3,4],2243,2,2),([2,2,3,7],1356,2,2),([2,2,4,6],1440,2,2),([2,2,5,5],2018,2,2),([2,2,10],1094,2,2),([2,3,3,3,3],2429,2,2),([2,3,3,6],1551,2,3),([2,3,4,5],1411,0,0),([2,3,9],937,0,0),([2,4,4,4],3073,2,4),([2,4,8],1023,0,0),([2,5,7],1071,0,0),([2,6,6],1548,0,0),([2,12],770,0,0),([3,3,3,5],2215,2,5),([3,3,4,4],2429,2,3),([3,3,8],1292,2,3),([3,4,7],1177,0,0),([3,5,6],1219,0,0),([3,11],770,0,0),([4,4,6],1791,0,0),([4,5,5],1828,0,0),([4,10],801,0,0),([5,9],852,0,0),([6,8],881,0,0),([7,7],1273,0,0),([14],770,0,0)]
private def qkw:List (List ℕ × ℕ × ℕ × ℕ):=[([2,2,2,2,2,2,3],3817,2,3),([2,2,2,2,2,5],2982,2,2),([2,2,2,2,3,4],2436,2,2),([2,2,2,2,7],1982,2,2),([2,2,2,3,3,3],2622,2,2),([2,2,2,3,6],1702,2,2),([2,2,2,4,5],1778,2,2),([2,2,2,9],1376,2,2),([2,2,3,3,5],2205,2,3),([2,2,3,4,4],2204,2,2),([2,2,3,8],1202,2,2),([2,2,4,7],1289,2,2),([2,2,5,6],1330,2,2),([2,2,11],992,2,2),([2,3,3,3,4],2252,2,3),([2,3,3,7],1365,2,3),([2,3,4,6],1325,0,0),([2,3,5,5],1919,0,0),([2,3,10],847,0,0),([2,4,4,5],1625,2,4),([2,4,9],930,0,0),([2,5,8],982,0,0),([2,6,7],1007,0,0),([2,13],715,0,0),([3,3,3,3,3],2438,2,3),([3,3,3,6],1996,2,3),([3,3,4,5],1604,2,3),([3,3,9],1119,2,3),([3,4,4,4],2427,2,4),([3,4,8],1078,0,0),([3,5,7],1128,0,0),([3,6,6],1626,0,0),([3,12],715,0,0),([4,4,7],1382,2,4),([4,5,6],1207,0,0),([4,11],721,0,0),([5,5,5],2724,2,5),([5,10],770,0,0),([6,9],802,0,0),([7,8],817,0,0),([15],715,0,0)]
private def qkx:List (List ℕ × ℕ × ℕ × ℕ):=[([2,2,2,2,2,2,2,2],3370,2,2),([2,2,2,2,2,2,4],3817,2,4),([2,2,2,2,2,3,3],4516,2,2),([2,2,2,2,2,6],3005,2,2),([2,2,2,2,3,5],2332,2,2),([2,2,2,2,4,4],3272,2,2),([2,2,2,2,8],1779,2,2),([2,2,2,3,3,4],2379,2,2),([2,2,2,3,7],1492,2,2),([2,2,2,4,6],1576,2,2),([2,2,2,5,5],2154,2,2),([2,2,2,10],1230,2,2),([2,2,3,3,3,3],2565,2,2),([2,2,3,3,6],1687,2,2),([2,2,3,4,5],1547,2,2),([2,2,3,9],1073,2,2),([2,2,4,4,4],3145,2,4),([2,2,4,8],1159,2,2),([2,2,5,7],1207,2,2),([2,2,6,6],1684,2,2),([2,2,12],906,2,2),([2,3,3,3,5],2220,2,3),([2,3,3,4,4],2213,2,3),([2,3,3,8],1211,2,3),([2,3,4,7],1239,0,0),([2,3,5,6],1283,0,0),([2,3,11],770,0,0),([2,4,4,6],1449,2,4),([2,4,5,5],1618,2,5),([2,4,10],850,0,0),([2,5,9],903,0,0),([2,6,8],933,0,0),([2,7,7],1340,0,0),([2,14],667,0,0),([3,3,3,3,4],2399,2,3),([3,3,3,7],1881,2,3),([3,3,4,6],1455,2,3),([3,3,5,5],2039,2,3),([3,3,10],1001,2,3),([3,4,4,5],1604,2,4),([3,4,9],990,0,0),([3,5,8],1045,0,0),([3,6,7],1071,0,0),([3,13],667,0,0),([4,4,4,4],3813,2,4),([4,4,8],1208,2,4),([4,5,7],1130,0,0),([4,6,6],1627,0,0),([4,12],667,0,0),([5,5,6],1419,2,5),([5,11],701,0,0),([6,10],733,0,0),([7,9],751,0,0),([8,8],1080,0,0),([16],667,0,0)]
private def qky:List (List ℕ × ℕ × ℕ × ℕ):=[([2,2,2,2,2,2,2,3],3380,2,3),([2,2,2,2,2,2,5],3101,2,2),([2,2,2,2,2,3,4],2555,2,2),([2,2,2,2,2,7],2101,2,2),([2,2,2,2,3,3,3],2741,2,2),([2,2,2,2,3,6],1821,2,2),([2,2,2,2,4,5],1897,2,2),([2,2,2,2,9],1495,2,2),([2,2,2,3,3,5],2324,2,2),([2,2,2,3,4,4],2323,2,2),([2,2,2,3,8],1321,2,2),([2,2,2,4,7],1408,2,2),([2,2,2,5,6],1449,2,2),([2,2,2,11],1111,2,2),([2,2,3,3,3,4],2371,2,2),([2,2,3,3,7],1484,2,2),([2,2,3,4,6],1444,2,2),([2,2,3,5,5],2038,2,2),([2,2,3,10],966,2,2),([2,2,4,4,5],1744,2,2),([2,2,4,9],1049,2,2),([2,2,5,8],1101,2,2),([2,2,6,7],1126,2,2),([2,2,13],834,2,2),([2,3,3,3,3,3],2557,2,2),([2,3,3,3,6],1697,2,3),([2,3,3,4,5],1557,2,3),([2,3,3,9],1083,2,3),([2,3,4,4,4],2215,2,4),([2,3,4,8],1159,0,0),([2,3,5,7],1212,0,0),([2,3,6,6],1532,2,6),([2,3,12],704,0,0),([2,4,4,7],1300,2,4),([2,4,5,6],1297,0,0),([2,4,11],780,0,0),([2,5,5,5],2022,2,5),([2,5,10],832,0,0),([2,6,9],866,0,0),([2,7,8],882,0,0),([2,15],625,0,0),([3,3,3,3,5],2361,2,3),([3,3,3,4,4],2401,2,4),([3,3,3,8],1438,2,3),([3,3,4,7],1323,2,3),([3,3,5,6],1365,2,3),([3,3,11],916,2,3),([3,4,4,6],1457,2,4),([3,4,5,5],1599,2,5),([3,4,10],913,0,0),([3,5,9],970,0,0),([3,6,8],1002,0,0),([3,7,7],1419,2,3),([3,14],625,0,0),([4,4,4,5],2049,2,4),([4,4,9],1067,2,4),([4,5,8],1057,0,0),([4,6,7],1083,0,0),([4,13],625,0,0),([5,5,7],1252,2,5),([5,6,6],1409,2,6),([5,12],640,0,0),([6,11],673,0,0),([7,10],693,0,0),([8,9],704,0,0),([17],625,0,0)]
private def qkz:List (List ℕ × ℕ × ℕ × ℕ):=[([2,2,2,2,2,2,2,2,2],3475,2,2),([2,2,2,2,2,2,2,4],3383,2,4),([2,2,2,2,2,2,3,3],3946,2,3),([2,2,2,2,2,2,6],3110,2,2),([2,2,2,2,2,3,5],2437,2,2),([2,2,2,2,2,4,4],3377,2,2),([2,2,2,2,2,8],1884,2,2),([2,2,2,2,3,3,4],2484,2,2),([2,2,2,2,3,7],1597,2,2),([2,2,2,2,4,6],1681,2,2),([2,2,2,2,5,5],2259,2,2),([2,2,2,2,10],1335,2,2),([2,2,2,3,3,3,3],2670,2,2),([2,2,2,3,3,6],1792,2,2),([2,2,2,3,4,5],1652,2,2),([2,2,2,3,9],1178,2,2),([2,2,2,4,4,4],3250,2,2),([2,2,2,4,8],1264,2,2),([2,2,2,5,7],1312,2,2),([2,2,2,6,6],1789,2,2),([2,2,2,12],1011,2,2),([2,2,3,3,3,5],2325,2,2),([2,2,3,3,4,4],2318,2,2),([2,2,3,3,8],1316,2,2),([2,2,3,4,7],1344,2,2),([2,2,3,5,6],1388,2,2),([2,2,3,11],875,2,2),([2,2,4,4,6],1554,2,2),([2,2,4,5,5],1723,2,2),([2,2,4,10],955,2,2),([2,2,5,9],1008,2,2),([2,2,6,8],1038,2,2),([2,2,7,7],1445,2,2),([2,2,14],772,2,2),([2,3,3,3,3,4],2381,2,3),([2,3,3,3,7],1494,2,3),([2,3,3,4,6],1454,2,3),([2,3,3,5,5],2048,2,3),([2,3,3,10],976,2,3),([2,3,4,4,5],1560,2,4),([2,3,4,9],1059,2,3),([2,3,5,8],1111,2,3),([2,3,6,7],1136,2,3),([2,3,13],646,0,0),([2,4,4,4,4],3222,2,4),([2,4,4,8],1172,2,4),([2,4,5,7],1220,2,4),([2,4,6,6],1438,2,6),([2,4,12],719,0,0),([2,5,5,6],1338,2,5),([2,5,11],770,0,0),([2,6,10],805,0,0),([2,7,9],825,0,0),([2,8,8],1181,0,0),([2,16],589,0,0),([3,3,3,3,3,3],2567,2,3),([3,3,3,3,6],2125,2,3),([3,3,3,4,5],1733,2,3),([3,3,3,9],1248,2,3),([3,3,4,4,4],2556,2,3),([3,3,4,8],1207,2,3),([3,3,5,7],1257,2,3),([3,3,6,6],1755,2,3),([3,3,12],844,2,3),([3,4,4,7],1326,2,4),([3,4,5,6],1336,2,3),([3,4,11],845,0,0),([3,5,5,5],2038,2,5),([3,5,10],899,2,3),([3,6,9],931,2,3),([3,7,8],946,2,3),([3,15],589,0,0),([4,4,4,6],1940,2,4),([4,4,5,5],1977,2,4),([4,4,10],950,2,4),([4,5,9],989,0,0),([4,6,8],1022,0,0),([4,7,7],1355,2,7),([4,14],589,0,0),([5,5,8],1115,2,5),([5,6,7],1069,0,0),([5,13],589,0,0),([6,6,6],1732,2,6),([6,12],620,0,0),([7,11],642,0,0),([8,10],655,0,0),([9,9],937,0,0),([18],589,0,0)]
private def zY (m:ℕ):List (List ℕ × ℕ × ℕ × ℕ) :=
 match m with
 | 5=>qlc | 6=>qld | 7=>qle | 8=>qlf | 9=>qlg
 | 10=>qkr | 11=>qks | 12=>qkt | 13=>qku | 14=>qkv
 | 15=>qkw | 16=>qkx | 17=>qky | 18=>qkz | _=>[]
private def wW (m:ℕ) (ct:List ℕ):ℕ :=
 match (zY m).find? (fun e=>decide (e.1=ct)) with
 | some e=>e.2.1
 | none=>100000
private def we (m:ℕ) (ct:List ℕ):ℕ × ℕ :=
 if m=9∧ct=[3,3,3] then (15046560,5017600)
 else if m=10∧ct=[2,2,2,2,2] then (26208000,893025)
 else if m=12∧ct=[2,2,2,2,2,2] then (5646412800,108056025)
 else if m=14∧ct=[2,2,2,2,2,2,2] then (1219480012800,18261468225)
 else (0,0)
private def qfj (m:ℕ) (e:List ℕ × ℕ × ℕ × ℕ):Bool :=
 let ct:=e.1
 let b:=e.2.1
 let tag:=e.2.2.1
 let arg:=e.2.2.2
 let d:=dimBound m
 if tag=0 then
  decide (10000≤ b*(m - 1)) &&
  decide ((qX m ct - 2)*100000000≤ d*d*b*b)
 else if tag=1 then
  let p:=we m ct
  decide (0< p.2) &&
  decide (10000≤ b*(m - 1)) &&
  decide ((p.1 - 2*p.2)*10000000000000000≤ p.2*d*d*b^4)
 else if tag=2 then
  let l:=arg
  let b':=wW (m - l) (ct.erase l)
  decide (2≤ l) &&
  decide (2*l≤ m - 2) &&
  decide (5≤ m - l) &&
  decide (l∈ct) &&
  decide (b'≤ b) &&
  decide (100000000*l≤ d*d*(b - b')*(b - b'))
 else false
private def vB (m:ℕ):Bool :=
 decide ((zY m).map Prod.fst=vJ m 2) &&
 (zY m).all (qfj m)
private def qjm (m:ℕ) (ct:List ℕ):Bool :=
 decide ((m=5∧ct=[2,3])∨(m=6∧ct=[2,2,2]) ∨
  (m=6∧ct=[2,4])∨(m=6∧ct=[3,3]) ∨
  (m=8∧ct=[2,2,2,2])∨(m=12∧ct=[2,2,2,2,4]))
private def qfz (m:ℕ):Bool :=
 (zY m).all (fun e=>qjm m e.1||decide (e.2.1*2*(m - 1)≤ 10000*(m - 2)))
private def qbv (m:ℕ) (min3Only:Bool):Bool :=
 (zY m).all (fun e =>
  (min3Only&&!e.1.all (fun x=>decide (3≤ x))) ||
  decide (e.2.1*100*(m - 3)≤ 10000*(50*(m - 3) - 142)))
private lemma qlq:vB 5=true:=by decide
private lemma qlr:vB 6=true:=by decide
private lemma qls:vB 7=true:=by decide
private lemma qlt:vB 8=true:=by decide
private lemma qlu:vB 9=true:=by decide
private lemma qlh:vB 10=true:=by decide
private lemma qli:vB 11=true:=by decide
private lemma qlj:vB 12=true:=by decide
private lemma qlk:vB 13=true:=by decide
private lemma qll:vB 14=true:=by decide
private lemma qlm:vB 15=true:=by decide
private lemma qln:vB 16=true:=by decide
private lemma qlo:vB 17=true:=by decide
private lemma qlp:vB 18=true:=by decide
private lemma qgy {m:ℕ} (hm5:5≤ m) (h0:m≤ 18):vB m=true:=by
 interval_cases m
 ·exact qlq
 ·exact qlr
 ·exact qls
 ·exact qlt
 ·exact qlu
 ·exact qlh
 ·exact qli
 ·exact qlj
 ·exact qlk
 ·exact qll
 ·exact qlm
 ·exact qln
 ·exact qlo
 ·exact qlp
private lemma qfk {m:ℕ} (hm5:5≤ m) (h0:m≤ 18):qfz m=true:=by
 interval_cases m <;> decide
private lemma qgz {m:ℕ} (h0:13≤ m) (h1:m≤ 16):qbv m true=true:=by
 interval_cases m <;> decide
private lemma qha {m:ℕ} (h1:17≤ m) (h0:m≤ 18):qbv m false=true:=by
 interval_cases m <;> decide
private lemma qlv:vJ 2 2=[[2]]:=by decide
private lemma qlw:vJ 3 2=[[3]]:=by decide
private lemma qlx:vJ 4 2=[[2,2],[4]]:=by decide
open Classical
lemma qgn {m:ℕ} (hm:11≤ m):dimBound m=m*(m - 3)/2:=by
 induction m using Nat.strongRecOn with
 | ind m ih =>
  by_cases h11:m=11
  ·subst h11;rfl
  ·by_cases h12:m=12
   ·subst h12;rfl
   ·obtain ⟨r,rfl⟩:∃ r,m=r+9:=⟨m - 9,by omega⟩
    have hr4:4≤ r:=by omega
    have hih:dimBound (r+7)=(r+7)*(r+4)/2:=ih (r+7) (by omega) (by omega)
    change min ((r+9)*(r+6)/2) (2*dimBound (r+7))=(r+9)*(r+9 - 3)/2
    rw [show r+9 - 3=r+6 from by omega,hih]
    apply min_eq_left
    have hev:2 ∣ (r+7)*(r+4):=by
     rcases Nat.even_or_odd r with ⟨k,rfl⟩ | ⟨k,rfl⟩
     ·exact ⟨(k+k+7)*(k+2),by ring⟩
     ·exact ⟨(k+4)*(2*k+5),by ring⟩
    obtain ⟨q,hq⟩:=hev
    have h0:(r+7)*(r+4)/2=q:=by rw [hq];omega
    rw [h0]
    have hle:(r+9)*(r+6)≤ 2*(2*q):=by nlinarith
    omega
lemma qbq {m:ℕ} (hm:11≤ m) :
  (dimBound m:ℝ)=(m:ℝ)*((m:ℝ) - 3)/2:=by
 rw [qgn hm]
 have h0:2 ∣ m*(m - 3):=by
  rcases Nat.even_or_odd m with ⟨k,rfl⟩ | ⟨k,rfl⟩
  ·exact ⟨k*(k+k - 3),by ring⟩
  ·have:2*k+1 - 3=2*(k - 1):=by omega
   rw [this];exact ⟨(2*k+1)*(k - 1),by ring⟩
 obtain ⟨q,hq⟩:=h0
 have h1:m*(m - 3)/2=q:=by rw [hq];omega
 rw [h1]
 have hqR:(m:ℝ)*((m:ℝ) - 3)=2*(q:ℝ):=by
  have h2:((m - 3:ℕ):ℝ)=(m:ℝ) - 3:=Nat.cast_sub (by omega)
  rw [← h2,← Nat.cast_mul,hq,Nat.cast_mul,Nat.cast_ofNat]
 linarith
lemma qbl {m:ℕ} {σ:P m} {μ₁ μ₂:ℝ} (h:qO m σ μ₁) (hle:μ₁≤ μ₂) :
  qO m σ μ₂:=fun f hf =>
 le_trans (h f hf) (mul_le_mul_of_nonneg_right hle (vD f))
lemma vq' {m:ℕ} {σ:P m} {M γ:ℝ} (h:qO m σ M) (hle:M≤ 1 - γ) :
  vp m σ γ:=fun f hf =>
 le_trans (le_abs_self _) (le_trans (h f hf) (mul_le_mul_of_nonneg_right hle (vD f)))
lemma vv {n:ℕ} (σ:P n):vu σ=σ.cycleType.sum :=
 (Equiv.Perm.sum_cycleType σ).symm
structure qdd where
 hCent:∀ {m:ℕ},5≤ m→ ∀ (σ:P m) {M:ℝ},0≤ M →
  |((qy σ:ℝ) - 1)/((m:ℝ) - 1)|≤ M →
  (zO m σ.cycleType:ℝ) - 2≤ ((dimBound m:ℝ)^2)*M^2 →
  qO m σ M
 hTr4:∀ {m:ℕ},5≤ m→ ∀ (σ:P m) {M:ℝ},0≤ M →
  |((qy σ:ℝ) - 1)/((m:ℝ) - 1)|≤ M →
  (m.factorial:ℝ)*(∑ x:P m,(∑ r:P m,q1 σ r*q1 σ (r⁻¹*x))^2) - 2 ≤
   ((dimBound m:ℝ)^2)*M^4 →
  qO m σ M
 hPeel:∀ {m n k:ℕ},m=n+k→ 2≤ k→ k+2≤ n→ ∀ (σ:P n) (τ:P m) {μ:ℝ},0≤ μ →
  τ.cycleType=k ::ₘ σ.cycleType →
  qO n σ μ →
  qO m τ (μ+Real.sqrt (k:ℝ)/(dimBound m:ℝ))
 hTel:∀ {k n:ℕ},4≤ k→ k≤ n→ ∀ (σ:P n) (τ:P k) {γ:ℝ},0≤ γ →
  σ.cycleType=τ.cycleType →
  vp k τ γ →
  vp n σ ((((k:ℝ) - 1)/((n:ℝ) - 1))*γ)
 hGapS4Swap:∀ (τ:P 4),τ.cycleType=Multiset.ofList [2]→ vp 4 τ (1/3)
 hExistsPerm:∀ {n:ℕ} (ct:Multiset ℕ),(∀ c∈ct,2≤ c)→ ct.sum≤ n→ ∃ σ:P n,σ.cycleType=ct
lemma qdn:∀ (l:List ℕ) (fuel rem p:ℕ),1≤ p→ 2*rem+1 - p< fuel →
  (∀ x∈l,p≤ x)→ l.Pairwise (·≤ ·)→ l.sum=rem→ l∈wF fuel rem p
 | [],fuel,rem,p,_,hfuel,_,_,hsum=>by
  have h0:rem=0:=by simpa using hsum.symm
  subst h0
  cases fuel with
  | zero=>omega
  | succ f=>simp [wF]
 | a::rest,fuel,rem,p,hp,hfuel,hmin,hsort,hsum=>by
  have hpa:p≤ a:=hmin a List.mem_cons_self
  have h5:a≤ rem:=by
   have:a+rest.sum=rem:=by simpa [List.sum_cons] using hsum
   omega
  have h4:rem≠0:=by omega
  have h3:∀ x∈rest,a≤ x:=(List.pairwise_cons.mp hsort).1
  have h1:rest.Pairwise (·≤ ·):=(List.pairwise_cons.mp hsort).2
  have h2:rest.sum=rem - a:=by
   have:a+rest.sum=rem:=by simpa [List.sum_cons] using hsum
   omega
  suffices ∀ (d:ℕ) (f q:ℕ),1≤ q→ q+d=a→ 2*rem+1 - q< f →
    a::rest∈wF f rem q from
   this (a - p) fuel p hp (by omega) hfuel
  intro d
  induction d with
  | zero =>
   intro f q hq hqa hf
   have h6:q=a:=by omega
   subst h6
   cases f with
   | zero=>omega
   | succ f' =>
    have h7:¬(q=0∨rem< q):=by omega
    simp only [wF,h4,↓reduceIte,h7,List.mem_append,List.mem_map]
    exact Or.inl ⟨rest,qdn rest f' (rem - q) q (by omega) (by omega) h3 h1 h2,rfl⟩
  | succ d ihd =>
   intro f q hq hqa hf
   cases f with
   | zero=>omega
   | succ f' =>
    have h7:¬(q=0∨rem< q):=by omega
    simp only [wF,h4,↓reduceIte,h7,List.mem_append]
    exact Or.inr (ihd f' (q+1) (by omega) (by omega) (by omega))
lemma zr {l:List ℕ} {rem p:ℕ} (hp:1≤ p)
  (h2:∀ x∈l,p≤ x) (h0:l.Pairwise (·≤ ·)) (h1:l.sum=rem) :
  l∈vJ rem p :=
 qdn l (2*rem+1) rem p hp (by omega) h2 h0 h1
private lemma qab {m:ℕ} (hm5:5≤ m) (h7:m≤ 18)
  {ct:List ℕ} (h6:ct∈vJ m 2) :
  ∃ e∈zY m,e.1=ct∧e.2.1=wW m ct∧qfj m e=true:=by
 have h8:=qgy hm5 h7
 unfold vB at h8
 simp only [Bool.and_eq_true,List.all_eq_true] at h8
 have h5:(zY m).map Prod.fst=vJ m 2:=of_decide_eq_true h8.1
 have h0:ct∈(zY m).map Prod.fst:=h5.symm ▸ h6
 cases hf:(zY m).find? (fun e=>decide (e.1=ct)) with
 | none =>
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp h0
  have h2:=List.find?_eq_none.mp hf e he
  simp at h2
 | some e =>
  have h1:e∈zY m:=List.mem_of_find?_eq_some hf
  have h3:e.1=ct:=of_decide_eq_true (List.find?_some (p:=fun (e:List ℕ × ℕ × ℕ × ℕ)=>decide (e.1=ct)) hf)
  have h4:wW m ct=e.2.1:=by unfold wW;rw [hf]
  exact ⟨e,h1,h3,h4.symm,h8.2 e h1⟩
private lemma qdy (l:List ℕ) (h0:l.Pairwise (·≤ ·)) :
  (Multiset.ofList l).sort (·≤ ·)=l:=by
 have h3:List.Perm ((Multiset.ofList l).sort (·≤ ·)) l :=
  Multiset.coe_eq_coe.mp (Multiset.sort_eq (Multiset.ofList l) (·≤ ·))
 exact h3.eq_of_pairwise (fun _ _ _ _ h1 h2=>le_antisymm h1 h2)
  (Multiset.pairwise_sort (Multiset.ofList l) (·≤ ·)) h0
theorem qbk (D:qdd) :
  ∀ (m:ℕ),5≤ m→ m≤ 18→ ∀ (σ:P m),σ.cycleType.sum=m →
   qO m σ ((wW m (σ.cycleType.sort (·≤ ·)):ℝ)/10000):=by
 intro m
 induction m using Nat.strongRecOn with
 | ind m ih =>
  intro hm5 hm18 σ hder
  let ct:=σ.cycleType.sort (·≤ ·)
  have h24:Multiset.ofList ct=σ.cycleType:=Multiset.sort_eq σ.cycleType (·≤ ·)
  have h8:ct.Pairwise (·≤ ·):=Multiset.pairwise_sort σ.cycleType (·≤ ·)
  have h16:∀ x∈ct,2≤ x:=fun x hx=>by
   have:x∈σ.cycleType:=by rw [← h24];exact hx
   exact Equiv.Perm.two_le_of_mem_cycleType this
  have h17:ct.sum=m:=by
   have:(Multiset.ofList ct).sum=m:=by rw [h24];exact hder
   simpa [Multiset.sum_coe] using this
  have h25:ct∈vJ m 2 :=
   zr (by omega) h16 h8 h17
  obtain ⟨e,_,he_eq,hb_eq,hok⟩:=qab hm5 hm18 h25
  rcases e with ⟨ct',b,tag,arg⟩
  dsimp only at he_eq hb_eq hok
  subst he_eq
  rw [← hb_eq]
  have h28:qy σ=0:=by
   have h1:=vb σ
   rw [vv,hder] at h1;omega
  have h20:(0:ℝ)< (m:ℝ) - 1:=by
   have:(5:ℝ)≤ (m:ℝ):=by exact_mod_cast hm5
   linarith
  have h23:10000≤ b*(m - 1)→ |((qy σ:ℝ) - 1)/((m:ℝ) - 1)|≤ (b:ℝ)/10000:=by
   intro hu
   rw [h28,Nat.cast_zero,zero_sub,abs_div,abs_neg,abs_one,abs_of_pos h20,
    div_le_div_iff₀ h20 (by norm_num:(0:ℝ)< 10000)]
   have h33:((m - 1:ℕ):ℝ)=(m:ℝ) - 1:=by rw [Nat.cast_sub (by omega:1≤ m)];norm_num
   have huR:(10000:ℝ)≤ (b:ℝ)*((m - 1:ℕ):ℝ):=by
    rw [← Nat.cast_mul];exact_mod_cast hu
   rw [h33] at huR;linarith
  unfold qfj at hok
  dsimp only at hok
  by_cases ht0:tag=0
  ·rw [if_pos ht0] at hok
   simp only [Bool.and_eq_true] at hok
   have hu:=of_decide_eq_true hok.1
   have hc:=of_decide_eq_true hok.2
   refine D.hCent hm5 σ (by positivity) (h23 hu) ?_
   rw [← h24,← wm]
   have hcR:((qX m ct - 2:ℕ):ℝ)*100000000 ≤
     ((dimBound m:ℝ)*(dimBound m:ℝ)*(b:ℝ)*(b:ℝ)):=by
    exact_mod_cast hc
   have h19:(qX m ct:ℝ) - 2≤ ((qX m ct - 2:ℕ):ℝ):=by
    by_cases h2:2≤ qX m ct
    ·rw [Nat.cast_sub h2];norm_num
    ·have hlt:qX m ct< 2:=by omega
     have:(qX m ct:ℝ)≤ 2:=by exact_mod_cast hlt.le
     linarith [Nat.cast_nonneg (α:=ℝ) (qX m ct - 2)]
   nlinarith
  ·rw [if_neg ht0] at hok
   by_cases ht1:tag=1
   ·rw [if_pos ht1] at hok
    simp only [Bool.and_eq_true] at hok
    have h29:=of_decide_eq_true hok.1.1
    have hu:=of_decide_eq_true hok.1.2
    have h4:=of_decide_eq_true hok.2
    refine D.hTr4 hm5 σ (by positivity) (h23 hu) ?_
    have h15:(m.factorial:ℝ)*(∑ x:P m,(∑ r:P m,q1 σ r*q1 σ (r⁻¹*x))^2) =
      ((we m ct).1:ℝ)/((we m ct).2:ℝ):=by
     unfold we
     split_ifs with h9 h10 h12 h14
     ·obtain ⟨rfl,hct9⟩:=h9
      have:=qkh σ (by rw [← h24,hct9])
      rw [this];norm_num
     ·obtain ⟨rfl,hct10⟩:=h10
      have:=qkd σ (by rw [← h24,hct10])
      rw [this];norm_num
     ·obtain ⟨rfl,hct12⟩:=h12
      have:=qke σ (by rw [← h24,hct12])
      rw [this];norm_num
     ·obtain ⟨rfl,hct14⟩:=h14
      have:=qkf σ (by rw [← h24,hct14])
      rw [this];norm_num
     ·unfold we at h29
      rw [if_neg h9,if_neg h10,if_neg h12,if_neg h14] at h29
      omega
    rw [h15]
    have h22:(0:ℝ)< ((we m ct).2:ℝ):=Nat.cast_pos.mpr h29
    have h4R:(((we m ct).1 - 2*(we m ct).2:ℕ):ℝ)*10000000000000000 ≤
      ((we m ct).2:ℝ)*(dimBound m:ℝ)*(dimBound m:ℝ)*(b:ℝ)^4:=by
     exact_mod_cast h4
    have h19:((we m ct).1:ℝ) - 2*((we m ct).2:ℝ) ≤
      (((we m ct).1 - 2*(we m ct).2:ℕ):ℝ):=by
     by_cases h2:2*(we m ct).2≤ (we m ct).1
     ·rw [Nat.cast_sub h2,Nat.cast_mul];norm_num
     ·have hlt:(we m ct).1< 2*(we m ct).2:=by omega
      have:((we m ct).1:ℝ)≤ 2*((we m ct).2:ℝ):=by exact_mod_cast hlt.le
      linarith [Nat.cast_nonneg (α:=ℝ) ((we m ct).1 - 2*(we m ct).2)]
    rw [sub_le_iff_le_add,div_le_iff₀ h22]
    nlinarith
   ·rw [if_neg ht1] at hok
    by_cases ht2:tag=2
    ·rw [if_pos ht2] at hok
     simp only [Bool.and_eq_true] at hok
     have hl2:2≤ arg:=of_decide_eq_true hok.1.1.1.1.1
     have h2l:2*arg≤ m - 2:=of_decide_eq_true hok.1.1.1.1.2
     have h31:5≤ m - arg:=of_decide_eq_true hok.1.1.1.2
     have h26:arg∈ct:=of_decide_eq_true hok.1.1.2
     have h27:wW (m - arg) (ct.erase arg)≤ b:=of_decide_eq_true hok.1.2
     have hsq:=of_decide_eq_true hok.2
     have h3:∀ x∈Multiset.ofList (ct.erase arg),2≤ x:=fun x hx =>
      h16 x (List.mem_of_mem_erase hx)
     have h0:(Multiset.ofList (ct.erase arg)).sum=m - arg:=by
      have h30:arg ::ₘ Multiset.ofList (ct.erase arg)=Multiset.ofList ct:=by
       rw [← Multiset.coe_erase];exact Multiset.cons_erase h26
      have hs:=congrArg Multiset.sum h30
      rw [Multiset.sum_cons,Multiset.sum_coe,Multiset.sum_coe,h17] at hs
      rw [Multiset.sum_coe];omega
     obtain ⟨σ',hσ'ct⟩:=D.hExistsPerm (Multiset.ofList (ct.erase arg)) h3 (le_of_eq h0)
     have hσ'sum:σ'.cycleType.sum=m - arg:=by rw [hσ'ct];exact h0
     have hσ'sort:σ'.cycleType.sort (·≤ ·)=ct.erase arg:=by
      rw [hσ'ct]
      exact qdy (ct.erase arg) (h8.sublist List.erase_sublist)
     have hih:=ih (m - arg) (by omega) h31 (by omega) σ' hσ'sum
     rw [hσ'sort] at hih
     have h18:qO m σ
       ((wW (m - arg) (ct.erase arg):ℝ)/10000+Real.sqrt (arg:ℝ)/(dimBound m:ℝ)):=by
      refine D.hPeel (by omega:m=(m - arg)+arg) hl2 (by omega) σ' σ (by positivity) ?_ hih
      rw [← h24,hσ'ct,← Multiset.coe_erase]
      exact (Multiset.cons_erase h26).symm
     refine qbl h18 ?_
     have h7:(0:ℝ)< (dimBound m:ℝ):=Nat.cast_pos.mpr (Mod5.qeh hm5)
     have h11:(0:ℝ)≤ ((b - wW (m - arg) (ct.erase arg):ℕ):ℝ):=Nat.cast_nonneg _
     have h6:Real.sqrt (arg:ℝ)/(dimBound m:ℝ) ≤
       ((b - wW (m - arg) (ct.erase arg):ℕ):ℝ)/10000:=by
      rw [div_le_div_iff₀ h7 (by norm_num:(0:ℝ)< 10000)]
      have h32:(100000000:ℝ)*(arg:ℝ) ≤
        (dimBound m:ℝ)*(dimBound m:ℝ) *
         ((b - wW (m - arg) (ct.erase arg):ℕ):ℝ) *
         ((b - wW (m - arg) (ct.erase arg):ℕ):ℝ):=by exact_mod_cast hsq
      have h21:(Real.sqrt (arg:ℝ)*10000)^2 ≤
        (((b - wW (m - arg) (ct.erase arg):ℕ):ℝ)*(dimBound m:ℝ))^2:=by
       rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg arg)]
       nlinarith
      have h13:0≤ ((b - wW (m - arg) (ct.erase arg):ℕ):ℝ)*(dimBound m:ℝ) :=
       mul_nonneg h11 h7.le
      nlinarith [Real.sqrt_nonneg (arg:ℝ),h13]
     have h5:((b - wW (m - arg) (ct.erase arg):ℕ):ℝ) =
       (b:ℝ) - (wW (m - arg) (ct.erase arg):ℝ):=Nat.cast_sub h27
     rw [h5] at h6
     linarith
    ·rw [if_neg ht2] at hok;exact Bool.noConfusion hok
noncomputable def C1 (m:ℕ):ℝ :=
 (50*((m:ℝ) - 3) - 142)/(100*((m:ℝ) - 3))
lemma qjg {m:ℕ} (hm:13≤ m):0≤ C1 m:=by
 unfold C1
 have hmR:(13:ℝ)≤ (m:ℝ):=by exact_mod_cast hm
 exact div_nonneg (by linarith) (by linarith)
lemma qjl {m:ℕ} (hm:13≤ m):C1 m≤ ((m:ℝ) - 2)/(2*((m:ℝ) - 1)):=by
 unfold C1
 have hmR:(13:ℝ)≤ (m:ℝ):=by exact_mod_cast hm
 rw [div_le_div_iff₀ (by linarith) (by linarith)]
 nlinarith
lemma qit (D:qdd) {m:ℕ} (h11:13≤ m) (h12:m≤ 18)
  (σ:P m) (h13:σ.cycleType.sum=m)
  (h9:m≤ 16→ ∀ c∈σ.cycleType,3≤ c) :
  qO m σ (C1 m):=by
 have hb:=qbk D m (by omega) h12 σ h13
 let ct:=σ.cycleType.sort (·≤ ·)
 have h4:Multiset.ofList ct=σ.cycleType:=Multiset.sort_eq σ.cycleType (·≤ ·)
 have h0:ct.Pairwise (·≤ ·):=Multiset.pairwise_sort σ.cycleType (·≤ ·)
 have h1:∀ x∈ct,2≤ x:=fun x hx=>by
  have:x∈σ.cycleType:=by rw [← h4];exact hx
  exact Equiv.Perm.two_le_of_mem_cycleType this
 have h2:ct.sum=m:=by
  have:(Multiset.ofList ct).sum=m:=by rw [h4];exact h13
  simpa [Multiset.sum_coe] using this
 have h5:ct∈vJ m 2 :=
  zr (by omega) h1 h0 h2
 obtain ⟨e,he_mem,he_eq,hb_eq,_⟩:=qab (by omega) h12 h5
 refine qbl hb ?_
 have h6:e.2.1*100*(m - 3)≤ 10000*(50*(m - 3) - 142):=by
  by_cases hm16:m≤ 16
  ·have hc:=qgz h11 hm16
   unfold qbv at hc
   have he:=(List.all_eq_true.mp hc) e he_mem
   have h7:e.1.all (fun x=>decide (3≤ x))=true:=by
    rw [he_eq,List.all_eq_true]
    intro x hx
    have hx':x∈σ.cycleType:=by rw [← h4];exact hx
    exact decide_eq_true (h9 hm16 x hx')
   simp only [h7,Bool.not_true,Bool.and_false,Bool.false_or] at he
   exact of_decide_eq_true he
  ·have hc:=qha (by omega) h12
   unfold qbv at hc
   have he:=(List.all_eq_true.mp hc) e he_mem
   simp only [Bool.false_and,Bool.false_or] at he
   exact of_decide_eq_true he
 rw [← hb_eq]
 unfold C1
 have hmR:(13:ℝ)≤ (m:ℝ):=by exact_mod_cast h11
 rw [div_le_div_iff₀ (by norm_num:(0:ℝ)< 10000) (by linarith)]
 have h10:((m - 3:ℕ):ℝ)=(m:ℝ) - 3:=Nat.cast_sub (by omega:3≤ m)
 have h8:((50*(m - 3) - 142:ℕ):ℝ)=50*((m:ℝ) - 3) - 142:=by
  rw [Nat.cast_sub (by omega:142≤ 50*(m - 3)),Nat.cast_mul,h10];norm_num
 have h3:(e.2.1:ℝ)*100*((m - 3:ℕ):ℝ)≤ 10000*((50*(m - 3) - 142:ℕ):ℝ):=by
  exact_mod_cast h6
 rw [h10,h8] at h3
 linarith
lemma qic {m:ℕ} (ct:Multiset ℕ) (h9:∀ c∈ct,2≤ c)
  (hm:1≤ m) (h7:ct.sum=m) (h5:ct.card≤ 2):2*zO m ct≤ m^2:=by
 unfold zO
 rw [h7,Nat.sub_self,Nat.factorial_zero,one_mul]
 have h3:ct.card=0∨ct.card=1∨ct.card=2:=by omega
 rcases h3 with h0 | h1 | h2
 ·have h8:=Multiset.card_eq_zero.mp h0
  subst h8
  simp at h7;omega
 ·obtain ⟨a,rfl⟩:=Multiset.card_eq_one.mp h1
  have ha2:2≤ a:=h9 a (by simp)
  simp only [Multiset.sum_singleton] at h7
  subst h7
  have htf:({a}:Multiset ℕ).toFinset={a}:=by ext x;simp
  rw [htf,Finset.prod_singleton,Multiset.count_singleton_self,Multiset.prod_singleton]
  simp only [Nat.factorial_one,mul_one]
  nlinarith
 ·obtain ⟨a,b,rfl⟩:=Multiset.card_eq_two.mp h2
  have h7':a+b=m:=by simpa using h7
  subst h7'
  by_cases hab:a=b
  ·subst hab
   have htf:({a,a}:Multiset ℕ).toFinset={a}:=by ext x;simp
   have h6:({a,a}:Multiset ℕ).count a=2:=by simp
   have hpr:({a,a}:Multiset ℕ).prod=a*a:=by simp
   rw [htf,Finset.prod_singleton,h6,hpr]
   have:Nat.factorial 2=2:=rfl
   rw [this];nlinarith
  ·have htf:({a,b}:Multiset ℕ).toFinset={a,b}:=by ext x;simp
   have ha1:({a,b}:Multiset ℕ).count a=1:=by simp [hab]
   have hb1:({a,b}:Multiset ℕ).count b=1:=by simp [Ne.symm hab]
   have hpr:({a,b}:Multiset ℕ).prod=a*b:=by simp
   rw [htf,Finset.prod_pair hab,ha1,hb1,hpr]
   simp only [Nat.factorial_one,mul_one]
   nlinarith
theorem qiu (D:qdd) :
  ∀ (m:ℕ),19≤ m→ ∀ (σ:P m),σ.cycleType.sum=m→ qO m σ (C1 m):=by
 intro m
 induction m using Nat.strongRecOn with
 | ind m ih =>
  intro hm19 σ hder
  have hmR:(19:ℝ)≤ (m:ℝ):=by exact_mod_cast hm19
  by_cases hcard:σ.cycleType.card≤ 2
  ·refine D.hCent (by omega) σ (qjg (by omega)) ?_ ?_
   ·have h20:qy σ=0:=by
     have h1:=vb σ
     rw [vv,hder] at h1;omega
    rw [h20,Nat.cast_zero,zero_sub,abs_div,abs_neg,abs_one,
     abs_of_pos (by linarith:(0:ℝ)< (m:ℝ) - 1)]
    unfold C1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
   ·have hz:=qic σ.cycleType (fun c hc=>Equiv.Perm.two_le_of_mem_cycleType hc) (by omega) hder hcard
    have hzR:2*(zO m σ.cycleType:ℝ)≤ (m:ℝ)^2:=by exact_mod_cast hz
    rw [qbq (by omega)]
    unfold C1
    have hdm:((m:ℝ)*((m:ℝ) - 3)/2)*((50*((m:ℝ) - 3) - 142)/(100*((m:ℝ) - 3))) =
      (m:ℝ)*(50*((m:ℝ) - 3) - 142)/200:=by
     have hm3:(m:ℝ) - 3≠0:=by linarith
     field_simp [hm3];ring
    have hge:(m:ℝ)≤ (m:ℝ)*(50*((m:ℝ) - 3) - 142)/200:=by nlinarith
    have hsq:(m:ℝ)^2≤ ((m:ℝ)*((m:ℝ) - 3)/2)^2 *
      ((50*((m:ℝ) - 3) - 142)/(100*((m:ℝ) - 3)))^2:=by
     rw [← mul_pow,hdm];nlinarith
    nlinarith
  ·have h17:3≤ σ.cycleType.card:=by omega
   let ct:=σ.cycleType.sort (·≤ ·)
   have h18:Multiset.ofList ct=σ.cycleType:=Multiset.sort_eq σ.cycleType (·≤ ·)
   have h6:ct.Pairwise (·≤ ·):=Multiset.pairwise_sort σ.cycleType (·≤ ·)
   have h15:3≤ ct.length:=by
    have:ct.length=σ.cycleType.card:=by rw [← h18];exact Multiset.coe_card ct
    omega
   cases hct_eq:ct with
   | nil=>simp [hct_eq] at h15
   | cons l rest =>
    have h16:l∈σ.cycleType:=by rw [← h18,hct_eq];exact List.mem_cons_self
    have hl2:2≤ l:=Equiv.Perm.two_le_of_mem_cycleType h16
    have h8:∀ x∈rest,l≤ x:=by
     rw [hct_eq] at h6;exact (List.pairwise_cons.mp h6).1
    have h12:l+rest.sum=m:=by
     have:(Multiset.ofList ct).sum=m:=by rw [h18];exact hder
     rw [hct_eq,Multiset.sum_coe,List.sum_cons] at this;exact this
    have h4:2≤ rest.length:=by rw [hct_eq,List.length_cons] at h15;omega
    have h0:2*l≤ rest.sum:=by
     have h1:rest.length*l≤ rest.sum:=by
      clear h18 h6 h15 hct_eq h12 h4 h16
      induction rest with
      | nil=>simp
      | cons a t iht =>
       simp only [List.length_cons,List.sum_cons]
       have ha:=h8 a List.mem_cons_self
       have ht:=iht (fun x hx=>h8 x (List.mem_cons_of_mem a hx))
       nlinarith
     nlinarith
    have h3l:3*l≤ m:=by omega
    have h21:13≤ m - l:=by omega
    have h5:∀ x∈Multiset.ofList rest,2≤ x:=fun x hx =>
     le_trans hl2 (h8 x hx)
    have hrest_sum':(Multiset.ofList rest).sum=m - l:=by
     rw [Multiset.sum_coe];omega
    obtain ⟨σ',hσ'ct⟩:=D.hExistsPerm (Multiset.ofList rest) h5 (le_of_eq hrest_sum')
    have hσ'sum:σ'.cycleType.sum=m - l:=by rw [hσ'ct];exact hrest_sum'
    have hσ'C1:qO (m - l) σ' (C1 (m - l)):=by
     by_cases h19':19≤ m - l
     ·exact ih (m - l) (by omega) h19' σ' hσ'sum
     ·refine qit D h21 (by omega) σ' hσ'sum ?_
      intro hle16 c hc
      rw [hσ'ct] at hc
      have hl3:3≤ l:=by omega
      exact le_trans hl3 (h8 c hc)
    have h13:qO m σ (C1 (m - l)+Real.sqrt (l:ℝ)/(dimBound m:ℝ)):=by
     refine D.hPeel (by omega:m=(m - l)+l) hl2 (by omega) σ' σ (qjg h21) ?_ hσ'C1
     rw [← h18,hct_eq,hσ'ct];rfl
    refine qbl h13 ?_
    rw [qbq (by omega)]
    unfold C1
    have hlR:(2:ℝ)≤ (l:ℝ):=by exact_mod_cast hl2
    have h23:((m - l:ℕ):ℝ)=(m:ℝ) - (l:ℝ):=Nat.cast_sub (by omega:l≤ m)
    have h7:(0:ℝ)< (m:ℝ) - (l:ℝ) - 3:=by
     have:(13:ℝ)≤ ((m - l:ℕ):ℝ):=by exact_mod_cast h21
     linarith
    have h10:(0:ℝ)< (m:ℝ) - 3:=by linarith
    have h22:(50*((m:ℝ) - 3) - 142)/(100*((m:ℝ) - 3)) -
      (50*(((m - l:ℕ):ℝ) - 3) - 142)/(100*(((m - l:ℕ):ℝ) - 3)) =
      142*(l:ℝ)/(100*((m:ℝ) - 3)*((m:ℝ) - (l:ℝ) - 3)):=by
     rw [h23]
     have h1:(m:ℝ) - 3≠0:=h10.ne'
     have h2:(m:ℝ) - (l:ℝ) - 3≠0:=h7.ne'
     field_simp [h1,h2];ring
    suffices hstep:Real.sqrt (l:ℝ)/((m:ℝ)*((m:ℝ) - 3)/2) ≤
      142*(l:ℝ)/(100*((m:ℝ) - 3)*((m:ℝ) - (l:ℝ) - 3)) by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq:(Real.sqrt (l:ℝ)*(100*((m:ℝ) - 3)*((m:ℝ) - (l:ℝ) - 3)))^2 ≤
      (142*(l:ℝ)*((m:ℝ)*((m:ℝ) - 3)/2))^2:=by
     rw [mul_pow,Real.sq_sqrt (by linarith)]
     have h14:(142*(l:ℝ)*((m:ℝ)*((m:ℝ) - 3)/2))^2 -
       (l:ℝ)*(100*((m:ℝ) - 3)*((m:ℝ) - (l:ℝ) - 3))^2 =
       (l:ℝ)*((m:ℝ) - 3)^2 *
        (5041*(l:ℝ)*(m:ℝ)^2 - 10000*((m:ℝ) - (l:ℝ) - 3)^2):=by ring
     have h24:0≤ 5041*(l:ℝ)*(m:ℝ)^2 - 10000*((m:ℝ) - (l:ℝ) - 3)^2:=by
      have h1:((m:ℝ) - (l:ℝ) - 3)^2≤ (m:ℝ)^2:=by nlinarith
      nlinarith
     have:0≤ (l:ℝ)*((m:ℝ) - 3)^2 *
       (5041*(l:ℝ)*(m:ℝ)^2 - 10000*((m:ℝ) - (l:ℝ) - 3)^2):=by positivity
     linarith
    have h9:0≤ 142*(l:ℝ)*((m:ℝ)*((m:ℝ) - 3)/2):=by positivity
    have h11:0≤ Real.sqrt (l:ℝ)*(100*((m:ℝ) - 3)*((m:ℝ) - (l:ℝ) - 3)):=by positivity
    nlinarith
private lemma zu (D:qdd) (m₀ s:ℕ) (hm5:5≤ m₀) (ct:List ℕ)
  (h9:ct.sum=s) (hs:s≤ m₀)
  (τ:P m₀) (hct:τ.cycleType=Multiset.ofList ct)
  (hU1:(2*((m₀ - s:ℤ) - 1)).natAbs≤ 2*(m₀ - 1) - s)
  (h5:4*(m₀ - 1)^2*(qX m₀ ct - 2)≤ (dimBound m₀)^2*(2*(m₀ - 1) - s)^2) :
  vp m₀ τ ((s:ℝ)/(2*((m₀:ℝ) - 1))):=by
 have hmR:(5:ℝ)≤ (m₀:ℝ):=by exact_mod_cast hm5
 have h0:(0:ℝ)< (m₀:ℝ) - 1:=by linarith
 let M:ℝ:=1 - (s:ℝ)/(2*((m₀:ℝ) - 1))
 have h7:M=(2*((m₀:ℝ) - 1) - (s:ℝ))/(2*((m₀:ℝ) - 1)):=by
  dsimp [M];field_simp [h0.ne']
 have h4:0≤ M:=by
  rw [h7];refine div_nonneg ?_ (by linarith)
  have:(s:ℝ)≤ (m₀:ℝ):=by exact_mod_cast hs
  linarith
 have h10:qy τ=m₀ - s:=by
  have h1:=vb τ
  rw [vv,hct,Multiset.sum_coe,h9] at h1;omega
 refine vq' (D.hCent hm5 τ h4 ?_ ?_) (le_refl _)
 ·rw [h10,h7,abs_div,abs_of_pos h0,div_le_div_iff₀ h0 (by linarith)]
  have h8:((m₀ - s:ℕ):ℝ)=(m₀:ℝ) - (s:ℝ):=Nat.cast_sub hs
  have h6:((2*(m₀ - 1) - s:ℕ):ℝ)=2*((m₀:ℝ) - 1) - (s:ℝ):=by
   have h2m:s≤ 2*(m₀ - 1):=by omega
   rw [Nat.cast_sub h2m,Nat.cast_mul,Nat.cast_sub (by omega:1≤ m₀)];norm_num
  have huR:|2*(((m₀ - s:ℕ):ℝ) - 1)|≤ ((2*(m₀ - 1) - s:ℕ):ℝ):=by
   rw [h8]
   have h1:(|(2*((m₀ - s:ℤ) - 1):ℤ)|:ℝ)=|2*((m₀:ℝ) - (s:ℝ) - 1)|:=by
    push_cast;rfl
   rw [← h1]
   have h2:((2*((m₀ - s:ℤ) - 1)).natAbs:ℝ)=(|(2*((m₀ - s:ℤ) - 1):ℤ)|:ℝ):=by
    rw [← Int.cast_natCast,Int.natCast_natAbs];push_cast;rfl
   rw [← h2];exact_mod_cast hU1
  rw [h6] at huR
  have:|2*(((m₀ - s:ℕ):ℝ) - 1)|=2*|((m₀ - s:ℕ):ℝ) - 1|:=by
   rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ)< 2)]
  rw [this] at huR
  nlinarith
 ·rw [hct,← wm,h7,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h3:(qX m₀ ct:ℝ) - 2≤ ((qX m₀ ct - 2:ℕ):ℝ):=by
   by_cases h2:2≤ qX m₀ ct
   ·rw [Nat.cast_sub h2];norm_num
   ·have hlt:qX m₀ ct< 2:=by omega
    have:(qX m₀ ct:ℝ)≤ 2:=by exact_mod_cast hlt.le
    linarith [Nat.cast_nonneg (α:=ℝ) (qX m₀ ct - 2)]
  have h8:((m₀ - 1:ℕ):ℝ)=(m₀:ℝ) - 1:=by rw [Nat.cast_sub (by omega:1≤ m₀)];norm_num
  have h6:((2*(m₀ - 1) - s:ℕ):ℝ)=2*((m₀:ℝ) - 1) - (s:ℝ):=by
   have h2m:s≤ 2*(m₀ - 1):=by omega
   rw [Nat.cast_sub h2m,Nat.cast_mul,Nat.cast_sub (by omega:1≤ m₀)];norm_num
  have hcR:4*((m₀ - 1:ℕ):ℝ)^2*((qX m₀ ct - 2:ℕ):ℝ) ≤
    (dimBound m₀:ℝ)^2*((2*(m₀ - 1) - s:ℕ):ℝ)^2:=by
   exact_mod_cast h5
  rw [h8,h6] at hcR
  nlinarith
theorem qiv (D:qdd) {n:ℕ} (h31:13≤ n) (σ:P n) (hσ:σ≠1) :
  vp n σ ((vu σ:ℝ)/(2*((n:ℝ) - 1))):=by
 let s:=vu σ
 have h17:σ.cycleType.sum=s:=(vv σ).symm
 have h27:s≤ n:=by have:=vb σ;omega
 have h16:σ.cycleType≠0:=by
  intro h0
  have h11:σ.support.card=0:=by rw [← Equiv.Perm.sum_cycleType,h0];simp
  exact hσ (Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp h11))
 have h18:2≤ s:=by
  obtain ⟨c,hc⟩:=Multiset.exists_mem_of_ne_zero h16
  have hc2:=Equiv.Perm.two_le_of_mem_cycleType hc
  have hle:c≤ σ.cycleType.sum:=Multiset.le_sum_of_mem hc
  omega
 let ct:=σ.cycleType.sort (·≤ ·)
 have h12:Multiset.ofList ct=σ.cycleType:=Multiset.sort_eq σ.cycleType (·≤ ·)
 have h3:ct.Pairwise (·≤ ·):=Multiset.pairwise_sort σ.cycleType (·≤ ·)
 have h6:∀ x∈ct,2≤ x:=fun x hx=>by
  have:x∈σ.cycleType:=by rw [← h12];exact hx
  exact Equiv.Perm.two_le_of_mem_cycleType this
 have h7:ct.sum=s:=by
  have:(Multiset.ofList ct).sum=s:=by rw [h12];exact h17
  simpa [Multiset.sum_coe] using this
 have h2:∀ (m₀:ℕ),4≤ m₀→ m₀≤ n→ s≤ m₀ →
   (∀ τ:P m₀,τ.cycleType=σ.cycleType→ vp m₀ τ ((s:ℝ)/(2*((m₀:ℝ) - 1)))) →
   vp n σ ((s:ℝ)/(2*((n:ℝ) - 1))):=by
  intro m₀ hm4 hm_le hsm hbase
  have h5:σ.cycleType.sum≤ m₀:=by omega
  obtain ⟨τ,hτct⟩:=D.hExistsPerm σ.cycleType (fun c hc=>Equiv.Perm.two_le_of_mem_cycleType hc) h5
  have h8:(0:ℝ)< (m₀:ℝ) - 1:=by
   have:(4:ℝ)≤ (m₀:ℝ):=by exact_mod_cast hm4
   linarith
  have hγ_nn:(0:ℝ)≤ (s:ℝ)/(2*((m₀:ℝ) - 1)):=div_nonneg (Nat.cast_nonneg s) (by linarith)
  have h28:=D.hTel hm4 hm_le σ τ hγ_nn hτct.symm (hbase τ hτct)
  have h24:(((m₀:ℝ) - 1)/((n:ℝ) - 1))*((s:ℝ)/(2*((m₀:ℝ) - 1))) =
    (s:ℝ)/(2*((n:ℝ) - 1)):=by
   have hn1:((n:ℝ) - 1)≠0:=by
    have:(13:ℝ)≤ (n:ℝ):=by exact_mod_cast h31
    linarith
   field_simp [h8.ne',hn1]
  rwa [h24] at h28
 by_cases hs4:s≤ 4
 ·have h14:ct∈vJ s 2:=zr (by omega) h6 h3 h7
  have h10:(s=2∧ct=[2])∨(s=3∧ct=[3])∨(s=4∧ct=[4])∨(s=4∧ct=[2,2]):=by
   interval_cases s
   ·rw [qlv] at h14;simp at h14;exact Or.inl ⟨rfl,h14⟩
   ·rw [qlw] at h14;simp at h14;exact Or.inr (Or.inl ⟨rfl,h14⟩)
   ·rw [qlx] at h14;simp at h14
    rcases h14 with h | h
    ·exact Or.inr (Or.inr (Or.inr ⟨rfl,h⟩))
    ·exact Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))
  rcases h10 with ⟨hs2,hct2⟩ | ⟨hs3,hct3⟩ | ⟨hs4',hct4⟩ | ⟨hs4',hct22⟩
  ·refine h2 4 (by omega) (by omega) (by omega) (fun τ hτ=>?_)
   have h1:=D.hGapS4Swap τ (by rw [hτ,← h12,hct2])
   rw [hs2];norm_num at h1 ⊢;exact h1
  ·refine h2 5 (by omega) (by omega) (by omega) (fun τ hτ=>?_)
   rw [hs3];exact zu D 5 3 (by omega) [3] rfl (by omega) τ (by rw [hτ,← h12,hct3]) (by decide) (by decide)
  ·refine h2 5 (by omega) (by omega) (by omega) (fun τ hτ=>?_)
   rw [hs4'];exact zu D 5 4 (by omega) [4] rfl (by omega) τ (by rw [hτ,← h12,hct4]) (by decide) (by decide)
  ·refine h2 7 (by omega) (by omega) (by omega) (fun τ hτ=>?_)
   rw [hs4'];exact zu D 7 4 (by omega) [2,2] rfl (by omega) τ (by rw [hτ,← h12,hct22]) (by decide) (by decide)
 ·have hs5:5≤ s:=by omega
  by_cases hs18:s≤ 18
  ·by_cases hexc:qjm s ct=true
   ·unfold qjm at hexc
    have hexc':=of_decide_eq_true hexc
    rcases hexc' with ⟨hs5',hct5⟩ | ⟨hs6,hct6⟩ | ⟨hs6,hct6⟩ | ⟨hs6,hct6⟩ | ⟨hs8,hct8⟩ | ⟨hs12,hct12⟩
    ·refine h2 6 (by omega) (by omega) (by omega) (fun τ hτ=>?_)
     rw [hs5'];exact zu D 6 5 (by omega) [2,3] rfl (by omega) τ (by rw [hτ,← h12,hct5]) (by decide) (by decide)
    ·refine h2 7 (by omega) (by omega) (by omega) (fun τ hτ=>?_)
     rw [hs6]
     have hτct:τ.cycleType=Multiset.ofList [2,2,2]:=by rw [hτ,← h12,hct6]
     have h23:qy τ=1:=by
      have h1:=vb τ;rw [vv,hτct] at h1;simp at h1;omega
     refine vq' (D.hTr4 (by omega) τ (by norm_num:(0:ℝ)≤ 1/2) ?_ ?_) (by norm_num)
     ·rw [h23];norm_num
     ·rw [qkg τ hτct];change _≤ ((14:ℝ)^2)*_;norm_num
    ·refine h2 7 (by omega) (by omega) (by omega) (fun τ hτ=>?_)
     rw [hs6];exact zu D 7 6 (by omega) [2,4] rfl (by omega) τ (by rw [hτ,← h12,hct6]) (by decide) (by decide)
    ·refine h2 7 (by omega) (by omega) (by omega) (fun τ hτ=>?_)
     rw [hs6];exact zu D 7 6 (by omega) [3,3] rfl (by omega) τ (by rw [hτ,← h12,hct6]) (by decide) (by decide)
    ·refine h2 9 (by omega) (by omega) (by omega) (fun τ hτ=>?_)
     rw [hs8]
     have hτct:τ.cycleType=Multiset.ofList [2,2,2,2]:=by rw [hτ,← h12,hct8]
     have h23:qy τ=1:=by
      have h1:=vb τ;rw [vv,hτct] at h1;simp at h1;omega
     refine vq' (D.hTr4 (by omega) τ (by norm_num:(0:ℝ)≤ 1/2) ?_ ?_) (by norm_num)
     ·rw [h23];norm_num
     ·rw [qis τ hτct];change _≤ ((27:ℝ)^2)*_;norm_num
    ·
     refine h2 13 (by omega) (by omega) (by omega) (fun τ hτ=>?_)
     rw [hs12]
     have hτct:τ.cycleType=Multiset.ofList [2,2,2,2,4]:=by rw [hτ,← h12,hct12]
     obtain ⟨σ',hσ'ct⟩:=D.hExistsPerm (Multiset.ofList [2,2,2,2])
      (by intro c hc;simp only [Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hc;rcases hc with rfl | rfl | rfl | rfl <;> omega)
      (by decide:(Multiset.ofList [2,2,2,2]).sum≤ 9)
     have h23:qy σ'=1:=by
      have h1:=vb σ'
      have hs8':(Multiset.ofList [2,2,2,2]).sum=8:=by decide
      rw [vv,hσ'ct,hs8'] at h1;omega
     have h9:qO 9 σ' (1/4):=by
      refine D.hTr4 (by omega) σ' (by norm_num) ?_ ?_
      ·rw [h23];norm_num
      ·rw [qis σ' hσ'ct];change _≤ ((27:ℝ)^2)*_;norm_num
     have h4:τ.cycleType=4 ::ₘ σ'.cycleType:=by
      rw [hτct,hσ'ct];decide
     have h13:=D.hPeel (by omega:13=9+4) (by omega) (by omega) σ' τ (by norm_num) h4 h9
     refine vq' h13 ?_
     have h32:Real.sqrt (4:ℝ)=2:=by
      rw [show (4:ℝ)=2^2 from by norm_num,Real.sqrt_sq (by norm_num)]
     have h30:(dimBound 13:ℝ)=65:=by change ((65:ℕ):ℝ)=65;norm_num
     simp only [Nat.cast_ofNat]
     rw [h32,h30];norm_num
   ·refine h2 s (by omega) h27 (le_refl s) (fun τ hτ=>?_)
    have hτder:τ.cycleType.sum=s:=by rw [hτ];exact h17
    have h19:=qbk D s hs5 hs18 τ hτder
    have hτsort:τ.cycleType.sort (·≤ ·)=ct:=by rw [hτ]
    rw [hτsort] at h19
    have h14:ct∈vJ s 2:=zr (by omega) h6 h3 h7
    obtain ⟨e,he_mem,he_eq,hb_eq,_⟩:=qab hs5 hs18 h14
    have hgt:=qfk hs5 hs18
    unfold qfz at hgt
    have he:=(List.all_eq_true.mp hgt) e he_mem
    rw [he_eq] at he
    have h20:qjm s ct=false:=Bool.eq_false_iff.mpr hexc
    rw [h20,Bool.false_or] at he
    have h25:e.2.1*2*(s - 1)≤ 10000*(s - 2):=of_decide_eq_true he
    refine vq' h19 ?_
    rw [← hb_eq]
    have hsR:(5:ℝ)≤ (s:ℝ):=by exact_mod_cast hs5
    have h21:((s - 1:ℕ):ℝ)=(s:ℝ) - 1:=by rw [Nat.cast_sub (by omega:1≤ s)];norm_num
    have h26:((s - 2:ℕ):ℝ)=(s:ℝ) - 2:=Nat.cast_sub (by omega:2≤ s)
    have h15:(e.2.1:ℝ)*2*((s - 1:ℕ):ℝ)≤ 10000*((s - 2:ℕ):ℝ):=by
     exact_mod_cast h25
    rw [h21,h26] at h15
    have h34:1 - (s:ℝ)/(2*((s:ℝ) - 1))=((s:ℝ) - 2)/(2*((s:ℝ) - 1)):=by
     field_simp [(by linarith:(s:ℝ) - 1≠0)];ring
    rw [h34,div_le_div_iff₀ (by norm_num:(0:ℝ)< 10000) (by linarith)]
    linarith
  ·have h33:19≤ s:=by omega
   refine h2 s (by omega) h27 (le_refl s) (fun τ hτ=>?_)
   have hτder:τ.cycleType.sum=s:=by rw [hτ];exact h17
   have h19:=qiu D s h33 τ hτder
   refine vq' h19 ?_
   have hsR:(19:ℝ)≤ (s:ℝ):=by exact_mod_cast h33
   have h34:1 - (s:ℝ)/(2*((s:ℝ) - 1))=((s:ℝ) - 2)/(2*((s:ℝ) - 1)):=by
    field_simp [(by linarith:(s:ℝ) - 1≠0)];ring
   rw [h34]
   exact qjl (by omega)
end Mod6DP
namespace H1Final
open Finset (sum_congr mem_filter mem_univ sum_comm mul_sum sum_mul sum_add_distrib sum_sub_distrib card_pos sum_const sum_ite sum_filter sum_bij card_bij sum_le_sum mem_image mem_inter univ_inter filter_mem_eq_inter card_univ sum_neg_distrib sum_div sum_eq_single sum_subset sum_singleton mem_singleton card_filter)
open OMA.S_arxiv_1804_02776 (OrderedTuple)
open scoped BigOperators
open Classical H1Proof Mod5 Mod6Tr4 Mod6DP
open Mod4 (sgnC)
private def vT (n off:ℕ):(l:List ℕ)→ off+l.sum≤ n→ List (List (Fin n))
 | [],_=>[]
 | c::rest,h =>
  ((List.finRange c).map (fun i=>⟨off+i.val,by simp [List.sum_cons] at h;omega⟩)) ::
   vT n (off+c) rest (by simp [List.sum_cons] at h;omega)
private lemma qhm {n:ℕ} (l:List ℕ) :
  ∀ (off:ℕ) (h:off+l.sum≤ n) (cyc:List (Fin n)),
   cyc∈vT n off l h→ ∀ x∈cyc,off≤ x.val:=by
 induction l with
 | nil=>intro off h cyc hmem;exact nomatch hmem
 | cons c rest ih =>
  intro off h cyc hmem
  simp only [vT,List.mem_cons] at hmem
  rcases hmem with rfl | hrest
  ·intro x hx;rw [List.mem_map] at hx;obtain ⟨i,_,rfl⟩:=hx;dsimp only;omega
  ·intro x hx;have:=ih (off+c) _ cyc hrest x hx;omega
private lemma qhb {n:ℕ} (l:List ℕ) :
  ∀ (off:ℕ) (h:off+l.sum≤ n),(vT n off l h).map List.length=l:=by
 induction l with
 | nil=>intro _ _;rfl
 | cons c rest ih=>intro off h;simp [vT,ih (off+c) _]
private lemma qhq {n:ℕ} (l:List ℕ) :
  ∀ (off:ℕ) (h:off+l.sum≤ n),(∀ c∈l,2≤ c) →
   (∀ cyc:List (Fin n),cyc∈vT n off l h→ cyc.Nodup) ∧
   (∀ cyc:List (Fin n),cyc∈vT n off l h→ 2≤ cyc.length) ∧
   (vT n off l h).Pairwise (fun c₁ c₂=>∀ x∈c₁,x∉c₂):=by
 induction l with
 | nil =>
  intro off h _
  refine ⟨?_,?_,List.Pairwise.nil⟩
  ·intro _ hm;simp [vT] at hm
  ·intro _ hm;simp [vT] at hm
 | cons c rest ih =>
  intro off h hge2
  obtain ⟨h1,h2,h3⟩:=ih (off+c) (by simp [List.sum_cons] at h;omega)
   (fun x hx=>hge2 x (List.mem_cons_of_mem c hx))
  refine ⟨?_,?_,?_⟩
  ·intro cyc hc;simp only [vT,List.mem_cons] at hc
   rcases hc with rfl | hr
   ·refine (List.nodup_finRange c).map ?_
    intro i j hij;apply Fin.ext
    have:off+i.val=off+j.val:=congrArg Fin.val hij
    omega
   ·exact h1 cyc hr
  ·intro cyc hc;simp only [vT,List.mem_cons] at hc
   rcases hc with rfl | hr
   ·simp [hge2 c List.mem_cons_self]
   ·exact h2 cyc hr
  ·simp only [vT,List.pairwise_cons]
   refine ⟨fun c₂ hc₂ x hx1 hx2=>?_,h3⟩
   rw [List.mem_map] at hx1;obtain ⟨i,_,rfl⟩:=hx1
   have hge:=qhm rest (off+c) _ c₂ hc₂ _ hx2
   have hi:=i.isLt
   dsimp only at hge;omega
lemma qdr {n:ℕ} (ct:Multiset ℕ)
  (h7:∀ c∈ct,2≤ c) (h6:ct.sum≤ n) :
  ∃ σ:P n,σ.cycleType=ct:=by
 let l:=ct.toList
 have h5:Multiset.ofList l=ct:=Multiset.coe_toList ct
 have h0:∀ c∈l,2≤ c:=fun c hc=>h7 c (by rw [← h5];exact hc)
 have h4:0+l.sum≤ n:=by
  have:l.sum=ct.sum:=by rw [← h5,Multiset.sum_coe]
  omega
 obtain ⟨h1,h2,h3⟩:=qhq l 0 h4 h0
 refine ⟨qm (vT n 0 l h4),?_⟩
 rw [qN _ h1 h2 h3,qhb,h5]
private lemma qdo :
  (Equiv.swap (0:Fin 3) 1).cycleType={2}:=by
 have hne:(0:Fin 3)≠1:=by decide
 rw [(Equiv.Perm.isCycle_swap hne).cycleType,Equiv.Perm.card_support_swap hne]
private lemma qde (s:Multiset ℕ) (h:∀ x∈s,2≤ x) :
  2*s.card≤ s.sum:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons a t ih =>
  have ha:=h a (Multiset.mem_cons_self a t)
  have ht:=ih (fun x hx=>h x (Multiset.mem_cons_of_mem hx))
  simp only [Multiset.card_cons,Multiset.sum_cons]
  omega
lemma qhc:vp 3 (Equiv.swap (0:Fin 3) 1) 1:=by
 intro f hf
 have h13:∀ g:P 3,opR (q1 (Equiv.swap (0:Fin 3) 1)) f g=0:=by
  intro g
  have hcc:q3 (Equiv.swap (0:Fin 3) 1)=Finset.univ.filter (fun π:P 3=>sgn π=-1):=by
   ext π
   simp only [q3,mem_filter,mem_univ,true_and]
   have h5:(Equiv.swap (0:Fin 3) 1).cycleType={2}:=qdo
   rw [h5]
   constructor
   ·intro hct
    have h12:=Equiv.Perm.sign_of_cycleType π
    rw [hct] at h12
    unfold sgn OMA.S_arxiv_1804_02776.permutationSign
    rw [h12];norm_num
   ·intro hsgn
    have h15:π≠1:=by
     intro h1;subst h1
     have:sgn (1:P 3)=1:=OMA.R_arxiv_1804_02776_R1.permutationSign_one
     linarith
    have h2:π.cycleType.sum≤ 3:=by
     rw [Equiv.Perm.sum_cycleType];exact le_trans (Finset.card_le_univ _) (by simp)
    have h7:π.cycleType≠0:=by
     intro h0
     have:π.support.card=0:=by rw [← Equiv.Perm.sum_cycleType,h0];simp
     exact h15 (Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp this))
    have h9:π.cycleType.card=1:=by
     by_contra hne
     have h8:2≤ π.cycleType.card:=by
      have:=Multiset.card_pos.mpr h7;omega
     have h11:=qde π.cycleType (fun x hx=>Equiv.Perm.two_le_of_mem_cycleType hx)
     omega
    obtain ⟨a,ha⟩:=Multiset.card_eq_one.mp h9
    rw [ha] at h2 ⊢
    simp only [Multiset.sum_singleton] at h2
    have ha2:2≤ a:=Equiv.Perm.two_le_of_mem_cycleType (by rw [ha];simp)
    have h3:a=2∨a=3:=by omega
    rcases h3 with rfl | rfl
    ·rfl
    ·exfalso
     have h12:=Equiv.Perm.sign_of_cycleType π
     rw [ha] at h12
     unfold sgn OMA.S_arxiv_1804_02776.permutationSign at hsgn
     rw [h12] at hsgn
     norm_num at hsgn
  unfold opR q1
  rw [hcc]
  simp_rw [ite_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]
  have h10:(∑ π∈Finset.univ.filter (fun π:P 3=>sgn π=-1),f (g*π))=0:=by
   have h14:∀ π:P 3,(if sgn π=-1 then f (g*π) else 0)=((1 - sgn π)/2)*f (g*π):=fun π=>by
    have hsq:=vC π
    have hpm:sgn π=1∨sgn π=-1:=sq_eq_one_iff.mp hsq
    rcases hpm with h | h
    ·rw [h];norm_num
    ·rw [h];norm_num
   rw [sum_filter]
   simp_rw [h14]
   have h6:(∑ π:P 3,((1 - sgn π)/2)*f (g*π)) =
     (1/2)*(∑ π:P 3,f (g*π)) - (1/2)*sgn g*(∑ π:P 3,sgn (g*π)*f (g*π)):=by
    have hsq:=vC g
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl (fun π _=>?_)
    rw [qS]
    calc ((1 - sgn π)/2)*f (g*π)
      = (1/2)*f (g*π) - (1/2)*((sgn g)^2*sgn π*f (g*π)):=by rw [hsq];ring
     _=(1/2)*f (g*π) - (1/2)*sgn g*(sgn g*sgn π*f (g*π)):=by ring
   rw [h6,zA g f,zA g (fun x=>sgn x*f x),hf.1,hf.2]
   ring
  rw [h10,mul_zero]
 have h4:q2 f (opR (q1 (Equiv.swap (0:Fin 3) 1)) f)=0:=by
  unfold q2;simp [h13]
 rw [h4];simp
lemma qhd (τ:P 4) (hct:τ.cycleType=Multiset.ofList [2]) :
  vp 4 τ (1/3):=by
 have h4:=qca (by omega:3≤ 3) (Equiv.swap (0:Fin 3) 1) (by norm_num) qhc
 have h0:(qF (Equiv.swap (0:Fin 3) 1)).cycleType=τ.cycleType:=by
  rw [qcv,qdo,hct];rfl
 have h1:=wY h0 h4
 intro f hf
 have hb:=h1 f hf
 have hnn:=vD f
 norm_num at hb ⊢
 nlinarith
private lemma qax {n k:ℕ} (hk:0< k) (v:qJ k (n+k)) (r:Fin k) :
  qf v (v.1 r)=v.1 (qu r):=by
 change qn v (qs n k ((qn v)⁻¹ (v r)))=v (qu r)
 rw [← wi v r,qY]
 have hcc:qs n k ⟨n+r.val,by omega⟩=⟨n+(qu r).val,by omega⟩:=by
  apply Fin.ext
  rw [wR hk (by dsimp;omega)]
  dsimp [qu];rw [Nat.add_sub_cancel_left]
 rw [hcc,wi v (qu r)]
lemma qay {n k:ℕ} (hk:2≤ k) (f:P (n+k)→ ℝ) :
  qan n k f=opR (qg n k) f:=by
 ext g
 unfold qan qi opR qg
 have h4:Fintype.card (qJ k (n+k))*n.factorial=(n+k).factorial:=by
  rw [qhu]
  have h:=zB (m:=n+k) (k:=k) (by omega)
  simpa [Nat.add_sub_cancel] using h
 have hN:(Fintype.card (qJ k (n+k)):ℝ)*(n.factorial:ℝ)=((n+k).factorial:ℝ):=by
  exact_mod_cast h4
 have h2:((n+k).factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
 have h7:(Fintype.card (qJ k (n+k)):ℝ)≠0:=by
  intro h0;rw [h0,zero_mul] at hN;exact h2 hN.symm
 have h6:(n.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
 have h8:(1/(Fintype.card (qJ k (n+k)):ℝ)) *
   ∑ v:qJ k (n+k),(1/(n.factorial:ℝ))*∑ h:P n,f (g*qf v*q7 v h) =
   (1/((n+k).factorial:ℝ))*∑ v:qJ k (n+k),∑ h:P n,f (g*(qf v*q7 v h)):=by
  simp_rw [← mul_sum,mul_assoc]
  have h3:(1/(Fintype.card (qJ k (n+k)):ℝ))*(1/(n.factorial:ℝ)) =
    1/((n+k).factorial:ℝ):=by
   rw [← hN];field_simp [h7,h6]
  rw [← mul_assoc,h3]
 rw [h8]
 have h5:∀ v:qJ k (n+k),
   (∑ h:P n,f (g*(qf v*q7 v h))) =
    ∑ π:P (n+k),if v∈q4 k (n+k) π then f (g*π) else 0:=by
  intro v
  have h1:∀ π:P (n+k),v∈q4 k (n+k) π↔∃ h:P n,qf v*q7 v h=π:=by
   intro π
   rw [q4,mem_filter]
   simp only [mem_univ,true_and]
   constructor
   ·intro hv
    have h9:∀ r:Fin k,((qf v)⁻¹*π) (v r)=v r:=fun r=>by
     change (qf v)⁻¹ (π (v.1 r))=v.1 r
     rw [hv r,← qax (by omega) v r,qY]
    obtain ⟨h,hh⟩:=(qeb v ((qf v)⁻¹*π)).mpr h9
    exact ⟨h,by rw [hh];group⟩
   ·rintro ⟨h,rfl⟩ r
    change qf v (q7 v h (v r))=v.1 (qu r)
    rw [qbm v h r]
    exact qax (by omega) v r
  rw [← sum_filter]
  refine sum_bij (fun h _=>qf v*q7 v h) ?_ ?_ ?_ ?_
  ·intro h _;rw [mem_filter];exact ⟨mem_univ _,(h1 _).mpr ⟨h,rfl⟩⟩
  ·intro h₁ _ h₂ _ heq
   exact qgf v (mul_left_cancel heq)
  ·intro π hπ;rw [mem_filter] at hπ
   obtain ⟨h,rfl⟩:=(h1 π).mp hπ.2
   exact ⟨h,mem_univ _,rfl⟩
  ·intro _ _;rfl
 simp_rw [h5]
 rw [sum_comm,mul_sum]
 refine sum_congr rfl (fun π _=>?_)
 rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
 ring
lemma qjd {n k:ℕ} (hk:2≤ k):sgn (qs n k)=(-1:ℝ)^(k - 1):=by
 have hct:(qs n k).cycleType={k}:=by
  rw [(qdk hk).cycleType,qbg hk]
 have h0:=Equiv.Perm.sign_of_cycleType (qs n k)
 rw [hct,Multiset.sum_singleton,Multiset.card_singleton] at h0
 unfold sgn OMA.S_arxiv_1804_02776.permutationSign
 rw [h0]
 have hk1:k+1=(k - 1)+2:=by omega
 rw [hk1,pow_add]
 rcases Nat.even_or_odd (k - 1) with ⟨r,hr⟩ | ⟨r,hr⟩
 ·rw [hr,show r+r=2*r from by ring,pow_mul,pow_mul];norm_num
 ·rw [hr,pow_add,pow_add,pow_mul,pow_mul];norm_num
lemma qds {n k:ℕ} (hk:2≤ k) (f:P (n+k)→ ℝ) :
  qao n k f=opR (qG n k) f:=by
 ext g
 have h2:=congrFun (qay (n:=n) hk (fun x=>sgn x*f x)) g
 have h0:∀ v:qJ k (n+k),sgn (qf v)=(-1:ℝ)^(k - 1):=fun v=>by
  unfold qf
  rw [qS,qS,zW,qjd hk]
  have hsq:=vC (qn v)
  calc sgn (qn v)*(-1:ℝ)^(k - 1)*sgn (qn v)
    = (sgn (qn v))^2*(-1:ℝ)^(k - 1):=by ring
   _=(-1:ℝ)^(k - 1):=by rw [hsq,one_mul]
 have h3:qao n k f g=(-1:ℝ)^(k - 1)*sgn g*qan n k (fun x=>sgn x*f x) g:=by
  unfold qao qan q9 qi
  have hsq:=vC g
  have hp2:((-1:ℝ)^(k - 1))^2=1:=by
   rw [← pow_mul,mul_comm (k - 1) 2,pow_mul];norm_num
  have h1:∀ v:qJ k (n+k),
    (1/(n.factorial:ℝ))*∑ h:P n,sgn h*f (g*qf v*q7 v h) =
    (-1:ℝ)^(k - 1)*sgn g*((1/(n.factorial:ℝ)) *
     ∑ h:P n,sgn (g*qf v*q7 v h)*f (g*qf v*q7 v h)):=fun v=>by
   rw [← mul_assoc,mul_comm ((-1:ℝ)^(k - 1)*sgn g) (1/(n.factorial:ℝ)),mul_assoc]
   congr 1;rw [mul_sum];refine sum_congr rfl (fun h _=>?_)
   rw [qS,qS,h0 v,qfp v h]
   calc sgn h*f (g*qf v*q7 v h)
     = (((-1:ℝ)^(k - 1))^2*(sgn g)^2)*sgn h*f (g*qf v*q7 v h):=by rw [hp2,hsq];ring
    _=(-1:ℝ)^(k - 1)*sgn g*(sgn g*(-1:ℝ)^(k - 1)*sgn h*f (g*qf v*q7 v h)):=by ring
  simp_rw [h1,← mul_sum];ring
 rw [h3,h2]
 unfold opR qG
 rw [mul_sum]
 refine sum_congr rfl (fun π _=>?_)
 dsimp only
 rw [qS];have hsq:=vC g
 calc (-1:ℝ)^(k - 1)*sgn g*(qg n k π*(sgn g*sgn π*f (g*π)))
   = (sgn g)^2*((-1:ℝ)^(k - 1)*sgn π*qg n k π*f (g*π)):=by ring
  _=(-1:ℝ)^(k - 1)*sgn π*qg n k π*f (g*π):=by rw [hsq,one_mul]
lemma qeo :
  ∀ (m:ℕ),5≤ m →
   ∀ (E:Submodule ℂ (Equiv.Perm (Fin m)→ ℂ)),
    E≠⊥ →
    (∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (g⁻¹*x))∈E) →
    (∀ g:Equiv.Perm (Fin m),∀ f∈E,(fun x=>f (x*g))∈E) →
    (∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then f g else 0)=0) →
    (∀ f∈E,∀ a b:Fin m,(∑ g:Equiv.Perm (Fin m),if g a=b then sgnC g*f g else 0)=0) →
    (Mod4.dimBound m)^2≤ Module.finrank ℂ E :=
 fun _ hm E hne hl hr hp hm'=>Mod4.qeg hm E hne hl hr hp hm'
lemma qjt {m n k:ℕ} (hm:m=n+k) (hk:2≤ k) (hn:k+2≤ n)
  (σ:P n) (τ:P m) {μ:ℝ} (hμ:0≤ μ)
  (hct:τ.cycleType=k ::ₘ σ.cycleType) (hb:qO n σ μ) :
  qO m τ (μ+Real.sqrt (k:ℝ)/(Mod4.dimBound m:ℝ)):=by
 subst hm
 have h0:(qs n k*qp σ).cycleType=τ.cycleType:=by
  rw [qba hk,hct]
 refine qcz h0 ?_
 intro f hf
 have h1:=qiy (by omega:2≤ n) σ hμ hb f
 rw [qay hk f,qds hk f] at h1
 have h2:=qia qeo hk hn (sgn σ) (vC σ) f hf
 linarith
noncomputable def qly:qdd where
 hCent:=fun {m} hm σ {M} hM hU1 hcent=>by
  refine qej qeo hm σ hM hU1 ?_
  have hc:=wl σ
  have h0:(0:ℝ)< ((q3 σ).card:ℝ):=Nat.cast_pos.mpr (qat σ)
  have heq:(m.factorial:ℝ)/((q3 σ).card:ℝ)=(zO m σ.cycleType:ℝ):=by
   rw [div_eq_iff h0.ne',mul_comm,← Nat.cast_mul,hc]
  rw [heq];exact hcent
 hTr4:=fun {m} hm σ {M} hM hU1 htr4=>qhz qeo hm σ hM hU1 htr4
 hPeel:=fun {m n k} hm hk hn σ τ {μ} hμ hct hb=>qjt hm hk hn σ τ hμ hct hb
 hTel:=fun {k n} hk4 hkn σ τ {γ} hγ hct hb=>qfn hk4 hkn σ τ hct hγ hb
 hGapS4Swap:=qhd
 hExistsPerm:=qdr
end H1Final
theorem OMA.solution:OMA.R_arxiv_1804_02776_R1.H1 :=
 ⟨13,by omega,fun n hn w hw _ hw0 hw1 hconj =>
  H1Proof.qaz (by omega) w hw hw0 hw1 hconj
   (fun σ hσ=>Mod6DP.qiv H1Final.qly hn σ hσ)⟩
