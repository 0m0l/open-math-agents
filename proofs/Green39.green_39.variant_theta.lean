import FormalConjectures.GreensOpenProblems.«39»
import Mathlib

/-! Adapted from Jordan's certified fixed-budget Green 39 proof, September 23, 2026.
https://conjectures.io/results/4c981fff-af7e-4fc8-bb2e-9fe13fd7f632
Integer-budget bridge through G39Theta.bridge by @alecsphys. -/
-- uses note #514760

section
namespace gp
def degree(d:ℕ):ℕ:=2*(d+1)^2+1
theorem dg (d:ℕ):
  2<=degree d/\Odd (degree d)/\(d+1)^2<degree d:=by
 have h:0<(d+1)^2:=by positivity
 exact ⟨by unfold degree;omega,⟨(d+1)^2,rfl⟩,by unfold degree;omega⟩
noncomputable section
def el(L:ℝ):ℝ:=16*L*(L+1)
def alpha(L:ℝ):ℝ:=1/(2^20*L^4)
def delta(L:ℝ):ℝ:=8*L*(L+1)*alpha L
def eR(L:ℝ):ℝ:=2*delta L
def es(L:ℝ):ℝ:=6*(L+1)*alpha L
def Er(L:ℝ):ℝ:=1/(8*el L)
def Et(L:ℝ):ℝ:=1/(4*L)
def Rp(L:ℝ):ℝ:=1-delta L+alpha L
def Pp(L:ℝ):ℝ:=1 -(2*L+1)*alpha L
def dP(L:ℝ):ℝ:=1 -(2*L+2)*alpha L
def nP(L:ℝ):ℝ:=1 -(3*L+3)*alpha L
structure PG(L:ℝ):Prop where
 aP:0<alpha L
 da:alpha L<delta L
 Eo:es L<eR L
 sT:0<es L
 rH:eR L<3/8
 ea:el L*alpha L=2*delta L
 rrs:el L*eR L<1/1024
 rmp:0<Er L
 smp:0<Et L
 mmo:Er L<Et L
 rbs:Rp L<1
 RD:5/8<Rp L
 rds:1-eR L<Rp L
 rrc:-3/8+delta L-alpha L<0
 rbt:-3/8+delta L<0
 rvf:-1+eR L+delta L-alpha L<0
 rve:-2+delta L+el L*(eR L-alpha L)<0
 rrf:Er L+eR L-1/4-alpha L<0
 rre:el L*(Er L+eR L)<1
 sRF:Et L+es L-1/4-alpha L<0
 sre:L*(Et L+es L)<3/8
 ssv:-1+(2*L-1)*es L<0
 sCO:-1+2*L*es L<0
 scl:-3/8+(L-1)*es L<0
 ssa:-3/8+L*es L<0
 SK:-delta L+L*es L<0
 sse:-es L+(L-1)*alpha L<0
 GA:nP L -(1-es L)=3*(L+1)*alpha L
 SS:5/8<nP L
 sds:1-es L<nP L
 ra:nP L<dP L
 Po:dP L<Pp L
 Ga:Pp L-dP L=alpha L
 srs:Pp L<1
theorem dG{L:ℝ}(hL:2<=L):PG L:=by
 obtain⟨x,hx,rfl⟩:∃ x:ℝ,0<=x/\L=x+2:=
   ⟨L-2,by linarith,by ring⟩
 constructor<;>
   simp only[Rp,Pp,dP,nP,
     Er,Et,eR,es,delta,alpha,el]
 all_goals
   first
   | apply sub_pos.mp
     field_simp
     ring_nf
     positivity
   | field_simp
     ring
theorem bG (d:ℕ):PG (degree d:ℝ):=
 dG (by exact_mod_cast (dg d).1)
end
end gp
end
section
open Finset(mul_sum range)
section
noncomputable section
open scoped BigOperators
namespace GS.Scalar
def normalizer (L d:ℕ):ℝ:=((L+d).choose (d+1):ℝ)
def cW (L d j:ℕ):ℝ:=
 ((L+d-j).choose (d+1):ℝ)+
  (j:ℝ)*((L+d-j).choose d:ℝ)
def nC(L d j:ℕ):ℝ:=
 if j<=L then(-1:ℝ)^j*cW L d j/normalizer L d else 0
def pS (L d c:ℕ)(t:ℝ):ℝ:=
 ∑i∈range (L-c+1),
  nC L d (c+i)*t^i/(i.factorial:ℝ)
theorem np {L d:ℕ}(hL:0<L):0<normalizer L d:=by
 unfold normalizer
 exact_mod_cast (Nat.choose_pos (show d+1<=L+d by omega))
theorem CZ(L d:ℕ):
  cW L d 0=normalizer L d:=by
 simp[cW,normalizer]
theorem WE(L d j:ℕ):0<=cW L d j:=by
 unfold cW
 positivity
theorem cw {L d j:ℕ}(hj:j<=L):
  cW L d j=
   (((L:ℝ)+(d:ℝ)*(j:ℝ))*((L+d-j).choose d:ℝ))/
    ((d:ℝ)+1):=by
 have hd:(d:ℝ)+1≠0:=by positivity
 have HB:L+d-j-d=L-j:=by omega
 have hCH:=Nat.choose_succ_right_eq (L+d-j) d
 rw [HB] at hCH
 have Hch:
   ((L+d-j).choose (d+1):ℝ)*((d:ℝ)+1)=
    ((L+d-j).choose d:ℝ)*((L:ℝ) - (j:ℝ)):=by
  have hcast:=congrArg (fun n:ℕ=>(n:ℝ)) hCH
  push_cast at hcast
  rw [Nat.cast_sub hj] at hcast
  exact hcast
 apply (eq_div_iff hd).2
 unfold cW
 nlinarith [Hch]
theorem cWt(L d:ℕ):cW L d L=(L:ℝ):=by
 have HB:L+d-L=d:=by omega
 simp[cW,HB]
theorem wE {L d j:ℕ}(hj:j<=L):
  cW L d j=
   (L:ℝ)*((L+d-j).choose d:ℝ) -
    (d:ℝ)*((L+d-j).choose (d+1):ℝ):=by
 have hCH:=Nat.choose_succ_right_eq (L+d-j) d
 rw [show L+d-j-d=L-j by omega] at hCH
 have hcast:=congrArg (fun n:ℕ=>(n:ℝ)) hCH
 push_cast at hcast
 rw [Nat.cast_sub hj] at hcast
 unfold cW
 nlinarith [hcast]
theorem cWs {L d j:ℕ} (hj:j<L):
  cW L (d+1) j=cW L (d+1) (j+1)+
   (j:ℝ)*((L+(d+1) - (j+1)).choose d:ℝ):=by
 have HB:L+(d+1) - j=(L+(d+1) - (j+1))+1:=by omega
 unfold cW
 rw [HB]
 simp only [Nat.choose_succ_succ,Nat.cast_add,Nat.cast_one]
 ring
theorem cWS {L d j:ℕ}(hj:j<L):
  cW L d (j+1)<=cW L d j:=by
 cases d with
 | zero=>
   rw [cw (show j+1<=L by omega),
    cw (Nat.le_of_lt hj)]
   simp
 | succ d=>
   rw [cWs (d:=d) hj]
   have h:0<=(j:ℝ)*((L+(d+1) - (j+1)).choose d:ℝ):=by
    positivity
   linarith
theorem We {L d j:ℕ}(hj:j<=L):
  cW L d j<=normalizer L d:=by
 induction j with
 | zero=>simp [CZ]
 | succ j ih=>
   exact (cWS (show j<L by omega)).trans
    (ih (show j<=L by omega))
theorem Nz {L d:ℕ}(hL:0<L):nC L d 0=1:=by
 rw [nC,if_pos (Nat.zero_le _),pow_zero,one_mul,CZ]
 exact div_self (ne_of_gt (np hL))
theorem NZ{L d j:ℕ}(hj:L<j):nC L d j=0:=by
 simp[nC,Nat.not_le.mpr hj]
theorem NW(L d:ℕ):
  nC L d L=(-1:ℝ)^L*(L:ℝ)/normalizer L d:=by
 simp[nC,cWt]
theorem ao {L d:ℕ}(hL:0<L)(j:ℕ):
   |nC L d j|<=1:=by
 by_cases hj:j<=L
 · rw [nC,if_pos hj,abs_div,abs_mul,abs_pow]
   simp only [abs_neg,abs_one,one_pow,one_mul,
     abs_of_nonneg (WE L d j),
     abs_of_pos (np (d:=d) hL)]
   apply (div_le_iff₀ (np (d:=d) hL)).2
   simpa using We (d:=d) hj
 · simp [nC,hj]
def Cs (d C:ℝ):ℕ->ℝ
 | 0=>1
 | 1=>d+1-C
 | n+2=>
  ((((n:ℝ)+2)+d-C)*Cs d C (n+1)+
   C*Cs d C n)/((n:ℝ)+2)
theorem cZ(d C:ℝ):Cs d C 0=1:=rfl
theorem oN(d C:ℝ):
 Cs d C 1=d+1-C:=rfl
theorem cq (d C:ℝ)(n:ℕ):
  ((n:ℝ)+2)*Cs d C (n+2)=
   (((n:ℝ)+2)+d-C)*Cs d C (n+1)+
    C*Cs d C n:=by
 rw [Cs]
 have hn:(n:ℝ)+2≠0:=by positivity
 field_simp
theorem cSb {d C:ℝ} (hC:0<=C) (hCd:C<=d) (n:ℕ):
  1<=Cs d C n/\
   Cs d C n<=Cs d C (n+1):=by
 induction n with
 | zero=>
   simp only [Nat.zero_add,cZ,oN]
   constructor
   · rfl
   · linarith
 | succ n ih=>
   have hu:1<=Cs d C (n+1):=ih.1.trans ih.2
   refine ⟨hu,?_⟩
   change Cs d C (n+1)<=Cs d C (n+2)
   apply le_of_mul_le_mul_left (a:=(n:ℝ)+2) ?_ (by positivity)
   have hrec:=cq d C n
   have hp:0<=(d - C)*Cs d C (n+1):=
    mul_nonneg (sub_nonneg.mpr hCd) (zero_le_one.trans hu)
   have hq:0<=C*Cs d C n:=
    mul_nonneg hC (zero_le_one.trans ih.1)
   nlinarith [hrec,hp,hq]
theorem cSs (d C:ℝ)(n:ℕ):
  ((n:ℝ)+1)*Cs d C (n+1)=
   (d+1)*(∑i∈range (n+1),Cs d C i) -
    C*Cs d C n:=by
 induction n with
 | zero=>simp [Cs]
 | succ n ih=>
   have hrec:=cq d C n
   simp only [Nat.cast_succ]
   rw [Finset.sum_range_succ]
   nlinarith [ih,hrec]
theorem wm {L d C t u v s:ℝ}
  (hd:0<=d) (hC:0<=C) (Ht:t<=L) (Hv:v<=u) (hu:0<=u)
  (hrec:t*u=(d+1)*s - C*v):
  (L - d*C)*u<=(d+1)*(L*u - d*s):=by
 have hp:0<=d*(L - t)*u:=
  mul_nonneg (mul_nonneg hd (sub_nonneg.mpr Ht)) hu
 have hq:0<=d*C*(u - v):=
  mul_nonneg (mul_nonneg hd hC) (sub_nonneg.mpr Hv)
 have Hr:=congrArg (fun z:ℝ=>d*z) hrec
 nlinarith [hp,hq,Hr]
theorem cSm {L d C:ℝ}
  (hC:0<=C) (hCd:C<=d) (hga:d*C<=L)
  (n:ℕ) (hn:(n:ℝ)<=L):
  (L - d*C)/(d+1)<=L*Cs d C n -
   d*(∑ i∈range n,Cs d C i):=by
 have hd:0<=d:=hC.trans hCd
 have hd1:0<d+1:=by linarith
 cases n with
 | zero=>
   simp only [cZ,Finset.sum_range_zero,mul_one,mul_zero,sub_zero]
   apply (div_le_iff₀ hd1).2
   have hL:0<=L:=(mul_nonneg hd hC).trans hga
   nlinarith [mul_nonneg hd hL,mul_nonneg hd hC]
 | succ n=>
   have hb:=cSb hC hCd n
   have hu:1<=Cs d C (n+1):=hb.1.trans hb.2
   have ht:(n:ℝ)+1<=L:=by exact_mod_cast hn
   have hrec:=cSs d C n
   have Hr:=wm hd hC ht hb.2 (zero_le_one.trans hu) hrec
   have Hn:L - d*C<=(L - d*C)*Cs d C (n+1):=by
    nlinarith [mul_nonneg (sub_nonneg.mpr hga) (sub_nonneg.mpr hu)]
   apply (div_le_iff₀ hd1).2
   nlinarith [Hr,Hn]
def Ex(C:ℝ):PowerSeries ℝ:=
 PowerSeries.mk fun n=>(-C)^n/(n.factorial:ℝ)
def binomialSeries(d:ℕ):PowerSeries ℝ:=
 PowerSeries.mk fun n=>((d+n).choose d:ℝ)
def sL(d:ℕ)(C:ℝ):PowerSeries ℝ:=
 Ex C*binomialSeries d
def cM (d:ℕ)(C:ℝ):PowerSeries ℝ:=
 Ex C*(PowerSeries.X*binomialSeries (d+1))
theorem ds (C:ℝ):
  PowerSeries.derivative ℝ (Ex C)=
   PowerSeries.C (-C)*Ex C:=by
 ext n
 simp only [PowerSeries.coeff_derivative,PowerSeries.coeff_C_mul,
  Ex,PowerSeries.coeff_mk,Nat.factorial_succ,
  Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
 have hn:(n:ℝ)+1≠0:=by positivity
 have hf:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 field_simp [hn,hf]
theorem dS (d:ℕ):
  PowerSeries.derivative ℝ (binomialSeries d)=
   PowerSeries.C ((d:ℝ)+1)*binomialSeries (d+1):=by
 ext n
 simp only [PowerSeries.coeff_derivative,PowerSeries.coeff_C_mul,
  binomialSeries,PowerSeries.coeff_mk]
 have hCH:=Nat.choose_succ_right_eq (d+n+1) d
 rw [show d+n+1-d=n+1 by omega] at hCH
 have hcast:=congrArg (fun m:ℕ=>(m:ℝ)) hCH
 push_cast at hcast
 simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,mul_comm] using hcast.symm
theorem bl (d:ℕ):
  (1-PowerSeries.X)*binomialSeries (d+1)=binomialSeries d:=by
 ext n
 cases n with
 | zero=>simp [sub_mul,binomialSeries]
 | succ n=>
   simp only [sub_mul,one_mul,map_sub,PowerSeries.coeff_succ_X_mul,
    binomialSeries,PowerSeries.coeff_mk]
   have Hpa:=congrArg (fun m:ℕ=>(m:ℝ))
    (Nat.choose_succ_succ (d+n+1) d)
   push_cast at Hpa
   have h₁:d+1+(n+1)=(d+n+1)+1:=by omega
   have h₂:d+1+n=d+n+1:=by omega
   have h₃:d+(n+1)=d+n+1:=by omega
   rw [h₁,h₂,h₃]
   linarith
theorem di (d:ℕ)(C:ℝ):
  (1-PowerSeries.X)*PowerSeries.derivative ℝ (sL d C)=
   (PowerSeries.C ((d:ℝ)+1-C)+
    PowerSeries.C C*PowerSeries.X)*sL d C:=by
 unfold sL
 rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,
  ds,dS]
 simp only [map_sub,map_neg]
 linear_combination PowerSeries.C ((d:ℝ)+1)*Ex C*bl d
theorem sZ (d:ℕ)(C:ℝ):
  PowerSeries.coeff 0 (sL d C)=1:=by
 simp [sL,PowerSeries.coeff_mul,Ex,binomialSeries]
theorem sSC (d:ℕ) (C:ℝ):
  PowerSeries.coeff 1 (sL d C)=(d:ℝ)+1 - C:=by
 have h:=congrArg (PowerSeries.coeff 0) (di d C)
 simpa only [sub_mul,one_mul,add_mul,mul_assoc,map_sub,map_add,
  PowerSeries.coeff_zero_X_mul,PowerSeries.coeff_C_mul,
  PowerSeries.coeff_derivative,Nat.cast_zero,zero_add,mul_one,
  sub_zero,mul_zero,add_zero,sZ] using h
theorem ssc (d:ℕ) (C:ℝ) (n:ℕ):
  ((n:ℝ)+2)*PowerSeries.coeff (n+2) (sL d C)=
   (((n:ℝ)+2)+(d:ℝ) - C)*
     PowerSeries.coeff (n+1) (sL d C)+
    C*PowerSeries.coeff n (sL d C):=by
 have h:=congrArg (PowerSeries.coeff (n+1)) (di d C)
 simp only [sub_mul,one_mul,add_mul,mul_assoc,map_sub,map_add,
  PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
  PowerSeries.coeff_derivative,Nat.cast_add,Nat.cast_one] at h
 nlinarith [h]
theorem sSc (d:ℕ) (C:ℝ) (n:ℕ):
  PowerSeries.coeff n (sL d C)=Cs (d:ℝ) C n:=by
 induction n using Nat.strong_induction_on with
 | h n ih=>
   cases n with
   | zero=>simp [sZ,cZ]
   | succ n=>
    cases n with
    | zero=>simp [sSC,oN]
    | succ n=>
     have Hh0:=ih n (by omega)
     have hh1:=ih (n+1) (by omega)
     have hrec:=ssc d C n
     rw [Hh0,hh1] at hrec
     change PowerSeries.coeff (n+2) (sL d C)=_
     rw [Cs]
     apply (eq_div_iff (show (n:ℝ)+2≠0 by positivity)).2
     nlinarith [hrec]
theorem dI(d:ℕ)(C:ℝ):
  (1-PowerSeries.X)*cM d C=
   PowerSeries.X*sL d C:=by
 unfold cM sL
 linear_combination PowerSeries.X*Ex C*bl d
theorem cSc (d:ℕ) (C:ℝ) (n:ℕ):
  PowerSeries.coeff n (cM d C)=
   ∑ i∈range n,PowerSeries.coeff i (sL d C):=by
 induction n with
 | zero=>simp [cM]
 | succ n ih=>
   have h:=congrArg (PowerSeries.coeff (n+1)) (dI d C)
   simp only [sub_mul,one_mul,map_sub,PowerSeries.coeff_succ_X_mul] at h
   rw [Finset.sum_range_succ,← ih]
   linarith [h]
theorem Ssc (d:ℕ)(C:ℝ)(n:ℕ):
  PowerSeries.coeff n (sL d C)=
   ∑i∈range (n+1),
    ((-C)^i/(i.factorial:ℝ))*((d+(n-i)).choose d:ℝ):=by
 rw [sL,PowerSeries.coeff_mul,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp only [Ex,binomialSeries,PowerSeries.coeff_mk]
theorem cXb (d n:ℕ):
  PowerSeries.coeff n (PowerSeries.X*binomialSeries (d+1))=
   ((d+n).choose (d+1):ℝ):=by
 cases n with
 | zero=>simp
 | succ n=>
   simp only [PowerSeries.coeff_succ_X_mul,binomialSeries,PowerSeries.coeff_mk]
   congr 2
   omega
theorem csc (d:ℕ)(C:ℝ)(n:ℕ):
  PowerSeries.coeff n (cM d C)=
   ∑i∈range (n+1),
    ((-C)^i/(i.factorial:ℝ))*((d+(n-i)).choose (d+1):ℝ):=by
 rw [cM,PowerSeries.coeff_mul,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp only [Ex,PowerSeries.coeff_mk,cXb]
theorem snC {L d c i:ℕ}(hL:0<L)(hi:c+i<=L):
  ((-1:ℝ)^c*normalizer L d)*nC L d (c+i)=
   (-1:ℝ)^i*cW L d (c+i):=by
 have hs:(-1:ℝ)^c*(-1)^c=1:=by rw [←mul_pow];norm_num
 rw [nC,if_pos hi,pow_add]
 have hB:=(np (d:=d) hL).ne'
 field_simp [hB]
 linear_combination cW L d (c+i)*hs
theorem ID {L d c:ℕ} (hL:0<L) (hc:c<=L) (C:ℝ):
  (-1:ℝ)^c*normalizer L d*pS L d c C=
   (L:ℝ)*PowerSeries.coeff (L - c) (sL d C) -
    (d:ℝ)*PowerSeries.coeff (L - c) (cM d C):=by
 rw [pS,mul_sum,Ssc,csc,
  mul_sum,mul_sum,← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 have hci:c+i<=L:=by have:=Finset.mem_range.mp hi;omega
 have h:=snC (d:=d) hL hci
 rw [wE hci,show L+d-(c+i)=d+(L-c-i) by omega] at h
 rw [neg_pow]
 linear_combination C^i/i.factorial*h
theorem iD {L d c:ℕ}(hL:0<L)(hc:c<=L)(C:ℝ):
  (-1:ℝ)^c*normalizer L d*pS L d c C=
   (L:ℝ)*Cs (d:ℝ) C (L-c) -
    (d:ℝ)*(∑i∈range (L-c),Cs (d:ℝ) C i):=by
 rw [ID hL hc,cSc]
 simp_rw [sSc]
theorem pH {L d c:ℕ}{C:ℝ}
  (hL:0<L)(hc:c<=L)(hC:0<=C)(hCd:C<=(d:ℝ))
  (hga:(d:ℝ)*C<=(L:ℝ)):
  ((L:ℝ) - (d:ℝ)*C)/(((d:ℝ)+1)*normalizer L d)<=
   (-1:ℝ)^c*pS L d c C:=by
 rw [←div_div,div_le_iff₀ (np (d:=d) hL),mul_right_comm,
  iD hL hc]
 exact cSm hC hCd hga _ (Nat.cast_le.mpr (Nat.sub_le L c))
def BD(L u:ℕ):ℝ:=
 ((L:ℝ) -(u:ℝ)^2)/(((u:ℝ)+1)*normalizer L u)
theorem bP {L u:ℕ} (h:u^2<L):0<BD L u:=by
 have hL:0<L:=lt_of_le_of_lt (Nat.zero_le _) h
 have h':(u:ℝ)^2<L:=by exact_mod_cast h
 exact div_pos (sub_pos.mpr h') (mul_pos (by positivity) (np hL))
theorem BU {L u c:ℕ} {t:ℝ} (h:u^2<L)
  (hc:c<=L) (ht:0<=t) (Ht:t<=(u:ℝ)):
  BD L u<=(-1:ℝ)^c*pS L u c t:=by
 have hL:0<L:=lt_of_le_of_lt (Nat.zero_le _) h
 have hs:(u:ℝ)^2<=L:=by exact_mod_cast h.le
 have HT:(u:ℝ)*t<=(u:ℝ)^2:=by
  simpa only [pow_two] using mul_le_mul_of_nonneg_left Ht (Nat.cast_nonneg u)
 exact (div_le_div_of_nonneg_right (sub_le_sub_left HT _)
  (mul_nonneg (by positivity) (np hL).le)).trans
  (pH hL hc ht Ht (HT.trans hs))
abbrev bD(d:ℕ):ℕ:=2*(d+1)^2+1
theorem bg(d:ℕ):(d+1)^2<bD d:=by
 unfold bD
 omega
theorem bsm (d:ℕ) {c:ℕ} {t:ℝ} (hc:c<=bD d)
  (ht:0<=t) (Ht:t<=((d+1:ℕ):ℝ)):
  0<BD (bD d) (d+1)/\
   BD (bD d) (d+1)<=
    (-1:ℝ)^c*pS (bD d) (d+1) c t:=
 ⟨bP (bg d),
  BU (bg d) hc ht Ht⟩
end GS.Scalar
end
end
end
section
open Finset(card_powersetCard mem_powersetCard mem_range mul_sum range sum_congr)
section
noncomputable section
open scoped BigOperators
namespace GS
universe u v
noncomputable def uP{α:Type u}(sample:Finset α)
  (event:α->Prop):ℝ:=by
 classical
 exact((sample.filter event).card:ℝ)/(sample.card:ℝ)
noncomputable def uM{α:Type u}(sample:Finset α)
  (f:α->ℝ):ℝ:=
 (∑a∈sample,f a)/(sample.card:ℝ)
def eS {α:Type u}(U:Finset α)(k:ℕ):Finset (Finset α):=
 U.powersetCard k
noncomputable def cS{α:Type u}{ι:Type v}(I:Finset ι)
  (support:ι->Finset α)(weight:ι->ℝ)(B:Finset α):ℝ:=by
 classical
 exact∑i∈I,if support i⊆B then weight i else 0
theorem Sb (m n:ℕ) (hm:m<=n+1) {f:ℕ->ℝ} {B:ℝ}
  (hB:0<=B) (h:∀ i∈range m,f i<=B*(n.choose i:ℝ)):
  (∑ i∈range m,f i)<=B*2^n:=by
 refine (Finset.sum_le_sum h).trans ?_
 rw [← mul_sum]
 apply mul_le_mul_of_nonneg_left _ hB
 have total:(∑ i∈range (n+1),(n.choose i:ℝ))=2^n:=by
  exact_mod_cast Nat.sum_range_choose n
 rw [← total]
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun _ _ _=>Nat.cast_nonneg _)
theorem Ms{α:Type u}{U A:Finset α}{k:ℕ}:
  A∈eS U k↔A⊆U/\A.card=k:=by
 exact mem_powersetCard
theorem Ce{α:Type u}(U:Finset α)(k:ℕ):
  (eS U k).card=U.card.choose k:=by
 exact card_powersetCard k U
theorem Fi {α:Type u}[DecidableEq α]
  (U S:Finset α)(k:ℕ)(Hu:S⊆U)(Hk:S.card<=k):
  ((eS U k).filter (fun B=>S⊆B)).card=
   (U.card-S.card).choose (k-S.card):=by
 exact Finset.card_filter_powersetCard_subset S U k Hu Hk
variable{α:Type u}{ι:Type v}
theorem uf(sample:Finset α)(event:α->Prop)
  [DecidablePred event]:
  uP sample event=((sample.filter event).card:ℝ)/(sample.card:ℝ):=by
 unfold uP
 congr
theorem uF (sample:Finset α):
  uP sample (fun _=>False)=0:=by
 classical
 simp [uP]
theorem uc(sample:Finset α)(P Q:α->Prop)
  (h:∀ a∈sample,P a↔Q a):
  uP sample P=uP sample Q:=by
 classical
 have hf:sample.filter P=sample.filter Q:=Finset.filter_congr h
 simp only[uP,hf]
theorem uz (sample:Finset α):
  uM sample (fun _=>0)=0:=by
 simp [uM]
theorem Um (sample:Finset α)(c:ℝ)(f:α->ℝ):
  uM sample (fun a=>c*f a)=c*uM sample f:=by
 unfold uM
 rw [←mul_sum,mul_div_assoc]
theorem ui (sample:Finset α)(event:α->Prop)
  [DecidablePred event]:
  uP sample event=uM sample (fun a=>if event a then 1 else 0):=by
 classical
 simp [uP,uM]
 congr
theorem Us (sample:Finset α)(I:Finset ι)(f:ι->α->ℝ):
  uM sample (fun a=>∑i∈I,f i a)=
   ∑i∈I,uM sample (f i):=by
 simp only [uM,←Finset.sum_div]
 rw [Finset.sum_comm]
theorem Ue [DecidableEq α]
  (U S:Finset α) (k:ℕ) (Hu:S⊆U) (Hk:S.card<=k):
  uP (eS U k) (fun B=>S⊆B)=
   (((U.card - S.card).choose (k - S.card):ℕ):ℝ)/
    (U.card.choose k:ℝ):=by
 classical
 rw [uf]
 have hc:=Fi U S k Hu Hk
 have hc':((eS U k).filter (fun B=>S⊆B)).card=
   (U.card - S.card).choose (k - S.card):=by
  convert hc using 1
 rw [hc',Ce]
end GS
namespace GS.DS
universe u v
noncomputable def fR(N n j:ℕ):ℝ:=
 (n.descFactorial j:ℝ)/(N.descFactorial j:ℝ)
theorem fZ(N n:ℕ):fR N n 0=1:=by
 simp[fR]
theorem fN(N n j:ℕ):0<=fR N n j:=by
 unfold fR
 positivity
theorem Fe{N n j:ℕ}(h:n<j):
  fR N n j=0:=by
 simp[fR,Nat.descFactorial_eq_zero_iff_lt.mpr h]
theorem fl (N n j:ℕ):
  fR N n (j+1)=
   ((n-j:ℕ):ℝ)/((N-j:ℕ):ℝ)*fR N n j:=by
 simp only [fR,Nat.descFactorial_succ,Nat.cast_mul]
 exact mul_div_mul_comm _ _ _ _
theorem sb (N n s:ℕ) (HN:n<=N):
   ((n - s:ℕ):ℝ)/((N - s:ℕ):ℝ)<=(n:ℝ)/(N:ℝ):=by
 by_cases hsn:s<=n
 · by_cases Hn:s<N
   · have hN:(0:ℝ)<N:=by exact_mod_cast (Nat.zero_le s).trans_lt Hn
     have hNs:(0:ℝ)<(N - s:ℕ):=by
       exact_mod_cast Nat.sub_pos_of_lt Hn
     rw [div_le_div_iff₀ hNs hN]
     rw [Nat.cast_sub hsn,Nat.cast_sub Hn.le]
     have hhN:(n:ℝ)<=N:=by exact_mod_cast HN
     have hs:(0:ℝ)<=s:=by positivity
     nlinarith
   · have Hq:s=N:=le_antisymm (hsn.trans HN) (by omega)
     subst s
     simp only [Nat.sub_self,Nat.cast_zero,div_zero]
     positivity
 · have hns:n<=s:=by omega
   simp only [Nat.sub_eq_zero_of_le hns,Nat.cast_zero,zero_div]
   positivity
theorem FC(N n j:ℕ):
  fR N n j=(n.choose j:ℝ)/(N.choose j:ℝ):=by
 have hj:(j.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero j
 simp only[fR,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
 exact mul_div_mul_left _ _ hj
theorem ccr (N n j:ℕ) (Hn:n<=N) (Hj:j<=n):
  ((N - j).choose (n - j):ℝ)/(N.choose n:ℝ)=fR N n j:=by
 rw [FC]
 have HN:(N.choose n:ℝ)≠0:=by
  exact_mod_cast (Nat.choose_pos Hn).ne'
 have Nj:(N.choose j:ℝ)≠0:=by
  exact_mod_cast (Nat.choose_pos (Hj.trans Hn)).ne'
 apply (div_eq_div_iff HN Nj).mpr
 have h:(N.choose n:ℝ)*(n.choose j:ℝ)=
   (N.choose j:ℝ)*((N - j).choose (n - j):ℝ):=by
  exact_mod_cast Nat.choose_mul (n:=N) (k:=n) Hj
 nlinarith
theorem er {α:Type u}
   (U S:Finset α) (k:ℕ) (Hu:S⊆U) (hk:k<=U.card):
   uP (eS U k) (fun B=>S⊆B)=fR U.card k S.card:=by
 classical
 by_cases Hk:S.card<=k
 · rw [Ue U S k Hu Hk]
   exact ccr U.card k S.card hk Hk
 · have hzero:uP (eS U k) (fun B=>S⊆B)=
       uP (eS U k) (fun _=>False):=by
     apply uc
     intro B hB
     constructor
     · intro hSB
       have Hr:B.card=k:=(Ms.mp hB).2
       exact Hk (Hr ▸ Finset.card_le_card hSB)
     · exact False.elim
   rw [hzero,uF]
   exact (Fe (N:=U.card) (by omega)).symm
theorem UM {α:Type u}(sample:Finset α)
  (event:α->Prop)[DecidablePred event](c:ℝ):
  uM sample (fun a=>if event a then c else 0)=c*uP sample event:=by
 classical
 have hf:(fun a=>if event a then c else (0:ℝ))=
   (fun a=>c*(if event a then 1 else 0)):=by
  funext a
  split_ifs<;>simp
 rw [hf,Um,←ui]
theorem uS {α:Type u} {ι:Type v}
  (sample:Finset (Finset α)) (I:Finset ι)
  (support:ι->Finset α) (weight:ι->ℝ):
  uM sample (cS I support weight)=
   ∑ i∈I,weight i*uP sample (fun B=>support i⊆B):=by
 classical
 unfold cS
 rw [Us]
 apply sum_congr rfl
 intro i hi
 exact UM sample (fun B=>support i⊆B) (weight i)
end GS.DS
namespace GS.HC
open scoped BigOperators
open GS.DS
universe u
theorem Cq {α:Type u}[DecidableEq α]
  (B W:Finset α)(j:ℕ):
  ((B∩W).card.choose j:ℝ)=
   cS (W.powersetCard j) id (fun _=>1) B:=by
 classical
 have hf:(W.powersetCard j).filter (fun S=>S⊆B)=(B∩W).powersetCard j:=by
  ext S
  simp only [Finset.mem_filter,mem_powersetCard,Finset.subset_inter_iff]
  tauto
 unfold cS
 have hc:=congrArg (fun S:Finset (Finset α)=>(S.card:ℝ)) hf
 simpa only [id_eq,Finset.sum_boole,card_powersetCard] using hc.symm
theorem Uc {α:Type u} [DecidableEq α]
  (U W:Finset α) (n j:ℕ) (WU:W⊆U) (hn:n<=U.card):
  uM (eS U n) (fun B=>((B∩W).card.choose j:ℝ))=
   (W.card.choose j:ℝ)*fR U.card n j:=by
 classical
 have hf:(fun B:Finset α=>((B∩W).card.choose j:ℝ))=
   cS (W.powersetCard j) id (fun _=>1):=by
  funext B
  exact Cq B W j
 rw [hf,uS]
 calc
  (∑ S∈W.powersetCard j,
    (1:ℝ)*uP (eS U n) (fun B=>id S⊆B))=
    ∑ _S∈W.powersetCard j,fR U.card n j:=by
   apply sum_congr rfl
   intro S hS
   obtain ⟨Hw,Hr⟩:=mem_powersetCard.mp hS
   simp only [one_mul,id_eq]
   rw [er U S n (Hw.trans WU) hn,Hr]
  _=_:=by simp [card_powersetCard]
def sM(v n q:ℕ)(θ:ℝ)(j:ℕ):ℝ:=
 (θ⁻¹)^j*(q.choose j:ℝ)*fR v n j
def Sp(v n q:ℕ)(θ:ℝ):ℝ:=
 (n:ℝ)*(q:ℝ)/((v:ℝ)*θ)
def Sf(v n q:ℕ)(θ:ℝ)(i:ℕ):ℝ:=
 ((q-i:ℕ):ℝ)*(((n-i:ℕ):ℝ)/((v-i:ℕ):ℝ))*θ⁻¹
theorem Sn (v n q j:ℕ) {θ:ℝ} (Ht:0<=θ):
  0<=sM v n q θ j:=by
 unfold sM
 exact mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr Ht) _) (Nat.cast_nonneg _))
  (fN _ _ _)
theorem pQ(v n q:ℕ)(θ:ℝ)(j:ℕ):
  (∏i∈range j,Sf v n q θ i)=
   (θ⁻¹)^j*(q.descFactorial j:ℝ)*fR v n j:=by
 induction j with
 | zero=>simp[DS.fZ]
 | succ j ih=>
   rw[Finset.prod_range_succ,ih,Nat.descFactorial_succ,Nat.cast_mul,
    fl,pow_succ]
   unfold Sf
   ring
theorem Bi(v n q:ℕ)(θ:ℝ)(j:ℕ):
  sM v n q θ j=
   (∏i∈range j,Sf v n q θ i)/(j.factorial:ℝ):=by
 rw[pQ,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
 unfold sM
 have hj:(j.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero j
 field_simp[hj]
theorem SN(v n q i:ℕ){θ:ℝ}(Ht:0<=θ):
  0<=Sf v n q θ i:=by
 unfold Sf
 positivity
theorem sN(v n q:ℕ){θ:ℝ}(Ht:0<=θ):
  0<=Sp v n q θ:=by
 unfold Sp
 positivity
theorem PA (v n q i:ℕ) {θ:ℝ}
  (Hn:n<=v) (Ht:0<=θ):
  Sf v n q θ i<=Sp v n q θ:=by
 have hq:((q - i:ℕ):ℝ)<=(q:ℝ):=by exact_mod_cast Nat.sub_le q i
 have hr:=sb v n i Hn
 unfold Sf
 calc
  ((q - i:ℕ):ℝ)*(((n - i:ℕ):ℝ)/((v - i:ℕ):ℝ))*θ⁻¹<=
    (q:ℝ)*((n:ℝ)/(v:ℝ))*θ⁻¹:=
   mul_le_mul_of_nonneg_right (mul_le_mul hq hr (by positivity) (Nat.cast_nonneg _))
    (inv_nonneg.mpr Ht)
  _=_:=by simp only [Sp,div_eq_mul_inv,mul_inv_rev];ring
theorem sFl (v n q i:ℕ) {θ:ℝ}
  (HN:n<=v) (Hn:i<n) (Ht:0<θ):
  Sp v n q θ - Sf v n q θ i<=
   (i:ℝ)*((n:ℝ)+(q:ℝ))/((v:ℝ)*θ):=by
 have hv:0<(v:ℝ):=by exact_mod_cast (Nat.zero_le i).trans_lt (Hn.trans_le HN)
 have Hv:0<((v-i:ℕ):ℝ):=by exact_mod_cast Nat.sub_pos_of_lt (Hn.trans_le HN)
 have hn:((n-i:ℕ):ℝ)=(n:ℝ)-i:=Nat.cast_sub Hn.le
 have Hq:(q:ℝ)<=((q-i:ℕ):ℝ)+i:=by exact_mod_cast (show q<=q-i+i by omega)
 have hnu:(n:ℝ)*q-i*((n:ℝ)+q)<=((q-i:ℕ):ℝ)*((n-i:ℕ):ℝ):=by
  nlinarith [mul_nonneg (by linarith:0<=((q-i:ℕ):ℝ)+i-q)
   (Nat.cast_nonneg (n-i) (α:=ℝ)),sq_nonneg (i:ℝ)]
 have hr:=div_le_div_of_nonneg_left (Nat.cast_nonneg (n-i) (α:=ℝ)) Hv
  (Nat.cast_le.mpr (Nat.sub_le v i))
 have hlo:=mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (q-i))) (inv_nonneg.mpr Ht.le)
 unfold Sp Sf
 apply sub_le_iff_le_add.mpr
 calc
  _<=((q-i:ℕ):ℝ)*(((n-i:ℕ):ℝ)/v)*θ⁻¹+i*((n:ℝ)+q)/(v*θ):=by
   rw [show ((q-i:ℕ):ℝ)*(((n-i:ℕ):ℝ)/v)*θ⁻¹=
    ((q-i:ℕ):ℝ)*((n-i:ℕ):ℝ)/(v*θ) by ring,← add_div]
   apply div_le_div_of_nonneg_right _ (mul_nonneg hv.le Ht.le)
   linarith
  _<=_:=by linarith
theorem sFL (v n q i:ℕ) {θ K:ℝ}
  (HN:n<=v) (Hn:i<n) (Ht:0<θ)
  (hK:Sp v n q θ<=K):
  Sp v n q θ - Sf v n q θ i<=
   (i:ℝ)*((n:ℝ)/((v:ℝ)*θ)+K/(n:ℝ)):=by
 have hn:(0:ℝ)<n:=by exact_mod_cast (Nat.zero_le i).trans_lt Hn
 have hv:(0:ℝ)<v:=hn.trans_le (by exact_mod_cast HN)
 have Hr:(q:ℝ)/((v:ℝ)*θ)=Sp v n q θ/(n:ℝ):=by
  unfold Sp
  field_simp [hn.ne',hv.ne',Ht.ne']
 calc
  Sp v n q θ - Sf v n q θ i<=
    (i:ℝ)*((n:ℝ)+(q:ℝ))/((v:ℝ)*θ):=
   sFl v n q i HN Hn Ht
  _=(i:ℝ)*((n:ℝ)/((v:ℝ)*θ)+
    Sp v n q θ/(n:ℝ)):=by rw [← Hr];ring
  _<=_:=mul_le_mul_of_nonneg_left
   (add_le_add le_rfl (div_le_div_of_nonneg_right hK hn.le)) (Nat.cast_nonneg i)
private theorem aE (a b x y : ℝ) :
  |a*x - b*y| <= |a-b| * |x| + |b| * |x-y| := by
 calc
  _ = |(a-b)*x + b*(x-y)| := by congr 1; ring
  _ <= _ := by simpa only [abs_mul] using abs_add_le ((a-b)*x) (b*(x-y))
theorem psp (a:ℕ->ℝ) {t K E:ℝ}
  (ht:0<=t) (Hk:t<=K) (hK:1<=K) (hE:0<=E)
  (j:ℕ) (ha:∀ i<j,0<=a i/\a i<=t/\t - a i<=E):
  0<=t^j - ∏ i∈range j,a i/\
   t^j - ∏ i∈range j,a i<=(j:ℝ)*E*K^j:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  have ha' (i:ℕ) (hi:i<j):=ha i (hi.trans (Nat.lt_succ_self j))
  obtain ⟨hp,he⟩:=ih ha'
  obtain ⟨hj,Hj,HJ⟩:=ha j (Nat.lt_succ_self j)
  let P:=∏ i∈range j,a i
  have hP:0<=P:=Finset.prod_nonneg fun i hi=>(ha' i (mem_range.mp hi)).1
  have PK:P<=K^j:=(sub_nonneg.mp hp).trans (pow_le_pow_left₀ ht Hk _)
  rw [pow_succ t,Finset.prod_range_succ,show t^j*t - P*a j=
   (t^j-P)*t+P*(t-a j) by ring]
  refine ⟨add_nonneg (mul_nonneg hp ht) (mul_nonneg hP (sub_nonneg.mpr Hj)),?_⟩
  calc
   _<=((j:ℝ)*E*K^j)*K+K^j*E:=
    add_le_add (mul_le_mul he Hk ht (by positivity))
     (mul_le_mul PK HJ (sub_nonneg.mpr Hj) (by positivity))
   _<=_:=by
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hK) j) hE) (sub_nonneg.mpr hK)]
theorem sbm (v n q j:ℕ){θ:ℝ}
  (Hn:n<=v)(Ht:0<=θ):
  sM v n q θ j<=
   Sp v n q θ^j/(j.factorial:ℝ):=by
 rw [Bi]
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
 simpa using Finset.prod_le_prod (s:=range j)
  (fun i _=>SN v n q i Ht)
  (fun i _=>PA v n q i Hn Ht)
theorem BI (v n q L j:ℕ) {θ K:ℝ}
  (Hn:n<=v) (Ht:0<=θ) (hK:1<=K)
  (Hk:Sp v n q θ<=K) (hj:j<=L):
  sM v n q θ j<=K^L:=by
 have ht:=sN v n q Ht
 refine (sbm v n q j Hn Ht).trans ?_
 exact (div_le_self (pow_nonneg ht j) (by exact_mod_cast Nat.factorial_pos j)).trans
  ((pow_le_pow_left₀ ht Hk j).trans (pow_le_pow_right₀ hK hj))
theorem sBM (v n q L j:ℕ){θ K:ℝ}
  (hn:0<n)(Ln:L<=n)(Hn:n<=v)(_hqv:q<=v)
  (Ht:0<θ)(hK:1<=K)(Hk:Sp v n q θ<=K)(hj:j<=L):
  |sM v n q θ j -
    Sp v n q θ^j/(j.factorial:ℝ)|<=
   (L:ℝ)^2*K^L*((n:ℝ)/((v:ℝ)*θ)+K/(n:ℝ)):=by
 let B:=(n:ℝ)/((v:ℝ)*θ)+K/n
 have hB:0<=B:=by dsimp [B];positivity
 have hh:=psp (Sf v n q θ)
  (sN v n q Ht.le) Hk hK (mul_nonneg (Nat.cast_nonneg L) hB) j<| by
   intro i hi
   refine ⟨SN _ _ _ _ Ht.le,PA _ _ _ _ Hn Ht.le,?_⟩
   exact (sFL v n q i Hn (by omega) Ht Hk).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show i<=L by omega)) hB)
 rw [Bi,abs_sub_comm,←sub_div,
  abs_of_nonneg (div_nonneg hh.1 (Nat.cast_nonneg _))]
 refine (div_le_self hh.1 (by exact_mod_cast Nat.factorial_pos j)).trans (hh.2.trans ?_)
 calc
  _<=(L:ℝ)*(L*B)*K^L:=by gcongr
  _=_:=by dsimp [B];ring
theorem cSL (v n k:ℕ) {θ K:ℝ}
  (hk:0<k) (HK:(k:ℝ)<=2*(n:ℝ)) (HN:n<=k)
  (HV:(k:ℝ)^2<=2*(v:ℝ)) (Ht:0<θ) (hT1:θ<=1) (hK:0<=K):
  (n:ℝ)/((v:ℝ)*θ)+K/(n:ℝ)<=
   2*(K+1)/((k:ℝ)*θ):=by
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 have Hn:(0:ℝ)<n:=by linarith
 have Hv:(0:ℝ)<v:=by nlinarith [sq_pos_of_pos Hk]
 have hn:(n:ℝ)*k<=2*v:=by
  nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr HN:(n:ℝ)<=k) Hk.le]
 have ht:(k:ℝ)*θ<=2*n:=(mul_le_of_le_one_right Hk.le hT1).trans HK
 have h₁:(n:ℝ)/(v*θ)<=2/(k*θ):=by
  apply (div_le_div_iff₀ (mul_pos Hv Ht) (mul_pos Hk Ht)).2
  nlinarith [mul_le_mul_of_nonneg_right hn Ht.le]
 have h₂:K/n<=(2*K)/(k*θ):=by
  apply (div_le_div_iff₀ Hn (mul_pos Hk Ht)).2
  nlinarith [mul_le_mul_of_nonneg_left ht hK]
 exact (add_le_add h₁ h₂).trans_eq (by ring)
def mE(L:ℕ)(K:ℝ):ℝ:=
 2*(L:ℝ)^2*K^L*(K+1)
theorem ER(L:ℕ){K:ℝ}(hK:0<=K):
  0<=mE L K:=by
 unfold mE
 positivity
theorem sV (v n q k L j:ℕ){θ K:ℝ}
  (hk:0<k)(Hk:(k:ℝ)<=2*(n:ℝ))(Hn:n<=k)
  (HK:(k:ℝ)^2<=2*(v:ℝ))(Ln:L<=n)(HN:n<=v)(Hq:q<=v)
  (Ht:0<θ)(hT1:θ<=1)(hK:1<=K)
  (HT:Sp v n q θ<=K)(hj:j<=L):
  |sM v n q θ j -
    Sp v n q θ^j/(j.factorial:ℝ)|<=
   mE L K/((k:ℝ)*θ):=by
 have hk':(0:ℝ)<k:=by exact_mod_cast hk
 have hn:0<n:=by exact_mod_cast (show (0:ℝ)<n by linarith)
 refine (sBM v n q L j hn Ln HN Hq Ht hK HT hj).trans ?_
 exact (mul_le_mul_of_nonneg_left
  (cSL v n k hk Hk Hn HK Ht hT1 (zero_le_one.trans hK))
  (by positivity:0<=(L:ℝ)^2*K^L)).trans_eq (by unfold mE;ring)
def Sl (a:ℕ->ℝ)(θ:ℝ)(c j:ℕ):ℝ:=
 ∑r∈range (c+1),a (j+r)*θ^(c-r)*(c.choose r:ℝ)
def pM (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)(c v n q:ℕ):ℝ:=
 if c<=L then
  ∑j∈range (L-c+1),
   (∑r∈range (c+1),
    a (j+r)*(θ⁻¹)^(j+r)*(c.choose r:ℝ))*
   (q.choose j:ℝ)*fR v n j
 else 0
theorem SSC (a:ℕ->ℝ){θ:ℝ}(Ht:θ≠0)(c j:ℕ):
  θ^(c+j)*(∑r∈range (c+1),
    a (j+r)*(θ⁻¹)^(j+r)*(c.choose r:ℝ))=
   Sl a θ c j:=by
 rw [Sl,mul_sum]
 apply sum_congr rfl
 intro r hr
 have Hr:r<=c:=by have:=mem_range.mp hr;omega
 have hp:θ^(c+j)*(θ⁻¹)^(j+r)=θ^(c-r):=by
  rw [show c+j=(c-r)+(j+r) by omega,pow_add,inv_pow,mul_assoc,
   mul_inv_cancel₀ (pow_ne_zero _ Ht),mul_one]
 calc
  θ^(c+j)*(a (j+r)*(θ⁻¹)^(j+r)*(c.choose r:ℝ))=
    (θ^(c+j)*(θ⁻¹)^(j+r))*(a (j+r)*(c.choose r:ℝ)):=by ring
  _=_:=by rw [hp];ring
theorem sCs (a:ℕ->ℝ)(θ:ℝ)(c j:ℕ):
  Sl a θ c j=a (c+j)+
   ∑r∈range c,a (j+r)*θ^(c-r)*(c.choose r:ℝ):=by
 rw [Sl,Finset.sum_range_succ]
 simp only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one]
 rw [Nat.add_comm j c]
 ring
theorem sel (a:ℕ->ℝ) {θ:ℝ}
  (ha:∀ m,|a m|<=1) (Ht:0<=θ) (hT1:θ<=1) (c j:ℕ):
  |Sl a θ c j - a (c+j)|<=(2:ℝ)^c*θ:=by
 rw [sCs,add_sub_cancel_left,mul_comm (2^c:ℝ)]
 refine (Finset.abs_sum_le_sum_abs ..).trans (Sb c c (Nat.le_succ c) Ht ?_)
 intro r hr
 have hp:θ^(c-r)<=θ:=by
  simpa using pow_le_pow_of_le_one Ht hT1 (Nat.sub_pos_of_lt (mem_range.mp hr))
 rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg Ht,Nat.abs_cast]
 apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
 exact (mul_le_mul_of_nonneg_right (ha _) (pow_nonneg Ht _)).trans (by simpa using hp)
theorem slu (a:ℕ->ℝ){θ:ℝ}
  (ha:∀ m,|a m|<=1)(Ht:0<=θ)(hT1:θ<=1)
  (L c j:ℕ)(hc:c<=L):
  |Sl a θ c j-a (c+j)|<=(2:ℝ)^L*θ:=by
 apply (sel a ha Ht hT1 c j).trans
 gcongr
 norm_num
theorem UP {α:Type u}[DecidableEq α]
  (U W:Finset α)(n m:ℕ)(b:ℕ->ℝ)(Hw:W⊆U)(hn:n<=U.card):
  uM (eS U n)
    (fun B=>∑j∈range m,b j*((B∩W).card.choose j:ℝ))=
   ∑j∈range m,b j*(W.card.choose j:ℝ)*fR U.card n j:=by
 rw [Us]
 apply sum_congr rfl
 intro j _
 rw [Um,Uc U W n j Hw hn]
 ring
theorem Ui {α:Type u} [DecidableEq α]
   (U W:Finset α) (n L c:ℕ) (a:ℕ->ℝ) (θ:ℝ)
   (Hw:W⊆U) (hn:n<=U.card):
   uM (eS U n) (fun B=>if c<=L then
       ∑ j∈range (L - c+1),
         (∑ r∈range (c+1),
           a (j+r)*(θ⁻¹)^(j+r)*(c.choose r:ℝ))*
         ((B∩W).card.choose j:ℝ)
       else 0)=pM a L θ c U.card n W.card:=by
 by_cases hc:c<=L
 · simp only [hc,↓reduceIte,pM]
   exact UP U W n (L - c+1)
     (fun j=>∑ r∈range (c+1),
       a (j+r)*(θ⁻¹)^(j+r)*(c.choose r:ℝ)) Hw hn
 · simp [hc,pM,uz]
theorem spI (a:ℕ->ℝ)(L c v n q:ℕ)
  {θ:ℝ}(Ht:θ≠0)(hc:c<=L):
  θ^c*pM a L θ c v n q=
   ∑j∈range (L-c+1),
    Sl a θ c j*sM v n q θ j:=by
 rw [pM,if_pos hc,mul_sum]
 apply sum_congr rfl
 intro j _
 rw [←SSC a Ht c j]
 simp only [sM,pow_add θ c j,inv_pow]
 field_simp [pow_ne_zero j Ht]
def cE(L:ℕ)(K:ℝ):ℝ:=
 ((L:ℝ)+1)*((2:ℝ)^L*K^L+mE L K)
theorem Ca (L:ℕ) {K:ℝ} (hK:0<K):
  0<cE L K:=by
 unfold cE
 exact mul_pos (by positivity)
  (add_pos_of_pos_of_nonneg (mul_pos (pow_pos (by norm_num) _) (pow_pos hK _))
   (ER L hK.le))
theorem pIM
  (a:ℕ->ℝ) (L c v n q k:ℕ) {θ K:ℝ}
  (ha:∀ m,|a m|<=1) (hc:c<=L)
  (hk:0<k) (HK:(k:ℝ)<=2*(n:ℝ)) (HN:n<=k)
  (Hv:(k:ℝ)^2<=2*(v:ℝ)) (Ln:L<=n) (Hn:n<=v) (Hq:q<=v)
  (Ht:0<θ) (hT1:θ<=1) (hK:1<=K) (Hk:Sp v n q θ<=K):
  |θ^c*pM a L θ c v n q -
    ∑ j∈range (L - c+1),
     a (c+j)*Sp v n q θ^j/(j.factorial:ℝ)|<=
   cE L K*(θ+1/((k:ℝ)*θ)):=by
 let D:=mE L K
 let z:=(k:ℝ)*θ
 have hz:0<=z:=mul_nonneg (Nat.cast_nonneg _) Ht.le
 have hD:0<=D:=ER L (zero_le_one.trans hK)
 let E:=(2:ℝ)^L*θ*K^L+D/z
 have hE:0<=E:=by dsimp [E];positivity
 rw [spI a L c v n q Ht.ne' hc,← Finset.sum_sub_distrib]
 refine (Finset.abs_sum_le_sum_abs ..).trans ?_
 have bound (j:ℕ) (hj:j∈range (L-c+1)):
   |Sl a θ c j*sM v n q θ j -
    a (c+j)*Sp v n q θ^j/j.factorial|<=E:=by
  have Hj:j<=L:=by have:=mem_range.mp hj;omega
  rw [mul_div_assoc]
  refine (aE ..).trans ?_
  rw [abs_of_nonneg (Sn v n q j Ht.le)]
  have hb:=slu a ha Ht.le hT1 L c j hc
  have hm:=BI v n q L j Hn Ht.le hK Hk Hj
  have he:=sV v n q k L j
   hk HK HN Hv Ln Hn Hq Ht hT1 hK Hk Hj
  exact add_le_add (mul_le_mul hb hm (Sn v n q j Ht.le) (by positivity))
   ((mul_le_mul (ha _) he (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
 calc
  _<=((L-c+1:ℕ):ℝ)*E:=by simpa [nsmul_eq_mul] using
      (range (L-c+1)).sum_le_card_nsmul _ E bound
  _<=((L:ℝ)+1)*E:=
   mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le L c) 1) hE
  _<=_:=by
   rw [cE,mul_assoc]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   dsimp only [E]
   change 2^L*θ*K^L+D/z<=(2^L*K^L+D)*(θ+1/z)
   nlinarith [mul_nonneg hD Ht.le,div_nonneg (by positivity:0<=(2:ℝ)^L*K^L) hz,
    show (2:ℝ)^L*K^L/z=2^L*K^L*(1/z) by ring,
    show D/z=D*(1/z) by ring]
end GS.HC
end
end
end
section
noncomputable section
open scoped BigOperators
namespace GS.PS
noncomputable def Sc (a:ℕ->ℝ)(θ:ℝ)(c j:ℕ):ℝ:=
 ∑r∈Finset.range (c+1),
  a (j+r)*(θ⁻¹)^(j+r)*(c.choose r:ℝ)
noncomputable def sI (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (c n:ℕ):ℝ:=
 if c<=L then
  ∑j∈Finset.range (L-c+1),Sc a θ c j*(n.choose j:ℝ)
 else 0
end GS.PS
namespace GS.HC
open Scalar PS
structure SB(k L v n:ℕ)(θ:ℝ):Prop where
 kp:0<k
 HL:(k:ℝ)<=2*(n:ℝ)
 nk:n<=k
 ssl:(k:ℝ)^2<=2*(v:ℝ)
 degree_le:L<=n
 nv:n<=v
 theta_pos:0<θ
 tl:θ<=1
def bt (d:ℕ):ℝ:=
 BD (bD d) (d+1)/
  (2*cE (bD d) (d+1:ℕ))
theorem bTp (d:ℕ):0<bt d:=
 div_pos (bP (bg d))
  (mul_pos (by norm_num) (Ca _ (by positivity)))
theorem bpe {d c v n q k:ℕ} {θ:ℝ}
  (h:SB k (bD d) v n θ) (hc:c<=bD d) (hq:q<=v)
  (ht:Sp v n q θ<=(d+1:ℕ)):
  |θ^c*pM (nC (bD d) (d+1))
    (bD d) θ c v n q -
   pS (bD d) (d+1) c (Sp v n q θ)|<=
   cE (bD d) (d+1:ℕ)*(θ+1/((k:ℝ)*θ)):=by
 have hL:0<bD d:=lt_of_le_of_lt (Nat.zero_le _) (bg d)
 exact pIM _ _ c v n q k
  (ao hL) hc h.kp h.HL h.nk h.ssl
  h.degree_le h.nv hq h.theta_pos h.tl (by exact_mod_cast Nat.le_add_left 1 d) ht
theorem bps {d c v n q k:ℕ} {θ:ℝ}
  (h:SB k (bD d) v n θ) (hc:c<=bD d) (hq:q<=v)
  (ht:Sp v n q θ<=(d+1:ℕ))
  (hsm:θ+1/((k:ℝ)*θ)<=bt d):
  BD (bD d) (d+1)/2<=
   (-1:ℝ)^c*(θ^c*pM
    (nC (bD d) (d+1)) (bD d) θ c v n q):=by
 let D:=cE (bD d) (d+1:ℕ)
 let β:=BD (bD d) (d+1)
 have hD:0<D:=Ca _ (by positivity)
 change θ+1/((k:ℝ)*θ)<=β/(2*D) at hsm
 have Hy:=(le_div_iff₀ (mul_pos (by norm_num:(0:ℝ)<2) hD)).mp hsm
 have Hr:D*(θ+1/((k:ℝ)*θ))<=β/2:=by linarith
 have HB:=(bpe h hc hq ht).trans Hr
 let I:=pM (nC (bD d) (d+1))
  (bD d) θ c v n q
 let F:=pS (bD d) (d+1) c (Sp v n q θ)
 have hs:|(-1:ℝ)^c*(θ^c*I) - (-1:ℝ)^c*F|<=β/2:=by
  simpa only [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using HB
 have hm:β<=(-1:ℝ)^c*F:=
  (bsm d hc (sN _ _ _ h.theta_pos.le) ht).2
 change β/2<=(-1:ℝ)^c*(θ^c*I)
 linarith [(abs_le.mp hs).1]
theorem uI {α:Type*} [DecidableEq α] (U W:Finset α)
  (n L c:ℕ) (a:ℕ->ℝ) (θ:ℝ) (hW:W⊆U) (hn:n<=U.card):
  uM (eS U n) (fun B=>sI a L θ c (W∩B).card)=
   pM a L θ c U.card n W.card:=by
 simpa only [sI,Sc,Finset.inter_comm W] using
  Ui U W n L c a θ hW hn
theorem LO {α:Type*} [DecidableEq α] {U W:Finset α}
  {d c n k:ℕ} {θ:ℝ} (h:SB k (bD d) U.card n θ)
  (hW:W⊆U) (hc:c<=bD d)
  (ht:Sp U.card n W.card θ<=(d+1:ℕ))
  (hsm:θ+1/((k:ℝ)*θ)<=bt d):
  BD (bD d) (d+1)/2<=
   (-1:ℝ)^c*(θ^c*uM (eS U n) (fun B=>
    sI (nC (bD d) (d+1))
     (bD d) θ c (W∩B).card)):=by
 rw [uI _ _ _ _ _ _ _ hW h.nv]
 exact bps h hc (Finset.card_le_card hW) ht hsm
end GS.HC
end
end
section
noncomputable section
open Filter Topology
open scoped Pointwise
namespace GS
universe v
abbrev SD(G:Type*):=Finset G × Finset G × Finset G × Finset G
def rC {G:Type v}[AddCommGroup G][DecidableEq G]
  (A T:Finset G)(x:G):ℕ:=
 (T.filter (fun t=>x-t∈A)).card
end GS
namespace GS.DP
universe u
variable{V:Type u}[DecidableEq V]
def fu(An P forbidden:Finset V):Finset V:=
 An \(P∪forbidden)
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
def sF(d:SD G):Finset G:=
 d.2.2.2-d.1
def sU (d:SD G):Finset G:=
 fu Finset.univ d.2.2.1 (sF d)
def sP (k:ℕ) (d:SD G):
  Finset (Finset G):=
 eS (sU d) (k - d.2.2.1.card)
def ss(d:SD G):Finset G:=
 d.2.2.1 \ d.2.1
def sC (d:SD G)(x:G):ℕ:=
 rC (ss d) d.2.2.2 x
end GS.DP
namespace GS.SM
open DP
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
def rI (d:SD G)(x:G):Finset G:=
 (d.2.2.2.image (fun t=>x-t))∩sU d
theorem Rf(d:SD G)
 (x:G):rI d x⊆sU d:=Finset.inter_subset_right
end GS.SM
namespace GS.Pr
def H(k:ℕ):ℕ:=⌊(k:ℝ)^(5/8:ℝ)⌋₊
end GS.Pr
namespace GS.Asymptotics
open Pr
theorem nt {a:ℝ}(ha:0<a):
  Tendsto (fun k:ℕ=>(k:ℝ)^a) atTop atTop:=
 (_root_.tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
theorem nZ {a:ℝ}(ha:a<0):
  Tendsto (fun k:ℕ=>(k:ℝ)^a) atTop (𝓝 0):=by
 simpa only [neg_neg,Function.comp_def] using
  (_root_.tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp
   (tendsto_natCast_atTop_atTop (R:=ℝ))
theorem nT:Tendsto Nat.sqrt atTop atTop:=by
 apply tendsto_atTop.2
 intro b
 filter_upwards [eventually_ge_atTop (b*b)] with p hp
 exact Nat.le_sqrt.mpr hp
theorem kT {ε:ℝ}(hε:ε<1):
  Tendsto (fun k:ℕ=>(k:ℝ)*(k:ℝ)^(-ε)) atTop atTop:=by
 apply (nt (sub_pos.mpr hε)).congr'
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have Hk:(0:ℝ)<k:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
 rw [Real.rpow_sub Hk,Real.rpow_one,Real.rpow_neg Hk.le]
 ring
theorem tE {ε:ℝ}(he0:0<ε)(hE1:ε<1):
  Tendsto (fun k:ℕ=>(k:ℝ)^(-ε)+
   1/((k:ℝ)*(k:ℝ)^(-ε))) atTop (𝓝 0):=by
 have hi:Tendsto (fun k:ℕ=>1/((k:ℝ)*(k:ℝ)^(-ε))) atTop (𝓝 0):=by
  apply (kT hE1).inv_tendsto_atTop.congr
  intro k
  simp only [Pi.inv_apply,one_div]
 simpa only [add_zero] using (nZ (neg_lt_zero.mpr he0)).add hi
theorem He:
  _root_.Asymptotics.IsEquivalent atTop (fun k:ℕ=>(H k:ℝ))
   (fun k:ℕ=>(k:ℝ)^(5/8:ℝ)):=
 _root_.Asymptotics.isEquivalent_nat_floor.comp_tendsto
  (nt (by norm_num:(0:ℝ)<5/8))
theorem rrt {a b:ℝ}(hab:a<b):
  Tendsto (fun k:ℕ=>(k:ℝ)^a/(k:ℝ)^b) atTop (𝓝 0):=by
 apply (nZ (sub_neg.mpr hab)).congr'
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 exact Real.rpow_sub (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)) a b
end GS.Asymptotics
namespace GS.DA
open Pr GS.Asymptotics DP HC
def Ss(ε:ℝ)(k:ℕ):ℝ:=(k:ℝ)*(k:ℝ)^(-ε)
def pC(ε C:ℝ)(k:ℕ):ℝ:=
 30*(H k:ℝ)+5*C*Ss ε k
def rM(ε C:ℝ)(k:ℕ):ℝ:=
 pC ε C k+C*Ss ε k*(H k:ℝ)
def Pc(ε C:ℝ)(k:ℕ):ℝ:=pC ε C k/(k:ℝ)
def rF(ε C:ℝ)(k:ℕ):ℝ:=rM ε C k/(k:ℝ)^(2:ℕ)
theorem sSn(ε:ℝ)(k:ℕ):0<=Ss ε k:=by
 unfold Ss
 positivity
theorem sSp (ε:ℝ){k:ℕ}(hk:0<k):0<Ss ε k:=by
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 exact mul_pos Hk (Real.rpow_pos_of_pos Hk _)
theorem sSt {ε:ℝ}(hε:ε<1):
  Tendsto (Ss ε) atTop atTop:=
 kT hε
theorem HZ {b:ℝ}(hb:(5/8:ℝ)<b):
  Tendsto (fun k:ℕ=>(H k:ℝ)/(k:ℝ)^b) atTop (𝓝 0):=by
 have he:_root_.Asymptotics.IsEquivalent atTop
   (fun k:ℕ=>(H k:ℝ)/(k:ℝ)^b)
   (fun k:ℕ=>(k:ℝ)^(5/8:ℝ)/(k:ℝ)^b):=
  He.div _root_.Asymptotics.IsEquivalent.refl
 exact he.symm.tendsto_nhds (rrt hb)
theorem Hz:
  Tendsto (fun k:ℕ=>(H k:ℝ)/(k:ℝ)) atTop (𝓝 0):=by
 simpa only [Real.rpow_one] using HZ (by norm_num:(5/8:ℝ)<1)
theorem rv{ε C:ℝ}(hC:0<=C)(k:ℕ):
  0<=rM ε C k:=by
 unfold rM pC
 have hs:=sSn ε k
 positivity
theorem pZ {ε:ℝ}(hε:0<ε)(C:ℝ):
  Tendsto (Pc ε C) atTop (𝓝 0):=by
 have hh:Tendsto (fun k:ℕ=>
   30*((H k:ℝ)/(k:ℝ))+(5*C)*(k:ℝ)^(-ε)) atTop (𝓝 0):=by
  simpa only [mul_zero,zero_add] using
   (Hz.const_mul 30).add
    ((nZ (neg_lt_zero.mpr hε)).const_mul (5*C))
 apply hh.congr'
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have Hk:(k:ℝ)≠0:=by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk))
 dsimp [Pc,pC,Ss]
 field_simp [Hk]
theorem rz {ε:ℝ}(hε:0<ε)(C:ℝ):
  Tendsto (rF ε C) atTop (𝓝 0):=by
 have hinv:Tendsto (fun k:ℕ=>(k:ℝ)⁻¹) atTop (𝓝 0):=by
  apply (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.congr
  intro k
  rfl
 have Ht:=nZ (neg_lt_zero.mpr hε)
 have hh:Tendsto (fun k:ℕ=>Pc ε C k*(k:ℝ)⁻¹+
   C*(((H k:ℝ)/(k:ℝ))*(k:ℝ)^(-ε))) atTop (𝓝 0):=by
  simpa only [mul_zero,zero_mul,zero_add] using
   ((pZ hε C).mul hinv).add
    ((Hz.mul Ht).const_mul C)
 apply hh.congr'
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have Hk:(k:ℝ)≠0:=by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk))
 dsimp [Pc,rF,rM,Ss]
 field_simp [Hk]
universe u
variable{G:Type u}
structure SC(ε C:ℝ)(k:ℕ)
  (d:SD G):Prop where
 cN:d.1.card<=H k
 eX:d.2.1.card<=30*H k
 pro:d.2.2.1.card<=30*H k+5*d.2.2.2.card
 sources:(d.2.2.2.card:ℝ)<=C*Ss ε k
theorem SC.oa {ε C:ℝ}{k:ℕ}
  {d:SD G}
  (hD:d.1.card<=H k)(hE:d.2.1.card<=30*H k)
  (hP:d.2.2.1.card<=d.2.1.card+5*d.2.2.2.card)
  (hS:(d.2.2.2.card:ℝ)<=C*Ss ε k):SC ε C k d:=
 ⟨hD,hE,hP.trans (Nat.add_le_add_right hE _),hS⟩
def rm(k:ℕ)(d:SD G):ℕ:=
 k-d.2.2.1.card
theorem rl(k:ℕ)(d:SD G):
 rm k d<=k:=Nat.sub_le _ _
theorem SC.Pa{ε C:ℝ}{k:ℕ}
  {d:SD G}(h:SC ε C k d):
  (d.2.2.1.card:ℝ)<=pC ε C k:=by
 have hp:(d.2.2.1.card:ℝ)<=30*(H k:ℝ)+5*(d.2.2.2.card:ℝ):=by
  exact_mod_cast h.pro
 have hs:=h.sources
 dsimp[pC]
 linarith
variable[AddCommGroup G][DecidableEq G]
theorem SC.Rv {ε C:ℝ} {k:ℕ}
  {d:SD G} (h:SC ε C k d):
  ((d.2.2.1∪sF d).card:ℝ)<=rM ε C k:=by
 have hf:(sF d).card<=d.2.2.2.card*d.1.card:=Finset.card_sub_le
 have hu:=(Finset.card_union_le d.2.2.1 (sF d)).trans (Nat.add_le_add_left hf _)
 have hc:(d.1.card:ℝ)<=H k:=by exact_mod_cast h.cN
 refine (Nat.cast_le.mpr hu:((d.2.2.1∪sF d).card:ℝ)<=_).trans ?_
 push_cast
 exact add_le_add h.Pa (mul_le_mul h.sources hc
  (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.sources))
variable[Fintype G]
def FR(d:SD G):ℕ:=
 (sU d).card
def pD(k:ℕ)(d:SD G):ℝ:=
 (rm k d:ℝ)/(FR d:ℝ)
theorem tb
  (d:SD G)(x:G):
  ((d.2.2.2.image (fun t=>x-t))∩sU d).card<=d.2.2.2.card/\
  ((d.2.2.2.image (fun t=>x-t))∩sU d).card<=FR d:=by
 constructor
 · exact (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_image_le
 · exact Finset.card_le_card Finset.inter_subset_right
theorem AD (d:SD G):
  FR d+(d.2.2.1∪sF d).card=Fintype.card G:=by
 simpa only [FR,sU,fu,Finset.card_univ] using
  Finset.card_sdiff_add_card_eq_card
   (Finset.subset_univ (d.2.2.1∪sF d))
theorem fSl(d:SD G):
  FR d<=Fintype.card G:=by
 have h:=AD d
 omega
theorem FL {ε C:ℝ} {k:ℕ}
  {d:SD G}
  (hC:0<=C) (hk:0<k) (HK:k^2<=Fintype.card G)
  (h:SC ε C k d):
  (1 - rF ε C k)*(Fintype.card G:ℝ)<=(FR d:ℝ):=by
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 have hp:(k:ℝ)^2<=Fintype.card G:=by exact_mod_cast HK
 have Hr:=div_le_div_of_nonneg_left (rv (ε:=ε) hC k) (sq_pos_of_pos Hk) hp
 have hca:=(div_le_iff₀ ((sq_pos_of_pos Hk).trans_le hp)).mp Hr
 change _<=rF ε C k*_ at hca
 have hsum:=congrArg (Nat.cast (R:=ℝ)) (AD d)
 push_cast at hsum
 linarith [h.Rv]
structure pb(k:ℕ)
  (d:SD G):Prop where
 tW:2<=k
 ppl:d.2.2.1.card<=k
 rrh:(k:ℝ)/2<=(rm k d:ℝ)
 rrl:rm k d<=k
 FH:(Fintype.card G:ℝ)/2<=(FR d:ℝ)
 TW:(k:ℝ)^(2:ℕ)<=2*(FR d:ℝ)
 ffl:FR d<=Fintype.card G
 RF:rm k d<=FR d
 remainder_pos:0<rm k d
 ffp:0<FR d
 DN:0<pD k d
 density_le:pD k d<=2/(k:ℝ)
theorem pSB {ε C:ℝ} {k:ℕ}
  {d:SD G}
  (hC:0<=C) (hk:2<=k) (HK:k^2<=Fintype.card G)
  (h:SC ε C k d)
  (hHP:Pc ε C k<=1/2)
  (hhR:rF ε C k<=1/2):pb k d:=by
 have hKP:0<k:=by omega
 have Hk:(0:ℝ)<k:=by exact_mod_cast hKP
 have hk2:(2:ℝ)<=k:=by exact_mod_cast hk
 have Hkp:(k:ℝ)^(2:ℕ)<=(Fintype.card G:ℝ):=by exact_mod_cast HK
 have hp0:(0:ℝ)<Fintype.card G:=(sq_pos_of_pos Hk).trans_le Hkp
 have hhP:pC ε C k<=(k:ℝ)/2:=by
  have hh:=(div_le_iff₀ Hk).mp hHP
  linarith
 have Hr:(d.2.2.1.card:ℝ)<=(k:ℝ)/2:=h.Pa.trans hhP
 have Pk:d.2.2.1.card<=k:=by exact_mod_cast (Hr.trans (by linarith:(k:ℝ)/2<=k))
 have hn:(rm k d:ℝ)=(k:ℝ) - (d.2.2.1.card:ℝ):=Nat.cast_sub Pk
 have HN:(k:ℝ)/2<=(rm k d:ℝ):=by linarith
 have HV:(Fintype.card G:ℝ)/2<=(FR d:ℝ):=by
  have Hw:=FL hC hKP HK h
  nlinarith
 have Hn:(0:ℝ)<rm k d:=(div_pos Hk (by norm_num)).trans_le HN
 have Hv:(0:ℝ)<FR d:=(div_pos hp0 (by norm_num)).trans_le HV
 have hnk:(rm k d:ℝ)<=k:=by exact_mod_cast rl k d
 have hnv:rm k d<=FR d:=by
  have:(rm k d:ℝ)<=FR d:=by nlinarith
  exact_mod_cast this
 have HR:pD k d<=2/(k:ℝ):=by
  have hvk:(k:ℝ)^(2:ℕ)/2<=(FR d:ℝ):=by linarith
  calc
   pD k d<=(k:ℝ)/(FR d:ℝ):=
    div_le_div_of_nonneg_right hnk Hv.le
   _<=(k:ℝ)/((k:ℝ)^(2:ℕ)/2):=
    div_le_div_of_nonneg_left Hk.le (div_pos (sq_pos_of_pos Hk) (by norm_num)) hvk
   _=2/(k:ℝ):=by field_simp [Hk.ne']
 exact ⟨hk,Pk,HN,rl k d,HV,by linarith,fSl d,hnv,
  by exact_mod_cast Hn,by exact_mod_cast Hv,div_pos Hn Hv,HR⟩
theorem eb {ε C:ℝ} (hε:0<ε) (hC:0<=C):
  ∀ᶠ k:ℕ in atTop,
   ∀ (G:Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
   ∀ d:SD G,
   k^2<=Fintype.card G->SC ε C k d->pb k d:=by
 have hp:=(tendsto_order.1 (pZ hε C)).2 (1/2) (by norm_num)
 have hr:=(tendsto_order.1 (rz hε C)).2 (1/2) (by norm_num)
 filter_upwards [hp,hr,eventually_ge_atTop (2:ℕ)] with k HK Hr hk
 intro G _ _ _ d Hk hd
 exact pSB hC hk Hk hd HK.le Hr.le
theorem tH {ε:ℝ}{k:ℕ}(hε:0<=ε)(hk:1<=k):
  0<(k:ℝ)^(-ε)/\(k:ℝ)^(-ε)<=1:=by
 have Hk:(1:ℝ)<=k:=by exact_mod_cast hk
 have HK:(0:ℝ)<k:=zero_lt_one.trans_le Hk
 refine ⟨Real.rpow_pos_of_pos HK _,?_⟩
 have hh:=Real.rpow_le_rpow_of_exponent_le Hk (neg_nonpos.mpr hε)
 simpa only [Real.rpow_zero] using hh
def bU(d:ℕ)(ε:ℝ)(k:ℕ):ℝ:=
 let m:=(d:ℝ)*Ss ε k
 m+m^(3/4:ℝ)
def bu(d:ℕ)(ε C:ℝ)(k:ℕ):ℝ:=
 (bU d ε k/Ss ε k)/(1-rF ε C k)
theorem NO (d:ℕ){ε:ℝ}(hε:0<ε)(hE1:ε<1)
  (C:ℝ):Tendsto (bu d ε C) atTop (𝓝 (d:ℝ)):=by
 have hw:Tendsto (fun k=>(d:ℝ)^(3/4:ℝ)*(Ss ε k)^(-(1/4):ℝ))
   atTop (𝓝 0):=by
  simpa only [Function.comp_def,mul_zero] using
   ((tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/4)).comp
    (sSt hE1)).const_mul ((d:ℝ)^(3/4:ℝ))
 have HN:Tendsto (fun k=>bU d ε k/Ss ε k)
   atTop (𝓝 (d:ℝ)):=by
  have hh:=(tendsto_const_nhds (x:=(d:ℝ))).add hw
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  have hs:=sSp ε (by omega:0<k)
  rw [show (-(1/4):ℝ)=3/4-1 by norm_num,Real.rpow_sub hs,Real.rpow_one]
  simp only [bU,Real.mul_rpow (Nat.cast_nonneg d) hs.le]
  field_simp [hs.ne']
 have Hn:Tendsto (fun k=>1-rF ε C k) atTop (𝓝 (1:ℝ)):=by
  simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub
   (rz hε C)
 have h:Tendsto (fun k=>bu d ε C k) atTop (𝓝 ((d:ℝ)/1)):=
  (HN.div Hn one_ne_zero).congr (fun _=>rfl)
 simpa only [div_one] using h
theorem bsP {G:Type u} [AddCommGroup G] [DecidableEq G]
  [Fintype G] {d k q:ℕ} {ε C:ℝ} {desc:SD G}
  (hC:0<=C) (hk:0<k) (HK:k^2<=Fintype.card G)
  (cAP:SC ε C k desc) (hw:(desc.2.2.2.card:ℝ)<=bU d ε k)
  (hr:rF ε C k<1) (hq:q<=desc.2.2.2.card):
  Sp (FR desc) (rm k desc) q ((k:ℝ)^(-ε))<=
   bu d ε C k:=by
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 have Ht:=Real.rpow_pos_of_pos Hk (-ε)
 have hs:=sSp ε hk
 have Hn:=sub_pos.mpr hr
 have hKP:(k:ℝ)^2<=(Fintype.card G:ℝ):=by exact_mod_cast HK
 have hv:(k:ℝ)^2*(1 - rF ε C k)<=(FR desc:ℝ):=by
  simpa only [mul_comm] using
   (mul_le_mul_of_nonneg_left hKP Hn.le).trans (FL hC hk HK cAP)
 have Hv:=(mul_pos (sq_pos_of_pos Hk) Hn).trans_le hv
 have Hq:(q:ℝ)<=bU d ε k:=
  (show (q:ℝ)<=desc.2.2.2.card by exact_mod_cast hq).trans hw
 have hn:(rm k desc:ℝ)<=k:=by exact_mod_cast rl k desc
 have HN:=mul_le_mul hn Hq (Nat.cast_nonneg _) Hk.le
 unfold Sp bu
 rw [div_div,div_le_div_iff₀ (mul_pos Hv Ht) (mul_pos hs Hn)]
 calc
  _<=((k:ℝ)*bU d ε k)*
    (Ss ε k*(1 - rF ε C k)):=
   mul_le_mul_of_nonneg_right HN (mul_nonneg hs.le Hn.le)
  _=bU d ε k*(((k:ℝ)^2*(1 - rF ε C k))*
    (k:ℝ)^(-ε)):=by unfold Ss;ring
  _<=_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv Ht.le)
   ((Nat.cast_nonneg _).trans Hq)
end GS.DA
end
end
section
noncomputable section
open scoped BigOperators fwdDiff
namespace GS.Scalar
def iV (L d r:ℕ):ℝ:=
 (1 - (r:ℝ))*Ring.choose ((L:ℝ)+(d:ℝ) - (r:ℝ)) (L - 1)/
  normalizer L d
theorem nN {L d:ℕ} (hL:Odd L):nC L d L<0:=by
 have hO:0<L:=hL.pos
 have Ho:(0:ℝ)<L:=by exact_mod_cast hO
 rw [NW,hL.neg_one_pow]
 simp only [neg_one_mul]
 exact div_neg_of_neg_of_pos (neg_neg_of_pos Ho) (np hO)
theorem na {a r n:ℕ}(hn:Even n):
   0<=Ring.choose ((a:ℝ) - (r:ℝ)) n:=by
 by_cases hr:r<=a
 · rw [←Nat.cast_sub hr,Ring.choose_natCast]
   positivity
 · have Hr:a<r:=Nat.lt_of_not_ge hr
   have hs:0<r-a:=Nat.sub_pos_of_lt Hr
   have hx:(a:ℝ) - (r:ℝ)=-((r-a:ℕ):ℝ):=by
     rw [Nat.cast_sub (Nat.le_of_lt Hr)]
     ring
   have Hn:Even (n:ℤ):=by
     obtain ⟨m,hm⟩:=hn
     refine ⟨(m:ℤ),?_⟩
     exact_mod_cast hm
   rw [hx,Ring.choose_neg,Int.negOnePow_even _ Hn,one_smul]
   have hu:((r-a:ℕ):ℝ)+(n:ℝ) - 1=((r-a+n-1:ℕ):ℝ):=by
     rw [Nat.cast_sub (show 1<=r-a+n by omega)]
     push_cast
     ring
   rw [hu,Ring.choose_natCast]
   positivity
theorem iz {L d:ℕ}(hL:0<L):iV L d 0=1:=by
 unfold iV
 simp only [Nat.cast_zero,sub_zero,one_mul]
 rw [←Nat.cast_add,Ring.choose_natCast]
 have hs:(L+d).choose (L-1)=(L+d).choose (d+1):=
  Nat.choose_symm_of_eq_add (by omega)
 rw [hs]
 exact div_self (ne_of_gt (np (d:=d) hL))
theorem iv {L d r:ℕ} (hL:Odd L) (hr:1<=r):
  iV L d r<=0:=by
 have Hv:Even (L - 1):=by
  obtain ⟨m,hm⟩:=hL
  refine ⟨m,?_⟩
  omega
 have hc:0<=Ring.choose ((L:ℝ)+(d:ℝ) - (r:ℝ)) (L - 1):=by
  simpa only [Nat.cast_add] using
   (na (a:=L+d) (r:=r) Hv)
 have Hr:(1:ℝ)<=r:=by exact_mod_cast hr
 unfold iV
 exact div_nonpos_of_nonpos_of_nonneg
  (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr Hr) hc)
  (le_of_lt (np (d:=d) hL.pos))
theorem fw (a:ℝ) (n:ℕ):
  Δ_[(1:ℕ)] (fun r:ℕ=>Ring.choose (a - (r:ℝ)) (n+1))=
   (-1:ℝ) • (fun r:ℕ=>Ring.choose (a - 1 - (r:ℝ)) n):=by
 funext r
 simp only [fwdDiff,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
 have hx:a - ((r:ℝ)+1)=a - 1 - (r:ℝ):=by ring
 have hy:a - 1 - (r:ℝ)+1=a - (r:ℝ):=by ring
 rw [hx]
 have hp:=Ring.choose_succ_succ (a - 1 - (r:ℝ)) n
 rw [hy] at hp
 linarith
theorem fI (a:ℝ) (j n:ℕ):
  (fwdDiff (1:ℕ))^[j] (fun r:ℕ=>Ring.choose (a - (r:ℝ)) (j+n))=
   (-1:ℝ)^j • (fun r:ℕ=>Ring.choose (a - (j:ℝ) - (r:ℝ)) n):=by
 induction j generalizing a with
 | zero=>simp
 | succ j ih=>
   have Hn:(j+1)+n=(j+n)+1:=by omega
   rw [Hn,Function.iterate_succ_apply,fw,
    fwdDiff_iter_const_smul,ih]
   funext r
   simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_succ,pow_succ]
   have Hr:a - 1 - (j:ℝ) - (r:ℝ)=
     a - ((j:ℝ)+1) - (r:ℝ):=by ring
   rw [Hr]
   ring
theorem fW (a:ℝ) {n j:ℕ} (hj:n<j):
  (fwdDiff (1:ℕ))^[j] (fun r:ℕ=>Ring.choose (a - (r:ℝ)) n)=0:=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_lt hj
 have hn:(fwdDiff (1:ℕ))^[n] (fun r:ℕ=>Ring.choose (a - (r:ℝ)) n)=
   fun _=>(-1:ℝ)^n:=by
  funext r
  simpa only [Nat.add_zero,Ring.choose_zero_right,Pi.smul_apply,smul_eq_mul,
   mul_one] using congrFun (fI a n 0) r
 rw [show n+k+1=(k+1)+n by omega,Function.iterate_add_apply,hn,
  Function.iterate_succ_apply,fwdDiff_const]
 funext r
 simp [fwdDiff_iter_eq_sum_shift]
theorem FZ {L:ℕ} (hL:0<L) (d j:ℕ):
   (fwdDiff (1:ℕ))^[j]
       (fun r:ℕ=>Ring.choose ((L:ℝ)+(d:ℝ) - (r:ℝ)) (L - 1)) 0=
     (-1:ℝ)^j*((L+d - j).choose (d+1):ℝ):=by
 by_cases hj:j<L
 · have hi:j+(L - 1 - j)=L - 1:=by omega
   have hh:=congrFun
     (fI ((L:ℝ)+(d:ℝ)) j (L - 1 - j)) 0
   simp only [hi,Nat.cast_zero,sub_zero,Pi.smul_apply,smul_eq_mul] at hh
   rw [hh]
   have Hj:j<=L+d:=by omega
   rw [← Nat.cast_add,← Nat.cast_sub Hj,Ring.choose_natCast]
   congr 2
   exact Nat.choose_symm_of_eq_add (by omega)
 · have hz:=fW
     ((L:ℝ)+(d:ℝ)) (n:=L - 1) (j:=j) (by omega)
   rw [hz,Pi.zero_apply,Nat.choose_eq_zero_of_lt (show L+d - j<d+1 by omega),
     Nat.cast_zero,mul_zero]
theorem Fn (f:ℕ->ℝ)(j r:ℕ):
  (fwdDiff (1:ℕ))^[j+1] f r=
   (fwdDiff (1:ℕ))^[j] f (r+1) - (fwdDiff (1:ℕ))^[j] f r:=by
 rw [Function.iterate_succ_apply']
 rfl
theorem FW (f:ℕ->ℝ) (j r:ℕ):
  (fwdDiff (1:ℕ))^[j+1] (fun s:ℕ=>(1 - (s:ℝ))*f s) r=
   (-(r:ℝ) - (j:ℝ))*(fwdDiff (1:ℕ))^[j+1] f r -
    ((j:ℝ)+1)*(fwdDiff (1:ℕ))^[j] f r:=by
 induction j generalizing r with
 | zero=>
   rw [Fn,Fn]
   simp only [Function.iterate_zero_apply,
    Nat.cast_add,Nat.cast_one,Nat.cast_zero]
   ring
 | succ j ih=>
   rw [Fn,ih,ih,Fn f (j+1) r]
   simp only [Fn f j (r+1),Fn f j r]
   push_cast
   ring
theorem Fw {L:ℕ} (hL:0<L) (d j:ℕ):
   (fwdDiff (1:ℕ))^[j] (iV L d) 0=nC L d j:=by
 cases j with
 | zero=>simp [iz hL,Nz hL]
 | succ j=>
     have hf:iV L d=(normalizer L d)⁻¹ •
         (fun r:ℕ=>(1 - (r:ℝ))*
           Ring.choose ((L:ℝ)+(d:ℝ) - (r:ℝ)) (L - 1)):=by
       funext r
       simp only [iV,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
       ring
     rw [hf,fwdDiff_iter_const_smul]
     simp only [Pi.smul_apply,smul_eq_mul]
     rw [FW,FZ hL,
       FZ hL]
     by_cases hj:j+1<=L
     · have HB:L+d - j=L+d - (j+1)+1:=by omega
       rw [nC,if_pos hj,cW,HB,Nat.choose_succ_succ]
       simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,neg_zero,
         zero_sub,pow_succ,div_eq_mul_inv]
       ring
     · have hh1:(L+d - (j+1)).choose (d+1)=0:=
         Nat.choose_eq_zero_of_lt (by omega)
       have Hh0:(L+d - j).choose (d+1)=0:=
         Nat.choose_eq_zero_of_lt (by omega)
       simp [nC,hj,hh1,Hh0]
theorem IS {L:ℕ} (hL:0<L) (d r:ℕ):
   iV L d r=
     ∑ j∈Finset.range (L+1),nC L d j*(r.choose j:ℝ):=by
 have h:=shift_eq_sum_fwdDiff_iter (1:ℕ) (iV L d) r 0
 simp only [nsmul_eq_mul,mul_one,zero_add,Nat.cast_id] at h
 rw [h]
 simp_rw [Fw hL,mul_comm (r.choose _:ℝ)]
 rcases le_total r L with hr | Lr
 · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr))
   intro j _ hj
   exact mul_eq_zero_of_right _ (by simp [Nat.choose_eq_zero_of_lt (show r<j by
     simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hj)])
 · symm
   apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ Lr))
   intro j _ hj
   simp [NZ (show L<j by
     simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hj)]
theorem BW (d r:ℕ):
  ∑ j∈Finset.range (bD d+1),
    nC (bD d) (d+1) j*(r.choose j:ℝ)<=
   if r=0 then 1 else 0:=by
 have ho:Odd (bD d):=⟨(d+1)^2,rfl⟩
 rw [← IS ho.pos]
 split_ifs with hr
 · simp [hr,iz ho.pos]
 · exact iv ho (by omega)
end GS.Scalar
end
end
section
noncomputable section
open scoped BigOperators
namespace GS.PS
noncomputable def sCM (a:ℕ->ℝ)(c j:ℕ):ℝ:=
 ∑r∈Finset.range (c+1),|a (j+r)*(c.choose r:ℝ)|
theorem aa (a:ℕ->ℝ) (L:ℕ) {θ A:ℝ}
   (Ht:0<θ) (hT1:θ<=1) (hA:0<=A)
   (ha:∀ i,i<=L->|a i|<=A) (c j:ℕ) (Hj:c+j<=L):
   |Sc a θ c j|<=(A*(2:ℝ)^L)*(θ⁻¹)^(c+j):=by
 have hi:=(one_le_inv₀ Ht).mpr hT1
 unfold Sc
 refine (Finset.abs_sum_le_sum_abs ..).trans ((Sb (c+1) c le_rfl
   (mul_nonneg hA (pow_nonneg (inv_nonneg.mpr Ht.le) (c+j))) ?_).trans ?_)
 · intro r hr
   have Hr:=Finset.mem_range_succ_iff.mp hr
   rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (inv_nonneg.mpr Ht.le),Nat.abs_cast]
   exact mul_le_mul_of_nonneg_right (mul_le_mul (ha _ (by omega))
     (pow_le_pow_right₀ hi (by omega)) (by positivity) hA) (Nat.cast_nonneg _)
 · rw [mul_right_comm]
   exact mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (show c<=L by omega)) hA)
     (by positivity)
end GS.PS
namespace GS.Cm
open PS HC
def Am (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ) (c v n q : ℕ) : ℝ :=
 if c <= L then
  ∑ j ∈ Finset.range (L - c + 1),
   |PS.Sc a θ c j| * (q.choose j : ℝ) *
    DS.fR v n j
 else 0
def aC(L:ℕ)(K:ℝ):ℝ:=
 ((L+1:ℕ):ℝ)*(2:ℝ)^L*K^L
theorem an(L:ℕ){K:ℝ}(hK:0<=K):
  0<=aC L K:=by
 unfold aC
 positivity
theorem Ap (a : ℕ -> ℝ) (L c v n q : ℕ) {θ K : ℝ}
   (ha : ∀ j : ℕ, |a j| <= 1) (Hn : n <= v)
   (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 1 <= K)
   (Hk : Sp v n q θ <= K) :
   Am a L θ c v n q <=
     aC L K * (if c <= L then (θ⁻¹) ^ c else 0) := by
 by_cases hc : c <= L
 · rw [Am, if_pos hc, if_pos hc]
   let B := (2:ℝ)^L * (θ⁻¹)^c
   have hB : 0 <= B := by dsimp [B]; positivity
   have term (j : ℕ) (hj : j ∈ Finset.range (L-c+1)) :
       |Sc a θ c j| * (q.choose j : ℝ) * DS.fR v n j <= B*K^L := by
     have Hj := Finset.mem_range_succ_iff.mp hj
     have ha' := aa a L Ht hT1 zero_le_one (fun i _ => ha i)
       c j (by omega)
     rw [one_mul] at ha'
     have hm := mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (q.choose j)))
       (DS.fN v n j)
     refine hm.trans ?_
     calc
       _ = B * sM v n q θ j := by unfold B sM; rw [pow_add]; ring
       _ <= _ := mul_le_mul_of_nonneg_left
         (BI v n q L j Hn Ht.le hK Hk (by omega)) hB
   calc
     _ <= ((L-c+1:ℕ):ℝ) * (B*K^L) := by simpa [nsmul_eq_mul] using
                                        (Finset.range (L-c+1)).sum_le_card_nsmul _ _ term
     _ <= ((L+1:ℕ):ℝ) * (B*K^L) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
     _ = _ := by unfold B aC; ring
 · simp [Am, hc]
end GS.Cm
end
end
section
noncomputable section
open Filter Topology
namespace GS.HC
open Scalar PS DP SM DA
open GS.Asymptotics
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
structure BC (d k:ℕ) (θ:ℝ)
  (desc:SD G):Prop where
 slice:SB k (bD d) (FR desc) (rm k desc) θ
 parameter:∀ x:G,Sp (FR desc) (rm k desc)
  (rI desc x).card θ<=(d+1:ℕ)
 small:θ+1/((k:ℝ)*θ)<=bt d
def iM (d k c:ℕ) (θ:ℝ)
  (desc:SD G) (x:G):ℝ:=
 uM (sP k desc) (fun B=>
  sI (nC (bD d) (d+1))
   (bD d) θ c (rI desc x∩B).card)
theorem iZ{d k c:ℕ}{θ:ℝ}
  (desc:SD G)(x:G)(hc:bD d<c):
  iM d k c θ desc x=0:=by
 simp[iM,sI,Nat.not_le.mpr hc,uz]
theorem BC.sg {d k c:ℕ} {θ:ℝ}
  {desc:SD G}
  (h:BC d k θ desc) (x:G) (hc:c<=bD d):
  BD (bD d) (d+1)/2<=
   (-1:ℝ)^c*(θ^c*iM d k c θ desc x):=
 LO h.slice (Rf desc x) hc (h.parameter x) h.small
theorem BC.zr {d k:ℕ} {θ:ℝ}
  {desc:SD G}
  (h:BC d k θ desc) (x:G):
  BD (bD d) (d+1)/2<=iM d k 0 θ desc x:=by
 simpa only [pow_zero,one_mul] using h.sg x (Nat.zero_le _)
theorem BC.EV {d k c:ℕ} {θ:ℝ}
   {desc:SD G}
   (h:BC d k θ desc) (x:G) (he:Even c):
   (if c<=bD d then BD (bD d) (d+1)/2 else 0)<=
     iM d k c θ desc x:=by
 by_cases hc:c<=bD d
 · rw [if_pos hc]
   have hs:=h.sg x hc
   rw [he.neg_one_pow,one_mul] at hs
   have hpo:=div_pos (bP (bg d)) (by norm_num:(0:ℝ)<2)
   have hm:=nonneg_of_mul_nonneg_right (hpo.le.trans hs) (pow_pos h.slice.theta_pos c)
   exact hs.trans (mul_le_of_le_one_left hm (pow_le_one₀ h.slice.theta_pos.le h.slice.tl))
 · rw [if_neg hc,iZ desc x (Nat.lt_of_not_ge hc)]
theorem EB (d:ℕ) {ε C:ℝ}
  (hε:0<ε) (hE1:ε<1) (hC:0<=C):
  ∀ᶠ k:ℕ in atTop,
   ∀ (G:Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
   ∀ desc:SD G,
   k^2<=Fintype.card G->SC ε C k desc->
   (desc.2.2.2.card:ℝ)<=bU d ε k->
   pb k desc/\BC d k ((k:ℝ)^(-ε)) desc:=by
 have Hu:=(tendsto_order.1 (NO d hε hE1 C)).2
  ((d+1:ℕ):ℝ) (by exact_mod_cast Nat.lt_succ_self d)
 have Hv:=(tendsto_order.1 (rz hε C)).2 1 zero_lt_one
 have Hr:=(tendsto_order.1 (tE hε hE1)).2
  (bt d) (bTp d)
 filter_upwards [eb hε hC,Hu,Hv,
  Hr,eventually_ge_atTop (2*bD d)] with k hb hu hr hs hk
 intro G _ _ _ desc HK cAP hw
 have h:=hb G desc HK cAP
 have Hk:0<k:=by have:=h.tW;omega
 have Hn:(k:ℝ)<=2*(rm k desc:ℝ):=by linarith [h.rrh]
 have HR:bD d<=rm k desc:=by
  have h':2*(bD d:ℝ)<=k:=by exact_mod_cast hk
  exact_mod_cast (show (bD d:ℝ)<=rm k desc by linarith)
 obtain ⟨Ht,hT1⟩:=tH hε.le Hk
 refine ⟨h,⟨⟨Hk,Hn,h.rrl,h.TW,HR,h.RF,
  Ht,hT1⟩,?_,hs.le⟩⟩
 intro x
 exact (bsP hC Hk HK cAP hw hr
  (tb desc x).1).trans hu.le
theorem Sq (d:ℕ) {ε:ℝ}
  (hε:0<ε) (hE1:ε<1):
  ∀ᶠ p:ℕ in atTop,
   ∀ (G:Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
   ∀ desc:SD G,
   Fintype.card G=p->SC ε (2*d) (Nat.sqrt p) desc->
   (desc.2.2.2.card:ℝ)<=bU d ε (Nat.sqrt p)->
   pb (Nat.sqrt p) desc/\
    BC d (Nat.sqrt p) ((Nat.sqrt p:ℝ)^(-ε)) desc:=by
 filter_upwards [nT.eventually
  (EB d hε hE1 (by positivity:(0:ℝ)<=2*d))]
  with p hp
 intro G _ _ _ desc Hr hc hw
 exact hp G desc (Hr ▸ Nat.sqrt_le' p) hc hw
end GS.HC
end
end
section
open Filter Topology gp
namespace GS.HC
open DA
universe u
theorem Eu (d:ℕ):
  let ε:=es (degree d:ℝ)
  ∀ᶠ p:ℕ in atTop,
   ∀ (G:Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
   ∀ desc:SD G,
   Fintype.card G=p->SC ε (2*d) (Nat.sqrt p) desc->
   (desc.2.2.2.card:ℝ)<=bU d ε (Nat.sqrt p)->
   pb (Nat.sqrt p) desc/\
    BC d (Nat.sqrt p) ((Nat.sqrt p:ℝ)^(-ε)) desc:=by
 have h:=bG d
 exact Sq d h.sT
  ((h.Eo.trans h.rH).trans (by norm_num))
theorem EA (d:ℕ):
  let ε:=es (degree d:ℝ)
  ∀ᶠ p:{q:ℕ//q.Prime} in atTop,
   letI:NeZero (p:ℕ):=⟨p.property.ne_zero⟩
   let k:=Nat.sqrt (p:ℕ)
   ∀ desc:Finset (ZMod (p:ℕ)) × Finset (ZMod (p:ℕ)) ×
     Finset (ZMod (p:ℕ)) × Finset (ZMod (p:ℕ)),
    SC ε (2*d) k desc->(desc.2.2.2.card:ℝ)<=bU d ε k->
    pb k desc/\BC d k ((k:ℝ)^(-ε)) desc:=by
 have hv:Tendsto (fun p:{q:ℕ//q.Prime}=>p.val) atTop atTop:=by
  apply tendsto_atTop.2
  intro b
  obtain ⟨p,HB,hp⟩:=Nat.exists_infinite_primes b
  filter_upwards [eventually_ge_atTop (⟨p,hp⟩:{q:ℕ//q.Prime})] with q hq
  exact HB.trans hq
 filter_upwards [hv.eventually (Eu.{0} d)] with p hp
 let:NeZero (p:ℕ):=⟨p.property.ne_zero⟩
 exact fun desc hs hw=>hp (ZMod (p:ℕ)) desc (ZMod.card _) hs hw
end GS.HC
end
section
namespace Gc
theorem fi {G:Type*}[DecidableEq G](U:Finset G)(h:ℕ):
   (U.powerset.filter (fun Y=>Y.card<=h)).card=
     ∑j∈Finset.range (h+1),U.card.choose j:=by
 have ssR:U.powerset.filter (fun Y=>Y.card<=h)=
     (Finset.range (h+1)).biUnion (fun j=>U.powersetCard j):=by
   ext Y
   simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_biUnion,Finset.mem_range,
     Nat.lt_succ_iff,Finset.mem_powersetCard]
   constructor
   · rintro ⟨hY,hc⟩
     exact ⟨_,hc,hY,rfl⟩
   · rintro ⟨j,hj,hY,rfl⟩
     exact ⟨hY,hj⟩
 rw [ssR,Finset.card_biUnion (U.pairwise_disjoint_powersetCard.set_pairwise _)]
 simp only [Finset.card_powersetCard]
theorem csl (N h:ℕ):
  (∑ j∈Finset.range (h+1),N.choose j)<=(2*max 1 N)^h:=by
 calc
  _<=∑ _j∈Finset.range (h+1),(max 1 N)^h:=by
   apply Finset.sum_le_sum
   intro j hj
   exact (Nat.choose_le_pow N j).trans ((pow_le_pow_left' (le_max_right 1 N) j).trans
    (pow_le_pow_right' (le_max_left 1 N) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
  _=(h+1)*(max 1 N)^h:=by simp
  _<=_:=by rw [mul_pow];exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self
end Gc
namespace GS
abbrev PI:={p:ℕ//p.Prime}
end GS
section No
instance GS.Px (p:GS.PI):
 NeZero (p:ℕ):=⟨p.property.ne_zero⟩
section
namespace GS
open scoped BigOperators Pointwise
universe u v
def Hs{G:Type v}[AddCommGroup G][DecidableEq G][Fintype G]
  (A T:Finset G):Finset G:=
 Finset.univ \(A+T)
noncomputable def bW{α:Type u}[DecidableEq α]
  (U sEL:Finset α)(θ:ℝ):ℝ:=
 θ^sEL.card*(1-θ)^(U \ sEL).card
noncomputable def bm{α:Type u}[DecidableEq α]
  (U:Finset α)(θ:ℝ)(f:Finset α->ℝ):ℝ:=
 ∑sEL∈U.powerset,bW U sEL θ*f sEL
def pI{G:Type v}[AddCommGroup G][DecidableEq G]
  (A E0 S D:Finset G):Finset G:=
 E0∪(A∩(S-D))
theorem en{α:Type u}{U:Finset α}{k:ℕ}:
  (eS U k).Nonempty↔k<=U.card:=by
 exact Finset.powersetCard_nonempty
end GS
end
section
namespace GS
open scoped BigOperators Pointwise
universe u v
variable{α:Type u}{ι:Type v}
theorem uN(sample:Finset α)(event:α->Prop):
  0<=uP sample event:=by
 classical
 unfold uP
 positivity
theorem um (sample:Finset α)(P Q:α->Prop)
  (h:∀ a∈sample,P a->Q a):
  uP sample P<=uP sample Q:=by
 classical
 have hf:sample.filter P⊆sample.filter Q:=by
  intro a ha
  rcases Finset.mem_filter.mp ha with ⟨has,hPa⟩
  exact Finset.mem_filter.mpr ⟨has,h a has hPa⟩
 unfold uP
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg sample.card)
 exact_mod_cast Finset.card_le_card hf
theorem uL (sample:Finset α)(P Q:α->Prop):
  uP sample (fun a=>P a\/Q a)<=
   uP sample P+uP sample Q:=by
 classical
 have hf:sample.filter (fun a=>P a\/Q a)⊆
   sample.filter P∪sample.filter Q:=by
  intro a ha
  rcases Finset.mem_filter.mp ha with ⟨has,hPa | Hq⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨has,hPa⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨has,Hq⟩)
 have hc:(sample.filter (fun a=>P a\/Q a)).card<=
   (sample.filter P).card+(sample.filter Q).card:=
  (Finset.card_le_card hf).trans (Finset.card_union_le _ _)
 have Hr:((sample.filter (fun a=>P a\/Q a)).card:ℝ)<=
   ((sample.filter P).card:ℝ)+((sample.filter Q).card:ℝ):=by
  exact_mod_cast hc
 simp only [uf,←add_div]
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg sample.card)
 exact Hr
theorem uU (sample:Finset α)(P Q:α->Prop):
  uP sample (fun a=>P a\/Q a)<=
   uP sample P+uP sample Q:=
 uL sample P Q
theorem US (sample:Finset α)(I:Finset ι)
  (event:ι->α->Prop):
  uP sample (fun a=>∃ i∈I,event i a)<=
   ∑i∈I,uP sample (event i):=by
 classical
 induction I using Finset.induction_on with
 | empty=>simp [uP]
 | @insert i I hi ih=>
   calc
    uP sample (fun a=>∃ j∈insert i I,event j a)=
     uP sample (fun a=>event i a\/∃ j∈I,event j a):=by
      apply uc
      intro a ha
      simp
    _<=uP sample (event i)+
     uP sample (fun a=>∃ j∈I,event j a):=
      uL _ _ _
    _<=uP sample (event i)+
     ∑j∈I,uP sample (event j):=add_le_add le_rfl ih
    _=∑j∈insert i I,uP sample (event j):=by simp [hi]
theorem ua (sample:Finset α)(P:α->Prop)
  (hs:sample.Nonempty):
  uP sample P+uP sample (fun a=>¬ P a)=1:=by
 classical
 have hc:(sample.card:ℝ)≠0:=by
  exact_mod_cast hs.card_pos.ne'
 unfold uP
 rw [←add_div,←Nat.cast_add,Finset.card_filter_add_card_filter_not,div_self hc]
theorem ur (sample:Finset α)(P:α->Prop)
  (hs:sample.Nonempty):
  uP sample (fun a=>¬ P a)=1-uP sample P:=by
 have h:=ua sample P hs
 linarith
theorem Un (sample:Finset α) (f:α->ℝ)
  (hf:∀ a∈sample,0<=f a):
  0<=uM sample f:=by
 unfold uM
 exact div_nonneg (Finset.sum_nonneg hf) (Nat.cast_nonneg sample.card)
theorem Uf (sample:Finset α) (f g:α->ℝ)
  (hfg:∀ a∈sample,f a<=g a):
  uM sample f<=uM sample g:=by
 unfold uM
 exact div_le_div_of_nonneg_right (Finset.sum_le_sum hfg) (Nat.cast_nonneg sample.card)
theorem uC (sample:Finset α)(hs:sample.Nonempty)(c:ℝ):
  uM sample (fun _=>c)=c:=by
 have hc:(sample.card:ℝ)≠0:=by
  exact_mod_cast hs.card_pos.ne'
 simp [uM,nsmul_eq_mul,hc]
theorem uu (sample:Finset α)
  (f:α->ℝ)(t:ℝ)(hf:∀ a∈sample,0<=f a)(_ht:0<=t):
  t*uP sample (fun a=>t<=f a)<=uM sample f:=by
 classical
 have hsum:(∑a∈sample,if t<=f a then t else 0)<=∑a∈sample,f a:=by
  apply Finset.sum_le_sum
  intro a ha
  split_ifs with Ht
  · exact Ht
  · exact hf a ha
 have hi:(∑a∈sample,if t<=f a then t else 0)=
   t*((sample.filter (fun a=>t<=f a)).card:ℝ):=by
  rw [←Finset.sum_filter]
  simp [mul_comm]
 rw [hi] at hsum
 unfold uP uM
 rw [←mul_div_assoc]
 exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg sample.card)
theorem ud (sample:Finset α)
  (f:α->ℝ)(t:ℝ)(hf:∀ a∈sample,0<=f a)(ht:0<t):
  uP sample (fun a=>t<=f a)<=uM sample f/t:=by
 apply (le_div_iff₀ ht).2
 simpa only [mul_comm] using
  uu sample f t hf ht.le
theorem ue (sample:Finset α)
  (event:α->Prop)(f:α->ℝ)(t:ℝ)
  (hf:∀ a∈sample,0<=f a)(ht:0<t)
  (Hv:∀ a∈sample,event a->t<=f a):
  uP sample event<=uM sample f/t:=
 (um sample event (fun a=>t<=f a) Hv).trans
  (ud sample f t hf ht)
end GS
end
section
namespace GS.Integration
open scoped Pointwise
open Filter Topology
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
def SO(A:Finset G)(c:ℕ)(M:ℝ)(e:ℕ)(γ:ℝ):Prop:=
 ∀ T:Finset G,T.card<=c->∀ X:Finset G,X.card<=e->
  (∀ x:G,x∉X->(rC A T x:ℝ)<=M)->
  γ*(Fintype.card G:ℝ)<=((Hs A T).card:ℝ)
end GS.Integration
end
section
namespace GS.RG
open scoped BigOperators Pointwise
variable{G:Type*}[AddCommGroup G][DecidableEq G]
theorem rp (A D:Finset G)(t:G):
   rC A D t=rC D A t:=by
 classical
 unfold rC
 apply Finset.card_bij (fun d _hd=>t-d)
 · intro d hd
   rcases Finset.mem_filter.mp hd with ⟨hdD,Ht⟩
   exact Finset.mem_filter.mpr ⟨Ht,by simpa using hdD⟩
 · intro d hd e he hde
   exact sub_right_inj.mp hde
 · intro u hu
   rcases Finset.mem_filter.mp hu with ⟨Hu,HT⟩
   refine ⟨t-u,Finset.mem_filter.mpr ⟨HT,?_⟩,?_⟩
   · simpa using Hu
   · simp
variable[Fintype G]
end GS.RG
end
section
namespace GS.SP
open scoped BigOperators Pointwise Classical
universe u v w
section La
variable{α:Type u}[DecidableEq α]
theorem bw (T S:Finset α) {θ:ℝ}
  (Ht:0<=θ) (hT1:θ<=1):
  0<=bW T S θ:=by
 exact mul_nonneg (pow_nonneg Ht _) (pow_nonneg (sub_nonneg.mpr hT1) _)
theorem Bw (T:Finset α) (θ:ℝ):
  (∑ S∈T.powerset,bW T S θ)=1:=by
 have Ht:θ+(1 - θ)=1:=by ring
 simpa [bW,Finset.prod_const,Ht] using
  (Finset.prod_add (fun _:α=>θ) (fun _:α=>1 - θ) T).symm
theorem bo (T:Finset α)(θ:ℝ):
  bm T θ (fun _=>1)=1:=by
 simpa [bm] using Bw T θ
theorem Bc (T:Finset α)(θ c:ℝ):
  bm T θ (fun _=>c)=c:=by
 unfold bm
 rw [←Finset.sum_mul,Bw,one_mul]
theorem bc (T:Finset α)(θ:ℝ)
  {f g:Finset α->ℝ}(h:∀ S,S⊆T->f S=g S):
  bm T θ f=bm T θ g:=by
 apply Finset.sum_congr rfl
 intro S hS
 rw [h S (Finset.mem_powerset.mp hS)]
theorem BM (T:Finset α)(θ c:ℝ)
  (f:Finset α->ℝ):
  bm T θ (fun S=>c*f S)=c*bm T θ f:=by
 simp only [bm,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro S _
 ring
theorem bs {ι:Type v}(T:Finset α)(θ:ℝ)
  (I:Finset ι)(f:ι->Finset α->ℝ):
  bm T θ (fun S=>∑i∈I,f i S)=
   ∑i∈I,bm T θ (f i):=by
 simp only [bm,Finset.mul_sum]
 rw [Finset.sum_comm]
theorem br (T:Finset α){θ:ℝ}
  (Ht:0<=θ)(hT1:θ<=1){f:Finset α->ℝ}
  (hf:∀ S,S⊆T->0<=f S):
  0<=bm T θ f:=by
 apply Finset.sum_nonneg
 intro S hS
 exact mul_nonneg (bw T S Ht hT1)
  (hf S (Finset.mem_powerset.mp hS))
theorem Bm (T:Finset α){θ:ℝ}
  (Ht:0<=θ)(hT1:θ<=1){f g:Finset α->ℝ}
  (hfg:∀ S,S⊆T->f S<=g S):
  bm T θ f<=bm T θ g:=by
 apply Finset.sum_le_sum
 intro S hS
 exact mul_le_mul_of_nonneg_left (hfg S (Finset.mem_powerset.mp hS))
  (bw T S Ht hT1)
theorem bI {U:Finset α}{x:α}(hx:x∉U)(θ:ℝ)(f:Finset α->ℝ):
   bm (insert x U) θ f=
     (1-θ)*bm U θ f+θ*bm U θ (fun B=>f (insert x B)):=by
 simp only [bm,Finset.sum_powerset_insert hx,Finset.mul_sum]
 apply congrArg₂ (·+·)<;>apply Finset.sum_congr rfl<;>intro B hB
 · have Hx:=Finset.notMem_mono (Finset.mem_powerset.mp hB) hx
   have HX:x∉U \ B:=fun h=>hx (Finset.mem_sdiff.mp h).1
   rw [bW,Finset.insert_sdiff_of_notMem _ Hx,Finset.card_insert_of_notMem HX]
   simp only [bW,pow_succ]
   ring
 · have Hx:=Finset.notMem_mono (Finset.mem_powerset.mp hB) hx
   rw [bW,Finset.insert_sdiff_insert,Finset.sdiff_insert_of_notMem hx,
     Finset.card_insert_of_notMem Hx]
   simp only [bW,pow_succ]
   ring
theorem Bu (U S:Finset α)(hd:Disjoint U S)
  (θ:ℝ)(f:Finset α->ℝ):
  bm (U∪S) θ f=bm U θ
   (fun B=>bm S θ (fun C=>f (B∪C))):=by
 induction U using Finset.induction_on generalizing f with
 | empty=>simp [bm,bW]
 | @insert x U hx ih=>
  obtain ⟨Hx,Hu⟩:=Finset.disjoint_insert_left.mp hd
  have HX:x∉U∪S:=by simp [hx,Hx]
  rw [Finset.insert_union,bI HX,bI hx,
   ih Hu,ih Hu]
  simp only [Finset.insert_union]
theorem BP {U S C:Finset α}(hS:S⊆U)(hC:C⊆S)
   (θ:ℝ)(f:Finset α->ℝ):
   bm U θ (fun B=>if B∩S=C then f B else 0)=
     bW S C θ*bm (U \ S) θ (fun B=>f (B∪C)):=by
 conv_lhs=>rw [←Finset.sdiff_union_of_subset hS,Bu _ _ Finset.sdiff_disjoint]
 rw [←BM]
 apply bc
 intro B hB
 have hd:=(Finset.subset_sdiff.mp hB).2
 have inter (D)(hD:D⊆S):(B∪D)∩S=D:=by
   rw [Finset.union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp hd,
     Finset.empty_union,Finset.inter_eq_left.mpr hD]
 unfold bm
 rw [Finset.sum_eq_single_of_mem C (Finset.mem_powerset.mpr hC)]
 · simp [inter C hC]
 · intro D hD Hn
   simp [inter D (Finset.mem_powerset.mp hD),Hn]
theorem bA {T V:Finset α}(Hv:V⊆T)(θ:ℝ)(f:Finset α->ℝ):
  bm T θ (fun B=>if Disjoint V B then f B else 0)=
   (1-θ)^V.card*bm (T \ V) θ f:=by
 simpa only [←Finset.disjoint_iff_inter_eq_empty,disjoint_comm,bW,
  Finset.card_empty,pow_zero,one_mul,Finset.sdiff_empty,Finset.union_empty] using
  BP Hv (Finset.empty_subset V) θ f
theorem Bs {T Q:Finset α}(Hq:Q⊆T)(θ:ℝ):
  bm T θ (fun B=>if Q⊆B then 1 else 0)=θ^Q.card:=by
 simpa [Finset.inter_eq_right,bW,bo] using
  BP Hq (Finset.Subset.refl Q) θ (fun _=>1)
theorem bB {T Q V:Finset α}
  (Hq:Q⊆T)(Hv:V⊆T)(QV:Disjoint Q V)(θ:ℝ):
  bm T θ (fun S=>if Q⊆S/\Disjoint V S then 1 else 0)=
   θ^Q.card*(1-θ)^V.card:=by
 rw [mul_comm,←Bs (Finset.subset_sdiff.mpr ⟨Hq,QV⟩) θ,
  ←bA Hv]
 apply bc
 intro S _
 split_ifs<;>simp_all
theorem bR (U S:Finset α)(θ:ℝ)(f:Finset α->ℝ):
   bm U θ (fun B=>f (B \ S))=bm (U \ S) θ f:=by
 induction U using Finset.induction_on generalizing f with
 | empty=>simp [bm]
 | @insert x U hx ih=>
   rw [bI hx,ih]
   by_cases h:x∈S
   · simp only [Finset.insert_sdiff_of_mem _ h,ih]
     ring
   · rw [Finset.insert_sdiff_of_notMem _ h,bI (fun Hx=>hx (Finset.mem_sdiff.mp Hx).1)]
     simp only [Finset.insert_sdiff_of_notMem _ h]
     rw [ih (fun B=>f (insert x B))]
theorem BL {U S:Finset α}(Hu:S⊆U)
  (θ:ℝ)(f:Finset α->ℝ):
  bm U θ (fun B=>(if S⊆B then 1 else 0)*f (B \ S))=
   θ^S.card*bm U θ (fun B=>f (B \ S)):=by
 have h:=BP Hu (Finset.Subset.refl S) θ (fun B=>f (B \ S))
 simp only [Finset.inter_eq_right,Finset.union_sdiff_distrib,Finset.sdiff_self,
  Finset.union_empty,bW,Finset.card_empty,pow_zero,mul_one] at h
 simp only [ite_mul,one_mul,zero_mul,h,bR,Finset.sdiff_idem]
end La
end GS.SP
end
section
namespace GS.DS
open scoped BigOperators
universe u v w
theorem fh (N n s j:ℕ) (Hn:n<=N):
  fR (N - s) (n - s) j<=fR N n j:=by
 induction j with
 | zero=>simp [fZ]
 | succ j ih=>
   rw [fl,fl]
   have Ht:
     (((n - s) - j:ℕ):ℝ)/(((N - s) - j:ℕ):ℝ)<=
      ((n - j:ℕ):ℝ)/((N - j:ℕ):ℝ):=by
    simpa only [Nat.sub_sub,Nat.add_comm] using
     sb (N - j) (n - j) s (Nat.sub_le_sub_right Hn j)
   exact mul_le_mul Ht ih (fN _ _ _) (by positivity)
theorem dA (n a b:ℕ):
  n.descFactorial (a+b)=n.descFactorial a*(n-a).descFactorial b:=by
 induction b with
 | zero=>simp
 | succ b ih=>
   rw [Nat.add_succ,Nat.descFactorial_succ,ih,Nat.descFactorial_succ,
    Nat.sub_sub]
   ring
theorem FD (N n a b:ℕ):
  fR N n (a+b)=
   fR N n a*fR (N - a) (n - a) b:=by
 simp only [fR,dA,Nat.cast_mul]
 exact mul_div_mul_comm _ _ _ _
theorem fE (N n a b:ℕ)(Hn:n<=N):
  fR N n (a+b)<=fR N n a*fR N n b:=by
 rw [FD]
 exact mul_le_mul_of_nonneg_left (fh N n a b Hn)
  (fN _ _ _)
theorem fL (N n j:ℕ) (Hn:n<=N):
  fR N n j<=((n:ℝ)/(N:ℝ))^j:=by
 induction j with
 | zero=>simp [fZ]
 | succ j ih=>
   rw [fl,pow_succ']
   exact mul_le_mul (sb N n j Hn) ih
    (fN _ _ _) (by positivity)
theorem FE {κ:Type w} (J:Finset κ)
  (size:κ->ℕ) (N n:ℕ) (Hn:n<=N):
  fR N n (∑ j∈J,size j)<=∏ j∈J,fR N n (size j):=by
 classical
 induction J using Finset.induction_on with
 | empty=>simp [fZ]
 | @insert a J ha ih=>
   rw [Finset.sum_insert ha,Finset.prod_insert ha]
   exact (fE N n (size a) (∑ j∈J,size j) Hn).trans
    (mul_le_mul_of_nonneg_left ih (fN _ _ _))
theorem EP {α:Type u}
  (U S:Finset α) (k:ℕ) (Hu:S⊆U) (hk:k<=U.card):
  uP (eS U k) (fun B=>S⊆B)<=
   ((k:ℝ)/(U.card:ℝ))^S.card:=by
 rw [er U S k Hu hk]
 exact fL U.card k S.card hk
theorem DI {α:Type u} {κ:Type w}
  [DecidableEq α] (U:Finset α) (k:ℕ) (J:Finset κ)
  (support:κ->Finset α) (hk:k<=U.card)
  (HB:∀ j∈J,support j⊆U)
  (hdi:(J:Set κ).PairwiseDisjoint support):
  uP (eS U k) (fun B=>J.biUnion support⊆B)<=
   ∏ j∈J,uP (eS U k) (fun B=>support j⊆B):=by
 classical
 have Hu:J.biUnion support⊆U:=Finset.biUnion_subset.mpr HB
 rw [er U _ k Hu hk,
  Finset.card_biUnion hdi]
 calc
  fR U.card k (∑ j∈J,(support j).card)<=
    ∏ j∈J,fR U.card k (support j).card:=
   FE J (fun j=>(support j).card) U.card k hk
  _=∏ j∈J,uP (eS U k) (fun B=>support j⊆B):=by
   apply Finset.prod_congr rfl
   intro j hj
   exact (er U _ k (HB j hj) hk).symm
theorem mo{α:Type u}{ι:Type v}
   (I:Finset ι)(support:ι->Finset α)(weight:ι->ℝ)
   (hw:∀ i∈I,0<=weight i){B C:Finset α}(hBC:B⊆C):
   cS I support weight B<=cS I support weight C:=by
 classical
 unfold cS
 apply Finset.sum_le_sum
 intro i hi
 by_cases hiB:support i⊆B
 · simp[hiB,hiB.trans hBC]
 · simp only[hiB,↓reduceIte]
   split_ifs<;>simp_all
noncomputable def tS {α:Type u}{ι:Type v}{κ:Type w}
  [Fintype κ](support:ι->Finset α)(f:κ->ι):Finset α:=by
 classical
 exact Finset.univ.biUnion (fun j=>support (f j))
theorem tU {α:Type u}{ι:Type v}{κ:Type w}
  [DecidableEq α][Fintype κ](support:ι->Finset α)(f:κ->ι):
  tS support f=Finset.univ.biUnion (fun j=>support (f j)):=by
 classical
 ext x
 simp [tS]
def tD {α:Type u} {ι:Type v} {κ:Type w}
  (support:ι->Finset α) (f:κ->ι):Prop:=
 Pairwise (fun a b=>Disjoint (support (f a)) (support (f b)))
noncomputable def om {α:Type u}{ι:Type v}
  (I:Finset ι)(support:ι->Finset α)(weight:ι->ℝ)
  (r:ℕ)(B:Finset α):ℝ:=by
 classical
 exact∑f:Fin r->I,
  if tD (fun i:I=>support i) f/\
    tS (fun i:I=>support i) f⊆B then
   ∏j,weight (f j)
  else 0
theorem On {α:Type u} {ι:Type v}
  (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
  (hw:∀ i∈I,0<=weight i) (r:ℕ) (B:Finset α):
  0<=om I support weight r B:=by
 classical
 unfold om
 apply Finset.sum_nonneg
 intro f hf
 split_ifs
 · exact Finset.prod_nonneg (fun j _=>hw (f j) (f j).property)
 · exact le_rfl
theorem TC {α:Type u}{ι:Type v}
  [DecidableEq α](support:ι->Finset α){r:ℕ}(i:ι)(f:Fin r->ι):
  tS support (Fin.cons i f)=support i∪tS support f:=by
 classical
 ext x
 simp [tS,Fin.exists_fin_succ]
theorem Tc {α:Type u} {ι:Type v}
   (support:ι->Finset α) {r:ℕ} (i:ι) (f:Fin r->ι):
   tD support (Fin.cons i f)↔
     (∀ j,Disjoint (support i) (support (f j)))/\tD support f:=by
 constructor
 · intro h
   constructor
   · intro j
     exact h (by
       intro heq
       have hv:=congrArg Fin.val heq
       simp only [Fin.val_zero,Fin.val_succ] at hv
       omega:(0:Fin (r+1))≠j.succ)
   · intro a b hab
     exact h (by simpa using hab:a.succ≠b.succ)
 · rintro ⟨hhe,Ht⟩ a b hab
   cases a using Fin.cases<;>cases b using Fin.cases
   · exact (hab rfl).elim
   · simpa using hhe _
   · simpa using (hhe _).symm
   · exact Ht (by simpa using hab)
theorem TR {α:Type u} {ι:Type v}
  [DecidableEq α] (support:ι->Finset α) {r:ℕ}
  (i:ι) (f:Fin r->ι) (B:Finset α):
  (tD support (Fin.cons i f)/\
   tS support (Fin.cons i f)⊆B)↔
   support i⊆B/\tD support f/\tS support f⊆B \ support i:=by
 classical
 rw [Tc,TC,Finset.union_subset_iff,Finset.subset_sdiff]
 have hdi:(∀ j,Disjoint (support i) (support (f j)))↔
   Disjoint (tS support f) (support i):=by
  simp only [tS,Finset.disjoint_biUnion_left,Finset.mem_univ,forall_const]
  simp only [disjoint_comm]
 rw [hdi]
 tauto
theorem oz{α:Type u}{ι:Type v}
  (I:Finset ι)(support:ι->Finset α)(weight:ι->ℝ)(B:Finset α):
  om I support weight 0 B=1:=by
 classical
 simp[om,tD,Pairwise,tS]
theorem os {α:Type u} {ι:Type v} [DecidableEq α]
   (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
   (r:ℕ) (B:Finset α):
   om I support weight (r+1) B=
     ∑ i∈I,if support i⊆B then
       weight i*om I support weight r (B \ support i) else 0:=by
 classical
 rw [← Finset.sum_coe_sort I]
 unfold om
 rw [← (Fin.consEquiv (fun _:Fin (r+1)=>I)).sum_comp]
 rw [Fintype.sum_prod_type]
 apply Finset.sum_congr rfl
 intro i hi
 have Hn (f:Fin r->I):
     (Fin.consEquiv (fun _:Fin (r+1)=>I)) (i,f)=Fin.cons i f:=rfl
 simp only [Hn,TR]
 by_cases hiB:support i⊆B
 · simp only [hiB,true_and,↓reduceIte]
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro f hf
   rw [Fin.prod_univ_succ]
   simp only [Fin.cons_zero,Fin.cons_succ]
   split_ifs<;>simp_all
 · simp [hiB]
theorem PW {α:Type u} {ι:Type v}
   [DecidableEq α] (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
   (hw:∀ i∈I,0<=weight i) (d:ℕ)
   (hd:∀ i∈I,(support i).card<=d) (r:ℕ)
   (B:Finset α) (t:ℝ) (ht:0<=t)
   (Hr:∀ E⊆B,E.card<=d*r->t<=cS I support weight (B \ E)):
   t^r<=om I support weight r B:=by
 classical
 induction r generalizing B with
 | zero=>simp [oz]
 | succ r ih=>
   have hb:t<=cS I support weight B:=by
     simpa using Hr ∅ (Finset.empty_subset B) (by simp)
   rw [pow_succ',os]
   apply (mul_le_mul_of_nonneg_right hb (pow_nonneg ht r)).trans
   simp only [cS,Finset.sum_mul,ite_mul,zero_mul]
   apply Finset.sum_le_sum
   intro i hi
   split_ifs with hs
   · apply mul_le_mul_of_nonneg_left _ (hw i hi)
     apply ih
     intro E hE hc
     have HR:=(Finset.card_union_le (support i) E).trans (Nat.add_le_add (hd i hi) hc)
     simpa only [sdiff_sdiff_left,Finset.sup_eq_union] using Hr (support i∪E)
       (Finset.union_subset hs (hE.trans Finset.sdiff_subset))
       (by simpa [Nat.mul_succ,Nat.add_comm] using HR)
   · exact le_rfl
theorem Ol {α:Type u} {ι:Type v} [DecidableEq α]
   (U:Finset α) (k:ℕ) (hk:k<=U.card)
   (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
   (HB:∀ i∈I,support i⊆U) (hw:∀ i∈I,0<=weight i) (r:ℕ):
   uM (eS U k) (om I support weight r)<=
     (uM (eS U k) (cS I support weight))^r:=by
 classical
 have Hn:uM (eS U k) (cS I support weight)=
     ∑ i:I,weight i*uP (eS U k) (fun B=>support i⊆B):=by
   rw [uS]
   exact (Finset.sum_coe_sort I
     (fun i=>weight i*uP (eS U k) (fun B=>support i⊆B))).symm
 rw [Hn,Fintype.sum_pow]
 unfold om
 rw [Us]
 apply Finset.sum_le_sum
 intro f hf
 have Hw:0<=∏ j:Fin r,weight (f j):=
   Finset.prod_nonneg (fun j _=>hw (f j) (f j).property)
 by_cases hdi:tD (fun i:I=>support i) f
 · simp only [hdi,true_and]
   rw [UM]
   have Hr:uP (eS U k)
       (fun B=>tS (fun i:I=>support i) f⊆B)<=
       ∏ j:Fin r,uP (eS U k) (fun B=>support (f j)⊆B):=by
     rw [tU]
     apply DI U k Finset.univ
       (fun j:Fin r=>support (f j)) hk
     · intro j hj
       exact HB (f j) (f j).property
     · intro a ha b hb hab
       exact hdi hab
   calc
     (∏ j:Fin r,weight (f j))*
         uP (eS U k)
           (fun B=>tS (fun i:I=>support i) f⊆B)<=
         (∏ j:Fin r,weight (f j))*
           ∏ j:Fin r,uP (eS U k) (fun B=>support (f j)⊆B):=
       mul_le_mul_of_nonneg_left Hr Hw
     _=∏ j:Fin r,
         weight (f j)*uP (eS U k) (fun B=>support (f j)⊆B):=by
       rw [Finset.prod_mul_distrib]
 · simp only [hdi,false_and,↓reduceIte,uz]
   exact Finset.prod_nonneg (fun j _=>
     mul_nonneg (hw (f j) (f j).property) (uN _ _))
theorem wb {α:Type u} {ι:Type v} [DecidableEq α]
   (U:Finset α) (k:ℕ) (hk:k<=U.card)
   (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
   (HB:∀ i∈I,support i⊆U) (hw:∀ i∈I,0<=weight i)
   (d:ℕ) (hd:∀ i∈I,(support i).card<=d)
   (r:ℕ) (t:ℝ) (ht:0<t):
   uP (eS U k)
     (fun B=>∀ E⊆B,E.card<=d*r->t<cS I support weight (B \ E))<=
     (uM (eS U k) (cS I support weight)/t)^r:=by
 classical
 calc
   uP (eS U k)
       (fun B=>∀ E⊆B,E.card<=d*r->t<cS I support weight (B \ E))<=
       uM (eS U k) (om I support weight r)/t^r:=by
     apply ue
     · intro B hB
       exact On I support weight hw r B
     · exact pow_pos ht r
     · intro B hB HR
       apply PW I support weight hw d hd r B t ht.le
       intro E hE Hr
       exact (HR E hE Hr).le
   _<=(uM (eS U k) (cS I support weight))^r/t^r:=
     div_le_div_of_nonneg_right (Ol U k hk I support weight HB hw r)
       (pow_nonneg ht.le r)
   _=(uM (eS U k) (cS I support weight)/t)^r:=
     (div_pow _ _ _).symm
end GS.DS
end
section
namespace GS.CM
open scoped BigOperators Pointwise
universe u v
section Sk
variable{α:Type u}{ι:Type v}[DecidableEq α]
theorem fM
  (A:Finset α) (I:Finset ι) (support:ι->Finset α) (j r:ℕ)
  (Hn:∀ i∈I,(support i).Nonempty)
  (Hr:∀ i∈I,(support i).card<=j)
  (HB:∀ E:Finset α,E⊆A->E.card<=j*r->
   ∃ i∈I,support i⊆A \ E):
  (r.factorial:ℝ)<=
   DS.om I support (fun _=>1) r A:=by
 classical
 induction r generalizing A with
 | zero=>simp [DS.oz]
 | succ r ih=>
  let Q:=I.filter (fun i=>support i⊆A)
  have hQ:r+1<=Q.card:=by
   by_contra! small
   let E:=Q.biUnion support
   have hEA:E⊆A:=Finset.biUnion_subset.mpr fun i hi=>(Finset.mem_filter.mp hi).2
   have hb:E.card<=j*(r+1):=calc
    _<=∑ i∈Q,(support i).card:=Finset.card_biUnion_le
    _<=∑ _i∈Q,j:=Finset.sum_le_sum fun i hi=>Hr i (Finset.mem_filter.mp hi).1
    _<=_:=by simpa [Nat.mul_comm] using Nat.mul_le_mul_right j small.le
   obtain ⟨i,hi,HR⟩:=HB E hEA hb
   obtain ⟨x,hx⟩:=Hn i hi
   exact (Finset.mem_sdiff.mp (HR hx)).2 (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_filter.mpr ⟨hi,HR.trans Finset.sdiff_subset⟩,hx⟩)
  rw [DS.os]
  simp only [one_mul,← Finset.sum_filter]
  calc
   ((r+1).factorial:ℝ)=(r+1:ℕ)*(r.factorial:ℝ):=by simp [Nat.factorial_succ]
   _<=(Q.card:ℝ)*(r.factorial:ℝ):=by gcongr
   _=∑ _i∈Q,(r.factorial:ℝ):=by simp
   _<=_:=by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hiI,hsA⟩:=Finset.mem_filter.mp hi
    apply ih
    intro E hE hb
    have hca:=(Finset.card_union_le (support i) E).trans (Nat.add_le_add (Hr i hiI) hb)
    have h:=HB (support i∪E) (Finset.union_subset hsA (hE.trans Finset.sdiff_subset))
     (by simpa [Nat.mul_succ,Nat.add_comm] using hca)
    simpa only [sdiff_sdiff_left,Finset.sup_eq_union] using h
theorem ub
   (U:Finset α) (k:ℕ) (hk:k<=U.card)
   (I:Finset ι) (support:ι->Finset α)
   (HB:∀ i∈I,support i⊆U)
   (Hn:∀ i∈I,(support i).Nonempty)
   (j:ℕ) (Hr:∀ i∈I,(support i).card<=j) (r:ℕ):
   uP (eS U k)
     (fun A=>∀ E:Finset α,E⊆A->E.card<=j*r->
       ∃ i∈I,support i⊆A \ E)<=
     (uM (eS U k) (cS I support (fun _=>1)))^r/
       (r.factorial:ℝ):=by
 classical
 calc
   uP (eS U k)
       (fun A=>∀ E:Finset α,E⊆A->E.card<=j*r->
         ∃ i∈I,support i⊆A \ E)<=
       uM (eS U k)
           (DS.om I support (fun _=>1) r)/
         (r.factorial:ℝ):=by
     apply ue
     · intro A hA
       exact DS.On I support (fun _=>1)
         (fun _ _=>zero_le_one) r A
     · exact_mod_cast Nat.factorial_pos r
     · intro A hA HR
       exact fM A I support j r
         Hn Hr HR
   _<=(uM (eS U k)
         (cS I support (fun _=>1)))^r/(r.factorial:ℝ):=
     div_le_div_of_nonneg_right
       (DS.Ol U k hk I support (fun _=>1)
         HB (fun _ _=>zero_le_one) r)
       (Nat.cast_nonneg r.factorial)
end Sk
theorem rk
  (N k:ℕ) (Hk:0<k) (hk:k<=N) (HK:k^2<=N):
  (N:ℝ)*DS.fR N k 6<=1/(k:ℝ)^4:=by
 have Hr:(0:ℝ)<k:=by exact_mod_cast Hk
 have Hn:(0:ℝ)<N:=by exact_mod_cast Hk.trans_le hk
 have Hq:(k:ℝ)^2<=N:=by exact_mod_cast HK
 have HR:(k:ℝ)/(N:ℝ)<=1/(k:ℝ):=by
  apply (div_le_div_iff₀ Hn Hr).mpr
  simpa only [pow_two,one_mul] using Hq
 have HQ:(k:ℝ)^2/(N:ℝ)<=1:=(div_le_one Hn).mpr Hq
 calc
  (N:ℝ)*DS.fR N k 6<=
    (N:ℝ)*((k:ℝ)/(N:ℝ))^6:=
   mul_le_mul_of_nonneg_left (DS.fL N k 6 hk) Hn.le
  _=((k:ℝ)^2/(N:ℝ))*
    ((k:ℝ)/(N:ℝ))^4:=by
   field_simp [Hn.ne']
  _<=1*(1/(k:ℝ))^4:=
   mul_le_mul HQ
    (pow_le_pow_left₀ (div_nonneg Hr.le Hn.le) HR 4)
    (by positivity) (by positivity)
  _=1/(k:ℝ)^4:=by simp
theorem HA
  (N k H:ℕ) (Hk:0<k) (hk:k<=N) (HK:k^2<=N):
  (N:ℝ)*(H.choose 6:ℝ)*DS.fR N k 6<=
   (H:ℝ)^6/(2*(k:ℝ)^4):=by
 have Hr:(0:ℝ)<k:=by exact_mod_cast Hk
 have hCH:(H.choose 6:ℝ)<=(H:ℝ)^6/2:=by
  calc
   (H.choose 6:ℝ)<=(H:ℝ)^6/((6:ℕ).factorial:ℝ):=
    Nat.choose_le_pow_div 6 H
   _<=(H:ℝ)^6/2:=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
 calc
  (N:ℝ)*(H.choose 6:ℝ)*DS.fR N k 6=
    ((N:ℝ)*DS.fR N k 6)*(H.choose 6:ℝ):=by ring
  _<=(1/(k:ℝ)^4)*((H:ℝ)^6/2):=
   mul_le_mul (rk N k Hk hk HK) hCH
    (Nat.cast_nonneg _) (by positivity)
  _=(H:ℝ)^6/(2*(k:ℝ)^4):=by
   field_simp [Hr.ne']
theorem cDC (N H:ℕ)(hN:0<N):
  (∑h∈Finset.range (H+1),(N.choose h:ℝ))<=
   ((2:ℝ)*(N:ℝ))^H:=by
 exact_mod_cast (max_eq_right (Nat.succ_le_of_lt hN)) ▸ Gc.csl N H
section Additive
variable{G:Type u}[AddCommGroup G][DecidableEq G]
def PM (x:G)(Q:Finset G):Finset G:=
 Q.image (fun d=>x-d)
theorem pJ {G:Type u}[AddCommGroup G](x:G):Function.Injective (fun d:G=>x-d):=by
 intro a b h
 apply neg_injective
 exact add_left_cancel (by simpa only [sub_eq_add_neg] using h)
theorem CI (x:G)(Q:Finset G):
  (PM x Q).card=Q.card:=by
 exact Finset.card_image_of_injective Q (pJ x)
theorem pg (x:G)(Q A:Finset G):
   PM x Q⊆A↔∀ d∈Q,x-d∈A:=by
 constructor
 · intro h d hd
   exact h (Finset.mem_image.mpr ⟨d,hd,rfl⟩)
 · intro h a ha
   rcases Finset.mem_image.mp ha with ⟨d,hd,rfl⟩
   exact h d hd
theorem pSc
  {D Q:Finset G}{j:ℕ}(hQ:Q∈D.powersetCard j)(x:G):
  (PM x Q).card=j:=by
 rw[CI]
 exact(Finset.mem_powersetCard.mp hQ).2
def NB (A:Finset G)(J:ℕ):Prop:=
 ∀ d:G,d≠0->(A.filter (fun a=>a+d∈A)).card<=J
section Finite
variable[Fintype G]
def mL (D:Finset G)(j:ℕ):Finset (G × Finset G):=
 Finset.univ.product (D.powersetCard j)
def ml(i:G × Finset G):Finset G:=
 PM i.1 i.2
theorem Mt
  {D:Finset G}{j:ℕ}{i:G × Finset G}
  (hi:i∈mL D j):
  (ml i).card=j:=by
 exact pSc
  (Finset.mem_product.mp hi).2 i.1
theorem mSn
  {D:Finset G}{j:ℕ}(hj:0<j){i:G × Finset G}
  (hi:i∈mL D j):
  (ml i).Nonempty:=by
 apply Finset.card_pos.mp
 rw[Mt hi]
 exact hj
theorem UF
  (D:Finset G)(k j:ℕ)(hk:k<=Fintype.card G):
  uM (eS (Finset.univ:Finset G) k)
    (cS (mL D j) ml (fun _=>1))=
   (Fintype.card G:ℝ)*(D.card.choose j:ℝ)*
    DS.fR (Fintype.card G) k j:=by
 classical
 rw [DS.uS]
 calc
  (∑i∈mL D j,
    (1:ℝ)*uP (eS (Finset.univ:Finset G) k)
     (fun B=>ml i⊆B))=
    ∑i∈mL D j,
     DS.fR (Fintype.card G) k j:=by
   apply Finset.sum_congr rfl
   intro i hi
   rw [one_mul,DS.er
    Finset.univ (ml i) k (Finset.subset_univ _)
    (by simpa only [Finset.card_univ] using hk)]
   rw [Finset.card_univ,Mt hi]
  _=(Fintype.card G:ℝ)*(D.card.choose j:ℝ)*
    DS.fR (Fintype.card G) k j:=by
   simp [mL,Finset.card_product,Finset.card_powersetCard,
    nsmul_eq_mul,mul_assoc]
def Ml (A D:Finset G)(j b:ℕ):Prop:=
 ∃ E:Finset G,E⊆A/\E.card<=b/\
  ∀ x:G,rC (A \ E) D x<j
theorem NM
   (A D:Finset G)(j b:ℕ):
   ¬ Ml A D j b↔
     ∀ E:Finset G,E⊆A->E.card<=b->
       ∃ i∈mL D j,ml i⊆A \ E:=by
 classical
 simp only [Ml,not_exists,not_and,not_forall,not_lt]
 apply forall_congr'
 intro E
 apply imp_congr_right
 intro _
 apply imp_congr_right
 intro _
 constructor
 · rintro ⟨x,hx⟩
   obtain ⟨Q,hQ,hj⟩:=Finset.exists_subset_card_eq hx
   refine ⟨(x,Q),Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_powersetCard.mpr
     ⟨hQ.trans (Finset.filter_subset _ _),hj⟩⟩,?_⟩
   exact (pg ..).2 fun q hq=>(Finset.mem_filter.mp (hQ hq)).2
 · rintro ⟨⟨x,Q⟩,hi,hs⟩
   obtain ⟨hQ,rfl⟩:=Finset.mem_powersetCard.mp (Finset.mem_product.mp hi).2
   exact ⟨x,Finset.card_le_card (fun q hq=>Finset.mem_filter.mpr
     ⟨hQ hq,(pg ..).1 hs q hq⟩)⟩
theorem mCf
   (D:Finset G)(k j r:ℕ)(hk:k<=Fintype.card G)(hj:0<j):
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>¬ Ml A D j (j*r))<=
     ((Fintype.card G:ℝ)*(D.card.choose j:ℝ)*
       DS.fR (Fintype.card G) k j)^r/
         (r.factorial:ℝ):=by
 classical
 calc
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>¬ Ml A D j (j*r))=
       uP (eS (Finset.univ:Finset G) k)
         (fun A=>∀ E:Finset G,E⊆A->E.card<=j*r->
           ∃ i∈mL D j,ml i⊆A \ E):=by
     apply uc
     intro A hA
     exact NM A D j (j*r)
   _<=(uM (eS (Finset.univ:Finset G) k)
         (cS (mL D j) ml
           (fun _=>1)))^r/(r.factorial:ℝ):=by
     apply ub Finset.univ k
       (by simpa only [Finset.card_univ] using hk)
       (mL D j) ml
     · intro i hi
       exact Finset.subset_univ _
     · intro i hi
       exact mSn hj hi
     · intro i hi
       exact (Mt hi).le
   _=((Fintype.card G:ℝ)*(D.card.choose j:ℝ)*
         DS.fR (Fintype.card G) k j)^r/
           (r.factorial:ℝ):=by
     rw [UF D k j hk]
def sm (H:ℕ):Finset (Finset G):=
 Finset.univ.powerset.filter (fun D=>D.card<=H)
theorem ma {G:Type u}[Fintype G](D:Finset G)(H:ℕ):
  D∈sm (G:=G) H↔D.card<=H:=by
 simp [sm]
theorem csC {G:Type u}[AddCommGroup G][DecidableEq G][Fintype G](H:ℕ):
  (sm (G:=G) H).card=∑h∈Finset.range (H+1),(Fintype.card G).choose h:=by
 have split:sm (G:=G) H=
   (Finset.univ:Finset G).powerset.filter (fun Y=>Y.card<=H):=by
  ext Y
  simp [ma]
 rw [split,Gc.fi,Finset.card_univ]
def UC(A:Finset G)(j b H:ℕ):Prop:=
 ∀ D:Finset G,D.card<=H->Ml A D j b
theorem Ni
  (A:Finset G)(j b H:ℕ):
  ¬ UC A j b H↔
   ∃ D∈sm (G:=G) H,¬ Ml A D j b:=by
 classical
 simp [UC,ma]
theorem Ul
   (k j r H:ℕ) (hk:k<=Fintype.card G) (hj:0<j):
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>¬ UC A j (j*r) H)<=
     (∑ h∈Finset.range (H+1),((Fintype.card G).choose h:ℝ))*
       ((Fintype.card G:ℝ)*(H.choose j:ℝ)*
         DS.fR (Fintype.card G) k j)^r/
           (r.factorial:ℝ):=by
 classical
 let bound:ℝ:=
   ((Fintype.card G:ℝ)*(H.choose j:ℝ)*
     DS.fR (Fintype.card G) k j)^r/
       (r.factorial:ℝ)
 have Hx:∀ D∈sm (G:=G) H,
     uP (eS (Finset.univ:Finset G) k)
       (fun A=>¬ Ml A D j (j*r))<=bound:=by
   intro D hD
   apply (mCf D k j r hk hj).trans
   apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r.factorial)
   apply pow_le_pow_left₀
   · exact mul_nonneg (by positivity) (DS.fN _ _ _)
   · apply mul_le_mul_of_nonneg_right _ (DS.fN _ _ _)
     apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (Fintype.card G))
     exact_mod_cast Nat.choose_le_choose j ((ma D H).mp hD)
 calc
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>¬ UC A j (j*r) H)=
       uP (eS (Finset.univ:Finset G) k)
         (fun A=>∃ D∈sm (G:=G) H,
           ¬ Ml A D j (j*r)):=by
     apply uc
     intro A hA
     exact Ni A j (j*r) H
   _<=∑ D∈sm (G:=G) H,
       uP (eS (Finset.univ:Finset G) k)
         (fun A=>¬ Ml A D j (j*r)):=
     US _ _ _
   _<=∑ D∈sm (G:=G) H,bound:=
     Finset.sum_le_sum Hx
   _=(∑ h∈Finset.range (H+1),((Fintype.card G).choose h:ℝ))*
       ((Fintype.card G:ℝ)*(H.choose j:ℝ)*
         DS.fR (Fintype.card G) k j)^r/
           (r.factorial:ℝ):=by
     simp only [Finset.sum_const,nsmul_eq_mul,csC,Nat.cast_sum]
     exact (mul_div_assoc _ _ _).symm
def cd (A:Finset G)(d:G):ℕ:=
 (A.filter (fun a=>a+d∈A)).card
def ed(d x:G):Finset G:={x,x+d}
theorem ei{G:Type u}[AddCommGroup G][DecidableEq G](d x:G)(A:Finset G):
  ed d x⊆A↔x∈A/\x+d∈A:=by
 simp only[ed,Finset.insert_subset_iff,Finset.singleton_subset_iff]
theorem eD{G:Type u}[AddCommGroup G][DecidableEq G](d x:G):(ed d x).Nonempty:=by
 exact⟨x,by simp[ed]⟩
theorem ec {G:Type u}[AddCommGroup G][DecidableEq G](d x:G)(hd:d≠0):
  (ed d x).card=2:=by
 have Hn:x≠x+d:=by
  intro h
  apply hd
  simpa using congrArg (fun z:G=>z-x) h.symm
 simp [ed,Hn]
theorem IF {G:Type u}[AddCommGroup G][DecidableEq G](A:Finset G)(d:G):
   0<cd A d↔∃ x:G,ed d x⊆A:=by
 constructor
 · intro h
   obtain ⟨x,hx⟩:=Finset.card_pos.mp h
   exact ⟨x,(ei d x A).mpr (Finset.mem_filter.mp hx)⟩
 · rintro ⟨x,hx⟩
   exact Finset.card_pos.mpr
     ⟨x,Finset.mem_filter.mpr ((ei d x A).mp hx)⟩
theorem cCd {G:Type u}[AddCommGroup G][DecidableEq G](A E:Finset G)(d:G):
   cd A d<=cd (A \ E) d+2*E.card:=by
 classical
 let original:=A.filter (fun a=>a+d∈A)
 let rET:=(A \ E).filter (fun a=>a+d∈A \ E)
 let Oe:=E.image (fun e=>e-d)
 have HB:original⊆rET∪(E∪Oe):=by
   intro x hx
   rcases Finset.mem_filter.mp hx with ⟨hxA,hhA⟩
   by_cases Hx:x∈E
   · exact Finset.mem_union_right _ (Finset.mem_union_left _ Hx)
   · by_cases HX:x+d∈E
     · apply Finset.mem_union_right
       apply Finset.mem_union_right
       exact Finset.mem_image.mpr ⟨x+d,HX,by simp⟩
     · apply Finset.mem_union_left
       exact Finset.mem_filter.mpr
         ⟨Finset.mem_sdiff.mpr ⟨hxA,Hx⟩,
           Finset.mem_sdiff.mpr ⟨hhA,HX⟩⟩
 calc
   cd A d=original.card:=rfl
   _<=(rET∪(E∪Oe)).card:=Finset.card_le_card HB
   _<=rET.card+(E∪Oe).card:=Finset.card_union_le _ _
   _<=rET.card+(E.card+Oe.card):=
     Nat.add_le_add_left (Finset.card_union_le _ _) _
   _<=rET.card+(E.card+E.card):=
     Nat.add_le_add_left (Nat.add_le_add_left Finset.card_image_le _) _
   _=cd (A \ E) d+2*E.card:=by
     change rET.card+(E.card+E.card)=rET.card+2*E.card
     omega
theorem OF
  (A:Finset G)(d:G)(J r:ℕ)(hJ:4*r<=J)
  (HR:J<cd A d):
  ∀ E:Finset G,E⊆A->E.card<=2*r->
   ∃ x∈(Finset.univ:Finset G),ed d x⊆A \ E:=by
 intro E hEA Hr
 have hLO:=cCd A E d
 have hpo:0<cd (A \ E) d:=by omega
 obtain ⟨x,hx⟩:=(IF (A \ E) d).mp hpo
 exact ⟨x,Finset.mem_univ x,hx⟩
theorem uE
  (d:G) (hd:d≠0) (k:ℕ) (hk:k<=Fintype.card G):
  uM (eS (Finset.univ:Finset G) k)
    (cS Finset.univ (ed d) (fun _=>1))=
   (Fintype.card G:ℝ)*DS.fR (Fintype.card G) k 2:=by
 classical
 rw [DS.uS]
 calc
  (∑ x:G,(1:ℝ)*uP (eS (Finset.univ:Finset G) k)
    (fun B=>ed d x⊆B))=
    ∑ x:G,DS.fR (Fintype.card G) k 2:=by
   apply Finset.sum_congr rfl
   intro x hx
   rw [one_mul,DS.er
    Finset.univ (ed d x) k (Finset.subset_univ _)
    (by simpa only [Finset.card_univ] using hk)]
   rw [Finset.card_univ,ec d x hd]
  _=(Fintype.card G:ℝ)*
    DS.fR (Fintype.card G) k 2:=by
   simp [nsmul_eq_mul]
theorem Ff
   (d:G) (hd:d≠0) (k J r:ℕ)
   (hk:k<=Fintype.card G) (hJ:4*r<=J):
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>J<cd A d)<=
     ((Fintype.card G:ℝ)*
       DS.fR (Fintype.card G) k 2)^r/
         (r.factorial:ℝ):=by
 classical
 calc
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>J<cd A d)<=
       uP (eS (Finset.univ:Finset G) k)
         (fun A=>∀ E:Finset G,E⊆A->E.card<=2*r->
           ∃ x∈(Finset.univ:Finset G),ed d x⊆A \ E):=by
     apply um
     intro A hA Hr
     exact OF A d J r hJ Hr
   _<=(uM (eS (Finset.univ:Finset G) k)
         (cS Finset.univ (ed d) (fun _=>1)))^r/
           (r.factorial:ℝ):=by
     apply ub Finset.univ k
       (by simpa only [Finset.card_univ] using hk)
       Finset.univ (ed d)
     · intro x hx
       exact Finset.subset_univ _
     · intro x hx
       exact eD d x
     · intro x hx
       exact (ec d x hd).le
   _=((Fintype.card G:ℝ)*
         DS.fR (Fintype.card G) k 2)^r/
           (r.factorial:ℝ):=by
     rw [uE d hd k hk]
theorem cMl {G:Type u}[AddCommGroup G][Fintype G]
  (k:ℕ)(hk:k<=Fintype.card G)(Hk:k^2<=Fintype.card G):
  (Fintype.card G:ℝ)*
   DS.fR (Fintype.card G) k 2<=1:=by
 have hp:(0:ℝ)<Fintype.card G:=by
  exact_mod_cast (Fintype.card_pos (α:=G))
 have Hq:(k:ℝ)^2<=Fintype.card G:=by exact_mod_cast Hk
 calc
  (Fintype.card G:ℝ)*DS.fR (Fintype.card G) k 2<=
    (Fintype.card G:ℝ)*((k:ℝ)/(Fintype.card G:ℝ))^2:=
   mul_le_mul_of_nonneg_left (DS.fL _ _ 2 hk) hp.le
  _=(k:ℝ)^2/(Fintype.card G:ℝ):=by
   field_simp [hp.ne']
  _<=1:=(div_le_one hp).mpr Hq
theorem fX
  (d:G) (hd:d≠0) (k J r:ℕ)
  (hk:k<=Fintype.card G) (Hk:k^2<=Fintype.card G)
  (hJ:4*r<=J):
  uP (eS (Finset.univ:Finset G) k)
    (fun A=>J<cd A d)<=1/(r.factorial:ℝ):=by
 apply (Ff d hd k J r hk hJ).trans
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r.factorial)
 calc
  ((Fintype.card G:ℝ)*
    DS.fR (Fintype.card G) k 2)^r<=(1:ℝ)^r:=
   pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (DS.fN _ _ _))
    (cMl k hk Hk) r
  _=1:=one_pow r
theorem nB
   (k J r:ℕ)(hk:k<=Fintype.card G)
   (Hk:k^2<=Fintype.card G)(hJ:4*r<=J):
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>¬ NB A J)<=
     (Fintype.card G:ℝ)/(r.factorial:ℝ):=by
 classical
 let shi:Finset G:=Finset.univ.filter (fun d=>d≠0)
 have Hv:∀ A:Finset G,
     (¬ NB A J)↔
       ∃ d∈shi,J<cd A d:=by
   intro A
   constructor
   · intro h
     by_contra HN
     apply h
     intro d hd
     by_contra HB
     exact HN ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ d,hd⟩,
       Nat.lt_of_not_ge HB⟩
   · rintro ⟨d,hd,HR⟩ hgo
     exact (Nat.not_lt_of_ge (hgo d (Finset.mem_filter.mp hd).2)) HR
 have Hr:(shi.card:ℝ)<=(Fintype.card G:ℝ):=by
   have Hn:shi.card<=Fintype.card G:=by
     simpa only [Finset.card_univ] using
       (Finset.card_filter_le Finset.univ (fun d:G=>d≠0))
   exact_mod_cast Hn
 calc
   uP (eS (Finset.univ:Finset G) k)
       (fun A=>¬ NB A J)=
       uP (eS (Finset.univ:Finset G) k)
         (fun A=>∃ d∈shi,J<cd A d):=by
     apply uc
     intro A hA
     exact Hv A
   _<=∑d∈shi,uP (eS (Finset.univ:Finset G) k)
       (fun A=>J<cd A d):=US _ _ _
   _<=∑d∈shi,(1:ℝ)/(r.factorial:ℝ):=by
     apply Finset.sum_le_sum
     intro d hd
     exact fX d (Finset.mem_filter.mp hd).2
       k J r hk Hk hJ
   _=(shi.card:ℝ)*((1:ℝ)/(r.factorial:ℝ)):=by
     simp only [Finset.sum_const,nsmul_eq_mul]
   _<=(Fintype.card G:ℝ)*((1:ℝ)/(r.factorial:ℝ)):=
     mul_le_mul_of_nonneg_right Hr (by positivity)
   _=(Fintype.card G:ℝ)/(r.factorial:ℝ):=by
     rw [←mul_div_assoc,mul_one]
end Finite
end Additive
end GS.CM
end
section
namespace GS.PS
open scoped BigOperators Pointwise Classical
open GS.SP
universe u v w
section Newton
noncomputable def nV (a:ℕ->ℝ)(L n:ℕ):ℝ:=
 ∑j∈Finset.range (L+1),a j*(n.choose j:ℝ)
noncomputable def iN (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)(n:ℕ):ℝ:=
 nV (fun j=>a j*(θ⁻¹)^j) L n
noncomputable def Cn(a:ℕ->ℝ)(L:ℕ)(θ:ℝ)(n:ℕ):ℝ:=
 if n<=L then iN a L θ n else 0
theorem Nv (a:ℕ->ℝ){L n:ℕ}(Hn:n<=L):
  nV a L n=nV a n n:=by
 classical
 unfold nV
 symm
 apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ Hn))
 intro j _ hj
 have HN:n<j:=by
  have hn:¬j<n+1:=fun h=>hj (Finset.mem_range.mpr h)
  omega
 simp [Nat.choose_eq_zero_of_lt HN]
theorem NS (a:ℕ->ℝ) (L n:ℕ):
  nV a (L+1) (n+1) - nV a (L+1) n=
   nV (fun j=>a (j+1)) L n:=by
 have hf (m:ℕ):nV a (L+1) m=
   (∑ j∈Finset.range (L+1),a (j+1)*(m.choose (j+1):ℝ))+a 0:=by
  unfold nV
  rw [Finset.sum_range_succ']
  simp
 rw [hf (n+1),hf n,add_sub_add_right_eq_sub]
 unfold nV
 rw [← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro j _
 simp only [Nat.choose_succ_succ',Nat.cast_add]
 ring
theorem VA (a:ℕ->ℝ) (L:ℕ):
  fwdDiff (1:ℕ) (fun n=>nV a (L+1) n)=
   fun n=>nV (fun j=>a (j+1)) L n:=by
 funext n
 exact NS a L n
theorem iT (a:ℕ->ℝ) (L j:ℕ):
  (fwdDiff (1:ℕ))^[j] (fun n=>nV a (L+j) n)=
   fun n=>nV (fun r=>a (j+r)) L n:=by
 induction j generalizing a with
 | zero=>simp
 | succ j ih=>
   rw [show L+(j+1)=(L+j)+1 by omega,
    Function.iterate_succ_apply,VA,ih]
   simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
theorem sCe (a:ℕ->ℝ) (L:ℕ) (θ:ℝ)
  (c j:ℕ) (HJ:c+j<=L):
  Sc a θ c j=
   ((fwdDiff (1:ℕ))^[j] (fun n=>iN a L θ n)) c:=by
 have Hj:j<=L:=by omega
 have hc:c<=L - j:=by omega
 have hd:=congrFun
  (iT (fun r=>a r*(θ⁻¹)^r) (L - j) j) c
 rw [Nat.sub_add_cancel Hj] at hd
 change Sc a θ c j=
  ((fwdDiff (1:ℕ))^[j]
   (fun n=>nV (fun r=>a r*(θ⁻¹)^r) L n)) c
 rw [hd,Nv _ hc]
 rfl
theorem sIe (a:ℕ->ℝ) (L:ℕ) (θ:ℝ)
  (c n:ℕ) (HN:c+n<=L):
  sI a L θ c n=iN a L θ (c+n):=by
 classical
 have hc:c<=L:=by omega
 have hn:n<=L - c:=by omega
 unfold sI
 rw [if_pos hc]
 have hs:
   (∑ j∈Finset.range (L - c+1),Sc a θ c j*(n.choose j:ℝ))=
    ∑ j∈Finset.range (n+1),Sc a θ c j*(n.choose j:ℝ):=by
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro j _ hj
  have Hn:n<j:=by
   have hnot:¬j<n+1:=fun h=>hj (Finset.mem_range.mpr h)
   omega
  simp [Nat.choose_eq_zero_of_lt Hn]
 rw [hs]
 have hg:=shift_eq_sum_fwdDiff_iter (1:ℕ)
  (fun m=>iN a L θ m) n c
 have hg':iN a L θ (c+n)=
   ∑ j∈Finset.range (n+1),(n.choose j:ℝ)*
    ((fwdDiff (1:ℕ))^[j] (fun m=>iN a L θ m)) c:=by
  simpa [nsmul_eq_mul] using hg
 rw [hg']
 apply Finset.sum_congr rfl
 intro j hj
 have Hj:j<=n:=by
  have:=Finset.mem_range.mp hj
  omega
 rw [sCe a L θ c j (by omega),mul_comm]
theorem MU {j d n:ℕ}(Hj:j<=d)(Hn:d<=n):
  (n.choose j:ℝ)<=(d.choose j:ℝ)*(n.choose d:ℝ):=by
 have hp:1<=(n-j).choose (d-j):=
  Nat.one_le_iff_ne_zero.mpr (Nat.choose_ne_zero (by omega))
 have hm:n.choose j<=n.choose d*d.choose j:=by
  rw [Nat.choose_mul Hj]
  exact Nat.le_mul_of_pos_right _ hp
 exact_mod_cast (by simpa [Nat.mul_comm] using hm:
  n.choose j<=d.choose j*n.choose d)
theorem nd (b : ℕ -> ℝ) (d n : ℕ)
  (Hn : d <= n)
  (hdo : b d + ∑ j ∈ Finset.range d, |b j| * (d.choose j : ℝ) <= 0) :
  nV b d n <= 0 := by
 unfold nV
 rw [Finset.sum_range_succ]
 calc
  (∑ j ∈ Finset.range d, b j * (n.choose j : ℝ)) + b d * (n.choose d : ℝ)
    <= (∑ j ∈ Finset.range d,
      |b j| * ((d.choose j : ℝ) * (n.choose d : ℝ))) +
     b d * (n.choose d : ℝ) := by
   apply add_le_add _ le_rfl
   apply Finset.sum_le_sum
   intro j hj
   exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_left
     (MU (Nat.le_of_lt (Finset.mem_range.mp hj)) Hn)
     (abs_nonneg _))
  _ = (b d + ∑ j ∈ Finset.range d, |b j| * (d.choose j : ℝ)) *
    (n.choose d : ℝ) := by
   rw [add_mul, Finset.sum_mul]
   simp only [mul_assoc, add_comm]
  _ <= 0 := mul_nonpos_of_nonpos_of_nonneg hdo (Nat.cast_nonneg _)
noncomputable def sH (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
  (c : ℕ) : ℝ :=
 Sc a θ c (L - c) +
  ∑ j ∈ Finset.range (L - c),
   |Sc a θ c j| * ((L - c).choose j : ℝ)
theorem sIl (a:ℕ->ℝ)
   (L:ℕ) (θ:ℝ)
   (hdo:∀ c,c<=L->sH a L θ c<=0) (c n:ℕ):
   sI a L θ c n<=Cn a L θ (c+n):=by
 by_cases Hn:c+n<=L
 · rw [sIe a L θ c n Hn,
     Cn,if_pos Hn]
 · rw [Cn,if_neg Hn]
   by_cases hc:c<=L
   · rw [sI,if_pos hc]
     exact nd (Sc a θ c) (L - c) n
       (by omega) (hdo c hc)
   · simp [sI,hc]
noncomputable def Sl (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (c j:ℕ):ℝ:=
 ∑r∈Finset.range (c+1),
  a (j+r)*θ^(L - (j+r))*(c.choose r:ℝ)
theorem Pl(θ:ℝ)(Ht:θ≠0){n L:ℕ}(hn:n<=L):
  θ^L*(θ⁻¹)^n=θ^(L-n):=by
 have hpow:θ^L=θ^(L-n)*θ^n:=by
  rw[←pow_add,Nat.sub_add_cancel hn]
 rw[hpow,mul_assoc,←mul_pow,mul_inv_cancel₀ Ht,one_pow,mul_one]
theorem Sh (a:ℕ->ℝ)(L:ℕ){θ:ℝ}
  (Ht:θ≠0)(c j:ℕ)(Hj:c+j<=L):
  θ^L*Sc a θ c j=Sl a L θ c j:=by
 unfold Sc Sl
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro r hr
 have Hr:j+r<=L:=by
  have:=Finset.mem_range.mp hr
  omega
 calc
  θ^L*(a (j+r)*(θ⁻¹)^(j+r)*(c.choose r:ℝ))=
   a (j+r)*(θ^L*(θ⁻¹)^(j+r))*(c.choose r:ℝ):=by ring
  _=_:=by rw [Pl θ Ht Hr]
open Filter Topology in
theorem esI (a : ℕ -> ℝ) (L : ℕ) (haL : a L < 0) :
   ∃ δ : ℝ, 0 < δ /\ ∀ θ : ℝ, 0 < θ -> θ <= δ -> ∀ c n : ℕ,
     sI a L θ c n <= Cn a L θ (c + n) := by
 let row (c : ℕ) (x : ℝ) := Sl a L x c (L-c) +
   ∑ j ∈ Finset.range (L-c), |Sl a L x c j| * ((L-c).choose j : ℝ)
 have vn (c j : ℕ) (hj : c+j < L) : Sl a L 0 c j = 0 := by
   apply Finset.sum_eq_zero
   intro r hr
   have := Finset.mem_range.mp hr
   simp [zero_pow (show L - (j+r) ≠ 0 by omega)]
 have top (c : ℕ) (hc : c <= L) : Sl a L 0 c (L-c) = a L := by
   unfold Sl
   rw [Finset.sum_range_succ, Finset.sum_eq_zero]
   · simp [Nat.sub_add_cancel hc]
   · intro r hr
     have := Finset.mem_range.mp hr
     simp [zero_pow (show L - (L-c+r) ≠ 0 by omega)]
 have nr : ∀ᶠ x : ℝ in 𝓝 0, ∀ c : Fin (L+1), row c x < 0 := by
   apply Filter.eventually_all.mpr
   intro c
   have hc := Nat.le_of_lt_succ c.isLt
   have hc0 : row c 0 = a L := by
     dsimp only [row]
     rw [top c hc, Finset.sum_eq_zero, add_zero]
     intro j hj
     have := Finset.mem_range.mp hj
     simp [vn c j (by omega)]
   have cont : Continuous (row c) := by unfold row Sl; fun_prop
   exact cont.continuousAt.eventually_lt continuousAt_const (hc0 ▸ haL)
 obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff.mp nr
 refine ⟨ε/2, by positivity, fun x hx Hx => sIl a L x ?_⟩
 intro c hc
 have Hr := hε (y := x) (by rw [Real.dist_0_eq_abs, abs_of_pos hx]; linarith)
   ⟨c, Nat.lt_succ_of_le hc⟩
 apply nonpos_of_mul_nonpos_right _ (pow_pos hx L)
 refine le_trans (le_of_eq ?_) Hr.le
 change x ^ L * sH a L x c = row c x
 unfold row sH
 rw [mul_add, Finset.mul_sum, Sh a L hx.ne' c (L-c) (by omega)]
 congr 1
 apply Finset.sum_congr rfl
 intro j hj
 have := Finset.mem_range.mp hj
 rw [← Sh a L hx.ne' c j (by omega), abs_mul, abs_of_pos (pow_pos hx L)]
 ring
noncomputable def iB (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ) : ℝ :=
 ∑ j ∈ Finset.range (L + 1),
  |a j| * |θ⁻¹| ^ j * (L.choose j : ℝ)
theorem In (a:ℕ->ℝ) (L:ℕ) (θ:ℝ):
  0<=iB a L θ:=by
 exact Finset.sum_nonneg (fun j _=>
  mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
   (Nat.cast_nonneg _))
theorem aL (a:ℕ->ℝ) (L:ℕ) (θ:ℝ) (n:ℕ):
   |Cn a L θ n|<=iB a L θ:=by
 by_cases hn:n<=L
 · rw [Cn,if_pos hn]
   unfold iN nV iB
   calc
     |∑ j∈Finset.range (L+1),a j*(θ⁻¹)^j*(n.choose j:ℝ)|
         <=∑ j∈Finset.range (L+1),
           |a j*(θ⁻¹)^j*(n.choose j:ℝ)|:=Finset.abs_sum_le_sum_abs _ _
     _<=_:=by
       apply Finset.sum_le_sum
       intro j _
       rw [abs_mul,abs_mul,abs_pow,
         abs_of_nonneg (Nat.cast_nonneg (n.choose j):(0:ℝ)<=(n.choose j:ℝ))]
       apply mul_le_mul_of_nonneg_left _
         (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
       exact_mod_cast Nat.choose_le_choose j hn
 · rw [Cn,if_neg hn,abs_zero]
   exact In a L θ
end Newton
section FF
variable{G:Type v}[AddCommGroup G][DecidableEq G]
noncomputable def fS [Fintype G](a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (A S:Finset G):ℝ:=
 ∑x:G,Cn a L θ (rC A S x)
theorem pIs{A E0 S D:Finset G}(hE0:E0⊆A):
  pI A E0 S D⊆A:=by
 exact Finset.union_subset hE0 Finset.inter_subset_left
theorem CD (A S D:Finset G):
  (A∩(S-D)).card<=∑s∈S,rC A D s:=by
 classical
 let aliases (s:G):=(D.filter (fun d=>s-d∈A)).image (fun d=>s-d)
 have HB:A∩(S-D)⊆S.biUnion aliases:=by
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨Hx,HX⟩
  rcases Finset.mem_sub.mp HX with ⟨s,hs,d,hd,hsd⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨s,hs,Finset.mem_image.mpr ⟨d,?_,hsd⟩⟩
  exact Finset.mem_filter.mpr ⟨hd,by simpa only [hsd] using Hx⟩
 calc
  (A∩(S-D)).card<=(S.biUnion aliases).card:=Finset.card_le_card HB
  _<=∑s∈S,(aliases s).card:=Finset.card_biUnion_le
  _<=∑s∈S,rC A D s:=by
   apply Finset.sum_le_sum
   intro s _
   exact Finset.card_image_le
theorem Pq(A E0 S D:Finset G):
  pI A E0 S D=E0∪((A \ E0)∩(S-D)):=by
 ext x
 simp only[pI,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
 tauto
theorem Ci (A E0 S D:Finset G)(K:ℕ)
  (hK:∀ s∈S,rC (A \ E0) D s<=K):
  (pI A E0 S D).card<=E0.card+K*S.card:=by
 rw [Pq]
 calc
  (E0∪((A \ E0)∩(S-D))).card<=E0.card+((A \ E0)∩(S-D)).card:=
   Finset.card_union_le _ _
  _<=E0.card+∑s∈S,rC (A \ E0) D s:=
   Nat.add_le_add_left (CD (A \ E0) S D) _
  _<=E0.card+∑_s∈S,K:=
   Nat.add_le_add_left (Finset.sum_le_sum hK) _
  _=E0.card+K*S.card:=by simp [Nat.mul_comm]
end FF
end GS.PS
end
section
namespace GS
namespace DP
open scoped BigOperators
universe u
variable{V:Type u}[DecidableEq V]
theorem pU (An P forbidden:Finset V):
  Disjoint P (fu An P forbidden):=by
 unfold fu
 exact Finset.disjoint_left.mpr fun x hx h=>
  (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hx)
section SD
open scoped Pointwise
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
def SR (k:ℕ) (d:Finset G × Finset G × Finset G × Finset G)
  (A:Finset G):Prop:=
 A∈eS Finset.univ k/\d.2.2.1⊆A/\
  Disjoint (A \ d.2.2.1) (sF d)
theorem IN (k:ℕ)(A EE0 S D:Finset G)
   (Hr:A.card=k)(he0:EE0⊆A):
   SR k (D,EE0,pI A EE0 S D,S) A:=by
 refine ⟨Ms.mpr ⟨Finset.subset_univ _,Hr⟩,?_,?_⟩
 · exact Finset.union_subset he0 Finset.inter_subset_left
 · apply Finset.disjoint_left.mpr
   intro u hu HR
   rcases Finset.mem_sdiff.mp hu with ⟨Hu,HU⟩
   exact HU (Finset.mem_union_right EE0 (Finset.mem_inter.mpr ⟨Hu,HR⟩))
theorem Si {G:Type u}[AddCommGroup G][DecidableEq G](A EE0 S D:Finset G):
  ss (D,EE0,pI A EE0 S D,S)=(A \ EE0)∩(S-D):=by
 ext u
 simp only [ss,pI,Finset.mem_sdiff,Finset.mem_union,
  Finset.mem_inter]
 tauto
theorem Re (k:ℕ)
  (d:Finset G × Finset G × Finset G × Finset G)(A:Finset G)
  (hA:SR k d A):A \ d.2.2.1∈sP k d:=by
 obtain ⟨Hr,hP,hdi⟩:=hA
 apply Ms.mpr
 refine ⟨?_,by rw [Finset.card_sdiff_of_subset hP,(Ms.mp Hr).2]⟩
 exact Finset.subset_sdiff.mpr ⟨Finset.subset_univ _,Finset.disjoint_union_right.mpr
  ⟨Finset.sdiff_disjoint,hdi⟩⟩
theorem sCS(k:ℕ)
  (d:Finset G × Finset G × Finset G × Finset G)(A E:Finset G)
  (hA:SR k d A)(he0:d.2.1⊆d.2.2.1)(hE:E⊆A \ d.2.2.1):
  (A \ d.2.1) \ E=ss d∪((A \ d.2.2.1) \ E):=by
 have hP:=hA.2.1
 ext x
 simp only[ss,Finset.mem_union,Finset.mem_sdiff]
 have:=@hP x
 have:=@he0 x
 have h:=@hE x
 simp only[Finset.mem_sdiff] at h
 tauto
theorem sJ (k:ℕ)
   (d:Finset G × Finset G × Finset G × Finset G) (Pk:d.2.2.1.card<=k)
   (event:Finset G->Prop):
   uP (eS Finset.univ k)
       (fun A=>SR k d A/\event (A \ d.2.2.1))<=
     uP (sP k d) event:=by
 classical
 let P:=d.2.2.1
 let sample:=eS (Finset.univ:Finset G) k
 let pRI:=sP k d
 let jN:=fun A=>SR k d A/\event (A \ P)
 have hdi (B) (hB:B∈pRI):Disjoint P B:=
   Finset.disjoint_of_subset_right (Ms.mp hB).1
     (pU _ _ _)
 have HN:pRI.card<=sample.card:=by
   apply Finset.card_le_card_of_injOn (fun B=>P∪B)
   · intro B hB
     exact Ms.mpr ⟨Finset.subset_univ _,by
       rw [Finset.card_union_of_disjoint (hdi B hB),(Ms.mp hB).2]
       exact Nat.add_sub_of_le Pk⟩
   · intro B hB C hC h
     simpa only [Finset.union_sdiff_cancel_left (hdi B hB),
       Finset.union_sdiff_cancel_left (hdi C hC)] using congrArg (· \ P) h
 have Hn:(sample.filter jN).card<=(pRI.filter event).card:=by
   apply Finset.card_le_card_of_injOn (fun A=>A \ P)
   · intro A hA
     obtain ⟨hc,he⟩:=(Finset.mem_filter.mp hA).2
     exact Finset.mem_filter.mpr ⟨Re k d A hc,he⟩
   · intro A hA B hB h
     have hPA:P⊆A:=(Finset.mem_filter.mp hA).2.1.2.1
     have hPB:P⊆B:=(Finset.mem_filter.mp hB).2.1.2.1
     simpa only [Finset.union_sdiff_of_subset hPA,Finset.union_sdiff_of_subset hPB]
       using congrArg (P∪·) h
 change uP sample jN<=uP pRI event
 rw [uf sample jN,uf pRI event]
 by_cases hp:pRI.card=0
 · have hz:=Hn.trans (Finset.card_filter_le pRI event)
   simp_all
 · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr Hn) (Nat.cast_nonneg _)).trans
     (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))
       (Nat.cast_le.mpr HN))
end SD
end DP
end GS
end
section
namespace GS
namespace DU
open scoped BigOperators
universe u v
section FT
variable{α:Type u}{δ:Type v}
theorem Pg
  (sample:Finset α)(Dt:Finset δ)
  (good bd:α->Prop)(jN:δ->α->Prop)(tail:ℝ)
  (hex:∀ x∈sample,good x->bd x->∃ d∈Dt,jN d x)
  (ht:∀ d∈Dt,uP sample (jN d)<=tail):
  uP sample bd<=
   uP sample (fun x=>¬ good x)+(Dt.card:ℝ)*tail:=by
 have h:=um sample bd (fun x=>¬ good x\/∃ d∈Dt,jN d x)
  fun x hx hb=>or_iff_not_imp_left.mpr fun h=>hex x hx (Classical.not_not.mp h) hb
 refine (h.trans (uL _ _ _)).trans (add_le_add le_rfl ?_)
 exact (US sample Dt jN).trans
  ((Finset.sum_le_sum ht).trans_eq (by simp))
end FT
end DU
end GS
end
section
namespace GS
namespace cm
open scoped BigOperators
universe u v w
section Sel
variable{D:Type u}{G:Type v}[DecidableEq G]
def bn (An:Finset G)(al:ℕ):Finset (Finset G):=
 An.powerset.filter (fun Y=>Y.card<=al)
theorem MB{G:Type v}(An Y:Finset G)(al:ℕ):
  Y∈bn An al↔Y⊆An/\Y.card<=al:=by
 simp[bn]
def El (mAS:Finset (Finset G))(pas:D->Finset G->Prop)
  (d:D):Prop:=
 ∃ Y∈mAS,pas d Y
noncomputable def canonical (mAS:Finset (Finset G))
  (pas:D->Finset G->Prop)(d:D):Finset G:=by
 classical
 exact if h:El mAS pas d then Classical.choose h else ∅
theorem CA {G:Type v}(mAS:Finset (Finset G))
  (pas:D->Finset G->Prop)(d:D)(h:El mAS pas d):
  canonical mAS pas d∈mAS/\pas d (canonical mAS pas d):=by
 classical
 unfold canonical
 rw [dif_pos h]
 exact Classical.choose_spec h
end Sel
section Te
variable{D:Type u}{G:Type v}{V:Type w}[DecidableEq G]
def pPT (pRI:D->Finset (Finset V))
  (mIN:D->Finset G->Finset V->ℝ)
  (guards:D->Finset G->Prop) (mmF:ℝ) (d:D) (Y:Finset G):Prop:=
 mmF<=uM (pRI d) (mIN d Y)/\guards d Y
end Te
end cm
end GS
end
section
namespace GS
namespace DC
open scoped BigOperators
open cm
universe u v
variable{G:Type u}[DecidableEq G]
theorem bK (An:Finset G)(h:ℕ):
  (bn An h).card=
   ∑j∈Finset.range (h+1),An.card.choose j:=by
 exact Gc.fi An h
theorem Bp(An:Finset G)(h:ℕ):
  (bn An h).card<=(2*max 1 An.card)^h:=by
 rw[bK]
 exact Gc.csl _ _
def df (An:Finset G)(Da eeC ppC ssC:ℕ):
  Finset (Finset G × Finset G × Finset G × Finset G):=
 (bn An Da).product
  ((bn An eeC).product
   ((bn An ppC).product (bn An ssC)))
theorem md{G:Type u}(An D EE0 P S:Finset G)(Da eeC ppC ssC:ℕ):
  (D,EE0,P,S)∈df An Da eeC ppC ssC↔
   (D⊆An/\D.card<=Da)/\
    (EE0⊆An/\EE0.card<=eeC)/\
     (P⊆An/\P.card<=ppC)/\(S⊆An/\S.card<=ssC):=by
 simp[df,MB]
theorem Dc{G:Type u}(An:Finset G)(Da eeC ppC ssC:ℕ):
  (df An Da eeC ppC ssC).card=
   (bn An Da).card*
    ((bn An eeC).card*
     ((bn An ppC).card*(bn An ssC).card)):=by
 simp[df]
theorem dr (An:Finset G)(Da eeC ppC ssC:ℕ):
  (df An Da eeC ppC ssC).card<=
   (2*max 1 An.card)^(Da+eeC+ppC+ssC):=by
 rw [Dc]
 calc
  (bn An Da).card*
    ((bn An eeC).card*
     ((bn An ppC).card*(bn An ssC).card))<=
    (2*max 1 An.card)^Da*
     ((2*max 1 An.card)^eeC*
      ((2*max 1 An.card)^ppC*(2*max 1 An.card)^ssC)):=
   Nat.mul_le_mul (Bp An Da)
    (Nat.mul_le_mul (Bp An eeC)
     (Nat.mul_le_mul (Bp An ppC)
      (Bp An ssC)))
  _=(2*max 1 An.card)^(Da+eeC+ppC+ssC):=by
   simp only [pow_add,mul_assoc]
def pF (An:Finset G) (H s:ℕ):
  Finset (Finset G × Finset G × Finset G × Finset G):=
 df An H (30*H) (30*H+5*s) s
theorem mpD {G:Type u} [DecidableEq G] (An D EE0 P S:Finset G) (H s:ℕ)
  (Du:D⊆An) (Hu:EE0⊆An) (hPU:P⊆An) (hSU:S⊆An)
  (hD:D.card<=H) (he0:EE0.card<=30*H)
  (hP:P.card<=EE0.card+5*S.card) (hS:S.card<=s):
  (D,EE0,P,S)∈pF An H s:=by
 apply (md An D EE0 P S H (30*H) (30*H+5*s) s).mpr
 exact ⟨⟨Du,hD⟩,⟨Hu,he0⟩,
  ⟨hPU,hP.trans (Nat.add_le_add he0 (Nat.mul_le_mul_left 5 hS))⟩,⟨hSU,hS⟩⟩
theorem PY (An:Finset G) (H s:ℕ):
  (pF An H s).card<=
   (2*max 1 An.card)^(61*H+6*s):=by
 have Hx:H+30*H+(30*H+5*s)+s=61*H+6*s:=by ring
 simpa only [pF,Hx] using
  dr An H (30*H) (30*H+5*s) s
theorem Pd(An:Finset G)(H s:ℕ)
  (hn:2<=An.card):
  (pF An H s).card<=An.card^(122*H+12*s):=by
 have Hn:1<=An.card:=(by decide:1<=2).trans hn
 have HB:2*An.card<=An.card^2:=by
  simpa only[pow_two] using Nat.mul_le_mul_right An.card hn
 calc
  (pF An H s).card<=
    (2*max 1 An.card)^(61*H+6*s):=
   PY An H s
  _=(2*An.card)^(61*H+6*s):=by rw[max_eq_right Hn]
  _<=(An.card^2)^(61*H+6*s):=
   pow_le_pow_left' HB _
  _=An.card^(2*(61*H+6*s)):=(pow_mul _ _ _).symm
  _=An.card^(122*H+12*s):=by congr 1;ring
end DC
end GS
end
section
namespace GS.Pr
noncomputable section
def J (p:ℕ):ℕ:=⌈10000*Real.log (p:ℝ)/Real.log (Real.log (p:ℝ))⌉₊
def cO(p:ℕ):ℕ:=(J p-1)/6
theorem fK(p:ℕ):
  4*cO p<=J p:=by
 unfold cO
 omega
end
end GS.Pr
end
section
namespace GS.Asymptotics
open Filter Topology
open Pr
noncomputable section
theorem pv:
  Tendsto (fun p:{p:ℕ//p.Prime}=>p.val) atTop atTop:=by
 apply tendsto_atTop.2
 intro b
 obtain ⟨p,HB,hp⟩:=Nat.exists_infinite_primes b
 filter_upwards [eventually_ge_atTop (⟨p,hp⟩:{p:ℕ//p.Prime})] with q hq
 exact HB.trans hq
theorem ps:
  Tendsto (fun p:{p:ℕ//p.Prime}=>Nat.sqrt p.val) atTop atTop:=
 nT.comp pv
theorem Hl {k:ℕ} (hk:1<=k):1<=H k:=by
 apply (Nat.one_le_floor_iff _).mpr
 exact Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
theorem HP {q:ℕ}(hq:2<=q):
  (q/2)^(q/2)<=q.factorial:=by
 have HB:1<=q/2:=by omega
 have he:q/2<=q-q/2:=by omega
 calc
  (q/2)^(q/2)<=(q/2)^(q-q/2):=by gcongr
  _<=(q/2).factorial*(q/2)^(q-q/2):=by
   simpa only [Nat.succ_eq_add_one,Nat.zero_add,one_mul] using
    Nat.mul_le_mul_right ((q/2)^(q-q/2))
    (Nat.succ_le_of_lt (Nat.factorial_pos (q/2)))
  _<=q.factorial:=Nat.factorial_mul_pow_sub_le_factorial (Nat.div_le_self q 2)
theorem cOL {p:ℕ}
  (ht:1<=Real.log (p:ℝ)/Real.log (Real.log (p:ℝ))):
  1000*(Real.log (p:ℝ)/Real.log (Real.log (p:ℝ)))<=
   (cO p:ℝ):=by
 have hJ:10000*Real.log (p:ℝ)/Real.log (Real.log (p:ℝ))<=(J p:ℝ):=
  Nat.le_ceil _
 have hn:J p<=6*cO p+6:=by
  unfold cO
  omega
 have Hn:(J p:ℝ)<=6*(cO p:ℝ)+6:=by exact_mod_cast hn
 rw [mul_div_assoc] at hJ
 linarith
theorem ff {p q:ℕ} (hp:2<=p)
  (hx:1<=Real.log (p:ℝ))
  (hy:1<=Real.log (Real.log (p:ℝ)))
  (hsm:Real.log (Real.log (p:ℝ))<=(Real.log (p:ℝ))^(1/2:ℝ))
  (hq:1000*(Real.log (p:ℝ)/Real.log (Real.log (p:ℝ)))<=(q:ℝ)):
  (p:ℝ)/(q.factorial:ℝ)<=(p:ℝ)^(-100:ℝ):=by
 let x:ℝ:=Real.log (p:ℝ)
 let y:ℝ:=Real.log x
 let m:ℕ:=q/2
 have Hx:0<x:=lt_of_lt_of_le zero_lt_one hx
 have Hy:0<y:=lt_of_lt_of_le zero_lt_one hy
 have ht:1<=x/y:=by
  apply (one_le_div Hy).mpr
  have:=Real.log_le_sub_one_of_pos Hx
  dsimp [y]
  linarith
 have hq2:2<=q:=by
  have:(2:ℝ)<=q:=by change 1000*(x/y)<=(q:ℝ) at hq;linarith
  exact_mod_cast this
 have hqm:q<=4*m:=by dsimp [m];omega
 have hQM:(q:ℝ)<=4*(m:ℝ):=by exact_mod_cast hqm
 have hO:250*(x/y)<=(m:ℝ):=by
  change 1000*(x/y)<=(q:ℝ) at hq
  linarith
 have Hq:0<x^(1/2:ℝ):=Real.rpow_pos_of_pos Hx _
 have Hr:x^(1/2:ℝ)*x^(1/2:ℝ)=x:=by
  rw [← Real.rpow_add Hx]
  norm_num
 have Ht:x^(1/2:ℝ)<=x/y:=by
  apply (le_div_iff₀ Hy).mpr
  calc
   x^(1/2:ℝ)*y<=x^(1/2:ℝ)*x^(1/2:ℝ):=
    mul_le_mul_of_nonneg_left hsm (le_of_lt Hq)
   _=x:=Hr
 have HQ:x^(1/2:ℝ)<=(m:ℝ):=by linarith
 have hm0:0<(m:ℝ):=Hq.trans_le HQ
 have hLO:y/2<=Real.log (m:ℝ):=by
  have hh:=Real.log_le_log Hq HQ
  rw [Real.log_rpow Hx] at hh
  dsimp [y]
  linarith
 have Hh0:0<(q.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos q
 have hpow:(m:ℝ)^m<=(q.factorial:ℝ):=by
  exact_mod_cast HP hq2
 have Hlo:(m:ℝ)*Real.log (m:ℝ)<=Real.log (q.factorial:ℝ):=by
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos hm0 _) hpow
 have HR:125*x<=(m:ℝ)*Real.log (m:ℝ):=by
  calc
   125*x=(250*(x/y))*(y/2):=by field_simp [Hy.ne'];ring
   _<=(m:ℝ)*Real.log (m:ℝ):=
    mul_le_mul hO hLO (by positivity) (Nat.cast_nonneg _)
 have hp0:(0:ℝ)<p:=by exact_mod_cast (lt_of_lt_of_le (by norm_num:0<2) hp)
 have hfa:(p:ℝ)^(101:ℕ)<=(q.factorial:ℝ):=by
  apply (Real.log_le_log_iff (pow_pos hp0 _) Hh0).mp
  rw [Real.log_pow]
  change (101:ℝ)*x<=Real.log (q.factorial:ℝ)
  linarith
 calc
  (p:ℝ)/(q.factorial:ℝ)<=(p:ℝ)/(p:ℝ)^(101:ℕ):=
   div_le_div_of_nonneg_left (le_of_lt hp0) (pow_pos hp0 _) hfa
  _=(p:ℝ)^(-100:ℝ):=by
   have he:=(Real.rpow_sub hp0 (1:ℝ) (101:ℝ)).symm
   norm_num only [Real.rpow_one,Real.rpow_natCast,sub_eq_add_neg] at he
   simpa using he
theorem Ef:∀ᶠ p:ℕ in atTop,
  (p:ℝ)/((cO p).factorial:ℝ)<=(p:ℝ)^(-100:ℝ):=by
 have hLO:Tendsto (fun p:ℕ=>Real.log (p:ℝ)) atTop atTop:=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have Hlo:Tendsto (fun p:ℕ=>Real.log (Real.log (p:ℝ))) atTop atTop:=
  Real.tendsto_log_atTop.comp hLO
 have Hr:Tendsto (fun p:ℕ=>
   Real.log (Real.log (p:ℝ))/(Real.log (p:ℝ))^(1/2:ℝ)) atTop (𝓝 0):=
  (isLittleO_log_rpow_atTop (by norm_num:(0:ℝ)<1/2)).tendsto_div_nhds_zero.comp hLO
 have HR:∀ᶠ p:ℕ in atTop,
   Real.log (Real.log (p:ℝ))/(Real.log (p:ℝ))^(1/2:ℝ)<1:=
  (tendsto_order.1 Hr).2 1 (by norm_num)
 filter_upwards [eventually_ge_atTop (2:ℕ),hLO.eventually_ge_atTop 1,
  Hlo.eventually_ge_atTop 1,HR] with p hp hx hy hr
 have Hx:0<Real.log (p:ℝ):=lt_of_lt_of_le zero_lt_one hx
 have Hy:0<Real.log (Real.log (p:ℝ)):=lt_of_lt_of_le zero_lt_one hy
 have ht:1<=Real.log (p:ℝ)/Real.log (Real.log (p:ℝ)):=by
  apply (one_le_div Hy).mpr
  have:=Real.log_le_sub_one_of_pos Hx
  linarith
 have hsm:Real.log (Real.log (p:ℝ))<=(Real.log (p:ℝ))^(1/2:ℝ):=
  (div_lt_one (Real.rpow_pos_of_pos Hx _)).mp hr |>.le
 exact ff hp hx hy hsm (cOL ht)
theorem mfl (h:ℕ):
  (h:ℝ)^(4*h)<=((5*h).factorial:ℝ):=by
 have hn:h^(4*h)<=(5*h).factorial:=by
  calc
   h^(4*h)<=h.factorial*h^(4*h):=by
    simpa only [Nat.succ_eq_add_one,Nat.zero_add,one_mul] using
     Nat.mul_le_mul_right (h^(4*h))
     (Nat.succ_le_of_lt (Nat.factorial_pos h))
   _<=(5*h).factorial:=by
    simpa only [show 5*h-h=4*h by omega] using
     Nat.factorial_mul_pow_sub_le_factorial (show h<=5*h by omega)
 exact_mod_cast hn
theorem mbb {k v:ℝ} (hk:1<=k) (hv:0<=v)
  (hca:v<=k^(5/8:ℝ)):v^(26:ℕ)/(8*k^(18:ℕ))<=k^(-1:ℝ):=by
 have Hk:0<k:=lt_of_lt_of_le zero_lt_one hk
 calc
  v^(26:ℕ)/(8*k^(18:ℕ))
    <=(k^(5/8:ℝ))^(26:ℕ)/(8*k^(18:ℕ)):=by gcongr
  _=k^(-7/4:ℝ)/8:=by
   rw [← Real.rpow_mul_natCast Hk.le,← Real.rpow_natCast k 18]
   calc
    _=(k^((5/8:ℝ)*26)/k^(18:ℝ))/8:=by
     simp only [div_div,mul_comm,Nat.cast_ofNat]
    _=_:=by rw [← Real.rpow_sub Hk];norm_num
  _<=k^(-7/4:ℝ):=div_le_self (Real.rpow_nonneg Hk.le _) (by norm_num)
  _<=k^(-1:ℝ):=Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
theorem nU {k μ:ℝ} {h:ℕ}
  (hk:1<=k) (hh:0<h) (hca:(h:ℝ)<=k^(5/8:ℝ))
  (Hu:0<=μ) (HU:μ<=(h:ℝ)^(6:ℕ)/(2*k^(4:ℕ))):
  (4*k^(2:ℕ))^h*μ^(5*h)/((5*h).factorial:ℝ)<=
   k^(-(h:ℝ)):=by
 have Hk:0<k:=lt_of_lt_of_le zero_lt_one hk
 have hh0:0<(h:ℝ):=by exact_mod_cast hh
 have Ht:=mfl h
 have HB:0<=4*k^(2:ℕ):=by positivity
 calc
  (4*k^(2:ℕ))^h*μ^(5*h)/((5*h).factorial:ℝ)
    <=(4*k^(2:ℕ))^h*μ^(5*h)/(h:ℝ)^(4*h):=
     div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg HB _) (pow_nonneg Hu _))
      (pow_pos hh0 _) Ht
  _<=(4*k^(2:ℕ))^h*
     ((h:ℝ)^(6:ℕ)/(2*k^(4:ℕ)))^(5*h)/(h:ℝ)^(4*h):=by
     gcongr
  _=((h:ℝ)^(26:ℕ)/(8*k^(18:ℕ)))^h:=by
   rw [pow_mul,pow_mul,← mul_pow,← div_pow]
   congr 1
   field_simp [Hk.ne',hh0.ne']
   ring
  _<=(k^(-1:ℝ))^h:=by
   gcongr
   exact mbb hk hh0.le hca
  _=k^(-(h:ℝ)):=by
   rw [← Real.rpow_mul_natCast Hk.le]
   congr 1
   ring
def Mf(k:ℕ):ℝ:=(k:ℝ)^(-(H k:ℝ))
theorem MZ:Tendsto Mf atTop (𝓝 0):=by
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
   (nZ (by norm_num:(-1:ℝ)<0))
 · exact Eventually.of_forall fun k=>Real.rpow_nonneg (Nat.cast_nonneg k) _
 · filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
   have hH:(1:ℝ)<=H k:=by exact_mod_cast Hl hk
   exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by linarith)
theorem cFT:
  Tendsto (fun p:ℕ=>(p:ℝ)^(-100:ℝ)) atTop (𝓝 0):=
 nZ (by norm_num)
end
end GS.Asymptotics
end
section
namespace GS.CT
open scoped BigOperators
open Filter Topology
open CM
universe u
section Finite
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
theorem UL
  (k:ℕ) (Hk:1<=k) (hk:k<=Fintype.card G)
  (Hq:k^2<=Fintype.card G) (NU:Fintype.card G<=2*k^2):
  uP (eS (Finset.univ:Finset G) k)
    (fun A=>¬ UC A 6
     (30*Pr.H k) (Pr.H k))<=
   (k:ℝ)^(-(Pr.H k:ℝ)):=by
 classical
 let h:=Pr.H k
 let μ:ℝ:=(Fintype.card G:ℝ)*(h.choose 6:ℝ)*
  DS.fR (Fintype.card G) k 6
 have HK:0<k:=lt_of_lt_of_le Nat.zero_lt_one Hk
 have hh:0<h:=lt_of_lt_of_le Nat.zero_lt_one (Asymptotics.Hl Hk)
 have hca:(h:ℝ)<=(k:ℝ)^(5/8:ℝ):=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg k) _)
 have Hu:0<=μ:=
  mul_nonneg (by positivity) (DS.fN _ _ _)
 have HU:μ<=(h:ℝ)^6/(2*(k:ℝ)^4):=
  HA (Fintype.card G) k h HK hk Hq
 have nr:(Fintype.card G:ℝ)<=2*(k:ℝ)^2:=by
  exact_mod_cast NU
 have hDE:
   (∑ a∈Finset.range (h+1),((Fintype.card G).choose a:ℝ))<=
    (4*(k:ℝ)^2)^h:=by
  calc
   (∑ a∈Finset.range (h+1),((Fintype.card G).choose a:ℝ))<=
     ((2:ℝ)*(Fintype.card G:ℝ))^h:=
    cDC (Fintype.card G) h (Fintype.card_pos (α:=G))
   _<=(4*(k:ℝ)^2)^h:=
    pow_le_pow_left₀ (by positivity) (by linarith) h
 have Hn:=Ul
  (G:=G) k 6 (5*h) h hk (by norm_num)
 have HB:6*(5*h)=30*h:=by omega
 rw [HB] at Hn
 calc
  uP (eS (Finset.univ:Finset G) k)
    (fun A=>¬ UC A 6 (30*Pr.H k)
     (Pr.H k))<=
    (∑ a∈Finset.range (h+1),((Fintype.card G).choose a:ℝ))*
     μ^(5*h)/((5*h).factorial:ℝ):=Hn
  _<=(4*(k:ℝ)^2)^h*μ^(5*h)/((5*h).factorial:ℝ):=
   div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hDE (pow_nonneg Hu _)) (Nat.cast_nonneg _)
  _<=(k:ℝ)^(-(h:ℝ)):=
   Asymptotics.nU
    (by exact_mod_cast Hk) hh hca Hu HU
end Finite
noncomputable def Co (p:PI):ℝ:=
 uP
  (eS (Finset.univ:Finset (ZMod (p:ℕ))) (Nat.sqrt (p:ℕ)))
  (fun A=>¬ NB A (Pr.J (p:ℕ)))
noncomputable def Mu (p:PI):ℝ:=
 uP
  (eS (Finset.univ:Finset (ZMod (p:ℕ))) (Nat.sqrt (p:ℕ)))
  (fun A=>¬ UC A 6
   (30*Pr.H (Nat.sqrt (p:ℕ))) (Pr.H (Nat.sqrt (p:ℕ))))
noncomputable def Pf (p:PI):ℝ:=
 uP
  (eS (Finset.univ:Finset (ZMod (p:ℕ))) (Nat.sqrt (p:ℕ)))
  (fun A=>¬ (NB A (Pr.J (p:ℕ))/\
   UC A 6 (30*Pr.H (Nat.sqrt (p:ℕ)))
    (Pr.H (Nat.sqrt (p:ℕ)))))
theorem pCF (p:PI):
  Co p<=
   ((p:ℕ):ℝ)/((Pr.cO (p:ℕ)).factorial:ℝ):=by
 unfold Co
 have h:=nB (G:=ZMod (p:ℕ))
  (Nat.sqrt (p:ℕ)) (Pr.J (p:ℕ))
  (Pr.cO (p:ℕ))
  (by simpa only [ZMod.card] using Nat.sqrt_le_self (p:ℕ))
  (by simpa only [ZMod.card] using Nat.sqrt_le' (p:ℕ))
  (Pr.fK (p:ℕ))
 simpa only [ZMod.card] using h
theorem pY (p:PI)(hk:3<=Nat.sqrt (p:ℕ)):
   Mu p<=Asymptotics.Mf (Nat.sqrt (p:ℕ)):=by
 unfold Mu Asymptotics.Mf
 apply UL
 · omega
 · simpa only [ZMod.card] using Nat.sqrt_le_self (p:ℕ)
 · simpa only [ZMod.card] using Nat.sqrt_le' (p:ℕ)
 · have hs:=Nat.lt_succ_sqrt' (p:ℕ)
   have hm:=Nat.mul_le_mul_left (Nat.sqrt (p:ℕ)) hk
   have Hr:(p:ℕ)<=2*(Nat.sqrt (p:ℕ))^2:=by nlinarith
   simpa only [ZMod.card] using Hr
theorem EE:
  ∀ᶠ p:PI in atTop,
   Co p<=((p:ℕ):ℝ)^(-100:ℝ):=by
 have Ht:=Asymptotics.pv.eventually
  Asymptotics.Ef
 filter_upwards[Ht] with p hp
 exact(pCF p).trans hp
theorem eU:
  ∀ᶠ p:PI in atTop,
   Mu p<=Asymptotics.Mf (Nat.sqrt (p:ℕ)):=by
 filter_upwards [Asymptotics.ps.eventually_ge_atTop 3] with p hp
 exact pY p hp
theorem pCI (p:PI):
 Pf p<=Co p+Mu p:=(um _ _ _ (fun _ _=>not_and_or.mp)).trans (uL _ _ _)
theorem eu:
  ∀ᶠ p:PI in atTop,
   Pf p<=((p:ℕ):ℝ)^(-100:ℝ)+
    Asymptotics.Mf (Nat.sqrt (p:ℕ)):=by
 filter_upwards [EE,
  eU] with p hc hm
 exact (pCI p).trans (add_le_add hc hm)
theorem pz:
  Tendsto Pf atTop (𝓝 (0:ℝ)):=by
 have Hr:Tendsto
   (fun p:PI=>((p:ℕ):ℝ)^(-100:ℝ)+
    Asymptotics.Mf (Nat.sqrt (p:ℕ))) atTop (𝓝 (0:ℝ)):=by
  simpa only [Function.comp_def,zero_add] using
   ((Asymptotics.cFT.comp
    Asymptotics.pv).add
    (Asymptotics.MZ.comp
     Asymptotics.ps))
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hr
 · exact Eventually.of_forall (fun p=>uN _ _)
 · exact eu
end GS.CT
end
section
namespace GS
namespace WC
open scoped BigOperators FinsetFamily
universe u v
open SP
section LC
variable{α:Type u}[DecidableEq α]
theorem BS (U:Finset α)(θ:ℝ)(f g:Finset α->ℝ):
  bm U θ (fun B=>f B-g B)=bm U θ f-bm U θ g:=by
 simp only [bm,mul_sub,Finset.sum_sub_distrib]
theorem Ha (U:Finset α)(θ:ℝ)
  (Y:Finset α->ℝ)(s:ℝ):
  HasDerivAt
   (fun t=>bm U θ (fun B=>Real.exp (-t*Y B)))
   (-bm U θ (fun B=>Y B*Real.exp (-s*Y B))) s:=by
 have Ht (B:Finset α):
   HasDerivAt (fun t=>bW U B θ*Real.exp (-t*Y B))
    (-(bW U B θ*(Y B*Real.exp (-s*Y B)))) s:=by
  convert! (((hasDerivAt_id s).neg.mul_const (Y B)).exp).const_mul
   (bW U B θ) using 1;simp [mul_comm]
 simpa only [bm,Finset.sum_neg_distrib] using
  (HasDerivAt.fun_sum (fun B (_:B∈U.powerset)=>Ht B))
theorem BT
  (U:Finset α) (θ:ℝ) (Y:Finset α->ℝ) (μ Δ:ℝ)
  (Ht:∀ s,0<=s->
   (μ - s*Δ)*bm U θ (fun B=>Real.exp (-s*Y B))<=
    bm U θ (fun B=>Y B*Real.exp (-s*Y B)))
  {s:ℝ} (hs:0<=s):
  bm U θ (fun B=>Real.exp (-s*Y B))<=
   Real.exp (-s*μ+s^2*Δ/2):=by
 let L:ℝ->ℝ:=fun t=>bm U θ (fun B=>Real.exp (-t*Y B))
 let Q:ℝ->ℝ:=fun t=>t*μ - t^2*Δ/2
 let H:ℝ->ℝ:=fun t=>L t*Real.exp (Q t)
 let D:ℝ->ℝ:=fun t=>
  ((μ - t*Δ)*L t -
   bm U θ (fun B=>Y B*Real.exp (-t*Y B)))*Real.exp (Q t)
 have hH (t:ℝ):HasDerivAt H (D t) t:=by
  have hL:=Ha U θ Y t
  have hQ:HasDerivAt Q (μ - t*Δ) t:=by
   convert! ((hasDerivAt_id t).mul_const μ).sub
    ((((hasDerivAt_id t).pow 2).mul_const Δ).div_const 2) using 1
   simp [mul_comm];ring
  convert! hL.mul hQ.exp using 1;simp [D,L,mul_comm];ring
 have Hn:AntitoneOn H (Set.Ici 0):=by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
   (fun t _=>(hH t).continuousAt.continuousWithinAt)
   (fun t _=>(hH t).hasDerivWithinAt)
  intro t ht
  have HT:0<=t:=Set.mem_Ici.mp (interior_subset ht)
  exact mul_nonpos_of_nonpos_of_nonneg
   (sub_nonpos.mpr (Ht t HT)) (Real.exp_nonneg _)
 have hH0:H 0=1:=by
  simp [H,L,Q,bo]
 have hbound:L s*Real.exp (Q s)<=1:=by
  have h:=Hn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  simpa only [hH0] using h
 calc
  _<=1/Real.exp (Q s):=(le_div_iff₀ (Real.exp_pos _)).mpr hbound
  _=_:=by
   rw [one_div,← Real.exp_neg]
   congr 1
   dsimp [Q]
   ring
theorem Lo
   (U:Finset α){θ:ℝ}(Ht:0<=θ)(hT1:θ<=1)
   (Y:Finset α->ℝ)(μ Δ t:ℝ)(hΔ:0<Δ)(ht:0<t)
   (LA:∀ s,0<=s->
     bm U θ (fun B=>Real.exp (-s*Y B))<=
       Real.exp (-s*μ+s^2*Δ/2)):
   bm U θ (fun B=>if Y B<=μ-t then 1 else 0)<=
     Real.exp (-(t^2)/(2*Δ)):=by
 classical
 let s:ℝ:=t/Δ
 have hs:0<=s:=(div_pos ht hΔ).le
 have HN (B:Finset α):
     Real.exp (-s*(μ-t))*(if Y B<=μ-t then 1 else 0)<=
       Real.exp (-s*Y B):=by
   split_ifs with hB
   · simp only [mul_one]
     apply Real.exp_le_exp.mpr
     exact mul_le_mul_of_nonpos_left hB (neg_nonpos.mpr hs)
   · simpa using Real.exp_nonneg (-s*Y B)
 have Hn:=Bm U Ht hT1 (fun B _=>HN B)
 rw [BM] at Hn
 have hbound:=Hn.trans (LA s hs)
 have Hr:
     bm U θ (fun B=>if Y B<=μ-t then 1 else 0)<=
       Real.exp (-s*μ+s^2*Δ/2)/Real.exp (-s*(μ-t)):=by
   apply (le_div_iff₀ (Real.exp_pos _)).mpr
   simpa only [mul_comm] using hbound
 calc
   _<=_:=Hr
   _=_:=by
     rw [←Real.exp_sub]
     congr 1
     dsimp [s]
     field_simp
     ring
end LC
section wc
variable{α:Type u}{ι:Type v}[DecidableEq α]
noncomputable def monomial(S B:Finset α):ℝ:=if S⊆B then 1 else 0
theorem Mn {U S:Finset α}(Hu:S⊆U)(θ:ℝ)(f:Finset α->ℝ):
  bm U θ (fun B=>monomial S B*f B)=
   θ^S.card*bm U θ (fun B=>f (B∪S)):=by
 have h:=BL Hu θ (fun C=>f (C∪S))
 simp only [Finset.sdiff_union_self_eq_union] at h
 rw [←h]
 apply bc
 intro B _
 by_cases hB:S⊆B
 · simp [monomial,hB,Finset.union_eq_left.mpr hB]
 · simp [monomial,hB]
theorem aN {U S:Finset α} (Hu:S⊆U)
  {θ:ℝ} (h₀:0<=θ) (h₁:θ<=1) {f:Finset α->ℝ} (hf:Antitone f):
  bm U θ (fun B=>monomial S B*f B)<=θ^S.card*bm U θ f:=by
 rw [Mn Hu]
 exact mul_le_mul_of_nonneg_left (Bm U h₀ h₁
  fun _ _=>hf Finset.subset_union_left) (pow_nonneg h₀ _)
theorem cSe (I:Finset ι)(support:ι->Finset α)
  (weight:ι->ℝ)(B:Finset α):
  cS I support weight B=∑i∈I,weight i*monomial (support i) B:=by
 unfold cS
 apply Finset.sum_congr rfl
 intro i _
 by_cases h:support i⊆B<;>simp [monomial,h]
theorem MM (U:Finset α)(θ:ℝ)(I:Finset ι)
  (support:ι->Finset α)(weight:ι->ℝ)(f:Finset α->ℝ):
  bm U θ (fun B=>cS I support weight B*f B)=
   ∑i∈I,weight i*bm U θ (fun B=>monomial (support i) B*f B):=by
 simp only [cSe,Finset.sum_mul,mul_assoc,bs,
  BM]
theorem bS (U:Finset α) (θ:ℝ)
  (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
  (HB:∀ i∈I,support i⊆U):
  bm U θ (cS I support weight)=
   ∑ i∈I,weight i*θ^(support i).card:=by
 have h:=MM U θ I support weight (fun _=>1)
 simp only [mul_one] at h
 rw [h]
 exact Finset.sum_congr rfl fun i hi=>congrArg (weight i*·) (Bs (HB i hi) θ)
noncomputable def lO (I:Finset ι)(support:ι->Finset α)
  (weight:ι->ℝ)(θ:ℝ)(S:Finset α):ℝ:=by
 classical
 exact∑j∈I.filter (fun j=>¬ Disjoint S (support j)),
  weight j*θ^(S∪support j).card
noncomputable def wO (I:Finset ι)(support:ι->Finset α)
  (weight:ι->ℝ)(θ:ℝ):ℝ:=
 ∑i∈I,weight i*lO I support weight θ (support i)
theorem tI
   (U:Finset α) {θ s:ℝ} (h₀:0<=θ) (h₁:θ<=1) (hs:0<=s)
   (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
   (HB:∀ i∈I,support i⊆U) (hw:∀ i∈I,0<=weight i)
   (S:Finset α) (hS:S⊆U):
   (θ^S.card - s*lO I support weight θ S)*
       bm U θ (fun B=>Real.exp (-s*cS I support weight B))<=
     bm U θ (fun B=>
       monomial S B*Real.exp (-s*cS I support weight B)):=by
 classical
 let Y:=cS I support weight
 let F:=fun B=>Real.exp (-s*Y B)
 let J:=I.filter (fun j=>¬ Disjoint S (support j))
 let Z:=cS J (fun j=>support j \ S) weight
 have hF:Antitone F:=fun _ _ h=>Real.exp_le_exp.mpr
   (mul_le_mul_of_nonpos_left (DS.mo I support weight hw h) (neg_nonpos.mpr hs))
 have IC (B:Finset α):Y (B∪S)<=Y B+Z B:=by
   simp only [Y,Z,J,cS,Finset.sum_filter,← Finset.sum_add_distrib]
   apply Finset.sum_le_sum
   intro j hj
   by_cases h:support j⊆B∪S
   · have hd:support j \ S⊆B:=fun x hx=>
       (Finset.mem_union.mp (h (Finset.mem_sdiff.mp hx).1)).resolve_right (Finset.mem_sdiff.mp hx).2
     by_cases dd:Disjoint S (support j)
     · have hB:support j⊆B:=by simpa only [Finset.sdiff_eq_self_of_disjoint dd.symm] using hd
       simp [dd,h,hB]
     · simp only [dd,not_false_eq_true,h,hd,if_true]
       split_ifs<;>linarith [hw j hj]
   · simp only [if_neg h]
     split_ifs<;>linarith [hw j hj]
 have cross:θ^S.card*bm U θ (fun B=>Z B*F B)<=
     lO I support weight θ S*bm U θ F:=by
   rw [show Z=cS J (fun j=>support j \ S) weight from rfl,MM]
   unfold lO
   rw [Finset.mul_sum,Finset.sum_mul]
   apply Finset.sum_le_sum
   intro j hj
   have Hj:=(Finset.mem_filter.mp hj).1
   have h:=aN (Finset.sdiff_subset.trans (HB j Hj):
     support j \ S⊆U) h₀ h₁ hF
   have hp:θ^S.card*θ^(support j \ S).card=θ^(S∪support j).card:=by
     rw [← pow_add,add_comm,← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
       Finset.sdiff_union_self_eq_union,Finset.union_comm]
   calc
     _=weight j*(θ^S.card*_):=by ring
     _<=weight j*(θ^S.card*(θ^(support j \ S).card*bm U θ F)):=
       mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (pow_nonneg h₀ _)) (hw j Hj)
     _=_:=by rw [← mul_assoc (θ^S.card),hp];ring
 have pointwise (B:Finset α):F B - s*(Z B*F B)<=F (B∪S):=by
   calc
     _=F B*(1 - s*Z B):=by ring
     _<=F B*Real.exp (-(s*Z B)):=
       mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (Real.exp_nonneg _)
     _=Real.exp (-s*(Y B+Z B)):=by dsimp [F];rw [← Real.exp_add];congr 1;ring
     _<=_:=Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (IC B) (neg_nonpos.mpr hs))
 have h:=Bm U h₀ h₁ (fun B _=>pointwise B)
 rw [BS,BM] at h
 change _*bm U θ F<=bm U θ (fun B=>monomial S B*F B)
 rw [Mn hS]
 nlinarith only [mul_le_mul_of_nonneg_left h (pow_nonneg h₀ S.card),
   mul_le_mul_of_nonneg_left cross hs]
theorem ti
  (U:Finset α) {θ s:ℝ} (h₀:0<=θ) (h₁:θ<=1) (hs:0<=s)
  (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
  (HB:∀ i∈I,support i⊆U) (hw:∀ i∈I,0<=weight i):
  (bm U θ (cS I support weight) - s*wO I support weight θ)*
    bm U θ (fun B=>Real.exp (-s*cS I support weight B))<=
   bm U θ (fun B=>cS I support weight B*
    Real.exp (-s*cS I support weight B)):=by
 rw [MM,bS U θ I support weight HB]
 simp only [wO,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
 apply Finset.sum_le_sum
 intro i hi
 convert mul_le_mul_of_nonneg_left
  (tI U h₀ h₁ hs I support weight HB hw _ (HB i hi)) (hw i hi)
  using 1
 ring
theorem wB
  (U:Finset α){θ s:ℝ}(Ht:0<=θ)(hT1:θ<=1)(hs:0<=s)
  (I:Finset ι)(support:ι->Finset α)(weight:ι->ℝ)
  (HB:∀ i∈I,support i⊆U)(hw:∀ i∈I,0<=weight i):
  bm U θ (fun B=>Real.exp (-s*cS I support weight B))<=
   Real.exp (-s*bm U θ (cS I support weight)+
    s^2*wO I support weight θ/2):=by
 apply BT
   U θ (cS I support weight)
   (bm U θ (cS I support weight))
   (wO I support weight θ) ?_ hs
 intro t ht
 exact ti U Ht hT1 ht I support weight HB hw
theorem wt
  (U:Finset α){θ:ℝ}(Ht:0<=θ)(hT1:θ<=1)
  (I:Finset ι)(support:ι->Finset α)(weight:ι->ℝ)
  (HB:∀ i∈I,support i⊆U)(hw:∀ i∈I,0<=weight i)
  (D t:ℝ)(hD:0<D)(ht:0<t)
  (Hv:wO I support weight θ<=D):
  bm U θ (fun B=>if cS I support weight B<=
    bm U θ (cS I support weight) - t then 1 else 0)<=
   Real.exp (-(t^2)/(2*D)):=by
 apply Lo U Ht hT1
   (cS I support weight)
   (bm U θ (cS I support weight)) D t hD ht
 intro s hs
 refine (wB U Ht hT1 hs I support weight HB hw).trans ?_
 apply Real.exp_le_exp.mpr
 have hmul:=mul_le_mul_of_nonneg_left Hv (sq_nonneg s)
 linarith
end wc
end WC
end GS
end
section
namespace GS.WC
open scoped BigOperators
section Bl
def Bn(N m j:ℕ):ℕ:=
 N.choose j*m^j*(N-m)^(N-j)
theorem Br (N m j:ℕ)(hj:j<N):
  Bn N m (j+1)*((j+1)*(N-m))=
   Bn N m j*((N-j)*m):=by
 have hpow:N-j=(N - (j+1))+1:=by omega
 have Hw:(N-m)^(N-j)=
   (N-m)^(N - (j+1))*(N-m):=by rw [hpow,pow_succ]
 have hc:=Nat.choose_succ_right_eq N j
 unfold Bn
 rw [pow_succ,Hw]
 calc
  _=(N.choose (j+1)*(j+1))*m^j*m*
    (N-m)^(N - (j+1))*(N-m):=by ring
  _=_:=by rw [hc];ring
theorem Nu (N m j:ℕ) (hm:m<=N) (hj:j<=N):
   Bn N m j<=Bn N m m:=by
 rcases eq_or_lt_of_le hm with rfl | Ht
 · rcases eq_or_lt_of_le hj with rfl | hj
   · rfl
   · simp [Bn,zero_pow (Nat.sub_pos_of_lt hj).ne']
 let f:=Bn N m
 have cancel (i:ℕ):0<(i+1)*(N-m):=Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt Ht)
 rcases le_total j m with Hj | HJ
 · have inc:MonotoneOn f (Set.Iic m):=by
     apply monotoneOn_of_le_succ Set.ordConnected_Iic
     intro i _ _ hi
     have hi':i+1<=m:=hi
     change Bn N m i<=Bn N m (i+1)
     apply Nat.le_of_mul_le_mul_right _ (cancel i)
     rw [Br N m i (by omega)]
     apply Nat.mul_le_mul_left
     simpa only [Nat.mul_comm (N-i)] using
       Nat.mul_le_mul hi' (Nat.sub_le_sub_left (Nat.le_of_succ_le hi') N)
   exact inc (Set.mem_Iic.mpr Hj) (Set.mem_Iic.mpr le_rfl) Hj
 · have dec:AntitoneOn f (Set.Icc m N):=by
     apply antitoneOn_of_succ_le Set.ordConnected_Icc
     intro i _ hi hi'
     have hmi:m<=i:=hi.1
     have Hn:i+1<=N:=hi'.2
     change Bn N m (i+1)<=Bn N m i
     apply Nat.le_of_mul_le_mul_right _ (cancel i)
     rw [Br N m i (by omega)]
     apply Nat.mul_le_mul_left
     simpa only [Nat.mul_comm (N-i)] using
       Nat.mul_le_mul (hmi.trans (Nat.le_succ _)) (Nat.sub_le_sub_left hmi N)
   exact dec ⟨le_rfl,hm⟩ ⟨HJ,hj⟩ HJ
theorem Bb (N m:ℕ)(hm:m<=N):
  N^N<=(N+1)*Bn N m m:=by
 calc
  _=∑j∈Finset.range (N+1),Bn N m j:=by
   simpa only [Bn,Nat.cast_id,Nat.add_sub_of_le hm,mul_comm,mul_left_comm,mul_assoc]
    using add_pow m (N-m) N
  _<=∑_∈Finset.range (N+1),Bn N m m:=
   Finset.sum_le_sum fun j hj=>Nu N m j hm (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  _=_:=by simp
noncomputable def BN(N m j:ℕ):ℝ:=
 (N.choose j:ℝ)*((m:ℝ)/N)^j*(1 -(m:ℝ)/N)^(N-j)
theorem bmm(N m:ℕ)(hm:m<=N):
   1<=((N+1:ℕ):ℝ)*BN N m m:=by
 rcases Nat.eq_zero_or_pos N with rfl | hN
 · have:=Nat.eq_zero_of_le_zero hm
   simp_all[BN]
 have h₀:(N:ℝ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
 have Hr:1 -(m:ℝ)/N=((N-m:ℕ):ℝ)/N:=by
   rw[Nat.cast_sub hm]
   field_simp
 have Hn:(N:ℝ)^m*N^(N-m)=(N:ℝ)^N:=by
   rw[←pow_add,Nat.add_sub_of_le hm]
 have h:(N:ℝ)^N<=((N+1:ℕ):ℝ)*(Bn N m m:ℝ):=by
   exact_mod_cast Bb N m hm
 simp only[Bn,Nat.cast_mul,Nat.cast_pow] at h
 unfold BN
 rw[Hr,div_pow,div_pow]
 field_simp
 nlinarith only[h,Hn]
end Bl
end GS.WC
end
section
namespace GS.DE
open scoped BigOperators Classical
universe u
variable{α:Type u}[DecidableEq α]
theorem UE (U:Finset α) (n b:ℕ)
   (bd:Finset α->Prop) (hb:b<=n) (hn:n<=U.card)
   (Hw:∀ C B:Finset α,C⊆B->bd B->bd C):
   uP (eS U n) (fun B=>∃ E⊆B,E.card<=b/\bd (B \ E))<=
     (n.choose b:ℝ)*uP (eS U (n - b)) bd:=by
 classical
 let rW:=(eS U (n-b)).filter bd
 have Ht:=US (eS U n) rW (fun C B=>C⊆B)
 refine (le_trans (um _ _ _ ?_) Ht).trans_eq ?_
 · rintro B hB ⟨E,hEB,hc,HB⟩
   obtain ⟨Hu,Hn⟩:=Ms.mp hB
   obtain ⟨D,hED,db,hD⟩:=Finset.exists_subsuperset_card_eq hEB hc (Hn.symm ▸ hb)
   refine ⟨B \ D,Finset.mem_filter.mpr ⟨Ms.mpr ⟨Finset.sdiff_subset.trans Hu,
     by rw [Finset.card_sdiff_of_subset db,Hn,hD]⟩,
     Hw _ _ (Finset.sdiff_subset_sdiff_right B hED) HB⟩,Finset.sdiff_subset⟩
 · have HR (C) (hC:C∈rW):
       uP (eS U n) (fun B=>C⊆B)=
       (n.choose b:ℝ)/U.card.choose (n-b):=by
     obtain ⟨hCU,Hr⟩:=Ms.mp (Finset.mem_filter.mp hC).1
     rw [DS.er U C n hCU hn,
       Hr,DS.FC,Nat.choose_symm hb]
   rw [Finset.sum_congr rfl HR,Finset.sum_const,nsmul_eq_mul,uf,
     Ce]
   dsimp [rW]
   ring
end GS.DE
end
section
namespace GS
namespace WC
open scoped BigOperators FinsetFamily
open SP
universe u v
section Tr
variable{α:Type u}{ι:Type v}[DecidableEq α]
theorem Sy(N m:ℕ):0<=(m:ℝ)/N:=by positivity
theorem sy (N m:ℕ)(hm:m<=N):(m:ℝ)/N<=1:=by
 by_cases hN:N=0
 · subst N
   simp
 · have Hn:(0:ℝ)<N:=by exact_mod_cast Nat.pos_of_ne_zero hN
   exact (div_le_one Hn).mpr (by exact_mod_cast hm)
theorem bL (U:Finset α)(m:ℕ)(hm:m<=U.card)
  (θ:ℝ)(f:Finset α->ℝ):
  bm U θ (fun B=>if B.card=m then f B else 0)=
   ((U.card.choose m:ℝ)*θ^m*(1-θ)^(U.card-m))*
    uM (eS U m) f:=by
 classical
 have hc:(U.card.choose m:ℝ)≠0:=by
  exact_mod_cast (Nat.choose_pos hm).ne'
 calc
  _=∑B∈eS U m,bW U B θ*f B:=by
   simp only [bm,mul_ite,mul_zero]
   rw [←Finset.sum_filter,←Finset.powersetCard_eq_filter]
   rfl
  _=(θ^m*(1-θ)^(U.card-m))*∑B∈eS U m,f B:=by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro B hB
   obtain ⟨Hu,hBm⟩:=Ms.mp hB
   simp only [bW,Finset.card_sdiff_of_subset Hu,hBm]
  _=_:=by
   rw [uM,Ce]
   field_simp [hc]
theorem eV (U:Finset α) (m:ℕ) (hm:m<=U.card)
  (event:Finset α->Prop) [DecidablePred event]:
  BN U.card m m*uP (eS U m) event<=
   bm U ((m:ℝ)/U.card) (fun B=>if event B then 1 else 0):=by
 classical
 let θ:ℝ:=(m:ℝ)/U.card
 have Ht:0<=θ:=Sy U.card m
 have hT1:θ<=1:=sy U.card m hm
 have Hr:=bL U m hm θ
  (fun B=>if event B then 1 else 0)
 rw [← ui] at Hr
 have Hn:bm U θ
   (fun B=>if B.card=m then (if event B then 1 else 0) else 0)<=
   bm U θ (fun B=>if event B then 1 else 0):=by
  apply Bm U Ht hT1
  intro B _
  split_ifs<;>norm_num
 rw [Hr] at Hn
 exact Hn
theorem eSp (U:Finset α) (m:ℕ)
  (hm:m<=U.card) (event:Finset α->Prop) [DecidablePred event]:
  uP (eS U m) event<=
   ((U.card+1:ℕ):ℝ)*
    bm U ((m:ℝ)/U.card) (fun B=>if event B then 1 else 0):=by
 classical
 have hmo:=bmm U.card m hm
 have hP:=uN (eS U m) event
 have hma:=eV U m hm event
 calc
  _=1*uP (eS U m) event:=by ring
  _<=(((U.card+1:ℕ):ℝ)*BN U.card m m)*
    uP (eS U m) event:=mul_le_mul_of_nonneg_right hmo hP
  _=((U.card+1:ℕ):ℝ)*
    (BN U.card m m*uP (eS U m) event):=by ring
  _<=_:=mul_le_mul_of_nonneg_left hma (Nat.cast_nonneg _)
theorem eB (U:Finset α) (m:ℕ) (hm:m<=U.card)
  (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
  (HB:∀ i∈I,support i⊆U) (hw:∀ i∈I,0<=weight i):
  uM (eS U m) (cS I support weight)<=
   bm U ((m:ℝ)/U.card) (cS I support weight):=by
 rw [DS.uS,
  bS U ((m:ℝ)/U.card) I support weight HB]
 apply Finset.sum_le_sum
 intro i hi
 exact mul_le_mul_of_nonneg_left
  (DS.EP U (support i) m (HB i hi) hm) (hw i hi)
end Tr
section Pv
variable{α:Type u}{ι:Type v}[DecidableEq α]
theorem wd (I:Finset ι)(support:ι->Finset α)
  (weight:ι->ℝ)(hw:∀ i∈I,0<=weight i)
  {ρ θ:ℝ}(Hr:0<=ρ)(Ht:ρ<=θ):
  wO I support weight ρ<=wO I support weight θ:=by
 classical
 unfold wO lO
 apply Finset.sum_le_sum
 intro i hi
 apply mul_le_mul_of_nonneg_left _ (hw i hi)
 apply Finset.sum_le_sum
 intro j hj
 apply mul_le_mul_of_nonneg_left _ (hw j (Finset.mem_filter.mp hj).1)
 exact pow_le_pow_left₀ Hr Ht _
theorem Ew
   (U:Finset α) (n b:ℕ) (Hn:0<n) (hb:b<=n) (hn:n<=U.card)
   (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
   (HB:∀ i∈I,support i⊆U) (hw:∀ i∈I,0<=weight i)
   (d:ℕ) (hd:∀ i∈I,(support i).card<=d)
   (D t:ℝ) (hD:0<D) (ht:0<t)
   (Hv:wO I support weight ((n:ℝ)/U.card)<=D):
   uP (eS U n) (fun B=>∃ E⊆B,E.card<=b/\
     cS I support weight (B \ E)<
       uM (eS U n) (cS I support weight) -
         (((d:ℝ)*b/n)*uM (eS U n) (cS I support weight)+t))<=
     (n.choose b:ℝ)*((U.card+1:ℕ):ℝ)*Real.exp (-(t^2)/(2*D)):=by
 classical
 let Y:=cS I support weight
 let ρ:ℝ:=(n:ℝ)/U.card
 let q:ℝ:=(b:ℝ)/n
 let θ:ℝ:=((n-b:ℕ):ℝ)/U.card
 have hq:0<=q:=by dsimp [q];positivity
 have Hq:q<=1:=(div_le_one (Nat.cast_pos.mpr Hn)).mpr (Nat.cast_le.mpr hb)
 have hρ:0<=ρ:=by dsimp [ρ];positivity
 have Ht:0<=θ:=by dsimp [θ];positivity
 have Hr:θ<=ρ:=div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
 have hT1:=Hr.trans (sy _ _ hn)
 have hSC:θ=(1-q)*ρ:=by
   dsimp [θ,q,ρ]
   rw [Nat.cast_sub hb]
   field_simp [Nat.cast_ne_zero.mpr Hn.ne',Nat.cast_ne_zero.mpr (Hn.trans_le hn).ne']
 let μ:=uM (eS U n) Y
 have DF:(1 - d*q)*μ<=bm U θ Y:=by
   by_cases HN:0<=1 - d*q
   · refine (mul_le_mul_of_nonneg_left (eB U n hn I support weight HB hw) HN).trans ?_
     simp only [Y,bS U _ I support weight HB,Finset.mul_sum]
     apply Finset.sum_le_sum
     intro i hi
     have hDE:((support i).card:ℝ)<=d:=Nat.cast_le.mpr (hd i hi)
     have hpow:=one_add_mul_le_pow (a:=-q) (by linarith:-2<=-q) (support i).card
     have hco:1 - d*q<=(1-q)^(support i).card:=by
       simp only [← sub_eq_add_neg] at hpow
       linarith [mul_le_mul_of_nonneg_right hDE hq]
     rw [hSC,mul_pow]
     change _<=weight i*(_*ρ^_)
     calc
       _=weight i*((1 - d*q)*ρ^(support i).card):=by ring
       _<=_:=mul_le_mul_of_nonneg_left
         (mul_le_mul_of_nonneg_right hco (pow_nonneg hρ _)) (hw i hi)
   · have hY (B):0<=Y B:=by
       apply Finset.sum_nonneg
       intro i hi
       split_ifs<;>simp_all
     exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge HN)
       (Un _ _ fun B _=>hY B)).trans
       (br U Ht hT1 fun B _=>hY B)
 let bd:=fun B=>Y B<=bm U θ Y - t
 have Hde:=DE.UE U n b bd hb hn
   (fun _ _ hCB hba=>(DS.mo I support weight hw hCB).trans hba)
 have condition:=eSp U (n-b) ((Nat.sub_le _ _).trans hn) bd
 have tail:=wt U Ht hT1 I support weight HB hw D t hD ht
   ((wd I support weight hw Ht Hr).trans Hv)
 rw [mul_assoc]
 refine (le_trans (um _ _ _ ?_) Hde).trans (mul_le_mul_of_nonneg_left
   (condition.trans (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
 rintro B _ ⟨E,hEB,hc,h⟩
 refine ⟨E,hEB,hc,?_⟩
 change Y (B \ E)<=bm U θ Y - t
 change Y (B \ E)<μ - ((d*(b:ℝ)/n)*μ+t) at h
 rw [mul_div_assoc] at h
 change Y (B \ E)<μ - (d*q*μ+t) at h
 linarith
theorem srf {κ:Type v}
  (sample:Finset (Finset α))(blocks:Finset κ)(b:ℕ)
  (Y:κ->Finset α->ℝ)(target:κ->ℝ):
  uP sample (fun B=>∃ E⊆B,E.card<=b/\
    (∑i∈blocks,Y i (B \ E))<∑i∈blocks,target i)<=
   ∑i∈blocks,uP sample
    (fun B=>∃ E⊆B,E.card<=b/\Y i (B \ E)<target i):=by
 refine le_trans ?_ (US sample blocks
  (fun i B=>∃ E⊆B,E.card<=b/\Y i (B \ E)<target i))
 apply um
 intro B _ hB
 obtain ⟨E,hEB,Hr,hsum⟩:=hB
 obtain ⟨i,hi,Hv⟩:=Finset.exists_lt_of_sum_lt hsum
 exact ⟨i,hi,E,hEB,Hr,Hv⟩
end Pv
section NR
theorem DL (μ M a:ℝ)(r:ℕ)
  (Hu:0<=μ)(hM:μ<=M)(ha:0<a):
  (μ/(μ+a))^r<=Real.exp (-(r:ℝ)*a/(M+a)):=by
 have Hn:=add_pos_of_nonneg_of_pos Hu ha
 have Hr:μ/(μ+a)=1-a/(μ+a):=by field_simp;ring
 have HB:μ/(μ+a)<=Real.exp (-(a/(M+a))):=by
  rw [Hr]
  exact (sub_le_sub_left (div_le_div_of_nonneg_left ha.le Hn (by linarith:μ+a<=M+a)) 1).trans
   (Real.one_sub_le_exp_neg _)
 refine (pow_le_pow_left₀ (div_nonneg Hu Hn.le) HB r).trans_eq ?_
 rw [←Real.exp_nat_mul]
 congr 1
 ring
end NR
end WC
end GS
end
section
namespace GS
namespace SM
open scoped BigOperators Pointwise
open DP cm
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
def Fs (d:Finset G × Finset G × Finset G × Finset G)(x:G):Finset G:=
 d.2.2.2.filter (fun t=>x-t∈ss d)
noncomputable def lT (d:Finset G × Finset G × Finset G × Finset G):Finset G:=by
 classical
 exact Finset.univ.filter (fun x=>∃ t∈Fs d x,t+t-x∈d.1)
noncomputable def wT (d:Finset G × Finset G × Finset G × Finset G):Finset G:=by
 classical
 exact Finset.univ.filter (fun x=>
  ∃ t∈Fs d x,∃ q∈Fs d x,∃ r∈Fs d x,
   t≠q/\t≠r/\q≠r/\t+q-x∈d.1/\t+r-x∈d.1)
noncomputable def bT(d:Finset G × Finset G × Finset G × Finset G):Finset G:=
 lT d∪wT d
noncomputable def eT (d:Finset G × Finset G × Finset G × Finset G):Finset G:=by
 classical
 exact Finset.univ.filter (fun x=>∃ t∈Fs d x,∃ q∈d.2.2.2,
  q - (x-t)∈d.1/\x-q∉ss d)
theorem crI (d:Finset G × Finset G × Finset G × Finset G)
   (x:G)(B:Finset G)(Hu:B⊆sU d):
   (rI d x∩B).card=rC B d.2.2.2 x:=by
 classical
 unfold rC
 apply Finset.card_bij (fun u _=>x-u)
 · intro u hu
   rcases Finset.mem_inter.mp hu with ⟨Hr,HU⟩
   rcases Finset.mem_image.mp (Finset.mem_inter.mp Hr).1 with ⟨t,ht,rfl⟩
   simpa using (Finset.mem_filter.mpr ⟨ht,HU⟩:
     t∈d.2.2.2.filter (fun s=>x-s∈B))
 · intro u hu v hv Hv
   exact sub_right_inj.mp Hv
 · intro t ht
   rcases Finset.mem_filter.mp ht with ⟨Ht,Hx⟩
   refine ⟨x-t,Finset.mem_inter.mpr ⟨?_,Hx⟩,by simp⟩
   exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨t,Ht,rfl⟩,Hu Hx⟩
theorem SJ
  (d:Finset G × Finset G × Finset G × Finset G)
  (B:Finset G)(Hu:B⊆sU d):
  Disjoint (ss d) B:=by
 apply Finset.disjoint_of_subset_left Finset.sdiff_subset
 exact Finset.disjoint_of_subset_right Hu
  (pU Finset.univ d.2.2.1 (sF d))
theorem RU
  (d:Finset G × Finset G × Finset G × Finset G)
  (B:Finset G)(Hu:B⊆sU d)(x:G):
  rC (ss d∪B) d.2.2.2 x=
   sC d x+(rI d x∩B).card:=by
 rw [crI d x B Hu]
 unfold sC
 rw [RG.rp (ss d∪B),
  RG.rp (ss d),
  RG.rp B]
 unfold rC
 rw [Finset.filter_union,Finset.card_union_of_disjoint]
 exact Finset.disjoint_filter_filter (SJ d B Hu)
def Ns (Q:Finset G)(c L:ℕ):Finset (Finset G):=
 Q.powerset.filter (fun J=>1<=J.card/\c+J.card<=L)
theorem Ad {G:Type u}[DecidableEq G](Q:Finset G)
   (c L:ℕ)(w:ℕ->ℝ):
   (if c<=L then w 0 else 0)+(∑J∈Ns Q c L,w J.card)=
     if c<=L then∑j∈Finset.range (L-c+1),w j*(Q.card.choose j:ℝ) else 0:=by
 classical
 by_cases hc:c<=L
 · let F:=Q.powerset.filter fun J=>c+J.card<=L
   have Ht:(∅:Finset G)∈F:=by simp [F,hc]
   have Hr:Ns Q c L=F.erase ∅:=by
     ext J
     simp only [F,Ns,Finset.mem_filter,Finset.mem_erase,Finset.one_le_card,
       Finset.nonempty_iff_ne_empty]
     tauto
   simp only [if_pos hc,Hr]
   rw [show w 0+∑J∈F.erase ∅,w J.card=∑J∈F,w J.card by
     simpa using Finset.add_sum_erase F (fun J=>w J.card) Ht]
   have rK:∀ J∈F,J.card∈Finset.range (L-c+1):=fun J h=>
     Finset.mem_range.mpr (by have:=(Finset.mem_filter.mp h).2;omega)
   rw [←Finset.sum_fiberwise_of_maps_to rK]
   apply Finset.sum_congr rfl
   intro j hj
   have hbound:c+j<=L:=by have:=Finset.mem_range.mp hj;omega
   have fiber:F.filter (fun J=>J.card=j)=Q.powersetCard j:=by
     ext J
     simp only [F,Finset.mem_filter,Finset.mem_powersetCard,Finset.mem_powerset]
     grind
   rw [fiber,Finset.sum_powersetCard]
   simp [nsmul_eq_mul,mul_comm]
 · have Ht:Ns Q c L=∅:=Finset.eq_empty_of_forall_notMem fun J h=>by
     have:=(Finset.mem_filter.mp h).2.2
     omega
   simp [hc,Ht]
def nL (d:Finset G × Finset G × Finset G × Finset G)(L:ℕ):
  Finset (G × Finset G):=
 ((Finset.univ:Finset G).product (sU d).powerset).filter (fun i=>
  i.2⊆rI d i.1/\1<=i.2.card/\sC d i.1+i.2.card<=L)
theorem mn(d:Finset G × Finset G × Finset G × Finset G)
  (L:ℕ)(i:G × Finset G):
  i∈nL d L↔i.2⊆sU d/\
   i.2⊆rI d i.1/\1<=i.2.card/\sC d i.1+i.2.card<=L:=by
 simp[nL]
theorem LS(d:Finset G × Finset G × Finset G × Finset G)
 (L:ℕ)(i:G × Finset G)(hi:i∈nL d L):
 i.2⊆sU d:=((mn d L i).mp hi).1
theorem lr(d:Finset G × Finset G × Finset G × Finset G)
  (L:ℕ)(i:G × Finset G)(hi:i∈nL d L):i.2.card<=L:=by
 have hc:=((mn d L i).mp hi).2.2.2
 omega
theorem cSE
   (d:Finset G × Finset G × Finset G × Finset G)(L:ℕ)
   (w:G × Finset G->ℝ)(B:Finset G):
   cS (nL d L) Prod.snd w B=
     ∑x:G,∑J∈Ns (rI d x∩B)
       (sC d x) L,w (x,J):=by
 classical
 unfold cS nL
 rw [Finset.sum_filter]
 refine (Finset.sum_product (Finset.univ:Finset G)
   (sU d).powerset _).trans ?_
 apply Finset.sum_congr rfl
 intro x hx
 let F:=(sU d).powerset.filter (fun J=>
   (J⊆rI d x/\1<=J.card/\sC d x+J.card<=L)/\J⊆B)
 have hF:F=Ns (rI d x∩B)
     (sC d x) L:=by
   ext J
   simp only [F,Ns,Finset.mem_filter,Finset.mem_powerset,
     Finset.subset_inter_iff]
   constructor
   · rintro ⟨JU,⟨Jr,hpo,hbound⟩,Hj⟩
     exact ⟨⟨Jr,Hj⟩,hpo,hbound⟩
   · rintro ⟨⟨Jr,Hj⟩,hpo,hbound⟩
     exact ⟨Jr.trans (Rf d x),⟨Jr,hpo,hbound⟩,Hj⟩
 rw [←hF]
 simp only [F,Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro J hJ
 by_cases Hr:J⊆rI d x/\1<=J.card/\sC d x+J.card<=L
 · by_cases Hj:J⊆B
   · simp only [Hr,true_and,if_true,if_pos Hj]
   · simp only [Hr,true_and,if_true,if_neg Hj]
 · simp only [Hr,false_and,if_false]
noncomputable def sw (a:ℕ->ℝ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)
  (i:G × Finset G):ℝ:=by
 classical
 let w:=PS.Sc a θ (sC d i.1) i.2.card
 exact if i.1∈Y∪bT d then 0
  else if i.1∈eT d then min w 0 else w
noncomputable def pW (a:ℕ->ℝ)(θ:ℝ)
 (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)
 (i:G × Finset G):ℝ:=max (sw a θ d Y i) 0
noncomputable def nW (a:ℕ->ℝ)(θ:ℝ)
 (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)
 (i:G × Finset G):ℝ:=max (-sw a θ d Y i) 0
theorem Pn(a:ℕ->ℝ)(θ:ℝ)
 (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)(i:G × Finset G):
 0<=pW a θ d Y i:=le_max_right _ _
theorem nn(a:ℕ->ℝ)(θ:ℝ)
 (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)(i:G × Finset G):
 0<=nW a θ d Y i:=le_max_right _ _
theorem sWs (a:ℕ->ℝ)(θ:ℝ)
   (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)(i:G × Finset G):
   pW a θ d Y i-nW a θ d Y i=sw a θ d Y i:=by
 unfold pW nW
 by_cases h:0<=sw a θ d Y i
 · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
 · have hn:sw a θ d Y i<=0:=le_of_lt (lt_of_not_ge h)
   rw [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn)]
   simp
noncomputable def cA (a:ℕ->ℝ)(L:ℕ)(θ bound:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)(x:G):ℝ:=by
 classical
 let c:=sC d x
 exact if x∈Y∪bT d then -bound
  else if c<=L then
   if x∈eT d then min (PS.Sc a θ c 0) 0
   else PS.Sc a θ c 0
  else 0
noncomputable def CS(a:ℕ->ℝ)(L:ℕ)(θ bound:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G):ℝ:=
 ∑x:G,cA a L θ bound d Y x
noncomputable def pP (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G):ℝ:=
 cS (nL d L) Prod.snd (pW a θ d Y) B
noncomputable def Np (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G):ℝ:=
 cS (nL d L) Prod.snd (nW a θ d Y) B
noncomputable def mP(a:ℕ->ℝ)(L:ℕ)(θ bound:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G):ℝ:=
 CS a L θ bound d Y+pP a L θ d Y B-Np a L θ d Y B
noncomputable def Fu (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(B:Finset G):ℝ:=
 PS.fS a L θ (ss d∪B) d.2.2.2
theorem AF (a:ℕ->ℝ)(k L:ℕ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(A E:Finset G)
  (hA:SR k d A)(he0:d.2.1⊆d.2.2.1)
  (hE:E⊆A \ d.2.2.1):
  PS.fS a L θ ((A \ d.2.1) \ E) d.2.2.2=
   Fu a L θ d ((A \ d.2.2.1) \ E):=by
 exact congrArg (fun C:Finset G=>PS.fS a L θ C d.2.2.2)
  (sCS k d A E hA he0 hE)
theorem my (a:ℕ->ℝ)(L:ℕ)(θ bound:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G):
  mP a L θ bound d Y B=CS a L θ bound d Y+
   cS (nL d L) Prod.snd (sw a θ d Y) B:=by
 classical
 have hsum:pP a L θ d Y B-Np a L θ d Y B=
   cS (nL d L) Prod.snd (sw a θ d Y) B:=by
  unfold pP Np cS
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases HB:i.2⊆B
  · simp only [if_pos HB,sWs]
  · simp only [if_neg HB,sub_self]
 unfold mP
 linarith
theorem MY (a:ℕ->ℝ) (k L:ℕ) (θ bound:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G) (Y:Finset G)
  (Hr:(sP k d).Nonempty):
  uM (sP k d) (mP a L θ bound d Y)=
   CS a L θ bound d Y+
    uM (sP k d) (pP a L θ d Y) -
     uM (sP k d) (Np a L θ d Y):=by
 have Hn:uM (sP k d) (mP a L θ bound d Y)=
   uM (sP k d) (fun _=>CS a L θ bound d Y)+
    uM (sP k d) (pP a L θ d Y) -
     uM (sP k d) (Np a L θ d Y):=by
  simp only [mP,uM,Finset.sum_sub_distrib,
   Finset.sum_add_distrib,add_div,sub_div]
 rw [Hn,uC (sP k d) Hr]
theorem Nn(a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G):
  0<=Np a L θ d Y B:=by
 unfold Np cS
 apply Finset.sum_nonneg
 intro i hi
 split_ifs
 · exact nn _ _ _ _ _
 · exact le_rfl
theorem MK (a:ℕ->ℝ)(L:ℕ)(θ bound:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G):
  mP a L θ bound d Y B=
   ∑x:G,(cA a L θ bound d Y x+
    ∑J∈Ns (rI d x∩B)
     (sC d x) L,sw a θ d Y (x,J)):=by
 rw [my,cSE]
 exact (Finset.sum_add_distrib).symm
theorem sK (a:ℕ->ℝ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)
  (x:G)(J:Finset G)(hx:x∉Y∪bT d):
  sw a θ d Y (x,J)<=
   PS.Sc a θ (sC d x) J.card:=by
 classical
 unfold sw
 simp only [hx,if_false]
 split_ifs
 · exact min_le_left _ _
 · exact le_rfl
theorem SH (a:ℕ->ℝ)(L:ℕ)
  (θ bound:ℝ)(d:Finset G × Finset G × Finset G × Finset G)
  (Y:Finset G)(x:G)(hx:x∉Y∪bT d):
  cA a L θ bound d Y x<=
   if sC d x<=L then
    PS.Sc a θ (sC d x) 0 else 0:=by
 classical
 unfold cA
 simp only [hx,if_false]
 split_ifs
 · exact min_le_left _ _
 · exact le_rfl
 · exact le_rfl
theorem mY (a:ℕ->ℝ)(L:ℕ)(θ bound:ℝ)
   (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G)
   (Hu:B⊆sU d)
   (hbound:PS.iB a L θ<=bound)
   (Hr:∀ c n:ℕ,PS.sI a L θ c n<=
     PS.Cn a L θ (c+n)):
   mP a L θ bound d Y B<=Fu a L θ d B:=by
 classical
 rw [MK]
 unfold Fu PS.fS
 apply Finset.sum_le_sum
 intro x hx
 by_cases Hk:x∈Y∪bT d
 · have Hw:=(abs_le.mp (PS.aL a L θ
       (rC (ss d∪B) d.2.2.2 x))).1
   simpa [cA,sw,Hk] using
     (neg_le_neg hbound).trans Hw
 · calc
     cA a L θ bound d Y x+
         (∑J∈Ns (rI d x∩B)
           (sC d x) L,sw a θ d Y (x,J))
         <=(if sC d x<=L then
             PS.Sc a θ (sC d x) 0 else 0)+
           (∑J∈Ns (rI d x∩B)
             (sC d x) L,
             PS.Sc a θ (sC d x) J.card):=by
       apply add_le_add
       · exact SH a L θ bound d Y x Hk
       · exact Finset.sum_le_sum (fun J _=>
           sK a θ d Y x J Hk)
     _=PS.sI a L θ (sC d x)
         (rI d x∩B).card:=by
       exact Ad (rI d x∩B)
         (sC d x) L (PS.Sc a θ (sC d x))
     _<=PS.Cn a L θ
         (sC d x+(rI d x∩B).card):=Hr _ _
     _=_:=by rw [RU d B Hu x]
def pL (d:Finset G × Finset G × Finset G × Finset G)(L c j:ℕ):
  Finset (G × Finset G):=
 (nL d L).filter (fun i=>sC d i.1=c/\i.2.card=j)
def pB (L:ℕ):Finset (ℕ × ℕ):=
 ((Finset.range (L+1)).product (Finset.range (L+1))).filter
  (fun b=>1<=b.2/\b.1+b.2<=L)
theorem mb (L:ℕ)(b:ℕ × ℕ):
  b∈pB L↔b.1∈Finset.range (L+1)/\
   b.2∈Finset.range (L+1)/\1<=b.2/\b.1+b.2<=L:=by
 simp [pB,and_assoc]
theorem pl (L:ℕ):(pB L).card<=(L+1)^2:=by
 calc
  _<=((Finset.range (L+1)).product (Finset.range (L+1))).card:=
   Finset.card_filter_le _ _
  _=_:=by simp [pow_two]
noncomputable def Pb (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y:Finset G)
  (b:ℕ × ℕ)(B:Finset G):ℝ:=
 cS (pL d L b.1 b.2) Prod.snd (pW a θ d Y) B
theorem pV (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G)(Y B:Finset G):
  pP a L θ d Y B=
   ∑b∈pB L,Pb a L θ d Y b B:=by
 classical
 let f:G × Finset G->ℕ × ℕ:=fun i=>(sC d i.1,i.2.card)
 have hma:∀ i∈nL d L,f i∈pB L:=by
  intro i hi
  obtain ⟨hU,Hr,hpo,hbound⟩:=(mn d L i).mp hi
  apply (mb L (f i)).mpr
  dsimp [f]
  exact ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega),hpo,hbound⟩
 have hf (b:ℕ × ℕ):
   (nL d L).filter (fun i=>f i=b)=
    pL d L b.1 b.2:=by
  ext i
  simp [f,pL,Prod.ext_iff]
 unfold pP Pb cS
 rw [←Finset.sum_fiberwise_of_maps_to hma]
 apply Finset.sum_congr rfl
 intro b hb
 rw [hf]
theorem pq (a:ℕ->ℝ) (k L:ℕ) (θ:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G) (Y:Finset G):
  uM (sP k d) (pP a L θ d Y)=
   ∑ b∈pB L,
    uM (sP k d) (Pb a L θ d Y b):=by
 change uM (sP k d) (fun B=>pP a L θ d Y B)=_
 simp_rw [pV]
 exact Us _ _ _
noncomputable def Ps (k L b:ℕ)(oB t:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G):ℝ:=
 ((pB L).card:ℝ)*
  (((k-d.2.2.1.card).choose b:ℝ)*
   (((sU d).card+1:ℕ):ℝ)*
   Real.exp (-(t^2)/(2*oB)))
def oG (a:ℕ->ℝ) (k L:ℕ) (θ mB oB:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G) (Y:Finset G):Prop:=
 uM (sP k d) (pP a L θ d Y)<=mB/\
 uM (sP k d) (Np a L θ d Y)<=mB/\
 ∀ c∈Finset.range (L+1),∀ j∈Finset.range (L+1),1<=j->c+j<=L->
  WC.wO (pL d L c j) Prod.snd
   (pW a θ d Y)
   (((k - d.2.2.1.card:ℕ):ℝ)/((sU d).card:ℝ))
   <=oB
theorem py (a:ℕ->ℝ) (k L b:ℕ)
  (θ mB oB t eeP:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G) (Y:Finset G)
  (HN:0<k - d.2.2.1.card) (hb:b<=k - d.2.2.1.card)
  (hn:k - d.2.2.1.card<=(sU d).card)
  (hD:0<oB) (ht:0<t)
  (Hr:oG a k L θ mB oB d Y)
  (Hn:((L:ℝ)*(b:ℝ)/((k - d.2.2.1.card:ℕ):ℝ))*mB+
   ((pB L).card:ℝ)*t<=eeP):
  uP (sP k d) (fun B=>∃ E⊆B,E.card<=b/\
   pP a L θ d Y (B \ E)<
    uM (sP k d) (pP a L θ d Y) - eeP)<=
   Ps k L b oB t d:=by
 classical
 let q:ℝ:=(L:ℝ)*(b:ℝ)/((k - d.2.2.1.card:ℕ):ℝ)
 let μ:(ℕ × ℕ)->ℝ:=fun i=>
  uM (sP k d) (Pb a L θ d Y i)
 let target:(ℕ × ℕ)->ℝ:=fun i=>μ i - (q*μ i+t)
 let ε:ℝ:=((k - d.2.2.1.card).choose b:ℝ)*
  (((sU d).card+1:ℕ):ℝ)*Real.exp (-(t^2)/(2*oB))
 have hq:0<=q:=by dsimp [q];positivity
 have Hu:(∑ i∈pB L,μ i)=
   uM (sP k d) (pP a L θ d Y):=
  (pq a k L θ d Y).symm
 have HT:(∑ i∈pB L,target i)=
   uM (sP k d) (pP a L θ d Y) -
    (q*uM (sP k d) (pP a L θ d Y)+
     ((pB L).card:ℝ)*t):=by
  simp only [target,Finset.sum_sub_distrib,Finset.sum_add_distrib,
   ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Hu]
 have Ht:q*uM (sP k d) (pP a L θ d Y)+
   ((pB L).card:ℝ)*t<=eeP:=
  (add_le_add (mul_le_mul_of_nonneg_left Hr.1 hq) le_rfl).trans Hn
 have Hk:∀ i∈pB L,
   uP (sP k d) (fun B=>∃ E⊆B,E.card<=b/\
    Pb a L θ d Y i (B \ E)<target i)<=ε:=by
  intro i hi
  obtain ⟨hc,hj,HJ,Hj⟩:=(mb L i).mp hi
  exact WC.Ew (sU d)
   (k - d.2.2.1.card) b HN hb hn
   (pL d L i.1 i.2) Prod.snd (pW a θ d Y)
   (fun z hz=>LS d L z (Finset.mem_filter.mp hz).1)
   (fun z _=>Pn a θ d Y z) L
   (fun z hz=>lr d L z (Finset.mem_filter.mp hz).1)
   oB t hD ht (Hr.2.2 i.1 hc i.2 hj HJ Hj)
 calc
  _<=uP (sP k d) (fun B=>∃ E⊆B,E.card<=b/\
    (∑ i∈pB L,Pb a L θ d Y i (B \ E))<
     ∑ i∈pB L,target i):=by
   apply um
   intro B hB HB
   obtain ⟨E,hEB,HR,HB⟩:=HB
   refine ⟨E,hEB,HR,?_⟩
   rw [← pV,HT]
   exact HB.trans_le (sub_le_sub_left Ht _)
  _<=∑ i∈pB L,uP (sP k d)
    (fun B=>∃ E⊆B,E.card<=b/\
     Pb a L θ d Y i (B \ E)<target i):=
   WC.srf _ _ _ _ _
  _<=∑ _i∈pB L,ε:=Finset.sum_le_sum Hk
  _=_:=by simp [Ps,ε]
theorem sY (a:ℕ->ℝ) (k L b r:ℕ)
   (θ bound mB oB t eeP Eg:ℝ)
   (d:Finset G × Finset G × Finset G × Finset G) (Y:Finset G)
   (hNP:0<k - d.2.2.1.card) (hb:b<=k - d.2.2.1.card)
   (hn:k - d.2.2.1.card<=(sU d).card)
   (HB:L*r<=b) (hD:0<oB) (ht:0<t) (Hn:0<Eg)
   (Hr:oG a k L θ mB oB d Y)
   (HR:((L:ℝ)*(b:ℝ)/((k - d.2.2.1.card:ℕ):ℝ))*mB+
     ((pB L).card:ℝ)*t<=eeP):
   uP (sP k d) (fun B=>¬ ∃ E⊆B,E.card<=b/\
     uM (sP k d) (mP a L θ bound d Y) -
       (eeP+Eg)<=mP a L θ bound d Y (B \ E))<=
     Ps k L b oB t d+
       Real.exp (-(r:ℝ)*Eg/(mB+Eg)):=by
 classical
 let pos:=pP a L θ d Y
 let neg:=Np a L θ d Y
 let pRI:=sP k d
 let μ:=uM pRI neg
 have Hu:0<=μ:=Un _ _ (fun B _=>Nn a L θ d Y B)
 have hpo:=py a k L b θ mB oB t
   eeP d Y hNP hb hn hD ht Hr HR
 have hNE:=DS.wb (sU d) _ hn
   (nL d L) Prod.snd (nW a θ d Y)
   (LS d L) (fun i _=>nn a θ d Y i)
   L (lr d L) r (μ+Eg) (add_pos_of_nonneg_of_pos Hu Hn)
 let positive:=fun B=>∃ E⊆B,E.card<=b/\pos (B \ E)<uM pRI pos - eeP
 let negative:=fun B=>∀ E⊆B,E.card<=L*r->μ+Eg<neg (B \ E)
 refine (le_trans (um _ _ (fun B=>positive B\/negative B) ?_)
   (uL _ _ _)).trans (add_le_add hpo (hNE.trans ?_))
 · intro B _ hfa
   apply or_iff_not_imp_left.mpr
   intro Hk E hE hc
   have hc':=hc.trans HB
   have hp:uM pRI pos - eeP<=pos (B \ E):=
     le_of_not_gt fun h=>Hk ⟨E,hE,hc',h⟩
   by_contra! HN
   apply hfa ⟨E,hE,hc',?_⟩
   rw [MY _ _ _ _ _ _ _ (en.mpr hn)]
   change _<=_+pos (B \ E) - neg (B \ E)
   change neg (B \ E)<=μ+Eg at HN
   change _+uM pRI pos - μ - _<=_
   linarith
 · exact WC.DL μ mB Eg r Hu Hr.2.1 Hn
def pA(k:ℕ)(d:Finset G × Finset G × Finset G × Finset G):Prop:=
 d.2.1⊆d.2.2.1/\ss d⊆sF d/\
  d.2.2.1.card<=k/\k-d.2.2.1.card<=(sU d).card
def pn (a:ℕ->ℝ) (k L:ℕ) (θ bound mmF mB oB:ℝ)
  (d:Finset G × Finset G × Finset G × Finset G) (Y:Finset G):Prop:=
 pPT (sP k) (mP a L θ bound)
  (fun d Y=>pA k d/\oG a k L θ mB oB d Y)
  mmF d Y
end SM
end GS
end
section
namespace GS
namespace Ct
open scoped BigOperators Pointwise
open DP cm SM
universe u
noncomputable def uB (p k L b:ℕ)(oB t:ℝ):ℝ:=
 (((L+1)^2:ℕ):ℝ)*
  ((k.choose b:ℝ)*((p+1:ℕ):ℝ)*Real.exp (-(t^2)/(2*oB)))
theorem UN(p k L b:ℕ)(oB t:ℝ):
  0<=uB p k L b oB t:=by
 unfold uB
 positivity
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
theorem PV (k L b:ℕ) (oB t:ℝ)
   (d:Finset G × Finset G × Finset G × Finset G):
   Ps k L b oB t d<=
     uB (Fintype.card G) k L b oB t:=by
 unfold Ps uB
 refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
 · exact_mod_cast pl L
 · apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
   refine mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
   · exact_mod_cast Nat.choose_le_choose b (Nat.sub_le k d.2.2.1.card)
   · exact_mod_cast Nat.succ_le_succ (Finset.card_le_univ (sU d))
theorem Om
   (a : ℕ -> ℝ) (k L al b r : ℕ)
   (θ bound mmF mB oB t eeP Eg upper : ℝ)
   (Dt : Finset (Finset G × Finset G × Finset G × Finset G))
   (good bd : Finset G -> Prop)
   (hbound : PS.iB a L θ <= bound)
   (hSC : ∀ c n : ℕ, PS.sI a L θ c n <=
     PS.Cn a L θ (c + n))
   (HB : L * r <= b) (hD : 0 < oB) (ht : 0 < t) (HR : 0 < Eg)
   (hga : upper < mmF - (eeP + Eg))
   (Ht : ∀ d ∈ Dt,
     El (bn Finset.univ al)
       (pn a k L θ bound mmF mB oB) d ->
     0 < k - d.2.2.1.card /\ b <= k - d.2.2.1.card /\
       ((L : ℝ) * (b : ℝ) / ((k - d.2.2.1.card : ℕ) : ℝ)) * mB +
         ((pB L).card : ℝ) * t <= eeP)
   (Hx : ∀ A ∈ eS Finset.univ k, good A -> bd A ->
     ∃ d ∈ Dt, ∃ X : Finset G,
       SR k d A /\ X.card <= al /\
         pn a k L θ bound mmF mB oB d X /\
         ∀ E ⊆ A \ d.2.2.1, E.card <= b ->
           PS.fS a L θ ((A \ d.2.1) \ E) d.2.2.2 <= upper) :
   uP (eS Finset.univ k) bd <=
     uP (eS Finset.univ k) (fun A => ¬ good A) +
       (Dt.card : ℝ) *
         (uB (Fintype.card G) k L b oB t +
           Real.exp (-(r : ℝ) * Eg / (mB + Eg))) := by
 classical
 let mAS := bn (Finset.univ : Finset G) al
 let pas := pn (G := G) a k L θ bound mmF mB oB
 let mask := canonical mAS pas
 let W := fun d => mP a L θ bound d (mask d)
 let fai := fun d (B : Finset G) => ¬ ∃ E ⊆ B, E.card <= b /\
   uM (sP k d) (W d) - (eeP + Eg) <= W d (B \ E)
 let jN := fun d A => El mAS pas d /\ SR k d A /\ fai d (A \ d.2.2.1)
 apply DU.Pg _ Dt good bd jN
 · intro A hA hg hb
   obtain ⟨d, hd, X, hc, hX, Hpa, hu⟩ := Hx A hA hg hb
   have he : El mAS pas d := ⟨X, (MB _ _ _).mpr
     ⟨Finset.subset_univ _, hX⟩, Hpa⟩
   refine ⟨d, hd, he, hc, ?_⟩
   rintro ⟨E, hE, hsi, hlo⟩
   have Hn := (CA _ _ _ he).2
   have hfr := (Ms.mp (Re k d A hc)).1
   have HN := mY a L θ bound d (mask d) ((A \ d.2.2.1) \ E)
     (Finset.sdiff_subset.trans hfr) hbound hSC
   have Hr := hu E hE hsi
   rw [AF a k L θ d A E hc Hpa.2.1.1 hE] at Hr
   exact hga.not_ge ((sub_le_sub_right Hn.1 _).trans (hlo.trans (HN.trans Hr)))
 · intro d hd
   by_cases he : El mAS pas d
   · have hp := (CA _ _ _ he).2
     obtain ⟨hNP, hb, hm⟩ := Ht d hd he
     have hj := sJ k d hp.2.1.2.2.1 (fai d)
     have HT := SM.sY a k L b r
       θ bound mB oB t eeP Eg d (mask d) hNP hb hp.2.1.2.2.2
       HB hD ht HR hp.2.2 hm
     exact (um _ _ _ (fun A _ h => h.2 : ∀ A ∈ eS Finset.univ k, jN d A -> _)).trans
       (hj.trans (HT.trans (add_le_add (PV k L b oB t d) le_rfl)))
   · have hzero := uc (eS Finset.univ k) (jN d) (fun _ => False)
       fun _ _ => iff_false_intro fun h => he h.1
     rw [hzero, uF]
     exact add_nonneg (UN ..) (Real.exp_nonneg _)
end Ct
end GS
end
section
namespace GS
namespace So
open scoped BigOperators Pointwise
open Filter Topology
open DP DC
open cm SM Ct CM
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
def Cg (A:Finset G)(J H:ℕ):Prop:=
 NB A J/\UC A 6 (30*H) H
theorem aA (k:ℕ)(A EE0 S D:Finset G)
   (hA:A.card=k)(he0:EE0⊆A):
   pA k (D,EE0,pI A EE0 S D,S):=by
 let d:=(D,EE0,pI A EE0 S D,S)
 have Hn:SR k d A:=
   IN k A EE0 S D hA he0
 have Hr:(sP k d).Nonempty:=
   ⟨A \ d.2.2.1,Re k d A Hn⟩
 refine ⟨Finset.subset_union_left,?_,?_,en.mp Hr⟩
 · rw [Si]
   exact Finset.inter_subset_right
 · calc
     (pI A EE0 S D).card<=A.card:=
       Finset.card_le_card (PS.pIs he0)
     _=k:=hA
theorem aT (A EE0 S D:Finset G) (H s:ℕ)
  (hD:D.card<=H) (he0:EE0.card<=30*H)
  (hca:∀ x:G,rC (A \ EE0) D x<=5)
  (hS:S.card<=s):
  (D,EE0,pI A EE0 S D,S)∈
   pF Finset.univ H s:=by
 exact mpD Finset.univ D EE0
  (pI A EE0 S D) S H s
  (Finset.subset_univ _) (Finset.subset_univ _) (Finset.subset_univ _) (Finset.subset_univ _)
  hD he0 (PS.Ci A EE0 S D 5 (fun x _=>hca x)) hS
end So
end GS
end
section
namespace GS
namespace So
open scoped BigOperators Pointwise
open Filter Topology
open DP DC
open cm SM Ct CM
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
theorem nI(A:Finset G)(c:ℕ)(M:ℝ)(e:ℕ)(γ:ℝ):
  ¬ Integration.SO A c M e γ↔
   ∃ T:Finset G,T.card<=c/\∃ X:Finset G,X.card<=e/\
    (∀ x:G,x∉X->(rC A T x:ℝ)<=M)/\
    ((Hs A T).card:ℝ)<γ*(Fintype.card G:ℝ):=by
 classical
 simp only[Integration.SO,not_forall,not_le,exists_prop]
end So
end GS
end
end No
end
section
namespace gs
open Filter Topology gp
noncomputable section
def theta(L k:ℕ):ℝ:=(k:ℝ)^(-es L)
def Ss(L k:ℕ):ℝ:=(k:ℝ)^(1-es L)
def cP(d L k:ℕ):ℕ:=⌊2*(d:ℝ)*Ss L k⌋₊
def cN(k:ℕ):ℕ:=⌊(k:ℝ)^(5/8:ℝ)⌋₊
def M(L k:ℕ):ℕ:=⌈2*(k:ℝ)^alpha L⌉₊
def Bd(L k:ℕ):ℕ:=⌊(k:ℝ)/(M L k:ℝ)^(2*L+2)⌋₊
def order(L k:ℕ):ℕ:=Bd L k/L
def blocks(L:ℕ):ℕ:=(L+1)^2
def mB(L:ℕ)(C:ℝ)(p k:ℕ):ℝ:=C*p*(M L k:ℝ)^(L+1)
def oB(L:ℕ)(C:ℝ)(k:ℕ):ℝ:=
 C*(k:ℝ)^3*(M L k:ℝ)^(2*L+1)
def err(β:ℝ)(p:ℕ):ℝ:=β*p/32
def bE(L:ℕ)(β:ℝ)(p:ℕ):ℝ:=β*p/(64*blocks L)
def pO (L:ℕ)(β Cδ:ℝ)(p k:ℕ):ℝ:=
 (blocks L:ℝ)*((k.choose (Bd L k):ℝ)*((p+1:ℕ):ℝ)*
  Real.exp (-(bE L β p)^2/(2*oB L Cδ k)))
def ng (L:ℕ)(β Cμ:ℝ)(p k:ℕ):ℝ:=
 Real.exp (-(order L k:ℝ)*err β p/(mB L Cμ p k+err β p))
def ct(d L p k:ℕ):ℝ:=(p:ℝ)^(122*cN k+12*cP d L k)
def pc(L:ℕ)(β Cδ:ℝ):ℝ:=
 (β^2/(8192*(blocks L:ℝ)^2*Cδ))/3^(2*L+1)
def nc(L:ℕ)(β Cμ:ℝ):ℝ:=
 ((β/32)/(4*L*(Cμ+β/32)))/3^(3*L+3)
theorem Se {k:ℕ}(hk:0<k)(L:ℕ):
  Ss L k=k*theta L k:=by
 rw [Ss,sub_eq_add_neg,Real.rpow_add (Nat.cast_pos.mpr hk),Real.rpow_one,theta]
theorem Nt {a:ℝ}(ha:0<a):
  Tendsto (fun k:ℕ=>(k:ℝ)^a) atTop atTop:=
 (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
theorem gT {L:ℕ}(hL:2<=L):PG (L:ℝ):=
 dG (by exact_mod_cast hL)
theorem Mb {L k:ℕ} (hL:2<=L) (hk:1<=k):
  (k:ℝ)^alpha L<=M L k/\(M L k:ℝ)<=3*(k:ℝ)^alpha L:=by
 have hx:=Real.one_le_rpow (show (1:ℝ)<=k by exact_mod_cast hk) (gT hL).aP.le
 have hlo:2*(k:ℝ)^alpha L<=M L k:=Nat.le_ceil _
 have hhi:=Nat.ceil_lt_add_one (show 0<=2*(k:ℝ)^alpha L by positivity)
 exact ⟨by linarith,by unfold M;linarith⟩
theorem Mo {L k:ℕ} (hL:2<=L) (hk:1<=k):(1:ℝ)<=M L k:=
 (Real.one_le_rpow (by exact_mod_cast hk) (gT hL).aP.le).trans (Mb hL hk).1
theorem TO {L:ℕ}(hL:2<=L):Tendsto (fun k=>(M L k:ℝ)) atTop atTop:=
 tendsto_atTop_mono' _ (by filter_upwards [eventually_ge_atTop 1] with k hk using (Mb hL hk).1)
  (Nt (gT hL).aP)
theorem qb {L k:ℕ} (hL:2<=L) (hk:1<=k) (q:ℕ):
   (k:ℝ)^(1 - (q:ℝ)*alpha L)/(3:ℝ)^q<=(k:ℝ)/(M L k:ℝ)^q/\
   (k:ℝ)/(M L k:ℝ)^q<=(k:ℝ)^(1 - (q:ℝ)*alpha L):=by
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 have hx:=Real.rpow_pos_of_pos Hk (alpha L)
 obtain ⟨hlo,hhi⟩:=Mb hL hk
 rw [Real.rpow_sub Hk,Real.rpow_one,mul_comm (q:ℝ) _,Real.rpow_mul Hk.le,
   Real.rpow_natCast,div_div]
 constructor
 · apply div_le_div_of_nonneg_left Hk.le (pow_pos (hx.trans_le hlo) q)
   simpa only [mul_pow,mul_comm] using pow_le_pow_left₀ (Nat.cast_nonneg _) hhi q
 · exact div_le_div_of_nonneg_left Hk.le (pow_pos hx q) (pow_le_pow_left₀ hx.le hlo q)
theorem bb {L k:ℕ}(hL:2<=L)(hk:1<=k):
  (Bd L k:ℝ)<=(k:ℝ)/(M L k:ℝ)^(2*L+2)/\
  (Bd L k:ℝ)<=(k:ℝ)^dP L:=by
 have hn:(Bd L k:ℝ)<=(k:ℝ)/(M L k:ℝ)^(2*L+2):=
  Nat.floor_le (by positivity)
 refine ⟨hn,hn.trans ?_⟩
 simpa only [dP,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
  (qb hL hk (2*L+2)).2
theorem Ee {L:ℕ}(hL:2<=L):∀ᶠ k:ℕ in atTop,
  (k:ℝ)/(4*(L:ℝ)*(M L k:ℝ)^(2*L+2))<=(order L k:ℝ):=by
 have g:=gT hL
 have hb:0<dP L:=by linarith [g.SS,g.ra]
 have Ht:=(Nt hb).atTop_div_const (by positivity:0<(3:ℝ)^(2*L+2))
 filter_upwards [Ht.eventually_ge_atTop (4*(L:ℝ)),eventually_ge_atTop 1] with k HB hk
 have hL0:(0:ℝ)<L:=by exact_mod_cast (show 0<L by omega)
 have h:=(qb hL hk (2*L+2)).1
 simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
 have Hr:4*(L:ℝ)<=(k:ℝ)/(M L k:ℝ)^(2*L+2):=HB.trans h
 have hf:(k:ℝ)/(M L k:ℝ)^(2*L+2)<(Bd L k:ℝ)+1:=
  Nat.lt_floor_add_one _
 have hdiv:(Bd L k:ℝ)/L<(order L k:ℝ)+1:=by
  simpa only [order,Nat.floor_div_eq_div,Nat.floor_natCast] using
   Nat.lt_floor_add_one ((Bd L k:ℝ)/(L:ℝ))
 rw [div_lt_iff₀ hL0] at hdiv
 rw [show (k:ℝ)/(4*(L:ℝ)*(M L k:ℝ)^(2*L+2))=
  ((k:ℝ)/(M L k:ℝ)^(2*L+2))/(4*L) by rw [div_div,mul_comm]]
 apply (div_le_iff₀ (by positivity)).mpr
 have hL1:(2:ℝ)<=L:=by exact_mod_cast hL
 nlinarith only [Hr,hf,hdiv,hL1]
theorem ccl (k:ℕ):(cN k:ℝ)<=(k:ℝ)^(5/8:ℝ):=
 Nat.floor_le (by positivity)
theorem Cl (d L k:ℕ):(cP d L k:ℝ)<=2*d*Ss L k:=
 Nat.floor_le (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
theorem lS {x y c:ℝ}(Hx:x<y)(hc:0<c)(C:ℝ):
  ∀ᶠ k:ℕ in atTop,C*((k:ℝ)^x*Real.log k)<=c*(k:ℝ)^y:=by
 have h:=((isLittleO_log_rpow_atTop (sub_pos.mpr Hx)).tendsto_div_nhds_zero.comp
  (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
 rw [mul_zero] at h
 filter_upwards [h.eventually_le_const hc,eventually_ge_atTop (1:ℕ)] with k hk Hk
 have hpo:(0:ℝ)<k:=by exact_mod_cast Hk
 change C*(Real.log k/(k:ℝ)^(y-x))<=c at hk
 rw [Real.rpow_sub hpo,div_div_eq_mul_div] at hk
 have H:=(div_le_iff₀ (Real.rpow_pos_of_pos hpo y)).mp
  (show C*(Real.log k*(k:ℝ)^x)/(k:ℝ)^y<=c by simpa only [mul_div_assoc] using hk)
 linarith only [show C*((k:ℝ)^x*Real.log k)=C*(Real.log k*(k:ℝ)^x) by ring,H]
end
end gs
end
section
namespace gs
open Filter Topology gp
noncomputable section
def dL(d L k:ℕ):ℝ:=
 488*((k:ℝ)^(5/8:ℝ)*Real.log k)+96*d*(Ss L k*Real.log k)
theorem CX {k p:ℕ}(hp:0<p)(Hk:p<=k^4)(d L:ℕ):
  ct d L p k<=Real.exp (dL d L k):=by
 have hp0:(0:ℝ)<p:=by exact_mod_cast hp
 have HK:(p:ℝ)<=(k:ℝ)^(4:ℕ):=by exact_mod_cast Hk
 have hLO:Real.log (p:ℝ)<=4*Real.log k:=by
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log hp0 HK
 rw [ct,←Real.exp_log hp0,←Real.exp_nat_mul]
 apply Real.exp_le_exp.mpr
 calc
  _<=((122*cN k+12*cP d L k:ℕ):ℝ)*(4*Real.log k):=
   mul_le_mul_of_nonneg_left hLO (Nat.cast_nonneg _)
  _<=(122*(k:ℝ)^(5/8:ℝ)+12*(2*d*Ss L k))*
    (4*Real.log k):=by
   push_cast
   gcongr
   · exact ccl k
   · exact Cl d L k
  _=_:=by unfold dL;ring
theorem Dl {L k p:ℕ} (hL:2<=L) (hk:2<=k)
  (hB:blocks L<=k) (HK:p<=k^4):
  (blocks L:ℝ)*(k.choose (Bd L k):ℝ)*((p+1:ℕ):ℝ)<=
   Real.exp (7*((k:ℝ)^dP L*Real.log k)):=by
 have h4:1<=k^4:=one_le_pow₀ (by omega:1<=k)
 have hp:p+1<=k^5:=by
  calc
   _<=k^4+k^4:=Nat.add_le_add HK h4
   _=2*k^4:=by ring
   _<=k*k^4:=Nat.mul_le_mul_right _ hk
   _=_:=by ring
 have h:=Nat.mul_le_mul (Nat.mul_le_mul hB (Nat.choose_le_pow k (Bd L k))) hp
 have he:k*k^Bd L k*k^5=k^(Bd L k+6):=by
  rw [show Bd L k+6=(Bd L k+5)+1 by omega,pow_succ,pow_add];ring
 rw [he] at h
 have Hk:(0:ℝ)<k:=by exact_mod_cast (show 0<k by omega)
 have g:=gT hL
 have hb:0<=dP L:=by linarith [g.SS,g.ra]
 have Hw:=Real.one_le_rpow (show (1:ℝ)<=k by exact_mod_cast (show 1<=k by omega)) hb
 calc
  _<=(k:ℝ)^(Bd L k+6):=by exact_mod_cast h
  _=Real.exp (((Bd L k:ℝ)+6)*Real.log k):=by
   simpa only [Nat.cast_add,Nat.cast_ofNat,Real.exp_log Hk] using
    (Real.exp_nat_mul (Real.log k) (Bd L k+6)).symm
  _<=_:=by
   apply Real.exp_le_exp.mpr
   rw [← mul_assoc]
   exact mul_le_mul_of_nonneg_right (by linarith [(bb hL (by omega:1<=k)).2])
    (Real.log_natCast_nonneg _)
theorem PE{L:ℕ}{β Cδ:ℝ}(hβ:0<β)(hδ:0<Cδ):
 0<pc L β Cδ:=by unfold pc blocks;positivity
theorem Nc{L:ℕ}{β Cμ:ℝ}(hL:2<=L)(hβ:0<β)(Hu:0<=Cμ):
  0<nc L β Cμ:=by
 have h:(0:ℝ)<L:=by exact_mod_cast(show 0<L by omega)
 unfold nc
 positivity
theorem px {L k p:ℕ} {β Cδ:ℝ} (hL:2<=L) (hk:1<=k)
  (Hk:k^2<=p) (hβ:0<β) (hδ:0<Cδ):
  pc L β Cδ*(k:ℝ)^Pp L<=
   (bE L β p)^2/(2*oB L Cδ k):=by
 let C:ℝ:=β^2/(8192*(blocks L:ℝ)^2*Cδ)
 have hB:(0:ℝ)<blocks L:=by unfold blocks;positivity
 have hC:0<=C:=by dsimp [C];positivity
 have HK:(0:ℝ)<k:=by exact_mod_cast hk
 have hM:=zero_lt_one.trans_le (Mo hL hk)
 have hpow:(k:ℝ)^(4:ℕ)<=(p:ℝ)^(2:ℕ):=by
  calc
   _=((k:ℝ)^(2:ℕ))^(2:ℕ):=by ring
   _<=_:=pow_le_pow_left₀ (sq_nonneg _) (by exact_mod_cast Hk) _
 have hq:(k:ℝ)^Pp L/3^(2*L+1)<=
   (k:ℝ)/(M L k:ℝ)^(2*L+1):=by
  simpa only [Pp,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
   (qb hL hk (2*L+1)).1
 calc
  _=C*((k:ℝ)^Pp L/3^(2*L+1)):=by unfold pc;dsimp [C];ring
  _<=C*((k:ℝ)/(M L k:ℝ)^(2*L+1)):=mul_le_mul_of_nonneg_left hq hC
  _=(C/((k:ℝ)^3*(M L k:ℝ)^(2*L+1)))*(k:ℝ)^4:=by
   field_simp
  _<=(C/((k:ℝ)^3*(M L k:ℝ)^(2*L+1)))*(p:ℝ)^2:=
   mul_le_mul_of_nonneg_left hpow (by positivity)
  _=_:=by
   unfold bE oB
   dsimp [C]
   field_simp;ring
theorem eE {L:ℕ} {β Cμ:ℝ} (hL:2<=L) (hβ:0<β) (Hu:0<=Cμ):
  ∀ᶠ k:ℕ in atTop,∀ p:ℕ,0<p->
   nc L β Cμ*(k:ℝ)^nP L<=
    (order L k:ℝ)*err β p/(mB L Cμ p k+err β p):=by
 let a:=β/32
 let C:ℝ:=a/(4*L*(Cμ+a))
 have ha:0<a:=by dsimp [a];positivity
 have hL0:(0:ℝ)<L:=by exact_mod_cast (show 0<L by omega)
 have hCa:0<Cμ+a:=add_pos_of_nonneg_of_pos Hu ha
 have hC:0<=C:=by dsimp [C];positivity
 filter_upwards [Ee hL,eventually_ge_atTop (1:ℕ)] with k hr hk
 intro p hp
 have hp0:(0:ℝ)<p:=by exact_mod_cast hp
 have hM1:=Mo hL hk
 have hM:=zero_lt_one.trans_le hM1
 have hq:(k:ℝ)^nP L/3^(3*L+3)<=
   (k:ℝ)/(M L k:ℝ)^(3*L+3):=by
  simpa only [nP,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
   (qb hL hk (3*L+3)).1
 have Hn:0<Cμ*(M L k:ℝ)^(L+1)+a:=by positivity
 have Hr:a/((Cμ+a)*(M L k:ℝ)^(L+1))<=a/(Cμ*(M L k:ℝ)^(L+1)+a):=by
  apply div_le_div_of_nonneg_left ha.le Hn
  nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hM1 (n:=L+1)) ha.le]
 calc
  _=C*((k:ℝ)^nP L/3^(3*L+3)):=by unfold nc;dsimp [C,a];ring
  _<=C*((k:ℝ)/(M L k:ℝ)^(3*L+3)):=mul_le_mul_of_nonneg_left hq hC
  _=((k:ℝ)/(4*(L:ℝ)*(M L k:ℝ)^(2*L+2)))*
     (a/((Cμ+a)*(M L k:ℝ)^(L+1))):=by
   dsimp [C]
   rw [show 3*L+3=(2*L+2)+(L+1) by omega,pow_add]
   field_simp [hL0.ne',hM.ne',hCa.ne']
  _<=(order L k:ℝ)*(a/(Cμ*(M L k:ℝ)^(L+1)+a)):=
   mul_le_mul hr Hr (by positivity) (Nat.cast_nonneg _)
  _=_:=by
   unfold mB err
   dsimp [a]
   rw [mul_div_assoc]
   congr 1
   field_simp
theorem Ey (d:ℕ) {L:ℕ} (hL:2<=L) {cp cn:ℝ}
  (hp:0<cp) (hm:0<cn):∀ᶠ k:ℕ in atTop,
  dL d L k+7*((k:ℝ)^dP L*Real.log k)<=
   (cp/2)*(k:ℝ)^Pp L/\
  dL d L k<=(cn/2)*(k:ℝ)^nP L:=by
 have g:=gT hL
 have Hn:=g.ra.trans g.Po
 filter_upwards [
  lS (g.SS.trans Hn) (show 0<cp/6 by positivity) 488,
  lS (g.sds.trans Hn) (show 0<cp/6 by positivity) (96*d),
  lS g.Po (show 0<cp/6 by positivity) 7,
  lS g.SS (show 0<cn/4 by positivity) 488,
  lS g.sds (show 0<cn/4 by positivity) (96*d)]
   with k h1 h2 h3 h4 h5
 unfold dL Ss
 constructor<;>linarith
theorem EY (d:ℕ) {L:ℕ} {β Cμ Cδ:ℝ}
   (hL:2<=L) (hβ:0<β) (Hu:0<=Cμ) (hδ:0<Cδ):
   ∀ᶠ k:ℕ in atTop,∀ p:ℕ,k^2<=p->p<=k^4->
     ct d L p k*pO L β Cδ p k<=
       Real.exp (-(pc L β Cδ/2)*(k:ℝ)^Pp L)/\
     ct d L p k*ng L β Cμ p k<=
       Real.exp (-(nc L β Cμ/2)*(k:ℝ)^nP L):=by
 filter_upwards [Ey d hL (PE (L:=L) hβ hδ) (Nc hL hβ Hu),
   eE hL hβ Hu,eventually_ge_atTop (blocks L),eventually_ge_atTop 2]
   with k hc hn hB hk
 intro p Hk HK
 have hp:0<p:=lt_of_lt_of_le (pow_pos (by omega:0<k) _) Hk
 have Hn:=CX hp HK d L
 have he:=px hL (by omega:1<=k) Hk hβ hδ
 have HN:=hn p hp
 constructor
 · have hf:=Dl hL hk hB HK
   have Ht:pO L β Cδ p k=
       ((blocks L:ℝ)*(k.choose (Bd L k):ℝ)*((p+1:ℕ):ℝ))*
         Real.exp (-(bE L β p)^2/(2*oB L Cδ k)):=by unfold pO;ring
   rw [Ht,← mul_assoc]
   calc
     _<=(Real.exp (dL d L k)*Real.exp (7*((k:ℝ)^dP L*Real.log k)))*
         Real.exp (-(bE L β p)^2/(2*oB L Cδ k)):=by gcongr
     _<=_:=by rw [← Real.exp_add,← Real.exp_add,neg_div];apply Real.exp_le_exp.mpr;linarith only [hc.1,he]
 · unfold ng
   calc
     _<=Real.exp (dL d L k)*
         Real.exp (-(order L k:ℝ)*err β p/(mB L Cμ p k+err β p)):=
       mul_le_mul_of_nonneg_right Hn (Real.exp_nonneg _)
     _<=_:=by rw [← Real.exp_add,neg_mul,neg_div];apply Real.exp_le_exp.mpr;linarith only [hc.2,HN]
theorem eZ {c h:ℝ}(hc:0<c)(hh:0<h):
  Tendsto (fun k:ℕ=>Real.exp (-c*(k:ℝ)^h)) atTop (𝓝 0):=by
 simpa only [Function.comp_def,Pi.neg_apply,neg_mul] using
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((Nt hh).const_mul_atTop hc))
end
end gs
end
section
namespace gs
open Filter Topology gp GS
open GS.DP GS.DC
open GS.SM GS.Ct
open GS.So
noncomputable section
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
structure Sa (d L k:ℕ) (a:ℕ->ℝ) (β Cμ Cδ:ℝ)
  (A X D EE0 S:Finset G):Prop where
 cT:D.card<=cN k
 En:EE0⊆A
 eec:EE0.card<=30*cN k
 multiplicity:∀ x:G,rC (A \ EE0) D x<=5
 sca:S.card<=cP d L k
 sSU:(S.card:ℝ)<=d*Ss L k+(d*Ss L k)^(3/4:ℝ)
 ppm:β*Fintype.card G/4<=uM
  (sP k (D,EE0,pI A EE0 S D,S))
  (mP a L (theta L k) (PS.iB a L (theta L k))
   (D,EE0,pI A EE0 S D,S) X)
 OL:oG a k L (theta L k) (mB L Cμ (Fintype.card G) k)
  (oB L Cδ k) (D,EE0,pI A EE0 S D,S) X
 ssu:∀ E⊆A \ pI A EE0 S D,E.card<=Bd L k->
  PS.fS a L (theta L k) ((A \ EE0) \ E) S<=β*Fintype.card G/16
def CP (G:Type u)[AddCommGroup G][DecidableEq G][Fintype G]
  (d L k N J:ℕ)(threshold γ:ℝ)(a:ℕ->ℝ)(β Cμ Cδ:ℝ):Prop:=
 ∀ A:Finset G,A.card=k->Cg A J (cN k)->
  ∀ T:Finset G,T.card<=d*k->∀ X:Finset G,X.card<=N->
  (∀ x:G,x∉X->(rC A T x:ℝ)<=threshold)->
  ((Hs A T).card:ℝ)<γ*Fintype.card G->
  ∃ D EE0 S:Finset G,Sa d L k a β Cμ Cδ A X D EE0 S
theorem PC {x c:ℝ}(hx:x<1)(hc:0<c)(C:ℝ):
  ∀ᶠ k:ℕ in atTop,C*(k:ℝ)^x<=c*k:=by
 have h:=(tendsto_rpow_neg_atTop (sub_pos.mpr hx)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
 have h':=h.const_mul C
 rw [mul_zero] at h'
 filter_upwards [h'.eventually_le_const hc,eventually_ge_atTop (1:ℕ)] with k hk HK
 have Hk:(0:ℝ)<k:=by exact_mod_cast HK
 change C*(k:ℝ)^(-(1-x))<=c at hk
 rw [neg_sub,Real.rpow_sub Hk,Real.rpow_one,←mul_div_assoc] at hk
 exact (div_le_iff₀ Hk).mp hk
theorem epc (d:ℕ) {L:ℕ} (hL:2<=L):
  ∀ᶠ k:ℕ in atTop,2*(30*cN k+5*cP d L k)<=k:=by
 have hs:1 - es L<1:=sub_lt_self _ (gT hL).sT
 filter_upwards [PC (by norm_num:(5/8:ℝ)<1) (by norm_num:0<(1/4:ℝ)) 30,
  PC hs (by norm_num:0<(1/4:ℝ)) (10*d)] with k hH hS
 change 10*(d:ℝ)*Ss L k<=1/4*(k:ℝ) at hS
 have h:2*(30*(cN k:ℝ)+5*(cP d L k:ℝ))<=k:=by
  linarith only [ccl k,Cl d L k,hH,hS]
 exact_mod_cast h
theorem Dr {L:ℕ}{β Cμ:ℝ}(hL:2<=L)(hβ:0<β)(Hu:0<=Cμ):
  ∀ᶠ k:ℕ in atTop,∀ n p:ℕ,(k:ℝ)/2<=n->
   0<n/\Bd L k<=n/\
   ((L:ℝ)*Bd L k/n)*mB L Cμ p k+
    ((pB L).card:ℝ)*bE L β p<=err β p:=by
 have g:=gT hL
 have HT:=PC (g.Po.trans g.srs)
  (by norm_num:0<(1/2:ℝ)) 1
 have Ht:=(tendsto_pow_atTop (by omega:L+1≠0)).comp (TO hL)
 have hli:=Ht.inv_tendsto_atTop.const_mul (2*(L:ℝ)*Cμ)
 rw [mul_zero] at hli
 filter_upwards [hli.eventually_le_const (show 0<β/64 by positivity),HT,
  eventually_ge_atTop (1:ℕ)] with k hsm hb hk
 intro n p hn
 have HK:(0:ℝ)<k:=by exact_mod_cast hk
 have Hn:(0:ℝ)<n:=by linarith
 have hM:=zero_lt_one.trans_le (Mo hL hk)
 obtain ⟨Hr,Hw⟩:=bb hL hk
 have HN:(Bd L k:ℝ)<=n:=by linarith
 refine ⟨by exact_mod_cast Hn,by exact_mod_cast HN,?_⟩
 change 2*(L:ℝ)*Cμ*((M L k:ℝ)^(L+1))⁻¹<=β/64 at hsm
 have Hq:0<(M L k:ℝ)^(2*L+2):=by positivity
 have hra:(Bd L k:ℝ)/n<=2/(M L k:ℝ)^(2*L+2):=
  (div_le_div_iff₀ Hn Hq).mpr (by linarith [(le_div_iff₀ Hq).mp Hr])
 have hpo:0<=(L:ℝ)*Cμ*p*(M L k:ℝ)^(L+1):=by positivity
 have HR:((L:ℝ)*Bd L k/n)*mB L Cμ p k<=β/64*p:=by
  calc
   _=((Bd L k:ℝ)/n)*((L:ℝ)*Cμ*p*(M L k:ℝ)^(L+1)):=by unfold mB;ring
   _<=(2/(M L k:ℝ)^(2*L+2))*((L:ℝ)*Cμ*p*(M L k:ℝ)^(L+1)):=
    mul_le_mul_of_nonneg_right hra hpo
   _=(2*(L:ℝ)*Cμ*((M L k:ℝ)^(L+1))⁻¹)*p:=by
    rw [show 2*L+2=(L+1)+(L+1) by omega,pow_add];field_simp
   _<=_:=mul_le_mul_of_nonneg_right hsm (Nat.cast_nonneg _)
 have hB:(0:ℝ)<blocks L:=by unfold blocks;positivity
 have Hk:((pB L).card:ℝ)<=blocks L:=by exact_mod_cast pl L
 have HB:((pB L).card:ℝ)*bE L β p<=β*p/64:=by
  calc
   _<=(blocks L:ℝ)*bE L β p:=mul_le_mul_of_nonneg_right Hk (by unfold bE;positivity)
   _=_:=by unfold bE;field_simp
 unfold err
 linarith only [HR,HB]
theorem tR {d L k N J:ℕ} {threshold γ β Cμ Cδ:ℝ} {a:ℕ->ℝ}
  (hp:2<=Fintype.card G) (hL:2<=L) (hk:1<=k) (hβ:0<β) (hδ:0<Cδ)
  (HT:2*(30*cN k+5*cP d L k)<=k)
  (Hn:∀ n p:ℕ,(k:ℝ)/2<=n->
   0<n/\Bd L k<=n/\
   ((L:ℝ)*Bd L k/n)*mB L Cμ p k+
    ((pB L).card:ℝ)*bE L β p<=err β p)
  (hSC:∀ c n:ℕ,PS.sI a L (theta L k) c n<=
   PS.Cn a L (theta L k) (c+n))
  (hso:CP G d L k N J threshold γ a β Cμ Cδ):
  uP (eS Finset.univ k)
    (fun A:Finset G=>¬ Integration.SO A (d*k) threshold N γ)<=
   uP (eS Finset.univ k) (fun A:Finset G=>¬ Cg A J (cN k))+
    ct d L (Fintype.card G) k*
     (pO L β Cδ (Fintype.card G) k+ng L β Cμ (Fintype.card G) k):=by
 let p:=Fintype.card G
 let family:=pF (Finset.univ:Finset G) (cN k) (cP d L k)
 have hp0:(0:ℝ)<p:=by exact_mod_cast (show 0<Fintype.card G by omega)
 have hM:=zero_lt_one.trans_le (Mo hL hk)
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 have hB:(0:ℝ)<blocks L:=by unfold blocks;positivity
 have Ht:=Om (G:=G) a k L N (Bd L k) (order L k)
  (theta L k) (PS.iB a L (theta L k))
  (β*p/4) (mB L Cμ p k) (oB L Cδ k) (bE L β p)
  (err β p) (err β p) (β*p/16) family (fun A=>Cg A J (cN k))
  (fun A=>¬ Integration.SO A (d*k) threshold N γ)
  le_rfl hSC (Nat.mul_div_le (Bd L k) L)
  (by unfold oB;positivity) (by unfold bE;positivity) (by unfold err;positivity)
  (by unfold err;nlinarith only [mul_pos hβ hp0])
  (by
   rintro ⟨D,EE0,P,S⟩ hme _
   have h:=(md Finset.univ D EE0 P S (cN k) (30*cN k)
    (30*cN k+5*cP d L k) (cP d L k)).mp hme
   have hP:=h.2.2.1.2
   have hre:k<=2*(k-P.card):=by omega
   have hRE:(k:ℝ)<=2*((k-P.card:ℕ):ℝ):=by exact_mod_cast hre
   exact Hn (k-P.card) p (by linarith))
  (by
   intro A hA gate bd
   have Hr:=(Ms.mp hA).2
   obtain ⟨T,hT,X,hX,HR,hho⟩:=(nI ..).mp bd
   obtain ⟨D,EE0,S,h⟩:=hso A Hr gate T hT X hX HR hho
   exact ⟨_,aT A EE0 S D _ _ h.cT h.eec
    h.multiplicity h.sca,
    X,IN _ _ _ _ _ Hr h.En,hX,
    ⟨h.ppm,aA _ _ _ _ _ Hr h.En,h.OL⟩,
    h.ssu⟩)
 have Hr:(family.card:ℝ)<=ct d L p k:=by
  have h:=Pd (Finset.univ:Finset G)
   (cN k) (cP d L k) (by simpa only [Finset.card_univ] using hp)
  simpa only [family,ct,Finset.card_univ,Nat.cast_pow] using (Nat.cast_le (α:=ℝ)).mpr h
 apply Ht.trans
 exact add_le_add le_rfl (mul_le_mul_of_nonneg_right Hr
  (add_nonneg (UN ..) (Real.exp_nonneg _)))
def failure (d:ℕ) (threshold:PI->ℝ) (N:PI->ℕ) (γ:ℝ)
  (p:PI):ℝ:=
 uP (eS (Finset.univ:Finset (ZMod (p:ℕ))) (Nat.sqrt (p:ℕ)))
  (fun A=>¬ Integration.SO A (d*Nat.sqrt (p:ℕ)) (threshold p) (N p) γ)
theorem epe (d:ℕ) (threshold:PI->ℝ) (N:PI->ℕ)
  (γ:ℝ) {a:ℕ->ℝ} {β Cμ Cδ:ℝ} (ha:a (degree d)<0)
  (hβ:0<β) (Hu:0<=Cμ) (hδ:0<Cδ)
  (hs:∀ᶠ p:PI in atTop,CP (ZMod (p:ℕ)) d (degree d)
   (Nat.sqrt (p:ℕ)) (N p) (Pr.J p) (threshold p) γ a β Cμ Cδ):
  ∀ᶠ p:PI in atTop,failure d threshold N γ p<=
   CT.Pf p+
    (Real.exp (-(pc (degree d) β Cδ/2)*((Nat.sqrt (p:ℕ):ℝ)^Pp (degree d)))+
     Real.exp (-(nc (degree d) β Cμ/2)*((Nat.sqrt (p:ℕ):ℝ)^nP (degree d)))):=by
 let L:=degree d
 have hL:2<=L:=(dg d).1
 have Ht:=GS.Asymptotics.ps
 obtain ⟨r,hr,Hr⟩:=PS.esI a L ha
 have hli:Tendsto (theta L) atTop (𝓝 0):=
  (tendsto_rpow_neg_atTop (gT hL).sT).comp tendsto_natCast_atTop_atTop
 filter_upwards [hs,Ht.eventually (EY d hL hβ Hu hδ),
  Ht.eventually (epc d hL),Ht.eventually (Dr hL hβ Hu),
  Ht.eventually (hli.eventually_le_const hr),Ht.eventually_ge_atTop 2]
   with p HR ht hP HN hsm hk
 let k:=Nat.sqrt (p:ℕ)
 have HK:(0:ℝ)<k:=by exact_mod_cast (show 0<k by dsimp [k];omega)
 have Hk:2<=k:=hk
 have hkp:k^2<=(p:ℕ):=Nat.sqrt_le' _
 have hpk:(p:ℕ)<=k^4:=by
  have h₁:(p:ℕ)<(k+1)^2:=Nat.lt_succ_sqrt' _
  have h₂:k+1<=k^2:=by nlinarith only [Hk,Nat.mul_le_mul_left k Hk]
  exact h₁.le.trans (by simpa only [← pow_mul] using pow_le_pow_left' h₂ 2)
 obtain ⟨hpo,hNE⟩:=ht (p:ℕ) hkp hpk
 have Hn:=tR (G:=ZMod (p:ℕ))
  (by simpa only [ZMod.card] using p.property.two_le) hL (by omega:1<=k)
  hβ hδ hP HN (Hr _ (Real.rpow_pos_of_pos HK _) hsm) HR
 simp only [ZMod.card] at Hn
 exact Hn.trans (add_le_add le_rfl (by rw [mul_add];exact add_le_add hpo hNE))
theorem fe (d:ℕ) (threshold:PI->ℝ) (N:PI->ℕ)
  (γ:ℝ) {a:ℕ->ℝ} {β Cμ Cδ:ℝ} (ha:a (degree d)<0)
  (hβ:0<β) (Hu:0<=Cμ) (hδ:0<Cδ)
  (hs:∀ᶠ p:PI in atTop,CP (ZMod (p:ℕ)) d (degree d)
   (Nat.sqrt (p:ℕ)) (N p) (Pr.J p) (threshold p) γ a β Cμ Cδ):
  Tendsto (failure d threshold N γ) atTop (𝓝 0):=by
 have g:=bG d
 have Ht:=GS.Asymptotics.ps
 have hpo:=eZ (half_pos (PE (L:=degree d) hβ hδ))
  (show 0<Pp (degree d) by linarith [g.SS,g.ra,g.Po])
 have Hn:=eZ (half_pos (Nc (dg d).1 hβ Hu))
  (show 0<nP (degree d) by linarith [g.SS])
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
  (show Tendsto _ atTop (𝓝 (0:ℝ)) from by
   simpa only [Function.comp_def,zero_add] using
    CT.pz.add ((hpo.comp Ht).add (Hn.comp Ht)))
  (Eventually.of_forall fun _=>uN _ _)
  (epe d threshold N γ ha hβ Hu hδ hs)
def pr(L k:ℕ):ℝ:=(k:ℝ)^alpha L
def mA(L k:ℕ):ℕ:=⌊(k:ℝ)^(2-delta L)⌋₊
def OB (d:ℕ) (a:ℕ->ℝ) (β Cμ Cδ:ℝ):Prop:=
 ∀ᶠ p:PI in atTop,CP (ZMod (p:ℕ)) d (degree d) (Nat.sqrt p)
  (mA (degree d) (Nat.sqrt p)) (Pr.J p)
  (pr (degree d) (Nat.sqrt p)) (β/128) a β Cμ Cδ
theorem Li (d:ℕ) {a:ℕ->ℝ} {β Cμ Cδ:ℝ}
  (ha:a (degree d)<0) (hβ:0<β) (Hu:0<=Cμ) (hδ:0<Cδ)
  (hs:OB d a β Cμ Cδ):
  Tendsto (failure d (fun p=>pr (degree d) (Nat.sqrt p))
   (fun p=>mA (degree d) (Nat.sqrt p)) (β/128)) atTop (𝓝 0):=
 fe d _ _ _ ha hβ Hu hδ hs
end
end gs
end
section
section
namespace GS
open scoped BigOperators Pointwise
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G]
section Finite
variable[Fintype G]
theorem ta (A:Finset G)(t:G):
   (Finset.univ.filter (fun x:G=>x-t∈A)).card=A.card:=by
 have Ht:Finset.univ.filter (fun x:G=>x-t∈A)=
     A.image (fun a=>a+t):=by
   ext x
   simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
   constructor
   · intro hx
     exact ⟨x-t,hx,sub_add_cancel x t⟩
   · rintro ⟨a,ha,rfl⟩
     simpa using ha
 rw [Ht]
 exact Finset.card_image_of_injective _ (fun a b h=>add_right_cancel h)
theorem srC(A T:Finset G):
  (∑x:G,rC A T x)=A.card*T.card:=by
 classical
 calc
  (∑x:G,rC A T x)=
    ∑x:G,∑t∈T,if x-t∈A then(1:ℕ) else 0:=by
   simp only[rC,Finset.card_eq_sum_ones,Finset.sum_filter]
  _=∑t∈T,∑x:G,if x-t∈A then(1:ℕ) else 0:=
   Finset.sum_comm
  _=∑_t∈T,A.card:=by
   apply Finset.sum_congr rfl
   intro t ht
   rw[←Finset.sum_filter]
   simpa using ta A t
  _=A.card*T.card:=by simp[Nat.mul_comm]
end Finite
end GS
end
section
namespace GS.Integration
open scoped Pointwise
open Filter Topology
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
noncomputable def rT (A T:Finset G)(M:ℝ):Finset G:=by
 classical
 exact Finset.univ.filter (fun x=>M<(rC A T x:ℝ))
theorem Ta(A T:Finset G)(M:ℝ)(x:G):
  x∈rT A T M↔M<(rC A T x:ℝ):=by
 classical
 simp[rT]
end GS.Integration
end
section
namespace GS.RG
open scoped BigOperators Pointwise
variable{G:Type*}[AddCommGroup G][DecidableEq G]
def oS (T D:Finset G)(u:G):Finset G:=
 T.filter (fun t=>t-u∈D)
abbrev IA(D:Finset G)(x t q:G):Prop:=
 t+q-x∈D
theorem ic{G:Type*}[AddCommGroup G](D:Finset G)(x t q:G):
  IA D x t q↔IA D x q t:=by
 simp[IA,add_comm]
theorem sco(A T D:Finset G):
  (∑u∈A,(oS T D u).card)=
   ∑t∈T,rC A D t:=by
 classical
 calc
  _=∑u∈A,∑t∈T,if t-u∈D then(1:ℕ) else 0:=by
   simp only[oS,Finset.card_eq_sum_ones,Finset.sum_filter]
  _=∑t∈T,∑u∈A,if t-u∈D then(1:ℕ) else 0:=
   Finset.sum_comm
  _=∑t∈T,rC D A t:=by
   simp only[rC,Finset.card_eq_sum_ones,Finset.sum_filter]
  _=_:=by
   apply Finset.sum_congr rfl
   intro t Ht
   exact rp D A t
theorem SU{A T D:Finset G}{K:ℕ}
  (hK:∀ t∈T,rC A D t<=K):
  (∑u∈A,(oS T D u).card)<=T.card*K:=by
 rw[sco]
 calc
  _<=∑_t∈T,K:=Finset.sum_le_sum hK
  _=_:=by simp
variable[Fintype G]
def lT (A T D:Finset G):Finset G:=
 Finset.univ.filter (fun x=>
  ∃ t∈T,x-t∈A/\IA D x t t)
def lC (A T D:Finset G):Finset G:=
 T.biUnion (fun t=>
  (D.filter (fun d=>t-d∈A)).image (fun d=>t+t-d))
theorem LP (A T D:Finset G):
   lT A T D⊆lC A T D:=by
 intro x hx
 rcases (Finset.mem_filter.mp hx).2 with ⟨t,ht,Hx,hal⟩
 apply Finset.mem_biUnion.mpr
 refine ⟨t,ht,Finset.mem_image.mpr ?_⟩
 refine ⟨t+t-x,Finset.mem_filter.mpr ⟨hal,?_⟩,?_⟩
 · have heq:t - (t+t-x)=x-t:=by abel
   rwa [heq]
 · abel
theorem clT {A T D:Finset G}{K:ℕ}
  (hK:∀ t∈T,rC A D t<=K):
  (lT A T D).card<=T.card*K:=by
 calc
  _<=(lC A T D).card:=Finset.card_le_card (LP A T D)
  _<=∑t∈T,
    ((D.filter (fun d=>t-d∈A)).image (fun d=>t+t-d)).card:=
   Finset.card_biUnion_le
  _<=∑t∈T,rC A D t:=by
   apply Finset.sum_le_sum
   intro t Ht
   exact Finset.card_image_le
  _<=∑_t∈T,K:=Finset.sum_le_sum hK
  _=_:=by simp
def cu (A T:Finset G)(d₁ d₂:G):Finset G:=
 T.filter (fun q=>q-d₁∈A/\q-d₂∈A)
def wT (A T D:Finset G):Finset G:=
 Finset.univ.filter (fun x=>
  ∃ q∈T,x-q∈A/\
   ∃ tt1∈T,x-tt1∈A/\
    ∃ T2∈T,x-T2∈A/\tt1≠T2/\
     IA D x tt1 q/\IA D x T2 q)
def wC (A T D:Finset G):Finset G:=
 A.biUnion (fun v=>
  (oS T D v).biUnion (fun t=>
   (D.erase (t-v)).biUnion (fun d=>
    (cu A T (t-v) d).image (fun q=>v+q))))
theorem Wc (A T D:Finset G):
   wT A T D⊆wC A T D:=by
 intro x hx
 rcases (Finset.mem_filter.mp hx).2 with
   ⟨q,hq,Hx,tt1,Ht,HX,T2,HT,hH2,HN,h₁,h₂⟩
 let v:=x-q
 have hv:v∈A:=Hx
 have hh1:tt1-v∈D:=by
   have heq:tt1-v=tt1+q-x:=by dsimp [v];abel
   rw [heq]
   exact h₁
 have hh2:T2-v∈D:=by
   have heq:T2-v=T2+q-x:=by dsimp [v];abel
   rw [heq]
   exact h₂
 have Hn:T2-v≠tt1-v:=by
   intro heq
   apply HN
   have had:=congrArg (fun z:G=>z+v) heq.symm
   simpa only [sub_add_cancel] using had
 apply Finset.mem_biUnion.mpr
 refine ⟨v,hv,Finset.mem_biUnion.mpr ?_⟩
 refine ⟨tt1,Finset.mem_filter.mpr ⟨Ht,hh1⟩,Finset.mem_biUnion.mpr ?_⟩
 refine ⟨T2-v,Finset.mem_erase.mpr ⟨Hn,hh2⟩,Finset.mem_image.mpr ?_⟩
 refine ⟨q,Finset.mem_filter.mpr ⟨hq,?_⟩,?_⟩
 · constructor
   · have heq:q - (tt1-v)=x-tt1:=by dsimp [v];abel
     rwa [heq]
   · have heq:q - (T2-v)=x-T2:=by dsimp [v];abel
     rwa [heq]
 · dsimp [v]
   exact sub_add_cancel x q
theorem we {A T D:Finset G} {K J:ℕ}
  (hK:∀ t∈T,rC A D t<=K)
  (hJ:∀ d₁∈D,∀ d₂∈D,d₁≠d₂->(cu A T d₁ d₂).card<=J):
  (wT A T D).card<=(T.card*K)*(D.card*J):=by
 apply (Finset.card_le_card (Wc A T D)).trans
 apply Finset.card_biUnion_le.trans
 apply le_trans _ (Nat.mul_le_mul_right (D.card*J) (SU hK))
 rw [Finset.sum_mul]
 apply Finset.sum_le_sum
 intro v _
 apply Finset.card_biUnion_le_card_mul
 intro t ht
 apply (Finset.card_biUnion_le_card_mul _ _ J ?_).trans (Nat.mul_le_mul_right _ Finset.card_erase_le)
 intro d hd
 obtain ⟨Hn,hd⟩:=Finset.mem_erase.mp hd
 exact Finset.card_image_le.trans (hJ _ (Finset.mem_filter.mp ht).2 _ hd Hn.symm)
theorem nm {A T D:Finset G}{x t:G}
  (hx:x∉lT A T D)(ht:t∈T)(Hx:x-t∈A):
  ¬ IA D x t t:=by
 intro h
 apply hx
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,ht,Hx,h⟩
theorem uo
  {A T D:Finset G}{x q tt1 T2:G}
  (hx:x∉wT A T D)
  (hq:q∈T)(Hx:x-q∈A)
  (Ht:tt1∈T)(HX:x-tt1∈A)
  (HT:T2∈T)(hh2:x-T2∈A)
  (h₁:IA D x tt1 q)(h₂:IA D x T2 q):
  tt1=T2:=by
 by_contra Hn
 apply hx
 exact Finset.mem_filter.mpr
  ⟨Finset.mem_univ _,q,hq,Hx,tt1,Ht,HX,
   T2,HT,hh2,Hn,h₁,h₂⟩
theorem Ba {A T D:Finset G} {K J:ℕ}
  (hK:∀ t∈T,rC A D t<=K)
  (hJ:∀ d₁∈D,∀ d₂∈D,d₁≠d₂->
   (cu A T d₁ d₂).card<=J):
  (lT A T D∪wT A T D).card<=
   (T.card*K)*(1+D.card*J):=by
 calc
  _<=(lT A T D).card+(wT A T D).card:=
   Finset.card_union_le _ _
  _<=T.card*K+(T.card*K)*(D.card*J):=
   Nat.add_le_add (clT hK) (we hK hJ)
  _=_:=by ring
end GS.RG
end
section
namespace GS.SP
open scoped BigOperators Pointwise Classical
universe u v w
section La
variable{α:Type u}[DecidableEq α]
theorem ba (T:Finset α)(θ:ℝ)
  (f g:Finset α->ℝ):
  bm T θ (fun S=>f S+g S)=
   bm T θ f+bm T θ g:=by
 simp only [bm,mul_add,Finset.sum_add_distrib]
end La
end GS.SP
end
section
namespace GS.RM
open scoped BigOperators Pointwise Classical
open GS.SP
universe u v w
section Sx
variable{α:Type u}{ι:Type v}[DecidableEq α]
noncomputable def sD(I:Finset ι)(support:ι->Finset α)
  (weight:ι->ℝ)(θ:ℝ)(B:Finset α):ℝ:=by
 classical
 exact∑i∈I,if B⊆support i then weight i*θ^(support i \ B).card else 0
noncomputable def sE(I:Finset ι)(support:ι->Finset α)
  (weight:ι->ℝ)(θ:ℝ)(W:Finset α):ℝ:=
 ∑i∈I,weight i*θ^(support i \ W).card
theorem sX (I:Finset ι)
  (support:ι->Finset α) (weight:ι->ℝ) {θ:ℝ}
  (Ht:0<=θ) (hw:∀ i∈I,0<=weight i) (W:Finset α):
  sE I support weight θ W<=
   ∑ B∈W.powerset,sD I support weight θ B:=by
 classical
 unfold sE sD
 rw [Finset.sum_comm]
 apply Finset.sum_le_sum
 intro i hi
 have hme:support i∩W∈W.powerset:=
  Finset.mem_powerset.mpr Finset.inter_subset_right
 have hn (B:Finset α) (_:B∈W.powerset):
   0<=(if B⊆support i then weight i*θ^(support i \ B).card else 0):=by
  split_ifs
  · exact mul_nonneg (hw i hi) (pow_nonneg Ht _)
  · exact le_rfl
 simpa only [if_pos Finset.inter_subset_left,Finset.sdiff_inter_self_left] using
  (Finset.single_le_sum
   (f:=fun B:Finset α=>
    if B⊆support i then weight i*θ^(support i \ B).card else 0) hn hme)
theorem sx (I:Finset ι)
  (support:ι->Finset α)(weight:ι->ℝ){θ:ℝ}
  (Ht:0<=θ)(hw:∀ i∈I,0<=weight i)
  (W:Finset α)(μ:ℕ->ℝ)
  (Hu:∀ B∈W.powerset,sD I support weight θ B<=μ B.card):
  sE I support weight θ W<=
   ∑j∈Finset.range (W.card+1),(W.card.choose j:ℝ)*μ j:=by
 calc
  sE I support weight θ W<=
    ∑B∈W.powerset,sD I support weight θ B:=
   sX I support weight Ht hw W
  _<=∑B∈W.powerset,μ B.card:=Finset.sum_le_sum Hu
  _=∑j∈Finset.range (W.card+1),(W.card.choose j:ℝ)*μ j:=by
   rw [Finset.sum_powerset]
   apply Finset.sum_congr rfl
   intro j _
   rw [Finset.sum_powersetCard]
   simp [nsmul_eq_mul]
theorem SX (I:Finset ι)
  (support:ι->Finset α) (weight:ι->ℝ) {θ:ℝ}
  (Ht:0<=θ) (hw:∀ i∈I,0<=weight i)
  (W:Finset α) (N:ℕ) (Hw:W.card<=N) (μ:ℕ->ℝ)
  (Hu:∀ j,0<=μ j)
  (HU:∀ B,sD I support weight θ B<=μ B.card):
  sE I support weight θ W<=
   ∑ j∈Finset.range (N+1),(N.choose j:ℝ)*μ j:=by
 calc
  sE I support weight θ W<=
    ∑ j∈Finset.range (W.card+1),(W.card.choose j:ℝ)*μ j:=
   sx I support weight Ht hw W μ (fun B _=>HU B)
  _<=∑ j∈Finset.range (W.card+1),(N.choose j:ℝ)*μ j:=by
   apply Finset.sum_le_sum
   intro j _
   apply mul_le_mul_of_nonneg_right _ (Hu j)
   exact_mod_cast Nat.choose_le_choose j Hw
  _<=∑ j∈Finset.range (N+1),(N.choose j:ℝ)*μ j:=by
   apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ Hw))
   intro j _ _
   exact mul_nonneg (Nat.cast_nonneg _) (Hu j)
theorem scp(I:Finset ι)
   (support:ι->Finset α)(weight:ι->ℝ)(W S:Finset α)(q:ℕ):
   (if W⊆S then(cS I support weight S)^(q+1) else 0)=
     ∑i∈I,weight i*
       (if W∪support i⊆S then(cS I support weight S)^q else 0):=by
 classical
 by_cases hW:W⊆S
 · rw[if_pos hW]
   simp only[Finset.union_subset_iff,hW,true_and,pow_succ]
   simp only[cS]
   rw[Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro i _
   by_cases hi:support i⊆S<;>simp[hi,mul_comm]
 · simp[hW,Finset.union_subset_iff]
theorem BE (T:Finset α)
  (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
  (IT:∀ i∈I,support i⊆T) {θ K:ℝ}
  (Ht:0<=θ) (hK:0<=K) (hw:∀ i∈I,0<=weight i)
  (L q:ℕ) (hsi:∀ i∈I,(support i).card<=L)
  (hext:∀ W:Finset α,W.card<=L*q->sE I support weight θ W<=K):
  bm T θ (fun S=>(cS I support weight S)^q)<=K^q:=by
 classical
 let X:=cS I support weight
 suffices bound:∀ z (W:Finset α),W⊆T->W.card+L*z<=L*q->
   bm T θ (fun S=>if W⊆S then X S^z else 0)<=θ^W.card*K^z by
  simpa [X] using bound q ∅ (Finset.empty_subset T) (by simp)
 intro z
 induction z with
 | zero=>intro W hW _;simp [Bs hW θ]
 | succ z ih=>
  intro W hW Hr
  simp_rw [X,scp,bs,BM]
  calc
   _<=∑ i∈I,weight i*(θ^(W∪support i).card*K^z):=by
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    apply ih _ (Finset.union_subset hW (IT i hi))
    rw [Nat.mul_succ] at Hr
    have:=Finset.card_union_le W (support i)
    have:=hsi i hi
    omega
   _=θ^W.card*sE I support weight θ W*K^z:=by
    simp only [sE,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.union_comm,← Finset.card_sdiff_add_card,pow_add]
    ring
   _<=θ^W.card*K^(z+1):=by
    rw [pow_succ',← mul_assoc]
    gcongr
    exact hext W (by omega)
theorem Rl (T:Finset α)
   (I:Finset ι) (support:ι->Finset α) (weight:ι->ℝ)
   (IT:∀ i∈I,support i⊆T) {θ:ℝ} (Ht:0<=θ)
   (hw:∀ i∈I,0<=weight i) (L q:ℕ) (hq:1<=q)
   (hsi:∀ i∈I,(support i).card<=L) (μ:ℕ->ℝ)
   (Hu:∀ j,0<=μ j) (Hr:∀ j,L<j->μ j=0)
   (HU:∀ B,sD I support weight θ B<=μ B.card):
   bm T θ (fun S=>(cS I support weight S)^q)<=
     (∑ j∈Finset.range (L+1),((L*q).choose j:ℝ)*μ j)^q:=by
 have Lq:L<=L*q:=by nlinarith
 have hsum:
     (∑ j∈Finset.range (L*q+1),((L*q).choose j:ℝ)*μ j)=
       ∑ j∈Finset.range (L+1),((L*q).choose j:ℝ)*μ j:=by
   symm
   apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ Lq))
   intro j _ hj
   have Hj:L<j:=by
     have hn:¬j<L+1:=fun h=>hj (Finset.mem_range.mpr h)
     omega
   rw [Hr j Hj,mul_zero]
 refine BE T I support weight IT Ht ?_ hw L q hsi ?_
 · apply Finset.sum_nonneg
   intro j _
   exact mul_nonneg (Nat.cast_nonneg _) (Hu j)
 · intro W hW
   rw [← hsum]
   exact SX I support weight Ht hw W (L*q)
     hW μ Hu HU
end Sx
end GS.RM
end
section
namespace GS.DS
open scoped BigOperators
universe u v w
theorem cSn{α:Type u}{ι:Type v}
  (I:Finset ι)(support:ι->Finset α)(weight:ι->ℝ)
  (hw:∀ i∈I,0<=weight i)(B:Finset α):
  0<=cS I support weight B:=by
 classical
 apply Finset.sum_nonneg
 intro i hi
 split_ifs<;>simp_all
end GS.DS
end
section
namespace GS.CM
open scoped BigOperators Pointwise
universe u v
section Additive
variable{G:Type u}[AddCommGroup G][DecidableEq G]
theorem ni
  {A B:Finset G} {J:ℕ} (hAB:A⊆B)
  (hB:NB B J):NB A J:=by
 intro d hd
 apply le_trans (Finset.card_le_card ?_) (hB d hd)
 intro a ha
 rcases Finset.mem_filter.mp ha with ⟨haA,hhA⟩
 exact Finset.mem_filter.mpr ⟨hAB haA,hAB hhA⟩
section Finite
variable[Fintype G]
theorem mX {G:Type*}[AddCommGroup G][DecidableEq G]
  {A D:Finset G}{b:ℕ}(h:Ml A D 6 b):
  ∃ E:Finset G,E⊆A/\E.card<=b/\
   ∀ x:G,rC (A \ E) D x<=5:=by
 rcases h with ⟨E,hEA,HB,hE⟩
 exact ⟨E,hEA,HB,fun x=>Nat.le_of_lt_succ (hE x)⟩
theorem ctc
   {A:Finset G} {J:ℕ} (hA:NB A J)
   {s t:G} (Ht:s≠t):
   (Finset.univ.filter (fun x:G=>x - s∈A/\x - t∈A)).card<=J:=by
 classical
 let sources:=Finset.univ.filter (fun x:G=>x - s∈A/\x - t∈A)
 let Im:=A.filter (fun a=>a+(s - t)∈A)
 have Hr:sources.card<=Im.card:=by
   apply Finset.card_le_card_of_injOn (fun x:G=>x - s)
   · intro x hx
     have Hx:=(Finset.mem_filter.mp hx).2
     apply Finset.mem_filter.mpr
     refine ⟨Hx.1,?_⟩
     have heq:(x - s)+(s - t)=x - t:=by abel
     rw [heq]
     exact Hx.2
   · intro x hx y hy HX
     have heq:=congrArg (fun z:G=>z+s) HX
     simpa only [sub_add_cancel] using heq
 exact le_trans Hr (hA (s - t) (sub_ne_zero.mpr Ht))
theorem Fc
  {A:Finset G} {J:ℕ} (hA:NB A J)
  (T:Finset G) {s t:G} (Ht:s≠t):
  (T.filter (fun x=>x - s∈A/\x - t∈A)).card<=J:=by
 apply le_trans (Finset.card_le_card ?_) (ctc hA Ht)
 intro x hx
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,(Finset.mem_filter.mp hx).2⟩
end Finite
end Additive
end GS.CM
end
section
namespace GS.RS
open scoped BigOperators Pointwise
section ND
variable{V ι:Type*}[DecidableEq V][DecidableEq ι]
theorem NC {ι:Type*}[DecidableEq ι]
   (I:Finset ι)(support:ι->Finset V)(d:ℕ)(θ:ℝ)
   (HR:∀ i∈I,(support i).card=d)(Ht:θ≠0)
   (B:Finset V):
   RM.sD I support (fun _=>(θ^d)⁻¹) θ B=
     (θ^B.card)⁻¹*((I.filter (fun i=>B⊆support i)).card:ℝ):=by
 classical
 unfold RM.sD
 have HT (i:ι)(hi:i∈I):
     (if B⊆support i then (θ^d)⁻¹*θ^(support i \ B).card else 0)=
       (if B⊆support i then (θ^B.card)⁻¹ else 0):=by
   by_cases hB:B⊆support i
   · simp only [if_pos hB]
     have Hr:B.card+(support i \ B).card=d:=by
       rw [Nat.add_comm,Finset.card_sdiff_add_card_eq_card hB,HR i hi]
     have hp:θ^d=θ^B.card*θ^(support i \ B).card:=by
       rw [←pow_add,Hr]
     rw [hp]
     have h₁:θ^B.card≠0:=pow_ne_zero _ Ht
     have h₂:θ^(support i \ B).card≠0:=pow_ne_zero _ Ht
     field_simp
   · simp only [if_neg hB]
 calc
   _=∑i∈I,if B⊆support i then (θ^B.card)⁻¹ else 0:=
     Finset.sum_congr rfl HT
   _=∑_i∈I.filter (fun i=>B⊆support i),(θ^B.card)⁻¹:=by
     rw [Finset.sum_filter]
   _=((I.filter (fun i=>B⊆support i)).card:ℝ)*(θ^B.card)⁻¹:=by
     simp [nsmul_eq_mul]
   _=_:=mul_comm _ _
end ND
section CW
variable{G:Type*}[AddCommGroup G][DecidableEq G]
def lR (X:Finset G)(rW:G->Finset (Finset G)):
  Finset (G × Finset G):=
 X.biUnion (fun x=>(rW x).image (fun Q=>(x,Q)))
theorem ML {G:Type*}[AddCommGroup G][DecidableEq G]{X:Finset G}{rW:G->Finset (Finset G)}
   {x:G}{Q:Finset G}:
   (x,Q)∈lR X rW↔x∈X/\Q∈rW x:=by
 constructor
 · intro h
   rcases Finset.mem_biUnion.mp h with ⟨y,hy,hQ⟩
   rcases Finset.mem_image.mp hQ with ⟨R,hR,heq⟩
   cases heq
   exact ⟨hy,hR⟩
 · rintro ⟨hx,hQ⟩
   exact Finset.mem_biUnion.mpr ⟨x,hx,
     Finset.mem_image.mpr ⟨Q,hQ,rfl⟩⟩
theorem cR {G:Type*}[AddCommGroup G][DecidableEq G](X:Finset G)(rW:G->Finset (Finset G)):
  (lR X rW).card=∑x∈X,(rW x).card:=by
 have Hj:(X:Set G).PairwiseDisjoint
   (fun x=>(rW x).image (fun Q=>(x,Q))):=by
  intro x Hx y _hy HY
  apply Finset.disjoint_left.mpr
  intro p HX Hy
  rcases Finset.mem_image.mp HX with ⟨Q,_hQ,Hq⟩
  rcases Finset.mem_image.mp Hy with ⟨R,_hR,Hr⟩
  exact HY (congrArg Prod.fst (Hq.trans Hr.symm))
 rw [lR,Finset.card_biUnion Hj]
 apply Finset.sum_congr rfl
 intro x Hx
 exact Finset.card_image_of_injective _
  (fun Q R h=>(Prod.mk.inj h).2)
theorem Fl (X:Finset G)(rW:G->Finset (Finset G))
  (P:G × Finset G->Prop)[DecidablePred P]:
  (lR X rW).filter P=
   lR X (fun x=>(rW x).filter (fun Q=>P (x,Q))):=by
 ext ⟨x,Q⟩
 simp [ML,and_assoc]
def ch (X:Finset G)(W:G->Finset G)(d:ℕ):
  Finset (G × Finset G):=
 lR X (fun x=>(W x).powersetCard d)
theorem Mm{X:Finset G}{W:G->Finset G}
  {d:ℕ}{i:G × Finset G}:
  i∈ch X W d↔i.1∈X/\i.2⊆W i.1/\i.2.card=d:=by
 rcases i with⟨x,Q⟩
 simp[ch,ML]
theorem ccS{X:Finset G}{W:G->Finset G}{d M:ℕ}
  (hM:∀ x∈X,(W x).card=M):
  (ch X W d).card=X.card*M.choose d:=by
 rw[ch,cR]
 calc
  _=∑_x∈X,M.choose d:=by
   apply Finset.sum_congr rfl
   intro x hx
   rw[Finset.card_powersetCard,hM x hx]
  _=_:=by simp
theorem CE {G:Type*}[AddCommGroup G][DecidableEq G](W B:Finset G)(d:ℕ)(hBd:B.card<=d):
   ((W.powersetCard d).filter (fun Q=>B⊆Q)).card=
     if B⊆W then (W.card-B.card).choose (d-B.card) else 0:=by
 by_cases Hw:B⊆W
 · rw [if_pos Hw]
   exact Finset.card_filter_powersetCard_subset B W d Hw hBd
 · rw [if_neg Hw]
   apply Finset.card_eq_zero.mpr
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro Q hQ
   obtain ⟨Hq,BQ⟩:=Finset.mem_filter.mp hQ
   exact Hw (BQ.trans (Finset.mem_powersetCard.mp Hq).1)
theorem cx {X:Finset G}{W:G->Finset G}
  {d M:ℕ}(hM:∀ x∈X,(W x).card=M)
  (B:Finset G)(hBd:B.card<=d):
  ((ch X W d).filter (fun i=>B⊆i.2)).card=
   (X.filter (fun x=>B⊆W x)).card*(M-B.card).choose (d-B.card):=by
 rw [ch,Fl,cR]
 calc
  _=∑x∈X,if B⊆W x then (M-B.card).choose (d-B.card) else 0:=by
   apply Finset.sum_congr rfl
   intro x hx
   rw [CE (W x) B d hBd,hM x hx]
  _=∑_x∈X.filter (fun x=>B⊆W x),
    (M-B.card).choose (d-B.card):=by rw [Finset.sum_filter]
  _=_:=by simp
theorem cRC {A X B:Finset G}{W:G->Finset G}
   (hA:∀ x∈X,∀ t∈W x,x-t∈A){t:G}(ht:t∈B):
   (X.filter (fun x=>B⊆W x)).card<=A.card:=by
 apply Finset.card_le_card_of_injOn (fun x=>x-t)
 · intro x hx
   obtain ⟨Hx,Hw⟩:=Finset.mem_filter.mp hx
   exact hA x Hx t (Hw ht)
 · intro x _hx y Hy HX
   exact sub_left_inj.mp HX
theorem crc {A X B:Finset G}{W:G->Finset G}
  {J:ℕ}(hA:∀ x∈X,∀ t∈W x,x-t∈A)
  (hJ:∀ t q:G,t≠q->
   (X.filter (fun x=>x-t∈A/\x-q∈A)).card<=J)
  (hB:2<=B.card):
  (X.filter (fun x=>B⊆W x)).card<=J:=by
 obtain ⟨t,ht,q,hq,Ht⟩:=Finset.one_lt_card.mp (by omega:1<B.card)
 calc
  _<=(X.filter (fun x=>x-t∈A/\x-q∈A)).card:=by
   apply Finset.card_le_card
   intro x hx
   obtain ⟨Hx,Hw⟩:=Finset.mem_filter.mp hx
   exact Finset.mem_filter.mpr
    ⟨Hx,hA x Hx t (Hw ht),hA x Hx q (Hw hq)⟩
  _<=_:=hJ t q Ht
noncomputable def cB
  (a J M d NI:ℕ)(θ:ℝ)(j:ℕ):ℝ:=
 if j=0 then NI else
  if j<=d then (θ^j)⁻¹*
   (((if j=1 then a else J)*(M-j).choose (d-j):ℕ):ℝ)
  else 0
theorem cD(a J M d NI j:ℕ){θ:ℝ}
  (Ht:0<=θ):0<=cB a J M d NI θ j:=by
 unfold cB
 split_ifs<;>positivity
theorem cSD(a J M d NI j:ℕ)(θ:ℝ)
  (hj:d<j):cB a J M d NI θ j=0:=by
 simp[cB,show j≠0 by omega,show ¬ j<=d by omega]
theorem De [Fintype G]
   {A X:Finset G} {W:G->Finset G} {I:Finset (G × Finset G)}
   {d M J:ℕ} (hI:I⊆ch X W d)
   (hM:∀ x∈X,(W x).card=M)
   (hA:∀ x∈X,∀ t∈W x,x - t∈A)
   (hJ:CM.NB A J)
   (B:Finset G) {θ:ℝ} (Ht:0<θ):
   RM.sD I (fun i=>i.2) (fun _=>(θ^d)⁻¹) θ B<=
     cB A.card J M d I.card θ B.card:=by
 have hd (i) (hi:i∈I):i.2.card=d:=(Mm.mp (hI hi)).2.2
 rw [NC I _ d θ hd Ht.ne']
 by_cases h₀:B.card=0
 · simp [Finset.card_eq_zero.mp h₀,cB]
 by_cases hb:B.card<=d
 · simp only [cB,if_neg h₀,if_pos hb]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   apply Nat.cast_le.mpr
   apply (Finset.card_le_card (Finset.filter_subset_filter (fun i:G × Finset G=>B⊆i.2) hI)).trans
   rw [cx hM B hb]
   apply Nat.mul_le_mul_right
   split_ifs with h₁
   · obtain ⟨t,ht⟩:=Finset.card_pos.mp (by omega:0<B.card)
     exact cRC hA ht
   · exact crc hA
       (fun _ _ h=>CM.Fc hJ X h) (by omega)
 · have empty:I.filter (fun i=>B⊆i.2)=∅:=by
     apply Finset.eq_empty_iff_forall_notMem.mpr
     intro i hi
     obtain ⟨hi,hs⟩:=Finset.mem_filter.mp hi
     exact hb ((Finset.card_le_card hs).trans_eq (hd i hi))
   simp [empty,cB,h₀,hb]
end CW
end GS.RS
end
section
namespace GS.RS
open scoped BigOperators Pointwise
section AT
variable{G:Type*}[AddCommGroup G][DecidableEq G]
def iS (x:G)(Q:Finset G):Finset G:=
 Q.image (fun t=>x-t)
theorem miS{x u:G}{Q:Finset G}:
  u∈iS x Q↔∃ t∈Q,x-t=u:=by
 simp[iS]
theorem mIS{x u:G}{Q:Finset G}:
   u∈iS x Q↔x-u∈Q:=by
 rw[miS]
 constructor
 · rintro⟨t,ht,rfl⟩
   simpa using ht
 · intro ht
   exact⟨x-u,ht,by simp⟩
theorem iI{x:G}{Q B:Finset G}:
  iS x Q⊆B↔∀ t∈Q,x-t∈B:=by
 exact Finset.image_subset_iff
theorem cI(x:G)(Q:Finset G):
  (iS x Q).card=Q.card:=by
 apply Finset.card_image_of_injective
 intro a b hab
 exact sub_right_inj.mp hab
def Fr (T D:Finset G)(x:G)(Q:Finset G):Finset G:=
 T.filter (fun v=>∃ t∈Q,v - (x-t)∈D)
theorem MF{T D Q:Finset G}{x v:G}:
  v∈Fr T D x Q↔
   v∈T/\∃ t∈Q,v -(x-t)∈D:=by
 simp[Fr]
theorem FB(T D:Finset G)(x:G)(Q:Finset G):
  Fr T D x Q⊆T:=by
 exact Finset.filter_subset _ _
theorem Fb (T D:Finset G)(x:G)(Q:Finset G):
  Fr T D x Q=
   Q.biUnion (fun t=>T.filter (fun v=>v - (x-t)∈D)):=by
 ext v
 simp only [MF,Finset.mem_biUnion,Finset.mem_filter]
 aesop
theorem cfS {T D Q:Finset G} {x:G} {R:ℝ}
  (hR:∀ t∈Q,((T.filter (fun v=>v - (x - t)∈D)).card:ℝ)<=R):
  ((Fr T D x Q).card:ℝ)<=(Q.card:ℝ)*R:=by
 rw [Fb]
 have Hr:=Finset.card_biUnion_le
  (s:=Q) (t:=fun t=>T.filter (fun v=>v - (x - t)∈D))
 have hcast:
   ((Q.biUnion (fun t=>T.filter (fun v=>v - (x - t)∈D))).card:ℝ)<=
    ∑ t∈Q,((T.filter (fun v=>v - (x - t)∈D)).card:ℝ):=by
  exact_mod_cast Hr
 calc
  _<=∑ t∈Q,((T.filter (fun v=>v - (x - t)∈D)).card:ℝ):=hcast
  _<=∑ _t∈Q,R:=Finset.sum_le_sum hR
  _=_:=by simp [nsmul_eq_mul]
theorem Mi
   {A E0 S D:Finset G}{u:G}(hu:u∈A):
   u∈pI A E0 S D↔
     u∈E0\/∃ s∈S,s-u∈D:=by
 constructor
 · intro h
   rcases Finset.mem_union.mp h with hE0 | hAS
   · exact Or.inl hE0
   · rcases Finset.mem_sub.mp (Finset.mem_inter.mp hAS).2 with
       ⟨s,hs,d,hd,heq⟩
     refine Or.inr ⟨s,hs,?_⟩
     have hsd:s-u=d:=by rw [←heq];abel
     simpa only [hsd] using hd
 · rintro (hE0 | ⟨s,hs,hsD⟩)
   · exact Finset.mem_union.mpr (Or.inl hE0)
   · apply Finset.mem_union.mpr
     apply Or.inr
     exact Finset.mem_inter.mpr
       ⟨hu,Finset.mem_sub.mpr ⟨s,hs,s-u,hsD,by abel⟩⟩
theorem fa {A E0 T S D:Finset G}{u:G}
   (Ht:S⊆T)(Hu:u∈A)(he0:u∉E0):
   u∉pI A E0 S D↔
     Disjoint (RG.oS T D u) S:=by
 constructor
 · intro Hr
   apply Finset.disjoint_left.mpr
   intro q Hv Hq
   apply Hr
   apply (Mi Hu).mpr
   exact Or.inr ⟨q,Hq,(Finset.mem_filter.mp Hv).2⟩
 · intro Hj huP
   rcases (Mi Hu).mp huP with HU | ⟨q,Hq,HQ⟩
   · exact he0 HU
   · have Hv:q∈RG.oS T D u:=
       Finset.mem_filter.mpr ⟨Ht Hq,HQ⟩
     exact Finset.disjoint_left.mp Hj Hv Hq
theorem RQ (B S:Finset G)(x:G)(d:ℕ):
   (S.powersetCard d).filter (fun Q=>iS x Q⊆B)=
     (S.filter (fun t=>x-t∈B)).powersetCard d:=by
 ext Q
 simp only [Finset.mem_filter,Finset.mem_powersetCard]
 constructor
 · rintro ⟨⟨Hq,Hr⟩,hB⟩
   refine ⟨?_,Hr⟩
   intro t ht
   exact Finset.mem_filter.mpr
     ⟨Hq ht,iI.mp hB t ht⟩
 · rintro ⟨hQ,Hr⟩
   refine ⟨⟨?_,Hr⟩,iI.mpr ?_⟩
   · intro t ht
     exact (Finset.mem_filter.mp (hQ ht)).1
   · intro t ht
     exact (Finset.mem_filter.mp (hQ ht)).2
theorem cRS (B S:Finset G)(x:G)(d:ℕ):
  ((S.powersetCard d).filter (fun Q=>iS x Q⊆B)).card=
   (rC B S x).choose d:=by
 rw [RQ,Finset.card_powersetCard]
 rfl
variable[Fintype G]
def fF (S:Finset G)(d:ℕ):Finset (G × Finset G):=
 Finset.univ ×ˢ (S.powersetCard d)
theorem MA{G:Type*}[AddCommGroup G][DecidableEq G][Fintype G]{S Q:Finset G}{d:ℕ}{x:G}:
  (x,Q)∈fF S d↔Q⊆S/\Q.card=d:=by
 simp[fF]
theorem Ft{S:Finset G}{d:ℕ}{i:G × Finset G}
  (hi:i∈fF S d):
  (iS i.1 i.2).card=d:=by
 rw[cI]
 exact(MA.mp hi).2
theorem cY{G:Type*}[AddCommGroup G][DecidableEq G][Fintype G](S:Finset G)(d:ℕ):
  (fF S d).card=Fintype.card G*S.card.choose d:=by
 simp[fF]
theorem ft (B S:Finset G) (d:ℕ) (w:ℝ):
  cS (fF S d)
    (fun i=>iS i.1 i.2) (fun _=>w) B=
   w*∑ x:G,((rC B S x).choose d:ℝ):=by
 classical
 have Hr (x:G):
   (∑ Q∈S.powersetCard d,if iS x Q⊆B then w else 0)=
    ((rC B S x).choose d:ℝ)*w:=by
  calc
   _=∑ _Q∈(S.powersetCard d).filter (fun Q=>iS x Q⊆B),w:=by
    rw [Finset.sum_filter]
   _=(((S.powersetCard d).filter
     (fun Q=>iS x Q⊆B)).card:ℝ)*w:=by
    simp [nsmul_eq_mul]
   _=_:=by rw [cRS]
 unfold cS fF
 rw [Finset.sum_product]
 simp_rw [Hr]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro x Hx
 exact mul_comm _ _
end AT
section SSM
variable{V ι:Type*}[DecidableEq V][DecidableEq ι]
noncomputable def St(θ:ℝ)(d:ℕ)
  (Q An S:Finset V):ℝ:=
 if Q⊆S/\Disjoint An S then(θ^d)⁻¹ else 0
noncomputable def sA (I:Finset ι)
  (positive An:ι->Finset V) (d:ℕ) (θ:ℝ) (S:Finset V):ℝ:=
 ∑ i∈I,St θ d (positive i) (An i) S
theorem msa {T Q An:Finset V}{d:ℕ}{θ:ℝ}
  (Hq:Q⊆T)(Hv:An⊆T)(QV:Disjoint Q An)
  (Hr:Q.card=d)(Ht:θ≠0):
  bm T θ (St θ d Q An)=
   (1-θ)^An.card:=by
 calc
  _=(θ^d)⁻¹*bm T θ
    (fun S=>if Q⊆S/\Disjoint An S then 1 else 0):=by
   rw [←SP.BM]
   apply SP.bc
   intro S hhS
   by_cases h:Q⊆S/\Disjoint An S<;>simp [St,h]
  _=(θ^d)⁻¹*(θ^Q.card*(1-θ)^An.card):=by
   rw [SP.bB Hq Hv QV]
  _=_:=by
   rw [Hr,←mul_assoc]
   simp [pow_ne_zero d Ht]
theorem msA {ι:Type*} [DecidableEq ι] (T:Finset V) (I:Finset ι)
  (positive An:ι->Finset V) (d:ℕ) (θ:ℝ)
  (hvalid:∀ i∈I,positive i⊆T/\An i⊆T/\
   Disjoint (positive i) (An i)/\(positive i).card=d)
  (Ht:θ≠0):
  bm T θ
    (fun S=>∑ i∈I,St θ d (positive i) (An i) S)=
   ∑ i∈I,(1 - θ)^(An i).card:=by
 rw [SP.bs]
 apply Finset.sum_congr rfl
 intro i hi
 obtain ⟨hp,ha,hpa,hd⟩:=hvalid i hi
 exact msa hp ha hpa hd Ht
theorem MW (T:Finset V) (I:Finset ι)
  (positive An:ι->Finset V) (d:ℕ) (R θ:ℝ)
  (hvalid:∀ i∈I,positive i⊆T/\An i⊆T/\
   Disjoint (positive i) (An i)/\(positive i).card=d)
  (hR:∀ i∈I,((An i).card:ℝ)<=R)
  (Ht:0<θ) (hT1:θ<=1):
  (I.card:ℝ)*(1 - R*θ)<=
   bm T θ
    (fun S=>∑ i∈I,St θ d (positive i) (An i) S):=by
 rw [msA T I positive An d θ hvalid (ne_of_gt Ht)]
 calc
  _=∑ _i∈I,(1 - R*θ):=by simp [nsmul_eq_mul,mul_sub]
  _<=∑ i∈I,(1 - θ)^(An i).card:=by
   apply Finset.sum_le_sum
   intro i hi
   have hp:1 - ((An i).card:ℝ)*θ<=
     (1 - θ)^(An i).card:=by
    have h:=one_add_mul_le_pow (a:=-θ) (by linarith) (An i).card
    simpa only [mul_neg,sub_eq_add_neg] using h
   have Hr:=mul_le_mul_of_nonneg_right (hR i hi) (le_of_lt Ht)
   linarith
end SSM
section CO
variable{V ι:Type*}[DecidableEq V][DecidableEq ι]
open SP RM
open scoped Classical
theorem sas {ι:Type*}[DecidableEq ι](I:Finset ι)
  (positive An:ι->Finset V)(d:ℕ){θ:ℝ}
  (Ht:0<=θ)(S:Finset V):
  0<=sA I positive An d θ S:=by
 apply Finset.sum_nonneg
 intro i _hi
 unfold St
 split_ifs
 · exact inv_nonneg.mpr (pow_nonneg Ht d)
 · exact le_rfl
theorem sAS {ι:Type*}[DecidableEq ι](I:Finset ι)
   (positive An:ι->Finset V)(d:ℕ){θ:ℝ}
   (Ht:0<=θ)(S:Finset V):
   sA I positive An d θ S<=
     cS I positive (fun _=>(θ^d)⁻¹) S:=by
 classical
 unfold sA cS
 apply Finset.sum_le_sum
 intro i _hi
 by_cases hp:positive i⊆S
 · by_cases ha:Disjoint (An i) S
   · simp [St,hp,ha]
   · simp [St,hp,ha,inv_nonneg.mpr (pow_nonneg Ht d)]
 · simp [St,hp]
theorem SQ
  (T:Finset V)(I:Finset ι)(positive An:ι->Finset V)
  (d:ℕ){θ:ℝ}(Ht:0<=θ)(hT1:θ<=1)
  (IT:∀ i∈I,positive i⊆T)
  (Hr:∀ i∈I,(positive i).card<=d)
  (μ:ℕ->ℝ)(HU:∀ j,0<=μ j)
  (HR:∀ j,d<j->μ j=0)
  (Hu:∀ B,sD I positive (fun _=>(θ^d)⁻¹) θ B<=μ B.card):
  bm T θ
    (fun S=>(sA I positive An d θ S)^2)<=
   (∑j∈Finset.range (d+1),((d*2).choose j:ℝ)*μ j)^2:=by
 calc
  _<=bm T θ
    (fun S=>(cS I positive (fun _=>(θ^d)⁻¹) S)^2):=by
   apply Bm T Ht hT1
   intro S _hS
   exact pow_le_pow_left₀
    (sas I positive An d Ht S)
    (sAS I positive An d Ht S) 2
  _<=_:=Rl T I positive (fun _=>(θ^d)⁻¹)
   IT Ht (fun _i _hi=>inv_nonneg.mpr (pow_nonneg Ht d))
   d 2 (by omega) Hr μ HU HR Hu
theorem MS (T:Finset V)(θ a:ℝ)
  (f:Finset V->ℝ):
  bm T θ (fun S=>(f S-a)^2)=
   bm T θ (fun S=>(f S)^2) -
    2*a*bm T θ f+a^2:=by
 calc
  _=bm T θ
    (fun S=>(f S)^2+(-2*a)*f S+a^2):=by
   apply bc
   intro S _hS
   ring
  _=_:=by
   rw [ba,ba,BM,
    Bc]
   ring
theorem mSA
  (T:Finset V) (I:Finset ι) (positive An:ι->Finset V)
  (d:ℕ) (R:ℝ) {θ:ℝ} (Ht:0<θ) (hT1:θ<=1)
  (hvalid:∀ i∈I,positive i⊆T/\An i⊆T/\
   Disjoint (positive i) (An i)/\(positive i).card=d)
  (hR:∀ i∈I,((An i).card:ℝ)<=R)
  (μ:ℕ->ℝ) (HU:∀ j,0<=μ j)
  (HR:∀ j,d<j->μ j=0)
  (Hu:∀ B,sD I positive (fun _=>(θ^d)⁻¹) θ B<=μ B.card):
  bm T θ
    (fun S=>(sA I positive An d θ S - (I.card:ℝ))^2)<=
   (∑ j∈Finset.range (d+1),((d*2).choose j:ℝ)*μ j)^2 -
    (I.card:ℝ)^2+2*(I.card:ℝ)^2*R*θ:=by
 have Hr:(I.card:ℝ)*(1 - R*θ)<=
   bm T θ (sA I positive An d θ):=
  MW T I positive An d R θ hvalid hR Ht hT1
 have Hn:=SQ T I positive An d
  (le_of_lt Ht) hT1 (fun i hi=>(hvalid i hi).1)
  (fun i hi=>le_of_eq (hvalid i hi).2.2.2) μ HU HR Hu
 rw [MS]
 have hca:(0:ℝ)<=I.card:=Nat.cast_nonneg _
 have HT:=mul_le_mul_of_nonneg_left Hr (by positivity:0<=2*(I.card:ℝ))
 nlinarith
theorem Sm (T:Finset V){θ:ℝ}
  (Ht:0<=θ)(hT1:θ<=1)(f:Finset V->ℝ)(t:ℝ)
  (hf:∀ S,S⊆T->0<=f S):
  t*bm T θ (fun S=>if t<f S then 1 else 0)<=
   bm T θ f:=by
 have Hn:∀ S,S⊆T->
   t*(if t<f S then 1 else 0)<=f S:=by
  intro S hS
  by_cases ht:t<f S
  · simpa only [if_pos ht,mul_one] using le_of_lt ht
  · simpa only [if_neg ht,mul_zero] using hf S hS
 have hm:=Bm T Ht hT1 Hn
 rwa [BM] at hm
theorem tA {ι:Type*}[DecidableEq ι]
  (T:Finset V)(I:Finset ι)(support:ι->Finset V)(weight:ι->ℝ)
  {θ t:ℝ}(Ht:0<=θ)(hT1:θ<=1)(ht:0<t)
  (IT:∀ i∈I,support i⊆T)(hw:∀ i∈I,0<=weight i)
  (d q:ℕ)(hq:1<=q)(hd:∀ i∈I,(support i).card<=d)
  (μ:ℕ->ℝ)(HU:∀ j,0<=μ j)
  (Hr:∀ j,d<j->μ j=0)
  (Hu:∀ B,sD I support weight θ B<=μ B.card):
  bm T θ
    (fun S=>if t<cS I support weight S then 1 else 0)<=
   ((∑j∈Finset.range (d+1),((d*q).choose j:ℝ)*μ j)/t)^q:=by
 have Hn (S:Finset V):0<=cS I support weight S:=by
  unfold cS
  apply Finset.sum_nonneg
  intro i hi
  split_ifs
  · exact hw i hi
  · exact le_rfl
 have HN:∀ S,S⊆T->
   t^q*(if t<cS I support weight S then 1 else 0)<=
    (cS I support weight S)^q:=by
  intro S _hS
  by_cases h:t<cS I support weight S
  · simpa only [if_pos h,mul_one] using pow_le_pow_left₀ ht.le h.le q
  · simpa only [if_neg h,mul_zero] using pow_nonneg (Hn S) q
 have hm:=Bm T Ht hT1 HN
 rw [BM] at hm
 have hr:=Rl T I support weight IT Ht hw d q hq hd
  μ HU Hr Hu
 have hm':=le_trans hm hr
 rw [div_pow]
 apply (le_div_iff₀ (pow_pos ht q)).mpr
 simpa only [mul_comm] using hm'
theorem MN (T:Finset V)(θ:ℝ):
  bm T θ (fun S=>(S.card:ℝ))=(T.card:ℝ)*θ:=by
 have Hr (S:Finset V)(Ht:S⊆T):
   (S.card:ℝ)=∑t∈T,if ({t}:Finset V)⊆S then 1 else 0:=by
  have HT:T.filter (fun t=>t∈S)=S:=by
   ext t
   simp only [Finset.mem_filter]
   exact ⟨fun h=>h.2,fun h=>⟨Ht h,h⟩⟩
  symm
  simp only [Finset.singleton_subset_iff]
  rw [←Finset.sum_filter,HT]
  simp
 calc
  _=bm T θ
    (fun S=>∑t∈T,if ({t}:Finset V)⊆S then 1 else 0):=
   bc T θ Hr
  _=∑t∈T,
    bm T θ (fun S=>if ({t}:Finset V)⊆S then 1 else 0):=
   bs T θ T _
  _=∑_t∈T,θ:=by
   apply Finset.sum_congr rfl
   intro t ht
   simpa using Bs (Finset.singleton_subset_iff.mpr ht) θ
  _=_:=by simp [nsmul_eq_mul]
theorem gA (T:Finset V){θ a t:ℝ}
   (hθ:0<=θ)(hT1:θ<=1)(HT:t<=a)(f:Finset V->ℝ):
   (a-t)^2*bm T θ (fun S=>if f S<t then 1 else 0)<=
     bm T θ (fun S=>(f S-a)^2):=by
 have Hn:∀ S,S⊆T->
     (a-t)^2*(if f S<t then 1 else 0)<=(f S-a)^2:=by
   intro S _hS
   by_cases h:f S<t
   · rw [if_pos h,mul_one]
     have hga:0<=a-t:=sub_nonneg.mpr HT
     have Ht:a-t<=a-f S:=by linarith
     have hp:=pow_le_pow_left₀ hga Ht 2
     nlinarith
   · rw [if_neg h,mul_zero]
     exact sq_nonneg _
 have hm:=Bm T hθ hT1 Hn
 simpa only [BM] using hm
end CO
section AS
variable{G:Type*}[AddCommGroup G][DecidableEq G]
open RG
theorem tT [Fintype G]
   {A W T D:Finset G} {x:G} {d:ℕ}
   (hd:2<=d) (WT:W⊆T) (Hw:∀ t∈W,x - t∈A)
   (Hx:x∉lT A T D) (HX:x∉wT A T D):
   2*((W.powersetCard d).filter
       (fun Q=>¬ Disjoint Q (Fr T D x Q))).card<=
     W.card*(W.card - 2).choose (d - 2):=by
 classical
 let bd:=(W.powersetCard d).filter (fun Q=>¬ Disjoint Q (Fr T D x Q))
 let ts (t:G) (Q:Finset G):=t∈Q/\∃ q∈Q,IA D x q t
 have unique {t q r:G} (ht:t∈W) (hq:q∈W) (hr:r∈W):=
   uo HX (WT ht) (Hw t ht) (WT hq)
     (Hw q hq) (WT hr) (Hw r hr)
 have two (Q:Finset G) (hQ:Q∈bd):2<=(W.filter (fun t=>ts t Q)).card:=by
   obtain ⟨Hr,hba⟩:=Finset.mem_filter.mp hQ
   have HB:=(Finset.mem_powersetCard.mp Hr).1
   obtain ⟨q,hq,Hq⟩:=Finset.not_disjoint_iff.mp hba
   obtain ⟨_,t,ht,h⟩:=MF.mp Hq
   have rel:IA D x q t:=by
     rwa [IA,← show q - (x - t)=q+t - x by abel]
   have diff:q≠t:=by
     rintro rfl
     exact nm Hx (WT (HB hq)) (Hw q (HB hq)) rel
   exact Finset.one_lt_card.mpr ⟨q,Finset.mem_filter.mpr
     ⟨HB hq,hq,t,ht,(ic D x q t).mp rel⟩,
     t,Finset.mem_filter.mpr ⟨HB ht,ht,q,hq,rel⟩,diff⟩
 have fiber (t:G) (ht:t∈W):
     (bd.filter (ts t)).card<=(W.card - 2).choose (d - 2):=by
   by_cases h:∃ q∈W,IA D x q t
   · obtain ⟨q,hq,ha⟩:=h
     have HQ:q≠t:=by
       rintro rfl
       exact nm Hx (WT hq) (Hw q hq) ha
     have hs:({q,t}:Finset G)⊆W:=Finset.insert_subset hq (Finset.singleton_subset_iff.mpr ht)
     have hc:({q,t}:Finset G).card=2:=by simp [HQ]
     have bound:=Finset.card_filter_powersetCard_subset {q,t} W d hs (hc ▸ hd)
     rw [hc] at bound
     rw [← bound]
     apply Finset.card_le_card
     intro Q hQ
     obtain ⟨hb,Ht,r,hr,HR⟩:=Finset.mem_filter.mp hQ
     have Hr:=(Finset.mem_filter.mp hb).1
     have eq:=unique ht ((Finset.mem_powersetCard.mp Hr).1 hr) hq HR ha
     exact Finset.mem_filter.mpr ⟨Hr,Finset.insert_subset (eq ▸ hr) (Finset.singleton_subset_iff.mpr Ht)⟩
   · suffices bd.filter (ts t)=∅ by simp [this]
     apply Finset.eq_empty_iff_forall_notMem.mpr
     intro Q hQ
     obtain ⟨hb,_,q,hq,ha⟩:=Finset.mem_filter.mp hQ
     exact h ⟨q,(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb).1).1 hq,ha⟩
 calc
   2*bd.card=∑ _∈bd,2:=by simp [Nat.mul_comm]
   _<=∑ Q∈bd,(W.filter (fun t=>ts t Q)).card:=Finset.sum_le_sum two
   _=∑ t∈W,(bd.filter (ts t)).card:=by
     simp only [Finset.card_filter]
     rw [Finset.sum_comm]
   _<=∑ _∈W,(W.card - 2).choose (d - 2):=Finset.sum_le_sum fiber
   _=_:=by simp
end AS
section VS
variable{G:Type*}[AddCommGroup G][DecidableEq G]
open RG
def vS (T D X:Finset G)(W:G->Finset G)(d:ℕ):
  Finset (G × Finset G):=
 (ch X W d).filter
  (fun i=>Disjoint i.2 (Fr T D i.1 i.2))
theorem mv {T D X:Finset G}{W:G->Finset G}
  {d:ℕ}{i:G × Finset G}:
  i∈vS T D X W d↔
   i∈ch X W d/\Disjoint i.2 (Fr T D i.1 i.2):=by
 exact Finset.mem_filter
theorem vs(T D X:Finset G)(W:G->Finset G)(d:ℕ):
 vS T D X W d⊆ch X W d:=Finset.filter_subset _ _
theorem vd {T D X:Finset G}{W:G->Finset G}
  {d:ℕ}(Hw:∀ x∈X,W x⊆T):
  ∀ i∈vS T D X W d,i.2⊆T/\
   Fr T D i.1 i.2⊆T/\
   Disjoint i.2 (Fr T D i.1 i.2)/\i.2.card=d:=by
 intro i hi
 have hi':=mv.mp hi
 have Hr:=Mm.mp hi'.1
 exact ⟨Hr.2.1.trans (Hw i.1 Hr.1),FB T D i.1 i.2,
  hi'.2,Hr.2.2⟩
theorem vB {T D X:Finset G}
  {W:G->Finset G} {d:ℕ} {R:ℝ}
  (hR:∀ x∈X,∀ t∈W x,((oS T D (x - t)).card:ℝ)<=R):
  ∀ i∈vS T D X W d,
   ((Fr T D i.1 i.2).card:ℝ)<=(d:ℝ)*R:=by
 intro i hi
 have Hr:=Mm.mp (mv.mp hi).1
 have hb:=cfS
  (T:=T) (D:=D) (Q:=i.2) (x:=i.1)
  (fun t ht=>hR i.1 Hr.1 t (Hr.2.1 ht))
 simpa only [Hr.2.2] using hb
variable[Fintype G]
theorem tL
  {A T D X:Finset G} {W:G->Finset G} {d M:ℕ}
  (hd:2<=d) (hM:∀ x∈X,(W x).card=M)
  (WT:∀ x∈X,W x⊆T)
  (Hw:∀ x∈X,∀ t∈W x,x - t∈A)
  (hLO:∀ x∈X,x∉lT A T D)
  (HW:∀ x∈X,x∉wT A T D):
  2*((ch X W d).filter
   (fun i=>¬ Disjoint i.2 (Fr T D i.1 i.2))).card<=
    X.card*M*(M - 2).choose (d - 2):=by
 rw [ch,Fl,cR,Finset.mul_sum]
 calc
  _<=∑ _x∈X,M*(M - 2).choose (d - 2):=by
   apply Finset.sum_le_sum
   intro x hx
   have h:=tT hd (WT x hx)
    (Hw x hx) (hLO x hx) (HW x hx)
   simpa only [hM x hx] using h
  _=_:=by simp [Nat.mul_assoc]
theorem vb
  {A T D X:Finset G}{W:G->Finset G}{d M:ℕ}
  (hd:2<=d)(hM:∀ x∈X,(W x).card=M)
  (WT:∀ x∈X,W x⊆T)
  (Hw:∀ x∈X,∀ t∈W x,x-t∈A)
  (hLO:∀ x∈X,x∉lT A T D)
  (HW:∀ x∈X,x∉wT A T D):
  2*(X.card*M.choose d)<=
   2*(vS T D X W d).card+
    X.card*M*(M-2).choose (d-2):=by
 have Hr:=Finset.card_filter_add_card_filter_not
  (s:=ch X W d)
  (fun i=>Disjoint i.2 (Fr T D i.1 i.2))
 have HB:=tL hd hM WT Hw hLO HW
 have Ht:=ccS (d:=d) hM
 change (vS T D X W d).card+
  ((ch X W d).filter
   (fun i=>¬ Disjoint i.2 (Fr T D i.1 i.2))).card=
  (ch X W d).card at Hr
 nlinarith
theorem vq
  {A T D X:Finset G}{W:G->Finset G}{d M:ℕ}
  (hd:2<=d)(hM:∀ x∈X,(W x).card=M)
  (WT:∀ x∈X,W x⊆T)
  (Hw:∀ x∈X,∀ t∈W x,x-t∈A)
  (hLO:∀ x∈X,x∉lT A T D)
  (HW:∀ x∈X,x∉wT A T D)
  (hsm:2*M*(M-2).choose (d-2)<=M.choose d):
  3*(X.card*M.choose d)<=4*(vS T D X W d).card:=by
 have hbound:=vb hd hM WT Hw hLO HW
 have hSM:=Nat.mul_le_mul_left X.card hsm
 nlinarith
theorem vl
   {A T D X:Finset G} {W:G->Finset G} {d M J:ℕ} {R θ:ℝ}
   (hM:∀ x∈X,(W x).card=M)
   (WT:∀ x∈X,W x⊆T)
   (Hw:∀ x∈X,∀ t∈W x,x - t∈A)
   (hJ:CM.NB A J)
   (hR:∀ x∈X,∀ t∈W x,((oS T D (x - t)).card:ℝ)<=R)
   (Ht:0<θ) (hT1:θ<=1):
   let I:=vS T D X W d
   let μ:=cB A.card J M d I.card θ
   bm T θ (fun S=>
       (sA I (fun i=>i.2)
         (fun i=>Fr T D i.1 i.2) d θ S - (I.card:ℝ))^2)<=
     (∑ j∈Finset.range (d+1),((d*2).choose j:ℝ)*μ j)^2 -
       (I.card:ℝ)^2+2*(I.card:ℝ)^2*((d:ℝ)*R)*θ:=by
 dsimp only
 apply mSA T (vS T D X W d)
   (fun i=>i.2) (fun i=>Fr T D i.1 i.2) d ((d:ℝ)*R)
   Ht hT1 (vd WT) (vB hR)
 · intro j
   exact cD _ _ _ _ _ _ Ht.le
 · intro j hj
   exact cSD _ _ _ _ _ _ _ hj
 · intro B
   exact De (vs T D X W d)
     hM Hw hJ B Ht
end VS
section SFS
variable{G:Type*}[AddCommGroup G][DecidableEq G]
def sf (T D X:Finset G)(W:G->Finset G)(d:ℕ)
  (S:Finset G):Finset (G × Finset G):=
 (vS T D X W d).filter
  (fun i=>i.2⊆S/\Disjoint (Fr T D i.1 i.2) S)
theorem mT {T D X S:Finset G}{W:G->Finset G}
  {d:ℕ}{i:G × Finset G}:
  i∈sf T D X W d S↔
   i∈vS T D X W d/\
    i.2⊆S/\Disjoint (Fr T D i.1 i.2) S:=by
 exact Finset.mem_filter
theorem sFS
  {A E0 T D X S:Finset G}{W:G->Finset G}{d:ℕ}
  (Ht:S⊆T)
  (Hn:∀ x∈X,∀ t∈W x,x-t∈A \ E0):
  ∀ i∈sf T D X W d S,
   iS i.1 i.2⊆A \ pI A E0 S D:=by
 intro i hi
 obtain ⟨hv,_,Hr⟩:=mT.mp hi
 have row:=Mm.mp (mv.mp hv).1
 apply iI.mpr
 intro t ht
 obtain ⟨ha,he⟩:=Finset.mem_sdiff.mp (Hn i.1 row.1 t (row.2.1 ht))
 refine Finset.mem_sdiff.mpr ⟨ha,fun hp=>?_⟩
 rcases (Mi ha).mp hp with h | ⟨s,hs,h⟩
 · exact he h
 · exact Finset.disjoint_left.mp Hr (MF.mpr ⟨Ht hs,t,ht,h⟩) hs
theorem sfs
  {A E0 T D X S:Finset G} {W:G->Finset G} {d:ℕ}
  (Ht:S⊆T)
  (Hn:∀ x∈X,∀ t∈W x,x - t∈A \ E0) (θ:ℝ):
  sA (vS T D X W d) (fun i=>i.2)
    (fun i=>Fr T D i.1 i.2) d θ S=
   cS (sf T D X W d S)
    (fun i=>iS i.1 i.2) (fun _=>(θ^d)⁻¹)
    (A \ pI A E0 S D):=by
 classical
 calc
  _=∑ _i∈sf T D X W d S,(θ^d)⁻¹:=by
   unfold sA sf
   rw [Finset.sum_filter]
   rfl
  _=_:=by
   unfold cS
   apply Finset.sum_congr rfl
   intro i hi
   exact (if_pos (sFS Ht Hn i hi)).symm
theorem Sfs [Fintype G]
  (T D X S:Finset G)(W:G->Finset G)(d:ℕ):
  sf T D X W d S⊆fF S d:=by
 intro i hi
 have hi':=mT.mp hi
 have Hr:=Mm.mp (mv.mp hi'.1).1
 exact MA.mpr ⟨hi'.2.1,Hr.2.2⟩
end SFS
section RRR
variable{G:Type*}[AddCommGroup G][DecidableEq G]
open RG
theorem rU (A E T:Finset G) (x:G):
  rC A T x<=
   rC (A \ E) T x+rC E T x:=by
 have HB:T.filter (fun t=>x - t∈A)⊆
   T.filter (fun t=>x - t∈A \ E)∪T.filter (fun t=>x - t∈E):=by
  intro t ht
  obtain ⟨Ht,HX⟩:=Finset.mem_filter.mp ht
  by_cases Hx:x - t∈E
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Ht,Hx⟩))
  · exact Finset.mem_union.mpr (Or.inl
    (Finset.mem_filter.mpr ⟨Ht,Finset.mem_sdiff.mpr ⟨HX,Hx⟩⟩))
 exact le_trans (Finset.card_le_card HB) (Finset.card_union_le _ _)
variable[Fintype G]
theorem clR {A E T X:Finset G}{M:ℕ}
  (Hr:∀ x∈X,2*M<=rC A T x):
  ((X.filter (fun x=>rC (A \ E) T x<M)).card)*M<=
   E.card*T.card:=by
 let bd:=X.filter (fun x=>rC (A \ E) T x<M)
 have HR:∀ x∈bd,M<=rC E T x:=by
  intro x hx
  have Hx:=Finset.mem_filter.mp hx
  have h₁:=Hr x Hx.1
  have h₂:=rU A E T x
  omega
 calc
  _=∑_x∈bd,M:=by simp [bd]
  _<=∑x∈bd,rC E T x:=Finset.sum_le_sum HR
  _<=∑x:G,rC E T x:=
   Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  _=_:=srC E T
theorem EW
  (A E T X Bad:Finset G) (M n:ℕ) (hM:0<M)
  (HR:∀ x∈X,2*M<=rC A T x)
  (hro:(n+Bad.card)*M+E.card*T.card<=X.card*M):
  ∃ X':Finset G,X'⊆X/\X'.card=n/\
   ∃ W:G->Finset G,∀ x∈X',x∉Bad/\W x⊆T/\
    (∀ t∈W x,x - t∈A \ E)/\(W x).card=M:=by
 classical
 let low:=X.filter (fun x=>rC (A \ E) T x<M)
 let high:=X.filter (fun x=>M<=rC (A \ E) T x)
 have Ht:high.card+low.card=X.card:=by
  simpa only [high,low,not_le] using
   Finset.card_filter_add_card_filter_not (s:=X) (p:=fun x=>M<=rC (A \ E) T x)
 have Hv:high.card<=(high \ Bad).card+Bad.card:=Finset.card_le_card_sdiff_add_card
 have hLO:low.card*M<=E.card*T.card:=clR HR
 have Hn:n*M<=(high \ Bad).card*M:=by
  nlinarith [Nat.mul_le_mul_right M Hv]
 obtain ⟨Y,hY,Hr⟩:=Finset.exists_subset_card_eq (Nat.le_of_mul_le_mul_right Hn hM)
 have rW (x) (hx:x∈Y):=Finset.exists_subset_card_eq
  ((Finset.mem_filter.mp (Finset.mem_sdiff.mp (hY hx)).1).2:
   M<=(T.filter (fun t=>x-t∈A \ E)).card)
 choose! W hW hM' using rW
 refine ⟨Y,hY.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _)),Hr,W,?_⟩
 intro x hx
 exact ⟨(Finset.mem_sdiff.mp (hY hx)).2,(hW x hx).trans (Finset.filter_subset _ _),
  fun t ht=>(Finset.mem_filter.mp (hW x hx ht)).2,hM' x hx⟩
end RRR
section DR
variable{ι V:Type*}[DecidableEq ι][DecidableEq V]
def sv (I:Finset ι)(support:ι->Finset V)
  (B:Finset V):Finset ι:=
 I.filter (fun i=>support i⊆B)
theorem MV{ι:Type*}[DecidableEq ι]{I:Finset ι}{support:ι->Finset V}
  {B:Finset V}{i:ι}:
  i∈sv I support B↔i∈I/\support i⊆B:=by
 simp[sv]
theorem cSS {ι:Type*}[DecidableEq ι]
   (I:Finset ι)(support:ι->Finset V)(weight:ι->ℝ)
   {B U:Finset V}(Hu:B⊆U):
   cS (sv I support U) support weight B=
     cS I support weight B:=by
 classical
 unfold sv cS
 rw [Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro i _hi
 by_cases hB:support i⊆B
 · have hU:support i⊆U:=hB.trans Hu
   simp [hB,hU]
 · simp [hB]
theorem cSM{ι:Type*}[DecidableEq ι]{I J:Finset ι}(IJ:I⊆J)
  (support:ι->Finset V)(weight:ι->ℝ)
  (hw:∀ i∈J,0<=weight i)(B:Finset V):
  cS I support weight B<=cS J support weight B:=by
 classical
 unfold cS
 apply Finset.sum_le_sum_of_subset_of_nonneg IJ
 intro i hi Hn
 split_ifs
 · exact hw i hi
 · exact le_rfl
noncomputable def si(I:Finset ι)(support:ι->Finset V)
  (weight:ι->ℝ)(u:V):ℝ:=
 ∑i∈I,if u∈support i then weight i else 0
theorem cSl {ι:Type*} [DecidableEq ι]
   (I:Finset ι) (support:ι->Finset V) (weight:ι->ℝ)
   (B E:Finset V) (hw:∀ i∈I,0<=weight i):
   cS I support weight B<=
     cS I support weight (B \ E)+
       ∑ u∈E,si I support weight u:=by
 classical
 unfold cS si
 rw [Finset.sum_comm (s:=E),← Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro i hi
 have nonneg (v:V):0<=(if v∈support i then weight i else 0):=by
   split_ifs<;>first | exact hw i hi | exact le_rfl
 have hsum:=Finset.sum_nonneg (s:=E) (fun v _=>nonneg v)
 by_cases Hn:support i⊆B
 · by_cases Hr:Disjoint (support i) E
   · simpa [Hn,Finset.subset_sdiff,Hr] using hsum
   · obtain ⟨u,hu,Hu⟩:=Finset.not_disjoint_iff.mp Hr
     simpa [Hn,Finset.subset_sdiff,Hr,hu] using
       Finset.single_le_sum (f:=fun v=>if v∈support i then weight i else 0)
         (fun v _=>nonneg v) Hu
 · simpa [Hn,Finset.subset_sdiff] using hsum
theorem RV
  (I:Finset ι)(support:ι->Finset V)(weight:ι->ℝ)
  (B:Finset V)(b:ℕ)(a K:ℝ)
  (hw:∀ i∈I,0<=weight i)(ha:0<a)
  (HT:a/2<=cS I support weight B)
  (hK:∀ u∈B,si I support weight u<=K)
  (Ht:(b:ℝ)*K<=a/8)(Hk:0<=K):
  ∀ E⊆B,E.card<=b->
   a/4<cS I support weight (B \ E):=by
 intro E hEB HB
 have h:=Finset.sum_le_sum (fun u hu=>hK u (hEB hu))
 simp only [Finset.sum_const,nsmul_eq_mul] at h
 have hc:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr HB:(E.card:ℝ)<=b) Hk
 linarith [cSl I support weight B E hw]
end DR
section Os
variable{G:Type*}[AddCommGroup G][DecidableEq G][Fintype G]
theorem Sv
  {A E0 T D X S:Finset G} {W:G->Finset G} {d b:ℕ} {θ a K:ℝ}
  (hST:S⊆T)
  (Hn:∀ x∈X,∀ t∈W x,x - t∈A \ E0)
  (hθ:0<=θ) (ha:0<a)
  (Ht:a/2<=sA (vS T D X W d)
   (fun i=>i.2) (fun i=>Fr T D i.1 i.2) d θ S)
  (hK:∀ u∈A \ pI A E0 S D,
   si (sf T D X W d S)
    (fun i=>iS i.1 i.2) (fun _=>(θ^d)⁻¹) u<=K)
  (HB:(b:ℝ)*K<=a/8) (Hk:0<=K):
  ∀ E⊆A \ pI A E0 S D,E.card<=b->
   a/4<(θ^d)⁻¹*∑ x:G,
    ((rC ((A \ pI A E0 S D) \ E) S x).choose d:ℝ):=by
 have hw:=inv_nonneg.mpr (pow_nonneg hθ d)
 rw [sfs hST Hn θ] at Ht
 intro E hE he
 rw [← ft]
 exact (RV _ _ _ _ b a K (fun _ _=>hw) ha Ht hK
  HB Hk E hE he).trans_le
   (cSM (Sfs T D X S W d)
    _ _ (fun _ _=>hw) _)
end Os
section OT
variable{G:Type*}[AddCommGroup G][DecidableEq G][Fintype G]
open DS
def fU (U S:Finset G) (d:ℕ):Finset (G × Finset G):=
 sv (fF S d) (fun i=>iS i.1 i.2) U
theorem mU{U S:Finset G}{d:ℕ}
  {i:G × Finset G}:
  i∈fU U S d↔
   i∈fF S d/\iS i.1 i.2⊆U:=by
 exact MV
theorem fv {U B S:Finset G}
  (d:ℕ) (w:ℝ) (Hu:B⊆U):
  cS (fU U S d)
    (fun i=>iS i.1 i.2) (fun _=>w) B=
   w*∑ x:G,((rC B S x).choose d:ℝ):=by
 rw [fU,cSS
  (fF S d) (fun i=>iS i.1 i.2) (fun _=>w) Hu]
 exact ft B S d w
theorem Mv (U S:Finset G) (n d:ℕ)
  (hn:n<=U.card) (w:ℝ) (hw:0<=w):
  uM (eS U n)
    (cS (fU U S d)
     (fun i=>iS i.1 i.2) (fun _=>w))<=
   (Fintype.card G:ℝ)*(S.card.choose d:ℝ)*w*
    ((n:ℝ)/(U.card:ℝ))^d:=by
 classical
 let I:=fU U S d
 let ρ:ℝ:=(n:ℝ)/(U.card:ℝ)
 have hρ:0<=ρ:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 have Ht (i:G × Finset G) (hi:i∈I):
   uP (eS U n) (fun B=>iS i.1 i.2⊆B)<=ρ^d:=by
  have hi':=mU.mp hi
  have hc:=Ft hi'.1
  simpa only [hc] using EP U
   (iS i.1 i.2) n hi'.2 hn
 have Hr:I.card<=Fintype.card G*S.card.choose d:=by
  calc
   I.card<=(fF S d).card:=Finset.card_filter_le _ _
   _=_:=cY S d
 have HR:(I.card:ℝ)<=(Fintype.card G:ℝ)*(S.card.choose d:ℝ):=by
  exact_mod_cast Hr
 rw [uS]
 calc
  _<=∑ _i∈I,w*ρ^d:=by
   apply Finset.sum_le_sum
   intro i hi
   exact mul_le_mul_of_nonneg_left (Ht i hi) hw
  _=(I.card:ℝ)*(w*ρ^d):=by simp [nsmul_eq_mul]
  _<=((Fintype.card G:ℝ)*(S.card.choose d:ℝ))*(w*ρ^d):=
   mul_le_mul_of_nonneg_right HR (mul_nonneg hw (pow_nonneg hρ d))
  _=_:=by dsimp [ρ];ring
theorem ot (U S:Finset G) (n d b:ℕ)
  (hn:n<=U.card) (w q:ℝ) (hw:0<=w) (hq:0<q):
  uP (eS U n)
    (fun B=>∀ E⊆B,E.card<=b->
     q<w*∑ x:G,((rC (B \ E) S x).choose d:ℝ))<=
   (((Fintype.card G:ℝ)*(S.card.choose d:ℝ)*w*
    ((n:ℝ)/(U.card:ℝ))^d)/q)^(b/d):=by
 classical
 let I:=fU U S d
 let support:G × Finset G->Finset G:=fun i=>iS i.1 i.2
 have Hsu:∀ i∈I,support i⊆U:=
  fun i hi=>(mU.mp hi).2
 have hd:∀ i∈I,(support i).card<=d:=
  fun i hi=>le_of_eq (Ft (mU.mp hi).1)
 have HB:d*(b/d)<=b:=by
  simpa only [Nat.mul_comm] using Nat.div_mul_le_self b d
 have Hn:0<=uM (eS U n)
   (cS I support (fun _=>w)):=by
  apply Un
  intro B _hB
  exact cSn I support (fun _=>w) (fun _i _hi=>hw) B
 calc
  _<=uP (eS U n)
    (fun B=>∀ E⊆B,E.card<=d*(b/d)->
     q<cS I support (fun _=>w) (B \ E)):=by
   apply um
   intro B hB hro E hEB Hr
   have Hu:=(Ms.mp hB).1
   have HR:B \ E⊆U:=Finset.sdiff_subset.trans Hu
   have heq:=fv (S:=S) d w HR
   rw [heq]
   exact hro E hEB (Hr.trans HB)
  _<=(uM (eS U n) (cS I support (fun _=>w))/q)^
    (b/d):=wb U n hn I support (fun _=>w) Hsu
     (fun _i _hi=>hw) d hd (b/d) q hq
  _<=_:=by
   apply pow_le_pow_left₀ (div_nonneg Hn hq.le)
   exact div_le_div_of_nonneg_right (Mv U S n d hn w hw) hq.le
end OT
end GS.RS
end
section
namespace GS.rb
open scoped BigOperators
variable{G:Type*}[AddCommGroup G][DecidableEq G]
def rS (S:Finset G)(W:G->Finset G)(d:ℕ):
  Finset (G × Finset G):=
 (RS.ch S (fun t=>W t∩S) d).filter (fun i=>i.1∈i.2)
theorem mR{S:Finset G}{W:G->Finset G}{d:ℕ}
  {i:G × Finset G}:
  i∈rS S W d↔
   i.1∈S/\i.2⊆W i.1∩S/\i.2.card=d/\i.1∈i.2:=by
 simp only[rS,Finset.mem_filter,RS.Mm]
 tauto
theorem Rd{S:Finset G}{W:G->Finset G}{d:ℕ}
  {i:G × Finset G}(hi:i∈rS S W d):i.2⊆S:=
 (mR.mp hi).2.1.trans Finset.inter_subset_right
theorem cX
  (S:Finset G)(W:G->Finset G)(d:ℕ)(B:Finset G):
  ((rS S W d).filter (fun i=>B⊆i.2)).card=
   ∑t∈S,(((W t∩S).powersetCard d).filter
    (fun Q=>insert t B⊆Q)).card:=by
 have heq:(rS S W d).filter (fun i=>B⊆i.2)=
   RS.lR S (fun t=>((W t∩S).powersetCard d).filter
    (fun Q=>insert t B⊆Q)):=by
  ext ⟨t,Q⟩
  simp only [Finset.mem_filter,mR,RS.ML,
   Finset.mem_powersetCard,Finset.insert_subset_iff]
  tauto
 rw [heq,RS.cR]
theorem lE {V B:Finset G}{d M:ℕ}
  (hV:V.card<=M)(hBd:B.card<=d):
  ((V.powersetCard d).filter (fun Q=>B⊆Q)).card<=
   (M-B.card).choose (d-B.card):=by
 rw [RS.CE V B d hBd]
 split_ifs
 · exact Nat.choose_le_choose _ (Nat.sub_le_sub_right hV _)
 · exact Nat.zero_le _
theorem ze {G:Type*}[AddCommGroup G][DecidableEq G]{V B:Finset G}{d:ℕ}
  (hBd:d<B.card):
  ((V.powersetCard d).filter (fun Q=>B⊆Q)).card=0:=by
 apply Finset.card_eq_zero.mpr
 apply Finset.eq_empty_iff_forall_notMem.mpr
 intro Q hQ
 obtain ⟨Hq,BQ⟩:=Finset.mem_filter.mp hQ
 have hc:=Finset.card_le_card BQ
 rw [(Finset.mem_powersetCard.mp Hq).2] at hc
 omega
theorem EX
   {S:Finset G}{W:G->Finset G}{d M:ℕ}
   (hM:∀ t∈S,(W t).card<=M)
   (B:Finset G)(hBd:B.card<=d):
   ((rS S W d).filter (fun i=>B⊆i.2)).card<=
     B.card*(M-B.card).choose (d-B.card)+
       if B.card<d then
         (S.filter (fun t=>B⊆W t)).card*
           (M - (B.card+1)).choose (d - (B.card+1))
       else 0:=by
 classical
 let c:=(M-B.card).choose (d-B.card)
 let e:=(M - (B.card+1)).choose (d - (B.card+1))
 have row (t)(ht:t∈S):
     (((W t∩S).powersetCard d).filter (fun Q=>insert t B⊆Q)).card<=
       (if t∈B then c else 0)+if B.card<d/\B⊆W t then e else 0:=by
   have cP:=(Finset.card_le_card (Finset.inter_subset_left (s₂:=S))).trans (hM t ht)
   by_cases hm:t∈B
   · simp only [if_pos hm,Finset.insert_eq_of_mem hm]
     exact (lE cP hBd).trans (Nat.le_add_right _ _)
   rw [if_neg hm,Nat.zero_add]
   have hc:=Finset.card_insert_of_notMem hm
   by_cases hd:B.card<d
   · have hi:(insert t B).card<=d:=by omega
     by_cases hb:B⊆W t
     · simpa [hd,hb,hc,e] using lE cP hi
     · have hn:¬ insert t B⊆W t∩S:=fun h=>
         hb ((Finset.subset_insert _ _).trans (h.trans Finset.inter_subset_left))
       simp [hd,hb,RS.CE _ _ _ hi,hn]
   · simp [hd,ze (show d<(insert t B).card by omega)]
 have Hr:(S∩B).card<=B.card:=Finset.card_le_card Finset.inter_subset_right
 rw [cX]
 apply (Finset.sum_le_sum row).trans
 rw [Finset.sum_add_distrib]
 by_cases hd:B.card<d<;>
   simpa [hd,←Finset.sum_filter,c,e] using Nat.mul_le_mul_right c Hr
theorem crS {S:Finset G} {W:G->Finset G} {d M:ℕ}
   (hM:∀ t∈S,(W t).card<=M):
   (rS S W d).card<=S.card*(M - 1).choose (d - 1):=by
 have hc:=EX hM (∅:Finset G) (Nat.zero_le d)
 by_cases hd:0<d
 · simpa [hd] using hc
 · have hz:(rS S W d).card<=0:=by simpa [hd] using hc
   exact hz.trans (Nat.zero_le _)
theorem Of
  {S B:Finset G}{W:G->Finset G}{d M R:ℕ}
  (hM:∀ t∈S,(W t).card<=M)(hBd:B.card<=d)
  (hR:(S.filter (fun t=>B⊆W t)).card<=R):
  ((rS S W d).filter (fun i=>B⊆i.2)).card<=
   B.card*(M-B.card).choose (d-B.card)+
    if B.card<d then R*(M - (B.card+1)).choose (d - (B.card+1))
    else 0:=by
 apply (EX hM B hBd).trans
 apply Nat.add_le_add_left
 split_ifs
 · exact Nat.mul_le_mul_right _ hR
 · exact le_rfl
theorem OV
  {S T A B:Finset G}{W:G->Finset G}{u q:G}{R:ℕ}
  (hST:S⊆T)(hA:∀ t∈S,∀ q∈W t,u+t-q∈A)
  (hq:q∈B)(hR:(T.filter (fun t=>u+t-q∈A)).card<=R):
  (S.filter (fun t=>B⊆W t)).card<=R:=by
 apply le_trans (Finset.card_le_card ?_) hR
 intro t ht
 obtain ⟨Ht,Hw⟩:=Finset.mem_filter.mp ht
 exact Finset.mem_filter.mpr ⟨hST Ht,hA t Ht q (Hw hq)⟩
theorem cer
   {S A B:Finset G} {W:G->Finset G} {u:G} {J:ℕ}
   (hA:∀ t∈S,∀ q∈W t,u+t - q∈A)
   (hJ:CM.NB A J) (hB:2<=B.card):
   (S.filter (fun t=>B⊆W t)).card<=J:=by
 obtain ⟨q1,Hq,q2,HQ,Hn⟩:=
   Finset.one_lt_card.mp (by omega:1<B.card)
 have hc:(S.filter (fun t=>B⊆W t)).card<=
     (A.filter (fun a=>a+(q1 - q2)∈A)).card:=by
   apply Finset.card_le_card_of_injOn (fun t=>u+t - q1)
   · intro t ht
     obtain ⟨Ht,Hw⟩:=Finset.mem_filter.mp ht
     apply Finset.mem_filter.mpr
     refine ⟨hA t Ht q1 (Hw Hq),?_⟩
     have heq:(u+t - q1)+(q1 - q2)=u+t - q2:=by abel
     rw [heq]
     exact hA t Ht q2 (Hw HQ)
   · intro t _ht s _hs HT
     exact add_left_cancel (sub_left_inj.mp HT)
 exact hc.trans (hJ (q1 - q2) (sub_ne_zero.mpr Hn))
def Rb (nR Q J M d j:ℕ):ℕ:=
 if j=0 then nR*(M-1).choose (d-1) else
  if j<=d then
   j*(M-j).choose (d-j)+
    (if j<d then (if j=1 then Q else J)*
     (M - (j+1)).choose (d - (j+1)) else 0)
  else 0
theorem Cx
   {S A:Finset G}{W:G->Finset G}{I:Finset (G × Finset G)}
   {u:G}{d M Q J:ℕ}(hI:I⊆rS S W d)
   (hM:∀ t∈S,(W t).card<=M)
   (hA:∀ t∈S,∀ q∈W t,u+t-q∈A)
   (hQ:∀ q∈S,(S.filter (fun t=>u+t-q∈A)).card<=Q)
   (hJ:CM.NB A J)(B:Finset G):
   (I.filter (fun i=>B⊆i.2)).card<=
     Rb S.card Q J M d B.card:=by
 classical
 have HB:I.filter (fun i=>B⊆i.2)⊆
     (rS S W d).filter (fun i=>B⊆i.2):=by
   intro i hi
   obtain ⟨hiI,hBi⟩:=Finset.mem_filter.mp hi
   exact Finset.mem_filter.mpr ⟨hI hiI,hBi⟩
 by_cases hB0:B.card=0
 · have Ht:B=∅:=Finset.card_eq_zero.mp hB0
   simpa [Ht,Rb] using
     (Finset.card_le_card hI).trans (crS hM)
 · by_cases hBd:B.card<=d
   · by_cases hBS:B⊆S
     · have hca:(S.filter (fun t=>B⊆W t)).card<=
           if B.card=1 then Q else J:=by
         by_cases hB1:B.card=1
         · rw [if_pos hB1]
           obtain ⟨q,hq⟩:=Finset.card_pos.mp (by omega:0<B.card)
           exact OV (Finset.Subset.refl S)
             hA hq (hQ q (hBS hq))
         · rw [if_neg hB1]
           exact cer hA hJ (by omega)
       exact (Finset.card_le_card HB).trans (by
         simpa only [Rb,if_neg hB0,if_pos hBd] using
           Of hM hBd hca)
     · have hz:I.filter (fun i=>B⊆i.2)=∅:=by
         apply Finset.eq_empty_iff_forall_notMem.mpr
         intro i hi
         obtain ⟨hiI,hBi⟩:=Finset.mem_filter.mp hi
         exact hBS (hBi.trans (Rd (hI hiI)))
       rw [hz,Finset.card_empty]
       exact Nat.zero_le _
   · have hz:I.filter (fun i=>B⊆i.2)=∅:=by
       apply Finset.eq_empty_iff_forall_notMem.mpr
       intro i hi
       obtain ⟨hiI,hBi⟩:=Finset.mem_filter.mp hi
       have hc:=Finset.card_le_card hBi
       rw [(mR.mp (hI hiI)).2.2.1] at hc
       exact hBd hc
     simp [hz,Rb,hB0,hBd]
noncomputable def rB
  (nR Q J M d:ℕ)(θ:ℝ)(j:ℕ):ℝ:=
 (θ^j)⁻¹*(Rb nR Q J M d j:ℝ)
theorem De
  {S A:Finset G} {W:G->Finset G} {I:Finset (G × Finset G)}
  {u:G} {d M Q J:ℕ} (hI:I⊆rS S W d)
  (hM:∀ t∈S,(W t).card<=M)
  (hA:∀ t∈S,∀ q∈W t,u+t - q∈A)
  (hQ:∀ q∈S,(S.filter (fun t=>u+t - q∈A)).card<=Q)
  (hJ:CM.NB A J)
  (B:Finset G) {θ:ℝ} (Ht:0<θ):
  RM.sD I (fun i=>i.2) (fun _=>(θ^d)⁻¹) θ B<=
   rB S.card Q J M d θ B.card:=by
 rw [RS.NC I (fun i=>i.2) d θ
  (fun i hi=>(mR.mp (hI hi)).2.2.1) (ne_of_gt Ht)]
 apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg Ht.le _))
 exact_mod_cast Cx hI hM hA hQ hJ B
end GS.rb
end
section
namespace GS.RS
open scoped BigOperators Pointwise Classical
open SP rb
section RRA
variable{G:Type*}[AddCommGroup G][DecidableEq G]
def Es(T D:Finset G)(u:G):Finset G:=
 T \ RG.oS T D u
theorem mG{T D:Finset G}{u q:G}:
  q∈Es T D u↔q∈T/\q-u∉D:=by
 simp only[Es,Finset.mem_sdiff,RG.oS,
  Finset.mem_filter]
 tauto
theorem ES(T D:Finset G)(u:G):
 Es T D u⊆T:=Finset.sdiff_subset
theorem EL {T D S:Finset G}{u:G}
  (Ht:S⊆T)(Hv:Disjoint (RG.oS T D u) S):
  S⊆Es T D u:=by
 intro q Hq
 exact Finset.mem_sdiff.mpr
  ⟨Ht Hq,fun HQ=>Finset.disjoint_left.mp Hv HQ Hq⟩
def rR (X:Finset G)(W:G->Finset G)(u t:G):Finset G:=
 if u+t∈X then W (u+t) else ∅
theorem Mw {X:Finset G}{W:G->Finset G}{u t q:G}:
  q∈rR X W u t↔u+t∈X/\q∈W (u+t):=by
 by_cases h:u+t∈X<;>simp [rR,h]
theorem rRc {X:Finset G}{W:G->Finset G}{M:ℕ}
  (hM:∀ x∈X,(W x).card=M)(u t:G):
  (rR X W u t).card<=M:=by
 by_cases h:u+t∈X
 · simp [rR,h,hM (u+t) h]
 · simp [rR,h]
theorem gE {A X:Finset G}{W:G->Finset G}
  (hA:∀ x∈X,∀ q∈W x,x-q∈A)(u t:G):
  ∀ q∈rR X W u t,u+t-q∈A:=by
 intro q hq
 obtain ⟨hx,Hw⟩:=Mw.mp hq
 exact hA (u+t) hx q Hw
theorem Ec {A T D:Finset G}{Q:ℕ}
  (hQ:∀ v:G,v∉D->(T.filter (fun t=>t-v∈A)).card<=Q)
  (u:G):
  ∀ q∈Es T D u,
   ((Es T D u).filter (fun t=>u+t-q∈A)).card<=Q:=by
 intro q hq
 have Hq:=mG.mp hq
 calc
  _<=(T.filter (fun t=>t - (q-u)∈A)).card:=by
   apply Finset.card_le_card
   intro t ht
   obtain ⟨Ht,HT⟩:=Finset.mem_filter.mp ht
   refine Finset.mem_filter.mpr ⟨ES T D u Ht,?_⟩
   have heq:t - (q-u)=u+t-q:=by abel
   rwa [heq]
  _<=_:=hQ (q-u) Hq.2
theorem rn (nR Q J M d j:ℕ) {θ:ℝ}
  (Ht:0<=θ):0<=rB nR Q J M d θ j:=by
 exact mul_nonneg (inv_nonneg.mpr (pow_nonneg Ht _)) (Nat.cast_nonneg _)
theorem RL(nR Q J M d j:ℕ)(θ:ℝ)
  (hj:d<j):rB nR Q J M d θ j=0:=by
 simp[rB,Rb,show j≠0 by omega,
  show ¬ j<=d by omega]
theorem de {n1 n2:ℕ}(hn:n1<=n2)
   (Q J M d j:ℕ){θ:ℝ}(Ht:0<=θ):
   rB n1 Q J M d θ j<=
     rB n2 Q J M d θ j:=by
 have hc:Rb n1 Q J M d j<=
     Rb n2 Q J M d j:=by
   by_cases hj:j=0
   · simp only [Rb,if_pos hj]
     exact Nat.mul_le_mul_right _ hn
   · simp only [Rb,if_neg hj,le_refl]
 apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg Ht _))
 exact_mod_cast hc
theorem Eb
  {A T D X:Finset G} {W:G->Finset G} {M d Q J nR:ℕ}
  (hT:T.card<=nR) (hM:∀ x∈X,(W x).card=M)
  (hA:∀ x∈X,∀ q∈W x,x - q∈A)
  (hQ:∀ v:G,v∉D->(T.filter (fun t=>t - v∈A)).card<=Q)
  (hJ:CM.NB A J)
  (u:G) (B:Finset G) {θ:ℝ} (Ht:0<θ):
  RM.sD
    (rS (Es T D u) (rR X W u) d)
    (fun i=>i.2) (fun _=>(θ^d)⁻¹) θ B<=
   rB nR Q J M d θ B.card:=by
 have hc:(Es T D u).card<=nR:=
  (Finset.card_le_card (ES T D u)).trans hT
 exact (rb.De
  (Finset.Subset.refl _) (fun t HT=>rRc hM u t)
  (fun t HT=>gE hA u t)
  (Ec hQ u) hJ B Ht).trans
   (de hc Q J M d B.card Ht.le)
theorem sIc {G:Type*}[AddCommGroup G][DecidableEq G]{ι:Type*}[DecidableEq ι]
  (I:Finset ι)(support:ι->Finset G)(w:ℝ)(u:G):
  si I support (fun _=>w) u=
   ((I.filter (fun i=>u∈support i)).card:ℝ)*w:=by
 unfold si
 rw [←Finset.sum_filter]
 simp [nsmul_eq_mul]
theorem cQ {G:Type*}[AddCommGroup G][DecidableEq G]{ι:Type*}[DecidableEq ι]
  (I:Finset ι)(support:ι->Finset G)(w:ℝ)(S:Finset G):
  cS I support (fun _=>w) S=
   ((I.filter (fun i=>support i⊆S)).card:ℝ)*w:=by
 classical
 unfold cS
 calc
  _=∑_i∈I.filter (fun i=>support i⊆S),w:=by
   rw [Finset.sum_filter]
   apply Finset.sum_congr rfl
   intro i _hi
   by_cases h:support i⊆S<;>simp [h]
  _=_:=by simp [nsmul_eq_mul]
theorem sil
   {T D X S:Finset G} {W:G->Finset G} {d:ℕ} {u:G} {θ:ℝ}
   (hSE:S⊆Es T D u) (hθ:0<=θ):
   si (sf T D X W d S)
       (fun i=>iS i.1 i.2) (fun _=>(θ^d)⁻¹) u<=
     cS (rS (Es T D u) (rR X W u) d)
       (fun i=>i.2) (fun _=>(θ^d)⁻¹) S:=by
 classical
 rw [sIc,cQ]
 have hc:
     ((sf T D X W d S).filter
       (fun i=>u∈iS i.1 i.2)).card<=
     ((rS (Es T D u) (rR X W u) d).filter
       (fun i=>i.2⊆S)).card:=by
   apply Finset.card_le_card_of_injOn (fun i:G × Finset G=>(i.1 - u,i.2))
   · intro i hi
     obtain ⟨hiF,hiu⟩:=Finset.mem_filter.mp hi
     have hi':=mT.mp hiF
     have Hr:=Mm.mp (mv.mp hi'.1).1
     have HR:i.1 - u∈i.2:=mIS.mp hiu
     have Ht:u+(i.1 - u)=i.1:=by abel
     apply Finset.mem_filter.mpr
     refine ⟨mR.mpr ⟨hSE (hi'.2.1 HR),?_,Hr.2.2,HR⟩,
       hi'.2.1⟩
     intro q hq
     apply Finset.mem_inter.mpr
     refine ⟨Mw.mpr ?_,hSE (hi'.2.1 hq)⟩
     simpa only [Ht] using And.intro Hr.1 (Hr.2.1 hq)
   · intro i _hi j Hj hij
     change (i.1 - u,i.2)=(j.1 - u,j.2) at hij
     exact Prod.ext (sub_left_inj.mp (Prod.mk.inj hij).1) (Prod.mk.inj hij).2
 apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (pow_nonneg hθ _))
 exact_mod_cast hc
end RRA
section CCI
variable{G:Type*}[AddCommGroup G][DecidableEq G]
theorem sj {G:Type*}[AddCommGroup G][DecidableEq G]{T V:Finset G}(Hv:V⊆T)
  {θ:ℝ}(hθ:0<=θ)(hT1:θ<=1)(event:Finset G->Prop):
  bm T θ (fun S=>if Disjoint V S/\event S then 1 else 0)<=
   bm (T \ V) θ (fun S=>if event S then 1 else 0):=by
 have heq:
   bm T θ (fun S=>if Disjoint V S/\event S then 1 else 0)=
    (1-θ)^V.card*
     bm (T \ V) θ (fun S=>if event S then 1 else 0):=by
  calc
   _=bm T θ
     (fun S=>if Disjoint V S then (if event S then 1 else 0) else 0):=by
    apply bc
    intro S _hS
    by_cases hv:Disjoint V S<;>by_cases he:event S<;>simp [hv,he]
   _=_:=bA Hv θ _
 have Ht:(1-θ)^V.card<=1:=by
  have h:=pow_le_pow_left₀ (by linarith:0<=1-θ)
   (by linarith:1-θ<=1) V.card
  simpa using h
 have Hn:0<=bm (T \ V) θ (fun S=>if event S then 1 else 0):=by
  apply br _ hθ hT1
  intro S _hS
  split_ifs<;>norm_num
 rw [heq]
 simpa only [one_mul] using mul_le_mul_of_nonneg_right Ht Hn
theorem fii
   {A E0 T D X:Finset G} {W:G->Finset G}
   {M d Q J nR z:ℕ} {θ t:ℝ}
   (hT:T.card<=nR) (hM:∀ x∈X,(W x).card=M)
   (hA:∀ x∈X,∀ q∈W x,x - q∈A)
   (hQ:∀ v:G,v∉D->(T.filter (fun s=>s - v∈A)).card<=Q)
   (hJ:CM.NB A J)
   (Ht:0<θ) (hT1:θ<=1) (ht:0<t) (hz:1<=z)
   {u:G} (hu:u∈A \ E0):
   bm T θ (fun S=>
     if u∉pI A E0 S D/\
         t<si (sf T D X W d S)
           (fun i=>iS i.1 i.2) (fun _=>(θ^d)⁻¹) u
       then 1 else 0)<=
     ((∑ j∈Finset.range (d+1),((d*z).choose j:ℝ)*
       rB nR Q J M d θ j)/t)^z:=by
 let V:=RG.oS T D u
 let E:=Es T D u
 let I:=rS E (rR X W u) d
 let Z:=cS I (fun i=>i.2) (fun _=>(θ^d)⁻¹)
 have VT:V⊆T:=Finset.filter_subset _ _
 have Hn:∀ S,S⊆T->
     (if u∉pI A E0 S D/\
         t<si (sf T D X W d S)
           (fun i=>iS i.1 i.2) (fun _=>(θ^d)⁻¹) u then (1:ℝ) else 0)<=
       (if Disjoint V S/\t<Z S then 1 else 0):=by
   intro S hST
   by_cases HB:u∉pI A E0 S D/\
       t<si (sf T D X W d S)
         (fun i=>iS i.1 i.2) (fun _=>(θ^d)⁻¹) u
   · have Hv:Disjoint V S:=
       (fa hST (Finset.mem_sdiff.mp hu).1
         (Finset.mem_sdiff.mp hu).2).mp HB.1
     have hSE:=EL hST Hv
     have hdo:=sil (d:=d) (W:=W) (X:=X) hSE Ht.le
     have hHI:t<Z S:=HB.2.trans_le hdo
     simp only [if_pos HB,if_pos (And.intro Hv hHI),le_refl]
   · rw [if_neg HB]
     split_ifs<;>norm_num
 calc
   _<=bm T θ (fun S=>if Disjoint V S/\t<Z S then 1 else 0):=
     Bm T Ht.le hT1 Hn
   _<=bm E θ (fun S=>if t<Z S then 1 else 0):=
     sj VT Ht.le hT1 (fun S=>t<Z S)
   _<=_:=by
     apply tA E I (fun i=>i.2) (fun _=>(θ^d)⁻¹)
       Ht.le hT1 ht
       (fun _i hi=>Rd hi)
       (fun _i _hi=>inv_nonneg.mpr (pow_nonneg Ht.le d)) d z hz
       (fun _i hi=>le_of_eq (mR.mp hi).2.2.1)
     · intro j
       exact rn _ _ _ _ _ _ Ht.le
     · intro j hj
       exact RL _ _ _ _ _ _ _ hj
     · intro B
       exact Eb hT hM hA hQ hJ u B Ht
end CCI
section SSS
variable{G:Type*}[AddCommGroup G][DecidableEq G]
theorem eSS {G:Type*}[AddCommGroup G][DecidableEq G]
   (T U:Finset G){θ:ℝ}(hθ:0<=θ)(hT1:θ<=1)
   (score:Finset G->ℝ)(IL:G->Finset G->ℝ)
   (free:G->Finset G->Prop)[∀ u S,Decidable (free u S)](a ssC K:ℝ)
   (hfa:bm T θ (fun S=>if score S<a then 1 else 0)+
     bm T θ (fun S=>if ssC<(S.card:ℝ) then 1 else 0)+
     (∑u∈U,bm T θ
       (fun S=>if free u S/\K<IL u S then 1 else 0))<1):
   ∃ S⊆T,a<=score S/\(S.card:ℝ)<=ssC/\
     ∀ u∈U,free u S->IL u S<=K:=by
 by_contra HN
 have HT:∀ S,S⊆T->(1:ℝ)<=
     (if score S<a then 1 else 0)+
       (if ssC<(S.card:ℝ) then 1 else 0)+
       ∑u∈U,if free u S/\K<IL u S then 1 else 0:=by
   intro S Ht
   have hsum:(0:ℝ)<=∑u∈U,
       if free u S/\K<IL u S then 1 else 0:=by
     apply Finset.sum_nonneg
     intro u Hu
     split_ifs<;>norm_num
   have Hh0:(0:ℝ)<=if ssC<(S.card:ℝ) then 1 else 0:=by
     split_ifs<;>norm_num
   by_cases hy:score S<a
   · rw [if_pos hy]
     linarith
   · by_cases hs:ssC<(S.card:ℝ)
     · rw [if_neg hy,if_pos hs]
       linarith
     · have HB:∃ u∈U,free u S/\K<IL u S:=by
         by_contra h
         apply HN
         refine ⟨S,Ht,by linarith,by linarith,?_⟩
         intro u hu Hr
         by_contra hHI
         exact h ⟨u,hu,Hr,by linarith⟩
       obtain ⟨u,hu,HB⟩:=HB
       have Hn:(1:ℝ)<=∑v∈U,
           if free v S/\K<IL v S then 1 else 0:=by
         have hn (v:G)(Hv:v∈U):
             (0:ℝ)<=if free v S/\K<IL v S then 1 else 0:=by
           split_ifs<;>norm_num
         simpa only [if_pos HB] using Finset.single_le_sum hn hu
       simpa only [if_neg hy,if_neg hs,zero_add] using Hn
 have hm:=Bm T hθ hT1 HT
 rw [bo,ba,ba,
   bs] at hm
 linarith
omit [AddCommGroup G] in
theorem sst (T:Finset G) {nR:ℕ}
  (hT:T.card<=nR) {θ:ℝ} (Ht:0<θ) (hT1:θ<=1):
  bm T θ
   (fun S=>if 2*(nR:ℝ)*θ<(S.card:ℝ) then 1 else 0)<=1/2:=by
 rcases Nat.eq_zero_or_pos nR with rfl | hn
 · simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hT),bm,bW]
 have hm:=Sm T Ht.le hT1 (fun S=>(S.card:ℝ))
  (2*(nR:ℝ)*θ) (fun _ _=>Nat.cast_nonneg _)
 rw [MN] at hm
 have hca:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT:(T.card:ℝ)<=nR) Ht.le
 apply (le_div_iff₀ (by norm_num:(0:ℝ)<2)).2
 apply le_of_mul_le_mul_left (a:=(nR:ℝ)*θ) _ (by positivity)
 linarith only [hm,hca]
theorem vt
  [Fintype G] {A T D X:Finset G} {W:G->Finset G}
  {d M J:ℕ} {R θ a:ℝ}
  (hM:∀ x∈X,(W x).card=M)
  (WT:∀ x∈X,W x⊆T)
  (Hw:∀ x∈X,∀ q∈W x,x - q∈A)
  (hJ:CM.NB A J)
  (hR:∀ x∈X,∀ q∈W x,
   ((RG.oS T D (x - q)).card:ℝ)<=R)
  (Ht:0<θ) (hT1:θ<=1)
  (hga:a/2<((vS T D X W d).card:ℝ)):
  let I:=vS T D X W d
  let μ:=cB A.card J M d I.card θ
  bm T θ (fun S=>
   if sA I (fun i=>i.2)
    (fun i=>Fr T D i.1 i.2) d θ S<a/2 then 1 else 0)<=
   ((∑ j∈Finset.range (d+1),((d*2).choose j:ℝ)*μ j)^2 -
    (I.card:ℝ)^2+2*(I.card:ℝ)^2*((d:ℝ)*R)*θ)/
     ((I.card:ℝ) - a/2)^2:=by
 dsimp only
 have HT:=gA T Ht.le hT1 hga.le
  (sA (vS T D X W d) (fun i=>i.2)
   (fun i=>Fr T D i.1 i.2) d θ)
 have Hv:=vl (d:=d) hM WT Hw hJ hR Ht hT1
 have HB:=HT.trans Hv
 apply (le_div_iff₀ (pow_pos (sub_pos.mpr hga) 2)).mpr
 simpa only [mul_comm] using HB
end SSS
section FM
theorem nD (m d:ℕ){θ ρ C:ℝ}
  (Ht:0<θ)(Hr:0<=ρ)(hca:(m:ℝ)*ρ<=C*θ):
  (m.choose d:ℝ)*(θ^d)⁻¹*ρ^d<=C^d/(d.factorial:ℝ):=by
 have hc:(m.choose d:ℝ)<=(m:ℝ)^d/(d.factorial:ℝ):=
  Nat.choose_le_pow_div d m
 have HR:(m:ℝ)*ρ/θ<=C:=(div_le_iff₀ Ht).mpr hca
 calc
  _<=((m:ℝ)^d/(d.factorial:ℝ))*(θ^d)⁻¹*ρ^d:=
   mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (pow_nonneg Ht.le d)))
    (pow_nonneg Hr d)
  _=(((m:ℝ)*ρ/θ)^d)/(d.factorial:ℝ):=by
   rw [div_pow,mul_pow]
   ring
  _<=_:=div_le_div_of_nonneg_right
   (pow_le_pow_left₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) Hr) Ht.le) HR d)
   (Nat.cast_nonneg _)
theorem sdc {s:ℕ}{k θ ρ c:ℝ}
  (hk:0<k)(Hr:0<=ρ)
  (hs:(s:ℝ)<=(2*c)*k*θ)(hhR:ρ<=2/k):
  (s:ℝ)*ρ<=(4*c)*θ:=by
 calc
  _<=((2*c)*k*θ)*(2/k):=
   mul_le_mul hs hhR Hr ((Nat.cast_nonneg _).trans hs)
  _=_:=by field_simp [hk.ne'];ring
variable{G:Type*}[AddCommGroup G][DecidableEq G][Fintype G]
theorem Nm {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] (U S:Finset G) (n d:ℕ)
  {θ C:ℝ} (Ht:0<θ)
  (hca:(S.card:ℝ)*((n:ℝ)/(U.card:ℝ))<=C*θ):
  (Fintype.card G:ℝ)*(S.card.choose d:ℝ)*(θ^d)⁻¹*
    ((n:ℝ)/(U.card:ℝ))^d<=
   (Fintype.card G:ℝ)*C^d/(d.factorial:ℝ):=by
 have Hr:0<=(n:ℝ)/(U.card:ℝ):=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 have h:=mul_le_mul_of_nonneg_left
  (nD S.card d Ht Hr hca)
  (Nat.cast_nonneg (Fintype.card G):(0:ℝ)<=Fintype.card G)
 simpa only [mul_assoc,mul_div_assoc] using h
theorem od (U S:Finset G) (n d b:ℕ)
  (hn:n<=U.card) {θ C q:ℝ} (Ht:0<θ) (hq:0<q)
  (hca:(S.card:ℝ)*((n:ℝ)/(U.card:ℝ))<=C*θ):
  uP (eS U n)
   (fun B=>∀ E⊆B,E.card<=b->
    q<(θ^d)⁻¹*∑ x:G,((rC (B \ E) S x).choose d:ℝ))<=
   (((Fintype.card G:ℝ)*C^d/(d.factorial:ℝ))/q)^(b/d):=by
 have hw:0<=(θ^d)⁻¹:=inv_nonneg.mpr (pow_nonneg Ht.le d)
 have Hr:0<=(n:ℝ)/(U.card:ℝ):=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 have Hn:0<=(Fintype.card G:ℝ)*(S.card.choose d:ℝ)*(θ^d)⁻¹*
   ((n:ℝ)/(U.card:ℝ))^d:=by positivity
 apply (ot U S n d b hn (θ^d)⁻¹ q hw hq).trans
 exact pow_le_pow_left₀ (div_nonneg Hn hq.le)
  (div_le_div_of_nonneg_right (Nm U S n d Ht hca) hq.le) _
end FM
section OS
variable{G:Type*}[AddCommGroup G][DecidableEq G][Fintype G]
noncomputable def Rh (T D X:Finset G) (W:G->Finset G)
  (d:ℕ) (θ:ℝ) (S:Finset G):ℝ:=
 sA (vS T D X W d) (fun i=>i.2)
  (fun i=>Fr T D i.1 i.2) d θ S
noncomputable def Ri (T D X:Finset G) (W:G->Finset G)
  (d:ℕ) (θ:ℝ) (u:G) (S:Finset G):ℝ:=
 si (sf T D X W d S) (fun i=>iS i.1 i.2)
  (fun _=>(θ^d)⁻¹) u
theorem esf
   {A E0 T D X:Finset G} {W:G->Finset G} {d b:ℕ}
   {θ a ssC K:ℝ}
   (HN:∀ x∈X,∀ q∈W x,x - q∈A \ E0)
   (hθ:0<=θ) (hT1:θ<=1) (ha:0<a)
   (hK:0<=K) (HB:(b:ℝ)*K<=a/8)
   (hfa:bm T θ
       (fun S=>if Rh T D X W d θ S<a/2 then 1 else 0)+
     bm T θ (fun S=>if ssC<(S.card:ℝ) then 1 else 0)+
     (∑ u∈A \ E0,bm T θ (fun S=>
       if u∉pI A E0 S D/\K<Ri T D X W d θ u S
         then 1 else 0))<1):
   ∃ S⊆T,(S.card:ℝ)<=ssC/\
     ∀ E⊆A \ pI A E0 S D,E.card<=b->
       a/4<(θ^d)⁻¹*∑ x:G,
         ((rC ((A \ pI A E0 S D) \ E) S x).choose d:ℝ):=by
 obtain ⟨S,Ht,Hr,hsi,Hn⟩:=eSS T (A \ E0) hθ hT1
   (Rh T D X W d θ) (Ri T D X W d θ)
   (fun u S=>u∉pI A E0 S D) (a/2) ssC K (by
     simpa only using hfa)
 refine ⟨S,Ht,hsi,?_⟩
 apply Sv Ht HN hθ ha Hr
 · intro u hu
   have HU:=(Finset.mem_sdiff.mp hu).1
   have Hu:=(Finset.mem_sdiff.mp hu).2
   have he0:u∉E0:=by
     intro h
     exact Hu (Finset.mem_union.mpr (Or.inl h))
   exact Hn u (Finset.mem_sdiff.mpr ⟨HU,he0⟩) Hu
 · exact HB
 · exact hK
theorem eSF
  {A E0 T D X:Finset G}{W:G->Finset G}{d b nR:ℕ}
  {θ a K eeS eeI:ℝ}
  (HN:∀ x∈X,∀ q∈W x,x-q∈A \ E0)
  (hT:T.card<=nR)(Ht:0<θ)(hT1:θ<=1)(ha:0<a)
  (hK:0<=K)(HB:(b:ℝ)*K<=a/8)
  (Hr:bm T θ
   (fun S=>if Rh T D X W d θ S<a/2 then 1 else 0)<=eeS)
  (Hn:∀ u∈A \ E0,bm T θ (fun S=>
   if u∉pI A E0 S D/\K<Ri T D X W d θ u S
    then 1 else 0)<=eeI)
  (hsm:eeS+1/2+((A \ E0).card:ℝ)*eeI<1):
  ∃ S⊆T,(S.card:ℝ)<=2*(nR:ℝ)*θ/\
   ∀ E⊆A \ pI A E0 S D,E.card<=b->
    a/4<(θ^d)⁻¹*∑x:G,
     ((rC ((A \ pI A E0 S D) \ E) S x).choose d:ℝ):=by
 apply esf HN Ht.le hT1 ha hK HB
 have hsi:=sst T hT Ht hT1
 have hsum:=Finset.sum_le_sum Hn
 have Hsu:(∑u∈A \ E0,bm T θ (fun S=>
   if u∉pI A E0 S D/\K<Ri T D X W d θ u S
    then 1 else 0))<=((A \ E0).card:ℝ)*eeI:=by
  simpa [nsmul_eq_mul] using hsum
 linarith
end OS
end GS.RS
end
section
namespace GS.ME
open scoped BigOperators Pointwise Classical
open CM
universe u v
theorem sRC {α:Type u}{β:Type v}[Fintype α]
  (T:Finset β)(inc:α->β->Prop):
  (∑a:α,((T.filter (inc a)).card)^2)=
   ∑t∈T,∑q∈T,
    (Finset.univ.filter (fun a:α=>inc a t/\inc a q)).card:=by
 classical
 calc
  (∑a:α,((T.filter (inc a)).card)^2)=
    ∑a:α,∑t∈T,∑q∈T,
     if inc a t/\inc a q then (1:ℕ) else 0:=by
   apply Finset.sum_congr rfl
   intro a ha
   rw [pow_two]
   simp only [Finset.card_eq_sum_ones,Finset.sum_filter,
    Finset.sum_mul,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro t ht
   apply Finset.sum_congr rfl
   intro q hq
   by_cases Ht:inc a t<;>by_cases Hq:inc a q<;>simp [Ht,Hq]
  _=∑t∈T,∑q∈T,∑a:α,
     if inc a t/\inc a q then (1:ℕ) else 0:=by
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro t ht
   exact Finset.sum_comm
  _=_:=by simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
section Group
variable{G:Type u}[AddCommGroup G][DecidableEq G]
def oO (A T:Finset G)(d:G):ℕ:=
 (T.filter (fun t=>t-d∈A)).card
variable[Fintype G]
theorem Fo (A:Finset G)(t:G):
   (Finset.univ.filter (fun d:G=>t-d∈A)).card=A.card:=by
 classical
 have Ht:Finset.univ.filter (fun d:G=>t-d∈A)=
     A.image (fun a=>t-a):=by
   ext d
   simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
   constructor
   · intro hd
     exact ⟨t-d,hd,by abel⟩
   · rintro ⟨a,ha,rfl⟩
     simpa only [sub_sub_cancel] using ha
 rw [Ht]
 exact Finset.card_image_of_injective _ (fun a b h=>sub_right_inj.mp h)
theorem ccc {A:Finset G} {J:ℕ}
   (hA:NB A J) {t q:G} (Ht:t≠q):
   (Finset.univ.filter (fun d:G=>t - d∈A/\q - d∈A)).card<=J:=by
 classical
 let sources:=Finset.univ.filter (fun d:G=>t - d∈A/\q - d∈A)
 let Im:=A.filter (fun a=>a+(q - t)∈A)
 have Hr:sources.card<=Im.card:=by
   apply Finset.card_le_card_of_injOn (fun d:G=>t - d)
   · intro d hd
     have hd':=(Finset.mem_filter.mp hd).2
     apply Finset.mem_filter.mpr
     refine ⟨hd'.1,?_⟩
     have heq:(t - d)+(q - t)=q - d:=by abel
     rw [heq]
     exact hd'.2
   · intro d hd e he hde
     exact sub_right_inj.mp hde
 exact Hr.trans (hA (q - t) (sub_ne_zero.mpr Ht.symm))
theorem oE (A T:Finset G):
   (∑ d:G,oO A T d^2)=
     ∑ t∈T,∑ q∈T,
       (Finset.univ.filter (fun d:G=>t - d∈A/\q - d∈A)).card:=by
 classical
 convert (sRC (α:=G) (β:=G) T
   (fun (d t:G)=>t - d∈A)) using 1
 · apply Finset.sum_congr rfl
   intro d hd
   unfold oO
   apply congrArg (fun U:Finset G=>U.card^2)
   ext t
   simp
 · apply Finset.sum_congr rfl
   intro t ht
   apply Finset.sum_congr rfl
   intro q hq
   apply congrArg Finset.card
   ext d
   simp
theorem Oo {A:Finset G}(T:Finset G){J:ℕ}
   (hA:NB A J):
   (∑d:G,oO A T d^2)<=
     A.card*T.card+J*T.card^2:=by
 classical
 rw [oE]
 calc
   (∑t∈T,∑q∈T,
       (Finset.univ.filter (fun d:G=>t-d∈A/\q-d∈A)).card)<=
       ∑_t∈T,(A.card+J*T.card):=by
     apply Finset.sum_le_sum
     intro t ht
     calc
       (∑q∈T,
           (Finset.univ.filter (fun d:G=>t-d∈A/\q-d∈A)).card)<=
           ∑q∈T,((if q=t then A.card else 0)+J):=by
         apply Finset.sum_le_sum
         intro q hq
         by_cases Hq:q=t
         · subst q
           simp [Fo]
         · simpa only [if_neg Hq,zero_add] using
             ccc hA (Ne.symm Hq)
       _=A.card+J*T.card:=by
         simp [Finset.sum_add_distrib,ht,Nat.mul_comm]
   _=A.card*T.card+J*T.card^2:=by
     simp only [Finset.sum_const,smul_eq_mul]
     ring
noncomputable def Hc (A T:Finset G)(R:ℝ):Finset G:=by
 classical
 exact Finset.univ.filter (fun d=>R<(oO A T d:ℝ))
theorem mh{A T:Finset G}{R:ℝ}{d:G}:
  d∈Hc A T R↔R<(oO A T d:ℝ):=by
 classical
 simp[Hc]
theorem Oc{A T:Finset G}
  {R:ℝ}{d:G}(hd:d∉Hc A T R):
  (oO A T d:ℝ)<=R:=by
 simpa only[mh,not_lt] using hd
theorem HG {A:Finset G}(T:Finset G)
  {J:ℕ}(hA:NB A J){R:ℝ}(hR:0<=R):
  ((Hc A T R).card:ℝ)*R^2<=
   (A.card:ℝ)*(T.card:ℝ)+(J:ℝ)*(T.card:ℝ)^2:=by
 classical
 calc
  ((Hc A T R).card:ℝ)*R^2=
    ∑_d∈Hc A T R,R^2:=by simp
  _<=∑d∈Hc A T R,(oO A T d:ℝ)^2:=by
   apply Finset.sum_le_sum
   intro d hd
   exact pow_le_pow_left₀ hR (le_of_lt (mh.mp hd)) 2
  _<=∑d:G,(oO A T d:ℝ)^2:=by
   apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
   intro d hd hnot
   positivity
  _<=(A.card:ℝ)*(T.card:ℝ)+(J:ℝ)*(T.card:ℝ)^2:=by
   exact_mod_cast Oo T hA
end Group
end GS.ME
end
end
section
namespace GS
structure RB where
 d:ℕ
 positive:0<d
abbrev tF[cfg:Inhabited RB]:ℕ:=cfg.default.d
theorem tp[cfg:Inhabited RB]:0<tF:=
 cfg.default.positive
theorem fp[Inhabited RB]:(0:ℝ)<tF:=by
 exact_mod_cast tp
end GS
section
open GS
section
namespace GS.Pr
noncomputable section
def L[Inhabited RB]:ℕ:=gp.degree tF
def el[Inhabited RB]:ℕ:=16*L*(L+1)
theorem eL[Inhabited RB]:2<=el:=by
 have h:=(gp.dg tF).1
 change 2<=16*gp.degree tF*(gp.degree tF+1)
 nlinarith
theorem ca [Inhabited RB]:(el:ℝ)=gp.el (L:ℝ):=by
 simp [el,gp.el]
theorem pG [Inhabited RB]:gp.PG (L:ℝ):=
 gp.bG tF
def alpha[Inhabited RB]:ℝ:=1/((2:ℝ)^20*(L:ℝ)^4)
def delta[Inhabited RB]:ℝ:=8*(L:ℝ)*((L:ℝ)+1)*alpha
def E1[Inhabited RB]:ℝ:=2*delta
def et[Inhabited RB]:ℝ:=1/(8*(el:ℝ))
def rP[Inhabited RB]:ℝ:=1-delta+alpha
def th[Inhabited RB](k:ℕ):ℝ:=(k:ℝ)^(-E1)
def N[Inhabited RB](k:ℕ):ℕ:=⌊(k:ℝ)^(2-delta)⌋₊
def nS[Inhabited RB](k:ℕ):ℕ:=N k/2
def R[Inhabited RB](k:ℕ):ℝ:=(k:ℝ)^delta
def M1[Inhabited RB](k:ℕ):ℕ:=⌊(k:ℝ)^alpha/2⌋₊
def rh[Inhabited RB](k:ℕ):ℕ:=
 ⌊(nS k:ℝ)*(M1 k:ℝ)/((16*(tF:ℝ))*(el:ℝ)*(k:ℝ))⌋₊
theorem ep [Inhabited RB]:0<el:=lt_of_lt_of_le (by decide:0<2) eL
theorem aP[Inhabited RB]:0<alpha:=pG.aP
theorem Dp[Inhabited RB]:0<delta:=pG.aP.trans pG.da
theorem dt[Inhabited RB]:delta<2:=by
 have h:2*delta<3/8:=pG.rH
 linarith
theorem Ep[Inhabited RB]:0<E1:=by unfold E1;linarith[Dp]
theorem eP[Inhabited RB]:0<et:=by rw[et,ca];exact pG.rmp
theorem eA[Inhabited RB]:(el:ℝ)*alpha=2*delta:=by rw[ca];exact pG.ea
theorem rbp [Inhabited RB]:0<rP:=lt_trans (by norm_num:(0:ℝ)<5/8) pG.RD
theorem rBG[Inhabited RB]:1-E1<rP:=pG.rds
theorem rbg[Inhabited RB]:(5/8:ℝ)<rP:=pG.RD
theorem rcp[Inhabited RB]:-3/8+delta-alpha<(0:ℝ):=pG.rrc
theorem Rn[Inhabited RB]:-3/8+delta<(0:ℝ):=pG.rbt
end
end GS.Pr
end
section
namespace GS.Asymptotics
open Filter Topology
open Pr
noncomputable section
theorem nf:Tendsto (fun x:ℝ=>⌊x⌋₊) atTop atTop:=
 tendsto_nat_floor_atTop
theorem lz {a:ℝ}(ha:0<a):
  Tendsto (fun k:ℕ=>Real.log (k:ℝ)/(k:ℝ)^a) atTop (𝓝 0):=
 (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp
  tendsto_natCast_atTop_atTop
theorem rnm {a:ℝ}(ha:0<a):
  Tendsto (fun k:ℕ=>(k:ℝ)^(-a)*Real.log (k:ℝ)) atTop (𝓝 0):=by
 apply (lz ha).congr
 intro k
 rw [Real.rpow_neg (Nat.cast_nonneg k)]
 ring
theorem rml {a:ℝ}(ha:a<0):
  Tendsto (fun k:ℕ=>(k:ℝ)^a*Real.log (k:ℝ)) atTop (𝓝 0):=by
 simpa only [neg_neg] using rnm (neg_pos.mpr ha)
theorem Na [Inhabited RB]:Tendsto N atTop atTop:=
 nf.comp (nt (sub_pos.mpr dt))
theorem nA [Inhabited RB]:Tendsto nS atTop atTop:=by
 apply tendsto_atTop.2
 intro b
 filter_upwards [Na.eventually_ge_atTop (2*b)] with k hk
 dsimp [nS]
 omega
theorem MT [Inhabited RB]:Tendsto M1 atTop atTop:=
 nf.comp
  ((nt aP).atTop_div_const (by norm_num:(0:ℝ)<2))
theorem ee[Inhabited RB]:∀ᶠ k in atTop,el<=M1 k:=
 MT.eventually_ge_atTop el
theorem Nq [Inhabited RB]:
  _root_.Asymptotics.IsEquivalent atTop (fun k:ℕ=>(N k:ℝ))
   (fun k:ℕ=>(k:ℝ)^(2-delta)):=
 _root_.Asymptotics.isEquivalent_nat_floor.comp_tendsto
  (nt (sub_pos.mpr dt))
theorem eQ [Inhabited RB]:
  _root_.Asymptotics.IsEquivalent atTop (fun k:ℕ=>(nS k:ℝ))
   (fun k:ℕ=>(k:ℝ)^(2-delta)/2):=by
 have he:=_root_.Asymptotics.isEquivalent_nat_floor.comp_tendsto
  ((nt (sub_pos.mpr dt)).atTop_div_const
   (by norm_num:(0:ℝ)<2))
 simpa only [Function.comp_def,Nat.floor_div_ofNat,nS,N] using he
theorem Me [Inhabited RB]:
  _root_.Asymptotics.IsEquivalent atTop (fun k:ℕ=>(M1 k:ℝ))
   (fun k:ℕ=>(k:ℝ)^alpha/2):=
 _root_.Asymptotics.isEquivalent_nat_floor.comp_tendsto
  ((nt aP).atTop_div_const (by norm_num:(0:ℝ)<2))
theorem RR [Inhabited RB]:
  _root_.Asymptotics.IsEquivalent atTop
   (fun k:ℕ=>(nS k:ℝ)*M1 k/(16*tF*el*(k:ℝ)))
   (fun k:ℕ=>(k:ℝ)^rP/(64*tF*el)):=by
 apply ((eQ.mul Me).div _root_.Asymptotics.IsEquivalent.refl).congr_right
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have hp:(0:ℝ)<k:=by exact_mod_cast hk
 change ((k:ℝ)^(2-delta)/2)*((k:ℝ)^alpha/2)/_=_
 rw [show rP=(2-delta+alpha)-1 by unfold rP;ring,
  Real.rpow_sub hp (2-delta+alpha) 1,Real.rpow_add hp (2-delta) alpha,Real.rpow_one]
 dsimp
 have hl:(0:ℝ)<el:=by exact_mod_cast ep
 field_simp [fp.ne',hl.ne',hp.ne']
 ring
theorem rA [Inhabited RB]:
  Tendsto (fun k:ℕ=>(nS k:ℝ)*(M1 k:ℝ)/
   ((16*(tF:ℝ))*(el:ℝ)*(k:ℝ))) atTop atTop:=by
 apply RR.symm.tendsto_atTop
 exact (nt rbp).atTop_div_const
  (mul_pos (mul_pos (by norm_num) fp) (by exact_mod_cast ep))
theorem rg [Inhabited RB]:
  _root_.Asymptotics.IsEquivalent atTop (fun k:ℕ=>(rh k:ℝ))
   (fun k:ℕ=>(k:ℝ)^rP/(64*tF*el)):=by
 apply _root_.Asymptotics.IsEquivalent.trans _ RR
 exact _root_.Asymptotics.isEquivalent_nat_floor.comp_tendsto rA
theorem Ra[Inhabited RB]:Tendsto rh atTop atTop:=
 nf.comp rA
theorem mH {m r:ℕ} (hr:2<=r) (hm:r<=m):
  ((m:ℝ)/2)*((m - 2).choose (r - 2):ℝ)/(m.choose r:ℝ)=
   (r:ℝ)*((r:ℝ) - 1)/(2*((m:ℝ) - 1)):=by
 have hc:(m.choose r:ℝ)≠0:=by
  exact_mod_cast (Nat.choose_pos hm).ne'
 have hm2:(2:ℝ)<=m:=by exact_mod_cast hr.trans hm
 have hm1:(m:ℝ) - 1≠0:=by linarith
 have he:(m.choose r:ℝ)*(r.choose 2:ℝ)=
   (m.choose 2:ℝ)*((m - 2).choose (r - 2):ℝ):=by
  exact_mod_cast (Nat.choose_mul (n:=m) (k:=r) (s:=2) hr)
 rw [Nat.cast_choose_two ℝ r,Nat.cast_choose_two ℝ m] at he
 field_simp at he
 field_simp [hc,hm1]
 nlinarith [he]
theorem Hf{x:ℝ}(hx:2<=x):x/2<=(⌊x⌋₊:ℝ):=by
 have hf:=Nat.lt_floor_add_one x
 linarith
theorem Hd{b d:ℕ}(hd:0<d)(HB:2*d<=b):
  (b:ℝ)/(2*(d:ℝ))<=((b/d:ℕ):ℝ):=by
 have hd0:(0:ℝ)<d:=by exact_mod_cast hd
 have Hh0:2*(d:ℝ)<=b:=by exact_mod_cast HB
 have hx:(2:ℝ)<=(b:ℝ)/(d:ℝ):=(le_div_iff₀ hd0).mpr Hh0
 have h:=Hf hx
 rw[Nat.floor_div_eq_div] at h
 simpa only[div_div,mul_comm] using h
theorem eJ:∀ᶠ p:ℕ in atTop,
  (J p:ℝ)<=10001*Real.log (p:ℝ):=by
 have hLO:Tendsto (fun p:ℕ=>Real.log (p:ℝ)) atTop atTop:=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have Hlo:Tendsto (fun p:ℕ=>Real.log (Real.log (p:ℝ))) atTop atTop:=
  Real.tendsto_log_atTop.comp hLO
 filter_upwards [hLO.eventually_ge_atTop 1,Hlo.eventually_ge_atTop 1]
  with p hp hpp
 have HN:0<=10000*Real.log (p:ℝ):=by positivity
 have Hn:0<Real.log (Real.log (p:ℝ)):=by linarith
 have hdiv:10000*Real.log (p:ℝ)/Real.log (Real.log (p:ℝ))<=
   10000*Real.log (p:ℝ):=by
  apply (div_le_iff₀ Hn).mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hpp HN
 have hc:=Nat.ceil_lt_add_one (div_nonneg HN (le_of_lt Hn))
 change (⌈10000*Real.log (p:ℝ)/Real.log (Real.log (p:ℝ))⌉₊:ℝ)<=_
 linarith
theorem lP {p:ℕ}(hp:2<=Nat.sqrt p):p<=(Nat.sqrt p)^4:=by
 have Hq:Nat.sqrt p+1<=Nat.sqrt p*Nat.sqrt p:=by
  have hm:=Nat.mul_le_mul_right (Nat.sqrt p) hp
  omega
 calc
  p<=(Nat.sqrt p+1)^2:=(Nat.lt_succ_sqrt' p).le
  _<=(Nat.sqrt p*Nat.sqrt p)^2:=Nat.pow_le_pow_left Hq _
  _=Nat.sqrt p^4:=by ring
theorem ej:∀ᶠ p:ℕ in atTop,
  (J p:ℝ)<=40004*Real.log (Nat.sqrt p:ℝ):=by
 filter_upwards [eJ,nT.eventually_ge_atTop 2,
  eventually_ge_atTop (1:ℕ)] with p hJ hk hp
 have hp0:(0:ℝ)<p:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
 have hpow:(p:ℝ)<=(Nat.sqrt p:ℝ)^(4:ℕ):=by
  exact_mod_cast lP hk
 have hLO:=Real.log_le_log hp0 hpow
 rw [Real.log_pow] at hLO
 norm_num only [Nat.cast_ofNat] at hLO
 linarith
theorem Jz {a:ℝ} (ha:a<0):
   Tendsto (fun p:ℕ=>(J p:ℝ)*(Nat.sqrt p:ℝ)^a) atTop (𝓝 0):=by
 have hu:Tendsto (fun p:ℕ=>40004*
     ((Nat.sqrt p:ℝ)^a*Real.log (Nat.sqrt p:ℝ))) atTop (𝓝 0):=by
   simpa only [mul_zero,Function.comp_def] using
     ((rml ha).comp nT).const_mul 40004
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
 · exact Eventually.of_forall fun p=>
     mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
 · filter_upwards [ej] with p hp
   have hh:=mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (Nat.cast_nonneg (Nat.sqrt p)) a)
   simpa only [mul_assoc,mul_comm,mul_left_comm] using hh
theorem JZ {a:ℝ}(ha:a<0):
  Tendsto (fun p:ℕ=>((J p:ℝ)+1)*(Nat.sqrt p:ℝ)^a) atTop (𝓝 0):=by
 simpa only [add_mul,one_mul,zero_add,Function.comp_def] using
  (Jz ha).add
   ((nZ ha).comp nT)
theorem ez {f:ℕ->ℝ}(hf:Tendsto f atTop atTop)
  {c:ℝ}(hc:0<c):
  Tendsto (fun k=>Real.exp (-c*f k)) atTop (𝓝 0):=by
 have hpo:=hf.const_mul_atTop hc
 have Hn:=tendsto_neg_atTop_atBot.comp hpo
 simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_atBot.comp Hn
end
end GS.Asymptotics
end
end
section
open GS
section
noncomputable section
namespace GS.RA
open Filter Topology
open scoped BigOperators
open Pr GS.Asymptotics
def cH(r:ℕ):ℝ:=1/((2:ℝ)^r*(r.factorial:ℝ))
def sS[Inhabited RB](k:ℕ):ℝ:=(nS k:ℝ)*((M1 k).choose el:ℝ)
theorem c1 [Inhabited RB](r:ℕ):
  _root_.Asymptotics.IsEquivalent atTop (fun k:ℕ=>((M1 k).choose r:ℝ))
   (fun k:ℕ=>cH r*(k:ℝ)^(alpha*(r:ℝ))):=by
 have h:=(isEquivalent_choose r).comp_tendsto MT
 apply (h.trans ((Me.pow r).div _root_.Asymptotics.IsEquivalent.refl)).congr_right
 exact Eventually.of_forall fun k=>by
  change ((k:ℝ)^alpha/2)^r/(r.factorial:ℝ)=_
  rw [div_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg k)]
  unfold cH
  ring
theorem sSe [Inhabited RB]:
  _root_.Asymptotics.IsEquivalent atTop sS
   (fun k:ℕ=>(cH el/2)*
    (k:ℝ)^(2-delta+alpha*(el:ℝ))):=by
 apply (eQ.mul (c1 el)).congr_right
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 change (k:ℝ)^(2-delta)/2*
   (cH el*(k:ℝ)^(alpha*(el:ℝ)))=_
 rw [Real.rpow_add Hk]
 ring
theorem rE {f g:ℕ->ℝ}{a b c d:ℝ}
  (hf:_root_.Asymptotics.IsEquivalent atTop f (fun k:ℕ=>c*(k:ℝ)^a))
  (hg:_root_.Asymptotics.IsEquivalent atTop g (fun k:ℕ=>d*(k:ℝ)^b))(u:ℝ):
  _root_.Asymptotics.IsEquivalent atTop (fun k:ℕ=>(k:ℝ)^u*f k/g k)
   (fun k:ℕ=>(c/d)*(k:ℝ)^(u+a-b)):=by
 have he:_root_.Asymptotics.IsEquivalent atTop
   (fun k:ℕ=>(k:ℝ)^u*f k/g k)
   (fun k:ℕ=>(k:ℝ)^u*(c*(k:ℝ)^a)/(d*(k:ℝ)^b)):=
  (_root_.Asymptotics.IsEquivalent.refl.mul hf).div hg
 apply he.congr_right
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have Hk:(0:ℝ)<k:=by exact_mod_cast Nat.zero_lt_one.trans_le hk
 rw [Real.rpow_sub Hk,Real.rpow_add Hk]
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring
theorem te {f:ℕ->ℝ}{c a:ℝ}
  (hf:_root_.Asymptotics.IsEquivalent atTop f (fun k=>c*(k:ℝ)^a))
  (ha:a<0):Tendsto f atTop (𝓝 0):=by
 apply hf.symm.tendsto_nhds
 simpa only [mul_zero] using (nZ ha).const_mul c
theorem esS [Inhabited RB]:∀ᶠ k in atTop,0<sS k:=by
 filter_upwards [nA.eventually_ge_atTop 1,ee]
  with k hn hM
 exact mul_pos (by exact_mod_cast Nat.zero_lt_one.trans_le hn)
  (by exact_mod_cast Nat.choose_pos hM)
end GS.RA
end
end
end
section
open GS
section
namespace GS.RT
open Filter Topology
open Pr GS.Asymptotics RA
noncomputable section
def mC[Inhabited RB]:ℝ:=((4*(tF:ℝ)):ℝ)^el/(el.factorial:ℝ)
def sO[Inhabited RB](k:ℕ):ℕ:=⌊(2*(tF:ℝ))*(k:ℝ)*th k⌋₊
def dO[Inhabited RB](k:ℕ):ℕ:=rh k/el
def dE[Inhabited RB](k:ℕ):ℕ:=122*H k+12*sO k
def dF[Inhabited RB](k:ℕ):ℝ:=(4*(k:ℝ)^2)^dE k
def dL [Inhabited RB](k:ℕ):ℝ:=
 (dE k:ℝ)*Real.log (4*(k:ℝ)^2)
def dB[Inhabited RB](k:ℕ):ℝ:=16*(k:ℝ)^2*mC/sS k
def Rt[Inhabited RB](k:ℕ):ℝ:=
 dF k*dB k^dO k
theorem mN [Inhabited RB] : 0 < mC := by
 exact div_pos (pow_pos (mul_pos (by norm_num) fp : (0 : ℝ) < (4 * (tF : ℝ))) _)
  (by exact_mod_cast Nat.factorial_pos el)
theorem sn[Inhabited RB](k:ℕ):0<=sS k:=by
 unfold sS
 positivity
theorem dN [Inhabited RB] (k:ℕ):0<=dB k:=by
 exact div_nonneg
  (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) mN.le)
  (sn k)
theorem Dn[Inhabited RB](k:ℕ):0<=dF k:=by
 unfold dF
 positivity
theorem Rg [Inhabited RB] (k:ℕ):0<=Rt k:=
 mul_nonneg (Dn k) (pow_nonneg (dN k) _)
theorem dz [Inhabited RB]:Tendsto dB atTop (𝓝 0):=by
 have hc:_root_.Asymptotics.IsEquivalent atTop
   (fun _:ℕ=>16*mC)
   (fun k:ℕ=>(16*mC)*(k:ℝ)^(0:ℝ)):=by
  simpa only [Real.rpow_zero,mul_one] using
   (_root_.Asymptotics.IsEquivalent.refl (u:=fun _:ℕ=>16*mC))
 have he:=rE hc sSe (2:ℝ)
 have Hx:(2:ℝ)+0 - (2-delta+alpha*(el:ℝ))<0:=by
  nlinarith [eA,Dp]
 apply (te he Hx).congr
 intro k
 unfold dB
 rw [Real.rpow_two]
 ring
theorem fb [Inhabited RB]{p k:ℕ}(hp:p<=4*k^2):
  2*(p:ℝ)*mC/(sS k/2)<=dB k:=by
 have hp':(p:ℝ)<=4*(k:ℝ)^2:=by exact_mod_cast hp
 unfold dB
 rw [div_div_eq_mul_div]
 apply div_le_div_of_nonneg_right _ (sn k)
 calc
  2*(p:ℝ)*mC*2=4*(p:ℝ)*mC:=by ring
  _<=4*(4*(k:ℝ)^2)*mC:=
   mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp' (by norm_num)) mN.le
  _=_:=by ring
theorem fx [Inhabited RB] {p k:ℕ} (hp:p<=4*k^2):
  (2*(p:ℝ)*mC/(sS k/2))^dO k<=
   dB k^dO k:=by
 apply pow_le_pow_left₀ _ (fb hp)
 exact div_nonneg
  (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg p)) mN.le)
  (div_nonneg (sn k) (by norm_num))
theorem sCC[Inhabited RB](k:ℕ):
  (sO k:ℝ)<=(2*(tF:ℝ))*(k:ℝ)*th k:=by
 apply Nat.floor_le
 unfold th
 positivity
theorem dT [Inhabited RB]:Tendsto dO atTop atTop:=by
 apply tendsto_atTop.2
 intro n
 filter_upwards [Ra.eventually_ge_atTop (n*el)] with k hk
 exact (Nat.le_div_iff_mul_le ep).2 hk
theorem Ed [Inhabited RB]:∀ᶠ k:ℕ in atTop,
  dL k<=(dO k:ℝ):=by
 let d:ℝ:=tF
 let l:ℝ:=el
 let c:ℝ:=1/(512*d*l^2)
 have hd:0<d:=fp
 have hl:0<l:=by dsimp [l];exact_mod_cast ep
 have hc:0<c:=by dsimp [c];positivity
 obtain ⟨f,hf,he⟩:=rg.exists_eq_mul
 filter_upwards [gs.lS rbg hc 488,
  gs.lS rBG hc (96*d),
  hf.eventually_const_lt (by norm_num:(1/2:ℝ)<1),he,eventually_ge_atTop (2:ℕ),
  Ra.eventually_ge_atTop (2*el)] with k hH hS hf he hk hb
 have HK:(2:ℝ)<=k:=by exact_mod_cast hk
 have Hk:(0:ℝ)<k:=by linarith
 have hLO:Real.log (4*(k:ℝ)^2)<=4*Real.log k:=by
  suffices Real.log (4*(k:ℝ)^2)<=Real.log ((k:ℝ)^4) by simpa only [Real.log_pow,Nat.cast_ofNat] using this
  apply Real.log_le_log (by positivity)
  nlinarith [mul_nonneg (sq_nonneg (k:ℝ)) (show 0<=(k:ℝ)^2-4 by nlinarith)]
 have Hr:=sCC k
 change (sO k:ℝ)<=(2*d)*(k:ℝ)*(k:ℝ)^(-E1) at Hr
 rw [Real.rpow_sub Hk,Real.rpow_one] at hS
 rw [Real.rpow_neg Hk.le] at Hr
 have Hh0:0<=Real.log k:=Real.log_nonneg (by linarith)
 have hh:(H k:ℝ)<=(k:ℝ)^(5/8:ℝ):=Nat.floor_le (by positivity)
 have cOS:dL k<=2*c*(k:ℝ)^rP:=by
  calc
   _<=(dE k:ℝ)*(4*Real.log k):=mul_le_mul_of_nonneg_left hLO (Nat.cast_nonneg _)
   _<=((122*(k:ℝ)^(5/8:ℝ))+12*((2*d)*(k:ℝ)*((k:ℝ)^E1)⁻¹))*(4*Real.log k):=by
    unfold dE
    push_cast
    gcongr
   _<=_:=by simp only [div_eq_mul_inv] at hS;linarith only [hH,hS]
 apply cOS.trans ((le_trans ?_ (Hd ep hb)):_<=(dO k:ℝ))
 change (rh k:ℝ)=f k*((k:ℝ)^rP/(64*d*l)) at he
 rw [he]
 change 2*c*(k:ℝ)^rP<=_/(2*l)
 dsimp only [c]
 field_simp
 nlinarith [mul_nonneg (by linarith:0<=f k - 1/2)
  (Real.rpow_nonneg (Nat.cast_nonneg k) rP)]
theorem Df [Inhabited RB]{k:ℕ}(hk:0<k):
  dF k=Real.exp (dL k):=by
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 have hb:0<4*(k:ℝ)^2:=by positivity
 unfold dF dL
 rw [←Real.log_pow]
 exact (Real.exp_log (pow_pos hb _)).symm
theorem EH [Inhabited RB]:∀ᶠ k:ℕ in atTop,
  Rt k<=Real.exp (-(dO k:ℝ)):=by
 filter_upwards [Ed,
  dz.eventually_lt_const (Real.exp_pos (-2)),
  eventually_ge_atTop (1:ℕ)] with k Ht HB hk
 have Hk:0<k:=Nat.zero_lt_one.trans_le hk
 calc
  Rt k<=dF k*Real.exp (-2)^dO k:=
   mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (dN k) HB.le _) (Dn k)
  _=Real.exp (dL k+(dO k:ℝ)*(-2)):=by
   rw [Df Hk,← Real.exp_nat_mul,← Real.exp_add]
  _<=Real.exp (-(dO k:ℝ)):=by
   apply Real.exp_le_exp.mpr
   linarith
theorem Rz [Inhabited RB]:Tendsto Rt atTop (𝓝 0):=by
 have hr:Tendsto (fun k:ℕ=>(dO k:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp dT
 have hu:Tendsto (fun k:ℕ=>Real.exp (-(dO k:ℝ))) atTop (𝓝 0):=by
  simpa only [neg_one_mul] using
   ez hr (by norm_num:(0:ℝ)<1)
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  (Eventually.of_forall Rg) EH
theorem PZ [Inhabited RB]:
  Tendsto (fun p:{p:ℕ//p.Prime}=>Rt (Nat.sqrt p.val))
   atTop (𝓝 0):=
 Rz.comp ps
end
end GS.RT
end
end
end
section
section
open GS
section
namespace GS.Hg
open scoped BigOperators Pointwise
open Filter Topology
open CM ME
universe u
noncomputable section
section Ic
variable{G:Type u}[AddCommGroup G][DecidableEq G]
def Hi (B T D:Finset G)(Rx:ℝ):Finset G:=by
 classical
 exact B.filter (fun u=>Rx<(oO D T u:ℝ))
theorem mI{B T D:Finset G}{Rx:ℝ}{u:G}:
  u∈Hi B T D Rx↔
   u∈B/\Rx<(oO D T u:ℝ):=by
 classical
 simp[Hi]
theorem HS(B T D:Finset G)(Rx:ℝ):
  Hi B T D Rx⊆B:=by
 intro u hu
 exact(mI.mp hu).1
theorem oI
  {B T D:Finset G}{Rx:ℝ}{u:G}
  (hu:u∈B \ Hi B T D Rx):
  (oO D T u:ℝ)<=Rx:=by
 rcases Finset.mem_sdiff.mp hu with ⟨Hu,HU⟩
 exact not_lt.mp (fun h=>HU (mI.mpr ⟨Hu,h⟩))
theorem HM {B T D:Finset G}{K:ℕ}{Rx:ℝ}
  (hca:∀ t∈T,rC B D t<=K):
  ((Hi B T D Rx).card:ℝ)*Rx<=
   (K:ℝ)*(T.card:ℝ):=by
 classical
 have hsum:(∑u∈B,oO D T u)<=K*T.card:=by
  simpa only [oO,RG.oS,Nat.mul_comm] using
   RG.SU hca
 calc
  ((Hi B T D Rx).card:ℝ)*Rx=
    ∑_u∈Hi B T D Rx,Rx:=by simp
  _<=∑u∈Hi B T D Rx,(oO D T u:ℝ):=by
   apply Finset.sum_le_sum
   intro u hu
   exact (mI.mp hu).2.le
  _<=∑u∈B,(oO D T u:ℝ):=by
   apply Finset.sum_le_sum_of_subset_of_nonneg (HS B T D Rx)
   intro u hu hnot
   positivity
  _<=(K:ℝ)*(T.card:ℝ):=by exact_mod_cast hsum
theorem Hb [Inhabited RB]{B T D:Finset G}{k:ℕ}{Rx:ℝ}
  (hca:∀ t:G,rC B D t<=5)
  (hT:T.card<=tF*k)(hR:0<Rx):
  ((Hi B T D Rx).card:ℝ)<=(5*(tF:ℝ))*(k:ℝ)/Rx:=by
 apply (le_div_iff₀ hR).2
 have hT':(T.card:ℝ)<=(tF:ℝ)*(k:ℝ):=by exact_mod_cast hT
 calc
  ((Hi B T D Rx).card:ℝ)*Rx<=5*(T.card:ℝ):=
   HM (fun t Ht=>hca t)
  _<=(5*(tF:ℝ))*(k:ℝ):=by linarith
end Ic
section Finite
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
theorem Hh [Inhabited RB] {A T:Finset G} {k J:ℕ}
  (hk:0<k) (Ak:A.card=k) (hT:T.card<=tF*k)
  (hco:NB A J)
  (hCO:((tF:ℝ)^2)*((J:ℝ)+1)<=(k:ℝ)^(1/8:ℝ)):
  (Hc A T ((k:ℝ)^(3/4:ℝ))).card<=Pr.H k:=by
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 have Ht:(T.card:ℝ)<=(tF:ℝ)*(k:ℝ):=by exact_mod_cast hT
 have Hr:=HG T hco
  (Real.rpow_nonneg (Nat.cast_nonneg k) (3/4:ℝ))
 rw [Ak] at Hr
 have Hq:(k:ℝ)*(T.card:ℝ)+(J:ℝ)*(T.card:ℝ)^2<=
   ((tF:ℝ)^2)*((J:ℝ)+1)*(k:ℝ)^2:=by
  calc
   (k:ℝ)*(T.card:ℝ)+(J:ℝ)*(T.card:ℝ)^2<=
     (k:ℝ)*((tF:ℝ)*(k:ℝ))+(J:ℝ)*((tF:ℝ)*(k:ℝ))^2:=by
    gcongr
   _<=((tF:ℝ)^2)*((J:ℝ)+1)*(k:ℝ)^2:=by
    have hd:(1:ℝ)<=tF:=by exact_mod_cast tp
    nlinarith [mul_nonneg (sq_nonneg (k:ℝ))
     (mul_nonneg (Nat.cast_nonneg tF) (sub_nonneg.mpr hd))]
 have hpow:(k:ℝ)^(1/8:ℝ)*(k:ℝ)^2=
   (k:ℝ)^(5/8:ℝ)*((k:ℝ)^(3/4:ℝ))^2:=by
  rw [← Real.rpow_mul_natCast Hk.le,← Real.rpow_two (k:ℝ),
   ← Real.rpow_add Hk,← Real.rpow_add Hk]
  norm_num
 apply Nat.le_floor
 apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (Real.rpow_pos_of_pos Hk _))).mp
 exact Hr.trans (Hq.trans ((mul_le_mul_of_nonneg_right hCO (sq_nonneg _)).trans_eq hpow))
omit [Fintype G] in
theorem cwh [Inhabited RB] {A T D:Finset G} {b k:ℕ} {Rx:ℝ}
   (Hn:Ml A D 6 b) (hT:T.card<=tF*k) (hR:0<Rx):
   ∃ E F:Finset G,E⊆A/\E.card<=b/\
     (∀ t,rC (A \ E) D t<=5)/\
     ((E∪F).card:ℝ)<=b+(5*(tF:ℝ))*k/Rx/\
     ∀ u∈A \ (E∪F),(oO D T u:ℝ)<=Rx:=by
 obtain ⟨E,hEA,hb,hca⟩:=mX Hn
 let F:=Hi (A \ E) T D Rx
 refine ⟨E,F,hEA,hb,hca,?_,?_⟩
 · exact (show ((E∪F).card:ℝ)<=(E.card:ℝ)+F.card by exact_mod_cast Finset.card_union_le E F).trans
     (add_le_add (Nat.cast_le.mpr hb) (Hb hca hT hR))
 · intro u hu
   apply oI (B:=A \ E)
   change u∈(A \ E) \ F
   simpa only [Finset.mem_sdiff,Finset.mem_union,not_or,and_assoc] using hu
end Finite
theorem eh [Inhabited RB]:∀ᶠ p:ℕ in atTop,
  0<Nat.sqrt p/\
  ((tF:ℝ)^2)*((Pr.J p:ℝ)+1)<=(Nat.sqrt p:ℝ)^(1/8:ℝ):=by
 have hli:Tendsto (fun p:ℕ=>
   ((tF:ℝ)^2)*(((Pr.J p:ℝ)+1)*
    (Nat.sqrt p:ℝ)^(-(1/8:ℝ)))) atTop (𝓝 0):=by
  simpa only [mul_zero] using
   (Asymptotics.JZ
    (a:=-(1/8:ℝ)) (by norm_num)).const_mul (((tF:ℝ)^2):ℝ)
 have hsm:∀ᶠ p:ℕ in atTop,
   ((tF:ℝ)^2)*(((Pr.J p:ℝ)+1)*
    (Nat.sqrt p:ℝ)^(-(1/8:ℝ)))<1:=
  (tendsto_order.1 hli).2 1 (by norm_num)
 filter_upwards [hsm,Asymptotics.nT.eventually_ge_atTop 1]
  with p hp hk
 have HK:0<Nat.sqrt p:=lt_of_lt_of_le Nat.zero_lt_one hk
 have Hk:(0:ℝ)<Nat.sqrt p:=by exact_mod_cast HK
 refine ⟨HK,?_⟩
 have hpow:0<(Nat.sqrt p:ℝ)^(1/8:ℝ):=Real.rpow_pos_of_pos Hk _
 rw [Real.rpow_neg Hk.le] at hp
 have hdiv:((tF:ℝ)^2)*((Pr.J p:ℝ)+1)/
   (Nat.sqrt p:ℝ)^(1/8:ℝ)<1:=by
  simpa only [div_eq_mul_inv,mul_assoc] using hp
 exact ((div_lt_one hpow).mp hdiv).le
end
end GS.Hg
end
section
namespace GS.DA
open Filter Topology Pr GS.Asymptotics DP
open scoped Pointwise
noncomputable section
universe u
theorem EU {ε C:ℝ}(hε:0<ε)(hC:0<=C):
  ∀ᶠ p:ℕ in atTop,
   ∀ (G:Type u)[AddCommGroup G][DecidableEq G][Fintype G],
   ∀ d:Finset G × Finset G × Finset G × Finset G,
   Fintype.card G=p->SC ε C (Nat.sqrt p) d->pb (Nat.sqrt p) d:=by
 filter_upwards [nT.eventually (eb hε hC)]
  with p hp
 intro G _ _ _ d Hr hd
 exact hp G d (Hr ▸ Nat.sqrt_le' p) hd
end
end GS.DA
end
end
section
open GS
section
noncomputable section
namespace GS.RA
open Filter Topology
open scoped BigOperators
open Pr GS.Asymptotics
def Rs [Inhabited RB](k:ℕ):ℝ:=
 (tF:ℝ)*(k:ℝ)*((M1 k-1).choose (el-1):ℝ)
def mO[Inhabited RB](k:ℕ):ℕ:=⌊(k:ℝ)^et⌋₊
def oC(k:ℕ):ℕ:=⌊(k:ℝ)^(3/4:ℝ)⌋₊
private theorem Ch {m d i j:ℕ}(hij:i<=j)(Hj:j<=d)(hdm:d<=m):
  (m-j).choose (d-j)<=(m-i).choose (d-i):=by
 rw [←Nat.choose_symm (Nat.sub_le_sub_right hdm j),
  ←Nat.choose_symm (Nat.sub_le_sub_right hdm i)]
 have h:m-j-(d-j)=m-i-(d-i):=by omega
 rw [h]
 exact Nat.choose_le_choose _ (by omega)
private theorem EC:∀ᶠ p:ℕ in atTop,
  (J p:ℝ)<=(Nat.sqrt p:ℝ)^(3/4:ℝ):=by
 filter_upwards [(Jz (a:=-(3/4)) (by norm_num)).eventually_lt_const
  (by norm_num:(0:ℝ)<1),nT.eventually_ge_atTop 1] with p hp hk
 have Hk:(0:ℝ)<Nat.sqrt p:=by exact_mod_cast hk
 rw [Real.rpow_neg Hk.le,← div_eq_mul_inv] at hp
 exact ((div_lt_one (Real.rpow_pos_of_pos Hk _)).mp hp).le
private theorem PF [Inhabited RB]{j:ℕ}(hj:j<=el):
  E1*(j:ℝ)+et*(j:ℝ)<1/4:=by
 have he:(el:ℝ)*E1<1/1024:=by rw [ca];exact pG.rrs
 have hel:(0:ℝ)<el:=by exact_mod_cast ep
 have het:(el:ℝ)*et=1/8:=by unfold et;field_simp
 have Hj:(j:ℝ)<=el:=by exact_mod_cast hj
 nlinarith [mul_le_mul_of_nonneg_right Hj (add_nonneg Ep.le eP.le)]
theorem Je {f:ℕ->ℝ}{c a:ℝ}
  (hf:_root_.Asymptotics.IsEquivalent atTop f (fun k=>c*(k:ℝ)^a))
  (ha:a<0):
  Tendsto (fun p:ℕ=>(J p:ℝ)*f (Nat.sqrt p)) atTop (𝓝 0):=by
 have he:_root_.Asymptotics.IsEquivalent atTop
   (fun p:ℕ=>(J p:ℝ)*f (Nat.sqrt p))
   (fun p:ℕ=>(J p:ℝ)*(c*(Nat.sqrt p:ℝ)^a)):=
  _root_.Asymptotics.IsEquivalent.refl.mul (hf.comp_tendsto nT)
 apply he.symm.tendsto_nhds
 simpa only [mul_assoc,mul_comm,mul_left_comm,mul_zero] using
  (Jz ha).const_mul c
theorem ip [Inhabited RB]{k:ℕ}(_hk:0<k)(j:ℕ):
  (th k^j)⁻¹=(k:ℝ)^(E1*(j:ℝ)):=by
 unfold th
 rw [←Real.rpow_mul_natCast (Nat.cast_nonneg k),←Real.rpow_neg (Nat.cast_nonneg k)]
 congr 1
 ring
theorem cpr [Inhabited RB] (j:ℕ) (hj:1<=j) (Hj:j<=el):
   Tendsto (fun p:ℕ=>
     RS.cB (Nat.sqrt p) (J p) (M1 (Nat.sqrt p))
       el 0 (th (Nat.sqrt p)) j/sS (Nat.sqrt p)) atTop (𝓝 0):=by
 let a:=E1*(j:ℝ)+1
 have h:a - (2-delta)<0:=by
   dsimp [a]
   have hδ:2*delta<3/8:=pG.rH
   linarith [PF Hj,mul_nonneg eP.le (Nat.cast_nonneg j:(0:ℝ)<=j)]
 have upper:Tendsto (fun k:ℕ=>(k:ℝ)^a/(nS k:ℝ)) atTop (𝓝 0):=by
   apply (_root_.Asymptotics.IsEquivalent.refl.div eQ).symm.tendsto_nhds
   have hz:Tendsto (fun k:ℕ=>(k:ℝ)^(a - (2-delta))*2) atTop (𝓝 0):=by
     simpa only [zero_mul] using (nZ h).mul_const 2
   apply hz.congr'
   filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
   have hpo:(0:ℝ)<k:=by exact_mod_cast hk
   dsimp
   rw [Real.rpow_sub hpo]
   ring
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
   (upper.comp nT)
 · exact Eventually.of_forall fun p=>div_nonneg
     (RS.cD _ _ _ _ _ _ (by unfold th;positivity))
     (RT.sn _)
 · filter_upwards [EC,nT.eventually ee,
     nT.eventually_ge_atTop 1] with p hJ hm hk
   let k:=Nat.sqrt p
   have Hk:(1:ℝ)<=k:=by exact_mod_cast hk
   have HK:(0:ℝ)<k:=lt_of_lt_of_le zero_lt_one Hk
   have Jk:(J p:ℝ)<=k:=hJ.trans (Real.rpow_le_self_of_one_le Hk (by norm_num))
   have Hx:(((if j=1 then k else J p):ℕ):ℝ)<=k:=by split_ifs<;>first | exact le_rfl | exact Jk
   have HB:((M1 k - j).choose (el-j):ℝ)<=(M1 k).choose el:=by
     exact_mod_cast (by simpa using Ch (i:=0) (Nat.zero_le j) Hj hm:
       (M1 k - j).choose (el-j)<=(M1 k).choose el)
   have hc:(0:ℝ)<(M1 k).choose el:=by exact_mod_cast Nat.choose_pos hm
   change RS.cB k _ _ _ _ _ _/_<=(k:ℝ)^a/_
   rw [RS.cB,if_neg (by omega:j≠0),if_pos Hj,
     ip (by omega:0<k),Nat.cast_mul]
   unfold sS
   calc
     _<=((k:ℝ)^(E1*j)*(k*((M1 k).choose el:ℝ)))/
         ((nS k:ℝ)*((M1 k).choose el:ℝ)):=by gcongr
     _=_:=by dsimp [a];rw [← mul_assoc,mul_div_mul_right _ _ hc.ne',Real.rpow_add HK,Real.rpow_one]
def Cc [Inhabited RB] (p:ℕ):ℝ:=
 ∑ j∈Finset.range el,((el*2).choose (j+1):ℝ)*
  RS.cB (Nat.sqrt p) (J p) (M1 (Nat.sqrt p))
   el 0 (th (Nat.sqrt p)) (j+1)
theorem TE [Inhabited RB]:
  Tendsto (fun p:ℕ=>Cc p/sS (Nat.sqrt p)) atTop (𝓝 0):=by
 have hsum:Tendsto (fun p:ℕ=>∑ j∈Finset.range el,
   ((el*2).choose (j+1):ℝ)*
    (RS.cB (Nat.sqrt p) (J p) (M1 (Nat.sqrt p))
     el 0 (th (Nat.sqrt p)) (j+1)/sS (Nat.sqrt p))) atTop
   (𝓝 (∑ _j∈Finset.range el,(0:ℝ))):=by
  apply tendsto_finsetSum
  intro j hj
  have Hj:j+1<=el:=by have:=Finset.mem_range.mp hj;omega
  simpa only [mul_zero] using
   (cpr (j+1) (by omega) Hj).const_mul
    (((el*2).choose (j+1):ℝ))
 simpa only [Cc,Finset.sum_div,mul_div_assoc,Finset.sum_const_zero] using hsum
theorem tz [Inhabited RB]:
  Tendsto (fun k=>th k*R k) atTop (𝓝 0):=by
 apply (nZ (neg_lt_zero.mpr Dp)).congr'
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have Hk:(0:ℝ)<k:=by exact_mod_cast Nat.zero_lt_one.trans_le hk
 dsimp [th,R]
 rw [←Real.rpow_add Hk]
 congr 1
 unfold E1
 ring
theorem Mq {f g:ℕ->ℝ}{a b c d:ℝ}
  (hf:_root_.Asymptotics.IsEquivalent atTop f (fun k:ℕ=>c*(k:ℝ)^a))
  (hg:_root_.Asymptotics.IsEquivalent atTop g (fun k:ℕ=>d*(k:ℝ)^b)):
  _root_.Asymptotics.IsEquivalent atTop (fun k:ℕ=>f k*g k)
   (fun k:ℕ=>(c*d)*(k:ℝ)^(a+b)):=by
 apply (hf.mul hg).congr_right
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have Hk:(0:ℝ)<k:=by exact_mod_cast Nat.zero_lt_one.trans_le hk
 change (c*(k:ℝ)^a)*(d*(k:ℝ)^b)=_
 rw [Real.rpow_add Hk]
 ring
theorem mOt [Inhabited RB] : Tendsto mO atTop atTop :=
  nf.comp (nt eP)

def mm [Inhabited RB] (k j : ℕ) : ℝ := ((el * mO k).choose j : ℝ)

private theorem mCl [Inhabited RB] (k j : ℕ) :
    mm k j <= (el : ℝ)^j * (k : ℝ)^(et * (j:ℝ)) := by
  have hf : (mO k : ℝ) <= (k : ℝ)^et := Nat.floor_le (by positivity)
  calc
    _ <= ((el : ℝ) * (mO k : ℝ))^j := by
      unfold mm
      exact_mod_cast Nat.choose_le_pow (el * mO k) j
    _ <= ((el : ℝ) * (k : ℝ)^et)^j := by gcongr
    _ = _ := by rw [mul_pow, Real.rpow_mul_natCast (Nat.cast_nonneg k)]

private theorem rcl {r Q J M d j : ℕ} (hj : 1 <= j) (Hj : j <= d) (hM : d <= M) :
    rb.Rb r Q J M d j <=
      (j + max Q J) * (M-1).choose (d-1) := by
  simp only [rb.Rb, if_neg (by omega : j ≠ 0), if_pos Hj, add_mul]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (Ch hj Hj hM))
  split_ifs with Ht Hr
  · exact Nat.mul_le_mul (le_max_left _ _) (Ch (by omega) (by omega) hM)
  · exact Nat.mul_le_mul (le_max_right _ _) (Ch (by omega) (by omega) hM)
  · exact Nat.zero_le _

theorem rpr [Inhabited RB] (j : ℕ) (hj : 1 <= j) (Hj : j <= el) :
    Tendsto (fun p : ℕ => mm (Nat.sqrt p) j *
      rb.rB (tF * Nat.sqrt p)
        (oC (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) el
        (th (Nat.sqrt p)) j / Rs (Nat.sqrt p)) atTop (𝓝 0) := by
  let e := et * (j:ℝ) + E1 * (j:ℝ) + 3/4 - 1
  let C := (el:ℝ)^j * ((j:ℝ)+1) / tF
  have he : e < 0 := by dsimp [e]; linarith [PF Hj]
  have hu : Tendsto (fun k:ℕ => C * (k:ℝ)^e) atTop (𝓝 0) := by
    simpa only [mul_zero] using (nZ he).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hu.comp nT)
  · exact Eventually.of_forall fun p => div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (RS.rn _ _ _ _ _ _ (by unfold th; positivity)))
      (by unfold Rs; positivity)
  · filter_upwards [EC, nT.eventually ee,
      nT.eventually_ge_atTop 1] with p hJ hm hk
    let k := Nat.sqrt p
    have HK : (1:ℝ) <= k := by exact_mod_cast hk
    have Hk : (0:ℝ) < k := lt_of_lt_of_le zero_lt_one HK
    let b : ℝ := (k:ℝ)^(3/4:ℝ)
    have hb : 1 <= b := Real.one_le_rpow HK (by norm_num)
    have Hx : ((max (oC k) (J p) : ℕ) : ℝ) <= b := by
      rw [Nat.cast_max]
      exact max_le (Nat.floor_le (by positivity)) hJ
    have hco : ((j + max (oC k) (J p) : ℕ) : ℝ) <= ((j:ℝ)+1)*b := by
      rw [Nat.cast_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ) <= j) (sub_nonneg.mpr hb)]
    let n : ℝ := ((M1 k - 1).choose (el-1) : ℝ)
    have hn : 0 < n := by dsimp [n]; exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hm 1)
    have Hn : (rb.Rb (tF*k) (oC k)
        (J p) (M1 k) el j : ℝ) <= ((j:ℝ)+1)*b*n := by
      exact (show _ <= (((j + max (oC k) (J p) : ℕ) : ℝ)*n) by
        dsimp only [n]
        exact_mod_cast rcl (r := tF*k) (Q := oC k) (J := J p) hj Hj hm).trans
          (mul_le_mul_of_nonneg_right hco hn.le)
    change mm k j * _ / Rs k <= C * (k:ℝ)^e
    rw [rb.rB, ip (by omega : 0 < k)]
    calc
      _ <= ((el:ℝ)^j*(k:ℝ)^(et*j)) * ((k:ℝ)^(E1*j) * (((j:ℝ)+1)*b*n)) /
          ((tF:ℝ)*k*n) := by
        unfold Rs
        gcongr
        exact mCl k j
      _ = _ := by
        dsimp [C, e, b]
        rw [Real.rpow_sub Hk, Real.rpow_add Hk, Real.rpow_add Hk, Real.rpow_one]
        field_simp [fp.ne', Hk.ne', hn.ne']

def rd [Inhabited RB] (p : ℕ) : ℝ :=
  ∑ j ∈ Finset.range el, mm (Nat.sqrt p) (j + 1) *
    rb.rB (tF * Nat.sqrt p)
      (oC (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) el
      (th (Nat.sqrt p)) (j + 1)

theorem RZ [Inhabited RB] :
    Tendsto (fun p : ℕ => rd p / Rs (Nat.sqrt p)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun p : ℕ => ∑ j ∈ Finset.range el,
      mm (Nat.sqrt p) (j + 1) *
        rb.rB (tF * Nat.sqrt p)
          (oC (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) el
          (th (Nat.sqrt p)) (j + 1) / Rs (Nat.sqrt p)) atTop
      (𝓝 (∑ _j ∈ Finset.range el, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro j hj
    exact rpr (j + 1) (by omega)
      (by have := Finset.mem_range.mp hj; omega)
  simpa only [rd, Finset.sum_div, Finset.sum_const_zero] using hsum

theorem erS [Inhabited RB] : ∀ᶠ k in atTop, 0 < Rs k := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), ee] with k hk hM
  unfold Rs
  exact mul_pos (mul_pos fp (by exact_mod_cast Nat.zero_lt_one.trans_le hk))
    (by exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hM 1))

theorem eM [Inhabited RB] : ∀ᶠ k in atTop,
    2 * M1 k * (M1 k - 2).choose (el - 2) <= (M1 k).choose el := by
  filter_upwards [MT.eventually_ge_atTop (2*el^2+2), ee] with k hk hm
  have h : 2*(el:ℝ)^2+2 <= M1 k := by exact_mod_cast hk
  have hpo : 0 < 2*((M1 k:ℝ)-1) := by nlinarith [sq_nonneg (el:ℝ)]
  have hc : (0:ℝ) < (M1 k).choose el := by exact_mod_cast Nat.choose_pos hm
  have bound := mH eL hm
  have Hr : (el:ℝ)*(el-1:ℝ) / (2*((M1 k:ℝ)-1)) <= 1/4 := by
    apply (div_le_iff₀ hpo).2
    nlinarith [Nat.cast_nonneg el (α := ℝ)]
  have hsm := (div_le_iff₀ hc).1 (bound.le.trans Hr)
  exact_mod_cast (show 2*(M1 k:ℝ)*((M1 k-2).choose (el-2):ℝ) <= ((M1 k).choose el:ℝ) by linarith)

theorem kz [Inhabited RB] :
    Tendsto (fun k : ℕ => (k : ℝ) * (3 / 4 : ℝ) ^ mO k) atTop (𝓝 0) := by
  let c : ℝ := -Real.log (3 / 4 : ℝ)
  have hc : 0 < c := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hu : Tendsto (fun k : ℕ => Real.exp (-(c / 4) * (k : ℝ) ^ et))
      atTop (𝓝 0) := ez (nt eP)
        (div_pos hc (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun k => mul_nonneg (Nat.cast_nonneg _) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ),
      (nt eP).eventually_ge_atTop 2,
      (lz eP).eventually_lt_const
        (div_pos hc (by norm_num : (0 : ℝ) < 4))] with k hk hpow hLO
    have Hk : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_one.trans_le hk
    have Hw : 0 < (k : ℝ) ^ et := Real.rpow_pos_of_pos Hk _
    have Hlo : Real.log (k : ℝ) <= c / 4 * (k : ℝ) ^ et :=
      ((div_lt_iff₀ Hw).1 hLO).le
    have hz : (k : ℝ) ^ et / 2 <= (mO k : ℝ) := Hf hpow
    have Hx : Real.log (k : ℝ) + (mO k : ℝ) * Real.log (3 / 4 : ℝ) <=
        -(c / 4) * (k : ℝ) ^ et := by
      have Hr := mul_le_mul_of_nonneg_left hz hc.le
      dsimp [c] at Hr Hlo ⊢
      linarith
    calc
      (k : ℝ) * (3 / 4 : ℝ) ^ mO k =
          Real.exp (Real.log (k : ℝ) + (mO k : ℝ) * Real.log (3 / 4 : ℝ)) := by
        rw [Real.exp_add, Real.exp_log Hk, Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 3 / 4)]
      _ <= _ := Real.exp_le_exp.mpr Hx

theorem nE [Inhabited RB] :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => (N k : ℝ))
      (fun k : ℕ => 1 * (k : ℝ) ^ (2 - delta)) := by
  simpa only [one_mul] using Nq

theorem Hm :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => (H k : ℝ))
      (fun k : ℕ => 1 * (k : ℝ) ^ (5 / 8 : ℝ)) := by
  simpa only [one_mul] using He

theorem m1 [Inhabited RB] :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => (M1 k : ℝ))
      (fun k : ℕ => (1 / 2 : ℝ) * (k : ℝ) ^ alpha) := by
  apply Me.congr_right
  exact Eventually.of_forall fun _ => by ring

theorem N1 [Inhabited RB] :
    _root_.Asymptotics.IsEquivalent atTop (fun k : ℕ => (N k : ℝ) * (M1 k : ℝ))
      (fun k : ℕ => (1 / 2 : ℝ) * (k : ℝ) ^ (2 - delta + alpha)) := by
  simpa only [one_mul] using Mq nE m1

theorem oe :
    _root_.Asymptotics.IsEquivalent atTop (fun _ : ℕ => (1 : ℝ))
      (fun k : ℕ => 1 * (k : ℝ) ^ (0 : ℝ)) := by
  simp only [Real.rpow_zero, one_mul]
  exact _root_.Asymptotics.IsEquivalent.refl

theorem rbu [Inhabited RB] :
    Tendsto (fun k : ℕ => (k : ℝ) / (N k : ℝ)) atTop (𝓝 0) := by
  have he := rE oe nE 1
  have hn : (1 : ℝ) + 0 - (2 - delta) < 0 := by
    linarith [Rn]
  simpa only [Real.rpow_one, mul_one] using te he hn

theorem rJ [Inhabited RB] :
    Tendsto (fun p : ℕ => (J p : ℝ) *
      ((Nat.sqrt p : ℝ) * (H (Nat.sqrt p) : ℝ) / (N (Nat.sqrt p) : ℝ))) atTop (𝓝 0) := by
  have he := rE Hm nE 1
  have hn : (1 : ℝ) + 5 / 8 - (2 - delta) < 0 := by
    linarith [Rn]
  simpa only [Real.rpow_one] using Je he hn

theorem rdH [Inhabited RB] :
    Tendsto (fun k : ℕ => (k : ℝ) * (H k : ℝ) / ((N k : ℝ) * (M1 k : ℝ)))
      atTop (𝓝 0) := by
  have he := rE Hm N1 1
  have hn : (1 : ℝ) + 5 / 8 - (2 - delta + alpha) < 0 := by
    linarith [rcp]
  simpa only [Real.rpow_one] using te he hn

theorem rdR [Inhabited RB] :
    Tendsto (fun k : ℕ => (k : ℝ) * (k : ℝ) / R k /
      ((N k : ℝ) * (M1 k : ℝ))) atTop (𝓝 0) := by
  have he := rE oe N1 (2 - delta)
  have hn : (2 - delta) + 0 - (2 - delta + alpha) < 0 := by linarith [aP]
  apply (te he hn).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have Hk : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_one.trans_le hk
  rw [Real.rpow_sub Hk, Real.rpow_two]
  unfold R
  ring

def rL [Inhabited RB] (p : ℕ) : ℝ :=
  let k := Nat.sqrt p
  (5 * (tF : ℝ)) * (k : ℝ) * (1 + (H k : ℝ) * (J p : ℝ)) * (M1 k : ℝ) +
    (tF : ℝ) * (k : ℝ) * (30 * (H k : ℝ) + (5 * (tF : ℝ)) * (k : ℝ) / R k)

theorem rLr [Inhabited RB] :
    Tendsto (fun p : ℕ => rL p /
      ((N (Nat.sqrt p) : ℝ) * (M1 (Nat.sqrt p) : ℝ))) atTop (𝓝 0) := by
  let d : ℝ := tF
  have h₁ := (rbu.comp nT).const_mul (5*d)
  have h₂ := rJ.const_mul (5*d)
  have h₃ := (rdH.comp nT).const_mul (30*d)
  have H4 := (rdR.comp nT).const_mul (5*d^2)
  have h := ((h₁.add h₂).add h₃).add H4
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [(Na.comp nT).eventually_ge_atTop 1,
    (MT.comp nT).eventually_ge_atTop 1] with p hN hM
  have hn : (N (Nat.sqrt p):ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hm : (M1 (Nat.sqrt p):ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  dsimp [rL,d]
  field_simp [hn,hm]
  ring

theorem ew [Inhabited RB] : ∀ᶠ p : ℕ in atTop,
    let k := Nat.sqrt p
    ((nS k : ℝ) + (5 * (tF : ℝ)) * (k : ℝ) * (1 + (H k : ℝ) * (J p : ℝ))) * (M1 k : ℝ) +
      (tF : ℝ) * (k : ℝ) * (30 * (H k : ℝ) + (5 * (tF : ℝ)) * (k : ℝ) / R k) <=
        (N k : ℝ) * (M1 k : ℝ) := by
  filter_upwards [rLr.eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 2),
    (Na.comp nT).eventually_ge_atTop 1,
    (MT.comp nT).eventually_ge_atTop 1]
    with p hsm hN hM
  have Hn : (0 : ℝ) < N (Nat.sqrt p) := by exact_mod_cast Nat.zero_lt_one.trans_le hN
  have hM0 : (0 : ℝ) < M1 (Nat.sqrt p) := by exact_mod_cast Nat.zero_lt_one.trans_le hM
  have hLO := (div_lt_iff₀ (mul_pos Hn hM0)).1 hsm
  have hn : 2 * nS (Nat.sqrt p) <= N (Nat.sqrt p) := by unfold nS; omega
  have HN : 2 * (nS (Nat.sqrt p) : ℝ) <= (N (Nat.sqrt p) : ℝ) := by exact_mod_cast hn
  have Hr := mul_le_mul_of_nonneg_right HN hM0.le
  dsimp only [rL] at hLO
  dsimp only
  nlinarith

theorem CQ [Inhabited RB] (p v : ℕ) :
    (∑ j ∈ Finset.range (el+1), ((el*2).choose j : ℝ) *
      RS.cB (Nat.sqrt p) (J p) (M1 (Nat.sqrt p)) el v
        (th (Nat.sqrt p)) j) = (v:ℝ) + Cc p := by
  rw [Finset.sum_range_succ', add_comm (v:ℝ)]
  simp only [Cc, RS.cB, Nat.choose_zero_right,
    Nat.cast_one, one_mul, if_true, Nat.add_one_ne_zero, if_false]

theorem nO [Inhabited RB] (p : ℕ) : 0 <= Cc p := by
  unfold Cc
  exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
    (RS.cD _ _ _ _ _ _
      (Real.rpow_nonneg (Nat.cast_nonneg (Nat.sqrt p)) (-E1)))

theorem Rq [Inhabited RB] (p : ℕ) :
    (∑ j ∈ Finset.range (el + 1), mm (Nat.sqrt p) j *
      rb.rB (tF * Nat.sqrt p)
        (oC (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) el
        (th (Nat.sqrt p)) j) = Rs (Nat.sqrt p) + rd p := by
  rw [Finset.sum_range_succ']
  have hz : mm (Nat.sqrt p) 0 *
      rb.rB (tF * Nat.sqrt p)
        (oC (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) el
        (th (Nat.sqrt p)) 0 = Rs (Nat.sqrt p) := by
    simp [mm, rb.rB,
      rb.Rb, Rs, Nat.cast_mul]
  change rd p + _ = _
  rw [hz, add_comm]

theorem TH [Inhabited RB] : ∀ᶠ p : ℕ in atTop,
    0 < Rs (Nat.sqrt p) /\
      (Rs (Nat.sqrt p) + rd p) / (2 * Rs (Nat.sqrt p)) <= 3/4 := by
  filter_upwards [nT.eventually erS,
    RZ.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)]
    with p hp hc
  exact ⟨hp, (div_le_iff₀ (by positivity)).2 (by linarith [(div_lt_iff₀ hp).1 hc])⟩

def cF [Inhabited RB] (p : ℕ) : ℝ :=
  let ratio := (4 / 3 : ℝ) * (Cc p / sS (Nat.sqrt p))
  9 * (2 * ratio + ratio ^ 2 + 2 * (el : ℝ) *
    (th (Nat.sqrt p) * R (Nat.sqrt p)))

theorem ZE [Inhabited RB] : Tendsto cF atTop (𝓝 0) := by
  have hc := TE.const_mul (4 / 3 : ℝ)
  have hR := (tz.comp nT).const_mul (2 * (el : ℝ))
  have hli := (((hc.const_mul 2).add (hc.pow 2)).add hR).const_mul 9
  change Tendsto (fun p : ℕ => 9 *
    (2 * ((4 / 3 : ℝ) * (Cc p / sS (Nat.sqrt p))) +
      ((4 / 3 : ℝ) * (Cc p / sS (Nat.sqrt p))) ^ 2 +
      2 * (el : ℝ) * (th (Nat.sqrt p) * R (Nat.sqrt p)))) atTop (𝓝 0)
  simpa only [Function.comp_def, mul_zero, zero_mul, pow_two, add_zero] using hli

theorem ctr [Inhabited RB] (p : ℕ) {v C : ℝ}
    (hA : 0 < sS (Nat.sqrt p))
    (hv : (3 / 4 : ℝ) * sS (Nat.sqrt p) <= v)
    (hC : 0 <= C) (hhC : C <= Cc p) :
    9 * (2 * (C / v) + (C / v) ^ 2 +
      2 * (el : ℝ) * R (Nat.sqrt p) * th (Nat.sqrt p)) <= cF p := by
  let ratio := (4 / 3 : ℝ) * (Cc p / sS (Nat.sqrt p))
  have Hv : 0 < v := (mul_pos (by norm_num) hA).trans_le hv
  have Hr : 0 <= ratio := mul_nonneg (by norm_num)
    (div_nonneg (nO p) hA.le)
  have Hh0 : 0 <= C / v := div_nonneg hC Hv.le
  have HV : C / v <= ratio := by
    apply (div_le_iff₀ Hv).2
    calc
      C <= Cc p := hhC
      _ = ratio * ((3 / 4 : ℝ) * sS (Nat.sqrt p)) := by
        dsimp [ratio]
        field_simp [hA.ne']
      _ <= ratio * v := mul_le_mul_of_nonneg_left hv Hr
  have Hq : (C / v) ^ 2 <= ratio ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr HV) (add_nonneg Hr Hh0)]
  change _ <= 9 * (2 * ratio + ratio ^ 2 +
    2 * (el : ℝ) * (th (Nat.sqrt p) * R (Nat.sqrt p)))
  nlinarith

theorem sQ [Inhabited RB] (p : ℕ) {v K : ℝ}
    (hA : 0 < sS (Nat.sqrt p))
    (hv : (3 / 4 : ℝ) * sS (Nat.sqrt p) <= v)
    (Hk : v <= K) (Kh : K <= v + Cc p) :
    (K ^ 2 - v ^ 2 + 2 * v ^ 2 * ((el : ℝ) * R (Nat.sqrt p)) * th (Nat.sqrt p)) /
      (v - sS (Nat.sqrt p) / 2) ^ 2 <= cF p := by
  let C : ℝ := K - v
  let D : ℝ := 2 * (C / v) + (C / v) ^ 2 +
    2 * (el : ℝ) * R (Nat.sqrt p) * th (Nat.sqrt p)
  have hC : 0 <= C := sub_nonneg.mpr Hk
  have hhC : C <= Cc p := by dsimp [C]; linarith
  have Hv : 0 < v := (mul_pos (by norm_num) hA).trans_le hv
  have hga : v / 3 <= v - sS (Nat.sqrt p) / 2 := by linarith
  have Hh0 : 0 < v - sS (Nat.sqrt p) / 2 :=
    (div_pos Hv (by norm_num)).trans_le hga
  have hD : 0 <= D := by
    dsimp [D]
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (div_nonneg hC Hv.le))
      (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg (Nat.sqrt p)) delta))
        (Real.rpow_nonneg (Nat.cast_nonneg (Nat.sqrt p)) (-E1)))
  have HN : K ^ 2 - v ^ 2 +
      2 * v ^ 2 * ((el : ℝ) * R (Nat.sqrt p)) * th (Nat.sqrt p) = v ^ 2 * D := by
    dsimp [D, C]
    field_simp [Hv.ne']
    ring
  have hs := pow_le_pow_left₀ (div_nonneg Hv.le (by norm_num : (0 : ℝ) <= 3)) hga 2
  have Hq : v ^ 2 <= 9 * (v - sS (Nat.sqrt p) / 2) ^ 2 := by nlinarith
  have Hn : (K ^ 2 - v ^ 2 +
      2 * v ^ 2 * ((el : ℝ) * R (Nat.sqrt p)) * th (Nat.sqrt p)) /
        (v - sS (Nat.sqrt p) / 2) ^ 2 <= 9 * D := by
    apply (div_le_iff₀ (pow_pos Hh0 2)).2
    rw [HN]
    have hh := mul_le_mul_of_nonneg_right Hq hD
    nlinarith
  exact Hn.trans (ctr p hA hv hC hhC)

theorem rG [Inhabited RB] (k : ℕ) (hk : 0 < k) :
    (rh k : ℝ) * (2 * Rs k) <= sS k / 8 := by
  have Hk : (0 : ℝ) < k := by exact_mod_cast hk
  have hel : (0 : ℝ) < el := by exact_mod_cast ep
  have HB : (M1 k : ℝ) * ((M1 k - 1).choose (el - 1) : ℝ) =
      (el : ℝ) * ((M1 k).choose el : ℝ) := by
    have hn := (Nat.choose_mul (n := M1 k) (k := el) (s := 1) ep).symm
    simpa only [Nat.choose_one_right, Nat.cast_mul, mul_comm] using
      congrArg (fun n : ℕ => (n : ℝ)) hn
  have Hr : (rh k : ℝ) <=
      (nS k : ℝ) * (M1 k : ℝ) / ((16 * (tF : ℝ)) * (el : ℝ) * (k : ℝ)) :=
    Nat.floor_le (by positivity)
  have HR : 0 <= 2 * Rs k := by unfold Rs; positivity
  calc
    (rh k : ℝ) * (2 * Rs k) <=
        ((nS k : ℝ) * (M1 k : ℝ) / ((16 * (tF : ℝ)) * (el : ℝ) * (k : ℝ))) *
          (2 * Rs k) := mul_le_mul_of_nonneg_right Hr HR
    _ = (nS k : ℝ) *
        ((M1 k : ℝ) * ((M1 k - 1).choose (el - 1) : ℝ)) / (8 * (el : ℝ)) := by
      unfold Rs
      field_simp [Hk.ne', hel.ne', fp.ne']
      ring
    _ = sS k / 8 := by
      rw [HB]
      unfold sS
      field_simp [hel.ne']

theorem eY [Inhabited RB] : ∀ᶠ p : ℕ in atTop,
    cF p + (Nat.sqrt p : ℝ) *
      (3 / 4 : ℝ) ^ mO (Nat.sqrt p) + (1 / 2 : ℝ) < 1 := by
  have hz := kz.comp nT
  have Ht : Tendsto (fun p : ℕ => cF p + (Nat.sqrt p : ℝ) *
      (3 / 4 : ℝ) ^ mO (Nat.sqrt p) + (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [Function.comp_def, zero_add] using
      (ZE.add hz).add_const (1 / 2 : ℝ)
  exact Ht.eventually_lt_const (by norm_num)

end GS.RA

end

end

end

section
open GS

section

namespace GS.RO

open scoped BigOperators Pointwise Classical

open Filter Topology Pr RS RG RA

open CM SP DP DA

open rb

noncomputable section

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

abbrev Ds (G : Type u) := Finset G × Finset G × Finset G × Finset G

def rf (h s : ℕ) : Finset (Ds G) :=
  (DC.pF Finset.univ h s).filter
    (fun d => d.2.2.1.card <= 30 * h + 5 * d.2.2.2.card)

theorem mD {G : Type*} [DecidableEq G] [Fintype G] {D E0 P S : Finset G} {h s : ℕ} :
    (D, E0, P, S) ∈ rf h s ↔
      D.card <= h /\ E0.card <= 30 * h /\ P.card <= 30 * h + 5 * S.card /\ S.card <= s := by
  constructor
  · intro hd
    obtain ⟨HB, Ht⟩ := Finset.mem_filter.mp hd
    obtain ⟨hD, hE, hP, hS⟩ :=
      (DC.md Finset.univ D E0 P S h
        (30 * h) (30 * h + 5 * s) s).mp HB
    exact ⟨hD.2, hE.2, Ht, hS.2⟩
  · rintro ⟨hD, hE, hP, hS⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hP⟩
    apply (DC.md Finset.univ D E0 P S h
      (30 * h) (30 * h + 5 * s) s).mpr
    exact ⟨⟨Finset.subset_univ _, hD⟩, ⟨Finset.subset_univ _, hE⟩,
      ⟨Finset.subset_univ _, hP.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hS) _)⟩,
      ⟨Finset.subset_univ _, hS⟩⟩

theorem ry {G : Type*} [DecidableEq G] [Fintype G] (h s : ℕ) (hp : 2 <= Fintype.card G) :
    (rf (G := G) h s).card <=
      (Fintype.card G) ^ (122 * h + 12 * s) := by
  calc
    _ <= (DC.pF (Finset.univ : Finset G) h s).card :=
      Finset.card_filter_le _ _
    _ <= _ := by
      simpa only [Finset.card_univ] using
        (DC.Pd
          (Finset.univ : Finset G) h s (by simpa only [Finset.card_univ] using hp))

def rO (d : Ds G) (degree b : ℕ) (θ a : ℝ)
    (B : Finset G) : Prop :=
  ∀ E ⊆ B, E.card <= b ->
    a / 4 < (θ ^ degree)⁻¹ * ∑ x : G,
      ((rC (B \ E) d.2.2.2 x).choose degree : ℝ)

theorem DO
    {A E0 S D : Finset G} {k h s degree b : ℕ} {θ a : ℝ}
    (Ak : A.card = k) (he0 : E0 ⊆ A)
    (hD : D.card <= h) (hE0 : E0.card <= 30 * h) (hS : S.card <= s)
    (hca : ∀ t ∈ S, rC (A \ E0) D t <= 5)
    (HB : rO (D, E0, pI A E0 S D, S)
      degree b θ a (A \ pI A E0 S D)) :
    ∃ d ∈ rf h s,
      SR k d A /\ rO d degree b θ a (A \ d.2.2.1) := by
  let P := pI A E0 S D
  have hP : P.card <= 30 * h + 5 * S.card :=
    (PS.Ci A E0 S D 5 hca).trans
      (Nat.add_le_add_right hE0 _)
  exact ⟨(D, E0, P, S), mD.mpr ⟨hD, hE0, hP, hS⟩,
    IN k A E0 S D Ak he0, HB⟩

theorem RH {G : Type*} [DecidableEq G] [Fintype G] [Inhabited RB] {k : ℕ} {d : Ds G}
    (hd : d ∈ rf (H k) ⌊(2 * (tF : ℝ)) * (k : ℝ) * th k⌋₊) :
    SC E1 (2 * (tF : ℝ)) k d := by
  rcases d with ⟨D, E0, P, S⟩
  obtain ⟨hD, hE, hP, hS⟩ := mD.mp hd
  refine ⟨hD, hE, hP, ?_⟩
  have Hr : (S.card : ℝ) <= (2 * (tF : ℝ)) * (k : ℝ) * th k :=
    (Nat.cast_le.mpr hS).trans
      (Nat.floor_le (by unfold th; positivity))
  simpa only [Ss, th, mul_assoc] using Hr

theorem FX [Inhabited RB] {k degree b : ℕ} {d : Ds G} {θ a : ℝ}
    (hk : 0 < k) (Hr : pb k d) (Ht : 0 < θ) (ha : 0 < a)
    (hS : (d.2.2.2.card : ℝ) <= (2 * (tF : ℝ)) * (k : ℝ) * θ) :
    uP (sP k d) (rO d degree b θ a) <=
      (((Fintype.card G : ℝ) * ((4 * (tF : ℝ)) : ℝ) ^ degree / (degree.factorial : ℝ)) /
        (a / 4)) ^ (b / degree) := by
  have hca := sdc (by exact_mod_cast hk : (0 : ℝ) < k)
    Hr.DN.le hS Hr.density_le
  exact od (sU d) d.2.2.2
    (k - d.2.2.1.card) degree b Hr.RF Ht
    (div_pos ha (by norm_num)) hca

structure PR [Inhabited RB] (p : ℕ) (A T : Finset G) where
  cN : Finset G
  eX : Finset G
  targets : Finset G
  rW : G -> Finset G
  cT : cN.card <= H (Nat.sqrt p)
  eN : eX ⊆ A
  ET : eX.card <= 30 * H (Nat.sqrt p)
  cy : ∀ t : G, rC (A \ eX) cN t <= 5
  tc : targets.card = nS (Nat.sqrt p)
  RW : ∀ x ∈ targets, (rW x).card = M1 (Nat.sqrt p)
  ru : ∀ x ∈ targets, rW x ⊆ T
  RI : ∀ x ∈ targets, ∀ t ∈ rW x, x - t ∈ A \ eX
  NL : ∀ x ∈ targets, x ∉ lT (A \ eX) T cN
  nw : ∀ x ∈ targets, x ∉ wT (A \ eX) T cN
  ow : ∀ x ∈ targets, ∀ t ∈ rW x,
    ((oS T cN (x - t)).card : ℝ) <= R (Nat.sqrt p)
  OC : ∀ v : G, v ∉ cN ->
    (T.filter (fun t => t - v ∈ A)).card <= oC (Nat.sqrt p)

def rT [Inhabited RB] (A T : Finset G) (k : ℕ) : Finset G :=
  Finset.univ.filter (fun x => (k : ℝ) ^ alpha < (rC A T x : ℝ))

theorem Tw [Inhabited RB] {A T : Finset G} {k : ℕ} {x : G}
    (hx : x ∈ rT A T k) : 2 * M1 k <= rC A T x := by
  have Hx := (Finset.mem_filter.mp hx).2
  have hM : (M1 k : ℝ) <= (k : ℝ) ^ alpha / 2 :=
    Nat.floor_le (by positivity)
  have h : 2 * (M1 k : ℝ) <= (rC A T x : ℝ) := by linarith
  exact_mod_cast h

theorem epR [Inhabited RB] (p : ℕ) {A T : Finset G}
    (hk : 0 < Nat.sqrt p) (Ak : A.card = Nat.sqrt p)
    (hT : T.card <= tF * Nat.sqrt p)
    (hco : NB A (J p))
    (Hn : UC A 6 (30 * H (Nat.sqrt p)) (H (Nat.sqrt p)))
    (hCO : ((tF : ℝ) ^ 2) * ((J p : ℝ) + 1) <= (Nat.sqrt p : ℝ) ^ (1 / 8 : ℝ))
    (hM : 0 < M1 (Nat.sqrt p))
    (hro : ((nS (Nat.sqrt p) : ℝ) + (5 * (tF : ℝ)) * (Nat.sqrt p : ℝ) *
        (1 + (H (Nat.sqrt p) : ℝ) * (J p : ℝ))) * (M1 (Nat.sqrt p) : ℝ) +
      (tF : ℝ) * (Nat.sqrt p : ℝ) *
        (30 * (H (Nat.sqrt p) : ℝ) + (5 * (tF : ℝ)) * (Nat.sqrt p : ℝ) / R (Nat.sqrt p)) <=
      (N (Nat.sqrt p) : ℝ) * (M1 (Nat.sqrt p) : ℝ))
    (hri : N (Nat.sqrt p) <= (rT A T (Nat.sqrt p)).card) :
    Nonempty (PR p A T) := by
  let k := Nat.sqrt p
  let D := ME.Hc A T ((k : ℝ) ^ (3 / 4 : ℝ))
  have hD : D.card <= H k := Hg.Hh hk Ak hT hco hCO
  obtain ⟨E0, F, he0, hE0, hca, HR, Hw⟩ :=
    Hg.cwh (Hn D hD) hT (show 0 < R k from Real.rpow_pos_of_pos (by exact_mod_cast hk) delta)
  let Bad := lT (A \ E0) T D ∪ wT (A \ E0) T D
  have HH0 : NB (A \ E0) (J p) :=
    ni Finset.sdiff_subset hco
  have Hh0 : Bad.card <= (T.card * 5) * (1 + D.card * J p) :=
    Ba (fun t _ht => hca t)
      (fun d₁ hh1 d₂ hh2 hne => Fc HH0 T hne)
  have HB : Bad.card <= (5 * tF) * k * (1 + H k * J p) := by
    calc
      Bad.card <= (T.card * 5) * (1 + D.card * J p) := Hh0
      _ <= (tF * k * 5) * (1 + H k * J p) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right 5 hT)
          (Nat.add_le_add_left (Nat.mul_le_mul_right (J p) hD) 1)
      _ = _ := by ring
  obtain ⟨X0, Hx, Hx0⟩ := Finset.exists_subset_card_eq hri
  have hR0 : ∀ x ∈ X0, 2 * M1 k <= rC A T x :=
    fun x hx => Tw (Hx hx)
  have hhN : (nS k + Bad.card) * M1 k + (E0 ∪ F).card * T.card <=
      X0.card * M1 k := by
    have hhR : (Bad.card : ℝ) <= (5 * (tF : ℝ)) * (k : ℝ) * (1 + (H k : ℝ) * (J p : ℝ)) := by
      exact_mod_cast HB
    have Ht : (T.card : ℝ) <= (tF : ℝ) * (k : ℝ) := by exact_mod_cast hT
    have Hr : ((E0 ∪ F).card : ℝ) <=
        30 * (H k : ℝ) + (5 * (tF : ℝ)) * (k : ℝ) / R k := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using HR
    have hbound : ((nS k : ℝ) + (Bad.card : ℝ)) * (M1 k : ℝ) +
        ((E0 ∪ F).card : ℝ) * (T.card : ℝ) <=
        (N k : ℝ) * (M1 k : ℝ) := by
      calc
        _ <= ((nS k : ℝ) + (5 * (tF : ℝ)) * (k : ℝ) * (1 + (H k : ℝ) * (J p : ℝ))) *
            (M1 k : ℝ) +
            (30 * (H k : ℝ) + (5 * (tF : ℝ)) * (k : ℝ) / R k) * ((tF : ℝ) * (k : ℝ)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hhR) (Nat.cast_nonneg _)
          · exact mul_le_mul Hr Ht (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans Hr)
        _ <= _ := by simpa only [mul_comm (30 * (H k : ℝ) + _)] using hro
    rw [Hx0]
    exact_mod_cast hbound
  obtain ⟨X, XX, Xc, W, hW⟩ :=
    EW A (E0 ∪ F) T X0 Bad (M1 k) (nS k) hM hR0 hhN
  have HT : ∀ x ∈ X, ∀ t ∈ W x, x - t ∈ A \ E0 := by
    intro x hx t ht
    rcases Finset.mem_sdiff.mp ((hW x hx).2.2.1 t ht) with ⟨HN, hO⟩
    exact Finset.mem_sdiff.mpr ⟨HN, fun h => hO (Finset.mem_union_left _ h)⟩
  refine ⟨{
    cN := D
    eX := E0
    targets := X
    rW := W
    cT := hD
    eN := he0
    ET := hE0
    cy := hca
    tc := Xc
    RW := fun x hx => (hW x hx).2.2.2
    ru := fun x hx => (hW x hx).2.1
    RI := HT
    NL := ?_
    nw := ?_
    ow := ?_
    OC := ?_ }⟩
  · intro x hx hl
    exact (hW x hx).1 (Finset.mem_union_left _ hl)
  · intro x hx hw
    exact (hW x hx).1 (Finset.mem_union_right _ hw)
  · intro x hx t ht
    exact Hw (x - t) ((hW x hx).2.2.1 t ht)
  · intro v hv
    exact Nat.le_floor (ME.Oc hv)

structure RP [Inhabited RB] (p : ℕ) : Prop where
  kp : 0 < Nat.sqrt p
  theta_pos : 0 < th (Nat.sqrt p)
  To : th (Nat.sqrt p) <= 1
  PO : 0 < sS (Nat.sqrt p)
  Ro : 0 < Rs (Nat.sqrt p)
  rrp : 0 < M1 (Nat.sqrt p)
  mMP : 1 <= mO (Nat.sqrt p)
  HI : ((tF : ℝ) ^ 2) * ((J p : ℝ) + 1) <= (Nat.sqrt p : ℝ) ^ (1 / 8 : ℝ)
  Mh : 2 * M1 (Nat.sqrt p) * (M1 (Nat.sqrt p) - 2).choose (el - 2) <=
    (M1 (Nat.sqrt p)).choose el
  rrr :
    (∑ j ∈ Finset.range (el + 1), mm (Nat.sqrt p) j *
      rB (tF * Nat.sqrt p) (oC (Nat.sqrt p)) (J p)
        (M1 (Nat.sqrt p)) el (th (Nat.sqrt p)) j) /
      (2 * Rs (Nat.sqrt p)) <= (3 / 4 : ℝ)
  ssf : cF p + (Nat.sqrt p : ℝ) *
    (3 / 4 : ℝ) ^ mO (Nat.sqrt p) + (1 / 2 : ℝ) < 1
  rRR : ((nS (Nat.sqrt p) : ℝ) + (5 * (tF : ℝ)) * (Nat.sqrt p : ℝ) *
      (1 + (H (Nat.sqrt p) : ℝ) * (J p : ℝ))) * (M1 (Nat.sqrt p) : ℝ) +
    (tF : ℝ) * (Nat.sqrt p : ℝ) *
      (30 * (H (Nat.sqrt p) : ℝ) + (5 * (tF : ℝ)) * (Nat.sqrt p : ℝ) / R (Nat.sqrt p)) <=
    (N (Nat.sqrt p) : ℝ) * (M1 (Nat.sqrt p) : ℝ)

theorem erP [Inhabited RB] : ∀ᶠ p : ℕ in atTop,
    RP p := by
  filter_upwards [Hg.eh,
    Asymptotics.nT.eventually esS,
    (Asymptotics.MT.comp Asymptotics.nT).eventually_ge_atTop 1,
    (mOt.comp Asymptotics.nT).eventually_ge_atTop 1,
    Asymptotics.nT.eventually eM,
    TH,
    eY, ew]
    with p hco Hst Hw Hn HT Hr HR hro
  have Ht := tH Ep.le (Nat.succ_le_of_lt hco.1)
  exact ⟨hco.1, Ht.1, Ht.2, Hst, Hr.1,
    Nat.zero_lt_one.trans_le Hw, Hn, hco.2, HT,
    by rw [Rq]; exact Hr.2, HR, hro⟩

theorem PR.RN [Inhabited RB] {p : ℕ} {A T : Finset G}
    (data : PR p A T) :
    ∀ x ∈ data.targets, ∀ t ∈ data.rW x, x - t ∈ A :=
  fun x hx t ht => (Finset.mem_sdiff.mp (data.RI x hx t ht)).1

theorem pst [Inhabited RB] {p : ℕ} {A T : Finset G}
    (hp : RP p) (Ak : A.card = Nat.sqrt p)
    (hco : NB A (J p)) (data : PR p A T) :
    bm T (th (Nat.sqrt p)) (fun S =>
      if Rh T data.cN data.targets data.rW el (th (Nat.sqrt p)) S <
        sS (Nat.sqrt p) / 2 then 1 else 0) <= cF p := by
  let v := (vS T data.cN data.targets data.rW el).card
  have Ht : 3 * (data.targets.card * (M1 (Nat.sqrt p)).choose el) <= 4 * v :=
    vq (by exact eL) data.RW
      data.ru data.RI data.NL data.nw hp.Mh
  rw [data.tc] at Ht
  have hv : (3 / 4 : ℝ) * sS (Nat.sqrt p) <= (v : ℝ) := by
    have h : (3 : ℝ) * ((nS (Nat.sqrt p) : ℝ) *
        ((M1 (Nat.sqrt p)).choose el : ℝ)) <= 4 * (v : ℝ) := by exact_mod_cast Ht
    dsimp only [sS]
    linarith
  have hga : sS (Nat.sqrt p) / 2 < (v : ℝ) := by
    nlinarith [hp.PO]
  have HT := vt (d := el) data.RW data.ru
    data.RN hco data.ow hp.theta_pos hp.To hga
  apply HT.trans
  rw [Ak, CQ]
  exact sQ p hp.PO hv
    (le_add_of_nonneg_right (nO p)) le_rfl

theorem pit [Inhabited RB] {p : ℕ} {A T : Finset G}
    (hp : RP p) (hT : T.card <= tF * Nat.sqrt p)
    (hco : NB A (J p)) (data : PR p A T)
    {u : G} (hu : u ∈ A \ data.eX) :
    bm T (th (Nat.sqrt p)) (fun S =>
      if u ∉ pI A data.eX S data.cN /\
        2 * Rs (Nat.sqrt p) < Ri T data.cN data.targets
          data.rW el (th (Nat.sqrt p)) u S then 1 else 0) <=
      (3 / 4 : ℝ) ^ mO (Nat.sqrt p) := by
  have Ht := fii (d := el) (z := mO (Nat.sqrt p))
    (t := 2 * Rs (Nat.sqrt p))
    hT data.RW data.RN data.OC hco
    hp.theta_pos hp.To (mul_pos (by norm_num) hp.Ro) hp.mMP hu
  apply Ht.trans
  apply pow_le_pow_left₀ _ hp.rrr
  apply div_nonneg _ (mul_nonneg (by norm_num) hp.Ro.le)
  exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
    (rn _ _ _ _ _ _ hp.theta_pos.le)

theorem pss [Inhabited RB] {p : ℕ} {A T : Finset G}
    (hp : RP p) (Ak : A.card = Nat.sqrt p)
    (hT : T.card <= tF * Nat.sqrt p) (hco : NB A (J p))
    (data : PR p A T) :
    ∃ S ⊆ T, (S.card : ℝ) <= (2 * (tF : ℝ)) * (Nat.sqrt p : ℝ) * th (Nat.sqrt p) /\
      rO (data.cN, data.eX,
        pI A data.eX S data.cN, S)
        el (rh (Nat.sqrt p)) (th (Nat.sqrt p)) (sS (Nat.sqrt p))
        (A \ pI A data.eX S data.cN) := by
  have Hr : ((A \ data.eX).card : ℝ) <= (Nat.sqrt p : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset : A \ data.eX ⊆ A)).trans Ak.le
  have hsm : cF p + (1 / 2 : ℝ) + ((A \ data.eX).card : ℝ) *
      (3 / 4 : ℝ) ^ mO (Nat.sqrt p) < 1 := by
    have h := mul_le_mul_of_nonneg_right Hr
      (pow_nonneg (by norm_num : (0 : ℝ) <= 3 / 4) (mO (Nat.sqrt p)))
    linarith [hp.ssf]
  obtain ⟨S, Ht, hS, HB⟩ := eSF
    data.RI hT hp.theta_pos hp.To hp.PO
    (mul_nonneg (by norm_num) hp.Ro.le)
    (rG (Nat.sqrt p) hp.kp)
    (pst hp Ak hco data)
    (fun u hu => pit hp hT hco data hu) hsm
  refine ⟨S, Ht, ?_, HB⟩
  calc
    (S.card : ℝ) <= 2 * ((tF * Nat.sqrt p : ℕ) : ℝ) * th (Nat.sqrt p) := hS
    _ = _ := by push_cast; ring

theorem edo [Inhabited RB] {p : ℕ} {A T : Finset G}
    (hp : RP p) (Ak : A.card = Nat.sqrt p)
    (hT : T.card <= tF * Nat.sqrt p) (hco : NB A (J p))
    (Hn : UC A 6 (30 * H (Nat.sqrt p)) (H (Nat.sqrt p)))
    (Hr : N (Nat.sqrt p) <= (rT A T (Nat.sqrt p)).card) :
    ∃ d ∈ rf (H (Nat.sqrt p))
        (RT.sO (Nat.sqrt p)),
      SR (Nat.sqrt p) d A /\
        rO d el (rh (Nat.sqrt p)) (th (Nat.sqrt p))
          (sS (Nat.sqrt p)) (A \ d.2.2.1) := by
  obtain ⟨data⟩ := epR p hp.kp Ak hT hco Hn
    hp.HI hp.rrp hp.rRR Hr
  obtain ⟨S, hST, hS, HB⟩ := pss hp Ak hT hco data
  exact DO Ak data.eN data.cT
    data.ET (Nat.le_floor hS) (fun t Ht => data.cy t) HB

theorem fH [Inhabited RB] {p : ℕ}
    (hp : RP p)
    (Hu : Fintype.card G <= 4 * (Nat.sqrt p) ^ 2)
    {d : Ds G}
    (hd : d ∈ rf (H (Nat.sqrt p))
      (RT.sO (Nat.sqrt p)))
    (HR : pb (Nat.sqrt p) d) :
    uP (sP (Nat.sqrt p) d)
      (rO d el (rh (Nat.sqrt p)) (th (Nat.sqrt p))
        (sS (Nat.sqrt p))) <=
      RT.dB (Nat.sqrt p) ^
        RT.dO (Nat.sqrt p) := by
  have hca := RH hd
  have hS : (d.2.2.2.card : ℝ) <= (2 * (tF : ℝ)) * (Nat.sqrt p : ℝ) * th (Nat.sqrt p) := by
    simpa only [Ss, th, mul_assoc] using hca.sources
  have Hr := FX (degree := el) (b := rh (Nat.sqrt p))
    hp.kp HR hp.theta_pos hp.PO hS
  have HB :
      (((Fintype.card G : ℝ) * ((4 * (tF : ℝ)) : ℝ) ^ el / (el.factorial : ℝ)) /
        (sS (Nat.sqrt p) / 4)) =
      2 * (Fintype.card G : ℝ) * RT.mC /
        (sS (Nat.sqrt p) / 2) := by
    unfold RT.mC
    simp only [div_div_eq_mul_div]
    ring
  rw [HB] at Hr
  exact Hr.trans (RT.fx Hu)

def og (p : ℕ) (A : Finset G) : Prop :=
  NB A (J p) /\
    UC A 6 (30 * H (Nat.sqrt p)) (H (Nat.sqrt p))

def Hp [Inhabited RB] (p : ℕ) (A : Finset G) : Prop :=
  ∃ T : Finset G, T.card <= tF * Nat.sqrt p /\
    N (Nat.sqrt p) <= (rT A T (Nat.sqrt p)).card

theorem rfb [Inhabited RB] {p : ℕ} (hp : RP p)
    (hca : 2 <= Fintype.card G)
    (HR : Fintype.card G <= 4 * (Nat.sqrt p) ^ 2)
    (Hr : ∀ d ∈ rf (G := G) (H (Nat.sqrt p))
        (RT.sO (Nat.sqrt p)), pb (Nat.sqrt p) d) :
    uP (eS (Finset.univ : Finset G) (Nat.sqrt p)) (Hp p) <=
      uP (eS (Finset.univ : Finset G) (Nat.sqrt p))
        (fun A => ¬ og p A) +
      RT.Rt (Nat.sqrt p) := by
  let family := rf (G := G) (H (Nat.sqrt p))
    (RT.sO (Nat.sqrt p))
  let tail := RT.dB (Nat.sqrt p) ^
    RT.dO (Nat.sqrt p)
  have Hn := DU.Pg
    (eS (Finset.univ : Finset G) (Nat.sqrt p)) family (og p) (Hp p)
    (fun d A => SR (Nat.sqrt p) d A /\ rO d el (rh (Nat.sqrt p))
      (th (Nat.sqrt p)) (sS (Nat.sqrt p)) (A \ d.2.2.1)) tail
    (fun A hA hgo ⟨T, hT, hrich⟩ => edo hp
      (Ms.mp hA).2 hT hgo.1 hgo.2 hrich)
    (fun d hd => (sJ _ d (Hr d hd).ppl _).trans
      (fH hp HR hd (Hr d hd)))

  have Hy : (family.card : ℝ) <= RT.dF (Nat.sqrt p) := by
    have hc : (family.card : ℝ) <= (Fintype.card G : ℝ) ^
        (122 * H (Nat.sqrt p) + 12 * RT.sO (Nat.sqrt p)) := by
      exact_mod_cast (ry (H (Nat.sqrt p))
        (RT.sO (Nat.sqrt p)) hca)
    exact hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast HR) _)
  exact Hn.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right Hy
      (pow_nonneg (RT.dN _) _)))

noncomputable def Fa [Inhabited RB] (p : PI) : ℝ :=
  uP (eS (Finset.univ : Finset (ZMod (p : ℕ))) (Nat.sqrt (p : ℕ)))
    (Hp (p : ℕ))

theorem Eh [Inhabited RB] : ∀ᶠ p : PI in atTop,
    Fa p <= CT.Pf p +
      RT.Rt (Nat.sqrt (p : ℕ)) := by
  filter_upwards [Asymptotics.pv.eventually
      erP,
    Asymptotics.pv.eventually
      (EU Ep (by positivity : (0 : ℝ) <= (2 * (tF : ℝ))))]
    with p hp hpr
  have Hr : 2 <= Fintype.card (ZMod (p : ℕ)) := by
    simpa only [ZMod.card] using p.property.two_le
  have Hu : Fintype.card (ZMod (p : ℕ)) <= 4 * (Nat.sqrt (p : ℕ)) ^ 2 := by
    have hs := Nat.lt_succ_sqrt' (p : ℕ)
    have hk : 1 <= Nat.sqrt (p : ℕ) := Nat.succ_le_of_lt hp.kp
    have hm := Nat.mul_le_mul_left (Nat.sqrt (p : ℕ)) hk
    simpa only [ZMod.card] using (show (p : ℕ) <= 4 * (Nat.sqrt (p : ℕ)) ^ 2 by nlinarith)
  have HR : ∀ d ∈ rf (G := ZMod (p : ℕ)) (H (Nat.sqrt (p : ℕ)))
      (RT.sO (Nat.sqrt (p : ℕ))),
      pb (Nat.sqrt (p : ℕ)) d := by
    intro d hd
    exact hpr (ZMod (p : ℕ)) d (by simp only [ZMod.card])
      (RH hd)
  exact rfb hp Hr Hu HR

theorem Pz [Inhabited RB] :
    Tendsto Fa atTop (𝓝 (0 : ℝ)) := by
  have Hr : Tendsto (fun p : PI =>
      CT.Pf p +
        RT.Rt (Nat.sqrt (p : ℕ))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [add_zero] using
      CT.pz.add
        RT.PZ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hr
  · exact Eventually.of_forall (fun p => uN _ _)
  · exact Eh

end

end GS.RO

end

end

namespace GR
open Filter Topology GS

noncomputable def threshold (d k : ℕ) : ℝ :=
  (k : ℝ) ^ gp.alpha (gp.degree d)

noncomputable def al (d k : ℕ) : ℕ :=
  ⌊(k : ℝ) ^ (2 - gp.delta (gp.degree d))⌋₊

def bd {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (d k : ℕ) (A : Finset G) : Prop :=
  ∃ T : Finset G, T.card <= d * k /\
    al d k <= (Integration.rT A T (threshold d k)).card

noncomputable def probability (d : ℕ) (p : PI) : ℝ :=
  uP (eS (Finset.univ : Finset (ZMod (p : ℕ))) (Nat.sqrt (p : ℕ)))
    (bd d (Nat.sqrt (p : ℕ)))

theorem Py (p : PI) : probability 0 p = 0 := by
  classical
  let k := Nat.sqrt (p : ℕ)
  have hk : 1 <= k := Nat.le_sqrt.mpr (by simpa using p.2.one_lt.le)
  have hL := gp.bG 0
  have hδ : gp.delta (gp.degree 0) < 2 := by
    have h := hL.rH
    unfold gp.eR at h
    linarith
  have hN : 1 <= al 0 k := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (show (1 : ℝ) <= (k : ℝ) by exact_mod_cast hk) (sub_nonneg.mpr hδ.le)
  have Ht (A : Finset (ZMod (p : ℕ))) : ¬ bd 0 k A := by
    rintro ⟨T, hT, hc⟩
    have he : T = ∅ := Finset.card_eq_zero.mp (by simpa using hT)
    subst T
    have ht : 0 <= threshold 0 k := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hx : Integration.rT A ∅ (threshold 0 k) = ∅ := by
      ext x
      simp [Integration.Ta, rC, not_lt.mpr ht]
    rw [hx, Finset.card_empty] at hc
    omega
  simp only [probability, uP]
  change (((eS Finset.univ k).filter (bd 0 k)).card : ℝ) / _ = 0
  simp [Finset.filter_false_of_mem (fun A _ => Ht A)]

end GR

namespace GR
open Filter Topology GS

theorem rQ [Inhabited RB] {G : Type*} [AddCommGroup G]
    [DecidableEq G] [Fintype G] (A T : Finset G) (k : ℕ) :
    RO.rT A T k = Integration.rT A T (threshold tF k) := by
  classical
  unfold RO.rT Integration.rT
  apply Finset.filter_congr
  intro x _
  rfl

theorem Ph [Inhabited RB] (p : PI) :
    RO.Fa p = probability tF p := by
  apply uc
  intro A _
  simp only [RO.Hp, bd, rQ, al,
    Pr.N, Pr.delta, Pr.alpha, Pr.L,
    gp.delta, gp.alpha]

theorem lI (d : ℕ) :
    Tendsto (probability d) atTop (𝓝 (0 : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact tendsto_const_nhds.congr (fun p => (Py p).symm)
  · let : Inhabited RB := ⟨⟨d, hd⟩⟩
    exact RO.Pz.congr Ph

end GR

end

section
open Filter Topology
open scoped Pointwise

namespace Gt

lemma Cv (p k c c' : ℕ) (h : c <= c') :
    Green39.proportionCoverable p k c <= Green39.proportionCoverable p k c' := by
  unfold Green39.proportionCoverable
  split_ifs with h0 hk
  · exact le_rfl
  · exact le_rfl
  · have : NeZero p := ⟨h0⟩
    dsimp only
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro A hA
    rw [Finset.mem_filter] at hA ⊢
    exact ⟨hA.1, hA.2.imp fun T hT => ⟨hT.1.trans h, hT.2⟩⟩

lemma cV (p k c : ℕ) : Green39.proportionCoverable p k c <= 1 := by
  unfold Green39.proportionCoverable
  split_ifs with h0 hk
  · exact zero_le_one
  · exact zero_le_one
  · have : NeZero p := ⟨h0⟩
    dsimp only
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro A hA
    rw [Finset.mem_filter] at hA
    exact hA.1

lemma Fh (p : ℕ) : ⌊(p : ℝ) ^ (1 / 2 : ℝ)⌋₊ = Nat.sqrt p := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.nat_floor_real_sqrt_eq_nat_sqrt

lemma bbl (C : ℝ) (d p : ℕ) (hC0 : 0 <= C) (hC : C + 1 <= d) (hp : d * d <= p) :
    ⌊C * (p : ℝ) ^ (1 - 1 / 2 : ℝ)⌋₊ <= d * Nat.sqrt p := by
  have hs : (d : ℝ) <= (Nat.sqrt p : ℝ) := by exact_mod_cast Nat.le_sqrt.mpr hp
  have Ht : Real.sqrt (p : ℝ) < (Nat.sqrt p : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact_mod_cast Nat.lt_succ_sqrt' p
  have hha : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hha, ← Real.sqrt_eq_rpow]
  apply Nat.floor_le_of_le
  push_cast
  have h1 : C * Real.sqrt (p : ℝ) <= C * ((Nat.sqrt p : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left Ht.le hC0
  have h2 : C * ((Nat.sqrt p : ℝ) + 1) <= ((d : ℝ) - 1) * ((Nat.sqrt p : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

theorem BB
    (H : ∀ d : ℕ, ¬ Tendsto (fun p : {q : ℕ // q.Prime} ↦
        (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ)) atTop (𝓝 1)) :
    ¬ (type_of% @Green39.green_39.variant_theta) := by
  intro h
  obtain ⟨C, hC, hT⟩ := h (1 / 2) (by norm_num) le_rfl
  refine H (⌈C⌉₊ + 1) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hT tendsto_const_nhds ?_ ?_
  · obtain ⟨q, hq, Hq⟩ := Nat.exists_infinite_primes ((⌈C⌉₊ + 1) * (⌈C⌉₊ + 1))
    filter_upwards [eventually_ge_atTop (⟨q, Hq⟩ : {q : ℕ // q.Prime})] with p hp
    have hpq : (⌈C⌉₊ + 1) * (⌈C⌉₊ + 1) <= (p : ℕ) := hq.trans hp
    dsimp only
    rw [Fh]
    have hb := bbl C (⌈C⌉₊ + 1) p (by linarith) (by push_cast; linarith [Nat.le_ceil C]) hpq
    exact_mod_cast Cv _ _ _ _ hb
  · exact Eventually.of_forall fun p => by exact_mod_cast cV _ _ _

theorem bf
    (H : ∀ n : ℕ, ∃ d : ℕ, n <= d /\ ¬ Tendsto (fun p : {q : ℕ // q.Prime} ↦
      (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ)) atTop (𝓝 1)) :
    ¬ (type_of% @Green39.green_39.variant_theta) := by
  apply BB
  intro n hn
  obtain ⟨d, Hn, hd⟩ := H n
  apply hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hn tendsto_const_nhds ?_ ?_
  · exact Eventually.of_forall fun p => by
      exact_mod_cast Cv _ _ _ _ (Nat.mul_le_mul_right (Nat.sqrt p) Hn)
  · exact Eventually.of_forall fun p => by exact_mod_cast cV _ _ _

theorem bz
    (H : ∀ n : ℕ, ∃ d : ℕ, n <= d /\ Tendsto (fun p : {q : ℕ // q.Prime} ↦
      (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ)) atTop (𝓝 0)) :
    ¬ (type_of% @Green39.green_39.variant_theta) := by
  let : Nonempty {q : ℕ // q.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  apply bf
  intro n
  obtain ⟨d, Hn, hd⟩ := H n
  exact ⟨d, Hn, fun h1 => zero_ne_one (tendsto_nhds_unique hd h1)⟩

end Gt

end

section
open Filter Topology GS gp
open scoped Pointwise

namespace GI

def CF : Prop :=
  ∀ d : ℕ, 0 < d -> ∃ Cμ Cδ : ℝ, 0 <= Cμ /\ 0 < Cδ /\
    gs.OB d (Scalar.nC (degree d) (d + 1))
      (Scalar.BD (degree d) (d + 1)) Cμ Cδ

theorem ccs {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (d k : ℕ) (γ : ℝ) (hγ : 0 < γ) (A : Finset G)
    (h : ∃ T : Finset G, T.card <= d * k /\ A + T = Finset.univ) :
    GR.bd d k A \/ ¬ Integration.SO A (d * k)
      (gs.pr (degree d) k) (gs.mA (degree d) k) γ := by
  obtain ⟨T, ht, Hv⟩ := h
  by_cases hr : GR.bd d k A
  · exact Or.inl hr
  right
  intro hs
  let X := Integration.rT A T (GR.threshold d k)
  have hX : X.card < GR.al d k := lt_of_not_ge (fun h => hr ⟨T, ht, h⟩)
  have hO := hs T ht X hX.le (fun x hx => le_of_not_gt (fun h =>
    hx ((Integration.Ta A T _ x).2 h)))
  rw [Hs, Hv, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero] at hO
  exact (not_le_of_gt (mul_pos hγ (Nat.cast_pos.mpr Fintype.card_pos))) hO

theorem cv (p : PI) (d : ℕ) :
    (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ) =
    uP (eS (Finset.univ : Finset (ZMod (p : ℕ))) (Nat.sqrt p))
      (fun A => ∃ T : Finset (ZMod (p : ℕ)), T.card <= d * Nat.sqrt p /\ A + T = Finset.univ) := by
  classical
  unfold Green39.proportionCoverable uP eS
  simp only [dif_neg p.property.ne_zero, if_neg (not_lt.mpr (Nat.sqrt_le_self _))]
  push_cast
  congr

theorem ccb (d : ℕ) {γ : ℝ} (hγ : 0 < γ) (p : PI) :
    (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ) <=
    GR.probability d p + gs.failure d
      (fun q => gs.pr (degree d) (Nat.sqrt q))
      (fun q => gs.mA (degree d) (Nat.sqrt q)) γ p := by
  rw [cv]
  exact (um _ _ _ (fun A _ => ccs d _ γ hγ A)).trans
    (uL _ _ _)

theorem zc (hs : CF) (d : ℕ) (hd : 0 < d) :
    Tendsto (fun p : PI =>
      (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨Cμ, Cδ, Hu, hδ, Hr⟩ := hs d hd
  have hβ := Scalar.bP (dg d).2.2
  have ht := gs.Li d (Scalar.nN (dg d).2.1)
    hβ Hu hδ Hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (GR.lI d).add ht)
    (Eventually.of_forall fun p => by rw [cv]; exact uN _ _)
    (Eventually.of_forall (ccb d (div_pos hβ (by norm_num))))

theorem dR (hs : CF) :
    ¬ (type_of% @Green39.green_39.variant_theta) :=
  Gt.bz fun n =>
    ⟨n + 1, Nat.le_succ n, zc hs (n + 1) (Nat.succ_pos n)⟩

end GI

end

section
namespace GC
open Filter Topology Asymptotics gp gs
noncomputable section

abbrev coeff (d : ℕ) := GS.Scalar.nC (degree d) (d + 1)
abbrev mr (d : ℕ) := GS.Scalar.BD (degree d) (d + 1)
abbrev aM (L : ℕ) := (2 : ℝ) ^ L
abbrev Rw (d : ℕ) := GS.Cm.aC
  (degree d) (d + 1 : ℕ)

def ob (e : ℝ) (f : ℕ -> ℝ) : Prop :=
  f =O[atTop] fun k : ℕ => (k : ℝ) ^ e

variable {e a b : ℝ} {f g : ℕ -> ℝ}

theorem po (e : ℝ) : ob e (fun k : ℕ => (k : ℝ) ^ e) :=
  isBigO_refl _ _

theorem ob.mul (h : ob a f) (h' : ob b g) :
    ob (a+b) (fun k => f k * g k) := by
  apply (Asymptotics.IsBigO.mul h h').congr' Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (Real.rpow_add (by exact_mod_cast hk : (0:ℝ) < k) a b).symm

theorem ob.pow (h : ob a f) (n : ℕ) :
    ob (a*n) (fun k => f k ^ n) := by
  apply (Asymptotics.IsBigO.pow h n).congr_right
  intro k
  exact (Real.rpow_mul_natCast (Nat.cast_nonneg _) _ _).symm

theorem ob.raise (h : ob a f) (hab : a <= b) : ob b f := by
  apply Asymptotics.IsBigO.trans h
  apply Asymptotics.IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) hab

theorem ob.small (h : ob a f) (hab : a < b) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, f k <= c * (k:ℝ)^b := by
  obtain ⟨C,hC⟩ := h.bound
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const hc, hC, eventually_ge_atTop 1] with k hli hbound hk
  have hpo : (0:ℝ) < k := by exact_mod_cast hk
  change C * (k:ℝ)^(-(b-a)) <= c at hli
  rw [neg_sub, Real.rpow_sub hpo, ← mul_div_assoc] at hli
  have := (div_le_iff₀ (Real.rpow_pos_of_pos hpo b)).mp hli
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpo.le _)] at hbound
  exact (le_abs_self _).trans (hbound.trans this)

theorem ob.dom {g : ℕ -> ℝ} (h : ob a g)
    (hfg : ∀ᶠ k in atTop, 0 <= f k /\ f k <= g k) : ob a f := by
  apply Asymptotics.IsBigO.trans _ h
  apply Asymptotics.IsBigO.of_norm_eventuallyLE
  filter_upwards [hfg] with k hk
  simpa only [Real.norm_eq_abs, abs_of_nonneg hk.1] using hk.2

theorem ob.add (hf : ob a f) (hg : ob a g) :
    ob a (fun k => f k + g k) := Asymptotics.IsBigO.add hf hg

theorem ob.scale (h : ob a f) (c : ℝ) : ob a (fun k => c * f k) :=
  Asymptotics.IsBigO.const_mul_left h c

theorem oo : ob 1 (fun k : ℕ => (k:ℝ)) := by
  simpa only [Real.rpow_one] using po 1

theorem cco (c : ℝ) : ob 0 (fun _ => c) := by
  simpa only [Real.rpow_zero, mul_one] using (po 0).scale c

theorem MO {L : ℕ} (hL : 2 <= L) : ob (alpha L) (fun k => (M L k : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 3
  filter_upwards [eventually_ge_atTop 1] with k hk
  simpa only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using (Mb hL hk).2

theorem iO (L : ℕ) : ob (es L) (fun k => (theta L k)⁻¹) := by
  simpa only [theta, Real.rpow_neg (Nat.cast_nonneg _), inv_inv] using po (es L)

theorem bbo {L : ℕ} (hL : 2 <= L) :
    ob (dP L) (fun k => (Bd L k : ℝ)) :=
  (po _).dom <| by
    filter_upwards [eventually_ge_atTop 1] with k hk using ⟨Nat.cast_nonneg _,(bb hL hk).2⟩

end
end GC

end

section
open Finset (mem_add mem_filter mul_sum range sum_congr sum_le_sum sum_nonneg)
section
section

namespace GS

open scoped BigOperators Pointwise

universe u v

theorem MH {G : Type v} [AddCommGroup G] [DecidableEq G]
    [Fintype G] (A T : Finset G) (x : G) :
    x ∈ Hs A T ↔ x ∉ A + T := by
  simp [Hs]

end GS

end

section

namespace GS

open scoped BigOperators Pointwise

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

theorem Ru {A T : Finset G} {x : G} :
    0 < rC A T x ↔ x ∈ A + T := by
  classical
  rw [rC, Finset.card_pos]
  constructor
  · rintro ⟨t, ht⟩
    rcases mem_filter.mp ht with ⟨ht, Hx⟩
    exact mem_add.mpr ⟨x - t, Hx, t, ht, sub_add_cancel x t⟩
  · intro hx
    rcases mem_add.mp hx with ⟨a, ha, t, ht, rfl⟩
    exact ⟨t, mem_filter.mpr ⟨ht, by simpa using ha⟩⟩

theorem rZ {A T : Finset G} {x : G} :
    rC A T x = 0 ↔ x ∉ A + T := by
  rw [← Ru]
  omega

theorem Rm {A A' T T' : Finset G}
    (hA : A ⊆ A') (hT : T ⊆ T') (x : G) :
    rC A T x <= rC A' T' x := by
  apply Finset.card_le_card
  intro t ht
  rcases mem_filter.mp ht with ⟨ht, Hx⟩
  exact mem_filter.mpr ⟨hT ht, hA Hx⟩

section Finite

variable [Fintype G]

theorem hZ (A T : Finset G) :
    Hs A T = Finset.univ.filter (fun x => rC A T x = 0) := by
  ext x
  simp [MH, rZ]

end Finite

end GS

end

section

namespace GS.RS

open scoped BigOperators Pointwise

section CO

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

open SP RM

open scoped Classical

theorem ess
    {κ : Type*} (T : Finset V) {θ : ℝ} (hθ : 0 <= θ) (hT1 : θ <= 1)
    (J : Finset κ) (good : κ -> Finset V -> Prop)
    (hsm : (∑ j ∈ J,
      bm T θ (fun S => if good j S then 0 else 1)) < 1) :
    ∃ S ⊆ T, ∀ j ∈ J, good j S := by
  classical
  by_contra Hn
  have HN : ∀ S, S ⊆ T ->
      (1 : ℝ) <= ∑ j ∈ J, if good j S then 0 else 1 := by
    intro S Ht
    have HB : ∃ j ∈ J, ¬ good j S := by
      by_contra h
      apply Hn
      refine ⟨S, Ht, ?_⟩
      intro j hj
      by_contra Hj
      exact h ⟨j, hj, Hj⟩
    obtain ⟨j, hj, Hj⟩ := HB
    have hn (i : κ) (_hi : i ∈ J) :
        (0 : ℝ) <= if good i S then 0 else 1 := by split_ifs <;> norm_num
    simpa only [if_neg Hj] using Finset.single_le_sum hn hj
  have hm := Bm T hθ hT1 HN
  rw [bo, bs] at hm
  linarith

end CO

end GS.RS

end

section

namespace GS.rb

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem sDc {G : Type*} [DecidableEq G] {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (support : ι -> Finset G) (weight : ι -> ℝ)
    (K θ : ℝ) (B : Finset G) :
    RM.sD I support (fun i => K * weight i) θ B =
      K * RM.sD I support weight θ B := by
  classical
  unfold RM.sD
  rw [mul_sum]
  apply sum_congr rfl
  intro i _hi
  split_ifs <;> simp [mul_assoc]

theorem SY
    {S A : Finset G} {W : G -> Finset G} {I : Finset (G × Finset G)}
    {u : G} {d M Q J : ℕ} (hI : I ⊆ rS S W d)
    (hM : ∀ t ∈ S, (W t).card <= M)
    (hA : ∀ t ∈ S, ∀ q ∈ W t, u + t - q ∈ A)
    (hQ : ∀ q ∈ S, (S.filter (fun t => u + t - q ∈ A)).card <= Q)
    (hJ : CM.NB A J)
    (B : Finset G) {K θ : ℝ} (hK : 0 <= K) (Ht : 0 < θ) :
    RM.sD I (fun i => i.2) (fun _ => K * (θ⁻¹) ^ d) θ B <=
      K * rB S.card Q J M d θ B.card := by
  rw [sDc]
  simp only [inv_pow]
  exact mul_le_mul_of_nonneg_left
    (De hI hM hA hQ hJ B Ht) hK

end GS.rb

end

section

namespace GS.PS

open scoped BigOperators Pointwise Classical

open GS.SP GS.RM

universe u v w

section Newton

theorem NN (a : ℕ -> ℝ) (L : ℕ) :
    nV a L 0 = a 0 := by
  induction L with
  | zero => simp [nV]
  | succ L ih =>
      simpa [nV, Finset.sum_range_succ] using ih

theorem cz (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    {n : ℕ} (h : L < n) : Cn a L θ n = 0 := by
  simp [Cn, Nat.not_le.mpr h]

theorem Al (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    (m n : ℕ) :
    |Cn a L θ m - Cn a L θ n| <=
      2 * iB a L θ := by
  exact (abs_sub _ _).trans (by
    have hm := aL a L θ m
    have hn := aL a L θ n
    linarith)

private theorem Il (a : ℕ -> ℝ) (L : ℕ) {θ A : ℝ}
    (Ht : 0 <= θ) (ha : ∀ j, j <= L -> |a j| <= A) :
    iB a L θ <= A * ∑ j ∈ range (L+1), (θ⁻¹)^j * (L.choose j : ℝ) := by
  rw [iB, abs_of_nonneg (inv_nonneg.mpr Ht), mul_sum]
  apply sum_le_sum
  intro j hj
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ha j (Finset.mem_range_succ_iff.mp hj)) (by positivity))
    (Nat.cast_nonneg _)

theorem il (a : ℕ -> ℝ) (L : ℕ) {θ A : ℝ}
    (Ht : 0 < θ) (hT1 : θ <= 1) (hA : 0 <= A)
    (ha : ∀ j, j <= L -> |a j| <= A) :
    iB a L θ <= A * (2 : ℝ) ^ L * (θ⁻¹) ^ L := by
  have hi := (one_le_inv₀ Ht).mpr hT1
  unfold iB
  rw [abs_of_nonneg (inv_nonneg.mpr Ht.le), mul_right_comm]
  apply Sb (L+1) L le_rfl (by positivity)
  intro j hj
  have Hj := Finset.mem_range_succ_iff.mp hj
  exact mul_le_mul_of_nonneg_right (mul_le_mul (ha j Hj) (pow_le_pow_right₀ hi Hj)
    (by positivity) hA) (Nat.cast_nonneg _)

noncomputable def jE (L : ℕ) (θ K : ℝ) (n : ℕ) : ℝ :=
  K * θ⁻¹ * ∑ j ∈ range L, (θ⁻¹) ^ j * (n.choose j : ℝ)

theorem jn (L : ℕ) {θ K : ℝ} (Ht : 0 <= θ) (hK : 0 <= K)
    (n : ℕ) : 0 <= jE L θ K n := by
  apply mul_nonneg (mul_nonneg hK (inv_nonneg.mpr Ht))
  exact sum_nonneg (fun j _ =>
    mul_nonneg (pow_nonneg (inv_nonneg.mpr Ht) j) (Nat.cast_nonneg _))

theorem jm (L : ℕ) {θ K : ℝ} (Ht : 0 <= θ) (hK : 0 <= K)
    {m n : ℕ} (Hn : m <= n) : jE L θ K m <= jE L θ K n := by
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (inv_nonneg.mpr Ht))
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr Ht) j)
  exact_mod_cast Nat.choose_le_choose j Hn

theorem Iv (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ) (n : ℕ) :
    iN a (L + 1) θ (n + 1) - iN a (L + 1) θ n =
      θ⁻¹ * ∑ j ∈ range (L + 1), a (j + 1) * (θ⁻¹) ^ j * (n.choose j : ℝ) := by
  unfold iN
  rw [NS]
  unfold nV
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [pow_succ]
  ring

theorem iL (a : ℕ -> ℝ) (L : ℕ) {θ A : ℝ}
    (Ht : 0 < θ) (hT1 : θ <= 1) (hA : 0 <= A)
    (ha : ∀ j, j <= L + 1 -> |a j| <= A) :
    iB a (L + 1) θ <= jE (L + 1) θ (2 * A) (L + 1) := by
  let F := ∑ j ∈ range (L+1), (θ⁻¹)^j * ((L+1).choose j : ℝ)
  have hi := (one_le_inv₀ Ht).mpr hT1
  have hj : (θ⁻¹)^L <= F := by
    have hc : (1:ℝ) <= (L+1).choose L := by exact_mod_cast Nat.choose_pos (Nat.le_succ L)
    exact (le_mul_of_one_le_right (by positivity) hc).trans (Finset.single_le_sum
      (f:=fun j => (θ⁻¹)^j * ((L+1).choose j : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_range_succ_iff.mpr le_rfl))
  have hF : 0 <= F := (pow_nonneg (inv_nonneg.mpr Ht.le) L).trans hj
  refine (Il a (L+1) Ht.le ha).trans ?_
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, pow_succ]
  change A*(F+(θ⁻¹)^L*θ⁻¹) <= 2*A*θ⁻¹*F
  calc
    _ <= A*(F*θ⁻¹+F*θ⁻¹) := by gcongr; exact le_mul_of_one_le_right hF hi
    _ = _ := by ring

theorem Ai (a : ℕ -> ℝ) (L : ℕ) {θ A : ℝ}
    (Ht : 0 < θ) (hT1 : θ <= 1) (hA : 0 <= A)
    (ha : ∀ j, j <= L + 1 -> |a j| <= A) (n : ℕ) :
    |Cn a (L + 1) θ (n + 1) -
        Cn a (L + 1) θ n| <=
      jE (L + 1) θ (2 * A) n := by
  have hi0 : 0 <= θ⁻¹ := inv_nonneg.mpr Ht.le
  by_cases hn : n + 1 <= L + 1
  · rw [Cn, if_pos hn, Cn,
      if_pos (show n <= L + 1 by omega), Iv,
      abs_mul, abs_of_nonneg hi0]
    have hs :
        |∑ j ∈ range (L + 1), a (j + 1) * (θ⁻¹) ^ j * (n.choose j : ℝ)| <=
          A * ∑ j ∈ range (L + 1), (θ⁻¹) ^ j * (n.choose j : ℝ) := by
      calc
        _ <= ∑ j ∈ range (L + 1),
            |a (j + 1) * (θ⁻¹) ^ j * (n.choose j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ <= ∑ j ∈ range (L + 1),
            A * ((θ⁻¹) ^ j * (n.choose j : ℝ)) := by
          apply sum_le_sum
          intro j hj
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hi0,
            abs_of_nonneg (Nat.cast_nonneg (n.choose j) : (0 : ℝ) <= _)]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (ha (j + 1) (by
            have := Finset.mem_range.mp hj
            omega)) (mul_nonneg (pow_nonneg hi0 j) (Nat.cast_nonneg _))
        _ = _ := (mul_sum ..).symm
    have hsum : 0 <= ∑ j ∈ range (L + 1), (θ⁻¹) ^ j * (n.choose j : ℝ) :=
      sum_nonneg (fun j _ =>
        mul_nonneg (pow_nonneg hi0 j) (Nat.cast_nonneg _))
    have Hr : 0 <= A * θ⁻¹ *
        ∑ j ∈ range (L + 1), (θ⁻¹) ^ j * (n.choose j : ℝ) :=
      mul_nonneg (mul_nonneg hA hi0) hsum
    unfold jE
    exact (mul_le_mul_of_nonneg_left hs hi0).trans (by nlinarith)
  · by_cases Hn : n = L + 1
    · subst n
      rw [cz a (L + 1) θ (by omega), zero_sub, abs_neg]
      exact (aL a (L + 1) θ (L + 1)).trans
        (iL a L Ht hT1 hA ha)
    · have hL : L + 1 < n := by omega
      rw [cz a (L + 1) θ (by omega),
        cz a (L + 1) θ hL, sub_self, abs_zero]
      exact jn (L + 1) Ht.le (mul_nonneg (by norm_num) hA) n

end Newton

section SV

variable {α : Type u} [DecidableEq α]

noncomputable def bV (T : Finset α) (θ : ℝ)
    (f : Finset α -> ℝ) : ℝ :=
  bm T θ (fun S => (f S) ^ 2) - (bm T θ f) ^ 2

theorem BS (T : Finset α) (θ : ℝ) (f g : Finset α -> ℝ) :
    bm T θ (fun S => f S - g S) =
      bm T θ f - bm T θ g := by
  simp only [bm, mul_sub, Finset.sum_sub_distrib]

theorem ab (T : Finset α) {θ K : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) (f g : Finset α -> ℝ)
    (hfg : ∀ S, S ⊆ T -> |f S - g S| <= K) :
    |bm T θ f - bm T θ g| <= K := by
  apply abs_le.mpr
  constructor
  · have h := Bm T Ht hT1
      (f := fun _ => -K) (g := fun S => f S - g S)
      (fun S hS => (abs_le.mp (hfg S hS)).1)
    simpa only [Bc, BS] using h
  · have h := Bm T Ht hT1
      (f := fun S => f S - g S) (g := fun _ => K)
      (fun S hS => (abs_le.mp (hfg S hS)).2)
    simpa only [Bc, BS] using h

theorem bI {T : Finset α} {t : α} (ht : t ∉ T)
    (θ : ℝ) (f : Finset α -> ℝ) :
    bm (insert t T) θ f =
      (1 - θ) * bm T θ f +
        θ * bm T θ (fun S => f (insert t S)) := by
  unfold bm
  rw [Finset.sum_powerset_insert ht]
  simp only [mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro S hS
    have Ht : t ∉ S := fun h => ht (Finset.mem_powerset.mp hS h)
    have HT : t ∉ T \ S := fun h => ht (Finset.mem_sdiff.mp h).1
    rw [bW, Finset.insert_sdiff_of_notMem T Ht,
      Finset.card_insert_of_notMem HT, pow_succ]
    unfold bW
    ring
  · apply sum_congr rfl
    intro S hS
    have Ht : t ∉ S := fun h => ht (Finset.mem_powerset.mp hS h)
    have hD : insert t T \ insert t S = T \ S := by
      ext x
      by_cases hx : x = t
      · subst x
        simp [ht]
      · simp [hx]
    rw [bW, hD, Finset.card_insert_of_notMem Ht, pow_succ]
    unfold bW
    ring

theorem Va {T : Finset α} {t : α} (ht : t ∉ T)
    (θ : ℝ) (f : Finset α -> ℝ) :
    bV (insert t T) θ f =
      (1 - θ) * bV T θ f +
      θ * bV T θ (fun S => f (insert t S)) +
      θ * (1 - θ) *
        (bm T θ (fun S => f (insert t S)) - bm T θ f) ^ 2 := by
  unfold bV
  rw [bI ht, bI ht]
  ring

theorem Bv (T : Finset α) {θ K : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) (f : Finset α -> ℝ)
    (Hj : ∀ t ∈ T, ∀ S : Finset α, S ⊆ T -> t ∉ S ->
      |f (insert t S) - f S| <= K) :
    bV T θ f <= (T.card : ℝ) * θ * (1 - θ) * K ^ 2 := by
  induction T using Finset.induction_on generalizing f with
  | empty =>
      simp [bV, bm, bW]
  | @insert t T ht ih =>
      have h0 := ih f (by
        intro q hq S hS Hq
        exact Hj q (Finset.mem_insert_of_mem hq) S
          (hS.trans (Finset.subset_insert t T)) Hq)
      have h1 := ih (fun S => f (insert t S)) (by
        intro q hq S hS Hq
        have HT : q ≠ t := fun h => ht (h ▸ hq)
        have HQ : q ∉ insert t S := by simp [HT, Hq]
        have h := Hj q (Finset.mem_insert_of_mem hq) (insert t S)
          (Finset.insert_subset_insert t hS) HQ
        simpa only [Finset.insert_comm] using h)
      have Hn := ab T Ht hT1
        (fun S => f (insert t S)) f (by
          intro S hS
          exact Hj t (Finset.mem_insert_self t T) S
            (hS.trans (Finset.subset_insert t T)) (fun h => ht (hS h)))
      have hs := pow_le_pow_left₀ (abs_nonneg _) Hn 2
      rw [sq_abs] at hs
      rw [Va ht]
      refine (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hT1))
        (mul_le_mul_of_nonneg_left h1 Ht))
        (mul_le_mul_of_nonneg_left hs (mul_nonneg Ht (sub_nonneg.mpr hT1)))).trans_eq ?_
      rw [Finset.card_insert_of_notMem ht, Nat.cast_add, Nat.cast_one]
      ring

theorem aS (A E : Finset α) (f : Finset α -> ℝ)
    (K : α -> ℝ)
    (Hj : ∀ t ∈ A, ∀ B : Finset α, B ⊆ A -> t ∉ B ->
      |f (insert t B) - f B| <= K t)
    (hEA : E ⊆ A) :
    |f (A \ E) - f A| <= ∑ t ∈ E, K t := by
  revert hEA
  induction E using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert t E ht ih =>
      intro hEA
      have HT : t ∈ A := hEA (Finset.mem_insert_self _ _)
      have hea : E ⊆ A := fun x hx => hEA (Finset.mem_insert_of_mem hx)
      have hse : insert t (A \ insert t E) = A \ E := by
        ext x
        by_cases hx : x = t
        · subst x
          simp [HT, ht]
        · simp [hx]
      have Ht := Hj t HT (A \ insert t E) Finset.sdiff_subset (by simp)
      rw [hse] at Ht
      calc
        |f (A \ insert t E) - f A| <=
            |f (A \ insert t E) - f (A \ E)| + |f (A \ E) - f A| :=
          abs_sub_le _ _ _
        _ <= K t + ∑ s ∈ E, K s :=
          add_le_add (by simpa only [abs_sub_comm] using Ht) (ih hea)
        _ = ∑ s ∈ insert t E, K s := by rw [Finset.sum_insert ht]

end SV

section FF

variable {G : Type v} [AddCommGroup G] [DecidableEq G]

theorem Rr (A S : Finset G) (t x : G)
    (ht : t ∉ S) :
    rC A (insert t S) x =
      if x - t ∈ A then rC A S x + 1 else rC A S x := by
  by_cases hx : x - t ∈ A <;>
    simp [rC, Finset.filter_insert, hx, ht]

theorem FU [Fintype G] (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    (A S : Finset G) : fS a L θ A S = fS a L θ S A := by
  unfold fS
  apply sum_congr rfl
  intro x _
  rw [RG.rp]

theorem AL [Fintype G] (a : ℕ -> ℝ) (L : ℕ)
    (θ : ℝ) (A S : Finset G) (t : G) (ht : t ∉ S) :
    |fS a L θ A (insert t S) - fS a L θ A S| <=
      (A.card : ℝ) * (2 * iB a L θ) := by
  classical
  unfold fS
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ x : G, (Cn a L θ (rC A (insert t S) x) -
        Cn a L θ (rC A S x))|
        <= ∑ x : G, |Cn a L θ (rC A (insert t S) x) -
            Cn a L θ (rC A S x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ x : G, if x - t ∈ A then 2 * iB a L θ else 0 := by
      apply sum_le_sum
      intro x _
      by_cases hx : x - t ∈ A
      · rw [if_pos hx]
        exact Al a L θ _ _
      · rw [Rr A S t x ht, if_neg hx,
          sub_self, abs_zero, if_neg hx]
    _ = (A.card : ℝ) * (2 * iB a L θ) := by
      rw [← Finset.sum_filter]
      simp [ta]

theorem Af [Fintype G] (a : ℕ -> ℝ) (L : ℕ)
    (θ : ℝ) (A S : Finset G) (u : G) (hu : u ∉ A) :
    |fS a L θ (insert u A) S - fS a L θ A S| <=
      (S.card : ℝ) * (2 * iB a L θ) := by
  rw [FU a L θ (insert u A) S, FU a L θ A S]
  exact AL a L θ S A u hu

theorem Fv [Fintype G] (a : ℕ -> ℝ) (L : ℕ) {θ : ℝ}
    (hθ : 0 <= θ) (hT1 : θ <= 1) (A T : Finset G) :
    bV T θ (fS a L θ A) <=
      (T.card : ℝ) * θ * (1 - θ) *
        ((A.card : ℝ) * (2 * iB a L θ)) ^ 2 := by
  apply Bv T hθ hT1
  intro t _ S _ Ht
  exact AL a L θ A S t Ht

theorem aF [Fintype G] (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    (A E S : Finset G) (hEA : E ⊆ A) :
    |fS a L θ (A \ E) S - fS a L θ A S| <=
      (E.card : ℝ) * (S.card : ℝ) * (2 * iB a L θ) := by
  have h := aS A E (fun B => fS a L θ B S)
    (fun _ => (S.card : ℝ) * (2 * iB a L θ))
    (fun t _ B _ Ht => Af a L θ B S t Ht) hEA
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using h

end FF

end GS.PS

end

end

end
section
namespace GC
open Filter Topology gp gs
noncomputable section

def cC (k : ℕ) := ⌊(k : ℝ)^(1/16 : ℝ)⌋₊
def oC (k : ℕ) := ⌊(k : ℝ)^(3/4 : ℝ)⌋₊
def bC (d k : ℕ) := (d*k*5)*(1+cN k*cC k)
def SL (L k : ℕ) := aM L * ((theta L k)⁻¹)^L
def moment (L : ℕ) := ⌈2 / alpha L⌉₊ + 1
def ro (d L : ℕ) : ℝ := 2 * (L+1 : ℕ) * (2:ℝ)^(L * moment L) * (d+L+1 : ℕ)
def rt (d L k : ℕ) : ℝ := ro d L * k * (M L k : ℝ)^(L+1)

theorem su {L : ℕ} (hL : 2 <= L) : (L:ℝ)*es L < 1/8 := by
  have h := (gT hL).sre
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have he : (L:ℝ)*Et L = 1/4 := by unfold Et; field_simp
  linarith only [h,he]

theorem fo (e : ℝ) : ob e (fun k => (⌊(k:ℝ)^e⌋₊ : ℕ)) :=
  (po e).dom (.of_forall fun _ => ⟨Nat.cast_nonneg _,Nat.floor_le (by positivity)⟩)

theorem Cd (d L : ℕ) : ob (1-es L) (fun k => (cP d L k : ℝ)) :=
  ((po _).scale (2*d)).dom (.of_forall fun k => ⟨Nat.cast_nonneg _,Cl d L k⟩)

theorem bO (d : ℕ) : ob (27/16) (fun k => (bC d k : ℝ)) := by
  have hr := ((cco 1).raise (show (0:ℝ) <= 5/8 + 1/16 by norm_num)).add
    ((fo (5/8)).mul (fo (1/16)))
  have h := (oo.mul hr).scale (d * 5)
  convert h using 1
  · norm_num
  · funext k
    simp [bC, cN, cC]
    ring

theorem OR (L : ℕ) : ob (es L * L) (SL L) :=
  ((iO L).pow L).scale (aM L)

theorem rro (d : ℕ) {L : ℕ} (hL : 2 <= L) :
    ob (1 + alpha L * (L+1 : ℕ)) (rt d L) := by
  have h := (oo.mul ((MO hL).pow (L+1))).scale (ro d L)
  change ob _ (fun k : ℕ => ro d L * k * (M L k : ℝ)^(L+1))
  simpa only [mul_assoc] using h

theorem pX {m : ℕ} (hm : 1 <= m) (L : ℕ) :
    (∑ j ∈ Finset.range L, ((m-1).choose j : ℝ)) <= (L:ℝ)*(m:ℝ)^L := by
  calc
    _ <= ∑ _j ∈ Finset.range L, (m:ℝ)^L := by
      apply Finset.sum_le_sum
      intro j hj
      exact_mod_cast (Nat.choose_le_pow (m-1) j).trans
        ((Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans (Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hj).le))
    _ = _ := by simp

theorem Mk (L : ℕ) :
    ob (2-delta L) (fun k => (mA L k : ℝ)) := fo _

structure DB (d L k : ℕ) (β : ℝ) : Prop where
  exc : (mA L k : ℝ) + (bC d k : ℝ) + 5*(cP d L k : ℝ)^2 <= (k:ℝ)^2/4
  mas : SL L k * ((mA L k : ℝ) + (bC d k : ℝ)) <= β*(k:ℝ)^2/16
  score : (30*cN k : ℕ)*(cP d L k : ℝ)*(2*SL L k) +
    (Bd L k : ℝ)*((L:ℝ)*rt d L k) +
    2*SL L k*(mA L k : ℝ) <= 3*β*(k:ℝ)^2/64

theorem ED (d : ℕ) {L : ℕ} {β : ℝ} (hL : 2 <= L) (hβ : 0 < β) :
    ∀ᶠ k : ℕ in atTop, DB d L k β := by
  have g := gT hL
  have hl := su hL
  have hp : (0:ℝ) < alpha L := g.aP
  have hn := (Mk L).small (b := 2) (by linarith [g.da]) (c := 1/16) (by norm_num)
  have HB := (bO d).small (b := 2) (by norm_num) (c := 1/16) (by norm_num)
  have Hr := (((Cd d L).pow 2).scale 5).small (b := 2)
    (by push_cast; linarith [g.sT]) (c := 1/16) (by norm_num)
  have Hk := ((OR L).mul (Mk L)).small (b := 2)
    (by linarith [g.SK]) (c := β/64) (by positivity)
  have hLO := ((OR L).mul (bO d)).small (b := 2)
    (by linarith) (c := β/64) (by positivity)
  have Hn := ((((fo (5/8)).mul (Cd d L)).mul (OR L)).scale 60).small
    (b := 2) (by linarith [g.sT]) (c := β/128) (by positivity)
  have HR := (((bbo hL).mul (rro d hL)).scale L).small (b := 2)
    (by unfold dP; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg L) hp.le])
    (c := β/128) (by positivity)
  filter_upwards [hn,HB,Hr,Hk,hLO,Hn,HR] with k h1 h2 h3 h4 h5 h6 h7
  simp only [Real.rpow_two] at h1 h2 h3 h4 h5 h6 h7
  change 60 * ((cN k : ℝ) * (cP d L k : ℝ) * SL L k) <= _ at h6
  constructor
  · linarith
  · linarith only [h4,h5,mul_nonneg hβ.le (sq_nonneg (k:ℝ))]
  · push_cast
    linarith

end
end GC

end

section
section

namespace GS

namespace WC

open scoped BigOperators FinsetFamily

universe u v

open SP

section wc

variable {α : Type u} {ι : Type v} [DecidableEq α]

theorem wS (I : Finset ι) (support : ι -> Finset α)
    (weight : ι -> ℝ) (θ : ℝ) :
    wO I support weight θ =
      ∑ i ∈ I, ∑ j ∈ I,
        if Disjoint (support i) (support j) then 0 else
          weight i * weight j * θ ^ (support i ∪ support j).card := by
  classical
  unfold wO lO
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : Disjoint (support i) (support j) <;> simp [h, mul_assoc]

end wc

end WC

end GS

end

section

namespace GS

namespace SM

open scoped BigOperators Pointwise

open DP cm

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem mf {G : Type*} [AddCommGroup G] [DecidableEq G] (d : SD G)
    (x t : G) : t ∈ Fs d x ↔ t ∈ d.2.2.2 /\ x - t ∈ ss d := by
  simp [Fs]

theorem cf {G : Type*} [AddCommGroup G] [DecidableEq G] (d : SD G) (x : G) :
    (Fs d x).card = sC d x := rfl

theorem eH (d : SD G)
    (x : G) (hx : x ∈ eT d) : 0 < sC d x := by
  classical
  obtain ⟨t, ht, q, hq, hD, hnot⟩ := (Finset.mem_filter.mp hx).2
  rw [← cf]
  exact Finset.card_pos.mpr ⟨t, ht⟩

theorem LM (d : SD G)
    (L : ℕ) (i : G × Finset G) (hi : i ∈ nL d L) :
    i.2.image (fun u => i.1 - u) ⊆ d.2.2.2 := by
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
  have Hr := ((mn d L i).mp hi).2.1 hu
  rcases Finset.mem_image.mp (Finset.mem_inter.mp Hr).1 with ⟨s, hs, hsu⟩
  rw [← hsu]
  simpa using hs

theorem As (a : ℕ -> ℝ) (θ : ℝ)
    (d : SD G) (Y : Finset G)
    (i : G × Finset G) :
    |sw a θ d Y i| <=
      |PS.Sc a θ (sC d i.1) i.2.card| := by
  classical
  unfold sw
  split_ifs
  · simp
  · by_cases hw : 0 <= PS.Sc a θ (sC d i.1) i.2.card
    · rw [min_eq_right hw, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left (le_of_not_ge hw)]
  · exact le_rfl

theorem Pw (a : ℕ -> ℝ) (θ : ℝ)
    (d : SD G) (Y : Finset G)
    (i : G × Finset G) :
    pW a θ d Y i <=
      |PS.Sc a θ (sC d i.1) i.2.card| := by
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans (As a θ d Y i)

theorem Nw (a : ℕ -> ℝ) (θ : ℝ)
    (d : SD G) (Y : Finset G)
    (i : G × Finset G) :
    nW a θ d Y i <=
      |PS.Sc a θ (sC d i.1) i.2.card| := by
  exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (As a θ d Y i)

end SM

end GS

end

end

section
namespace GC
open Filter Topology gp gs
noncomputable section

theorem Vs (d : ℕ) {L : ℕ} {β : ℝ} (hL : 2 <= L) (hβ : 0 < β) :
    ∀ᶠ k : ℕ in atTop,
      (d:ℝ)*k*theta L k * ((k:ℝ)*(2*SL L k))^2 <= (1/10)* (β*(k:ℝ)^2/256)^2 := by
  have h := (((oo.scale d).mul (po (-es L))).mul
    ((oo.mul ((OR L).scale 2)).pow 2)).small (b := 4)
    (by push_cast; linarith [(gT hL).ssv]) (c := (1/10)*(β/256)^2) (by positivity)
  filter_upwards [h] with k hk
  change (d:ℝ)*k*theta L k * ((k:ℝ)*(2*SL L k))^2 <= (1/10)*(β/256)^2*(k:ℝ)^(4:ℝ) at hk
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hk
  linarith only [hk]

theorem ees (d : ℕ) {L : ℕ} {β R : ℝ} (hL : 2 <= L) (hβ : 0 < β) (hR : 0 < R) :
    ∀ᶠ k : ℕ in atTop, 5*((d:ℝ)*k)^2 * theta L k *
      (∑ j ∈ Finset.range L, ((M L k-1).choose j : ℝ)) <=
      (1/10)*(β*(k:ℝ)^2/(16*R)) := by
  have h := (((oo.scale d).pow 2).scale 5).mul (po (-es L))
  have hv := (h.mul (((MO hL).pow L).scale L)).small (b := 2)
    (by unfold es; push_cast; nlinarith [(gT hL).aP,
      mul_nonneg (Nat.cast_nonneg L) (gT hL).aP.le])
    (c := (1/10)*(β/(16*R))) (by positivity)
  filter_upwards [hv,eventually_ge_atTop 1] with k hk Hk
  rw [Real.rpow_two] at hk
  have hp := pX (show 1 <= M L k by exact_mod_cast Mo hL Hk) L
  refine (mul_le_mul_of_nonneg_left hp (by unfold theta; positivity)).trans ?_
  change 5*((d:ℝ)*k)^2 * theta L k * (L*(M L k:ℝ)^L) <= (1/10)*(β/(16*R))*(k:ℝ)^2 at hk
  exact hk.trans_eq (by ring)

theorem sss {d L : ℕ} (hd : 0 < d) (hL : 2 <= L) :
    ∀ᶠ k : ℕ in atTop, (((d*k:ℕ):ℝ)*theta L k)^(-1/2:ℝ) <= 1/10 := by
  have h := (Nt (show 0 < 1-es L by
    linarith [(gT hL).Eo,(gT hL).rH])).const_mul_atTop (by exact_mod_cast hd : (0:ℝ)<d)
  have hli := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp h
  filter_upwards [hli.eventually_le_const (by norm_num : (0:ℝ)<1/10),eventually_ge_atTop 1] with k hk Hk
  change ((d:ℝ)*Ss L k)^(-(1/2):ℝ) <= _ at hk
  simpa only [Se Hk,Nat.cast_mul,mul_assoc,neg_div] using hk

end
end GC

end

section
open Finset (mem_filter mem_sdiff range sum_congr sum_filter sum_le_sum sum_nonneg)
section
section

namespace GS.MD

open scoped BigOperators Pointwise

open PS

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

noncomputable def rr (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    (A S X : Finset G) : ℝ :=
  ∑ x ∈ Finset.univ \ X, Cn a L θ (rC A S x)

noncomputable def ri (L : ℕ) (θ K : ℝ)
    (A S X : Finset G) (u : G) : ℝ :=
  ∑ t ∈ S.filter (fun t => u + t ∉ X),
    jE L θ K (rC A S (u + t) - 1)

theorem fm (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    (A S X : Finset G) :
    fS a L θ A S = rr a L θ A S X +
      ∑ x ∈ X, Cn a L θ (rC A S x) := by
  exact (Finset.sum_sdiff (Finset.subset_univ X)).symm

theorem Md {G : Type*} [AddCommGroup G] [DecidableEq G] (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    (A B S X : Finset G) :
    |(∑ x ∈ X, Cn a L θ (rC B S x)) -
        ∑ x ∈ X, Cn a L θ (rC A S x)| <=
      2 * iB a L θ * (X.card : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa [mul_comm] using X.sum_le_card_nsmul _ _ fun x _ => Al a L θ
    (rC B S x) (rC A S x)

theorem ar (a : ℕ -> ℝ) (L : ℕ)
    (hL : 1 <= L) {θ C : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (hC : 0 <= C)
    (ha : ∀ j, j <= L -> |a j| <= C)
    (A B S X : Finset G) (u : G) (hBA : B ⊆ A) (Hu : u ∈ A) (HU : u ∉ B) :
    |rr a L θ (insert u B) S X - rr a L θ B S X| <=
      ri L θ (2 * C) A S X u := by
  classical
  have Hr (x : G) : rC (insert u B) S x =
      if x - u ∈ S then rC B S x + 1 else rC B S x := by
    rw [RG.rp (insert u B) S,
      Rr S B u x HU,
      RG.rp S B]
  have HR (n : ℕ) :
      |Cn a L θ (n + 1) - Cn a L θ n| <=
        jE L θ (2 * C) n := by
    have h := Ai a (L - 1) Ht hT1 hC
      (fun j hj => ha j (by omega)) n
    simpa only [Nat.sub_add_cancel hL] using h
  have hK : 0 <= 2 * C := mul_nonneg (by norm_num) hC
  unfold rr
  rw [← Finset.sum_sub_distrib]
  calc
    _ <= ∑ x ∈ Finset.univ \ X,
        |Cn a L θ (rC (insert u B) S x) -
          Cn a L θ (rC B S x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ x ∈ Finset.univ \ X, if x - u ∈ S then
        jE L θ (2 * C) (rC A S x - 1) else 0 := by
      apply sum_le_sum
      intro x _
      rw [Hr]
      by_cases hx : x - u ∈ S
      · rw [if_pos hx, if_pos hx]
        have HN : rC B S x + 1 <= rC A S x := by
          have h := Rm
            (Finset.insert_subset_iff.mpr ⟨Hu, hBA⟩) (Finset.Subset.refl S) x
          rw [Hr, if_pos hx] at h
          exact h
        exact (HR _).trans
          (jm L Ht.le hK (by omega))
      · rw [if_neg hx, if_neg hx, sub_self, abs_zero]
    _ = ri L θ (2 * C) A S X u := by
      unfold ri
      rw [← sum_filter]
      refine Finset.sum_bij (fun x _ => x - u) ?_ ?_ ?_ ?_
      · intro x hx
        rcases mem_filter.mp hx with ⟨HX, hhS⟩
        apply mem_filter.mpr
        refine ⟨hhS, ?_⟩
        have Hn : u + (x - u) = x := by abel
        rw [Hn]
        exact (mem_sdiff.mp HX).2
      · intro x _ y _ Hy
        exact sub_left_inj.mp Hy
      · intro t ht
        rcases mem_filter.mp ht with ⟨HT, Hx⟩
        refine ⟨u + t, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · exact mem_sdiff.mpr ⟨Finset.mem_univ _, Hx⟩
        · simpa only [add_sub_cancel_left] using HT
        · exact add_sub_cancel_left u t
      · intro x _
        have hx : u + (x - u) = x := by abel
        rw [hx]

theorem AI (a : ℕ -> ℝ) (L : ℕ)
    (hL : 1 <= L) {θ C : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (hC : 0 <= C)
    (ha : ∀ j, j <= L -> |a j| <= C)
    (A E S X : Finset G) (hEA : E ⊆ A) :
    |rr a L θ (A \ E) S X - rr a L θ A S X| <=
      ∑ u ∈ E, ri L θ (2 * C) A S X u := by
  exact aS A E (fun B => rr a L θ B S X)
    (ri L θ (2 * C) A S X)
    (fun u hu B hBA Hu =>
      ar a L hL Ht hT1 hC ha A B S X u hBA hu Hu)
    hEA

theorem af (a : ℕ -> ℝ) (L : ℕ)
    (hL : 1 <= L) {θ C : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (hC : 0 <= C)
    (ha : ∀ j, j <= L -> |a j| <= C)
    (A E S X : Finset G) (hEA : E ⊆ A) :
    |fS a L θ (A \ E) S - fS a L θ A S| <=
      (∑ u ∈ E, ri L θ (2 * C) A S X u) +
        2 * iB a L θ * (X.card : ℝ) := by
  rw [fm a L θ (A \ E) S X, fm a L θ A S X,
    add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add
    (AI a L hL Ht hT1 hC ha A E S X hEA)
    (Md a L θ A (A \ E) S X))

theorem fSd (a : ℕ -> ℝ) (L : ℕ)
    (hL : 1 <= L) {θ C K : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1)
    (hC : 0 <= C) (hK : 0 <= K) (ha : ∀ j, j <= L -> |a j| <= C)
    (A E S X : Finset G) (b : ℕ) (hEA : E ⊆ A) (HB : E.card <= b)
    (Hn : ∀ u ∈ E, ri L θ (2 * C) A S X u <= K) :
    fS a L θ (A \ E) S <= fS a L θ A S +
      (b : ℝ) * K + 2 * iB a L θ * (X.card : ℝ) := by
  have h := (le_abs_self (fS a L θ (A \ E) S - fS a L θ A S)).trans
    (af a L hL Ht hT1 hC ha A E S X hEA)
  have hsum : (∑ u ∈ E, ri L θ (2 * C) A S X u) <= (b : ℝ) * K := by
    calc
      _ <= ∑ _u ∈ E, K := sum_le_sum Hn
      _ = (E.card : ℝ) * K := by simp
      _ <= (b : ℝ) * K := mul_le_mul_of_nonneg_right (by exact_mod_cast HB) hK
  linarith

end GS.MD

end

section

namespace GS.SI

open scoped BigOperators Pointwise Classical

open PS SP rb

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def sR (A T X : Finset G) (u t : G) : Finset G :=
  if u + t ∈ X then ∅ else T.filter (fun q => u + t - q ∈ A)

theorem sRc (A T X : Finset G) (u : G) (M : ℕ)
    (hM : ∀ x : G, x ∉ X -> rC A T x <= M) (t : G) :
    (sR A T X u t).card <= M := by
  by_cases hx : u + t ∈ X
  · simp [sR, hx]
  · simpa only [sR, if_neg hx, rC] using hM (u + t) hx

theorem Ge (A T X : Finset G) (u t q : G)
    (hq : q ∈ sR A T X u t) : u + t - q ∈ A := by
  by_cases hx : u + t ∈ X
  · simp [sR, hx] at hq
  · exact (mem_filter.mp (show q ∈ T.filter (fun q => u+t-q ∈ A) by simpa [sR,hx] using hq)).2

theorem Sw (A T X S : Finset G) (u t : G) (Ht : S ⊆ T)
    (hx : u + t ∉ X) :
    sR A T X u t ∩ S = S.filter (fun q => u + t - q ∈ A) := by
  ext q
  simp only [sR, if_neg hx, Finset.mem_inter, mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨Ht h.1,h.2⟩,h.1⟩⟩

theorem srS (E S : Finset G) (W : G -> Finset G) (d : ℕ)
    (hSE : S ⊆ E) :
    (rS E W d).filter (fun i => i.2 ⊆ S) = rS S W d := by
  ext i
  simp only [mem_filter, mR]
  constructor
  · rintro ⟨⟨HT, qw, Hr, Hq⟩, QS⟩
    exact ⟨QS Hq, Finset.subset_inter (qw.trans Finset.inter_subset_left) QS,
      Hr, Hq⟩
  · rintro ⟨Ht, QW, Hr, Hq⟩
    exact ⟨⟨hSE Ht, Finset.subset_inter (QW.trans Finset.inter_subset_left)
      ((QW.trans Finset.inter_subset_right).trans hSE), Hr, Hq⟩,
      QW.trans Finset.inter_subset_right⟩

theorem csr (A T X S : Finset G) (u : G) (j : ℕ)
    (Ht : S ⊆ T) (hu : u ∈ A) :
    (rS S (sR A T X u) (j + 1)).card =
      ∑ t ∈ S.filter (fun t => u + t ∉ X),
        (rC A S (u + t) - 1).choose j := by
  have Hr : (rS S (sR A T X u) (j + 1)).card =
      ∑ t ∈ S, (((sR A T X u t ∩ S).powersetCard (j + 1)).filter
        (fun Q => {t} ⊆ Q)).card := by
    have heq : rS S (sR A T X u) (j + 1) =
        RS.lR S (fun t =>
          ((sR A T X u t ∩ S).powersetCard (j + 1)).filter
            (fun Q => {t} ⊆ Q)) := by
      ext ⟨t, Q⟩
      simp only [mR, RS.ML, mem_filter,
        Finset.mem_powersetCard, Finset.singleton_subset_iff]
      tauto
    rw [heq, RS.cR]
  rw [Hr, sum_filter]
  apply sum_congr rfl
  intro t ht
  by_cases hx : u + t ∈ X
  · simp [sR, hx]
  · rw [if_pos hx]
    have HT : {t} ⊆ sR A T X u t ∩ S := by
      apply Finset.singleton_subset_iff.mpr
      rw [Sw A T X S u t Ht hx]
      exact mem_filter.mpr ⟨ht, by simpa only [add_sub_cancel_right] using hu⟩
    rw [Finset.card_filter_powersetCard_subset {t}
      (sR A T X u t ∩ S) (j + 1) HT (by simp)]
    rw [Sw A T X S u t Ht hx]
    simp only [Finset.card_singleton, Nat.add_sub_cancel]
    rfl

noncomputable def Sd (E A T X : Finset G) (u : G) (d : ℕ)
    (θ K : ℝ) (S : Finset G) : ℝ :=
  cS (rS E (sR A T X u) d)
    (fun i => i.2) (fun _ => K * (θ⁻¹) ^ d) S

theorem SG (E A T X S : Finset G) (u : G) (j : ℕ)
    (θ K : ℝ) (hSE : S ⊆ E) (Ht : S ⊆ T) (hu : u ∈ A) :
    Sd E A T X u (j + 1) θ K S =
      ∑ t ∈ S.filter (fun t => u + t ∉ X),
        K * (θ⁻¹) ^ (j + 1) *
          ((rC A S (u + t) - 1).choose j : ℝ) := by
  unfold Sd
  rw [RS.cQ, srS E S _ _ hSE,
    csr A T X S u j Ht hu, Nat.cast_sum, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype G]

theorem rII {G : Type*} [AddCommGroup G] [DecidableEq G] (A B S X : Finset G) (u : G) (L : ℕ)
    {θ K : ℝ} (Ht : 0 <= θ) (hK : 0 <= K) (hBA : B ⊆ A) :
    MD.ri L θ K B S X u <=
      MD.ri L θ K A S X u := by
  apply sum_le_sum
  intro t _
  exact jm L Ht hK
    (Nat.sub_le_sub_right (Rm hBA (Finset.Subset.refl S) (u + t)) 1)

theorem rq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (E A T X S : Finset G) (u : G) (L : ℕ) (θ K : ℝ)
    (hSE : S ⊆ E) (Ht : S ⊆ T) (hu : u ∈ A) :
    MD.ri L θ K A S X u =
      ∑ j ∈ range L, Sd E A T X u (j + 1) θ K S := by
  simp_rw [SG E A T X S u _ θ K hSE Ht hu]
  rw [Finset.sum_comm]
  unfold MD.ri
  apply sum_congr rfl
  intro t _
  unfold jE
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem sG {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A T D X : Finset G} {M d Q J nR : ℕ} {θ K : ℝ}
    (hT : T.card <= nR)
    (hM : ∀ x : G, x ∉ X -> rC A T x <= M)
    (hQ : ∀ v : G, v ∉ D -> (T.filter (fun t => t - v ∈ A)).card <= Q)
    (hJ : CM.NB A J)
    (Ht : 0 < θ) (hK : 0 <= K) (u : G) (B : Finset G) :
    RM.sD
        (rS (RS.Es T D u) (sR A T X u) d)
        (fun i => i.2) (fun _ => K * (θ⁻¹) ^ d) θ B <=
      K * rB nR Q J M d θ B.card := by
  have hc : (RS.Es T D u).card <= nR :=
    (Finset.card_le_card (RS.ES T D u)).trans hT
  exact (SY (Finset.Subset.refl _)
    (fun t _ => sRc A T X u M hM t)
    (fun t _ q hq => Ge A T X u t q hq)
    (RS.Ec hQ u) hJ B hK Ht).trans
    (mul_le_mul_of_nonneg_left
      (RS.de hc Q J M d B.card Ht.le) hK)

theorem fsD {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A E0 T D X : Finset G} {M d Q J nR z : ℕ} {θ K t : ℝ}
    (hT : T.card <= nR)
    (hM : ∀ x : G, x ∉ X -> rC A T x <= M)
    (hQ : ∀ v : G, v ∉ D -> (T.filter (fun s => s - v ∈ A)).card <= Q)
    (hJ : CM.NB A J)
    (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 0 <= K) (ht : 0 < t) (hz : 1 <= z)
    {u : G} (hu : u ∈ A \ E0) :
    bm T θ (fun S =>
      if u ∉ pI A E0 S D /\
          t < Sd (RS.Es T D u) A T X u d θ K S
        then 1 else 0) <=
      ((∑ j ∈ range (d + 1), ((d * z).choose j : ℝ) *
        (K * rB nR Q J M d θ j)) / t) ^ z := by
  let V := RG.oS T D u
  let E := RS.Es T D u
  let Z := Sd E A T X u d θ K
  have Hv : V ⊆ T := Finset.filter_subset _ _
  have Hn : ∀ S, S ⊆ T ->
      (if u ∉ pI A E0 S D /\ t < Z S then (1 : ℝ) else 0) <=
        (if Disjoint V S /\ t < Z S then 1 else 0) := by
    intro S hST
    by_cases HB : u ∉ pI A E0 S D /\ t < Z S
    · have HV : Disjoint V S :=
        (RS.fa hST (mem_sdiff.mp hu).1
          (mem_sdiff.mp hu).2).mp HB.1
      simp only [if_pos HB, if_pos (And.intro HV HB.2), le_refl]
    · rw [if_neg HB]
      split_ifs <;> norm_num
  calc
    _ <= bm T θ (fun S => if Disjoint V S /\ t < Z S then 1 else 0) :=
      Bm T Ht.le hT1 Hn
    _ <= bm E θ (fun S => if t < Z S then 1 else 0) :=
      RS.sj Hv Ht.le hT1 (fun S => t < Z S)
    _ <= _ := by
      apply RS.tA E
        (rS E (sR A T X u) d) (fun i => i.2)
        (fun _ => K * (θ⁻¹) ^ d) Ht.le hT1 ht
        (fun _i hi => Rd hi)
        (fun _i _hi => mul_nonneg hK (pow_nonneg (inv_nonneg.mpr Ht.le) d)) d z hz
        (fun _i hi => le_of_eq (mR.mp hi).2.2.1)
      · intro j
        exact mul_nonneg hK (RS.rn _ _ _ _ _ _ Ht.le)
      · intro j hj
        rw [RS.RL _ _ _ _ _ _ _ hj, mul_zero]
      · intro B
        exact sG hT hM hQ hJ Ht hK u B

theorem frI {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {A E0 T D X : Finset G} {L M Q J nR z : ℕ} {θ K : ℝ}
    (threshold : ℕ -> ℝ)
    (hT : T.card <= nR)
    (hM : ∀ x : G, x ∉ X -> rC A T x <= M)
    (hQ : ∀ v : G, v ∉ D -> (T.filter (fun s => s - v ∈ A)).card <= Q)
    (hJ : CM.NB A J)
    (hθ : 0 < θ) (hT1 : θ <= 1) (hK : 0 <= K)
    (ht : ∀ j ∈ range L, 0 < threshold (j + 1)) (hz : 1 <= z)
    {u : G} (hu : u ∈ A \ E0) :
    bm T θ (fun S =>
      if u ∉ pI A E0 S D /\
          (∑ j ∈ range L, threshold (j + 1)) <
            MD.ri L θ K A S X u
        then 1 else 0) <=
      ∑ j ∈ range L,
        ((∑ r ∈ range (j + 1 + 1), (((j + 1) * z).choose r : ℝ) *
          (K * rB nR Q J M (j + 1) θ r)) /
            threshold (j + 1)) ^ z := by
  let E := RS.Es T D u
  let Dg (j : ℕ) (S : Finset G) :=
    u ∉ pI A E0 S D /\
      threshold (j + 1) < Sd E A T X u (j + 1) θ K S
  have Hn : ∀ S, S ⊆ T ->
      (if u ∉ pI A E0 S D /\
          (∑ j ∈ range L, threshold (j + 1)) <
            MD.ri L θ K A S X u
        then (1 : ℝ) else 0) <=
      ∑ j ∈ range L, if Dg j S then 1 else 0 := by
    intro S Ht
    by_cases HB : u ∉ pI A E0 S D /\
        (∑ j ∈ range L, threshold (j + 1)) <
          MD.ri L θ K A S X u
    · rw [if_pos HB]
      have Hv := (RS.fa Ht
        (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2).mp HB.1
      have hSE : S ⊆ E := RS.EL Ht Hv
      have hsum := HB.2
      rw [rq E A T X S u L θ K
        hSE Ht (mem_sdiff.mp hu).1] at hsum
      obtain ⟨j, hj, hHI⟩ : ∃ j ∈ range L,
          threshold (j + 1) < Sd E A T X u (j + 1) θ K S := by
        by_contra! h
        exact (not_le_of_gt hsum) (sum_le_sum h)
      have Hj : Dg j S := ⟨HB.1, hHI⟩
      simpa only [if_pos Hj] using
        (Finset.single_le_sum (f := fun j => if Dg j S then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) hj)
    · rw [if_neg HB]
      exact sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  calc
    _ <= bm T θ
        (fun S => ∑ j ∈ range L, if Dg j S then 1 else 0) :=
      Bm T hθ.le hT1 Hn
    _ = ∑ j ∈ range L,
        bm T θ (fun S => if Dg j S then 1 else 0) :=
      bs _ _ _ _
    _ <= _ := by
      apply sum_le_sum
      intro j hj
      exact fsD hT hM hQ hJ hθ hT1 hK (ht j hj) hz hu

noncomputable def ib (L M Q J nR z : ℕ) (θ K : ℝ)
    (threshold : ℕ -> ℝ) : ℝ :=
  ∑ j ∈ range L,
    ((∑ r ∈ range (j + 1 + 1), (((j + 1) * z).choose r : ℝ) *
      (K * rB nR Q J M (j + 1) θ r)) /
        threshold (j + 1)) ^ z

theorem It (L M Q J nR z : ℕ) {θ K : ℝ}
    (Ht : 0 <= θ) (hK : 0 <= K) (threshold : ℕ -> ℝ)
    (ht : ∀ j ∈ range L, 0 < threshold (j + 1)) :
    0 <= ib L M Q J nR z θ K threshold := by
  apply sum_nonneg
  intro j hj
  apply pow_nonneg
  apply div_nonneg _ (ht j hj).le
  apply sum_nonneg
  intro r _
  exact mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg hK (RS.rn _ _ _ _ _ _ Ht))

theorem AR
    {A E0 T D X : Finset G} {L M Q J nR z : ℕ} {θ K : ℝ}
    (threshold : ℕ -> ℝ)
    (hT : T.card <= nR)
    (hM : ∀ x : G, x ∉ X -> rC A T x <= M)
    (hQ : ∀ v : G, v ∉ D -> (T.filter (fun s => s - v ∈ A)).card <= Q)
    (hJ : CM.NB A J)
    (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 0 <= K)
    (ht : ∀ j ∈ range L, 0 < threshold (j + 1)) (hz : 1 <= z) :
    bm T θ (fun S => if
        ∃ u ∈ A \ E0, u ∉ pI A E0 S D /\
          (∑ j ∈ range L, threshold (j + 1)) <
            MD.ri L θ K A S X u
        then 1 else 0) <=
      (A.card : ℝ) * ib L M Q J nR z θ K threshold := by
  let bd (u : G) (S : Finset G) := u ∉ pI A E0 S D /\
    (∑ j ∈ range L, threshold (j + 1)) <
      MD.ri L θ K A S X u
  have Hn : ∀ S, S ⊆ T ->
      (if ∃ u ∈ A \ E0, bd u S then (1 : ℝ) else 0) <=
        ∑ u ∈ A \ E0, if bd u S then 1 else 0 := by
    intro S _hS
    by_cases HB : ∃ u ∈ A \ E0, bd u S
    · rw [if_pos HB]
      obtain ⟨u, hu, HB⟩ := HB
      simpa only [if_pos HB] using
        (Finset.single_le_sum (f := fun u => if bd u S then (1 : ℝ) else 0)
          (fun u _ => by split_ifs <;> norm_num) hu)
    · rw [if_neg HB]
      exact sum_nonneg (fun u _ => by split_ifs <;> norm_num)
  calc
    _ <= bm T θ
        (fun S => ∑ u ∈ A \ E0, if bd u S then 1 else 0) :=
      Bm T Ht.le hT1 Hn
    _ = ∑ u ∈ A \ E0, bm T θ
        (fun S => if bd u S then 1 else 0) := bs _ _ _ _
    _ <= ∑ _u ∈ A \ E0, ib L M Q J nR z θ K threshold := by
      apply sum_le_sum
      intro u hu
      exact frI threshold hT hM hQ hJ Ht hT1 hK ht hz hu
    _ = ((A \ E0).card : ℝ) * ib L M Q J nR z θ K threshold := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ <= _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
      (It _ _ _ _ _ _ Ht.le hK threshold ht)

end GS.SI

end

end

end
section
open Finset (card_le_card card_le_card_of_injOn card_pos card_sigma card_union_le filter_subset
  mem_Icc mem_filter mem_image mem_inter mem_powersetCard mem_product mem_sigma
  mem_sub mem_union sum_congr sum_filter sum_le_sum sum_nonneg sum_product)
section
section

namespace GS.OG

open scoped BigOperators Pointwise

open SP

universe u v w

section Em

theorem oF {ι : Type v} {κ : Type w}
    (I : Finset ι) (J : Finset κ) (f : ι -> ℝ) (g : κ -> ℝ) (φ : ι -> κ)
    (hma : ∀ i ∈ I, φ i ∈ J)
    (hinj : Set.InjOn φ (I : Set ι))
    (Ht : ∀ i ∈ I, f i <= g (φ i))
    (hzero : ∀ j ∈ J, 0 <= g j) :
    (∑ i ∈ I, f i) <= ∑ j ∈ J, g j := by
  classical
  calc
    _ <= ∑ i ∈ I, g (φ i) := sum_le_sum Ht
    _ = ∑ j ∈ I.image φ, g j := (Finset.sum_image hinj).symm
    _ <= _ := Finset.sum_le_sum_of_subset_of_nonneg
      (by intro j hj; obtain ⟨i, hi, rfl⟩ := mem_image.mp hj; exact hma i hi)
      (fun j hj _ => hzero j hj)

end Em

section WG

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def pR (A T : Finset G) (x : G) : Finset G :=
  T.filter (fun t => x - t ∈ A)

theorem MP (A T : Finset G) (x t : G) :
    t ∈ pR A T x ↔ t ∈ T /\ x - t ∈ A := mem_filter

theorem pN (A T : Finset G) (x : G) : pR A T x ⊆ T :=
  filter_subset _ _

def mS (x : G) (U : Finset G) : Finset G := U.image (fun u => x - u)

theorem me (x t : G) (U : Finset G) :
    t ∈ mS x U ↔ x - t ∈ U := by
  constructor
  · intro ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    simpa only [sub_sub_cancel] using hu
  · exact fun ht => Finset.mem_image.mpr ⟨x - t, ht, sub_sub_cancel x t⟩

theorem mK (x : G) (U : Finset G) :
    mS x (mS x U) = U := by
  ext t
  simp only [me, sub_sub_cancel]

theorem mj (x : G) : Function.Injective (mS x) := by
  intro U V h
  have h' := congrArg (mS x) h
  simpa only [mK] using h'

theorem cr (x : G) (U : Finset G) :
    (mS x U).card = U.card := by
  exact CM.CI x U

theorem fk (P V S U : Finset G) (x : G)
    (Hv : Disjoint P V) (Hu : U ⊆ V) :
    Disjoint (pR P S x) (mS x U) := by
  apply Finset.disjoint_left.mpr
  intro t Hq Ht
  exact Finset.disjoint_left.mp Hv ((MP P S x t).mp Hq).2
    (Hu ((me x t U).mp Ht))

abbrev SW (G : Type u) := Σ _ : G, Finset G × Finset G

def sW (A T Z : Finset G) (c j : ℕ) : Finset (SW G) :=
  Z.sigma fun x =>
    (((pR A T x).powersetCard c).product (T.powersetCard j)).filter
      (fun qm => Disjoint qm.1 qm.2)

def Sr (w : SW G) : Finset G := w.2.1 ∪ w.2.2

def iS (w : SW G) : Finset G := mS w.1 w.2.2

theorem mW (A T Z : Finset G) (c j : ℕ)
    (w : SW G) :
    w ∈ sW A T Z c j ↔ w.1 ∈ Z /\
      (w.2.1 ⊆ pR A T w.1 /\ w.2.1.card = c) /\
      (w.2.2 ⊆ T /\ w.2.2.card = j) /\ Disjoint w.2.1 w.2.2 := by
  simp [sW, and_assoc]

theorem Su (A T Z : Finset G) (c j : ℕ)
    (w : SW G) (hw : w ∈ sW A T Z c j) :
    Sr w ⊆ T := by
  obtain ⟨_, hQ, hM, _⟩ := (mW A T Z c j w).mp hw
  exact Finset.union_subset (hQ.1.trans (pN A T w.1)) hM.1

theorem CR (A T Z : Finset G) (c j : ℕ)
    (w : SW G) (hw : w ∈ sW A T Z c j) :
    (Sr w).card = c + j := by
  obtain ⟨_, hQ, hM, hdi⟩ := (mW A T Z c j w).mp hw
  simp only [Sr, Finset.card_union_of_disjoint hdi, hQ.2, hM.2]

theorem cI (A T Z : Finset G) (c j : ℕ)
    (w : SW G) (hw : w ∈ sW A T Z c j) :
    (iS w).card = j := by
  rw [iS, cr]
  exact ((mW A T Z c j w).mp hw).2.2.1.2

private theorem cb {α : Type*} {β : α -> Type*} (s : Finset α)
    (f : (i : α) -> Finset (β i)) {b : ℕ} (h : ∀ i ∈ s, (f i).card <= b) :
    (s.sigma f).card <= s.card * b := by
  rw [card_sigma]
  exact s.sum_le_card_nsmul _ b h

private theorem CB {α β : Type*} [DecidableEq α]
    (T : Finset α) (j : ℕ) (f : Finset α -> Finset β) {b : ℕ}
    (h : ∀ M, M ⊆ T -> M.card = j -> (f M).card <= b) :
    ((T.powersetCard j).sigma f).card <= T.card^j * b := by
  refine (cb _ _ (fun M hM => h M (mem_powersetCard.mp hM).1
    (mem_powersetCard.mp hM).2)).trans (Nat.mul_le_mul_right _ ?_)
  simpa using Nat.choose_le_pow T.card j

private abbrev WL (I : Finset (G × Finset G)) (P V S Z : Finset G) (c j : ℕ) :=
  ∀ i ∈ I, i.1 ∈ Z /\ rC P S i.1 = c /\
    i.2 ⊆ V /\ mS i.1 i.2 ⊆ S /\ i.2.card = j

private abbrev Rc (A T Z : Finset G) (R : ℕ) :=
  ∀ x ∈ Z, rC A T x <= R

theorem WI (A T Z : Finset G) (c j R : ℕ)
    (hR : Rc A T Z R) :
    (sW A T Z c j).card <= Z.card * (R ^ c * T.card ^ j) := by
  apply cb
  intro x hx
  refine (Finset.card_filter_le ..).trans ?_
  rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  exact Nat.mul_le_mul
    ((Nat.choose_le_choose c (hR x hx)).trans (Nat.choose_le_pow R c)) (Nat.choose_le_pow T.card j)

def aW (P S : Finset G) (i : G × Finset G) : SW G :=
  ⟨i.1, pR P S i.1, mS i.1 i.2⟩

theorem ai (P S : Finset G) :
    Function.Injective (aW P S) := by
  rintro ⟨x, U⟩ ⟨y, V⟩ h
  have Hx : x = y := congrArg Sigma.fst h
  subst y
  have hM : mS x U = mS x V := by
    exact congrArg (fun w : SW G => w.2.2) h
  exact Prod.ext rfl (mj x hM)

theorem iW (P S : Finset G) (i : G × Finset G) :
    iS (aW P S i) = i.2 := by
  exact mK i.1 i.2

theorem AM {A T Z P V S : Finset G} {c j : ℕ}
    (hPA : P ⊆ A) (Ht : S ⊆ T) (Hv : Disjoint P V)
    (i : G × Finset G) (hx : i.1 ∈ Z)
    (hc : rC P S i.1 = c) (Hu : i.2 ⊆ V)
    (hMS : mS i.1 i.2 ⊆ S) (hj : i.2.card = j) :
    aW P S i ∈ sW A T Z c j := by
  apply (mW A T Z c j _).mpr
  refine ⟨hx, ⟨?_, hc⟩, ⟨hMS.trans Ht, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨htS, HT⟩ := (MP P S i.1 t).mp ht
    exact (MP A T i.1 t).mpr ⟨Ht htS, hPA HT⟩
  · change (mS i.1 i.2).card = j
    simpa only [cr] using hj
  · exact fk P V S i.2 i.1 Hv Hu

theorem Ac (P S : Finset G) (i : G × Finset G)
    (hMS : mS i.1 i.2 ⊆ S) :
    Sr (aW P S i) ⊆ S :=
  Finset.union_subset (pN P S i.1) hMS

end WG

section Mj

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

noncomputable def mM (A T Z : Finset G) (c j : ℕ)
    (θ K ρ : ℝ) (S : Finset G) : ℝ :=
  cS (sW A T Z c j) Sr
    (fun _ => K / θ ^ (c + j) * ρ ^ j) S

theorem mz (A T Z : Finset G) (c j : ℕ)
    {θ K ρ : ℝ} (Ht : 0 <= θ) (hK : 0 <= K) (Hr : 0 <= ρ) (S : Finset G) :
    0 <= mM A T Z c j θ K ρ S := by
  unfold mM cS
  apply sum_nonneg
  intro w _
  split_ifs
  · exact mul_nonneg (div_nonneg hK (pow_nonneg Ht _)) (pow_nonneg Hr _)
  · exact le_rfl

theorem BA (A T Z : Finset G) (c j : ℕ)
    {θ : ℝ} (Ht : θ ≠ 0) (K ρ : ℝ) :
    bm T θ (mM A T Z c j θ K ρ) =
      (sW A T Z c j).card * (K * ρ ^ j) := by
  change bm T θ (cS (sW A T Z c j)
    Sr (fun _ => K / θ ^ (c + j) * ρ ^ j)) = _
  rw [WC.bS T θ _ _ _
    (Su A T Z c j)]
  calc
    _ = ∑ _w ∈ sW A T Z c j, K * ρ ^ j := by
      apply sum_congr rfl
      intro w hw
      rw [CR A T Z c j w hw]
      field_simp
    _ = _ := by simp

theorem bj (A T Z : Finset G) (c j R : ℕ)
    (hR : Rc A T Z R)
    {θ K ρ : ℝ} (Ht : θ ≠ 0) (hK : 0 <= K) (Hr : 0 <= ρ) :
    bm T θ (mM A T Z c j θ K ρ) <=
      (Z.card : ℝ) * (R : ℝ) ^ c * K * ((T.card : ℝ) * ρ) ^ j := by
  rw [BA A T Z c j Ht K ρ]
  calc
    _ <= (Z.card * (R ^ c * T.card ^ j) : ℕ) * (K * ρ ^ j) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast WI A T Z c j R hR)
        (mul_nonneg hK (pow_nonneg Hr _))
    _ = _ := by push_cast; rw [mul_pow]; ring

theorem Ae (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (Ht : S ⊆ T) (Hv : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) -> ℝ)
    {θ K ρ : ℝ} (hθ : 0 <= θ) (hK : 0 <= K) (Hr : 0 <= ρ)
    (HB : WL I P V S Z c j)
    (Hw : ∀ i ∈ I, weight i <= K / θ ^ (c + j)) :
    (∑ i ∈ I, weight i * ρ ^ i.2.card) <= mM A T Z c j θ K ρ S := by
  classical
  unfold mM cS
  apply oF I (sW A T Z c j) _ _ (aW P S)
  · intro i hi
    obtain ⟨hx, hc, hV, hM, hj⟩ := HB i hi
    exact AM hPA Ht Hv i hx hc hV hM hj
  · exact (ai P S).injOn
  · intro i hi
    obtain ⟨_, _, _, hM, hj⟩ := HB i hi
    rw [if_pos (Ac P S i hM), hj]
    exact mul_le_mul_of_nonneg_right (Hw i hi) (pow_nonneg Hr _)
  · intro w _
    split_ifs
    · exact mul_nonneg (div_nonneg hK (pow_nonneg hθ _)) (pow_nonneg Hr _)
    · exact le_rfl

theorem aB (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (Ht : S ⊆ T) (Hv : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) -> ℝ)
    {θ K ρ : ℝ} (hθ : 0 <= θ) (hK : 0 <= K) (Hr : 0 <= ρ)
    (HB : WL I P V S Z c j)
    (Hw : ∀ i ∈ I, weight i <= K / θ ^ (c + j)) :
    bm V ρ (cS I Prod.snd weight) <=
      mM A T Z c j θ K ρ S := by
  rw [WC.bS V ρ I Prod.snd weight
    (fun i hi => (HB i hi).2.2.1)]
  exact Ae A T Z P V S c j hPA Ht Hv I weight
    hθ hK Hr HB Hw

end Mj

section OM

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

noncomputable def oW (Aa ρ : ℝ) (w v : SW G) : ℝ :=
  if Disjoint (iS w) (iS v) then 0 else
    Aa ^ 2 * ρ ^ (iS w ∪ iS v).card

theorem ON (Aa : ℝ) {ρ : ℝ} (Hr : 0 <= ρ)
    (w v : SW G) : 0 <= oW Aa ρ w v := by
  unfold oW
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (sq_nonneg _) (pow_nonneg Hr _)

noncomputable def oM (A T Z : Finset G) (c j : ℕ)
    (θ K ρ : ℝ) (S : Finset G) : ℝ :=
  cS ((sW A T Z c j).product (sW A T Z c j))
    (fun wv => Sr wv.1 ∪ Sr wv.2)
    (fun wv => oW (K / θ ^ (c + j)) ρ wv.1 wv.2) S

theorem Oa (A T Z : Finset G) (c j : ℕ)
    (θ K : ℝ) {ρ : ℝ} (Hr : 0 <= ρ) (S : Finset G) :
    0 <= oM A T Z c j θ K ρ S := by
  unfold oM cS
  apply sum_nonneg
  intro wv _
  split_ifs
  · exact ON _ Hr _ _
  · exact le_rfl

theorem Bo (A T Z : Finset G) (c j : ℕ)
    (θ K ρ : ℝ) :
    bm T θ (oM A T Z c j θ K ρ) =
      ∑ w ∈ sW A T Z c j, ∑ v ∈ sW A T Z c j,
        oW (K / θ ^ (c + j)) ρ w v *
          θ ^ (Sr w ∪ Sr v).card := by
  change bm T θ (cS _ _ _) = _
  rw [WC.bS]
  · exact sum_product _ _ _
  · intro wv Hw
    obtain ⟨hw, hv⟩ := mem_product.mp Hw
    exact Finset.union_subset (Su A T Z c j _ hw)
      (Su A T Z c j _ hv)

theorem aw (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (hST : S ⊆ T) (Hv : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) -> ℝ)
    {θ K ρ : ℝ} (hθ : 0 <= θ) (hK : 0 <= K) (Hr : 0 <= ρ)
    (HB : WL I P V S Z c j)
    (Hw : ∀ i ∈ I, 0 <= weight i /\ weight i <= K / θ ^ (c + j)) :
    WC.wO I Prod.snd weight ρ <=
      oM A T Z c j θ K ρ S := by
  classical
  have hhA : 0 <= K / θ ^ (c + j) := div_nonneg hK (pow_nonneg hθ _)
  have hlift (i : G × Finset G) (hi : i ∈ I) :
      aW P S i ∈ sW A T Z c j := by
    obtain ⟨hx, hc, hV, hM, hj⟩ := HB i hi
    exact AM hPA hST Hv i hx hc hV hM hj
  have Ht (i : G × Finset G) (hi : i ∈ I) :
      Sr (aW P S i) ⊆ S :=
    Ac P S i (HB i hi).2.2.2.1
  rw [WC.wS]
  change (∑ i ∈ I, ∑ i' ∈ I, if Disjoint i.2 i'.2 then 0 else
    weight i * weight i' * ρ ^ (i.2 ∪ i'.2).card) <= _
  rw [← sum_product I I (fun ii => if Disjoint ii.1.2 ii.2.2 then 0 else
    weight ii.1 * weight ii.2 * ρ ^ (ii.1.2 ∪ ii.2.2).card)]
  unfold oM cS
  apply oF (I.product I)
    ((sW A T Z c j).product (sW A T Z c j)) _ _
    (fun ii => (aW P S ii.1, aW P S ii.2))
  · intro ii hii
    obtain ⟨hi, hi'⟩ := mem_product.mp hii
    exact mem_product.mpr ⟨hlift ii.1 hi, hlift ii.2 hi'⟩
  · intro ii _ jj _ h
    exact Prod.ext
      (ai P S (congrArg Prod.fst h))
      (ai P S (congrArg Prod.snd h))
  · intro ii hii
    obtain ⟨hi, hi'⟩ := mem_product.mp hii
    rw [if_pos (Finset.union_subset (Ht ii.1 hi) (Ht ii.2 hi'))]
    simp only [oW, iW]
    by_cases hdi : Disjoint ii.1.2 ii.2.2
    · simp only [hdi, ite_true, le_refl]
    · simp only [hdi, ite_false]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg Hr _)
      simpa only [pow_two] using mul_le_mul (Hw ii.1 hi).2
        (Hw ii.2 hi').2 (Hw ii.2 hi').1 hhA
  · intro wv _
    split_ifs
    · exact ON _ Hr _ _
    · exact le_rfl

end OM

section Sg

variable {α : Type u} [DecidableEq α]

def iF (T F : Finset α) (j u : ℕ) : Finset (Finset α) :=
  (T.powersetCard j).filter (fun N => (N ∩ F).card = u)

theorem mi (T F N : Finset α) (j u : ℕ) :
    N ∈ iF T F j u ↔ N ⊆ T /\ N.card = j /\ (N ∩ F).card = u := by
  simp [iF, and_assoc]

theorem Cu (T F N : Finset α) (j u : ℕ)
    (hN : N ∈ iF T F j u) : (N \ F).card = j - u := by
  obtain ⟨_, hj, hu⟩ := (mi T F N j u).mp hN
  have hc := Finset.card_sdiff_add_card_inter N F
  omega

theorem Sj (F : Finset α) :
    Function.Injective (fun N : Finset α => (N ∩ F, N \ F)) := by
  intro N M h
  have h' := congrArg (fun q : Finset α × Finset α => q.2 ∪ q.1) h
  simpa only [Finset.sdiff_union_inter] using h'

theorem card_intersectionFamily_le (T F : Finset α) (j u : ℕ) :
    (iF T F j u).card <= 2 ^ F.card * T.card ^ (j - u) := by
  calc
    _ <= (F.powerset.product (T.powersetCard (j - u))).card := by
      apply card_le_card_of_injOn (fun N => (N ∩ F, N \ F))
      · intro N hN
        obtain ⟨Hn, _, _⟩ := (mi T F N j u).mp hN
        exact mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans Hn,
            Cu T F N j u hN⟩⟩
      · exact (Sj F).injOn
    _ = 2 ^ F.card * T.card.choose (j - u) := by simp
    _ <= _ := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

def mF (T E : Finset α) (n : ℕ) : Finset (Finset α) :=
  (T.powersetCard n).filter (fun N => (N ∩ E).Nonempty)

theorem Mz (T E : Finset α) : mF T E 0 = ∅ := by
  simp [mF]

theorem Cy (T E : Finset α) (n : ℕ) (hn : 0 < n) (Ht : E ⊆ T) :
    (mF T E n).card <= E.card * T.card ^ (n - 1) := by
  have Hv : mF T E n ⊆
      E.biUnion (fun t => (T.powersetCard n).filter (fun N => t ∈ N)) := by
    intro N hN
    obtain ⟨Hn, t, ht⟩ := mem_filter.mp hN
    obtain ⟨htN, HT⟩ := mem_inter.mp ht
    exact Finset.mem_biUnion.mpr ⟨t, HT, mem_filter.mpr ⟨Hn, htN⟩⟩
  calc
    _ <= (E.biUnion (fun t => (T.powersetCard n).filter (fun N => t ∈ N))).card :=
      card_le_card Hv
    _ <= ∑ t ∈ E, ((T.powersetCard n).filter (fun N => t ∈ N)).card :=
      Finset.card_biUnion_le
    _ <= ∑ _t ∈ E, T.card ^ (n - 1) := by
      apply sum_le_sum
      intro t ht
      have hc := Finset.card_filter_powersetCard_subset {t} T n
        (Finset.singleton_subset_iff.mpr (Ht ht)) (by simpa using Nat.succ_le_of_lt hn)
      have hc' : ((T.powersetCard n).filter (fun N => t ∈ N)).card =
          (T.card - 1).choose (n - 1) := by simpa using hc
      rw [hc']
      exact (Nat.choose_le_choose (n - 1) (Nat.sub_le _ _)).trans
        (Nat.choose_le_pow _ _)
    _ = _ := by simp

theorem CY (T E : Finset α) (n : ℕ) (Ht : E ⊆ T) :
    T.card * (mF T E n).card <= E.card * T.card ^ n := by
  cases n with
  | zero => simp [Mz]
  | succ n =>
    calc
      _ <= T.card * (E.card * T.card ^ n) := Nat.mul_le_mul_left _
        (by simpa using Cy T E (n + 1) (Nat.succ_pos n) Ht)
      _ = _ := by rw [pow_succ]; ring

def rD (T F E : Finset α) (j u : ℕ) : Finset (Finset α) :=
  (iF T F j u).filter (fun N => ((N \ F) ∩ E).Nonempty)

theorem card_residualMeetingFamily_le (T F E : Finset α) (j u : ℕ) :
    (rD T F E j u).card <=
      2 ^ F.card * (mF T E (j - u)).card := by
  calc
    _ <= (F.powerset.product (mF T E (j - u))).card := by
      apply card_le_card_of_injOn (fun N => (N ∩ F, N \ F))
      · intro N hN
        obtain ⟨hN, Ht⟩ := mem_filter.mp hN
        obtain ⟨Hn, _, _⟩ := (mi T F N j u).mp hN
        exact mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨Finset.sdiff_subset.trans Hn, Cu T F N j u hN⟩, Ht⟩⟩
      · exact (Sj F).injOn
    _ = _ := by simp

end Sg

section MI

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def sB (d : G) (M : Finset G) : Finset G := M.image (fun t => t - d)

theorem Cr (d : G) (M : Finset G) :
    (sB d M).card = M.card := by
  apply Finset.card_image_of_injective
  intro a b h
  exact sub_left_injective h

theorem sh (d t : G) (M : Finset G) :
    t ∈ sB d M ↔ t + d ∈ M := by
  constructor
  · intro ht
    obtain ⟨m, hm, rfl⟩ := mem_image.mp ht
    simpa using hm
  · intro ht
    exact mem_image.mpr ⟨t + d, ht, by abel⟩

def Mr (T : Finset G) (j u : ℕ) :
    Finset (Σ _M : Finset G, Σ _d : G, Finset G) :=
  (T.powersetCard j).sigma fun M =>
    (M - T).sigma fun d => iF T (sB d M) j u

theorem Ma (T : Finset G) (j u : ℕ) (Hj : u <= j) :
    (Mr T j u).card <=
      j * 2 ^ j * T.card ^ (2 * j - u + 1) := by
  unfold Mr
  refine (CB T j _ (b := j*T.card*(2^j*T.card^(j-u))) ?_).trans_eq ?_
  · intro M _ hM
    refine (cb _ _ (b := 2^j*T.card^(j-u)) (fun d _ => by
      simpa only [Cr, hM] using card_intersectionFamily_le T (sB d M) j u)).trans ?_
    apply Nat.mul_le_mul_right
    simpa only [hM] using (Finset.card_sub_le (s:=M) (t:=T))
  · rw [show 2*j-u+1 = j+(j-u)+1 by omega, pow_succ, pow_add]
    ring

def Lm (T M : Finset G) (j u : ℕ) :
    Finset (Σ _d : G, Finset G) :=
  (M - T).sigma fun d =>
    (iF T (sB d M) j u).filter (fun N => (M ∩ N).Nonempty)

theorem Lc (T M : Finset G) (j u : ℕ) :
    Lm T M j u ⊆
      ((M - M).sigma fun d => iF T (sB d M) j u) ∪
      ((M - T).sigma fun d => rD T (sB d M) M j u) := by
  intro dn Hn
  obtain ⟨hd, hN⟩ := mem_sigma.mp Hn
  obtain ⟨hN, hco⟩ := mem_filter.mp hN
  by_cases hMM : dn.1 ∈ M - M
  · exact Finset.mem_union_left _ (mem_sigma.mpr ⟨hMM, hN⟩)
  · apply Finset.mem_union_right
    apply mem_sigma.mpr
    refine ⟨hd, mem_filter.mpr ⟨hN, ?_⟩⟩
    obtain ⟨t, ht⟩ := hco
    obtain ⟨Ht, htN⟩ := mem_inter.mp ht
    have HT : t ∉ sB dn.1 M := by
      intro ht
      apply hMM
      exact mem_sub.mpr ⟨t + dn.1, (sh dn.1 t M).mp ht,
        t, Ht, by abel⟩
    exact ⟨t, mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨htN, HT⟩, Ht⟩⟩

theorem cK (T M : Finset G) (j u : ℕ)
    (Ht : M ⊆ T) (Hj : M.card = j) :
    (Lm T M j u).card <=
      2 * j ^ 2 * 2 ^ j * T.card ^ (j - u) := by
  let t := T.card^(j-u)
  let r := (mF T M (j-u)).card
  have hm (U : Finset G) : (M-U).card <= j*U.card := by
    simpa only [Hj] using (Finset.card_sub_le (s:=M) (t:=U))
  have first := cb (M-M) (fun d => iF T (sB d M) j u)
    (b:=2^j*t) (fun d _ => by simpa only [t,Cr,Hj] using
      card_intersectionFamily_le T (sB d M) j u)
  have second := cb (M-T) (fun d => rD T (sB d M) M j u)
    (b:=2^j*r) (fun d _ => by simpa only [r,Cr,Hj] using
      card_residualMeetingFamily_le T (sB d M) M j u)
  have Hn : T.card*r <= j*t := by
    simpa only [r,t,Hj] using CY T M (j-u) Ht
  refine ((card_le_card (Lc T M j u)).trans
    (card_union_le _ _)).trans ?_
  calc
    _ <= (j*j)*(2^j*t) + (j*T.card)*(2^j*r) := Nat.add_le_add
      (first.trans (Nat.mul_le_mul_right _ (by simpa only [Hj] using hm M)))
      (second.trans (Nat.mul_le_mul_right _ (hm T)))
    _ = (j*j)*(2^j*t) + (j*2^j)*(T.card*r) := by ring
    _ <= _ + (j*2^j)*(j*t) := Nat.add_le_add_left (Nat.mul_le_mul_left _ Hn) _
    _ = _ := by dsimp [t]; ring

def cL (T : Finset G) (j u : ℕ) :
    Finset (Σ _M : Finset G, Σ _d : G, Finset G) :=
  (T.powersetCard j).sigma fun M => Lm T M j u

theorem ck (T : Finset G) (j u : ℕ) (Hj : u <= j) :
    (cL T j u).card <=
      2 * j ^ 2 * 2 ^ j * T.card ^ (2 * j - u) := by
  unfold cL
  refine (CB T j _ (fun M => cK T M j u)).trans_eq ?_
  rw [show 2*j-u = j+(j-u) by omega, pow_add]
  ring

def sa (T : Finset G) (j u : ℕ) :
    Finset (Σ _M : Finset G, Finset G) :=
  (T.powersetCard j).sigma fun M => iF T M j u

theorem Ck {G : Type*} [AddCommGroup G] [DecidableEq G] (T : Finset G) (j u : ℕ) (Hj : u <= j) :
    (sa T j u).card <=
      2 ^ j * T.card ^ (2 * j - u) := by
  unfold sa
  refine (CB T j _ (b:=2^j*T.card^(j-u)) ?_).trans_eq ?_
  · intro M _ hM
    simpa only [hM] using card_intersectionFamily_le T M j u
  · rw [show 2*j-u = j+(j-u) by omega, pow_add]
    ring

theorem mSi (x y : G) (M N : Finset G) :
    mS y (mS x M ∩ mS y N) = N ∩ sB (x - y) M := by
  ext t
  have Hx : x - (y - t) = t + (x - y) := by abel
  have Hy : y - (y - t) = t := by abel
  simp only [me, mem_inter, Hx, Hy, sh, and_comm]

theorem ph (x y : G) (M N : Finset G) :
    (mS x M ∩ mS y N).card = (N ∩ sB (x - y) M).card := by
  rw [← cr y (mS x M ∩ mS y N), mSi]

theorem Di (T M N : Finset G) (d : G)
    (Hn : N ⊆ T) (HN : (N ∩ sB d M).Nonempty) : d ∈ M - T := by
  obtain ⟨t, ht⟩ := HN
  obtain ⟨HT, Ht⟩ := mem_inter.mp ht
  exact mem_sub.mpr ⟨t + d, (sh d t M).mp Ht,
    t, Hn HT, by abel⟩

end MI

section fG

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def Pt (Z : Finset G) (d : G) : Finset G :=
  Z.filter (fun x => x - d ∈ Z)

def fc (A T : Finset G) (c : ℕ) (d x : G) : Finset (Finset G × Finset G) :=
  ((pR A T x).powersetCard c).product ((pR A T (x - d)).powersetCard c)

def fP (A T Z : Finset G) (c : ℕ) (d : G) : Finset (SW G) :=
  (Pt Z d).sigma (fc A T c d)

theorem cfR (A T : Finset G) (c R : ℕ) (d x : G)
    (hx : rC A T x <= R) (hy : rC A T (x - d) <= R) :
    (fc A T c d x).card <= R ^ (2 * c) := by
  calc
    (fc A T c d x).card = (rC A T x).choose c *
        (rC A T (x - d)).choose c := by simp [fc, pR, rC]
    _ <= R ^ c * R ^ c := Nat.mul_le_mul
      ((Nat.choose_le_choose c hx).trans (Nat.choose_le_pow R c))
      ((Nat.choose_le_choose c hy).trans (Nat.choose_le_pow R c))
    _ = R ^ (2 * c) := by rw [← pow_add, two_mul]

theorem CL (A T Z : Finset G) (c R : ℕ) (d : G)
    (hR : Rc A T Z R)
    (I : Finset (SW G)) (hI : I ⊆ fP A T Z c d)
    (X : Finset G) (hX : X ⊆ Pt Z d) (IX : ∀ w ∈ I, w.1 ∈ X) :
    I.card <= X.card * R ^ (2 * c) := by
  refine (card_le_card (t:=X.sigma (fc A T c d)) (fun w hw =>
    mem_sigma.mpr ⟨IX w hw, (mem_sigma.mp (hI hw)).2⟩)).trans ?_
  apply cb
  intro x hx
  obtain ⟨Hx, Hy⟩ := mem_filter.mp (hX hx)
  exact cfR A T c R d x (hR _ Hx) (hR _ Hy)

theorem fO (A T Z : Finset G) (c R : ℕ) (d : G)
    (hR : Rc A T Z R) :
    (fP A T Z c d).card <= Z.card * R ^ (2 * c) := by
  calc
    _ <= (Pt Z d).card * R ^ (2 * c) :=
      CL A T Z c R d hR _ (Finset.Subset.refl _)
        _ (Finset.Subset.refl _) (fun w hw => (mem_sigma.mp hw).1)
    _ <= _ := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

theorem sCP (A T Z : Finset G) (d : G) :
    (∑ x ∈ Z, (pR A T x ∩ pR A T (x - d)).card) <=
      T.card * (A.filter (fun a => a - d ∈ A)).card := by
  calc
    _ = (Z.sigma fun x => pR A T x ∩ pR A T (x - d)).card :=
      (card_sigma _ _).symm
    _ <= (T.product (A.filter (fun a => a - d ∈ A))).card := by
      apply card_le_card_of_injOn (fun xt => (xt.2, xt.1 - xt.2))
      · intro xt HX
        obtain ⟨_, ht⟩ := mem_sigma.mp HX
        obtain ⟨HT, Hy⟩ := mem_inter.mp ht
        obtain ⟨Ht, Hx⟩ := (MP A T xt.1 xt.2).mp HT
        have hyA := ((MP A T (xt.1 - d) xt.2).mp Hy).2
        have heq : xt.1 - xt.2 - d = (xt.1 - d) - xt.2 := by abel
        exact mem_product.mpr ⟨Ht, mem_filter.mpr ⟨Hx, heq ▸ hyA⟩⟩
      · rintro ⟨x, t⟩ _ ⟨y, s⟩ _ h
        have hts : t = s := congrArg Prod.fst h
        have HY : x - t = y - s := congrArg Prod.snd h
        subst s
        have hXY : x = y := sub_left_injective HY
        subst y
        rfl
    _ = _ := Finset.card_product _ _

theorem Scp (A T Z : Finset G) (J : ℕ)
    (hco : CM.NB A J)
    (d : G) (hd : d ≠ 0) :
    (∑ x ∈ Z, (pR A T x ∩ pR A T (x - d)).card) <= T.card * J := by
  apply (sCP A T Z d).trans
  apply Nat.mul_le_mul_left
  simpa only [sub_eq_add_neg] using hco (-d) (neg_ne_zero.mpr hd)

def fD (A T Z : Finset G) (c : ℕ) (d : G) : Finset (SW G) :=
  (fP A T Z c d).filter (fun w => (w.2.1 ∩ w.2.2).Nonempty)

theorem cfC (A T Z : Finset G) (c R J : ℕ)
    (hR : Rc A T Z R)
    (hco : CM.NB A J)
    (d : G) (hd : d ≠ 0) :
    (fD A T Z c d).card <= T.card * J * R ^ (2 * c) := by
  let X := (Pt Z d).filter fun x => (pR A T x ∩ pR A T (x-d)).Nonempty
  have count : X.card <= T.card * J := by
    refine le_trans ?_ (Scp A T (Pt Z d) J hco d hd)
    rw [show X.card = ∑ x ∈ Pt Z d,
      if (pR A T x ∩ pR A T (x-d)).Nonempty then 1 else 0 by
        simp [X]]
    apply sum_le_sum
    intro x _
    split_ifs with h
    · exact card_pos.mpr h
    · exact Nat.zero_le _
  refine (CL A T Z c R d hR _ (filter_subset ..)
    X (filter_subset ..) ?_).trans (Nat.mul_le_mul_right _ count)
  intro w hw
  obtain ⟨hw,t,ht⟩ := mem_filter.mp hw
  obtain ⟨hx,Hr⟩ := mem_sigma.mp hw
  obtain ⟨h₁,h₂⟩ := mem_product.mp Hr
  obtain ⟨Ht,HT⟩ := mem_inter.mp ht
  exact mem_filter.mpr ⟨hx,t,mem_inter.mpr
    ⟨(mem_powersetCard.mp h₁).1 Ht,(mem_powersetCard.mp h₂).1 HT⟩⟩

theorem cts (A T X M : Finset G) (d : G) :
    (X.filter (fun x => (pR A T (x - d) ∩ M).Nonempty)).card <= A.card * M.card := by
  calc
    _ <= (A + M).card := by
      apply card_le_card_of_injOn (fun x => x - d)
      · intro x hx
        obtain ⟨_, t, ht⟩ := mem_filter.mp hx
        obtain ⟨Hr, HT⟩ := mem_inter.mp ht
        have Ht := ((MP A T (x - d) t).mp Hr).2
        exact Finset.mem_add.mpr ⟨(x - d) - t, Ht, t, HT, by abel⟩
      · intro x _ y _ h
        exact sub_left_injective h
    _ <= _ := Finset.card_add_le

def Cf (A T Z M N : Finset G) (c : ℕ) (d : G) :
    Finset (SW G) :=
  (fP A T Z c d).filter
    (fun w => (w.2.1 ∩ N).Nonempty \/ (w.2.2 ∩ M).Nonempty)

theorem FO (A T Z M N : Finset G) (c R : ℕ)
    (hR : Rc A T Z R) (d : G) :
    (Cf A T Z M N c d).card <=
      (M.card + N.card) * A.card * R ^ (2 * c) := by
  let I := fP A T Z c d
  have count (Q : SW G -> Finset G) (U : Finset G) (e : G)
      (hs : ∀ w ∈ I, Q w ⊆ pR A T (w.1-e)) :
      (I.filter fun w => (Q w ∩ U).Nonempty).card <= A.card*U.card*R^(2*c) := by
    let X := (Pt Z d).filter fun x => (pR A T (x-e) ∩ U).Nonempty
    refine (CL A T Z c R d hR _ (filter_subset ..)
      X (filter_subset ..) ?_).trans (Nat.mul_le_mul_right _
        (cts A T (Pt Z d) U e))
    intro w hw
    obtain ⟨hi,t,ht⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨(mem_sigma.mp hi).1,t,mem_inter.mpr
      ⟨hs w hi (mem_inter.mp ht).1,(mem_inter.mp ht).2⟩⟩
  unfold Cf
  rw [Finset.filter_or]
  refine ((card_union_le _ _).trans (Nat.add_le_add
    (count (fun w => w.2.1) N 0 ?_) (count (fun w => w.2.2) M d ?_))).trans_eq (by ring)
  · intro w hw
    simpa only [sub_zero] using (mem_powersetCard.mp
      (mem_product.mp (mem_sigma.mp hw).2).1).1
  · intro w hw
    exact (mem_powersetCard.mp (mem_product.mp (mem_sigma.mp hw).2).2).1

end fG

section Pu

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

abbrev Mc (G : Type u) := Σ _M : Finset G, Σ _d : G, Finset G

def pE (wv : SW G × SW G) :
    Σ _mc : Mc G, SW G :=
  ⟨⟨wv.1.2.2, wv.1.1 - wv.2.1, wv.2.2.2⟩, ⟨wv.1.1, wv.1.2.1, wv.2.2.1⟩⟩

def pd (e : Σ _mc : Mc G, SW G) :
    SW G × SW G :=
  (⟨e.2.1, e.2.2.1, e.1.1⟩, ⟨e.2.1 - e.1.2.1, e.2.2.2, e.1.2.2⟩)

theorem pDe {G : Type*} [AddCommGroup G] [DecidableEq G] (wv : SW G × SW G) :
    pd (pE wv) = wv := by
  rcases wv with ⟨⟨x, Q, M⟩, ⟨y, Q', N⟩⟩
  have Hx : x - (x - y) = y := by abel
  simp only [pd, pE, Hx]

theorem Pe {G : Type*} [AddCommGroup G] [DecidableEq G] : Function.Injective (pE (G := G)) :=
  (show Function.LeftInverse pd pE from pDe).injective

def oP (A T Z : Finset G) (c j u : ℕ) :
    Finset (SW G × SW G) :=
  ((sW A T Z c j).product (sW A T Z c j)).filter
    (fun wv => (iS wv.1 ∩ iS wv.2).card = u)

theorem pa (A T Z : Finset G) (c j u : ℕ) (hu : 0 < u)
    (wv : SW G × SW G) (Hw : wv ∈ oP A T Z c j u) :
    pE wv ∈ (Mr T j u).sigma
      (fun mc => fP A T Z c mc.2.1) := by
  rcases wv with ⟨⟨x, Q, M⟩, ⟨y, Q', N⟩⟩
  obtain ⟨Hw, HN⟩ := mem_filter.mp Hw
  obtain ⟨hw, hv⟩ := mem_product.mp Hw
  obtain ⟨hx, hQ, hM, _⟩ := (mW A T Z c j _).mp hw
  obtain ⟨hy, Hq, hN, _⟩ := (mW A T Z c j _).mp hv
  have Hn : (N ∩ sB (x - y) M).card = u := by
    rw [← ph x y M N]
    exact HN
  have hd : x - y ∈ M - T := Di T M N (x - y) hN.1
    (card_pos.mp (Hn ▸ hu))
  have Hx : x - (x - y) = y := by abel
  apply mem_sigma.mpr
  constructor
  · exact mem_sigma.mpr ⟨mem_powersetCard.mpr hM,
      mem_sigma.mpr ⟨hd, (mi T (sB (x - y) M) N j u).mpr
        ⟨hN.1, hN.2, Hn⟩⟩⟩
  · change (⟨x, Q, Q'⟩ : SW G) ∈ fP A T Z c (x - y)
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨hx, ?_⟩, mem_product.mpr
      ⟨mem_powersetCard.mpr hQ, ?_⟩⟩
    · simpa only [Hx] using hy
    · apply mem_powersetCard.mpr
      simpa only [Hx] using Hq

theorem cpF {G : Type*} [AddCommGroup G] [DecidableEq G] (I : Finset (SW G × SW G))
    (MC : Finset (Mc G)) (F : Mc G -> Finset (SW G))
    (B : ℕ) (hma : ∀ wv ∈ I, pE wv ∈ MC.sigma F)
    (hF : ∀ mc ∈ MC, (F mc).card <= B) : I.card <= MC.card * B := by
  exact (card_le_card_of_injOn pE hma Pe.injOn).trans
    (cb MC F hF)

theorem CV (A T Z : Finset G) (c j u R : ℕ) (hu : 0 < u) (Hj : u <= j)
    (hR : Rc A T Z R) :
    (oP A T Z c j u).card <=
      (j * 2 ^ j * T.card ^ (2 * j - u + 1)) * (Z.card * R ^ (2 * c)) := by
  apply (cpF (oP A T Z c j u) (Mr T j u)
    (fun mc => fP A T Z c mc.2.1) (Z.card * R ^ (2 * c))
    (pa A T Z c j u hu)
    (fun mc _ => fO A T Z c R mc.2.1 hR)).trans
  exact Nat.mul_le_mul_right _ (Ma T j u Hj)

theorem mg (T : Finset G) (j u : ℕ)
    (mc : Mc G) :
    mc ∈ cL T j u ↔
      mc ∈ Mr T j u /\ (mc.1 ∩ mc.2.2).Nonempty := by
  simp only [cL, Lm, Mr,
    mem_sigma, mem_filter, and_assoc]

theorem SZ (M : Finset G) : sB 0 M = M := by
  simp [sB]

theorem zE (T : Finset G) (j u : ℕ) (Hj : u <= j) :
    ((Mr T j u).filter (fun mc => mc.2.1 = 0)).card <=
      2 ^ j * T.card ^ (2 * j - u) := by
  apply le_trans ?_ (Ck T j u Hj)
  apply card_le_card_of_injOn
    (fun mc : Mc G => (⟨mc.1, mc.2.2⟩ : Σ _M : Finset G, Finset G))
  · intro mc hmc
    obtain ⟨hmc, hd⟩ := mem_filter.mp hmc
    obtain ⟨hM, Hn⟩ := mem_sigma.mp hmc
    obtain ⟨_, hN⟩ := mem_sigma.mp Hn
    apply mem_sigma.mpr
    exact ⟨hM, by simpa only [hd, SZ] using hN⟩
  · rintro ⟨M, d, N⟩ hmc ⟨M', d', N'⟩ hMC h
    have hd : d = 0 := (mem_filter.mp hmc).2
    have hd' : d' = 0 := (mem_filter.mp hMC).2
    have hM : M = M' := congrArg Sigma.fst h
    have hN : N = N' := congrArg (fun q : Σ _M : Finset G, Finset G => q.2) h
    subst d
    subst d'
    subst M'
    subst N'
    rfl

end Pu

section EO

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def oR (z m c j u R : ℕ) : ℕ :=
  (j * 2 ^ j * m ^ (2 * j - u + 1)) * (z * R ^ (2 * c))

def Cp (a z m c j u R J : ℕ) : ℕ :=
  (2 ^ j * m ^ (2 * j - u)) * (z * R ^ (2 * c)) +
  (j * 2 ^ j * m ^ (2 * j - u + 1)) * (m * J * R ^ (2 * c)) +
  (j * 2 ^ j * m ^ (2 * j - u + 1)) * ((2 * j) * a * R ^ (2 * c)) +
  (2 * j ^ 2 * 2 ^ j * m ^ (2 * j - u)) * (z * R ^ (2 * c))

def Ov (A T Z : Finset G) (c j u : ℕ) :
    Finset (SW G × SW G) :=
  (oP A T Z c j u).filter
    (fun wv => ¬ Disjoint (Sr wv.1) (Sr wv.2))

theorem cSC (A T Z : Finset G) (c j u R J : ℕ)
    (hu : 0 < u) (Hj : u <= j) (hR : Rc A T Z R)
    (hco : CM.NB A J) :
    (Ov A T Z c j u).card <=
      Cp A.card Z.card T.card c j u R J := by
  classical
  let C := Mr T j u
  let F (m : Mc G) := fP A T Z c m.2.1
  let zero := C.filter fun m => m.2.1 = 0
  let fOR (m : Mc G) := if m.2.1 = 0 then ∅ else fD A T Z c m.2.1
  let cross (m : Mc G) := Cf A T Z m.1 m.2.2 c m.2.1
  let markers := cL T j u
  let cOD := zero.sigma F ∪ C.sigma fOR ∪ C.sigma cross ∪ markers.sigma F
  have lift (p : SW G × SW G) (hp : p ∈ Ov A T Z c j u) :
      pE p ∈ cOD := by
    obtain ⟨hp,hCO⟩ := mem_filter.mp hp
    obtain ⟨hm,hf⟩ := mem_sigma.mp (pa A T Z c j u hu p hp)
    let m := (pE p).1
    let f := (pE p).2
    change m ∈ C at hm
    change f ∈ F m at hf
    change (⟨m,f⟩ : Σ _ : Mc G, SW G) ∈ cOD
    simp only [cOD, mem_union, mem_sigma]
    by_cases hz : m.2.1 = 0
    · exact Or.inl (Or.inl (Or.inl ⟨mem_filter.mpr ⟨hm,hz⟩,hf⟩))
    obtain ⟨s,hs,ht⟩ := Finset.not_disjoint_iff.mp hCO
    rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp ht with ht | ht
    · refine Or.inl (Or.inl (Or.inr ⟨hm,?_⟩))
      dsimp only [fOR]
      rw [if_neg hz]
      exact mem_filter.mpr ⟨hf,s,mem_inter.mpr ⟨hs,ht⟩⟩
    · exact Or.inl (Or.inr ⟨hm,mem_filter.mpr ⟨hf,Or.inl ⟨s,mem_inter.mpr ⟨hs,ht⟩⟩⟩⟩)
    · exact Or.inl (Or.inr ⟨hm,mem_filter.mpr ⟨hf,Or.inr ⟨s,mem_inter.mpr ⟨ht,hs⟩⟩⟩⟩)
    · exact Or.inr ⟨(mg ..).mpr ⟨hm,s,mem_inter.mpr ⟨hs,ht⟩⟩,hf⟩
  have fIB (C' : Finset (Mc G)) (F' : Mc G -> Finset (SW G))
      {a b : ℕ} (ha : C'.card <= a) (hb : ∀ m ∈ C', (F' m).card <= b) :
      (C'.sigma F').card <= a*b := (cb _ _ hb).trans (Nat.mul_le_mul_right _ ha)
  have hF (m : Mc G) : (F m).card <= Z.card*R^(2*c) :=
    fO A T Z c R m.2.1 hR
  have hC := Ma T j u Hj
  have hz := fIB zero F (zE T j u Hj) (fun m _ => hF m)
  have hm := fIB markers F (ck T j u Hj) (fun m _ => hF m)
  have hf := fIB C fOR hC (b:=T.card*J*R^(2*c)) <| by
    intro m _
    dsimp only [fOR]
    split_ifs with h
    · simp
    · exact cfC A T Z c R J hR hco _ h
  have hx := fIB C cross hC (b:=(2*j)*A.card*R^(2*c)) <| by
    intro m h
    obtain ⟨hM,Hn⟩ := mem_sigma.mp h
    obtain ⟨_,hN⟩ := mem_sigma.mp Hn
    simpa only [cross,(mem_powersetCard.mp hM).2,((mi ..).mp hN).2.1,← two_mul]
      using FO A T Z m.1 m.2.2 c R hR m.2.1
  refine (card_le_card_of_injOn pE lift Pe.injOn).trans ?_
  unfold cOD Cp
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hz hf)) hx)) hm)

theorem cU (A T Z : Finset G) (c j u : ℕ)
    (wv : SW G × SW G) (Hw : wv ∈ oP A T Z c j u) :
    (iS wv.1 ∪ iS wv.2).card = 2 * j - u := by
  obtain ⟨Hw, Hn⟩ := mem_filter.mp Hw
  obtain ⟨hw, hv⟩ := mem_product.mp Hw
  have HW := cI A T Z c j wv.1 hw
  have Hv := cI A T Z c j wv.2 hv
  have hc := Finset.card_union_add_card_inter (iS wv.1) (iS wv.2)
  omega

theorem bY (A T Z : Finset G) (c j : ℕ)
    (f : (SW G × SW G) -> ℝ) :
    (∑ wv ∈ (sW A T Z c j).product (sW A T Z c j),
      if Disjoint (iS wv.1) (iS wv.2) then 0 else f wv) =
      ∑ u ∈ Finset.Icc 1 j, ∑ wv ∈ oP A T Z c j u, f wv := by
  classical
  unfold oP
  rw [Finset.sum_fiberwise_eq_sum_filter, sum_filter]
  apply sum_congr rfl
  intro wv Hw
  obtain ⟨hw, _⟩ := mem_product.mp Hw
  have hle : (iS wv.1 ∩ iS wv.2).card <= j := by
    calc
      _ <= (iS wv.1).card := card_le_card Finset.inter_subset_left
      _ = j := cI A T Z c j _ hw
  by_cases hdi : Disjoint (iS wv.1) (iS wv.2)
  · have hzero := Finset.disjoint_iff_inter_eq_empty.mp hdi
    simp [hdi, hzero]
  · obtain ⟨t, ht, Ht⟩ := Finset.not_disjoint_iff.mp hdi
    have hpo := card_pos.mpr ⟨t, mem_inter.mpr ⟨ht, Ht⟩⟩
    have hme : (iS wv.1 ∩ iS wv.2).card ∈ Finset.Icc 1 j :=
      mem_Icc.mpr ⟨hpo, hle⟩
    simp only [hdi, hme, ite_false, ite_true]

noncomputable def pT (θ K ρ : ℝ) (c j : ℕ)
    (wv : SW G × SW G) : ℝ :=
  ((K / θ ^ (c + j)) ^ 2 * ρ ^ (iS wv.1 ∪ iS wv.2).card) *
    θ ^ (Sr wv.1 ∪ Sr wv.2).card

theorem BO (A T Z : Finset G) (c j : ℕ)
    (θ K ρ : ℝ) :
    bm T θ (oM A T Z c j θ K ρ) =
      ∑ u ∈ Finset.Icc 1 j, ∑ wv ∈ oP A T Z c j u, pT θ K ρ c j wv := by
  rw [← bY, Bo,
    Finset.product_eq_sprod, sum_product]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro v _
  by_cases hdi : Disjoint (iS w) (iS v) <;>
    simp [oW, pT, hdi]

theorem PU (A T Z : Finset G) (c j u : ℕ)
    {θ ρ : ℝ} (Ht : 0 <= θ) (hT1 : θ <= 1) (Hr : 0 <= ρ) (K : ℝ)
    (wv : SW G × SW G) (Hw : wv ∈ oP A T Z c j u) :
    pT θ K ρ c j wv <= (K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u) := by
  unfold pT
  rw [cU A T Z c j u wv Hw]
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (pow_nonneg Hr _))
    (pow_le_one₀ Ht hT1)

theorem pj (A T Z : Finset G) (c j u : ℕ)
    {θ : ℝ} (Ht : θ ≠ 0) (K ρ : ℝ)
    (wv : SW G × SW G) (Hw : wv ∈ oP A T Z c j u)
    (hdi : Disjoint (Sr wv.1) (Sr wv.2)) :
    pT θ K ρ c j wv = K ^ 2 * ρ ^ (2 * j - u) := by
  obtain ⟨hw, hv⟩ := mem_product.mp (mem_filter.mp Hw).1
  unfold pT
  rw [cU A T Z c j u wv Hw, Finset.card_union_of_disjoint hdi,
    CR A T Z c j wv.1 hw, CR A T Z c j wv.2 hv, pow_add]
  field_simp
  simp only [pow_add, pow_two]
  ring

private theorem slc {ι : Type v} (I : Finset ι)
    (P : ι -> Prop) [DecidablePred P] (f : ι -> ℝ) (a b : ℝ) (ha : 0 <= a)
    (Hn : ∀ i ∈ I, ¬ P i -> f i <= a) (HB : ∀ i ∈ I, P i -> f i <= b) :
    (∑ i ∈ I, f i) <= (I.card : ℝ) * a + ((I.filter P).card : ℝ) * b := by
  calc
    _ <= ∑ i ∈ I, (a + (if P i then b else 0)) := by
      apply sum_le_sum
      intro i hi
      by_cases hP : P i
      · rw [if_pos hP]
        exact (HB i hi hP).trans (le_add_of_nonneg_left ha)
      · rw [if_neg hP, add_zero]
        exact Hn i hi hP
    _ = _ := by rw [Finset.sum_add_distrib, ← sum_filter]; simp

theorem spS (A T Z : Finset G) (c j u R J : ℕ)
    (hu : 0 < u) (Hj : u <= j) (hR : Rc A T Z R)
    (hco : CM.NB A J)
    {θ ρ : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (Hr : 0 <= ρ) (K : ℝ) :
    (∑ wv ∈ oP A T Z c j u, pT θ K ρ c j wv) <=
      ((oR Z.card T.card c j u R : ℝ) * K ^ 2 +
        (Cp A.card Z.card T.card c j u R J : ℝ) *
          (K / θ ^ (c + j)) ^ 2) * ρ ^ (2 * j - u) := by
  classical
  have Hn : 0 <= K ^ 2 * ρ ^ (2 * j - u) := mul_nonneg (sq_nonneg _) (pow_nonneg Hr _)
  have HB : 0 <= (K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u) :=
    mul_nonneg (sq_nonneg _) (pow_nonneg Hr _)
  have hsum := slc (oP A T Z c j u)
    (fun wv => ¬ Disjoint (Sr wv.1) (Sr wv.2))
    (pT θ K ρ c j) (K ^ 2 * ρ ^ (2 * j - u))
    ((K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u)) Hn
    (fun wv Hw hdi => (pj A T Z c j u Ht.ne' K ρ wv Hw
      (not_not.mp hdi)).le)
    (fun wv Hw _ => PU A T Z c j u Ht.le hT1 Hr K wv Hw)
  calc
    _ <= (oP A T Z c j u).card * (K ^ 2 * ρ ^ (2 * j - u)) +
        (Ov A T Z c j u).card *
          ((K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u)) := hsum
    _ <= (oR Z.card T.card c j u R : ℝ) * (K ^ 2 * ρ ^ (2 * j - u)) +
        (Cp A.card Z.card T.card c j u R J : ℝ) *
          ((K / θ ^ (c + j)) ^ 2 * ρ ^ (2 * j - u)) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ Hn
        exact_mod_cast CV A T Z c j u R hu Hj hR
      · apply mul_le_mul_of_nonneg_right _ HB
        exact_mod_cast cSC A T Z c j u R J hu Hj hR hco
    _ = _ := by ring

theorem oV (A T Z : Finset G) (c j R J : ℕ)
    (hR : Rc A T Z R)
    (hco : CM.NB A J)
    {θ ρ : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (Hr : 0 <= ρ) (K : ℝ) :
    bm T θ (oM A T Z c j θ K ρ) <=
      ∑ u ∈ Finset.Icc 1 j,
        ((oR Z.card T.card c j u R : ℝ) * K ^ 2 +
          (Cp A.card Z.card T.card c j u R J : ℝ) *
            (K / θ ^ (c + j)) ^ 2) * ρ ^ (2 * j - u) := by
  rw [BO]
  apply sum_le_sum
  intro u hu
  exact spS A T Z c j u R J (mem_Icc.mp hu).1
    (mem_Icc.mp hu).2 hR hco Ht hT1 Hr K

noncomputable def Ob (a z m c j R J : ℕ) (θ K ρ : ℝ) : ℝ :=
  K ^ 2 * (R : ℝ) ^ (2 * c) * (2 : ℝ) ^ j *
    (∑ u ∈ Finset.Icc 1 j, ((m : ℝ) * ρ) ^ (2 * j - u)) *
    ((j : ℝ) * z * m + (θ ^ (c + j))⁻¹ ^ 2 *
      ((j : ℝ) * (m : ℝ) ^ 2 * J + 2 * (j : ℝ) ^ 2 * a * m +
        (2 * (j : ℝ) ^ 2 + 1) * z))

theorem OA (a z m c j u R J : ℕ) (θ K ρ : ℝ) :
    ((oR z m c j u R : ℝ) * K ^ 2 +
      (Cp a z m c j u R J : ℝ) * (K / θ ^ (c + j)) ^ 2) *
        ρ ^ (2 * j - u) =
      K ^ 2 * (R : ℝ) ^ (2 * c) * (2 : ℝ) ^ j * ((m : ℝ) * ρ) ^ (2 * j - u) *
        ((j : ℝ) * z * m + (θ ^ (c + j))⁻¹ ^ 2 *
          ((j : ℝ) * (m : ℝ) ^ 2 * J + 2 * (j : ℝ) ^ 2 * a * m +
            (2 * (j : ℝ) ^ 2 + 1) * z)) := by
  simp only [oR, Cp, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_pow, div_eq_mul_inv]
  ring

theorem ov (A T Z : Finset G) (c j R J : ℕ)
    (hR : Rc A T Z R)
    (hco : CM.NB A J)
    {θ ρ : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (Hr : 0 <= ρ) (K : ℝ) :
    bm T θ (oM A T Z c j θ K ρ) <=
      Ob A.card Z.card T.card c j R J θ K ρ := by
  apply (oV A T Z c j R J hR hco Ht hT1 Hr K).trans_eq
  simp_rw [OA]
  unfold Ob
  rw [Finset.mul_sum, Finset.sum_mul]

end EO

section DM

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

theorem MJ (A T Z : Finset G) (c j : ℕ)
    {θ K ρ ρ' : ℝ} (Ht : 0 <= θ) (hK : 0 <= K) (Hr : 0 <= ρ) (hhR : ρ <= ρ')
    (S : Finset G) :
    mM A T Z c j θ K ρ S <= mM A T Z c j θ K ρ' S := by
  unfold mM cS
  apply sum_le_sum
  intro w _
  split_ifs
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Hr hhR j)
      (div_nonneg hK (pow_nonneg Ht _))
  · exact le_rfl

theorem oD (A T Z : Finset G) (c j : ℕ)
    (θ K : ℝ) {ρ ρ' : ℝ} (Hr : 0 <= ρ) (hhR : ρ <= ρ') (S : Finset G) :
    oM A T Z c j θ K ρ S <= oM A T Z c j θ K ρ' S := by
  unfold oM cS
  apply sum_le_sum
  intro wv _
  split_ifs
  · dsimp only [oW]
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Hr hhR _) (sq_nonneg _)
  · exact le_rfl

theorem aG (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (Ht : S ⊆ T) (Hv : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) -> ℝ)
    {θ K ρ Rx D : ℝ} (hθ : 0 <= θ) (hK : 0 <= K) (Hr : 0 <= ρ) (Hx : ρ <= Rx)
    (HB : WL I P V S Z c j)
    (Hw : ∀ i ∈ I, 0 <= weight i /\ weight i <= K / θ ^ (c + j))
    (HR : oM A T Z c j θ K Rx S <= D) :
    WC.wO I Prod.snd weight ρ <= D :=
  (aw A T Z P V S c j hPA Ht Hv I weight
    hθ hK Hr HB Hw).trans
      ((oD A T Z c j θ K Hr Hx S).trans HR)

theorem ag (A T Z P V S : Finset G) (c j : ℕ)
    (hPA : P ⊆ A) (hST : S ⊆ T) (Hv : Disjoint P V)
    (I : Finset (G × Finset G)) (weight : (G × Finset G) -> ℝ)
    {θ K ρ Rx M : ℝ} (Ht : 0 <= θ) (hK : 0 <= K) (Hr : 0 <= ρ) (Hx : ρ <= Rx)
    (HB : WL I P V S Z c j)
    (Hw : ∀ i ∈ I, weight i <= K / θ ^ (c + j))
    (HR : mM A T Z c j θ K Rx S <= M) :
    bm V ρ (cS I Prod.snd weight) <= M :=
  (aB A T Z P V S c j hPA hST Hv I weight
    Ht hK Hr HB Hw).trans
      ((MJ A T Z c j Ht hK Hr Hx S).trans HR)

end DM

section Ev

open scoped Classical

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

theorem mJ (A T Z : Finset G) (c j R : ℕ)
    (hR : Rc A T Z R)
    {θ K ρ M : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 0 <= K) (Hr : 0 <= ρ) (hM : 0 < M) :
    bm T θ (fun S => if M < mM A T Z c j θ K ρ S then 1 else 0) <=
      ((Z.card : ℝ) * (R : ℝ) ^ c * K * ((T.card : ℝ) * ρ) ^ j) / M := by
  apply (le_div_iff₀ hM).mpr
  have hm := RS.Sm T Ht.le hT1 (mM A T Z c j θ K ρ) M
    (fun S _ => mz A T Z c j Ht.le hK Hr S)
  simpa only [mul_comm] using hm.trans
    (bj A T Z c j R hR Ht.ne' hK Hr)

theorem oA (A T Z : Finset G) (c j R J : ℕ)
    (hR : Rc A T Z R)
    (hco : CM.NB A J)
    {θ ρ D : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (Hr : 0 <= ρ) (hD : 0 < D) (K : ℝ) :
    bm T θ (fun S => if D < oM A T Z c j θ K ρ S then 1 else 0) <=
      Ob A.card Z.card T.card c j R J θ K ρ / D := by
  apply (le_div_iff₀ hD).mpr
  have hm := RS.Sm T Ht.le hT1 (oM A T Z c j θ K ρ) D
    (fun S _ => Oa A T Z c j θ K Hr S)
  simpa only [mul_comm] using hm.trans
    (ov A T Z c j R J hR hco Ht hT1 Hr K)

def gF (A T Z : Finset G) (blocks : Finset (ℕ × ℕ))
    (θ K ρ M D : ℝ) (S : Finset G) : Prop :=
  ∃ b ∈ blocks, M < mM A T Z b.1 b.2 θ K ρ S \/
    D < oM A T Z b.1 b.2 θ K ρ S

theorem gl (A T Z : Finset G) (blocks : Finset (ℕ × ℕ))
    (R J : ℕ) (hR : Rc A T Z R)
    (hco : CM.NB A J)
    {θ K ρ M D : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 0 <= K)
    (Hr : 0 <= ρ) (hM : 0 < M) (hD : 0 < D) :
    bm T θ (fun S => if gF A T Z blocks θ K ρ M D S then 1 else 0) <=
      ∑ b ∈ blocks,
        (((Z.card : ℝ) * (R : ℝ) ^ b.1 * K * ((T.card : ℝ) * ρ) ^ b.2) / M +
          Ob A.card Z.card T.card b.1 b.2 R J θ K ρ / D) := by
  classical
  let f (b : ℕ × ℕ) (S : Finset G) : ℝ :=
    (if M < mM A T Z b.1 b.2 θ K ρ S then 1 else 0) +
      (if D < oM A T Z b.1 b.2 θ K ρ S then 1 else 0)
  have hf (b : ℕ × ℕ) (S : Finset G) : 0 <= f b S := by
    dsimp [f]
    split_ifs <;> norm_num
  have HN (S : Finset G) (_hS : S ⊆ T) :
      (if gF A T Z blocks θ K ρ M D S then 1 else 0) <= ∑ b ∈ blocks, f b S := by
    by_cases hfa : gF A T Z blocks θ K ρ M D S
    · rw [if_pos hfa]
      obtain ⟨b, hb, HB⟩ := hfa
      have Hn : 1 <= f b S := by
        rcases HB with HB | HB
        · simp only [f, if_pos HB]
          split_ifs <;> norm_num
        · simp only [f, if_pos HB]
          split_ifs <;> norm_num
      exact Hn.trans (Finset.single_le_sum (fun a _ => hf a S) hb)
    · rw [if_neg hfa]
      exact sum_nonneg (fun b _ => hf b S)
  calc
    _ <= bm T θ (fun S => ∑ b ∈ blocks, f b S) :=
      Bm T Ht.le hT1 HN
    _ = ∑ b ∈ blocks, bm T θ (f b) := bs T θ blocks f
    _ <= _ := by
      apply sum_le_sum
      intro b _
      change bm T θ (fun S =>
        (if M < mM A T Z b.1 b.2 θ K ρ S then 1 else 0) +
          (if D < oM A T Z b.1 b.2 θ K ρ S then 1 else 0)) <= _
      rw [ba]
      exact add_le_add (mJ A T Z b.1 b.2 R hR Ht hT1 hK Hr hM)
        (oA A T Z b.1 b.2 R J hR hco Ht hT1 Hr hD K)

end Ev

end GS.OG

end

end

end
section
open Finset (card_univ mem_filter mem_sdiff mem_union mem_union_left mem_union_right mem_univ
  range sum_filter sum_le_sum)
section
section

namespace GS.Fp

open scoped BigOperators Pointwise Classical

open DP SM

section FN

variable {α : Type*}

theorem eI (F : Finset α) (f : α -> α)
    (hme : ∀ a ∈ F, f a ∈ F)
    (hinv : ∀ a ∈ F, f (f a) = a)
    (Hr : ∀ a ∈ F, f a ≠ a) : Even F.card := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  simpa using Finset.sum_involution (s := F) (f := fun _ => (1 : ZMod 2))
    (fun a _ => f a) (fun _ _ => by decide) (fun a ha _ => Hr a ha) hme hinv

end FN

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem aD {G : Type*} [AddCommGroup G] (x t q : G) : t + q - x = q - (x - t) := by
  abel

theorem mx
    (d : SD G) {x t q : G}
    (hx : x ∉ eT d)
    (ht : t ∈ Fs d x) (hq : q ∈ d.2.2.2)
    (hD : t + q - x ∈ d.1) :
    q ∈ Fs d x := by
  apply (mf d x q).mpr
  refine ⟨hq, ?_⟩
  by_contra hnot
  apply hx
  apply mem_filter.mpr
  refine ⟨mem_univ _, t, ht, q, hq, ?_, hnot⟩
  rwa [← aD]

theorem efm
    (d : SD G)
    (hF : ss d ⊆ sF d) {x t : G}
    (hx : x ∉ eT d)
    (ht : t ∈ Fs d x) :
    ∃ q ∈ Fs d x, t + q - x ∈ d.1 := by
  have Hx := hF ((mf d x t).mp ht).2
  obtain ⟨q, hq, e, he, heq⟩ := Finset.mem_sub.mp Hx
  have HN : q - (x - t) ∈ d.1 := by
    have Hn : q - (x - t) = e := by rw [← heq]; abel
    rwa [Hn]
  have hal : t + q - x ∈ d.1 := by
    rwa [aD]
  exact ⟨q, mx d hx ht hq hal, hal⟩

theorem Nl
    (d : SD G) {x t : G}
    (hx : x ∉ bT d)
    (ht : t ∈ Fs d x) : t + t - x ∉ d.1 := by
  intro hLO
  apply hx
  exact mem_union_left _
    (mem_filter.mpr ⟨mem_univ _, t, ht, hLO⟩)

theorem fq
    (d : SD G) {x t q r : G}
    (hx : x ∉ bT d)
    (ht : t ∈ Fs d x)
    (hq : q ∈ Fs d x)
    (hr : r ∈ Fs d x)
    (Ht : t + q - x ∈ d.1) (HT : t + r - x ∈ d.1) : q = r := by
  by_contra Hq
  have HQ : t ≠ q := by
    intro h
    apply Nl d hx ht
    simpa only [← h] using Ht
  have Hr : t ≠ r := by
    intro h
    apply Nl d hx ht
    simpa only [← h] using HT
  apply hx
  exact mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, t, ht, q, hq, r, hr, HQ, Hr, Hq, Ht, HT⟩)

theorem eUf
    (d : SD G)
    (hF : ss d ⊆ sF d) {x t : G}
    (hx : x ∉ bT d ∪ eT d)
    (ht : t ∈ Fs d x) :
    ∃! q, q ∈ Fs d x /\ t + q - x ∈ d.1 := by
  have HB : x ∉ bT d :=
    fun h => hx (mem_union_left _ h)
  have hext : x ∉ eT d :=
    fun h => hx (mem_union_right _ h)
  obtain ⟨q, hq, hD⟩ := efm d hF hext ht
  refine ⟨q, ⟨hq, hD⟩, ?_⟩
  intro r hr
  exact fq d HB ht hr.1 hq hr.2 hD

theorem fsp
    (d : SD G)
    (hF : ss d ⊆ sF d) (x : G)
    (hx : x ∉ bT d ∪ eT d) :
    ∃ mAT : Fs d x -> Fs d x,
      Function.Involutive mAT /\ ∀ t, mAT t ≠ t := by
  classical
  have hex (t : Fs d x) :
      ∃! q : Fs d x, (t : G) + (q : G) - x ∈ d.1 := by
    obtain ⟨q, hq, hu⟩ := eUf d hF hx t.property
    refine ⟨⟨q, hq.1⟩, hq.2, ?_⟩
    intro r hr
    apply Subtype.ext
    exact hu r.val ⟨r.property, hr⟩
  let mAT : Fs d x -> Fs d x :=
    fun t => Classical.choose (hex t).exists
  have Ht (t : Fs d x) :
      (t : G) + (mAT t : G) - x ∈ d.1 := Classical.choose_spec (hex t).exists
  refine ⟨mAT, ?_, ?_⟩
  · intro t
    exact (hex (mAT t)).unique (Ht (mAT t)) (by simpa only [add_comm] using Ht t)
  · intro t Hx
    have h := Ht t
    rw [Hx] at h
    exact Nl d (fun HB => hx (mem_union_left _ HB)) t.property h

theorem ef
    (d : SD G)
    (hF : ss d ⊆ sF d) (x : G)
    (hx : x ∉ bT d ∪ eT d) :
    Even (sC d x) := by
  obtain ⟨mAT, hinv, Hr⟩ := fsp d hF x hx
  have Hv := eI
    (Finset.univ : Finset (Fs d x)) mAT
    (fun _ _ => mem_univ _) (fun t _ => hinv t) (fun t _ => Hr t)
  rw [← cf d x]
  simpa only [card_univ, Fintype.card_coe] using Hv

theorem fsf {G : Type*} [AddCommGroup G] [DecidableEq G] (A E0 S D : Finset G) :
    ss (D, E0, pI A E0 S D, S) ⊆
      sF (D, E0, pI A E0 S D, S) := by
  change ss (D, E0, pI A E0 S D, S) ⊆ S - D
  rw [Si]
  exact Finset.inter_subset_right

theorem Ei (A E0 S D : Finset G) (x : G)
    (hx : x ∉
      bT (D, E0, pI A E0 S D, S) ∪
      eT (D, E0, pI A E0 S D, S)) :
    Even (sC (D, E0, pI A E0 S D, S) x) :=
  ef _ (fsf A E0 S D) x hx

theorem Bt
    (d : SD G) {A T : Finset G}
    (hFA : ss d ⊆ A) (Ht : d.2.2.2 ⊆ T) :
    bT d ⊆
      RG.lT A T d.1 ∪ RG.wT A T d.1 := by
  intro x hx
  rcases mem_union.mp hx with hLO | Hw
  · obtain ⟨t, ht, hD⟩ := (mem_filter.mp hLO).2
    obtain ⟨HT, Hx⟩ := (mf d x t).mp ht
    exact mem_union_left _
      (mem_filter.mpr ⟨mem_univ _, t, Ht HT, hFA Hx, hD⟩)
  · obtain ⟨t, ht, q, hq, r, hr, hTQ, Htr, HQ, Dq, Hr⟩ :=
      (mem_filter.mp Hw).2
    obtain ⟨HT, Hx⟩ := (mf d x t).mp ht
    obtain ⟨Hq, HX⟩ := (mf d x q).mp hq
    obtain ⟨HR, hxr⟩ := (mf d x r).mp hr
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨mem_univ _, t, Ht HT, hFA Hx, q, Ht Hq, hFA HX,
      r, Ht HR, hFA hxr, HQ, ?_, ?_⟩
    · simpa only [RG.IA, add_comm] using Dq
    · simpa only [RG.IA, add_comm] using Hr

theorem cG
    (d : SD G) {A T : Finset G} {K J : ℕ}
    (hFA : ss d ⊆ A) (Ht : d.2.2.2 ⊆ T)
    (hK : ∀ t ∈ T, rC A d.1 t <= K)
    (hJ : CM.NB A J) :
    (bT d).card <= (T.card * K) * (1 + d.1.card * J) := by
  apply (Finset.card_le_card (Bt d hFA Ht)).trans
  apply RG.Ba hK
  intro ee1 hh1 ee2 hh2 Hn
  exact CM.Fc hJ T Hn

theorem cbT
    (A E0 S T D : Finset G) {K J : ℕ} (Ht : S ⊆ T)
    (hK : ∀ t ∈ T, rC (A \ E0) D t <= K)
    (hJ : CM.NB A J) :
    (bT (D, E0, pI A E0 S D, S)).card <=
      (T.card * K) * (1 + D.card * J) := by
  apply cG _ (A := A \ E0) (T := T) ?_ Ht hK
    (CM.ni Finset.sdiff_subset hJ)
  rw [Si]
  exact Finset.inter_subset_left

theorem sFC {G : Type*} [AddCommGroup G] [DecidableEq G]
    (d : SD G) (x : G) :
    sC d x ≠ 0 ↔ x ∈ ss d + d.2.2.2 := by
  exact (not_congr rZ).trans not_not

theorem fQ
    (d : SD G) :
    Finset.univ.filter (fun x => sC d x ≠ 0) =
      ss d + d.2.2.2 := by
  ext x
  simp only [mem_filter, mem_univ, true_and,
    sFC]

theorem cft
    (d : SD G) :
    (Finset.univ.filter (fun x => sC d x ≠ 0)).card <=
      (ss d).card * d.2.2.2.card := by
  rw [fQ]
  exact Finset.card_add_le

end GS.Fp

end

section

noncomputable section

namespace GS

namespace Cm

open scoped BigOperators

open DP SM PS HC

universe u

section Ds

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

def eF (d : SD G)
    (L : ℕ) (θ : ℝ) (x : G) : ℝ :=
  if sC d x <= L then (θ⁻¹) ^ (sC d x) else 0

def eO (d : SD G)
    (Y : Finset G) (L : ℕ) (θ : ℝ) : ℝ :=
  ∑ x ∈ eT d \ Y, eF d L θ x

theorem eG {G : Type*} [AddCommGroup G] [DecidableEq G] (d : SD G)
    (L : ℕ) {θ : ℝ} (Ht : 0 <= θ) (x : G) : 0 <= eF d L θ x := by
  unfold eF
  split_ifs <;> positivity

def zT (d : SD G) (Y : Finset G) :
    Finset G := by
  classical
  exact Finset.univ.filter (fun x => x ∉ Y ∪ bT d /\ sC d x = 0)

def fT (d : SD G) : Finset G := by
  classical
  exact Finset.univ.filter (fun x => sC d x ≠ 0)

def rV (a : ℕ -> ℝ) (L : ℕ) (θ bound : ℝ)
    (d : SD G) (Y : Finset G) (x : G)
    (B : Finset G) : ℝ := by
  classical
  let c := sC d x
  exact if x ∈ Y ∪ bT d then -bound else
    if c <= L then ∑ j ∈ range (L - c + 1),
      (if x ∈ eT d then min (PS.Sc a θ c j) 0
        else PS.Sc a θ c j) *
          ((rI d x ∩ B).card.choose j : ℝ)
    else 0

def aR (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    (d : SD G) (x : G) (B : Finset G) : ℝ :=
  if sC d x <= L then
    ∑ j ∈ range (L - sC d x + 1),
      |PS.Sc a θ (sC d x) j| *
        ((rI d x ∩ B).card.choose j : ℝ)
  else 0

theorem mV (a : ℕ -> ℝ) (L : ℕ) (θ bound : ℝ)
    (d : SD G) (Y B : Finset G) :
    mP a L θ bound d Y B = ∑ x : G, rV a L θ bound d Y x B := by
  classical
  rw [MK]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ Y ∪ bT d
  · simp [rV, cA, sw, hx]
  · simpa only [rV, cA, sw, hx, if_false, Prod.fst, Prod.snd] using
      (Ad (rI d x ∩ B) (sC d x) L
        (fun j => if x ∈ eT d then
          min (PS.Sc a θ (sC d x) j) 0
          else PS.Sc a θ (sC d x) j))

theorem vA (a : ℕ -> ℝ) (k L : ℕ) (θ bound : ℝ)
    (d : SD G) (Y : Finset G) (x : G)
    (Hr : (sP k d).Nonempty) (hx : x ∈ Y ∪ bT d) :
    uM (sP k d) (rV a L θ bound d Y x) = -bound := by
  have hf : rV a L θ bound d Y x = fun _ => -bound := by
    funext B
    simp [rV, hx]
  rw [hf, uC _ Hr]

theorem rY (a : ℕ -> ℝ) (k L : ℕ) (θ bound : ℝ)
    (d : SD G) (Y : Finset G) (x : G)
    (hn : k - d.2.2.1.card <= (sU d).card)
    (hx : x ∉ Y ∪ bT d) (hext : x ∉ eT d) :
    uM (sP k d) (rV a L θ bound d Y x) =
      pM a L θ (sC d x)
        (sU d).card (k - d.2.2.1.card) (rI d x).card := by
  unfold rV
  simpa only [sP,hx, hext, if_false, PS.sI] using
    uI (sU d) (rI d x) _ L
      (sC d x) a θ (Rf d x) hn

theorem Ar (a : ℕ -> ℝ) (k L : ℕ) (θ : ℝ)
    (d : SD G) (x : G)
    (hn : k - d.2.2.1.card <= (sU d).card) :
    uM (sP k d) (aR a L θ d x) =
      Am a L θ (sC d x)
        (sU d).card (k - d.2.2.1.card) (rI d x).card := by
  unfold aR
  by_cases hc : sC d x <= L
  · simpa only [sP, Am, hc, if_true,
      Finset.inter_comm] using
      (UP (sU d) (rI d x)
        (k - d.2.2.1.card) (L - sC d x + 1)
        (fun j => |PS.Sc a θ (sC d x) j|)
        (Rf d x) hn)
  · simp [Am, hc, uz]

theorem NA (a : ℕ -> ℝ) (L : ℕ) (θ bound : ℝ)
    (d : SD G) (Y : Finset G) (x : G)
    (hx : x ∉ Y ∪ bT d) (B : Finset G) :
    -aR a L θ d x B <= rV a L θ bound d Y x B := by
  classical
  unfold aR rV
  simp only [hx, if_false]
  by_cases hc : sC d x <= L
  · simp only [hc, if_true]
    rw [← Finset.sum_neg_distrib]
    apply sum_le_sum
    intro j _
    rw [← neg_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    split_ifs
    · exact le_min (neg_abs_le _) (neg_nonpos.mpr (abs_nonneg _))
    · exact neg_abs_le _
  · simp [hc]

theorem va (a : ℕ -> ℝ) (k L : ℕ) {θ K : ℝ}
    (bound : ℝ) (d : SD G)
    (Y : Finset G) (x : G) (ha : ∀ j : ℕ, |a j| <= 1)
    (hn : k - d.2.2.1.card <= (sU d).card)
    (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 1 <= K)
    (Hk : Sp (sU d).card (k - d.2.2.1.card)
      (rI d x).card θ <= K) (hx : x ∉ Y ∪ bT d) :
    -aC L K * eF d L θ x <=
      uM (sP k d) (rV a L θ bound d Y x) := by
  have h := Uf (sP k d) _ _
    (fun B _ => NA a L θ bound d Y x hx B)
  rw [show uM (sP k d) (fun B => -aR a L θ d x B) =
      -uM (sP k d) (aR a L θ d x) by
        simp only [uM, Finset.sum_neg_distrib, neg_div], Ar a k L θ d x hn] at h
  rw [neg_mul]
  exact (neg_le_neg (Ap a L (sC d x) _ _ _ ha hn Ht hT1 hK Hk)).trans h

theorem ssi {G : Type*} [DecidableEq G] [Fintype G] (S : Finset G) (b : ℝ) :
    (∑ x : G, if x ∈ S then b else 0) = b * (S.card : ℝ) := by
  classical
  have hf : (Finset.univ : Finset G).filter (fun x => x ∈ S) = S := by
    ext x
    simp
  rw [← sum_filter, hf]
  simp [nsmul_eq_mul, mul_comm]

theorem sei
    (d : SD G) (Y : Finset G)
    (L : ℕ) (θ : ℝ) :
    (∑ x : G, if x ∈ eT d \ Y then eF d L θ x else 0) =
      eO d Y L θ := by
  classical
  have hf : (Finset.univ : Finset G).filter
      (fun x => x ∈ eT d \ Y) = eT d \ Y := by
    ext x
    simp
  rw [← sum_filter, hf]
  rfl

theorem Ze
    (d : SD G) (Y : Finset G) :
    Fintype.card G <= (zT d Y).card + (Y ∪ bT d).card +
      (fT d).card := by
  classical
  have cover : Finset.univ ⊆ (zT d Y ∪ (Y ∪ bT d)) ∪ fT d := by
    intro x _
    simp only [zT, fT, mem_union, mem_filter, mem_univ,
      true_and] 
    tauto
  simpa only [card_univ] using (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))

theorem My (a : ℕ -> ℝ) (k L : ℕ) {θ K : ℝ}
    (bound μ : ℝ) (d : SD G) (Y : Finset G)
    (ha : ∀ j : ℕ, |a j| <= 1)
    (hn : k - d.2.2.1.card <= (sU d).card)
    (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 1 <= K)
    (Hk : ∀ x : G, Sp (sU d).card (k - d.2.2.1.card)
      (rI d x).card θ <= K)
    (hO : ∀ x : G, x ∉ Y ∪ bT d -> x ∉ eT d ->
      0 <= pM a L θ (sC d x)
        (sU d).card (k - d.2.2.1.card) (rI d x).card)
    (Hr : ∀ x : G, sC d x = 0 ->
      μ <= pM a L θ (sC d x)
        (sU d).card (k - d.2.2.1.card) (rI d x).card) :
    μ * ((zT d Y).card : ℝ) - bound * ((Y ∪ bT d).card : ℝ) -
        aC L K * eO d Y L θ <=
      uM (sP k d) (mP a L θ bound d Y) := by
  classical
  have HR : (sP k d).Nonempty := en.mpr hn
  have hC : 0 <= aC L K := an L (by linarith)
  have Hw (x : G) :
      (if x ∈ zT d Y then μ else 0) -
          (if x ∈ Y ∪ bT d then bound else 0) -
          aC L K *
            (if x ∈ eT d \ Y then eF d L θ x else 0) <=
        uM (sP k d) (rV a L θ bound d Y x) := by
    by_cases hm : x ∈ Y ∪ bT d
    · have hz : x ∉ zT d Y := by
        intro hx
        exact (mem_filter.mp hx).2.1 hm
      rw [if_neg hz, if_pos hm, vA a k L θ bound d Y x HR hm]
      have he : 0 <= if x ∈ eT d \ Y then eF d L θ x else 0 := by
        split_ifs
        · exact eG d L Ht.le x
        · exact le_rfl
      nlinarith [mul_nonneg hC he]
    · by_cases hext : x ∈ eT d
      · have hcp : 0 < sC d x := eH d x hext
        have hz : x ∉ zT d Y := by simp [zT, Nat.ne_of_gt hcp]
        have Hy : x ∉ Y := fun hx => hm (mem_union_left _ hx)
        have he : x ∈ eT d \ Y := mem_sdiff.mpr ⟨hext, Hy⟩
        rw [if_neg hz, if_neg hm, if_pos he]
        simpa only [sub_zero, zero_sub, neg_mul] using
          va a k L bound d Y x ha hn Ht hT1 hK (Hk x) hm
      · have he : x ∉ eT d \ Y := fun hx => hext (mem_sdiff.mp hx).1
        rw [if_neg hm, if_neg he, mul_zero, sub_zero, sub_zero,
          rY a k L θ bound d Y x hn hm hext]
        by_cases hc : sC d x = 0
        · have hz : x ∈ zT d Y :=
            mem_filter.mpr ⟨mem_univ _, hm, hc⟩
          rw [if_pos hz]
          exact Hr x hc
        · have hz : x ∉ zT d Y := by simp [zT, hc]
          rw [if_neg hz]
          exact hO x hm hext
  have hsum := sum_le_sum (s:=Finset.univ) (fun x _ => Hw x)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ssi, sei,
    ← Us] at hsum
  change _ <= uM _ (fun B => mP a L θ bound d Y B)
  simpa only [mV] using hsum

theorem mq (a : ℕ -> ℝ) (k L : ℕ)
    {θ K base : ℝ} (bound : ℝ)
    (d : SD G) (Y : Finset G)
    (ha : ∀ j : ℕ, |a j| <= 1) (HB : 0 <= base)
    (hn : k - d.2.2.1.card <= (sU d).card)
    (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 1 <= K)
    (Hk : ∀ x : G, Sp (sU d).card (k - d.2.2.1.card)
      (rI d x).card θ <= K)
    (hO : ∀ x : G, x ∉ Y ∪ bT d -> x ∉ eT d ->
      0 <= pM a L θ (sC d x)
        (sU d).card (k - d.2.2.1.card) (rI d x).card)
    (Hr : ∀ x : G, sC d x = 0 ->
      base / 2 <= pM a L θ (sC d x)
        (sU d).card (k - d.2.2.1.card) (rI d x).card)
    (Hx : ((Y ∪ bT d).card : ℝ) + ((fT d).card : ℝ) <=
      (Fintype.card G : ℝ) / 4)
    (Ho : bound * ((Y ∪ bT d).card : ℝ) +
      aC L K * eO d Y L θ <=
        base * (Fintype.card G : ℝ) / 8) :
    base * (Fintype.card G : ℝ) / 4 <=
      uM (sP k d) (mP a L θ bound d Y) := by
  have HR : (Fintype.card G : ℝ) <= ((zT d Y).card : ℝ) +
      ((Y ∪ bT d).card : ℝ) + ((fT d).card : ℝ) := by
    exact_mod_cast Ze d Y
  have hzero : (3 / 4 : ℝ) * (Fintype.card G : ℝ) <= ((zT d Y).card : ℝ) := by
    linarith
  have HT := mul_le_mul_of_nonneg_left hzero (div_nonneg HB (by norm_num : (0 : ℝ) <= 2))
  have Hn := My a k L bound (base / 2) d Y ha hn
    Ht hT1 hK Hk hO Hr
  nlinarith

end Ds

end Cm

end GS

end

end

end

end
section
open Finset (mem_filter mem_inter mem_powersetCard mem_range mem_sdiff mul_sum range
  single_le_sum sum_congr sum_const sum_filter sum_le_sum sum_nonneg)
section
section

noncomputable section

namespace GS

namespace Th

open scoped BigOperators Topology

open Filter PS SP

universe u

def CN (a : ℕ -> ℝ) (θ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), a j * θ ^ (n - j) * (n.choose j : ℝ)

def Mp (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ) (r : ℕ) : ℝ :=
  ∑ n ∈ range (L + 1),
    CN a θ n * (1 - θ) ^ (r - n) * (r.choose n : ℝ)

def fC (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ) (n : ℕ) : ℝ :=
  CN a θ n * (1 - θ) ^ (L - n)

theorem Cz (a : ℕ -> ℝ) (n : ℕ) :
    CN a 0 n = a n := by
  unfold CN
  rw [Finset.sum_range_succ]
  have hz : (∑ j ∈ range n, a j * (0 : ℝ) ^ (n - j) * (n.choose j : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have Hn : n - j ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (mem_range.mp hj))
    simp [zero_pow Hn]
  simp [hz]

theorem Fz (a : ℕ -> ℝ) (L n : ℕ) :
    fC a L 0 n = a n := by
  simp [fC, Cz]

theorem mZ (a : ℕ -> ℝ) (L r : ℕ) :
    Mp a L 0 r = nV a L r := by
  simp [Mp, nV, Cz]

theorem Cw (a : ℕ -> ℝ) (n : ℕ) :
    Continuous (fun θ => CN a θ n) := by
  unfold CN
  fun_prop

theorem fA (a : ℕ -> ℝ) (L n : ℕ) :
    Continuous (fun θ => fC a L θ n) := by
  exact (Cw a n).mul
    ((continuous_const.sub continuous_id).pow _)

theorem cmP (a : ℕ -> ℝ) (L r : ℕ) :
    Continuous (fun θ => Mp a L θ r) := by
  unfold Mp
  apply continuous_finsetSum
  intro n _
  exact ((Cw a n).mul
    ((continuous_const.sub continuous_id).pow _)).mul continuous_const

theorem pmi (a : ℕ -> ℝ) (L n : ℕ) {θ : ℝ}
    (Ht : θ ≠ 0) (Hn : n <= L) :
    θ ^ n * iN a L θ n = CN a θ n := by
  rw [iN, Nv _ Hn]
  unfold nV CN
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have Hj : j <= n := Nat.le_of_lt_succ (mem_range.mp hj)
  calc
    θ ^ n * (a j * (θ⁻¹) ^ j * (n.choose j : ℝ)) =
        a j * (θ ^ n * (θ⁻¹) ^ j) * (n.choose j : ℝ) := by ring
    _ = _ := by rw [Pl θ Ht Hj]

theorem BR {α : Type u} [DecidableEq α]
    (T : Finset α) (θ : ℝ) (f : ℕ -> ℝ) :
    bm T θ (fun S => f S.card) =
      ∑ n ∈ range (T.card + 1),
        (T.card.choose n : ℝ) * (θ ^ n * (1 - θ) ^ (T.card - n) * f n) := by
  classical
  unfold bm
  calc
    (∑ S ∈ T.powerset, bW T S θ * f S.card) =
        ∑ S ∈ T.powerset,
          θ ^ S.card * (1 - θ) ^ (T.card - S.card) * f S.card := by
      apply sum_congr rfl
      intro S hS
      rw [bW, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS)]
    _ = _ := by
      rw [Finset.sum_powerset]
      apply sum_congr rfl
      intro n _
      simpa only [nsmul_eq_mul] using
        (Finset.sum_powersetCard n T
          (fun j => θ ^ j * (1 - θ) ^ (T.card - j) * f j))

theorem Be {α : Type u} [DecidableEq α]
    (T : Finset α) (a : ℕ -> ℝ) (L : ℕ) {θ : ℝ} (Ht : θ ≠ 0) :
    bm T θ (fun S => Cn a L θ S.card) =
      Mp a L θ T.card := by
  classical
  rw [BR, Mp]
  let term n := CN a θ n * (1-θ)^(T.card-n) * (T.card.choose n : ℝ)
  calc
    _ = ∑ n ∈ (range (T.card+1)).filter (fun n => n <= L), term n := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : n <= L
      · simp only [term,Cn,hn,if_true,← pmi a L n Ht hn]
        ring
      · simp [Cn, hn]
    _ = ∑ n ∈ (range (L+1)).filter (fun n => n <= T.card), term n := by
      congr 1
      ext n
      simp only [mem_filter,mem_range]
      omega
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases h : n <= T.card
      · simp [term,h]
      · simp [term,h,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem mPf (a : ℕ -> ℝ) (L r : ℕ) (θ : ℝ) (Lr : L <= r) :
    Mp a L θ r =
      (1 - θ) ^ (r - L) * nV (fC a L θ) L r := by
  unfold Mp nV fC
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have Hn : n <= L := Nat.le_of_lt_succ (mem_range.mp hn)
  have Ht : r - n = (r - L) + (L - n) := by omega
  rw [Ht, pow_add]
  ring

theorem ll {j L r : ℕ} (Hj : j < L) (Lr : L <= r) :
    ((r - L + 1 : ℕ) : ℝ) * (r.choose j : ℝ) <=
      ((j + 1 : ℕ) : ℝ) * (L.choose (j + 1) : ℝ) * (r.choose L : ℝ) := by
  have hdi : r - L + 1 <= r - j := by omega
  have Ht : (r.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (r.choose j : ℝ) * ((r - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq r j
  calc
    ((r - L + 1 : ℕ) : ℝ) * (r.choose j : ℝ) <=
        ((r - j : ℕ) : ℝ) * (r.choose j : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdi) (Nat.cast_nonneg _)
    _ = ((j + 1 : ℕ) : ℝ) * (r.choose (j + 1) : ℝ) := by nlinarith [Ht]
    _ <= ((j + 1 : ℕ) : ℝ) *
        ((L.choose (j + 1) : ℝ) * (r.choose L : ℝ)) :=
      mul_le_mul_of_nonneg_left (MU (by omega) Lr) (Nat.cast_nonneg _)
    _ = _ := by ring

def lM (a : ℕ -> ℝ) (L : ℕ) : ℝ :=
  ∑ j ∈ range L,
    (|a j| + 1) * ((j + 1 : ℕ) : ℝ) * (L.choose (j + 1) : ℝ)

theorem nb
    (a b : ℕ -> ℝ) (L r : ℕ) {c : ℝ} (_hc : 0 < c) (Lr : L <= r)
    (Ht : b L <= -c)
    (hO : ∀ j ∈ range L, |b j| <= |a j| + 1)
    (hhM : lM a L <= ((r - L + 1 : ℕ) : ℝ) * c) :
    nV b L r <= 0 := by
  let q : ℝ := (r-L+1 : ℕ)
  have hq : 0 < q := by dsimp [q]; positivity
  have term (j : ℕ) (hj : j ∈ range L) :
      q * (b j * (r.choose j : ℝ)) <=
        ((|a j|+1) * (j+1 : ℕ) * (L.choose (j+1) : ℝ)) * (r.choose L : ℝ) := by
    calc
      _ = b j * (q * (r.choose j : ℝ)) := by ring
      _ <= (|a j|+1) * (((j+1:ℕ):ℝ) * (L.choose (j+1):ℝ) * (r.choose L:ℝ)) :=
        mul_le_mul ((le_abs_self _).trans (hO j hj))
          (ll (mem_range.mp hj) Lr) (by positivity) (by positivity)
      _ = _ := by ring
  have mass : lM a L + q*b L <= 0 := by
    nlinarith [mul_le_mul_of_nonneg_left Ht hq.le]
  apply nonpos_of_mul_nonpos_right (a:=q) _ hq
  rw [nV, Finset.sum_range_succ, mul_add, mul_sum]
  calc
    _ <= _ := add_le_add (sum_le_sum term) (le_refl (q*(b L*(r.choose L : ℝ))))
    _ = (lM a L + q * b L) * (r.choose L : ℝ) := by
      rw [lM, add_mul, Finset.sum_mul]
      ring
    _ <= 0 := mul_nonpos_of_nonpos_of_nonneg mass (Nat.cast_nonneg _)

theorem la (a : ℕ -> ℝ) (L : ℕ) (hO : a L < 0) :
    ∃ R : ℕ, L <= R /\
      ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ r : ℕ, R <= r ->
        nV (fC a L θ) L r <= 0 := by
  let c : ℝ := -(a L) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hga : a L < -c := by dsimp [c]; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (lM a L / c)
  have Hn : lM a L <= (N : ℝ) * c := (div_le_iff₀ hc).mp hN
  have LI : Tendsto (fun θ => fC a L θ L)
      (𝓝 (0 : ℝ)) (𝓝 (a L)) := by
    simpa only [Fz] using
      ((fA a L L).continuousAt (x := (0 : ℝ))).tendsto
  have Hv : ∀ᶠ θ in 𝓝 (0 : ℝ), fC a L θ L <= -c :=
    (LI.eventually (eventually_lt_nhds hga)).mono (fun _ h => h.le)
  have HW : ∀ᶠ θ in 𝓝 (0 : ℝ),
      ∀ j ∈ range L, |fC a L θ j| <= |a j| + 1 := by
    apply (Filter.eventually_all_finset (range L)).2
    intro j _
    have Ht : Tendsto (fun θ => |fC a L θ j|)
        (𝓝 (0 : ℝ)) (𝓝 |a j|) := by
      simpa only [Fz] using
        (((fA a L j).abs).continuousAt (x := (0 : ℝ))).tendsto
    exact (Ht.eventually
      (eventually_lt_nhds (show |a j| < |a j| + 1 by linarith))).mono (fun _ h => h.le)
  refine ⟨L + N + 1, by omega, ?_⟩
  filter_upwards [Hv, HW] with θ HT Hw
  intro r hr
  apply nb a (fC a L θ) L r hc
    (by omega) HT Hw
  have Nr : (N : ℝ) <= ((r - L + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show N <= r - L + 1 by omega)
  exact Hn.trans (mul_le_mul_of_nonneg_right Nr hc.le)

theorem EM (a : ℕ -> ℝ) (L : ℕ)
    (HR : a 0 = 1) (Ht : a L < 0)
    (Hn : ∀ r : ℕ, 1 <= r -> nV a L r <= 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), θ <= 1 -> ∀ r : ℕ,
      Mp a L θ r <= (if r = 0 then 1 else 0) + ε := by
  obtain ⟨R, LR, hla⟩ := la a L Ht
  have hsm : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ r ∈ range R,
      Mp a L θ r < (if r = 0 then 1 else 0) + ε := by
    apply (Filter.eventually_all_finset (range R)).2
    intro r _
    have HB : nV a L r <= (if r = 0 then 1 else 0) := by
      by_cases hr : r = 0
      · subst r
        simp [PS.NN, HR]
      · simpa only [if_neg hr] using Hn r (Nat.one_le_iff_ne_zero.mpr hr)
    have Hst : nV a L r < (if r = 0 then 1 else 0) + ε := by linarith
    have HT : Tendsto (fun θ => Mp a L θ r)
        (𝓝 (0 : ℝ)) (𝓝 (nV a L r)) := by
      simpa only [mZ] using
        ((cmP a L r).continuousAt (x := (0 : ℝ))).tendsto
    exact HT.eventually (eventually_lt_nhds Hst)
  filter_upwards [hla, hsm] with θ hTA HN
  intro hT1 r
  by_cases hr : r < R
  · exact (HN r (mem_range.mpr hr)).le
  · have Hr : R <= r := Nat.le_of_not_gt hr
    rw [mPf a L r θ (LR.trans Hr)]
    have hno := mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (sub_nonneg.mpr hT1) (r - L)) (hTA r Hr)
    exact hno.trans (by split_ifs <;> linarith)

end Th

end GS

end

end

section

namespace GS.SE

open scoped BigOperators Pointwise Classical

open SP PS

universe u

section TA

variable {α : Type u} [DecidableEq α]

theorem MS (T : Finset α) (θ : ℝ) (f : Finset α -> ℝ) :
    bm T θ (fun S => (f S - bm T θ f) ^ 2) =
      bV T θ f := by
  rw [RS.MS, bV]
  ring

theorem sDS (T : Finset α) {θ a : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) (ha : 0 <= a) (f : Finset α -> ℝ) :
    a ^ 2 * bm T θ
        (fun S => if a < |f S - bm T θ f| then 1 else 0) <=
      bV T θ f := by
  have Hn : ∀ S, S ⊆ T ->
      a ^ 2 * (if a < |f S - bm T θ f| then 1 else 0) <=
        (f S - bm T θ f) ^ 2 := by
    intro S _
    by_cases h : a < |f S - bm T θ f|
    · rw [if_pos h, mul_one]
      simpa only [sq_abs] using pow_le_pow_left₀ ha h.le 2
    · rw [if_neg h, mul_zero]
      exact sq_nonneg _
  have hm := Bm T Ht hT1 Hn
  simpa only [BM, MS] using hm

theorem sdt (T : Finset α) {θ a : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) (ha : 0 < a) (f : Finset α -> ℝ) :
    bm T θ
        (fun S => if a < |f S - bm T θ f| then 1 else 0) <=
      bV T θ f / a ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  simpa only [mul_comm] using sDS T Ht hT1 ha.le f

theorem Up (T : Finset α) {θ a m : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) (ha : 0 < a) (f : Finset α -> ℝ)
    (Hn : bm T θ f <= m) :
    bm T θ (fun S => if m + a < f S then 1 else 0) <=
      bV T θ f / a ^ 2 := by
  refine (Bm T Ht hT1 ?_).trans
    (sdt T Ht hT1 ha f)
  intro S _
  by_cases h : m + a < f S
  · have Hv : a < |f S - bm T θ f| := by
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    simp only [if_pos h, if_pos Hv, le_refl]
  · simp only [if_neg h]
    split_ifs <;> norm_num

end TA

end GS.SE

end

section

namespace GS.SE

open scoped BigOperators Pointwise Classical

open SP PS

universe u v

section PN

variable {α : Type u} [DecidableEq α]

theorem mfc (T : Finset α) (p : α -> Prop) [DecidablePred p]
    (θ : ℝ) (f : ℕ -> ℝ) :
    bm T θ (fun S => f (S.filter p).card) =
      bm (T.filter p) θ (fun S => f S.card) := by
  let W := T.filter p
  have Hw : W ⊆ T := Finset.filter_subset _ _
  have Ht (S : Finset α) (hS : S ⊆ T) : S.filter p = S \ (T \ W) := by
    ext t
    have hST : t ∈ S -> t ∈ T := fun h => hS h
    simp only [W, mem_filter, mem_sdiff]
    tauto
  calc
    _ = bm T θ (fun S => f (S \ (T \ W)).card) := by
      apply bc
      intro S hS
      rw [Ht S hS]
    _ = bm (T \ (T \ W)) θ (fun S => f S.card) :=
      bR T (T \ W) θ (fun S => f S.card)
    _ = _ := by rw [Finset.sdiff_sdiff_eq_self Hw]

end PN

section Fm

variable {G : Type v} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem fSm (a : ℕ -> ℝ) (L : ℕ) {θ ε : ℝ}
    (Ht : θ ≠ 0)
    (HR : ∀ r : ℕ, Th.Mp a L θ r <=
      (if r = 0 then 1 else 0) + ε) (A T : Finset G) :
    bm T θ (fS a L θ A) <=
      (Hs A T).card + ε * (Fintype.card G : ℝ) := by
  classical
  have Hr (x : G) :
      bm T θ (fun S => Cn a L θ (rC A S x)) <=
        (if rC A T x = 0 then 1 else 0) + ε := by
    change bm T θ
      (fun S => Cn a L θ (S.filter (fun t => x - t ∈ A)).card) <= _
    rw [mfc T (fun t => x - t ∈ A) θ (Cn a L θ),
      Th.Be _ a L Ht]
    exact HR (rC A T x)
  have hho : (∑ x : G, if rC A T x = 0 then (1 : ℝ) else 0) =
      ((Hs A T).card : ℝ) := by
    rw [← sum_filter, ← hZ]
    simp
  calc
    bm T θ (fS a L θ A) =
        ∑ x : G, bm T θ
          (fun S => Cn a L θ (rC A S x)) :=
      bs T θ Finset.univ _
    _ <= ∑ x : G, ((if rC A T x = 0 then 1 else 0) + ε) :=
      sum_le_sum (fun x _ => Hr x)
    _ = _ := by
      rw [Finset.sum_add_distrib, hho]
      simp only [sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem fSu (a : ℕ -> ℝ) (L : ℕ) {θ ε mr : ℝ}
    (Ht : 0 < θ) (hT1 : θ <= 1) (Hr : 0 < mr)
    (HR : ∀ r : ℕ, Th.Mp a L θ r <=
      (if r = 0 then 1 else 0) + ε) (A T : Finset G) :
    bm T θ (fun S => if
        (Hs A T).card + ε * (Fintype.card G : ℝ) + mr < fS a L θ A S
        then 1 else 0) <=
      ((T.card : ℝ) * θ * (1 - θ) *
        ((A.card : ℝ) * (2 * iB a L θ)) ^ 2) / mr ^ 2 := by
  exact (Up T Ht.le hT1 Hr (fS a L θ A)
    (fSm a L (ne_of_gt Ht) HR A T)).trans
    (div_le_div_of_nonneg_right (Fv a L Ht.le hT1 A T)
      (sq_nonneg _))

end Fm

section EN

variable {α : Type u} [DecidableEq α]

noncomputable def tC (t q : α) (F : Finset α) (L : ℕ)
    (θ : ℝ) (S : Finset α) : ℝ :=
  ∑ j ∈ range L, ∑ Q ∈ F.powersetCard j,
    if insert t (insert q Q) ⊆ S then (θ⁻¹) ^ (j + 1) else 0

theorem tn (t q : α) (F : Finset α) (L : ℕ)
    {θ : ℝ} (Ht : 0 <= θ) (S : Finset α) :
    0 <= tC t q F L θ S := by
  apply sum_nonneg
  intro j _
  apply sum_nonneg
  intro Q _
  split_ifs
  · exact pow_nonneg (inv_nonneg.mpr Ht) _
  · exact le_rfl

theorem tw (T F : Finset α) (t q : α)
    (ht : t ∈ T) (hq : q ∈ T) (hF : F ⊆ T)
    (htq : t ≠ q) (Ht : t ∉ F) (HQ : q ∉ F)
    (L : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    bm T θ (tC t q F L θ) =
      θ * ∑ j ∈ range L, (F.card.choose j : ℝ) := by
  unfold tC
  rw [bs]
  calc
    (∑ j ∈ range L, bm T θ
        (fun S => ∑ Q ∈ F.powersetCard j,
          if insert t (insert q Q) ⊆ S then (θ⁻¹) ^ (j + 1) else 0)) =
        ∑ j ∈ range L, ∑ Q ∈ F.powersetCard j, θ := by
      apply sum_congr rfl
      intro j _
      rw [bs]
      apply sum_congr rfl
      intro Q hQ
      obtain ⟨Hq, Qc⟩ := mem_powersetCard.mp hQ
      have hqQ : q ∉ Q := fun h => HQ (Hq h)
      have HT : t ∉ insert q Q := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨htq, fun h => Ht (Hq h)⟩
      have HB : insert t (insert q Q) ⊆ T :=
        Finset.insert_subset_iff.mpr ⟨ht,
          Finset.insert_subset_iff.mpr ⟨hq, Hq.trans hF⟩⟩
      calc
        bm T θ
            (fun S => if insert t (insert q Q) ⊆ S then (θ⁻¹) ^ (j + 1) else 0) =
            (θ⁻¹) ^ (j + 1) * bm T θ
              (fun S => if insert t (insert q Q) ⊆ S then 1 else 0) := by
          rw [← BM]
          apply bc
          intro S _
          split_ifs <;> simp
        _ = (θ⁻¹) ^ (j + 1) * θ ^ (j + 2) := by
          rw [Bs HB, Finset.card_insert_of_notMem HT,
            Finset.card_insert_of_notMem hqQ, Qc]
        _ = θ := by
          rw [show j + 2 = (j + 1) + 1 by omega, pow_succ θ (j + 1),
            ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hθ, one_pow, one_mul]
    _ = θ * ∑ j ∈ range L, (F.card.choose j : ℝ) := by
      simp only [sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring

theorem iC (t q : α) (F S : Finset α)
    (L c : ℕ) {θ : ℝ} (Ht : 0 <= θ) (hc : 1 <= c) (hcL : c <= L)
    (ht : t ∈ S) (hq : q ∈ S) (Hr : c - 1 <= (F ∩ S).card) :
    (θ⁻¹) ^ c <= tC t q F L θ S := by
  obtain ⟨Q, hQ⟩ : ((F ∩ S).powersetCard (c - 1)).Nonempty :=
    Finset.powersetCard_nonempty.mpr Hr
  obtain ⟨Hq, Qc⟩ := mem_powersetCard.mp hQ
  have QF : Q ∈ F.powersetCard (c - 1) :=
    mem_powersetCard.mpr ⟨Hq.trans Finset.inter_subset_left, Qc⟩
  have HR : insert t (insert q Q) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨ht, Finset.insert_subset_iff.mpr
      ⟨hq, Hq.trans Finset.inter_subset_right⟩⟩
  have Hn : (θ⁻¹) ^ c <=
      ∑ Q' ∈ F.powersetCard (c - 1),
        if insert t (insert q Q') ⊆ S then (θ⁻¹) ^ ((c - 1) + 1) else 0 := by
    have hn (Q' : Finset α) (_ : Q' ∈ F.powersetCard (c - 1)) :
        0 <= (if insert t (insert q Q') ⊆ S then (θ⁻¹) ^ ((c - 1) + 1) else 0) := by
      split_ifs
      · exact pow_nonneg (inv_nonneg.mpr Ht) _
      · exact le_rfl
    simpa only [if_pos HR, Nat.sub_add_cancel hc] using
      (single_le_sum hn QF)
  unfold tC
  have Hj : c - 1 ∈ range L := mem_range.mpr (by omega)
  refine Hn.trans (single_le_sum
    (f := fun j => ∑ Q' ∈ F.powersetCard j,
      if insert t (insert q Q') ⊆ S then (θ⁻¹) ^ (j + 1) else 0) ?_ Hj)
  intro j _
  apply sum_nonneg
  intro Q' _
  split_ifs
  · exact pow_nonneg (inv_nonneg.mpr Ht) _
  · exact le_rfl

end EN

section AW

variable {G : Type v} [AddCommGroup G] [DecidableEq G]

def aI (A T D : Finset G) : Finset (G × G) :=
  (A.product T).filter (fun i => i.2 - i.1 ∈ D)

def eW (A T D : Finset G) : Finset (G × G × G) :=
  (T.product (aI A T D)).filter (fun i => i.2.1 + i.1 - i.2.2 ∉ A)

theorem mw (A T D : Finset G) (i : G × G × G) :
    i ∈ eW A T D ↔ i.1 ∈ T /\ i.2.1 ∈ A /\ i.2.2 ∈ T /\
      i.2.2 - i.2.1 ∈ D /\ i.2.1 + i.1 - i.2.2 ∉ A := by
  simp only [eW, aI, Finset.product_eq_sprod, mem_filter,
    Finset.mem_product]
  tauto

theorem caI (A T D : Finset G) :
    (aI A T D).card = ∑ u ∈ A, (RG.oS T D u).card := by
  simp only [aI, RG.oS,
    Finset.card_eq_sum_ones, sum_filter, Finset.product_eq_sprod, Finset.sum_product]

theorem Wi (A T D : Finset G) (K : ℕ)
    (hK : ∀ q ∈ T, rC A D q <= K) :
    (eW A T D).card <= K * T.card ^ 2 := by
  calc
    (eW A T D).card <= (T.product (aI A T D)).card :=
      Finset.card_filter_le _ _
    _ = T.card * ∑ u ∈ A, (RG.oS T D u).card := by
      rw [Finset.product_eq_sprod, Finset.card_product, caI]
    _ <= T.card * (T.card * K) :=
      Nat.mul_le_mul_left _ (RG.SU hK)
    _ = K * T.card ^ 2 := by ring

def wR (A T : Finset G) (i : G × G × G) : Finset G :=
  T.filter (fun r => i.2.1 + i.1 - r ∈ A)

def wF (A T : Finset G) (i : G × G × G) : Finset G :=
  wR A T i \ {i.1}

theorem wg (A T D : Finset G) (i : G × G × G)
    (hi : i ∈ eW A T D) :
    i.1 ∈ T /\ i.2.2 ∈ T /\ wF A T i ⊆ T /\
      i.1 ≠ i.2.2 /\ i.1 ∉ wF A T i /\ i.2.2 ∉ wF A T i := by
  obtain ⟨ht, hu, hq, hD, Hq⟩ := (mw A T D i).mp hi
  have Ht : i.1 ≠ i.2.2 := by
    intro h
    apply Hq
    simpa only [h, add_sub_cancel_right] using hu
  refine ⟨ht, hq, Finset.sdiff_subset.trans (Finset.filter_subset _ _), Ht, ?_, ?_⟩
  · simp [wF]
  · intro h
    exact Hq (mem_filter.mp (mem_sdiff.mp h).1).2

def eo (A T D X : Finset G) : Finset (G × G × G) :=
  (eW A T D).filter (fun i => i.2.1 + i.1 ∉ X)

noncomputable def tO (A T D X : Finset G) (L : ℕ)
    (θ : ℝ) (S : Finset G) : ℝ :=
  ∑ i ∈ eo A T D X,
    tC i.1 i.2.2 (wF A T i) L θ S

theorem tN (A T D X : Finset G) (L : ℕ)
    {θ : ℝ} (Ht : 0 <= θ) (S : Finset G) :
    0 <= tO A T D X L θ S := by
  exact sum_nonneg (fun i _ => tn _ _ _ _ Ht S)

theorem wI (A T D : Finset G) (i : G × G × G)
    (hi : i ∈ eW A T D) (M : ℕ)
    (hM : rC A T (i.2.1 + i.1) <= M) :
    (wF A T i).card <= M - 1 := by
  have Ht : i.1 ∈ wR A T i := by
    obtain ⟨ht, hu, hq, hD, Hq⟩ := (mw A T D i).mp hi
    exact mem_filter.mpr ⟨ht, by simpa only [add_sub_cancel_right] using hu⟩
  have Hr := Finset.card_sdiff_add_card_eq_card
    (Finset.singleton_subset_iff.mpr Ht)
  change (wR A T i).card <= M at hM
  change (wR A T i \ {i.1}).card <= M - 1
  simp only [Finset.card_singleton] at Hr
  omega

theorem Ou (A T D X : Finset G) (L K M : ℕ)
    {θ : ℝ} (Ht : 0 < θ)
    (hK : ∀ q ∈ T, rC A D q <= K)
    (hM : ∀ x : G, x ∉ X -> rC A T x <= M) :
    bm T θ (tO A T D X L θ) <=
      (K : ℝ) * (T.card : ℝ) ^ 2 * θ *
        ∑ j ∈ range L, ((M - 1).choose j : ℝ) := by
  unfold tO
  rw [bs]
  have HT : 0 <= θ * ∑ j ∈ range L, ((M - 1).choose j : ℝ) :=
    mul_nonneg Ht.le (sum_nonneg (fun j _ => Nat.cast_nonneg _))
  calc
    (∑ i ∈ eo A T D X,
        bm T θ (tC i.1 i.2.2 (wF A T i) L θ))
        <= ∑ _i ∈ eo A T D X,
          θ * ∑ j ∈ range L, ((M - 1).choose j : ℝ) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi, hx⟩ := mem_filter.mp hi
      obtain ⟨ht, hq, hF, HQ, htF, Hq⟩ := wg A T D i hi
      rw [tw T (wF A T i) i.1 i.2.2 ht hq hF HQ htF Hq
        L (ne_of_gt Ht)]
      apply mul_le_mul_of_nonneg_left _ Ht.le
      apply sum_le_sum
      intro j _
      exact_mod_cast Nat.choose_le_choose j (wI A T D i hi M
        (hM _ hx))
    _ = ((eo A T D X).card : ℝ) *
        (θ * ∑ j ∈ range L, ((M - 1).choose j : ℝ)) := by
      simp only [sum_const, nsmul_eq_mul]
    _ <= ((K * T.card ^ 2 : ℕ) : ℝ) *
        (θ * ∑ j ∈ range L, ((M - 1).choose j : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ HT
      exact_mod_cast (Finset.card_filter_le _ _).trans (Wi A T D K hK)
    _ = _ := by push_cast; ring

end AW

section dc

variable {G : Type v} [AddCommGroup G] [DecidableEq G] [Fintype G]

open DP SM

theorem eeW (A E0 T S D : Finset G) (hS : S ⊆ T)
    (x : G) (hx : x ∈ eT (D, E0, pI A E0 S D, S)) :
    ∃ i ∈ eW (A \ E0) T D,
      i.2.1 + i.1 = x /\ i.1 ∈ S /\ i.2.2 ∈ S /\
      sC (D, E0, pI A E0 S D, S) x - 1 <=
        (wF (A \ E0) T i ∩ S).card := by
  classical
  let d := (D, E0, pI A E0 S D, S)
  obtain ⟨t, ht, q, hq, hD, hnot⟩ := (mem_filter.mp hx).2
  have Ht : t ∈ S := ((mf d x t).mp ht).1
  have htu : x - t ∈ A \ E0 := by
    have h := ((mf d x t).mp ht).2
    rw [Si] at h
    exact (mem_inter.mp h).1
  have Hq : x - q ∉ A \ E0 := by
    intro Hq
    apply hnot
    rw [Si]
    refine mem_inter.mpr ⟨Hq, ?_⟩
    exact Finset.mem_sub.mpr ⟨t, Ht, q - (x - t), hD, by abel⟩
  let i : G × G × G := (t, x - t, q)
  have hi : i ∈ eW (A \ E0) T D := by
    apply (mw _ _ _ _).mpr
    refine ⟨hS Ht, htu, hS hq, hD, ?_⟩
    simpa only [i, sub_add_cancel] using Hq
  refine ⟨i, hi, by simp [i], Ht, hq, ?_⟩
  have HB : Fs d x \ {t} ⊆ wF (A \ E0) T i ∩ S := by
    intro r hr
    obtain ⟨hrF, HT⟩ := mem_sdiff.mp hr
    obtain ⟨hrS, HR⟩ := (mf d x r).mp hrF
    rw [Si] at HR
    refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨?_, HT⟩, hrS⟩
    apply mem_filter.mpr
    exact ⟨hS hrS, by simpa only [i, sub_add_cancel] using (mem_inter.mp HR).1⟩
  have Hr := Finset.card_sdiff_add_card_eq_card
    (Finset.singleton_subset_iff.mpr ht)
  rw [Finset.card_singleton, cf] at Hr
  change (Fs d x \ {t}).card + 1 = sC d x at Hr
  have hle := Finset.card_le_card HB
  change sC d x - 1 <= _
  omega

theorem aO
    (A E0 T S D X : Finset G) (hS : S ⊆ T) (L : ℕ) {θ : ℝ} (Ht : 0 <= θ) :
    (∑ x ∈ eT (D, E0, pI A E0 S D, S) \ X,
      if sC (D, E0, pI A E0 S D, S) x <= L then
        (θ⁻¹) ^ sC (D, E0, pI A E0 S D, S) x else 0) <=
      tO (A \ E0) T D X L θ S := by
  classical
  let d := (D, E0, pI A E0 S D, S)
  let I := eo (A \ E0) T D X
  let w : G × G × G -> ℝ := fun i =>
    tC i.1 i.2.2 (wF (A \ E0) T i) L θ S
  have hw (i : G × G × G) : 0 <= w i := tn _ _ _ _ Ht S
  change (∑ x ∈ eT d \ X,
    if sC d x <= L then (θ⁻¹) ^ sC d x else 0) <= ∑ i ∈ I, w i
  calc
    _ <= ∑ x ∈ eT d \ X, ∑ i ∈ I with i.2.1 + i.1 = x, w i := by
      apply sum_le_sum
      intro x hx
      obtain ⟨HX, hxX⟩ := mem_sdiff.mp hx
      by_cases hcL : sC d x <= L
      · rw [if_pos hcL]
        obtain ⟨i, hi, Hx, ht, hq, Hr⟩ :=
          eeW A E0 T S D hS x HX
        have hiI : i ∈ I := mem_filter.mpr ⟨hi, by simpa only [Hx] using hxX⟩
        have Hy : (θ⁻¹) ^ sC d x <= w i :=
          iC _ _ _ _ _ _ Ht
            (eH d x HX) hcL ht hq Hr
        exact Hy.trans (single_le_sum (fun i _ => hw i)
          (mem_filter.mpr ⟨hiI, Hx⟩))
      · rw [if_neg hcL]
        exact sum_nonneg (fun i _ => hw i)
    _ <= _ := Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg
      (fun _ _ => sum_nonneg (fun i _ => hw i))

end dc

end GS.SE

end

end

end
section
namespace GC
open Filter Topology gp gs GS
open rb SI
noncomputable section

theorem tP {k : ℕ} (d : ℕ) {L : ℕ} (hL : 2 <= L) (hk : 1 <= k) :
    0 < rt d L k := by
  have hm := zero_lt_one.trans_le (Mo hL hk)
  have Hk : (0:ℝ) < k := by exact_mod_cast hk
  unfold rt ro
  positivity

theorem du {d L k h r : ℕ} (hL : 2 <= L) (hk : 1 <= k) (hh : h <= L) (hr : r <= h) :
    rB (d*k) (oC k) (cC k) (M L k) h (theta L k) r <=
      (d+L+1:ℕ)*(k:ℝ)*(M L k:ℝ)^L := by
  let m := M L k
  let x := (k:ℝ)^(3/4:ℝ)
  have Hk : (1:ℝ) <= k := by exact_mod_cast hk
  have HK : (0:ℝ) < k := zero_lt_one.trans_le Hk
  have hx : 1 <= x := Real.one_le_rpow Hk (by norm_num)
  have hq : (oC k:ℝ) <= x := Nat.floor_le (by positivity)
  have hj : (cC k:ℝ) <= x := (Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le Hk (by norm_num : (1/16:ℝ) <= 3/4))
  have hm : (1:ℝ) <= m := Mo hL hk
  have hc (s i : ℕ) (hi : i <= L) : ((m-s).choose i : ℝ) <= (m:ℝ)^L := by
    exact_mod_cast (Nat.choose_le_pow (m-s) i).trans ((Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans
      (Nat.pow_le_pow_right (by exact_mod_cast hm) hi))
  unfold rB Rb
  by_cases hr0 : r=0
  · subst r
    simp only [pow_zero, inv_one, one_mul, if_true, Nat.cast_mul]
    gcongr
    · exact_mod_cast (show d <= d+L+1 by omega)
    · exact hc _ _ (by omega)
  simp only [if_neg hr0, if_pos hr, Nat.cast_add, Nat.cast_mul]
  have HT : ((theta L k)^r)⁻¹ <= (k:ℝ)^(1/4:ℝ) := by
    rw [theta, ← Real.rpow_mul_natCast HK.le, ← Real.rpow_neg HK.le]
    apply Real.rpow_le_rpow_of_exponent_le Hk
    have := mul_le_mul_of_nonneg_left (show (r:ℝ) <= L by exact_mod_cast hr.trans hh) (gT hL).sT.le
    linarith [su hL]
  have Ht : ((if r < h then (if r = 1 then oC k else cC k) *
      (m - (r+1)).choose (h-(r+1)) else 0 : ℕ):ℝ) <= x*(m:ℝ)^L := by
    by_cases Hr : r < h
    · rw [if_pos Hr,Nat.cast_mul]
      apply mul_le_mul _ (hc _ _ (by omega)) (Nat.cast_nonneg _) (zero_le_one.trans hx)
      split_ifs <;> assumption
    · rw [if_neg Hr,Nat.cast_zero]
      exact mul_nonneg (zero_le_one.trans hx) (by positivity)
  have Hx : (r:ℝ) <= L*x := by
    exact (show (r:ℝ) <= L by exact_mod_cast hr.trans hh).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hx)
  have HR : (k:ℝ)^(1/4:ℝ) * x = k := by
    dsimp [x]
    rw [← Real.rpow_add HK]
    norm_num
  calc
    _ <= (k:ℝ)^(1/4:ℝ) * (L*x*(m:ℝ)^L + x*(m:ℝ)^L) := by
      apply mul_le_mul HT (add_le_add (mul_le_mul Hx (hc _ _ (by omega))
        (Nat.cast_nonneg _) (by positivity)) Ht) (by positivity) (by positivity)
    _ = ((L:ℝ)+1)*((k:ℝ)^(1/4:ℝ)*x)*(m:ℝ)^L := by ring
    _ <= _ := by rw [HR]; push_cast; gcongr; linarith

theorem Ib (d : ℕ) {L k : ℕ} (hL : 2 <= L) (hk : 1 <= k) :
    ib L (M L k) (oC k) (cC k) (d*k) (moment L)
      (theta L k) 2 (fun _ => rt d L k) <= (L:ℝ) * ((M L k:ℝ)⁻¹)^(moment L) := by
  have hm := zero_lt_one.trans_le (Mo hL hk)
  have Hk : (0:ℝ) < k := by exact_mod_cast hk
  have ht := tP d hL hk
  unfold ib
  calc
    _ <= ∑ _j ∈ Finset.range L, ((M L k:ℝ)⁻¹)^(moment L) := by
      apply Finset.sum_le_sum
      intro j hj
      have Hj : j+1 <= L := Finset.mem_range.mp hj
      have nonneg (r : ℕ) := RS.rn (d*k) (oC k) (cC k) (M L k)
        (j+1) r (Real.rpow_nonneg (Nat.cast_nonneg k) (-es L))
      apply pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun r _ =>
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (nonneg r))) ht.le)
      apply (div_le_iff₀ ht).2
      calc
        _ <= ∑ _r ∈ Finset.range (j+1+1), (2:ℝ)^(L*moment L) *
            (2*((d+L+1:ℕ)*(k:ℝ)*(M L k:ℝ)^L)) := by
          apply Finset.sum_le_sum
          intro r hr
          have hch : (((j+1)*moment L).choose r : ℝ) <= (2:ℝ)^(L*moment L) := by
            exact_mod_cast (Nat.choose_le_two_pow _ _).trans
              (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ Hj))
          have Hr := du (d:=d) (k:=k) hL hk Hj (show r <= j+1 from Nat.le_of_lt_succ (Finset.mem_range.mp hr))
          have hn := RS.rn (d*k) (oC k) (cC k) (M L k)
            (j+1) r (Real.rpow_nonneg (Nat.cast_nonneg k) (-es L))
          exact mul_le_mul hch (mul_le_mul_of_nonneg_left Hr (by norm_num)) (by positivity) (by positivity)
        _ <= ((L+1:ℕ):ℝ) * ((2:ℝ)^(L*moment L) * (2*((d+L+1:ℕ)*(k:ℝ)*(M L k:ℝ)^L))) := by
          simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
          gcongr
        _ = _ := by unfold rt ro; rw [pow_succ]; field_simp
    _ = _ := by simp

theorem EI (d : ℕ) {L : ℕ} (hL : 2 <= L) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)*ib L (M L k) (oC k) (cC k)
      (d*k) (moment L) (theta L k) 2 (fun _ => rt d L k) <= 1/10 := by
  have hα := (gT hL).aP
  have hz : 1 < alpha L * moment L := by
    have h := Nat.le_ceil (2 / alpha L)
    have hh := (div_le_iff₀ hα).mp h
    unfold moment; push_cast; linarith
  have he := ((oo.mul (po (-alpha L * moment L))).scale L).small
    (b := 0) (by linarith) (c := 1/10) (by norm_num)
  filter_upwards [he,eventually_ge_atTop 1] with k h hk
  have hp := Real.rpow_pos_of_pos (by exact_mod_cast hk : (0:ℝ)<k) (alpha L)
  have hinv := (inv_le_inv₀ (hp.trans_le (Mb hL hk).1) hp).2 (Mb hL hk).1
  rw [Real.rpow_zero,mul_one,Real.rpow_mul_natCast (Nat.cast_nonneg k),Real.rpow_neg (Nat.cast_nonneg k)] at h
  calc
    _ <= (k:ℝ) * (L * ((M L k : ℝ)⁻¹) ^ moment L) := mul_le_mul_of_nonneg_left (Ib d hL hk) (Nat.cast_nonneg _)
    _ <= (k:ℝ) * (L * (((k:ℝ)^alpha L)⁻¹) ^ moment L) := by gcongr
    _ <= _ := by linarith

end
end GC

end

section
open Finset (mem_filter mem_range sum_congr)
section
section

namespace GS.SA

open scoped BigOperators Pointwise

open DP SM SP OG

universe u v

section ZW

variable {α : Type u} {ι : Type v}

theorem SF (I : Finset ι) (p : ι -> Prop)
    [DecidablePred p] (f : ι -> ℝ)
    (hzero : ∀ i ∈ I, ¬ p i -> f i = 0) :
    (∑ i ∈ I.filter p, f i) = ∑ i ∈ I, f i := by
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro i hi
  by_cases hp : p i
  · simp only [if_pos hp]
  · simp only [if_neg hp, hzero i hi hp]

theorem FI (I : Finset ι) (support : ι -> Finset α)
    (weight : ι -> ℝ) (p : ι -> Prop) [DecidablePred p]
    (hzero : ∀ i ∈ I, ¬ p i -> weight i = 0) (B : Finset α) :
    cS (I.filter p) support weight B = cS I support weight B := by
  classical
  unfold cS
  apply SF
  intro i hi hp
  rw [hzero i hi hp]
  simp

theorem Wo [DecidableEq α]
    (I : Finset ι) (support : ι -> Finset α) (weight : ι -> ℝ)
    (p : ι -> Prop) [DecidablePred p]
    (hzero : ∀ i ∈ I, ¬ p i -> weight i = 0) (ρ : ℝ) :
    WC.wO (I.filter p) support weight ρ =
      WC.wO I support weight ρ := by
  classical
  rw [WC.wS, WC.wS]
  calc
    _ = ∑ i ∈ I.filter p, ∑ j ∈ I,
        if Disjoint (support i) (support j) then 0 else
          weight i * weight j * ρ ^ (support i ∪ support j).card := by
      apply sum_congr rfl
      intro i hi
      apply SF
      intro j hj hp
      rw [hzero j hj hp]
      simp
    _ = _ := by
      apply SF
      intro i hi hp
      rw [hzero i hi hp]
      simp

end ZW

section At

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem Fd
    (d : SD G) :
    Disjoint (ss d) (sU d) :=
  Finset.disjoint_of_subset_left Finset.sdiff_subset
    (pU Finset.univ d.2.2.1 (sF d))

theorem pw (a : ℕ -> ℝ) (θ : ℝ)
    (d : SD G) (X : Finset G)
    (i : G × Finset G) (hi : i.1 ∈ X) : pW a θ d X i = 0 := by
  simp [pW, sw, Finset.mem_union_left _ hi]

theorem nM (a : ℕ -> ℝ) (θ : ℝ)
    (d : SD G) (X : Finset G)
    (i : G × Finset G) (hi : i.1 ∈ X) : nW a θ d X i = 0 := by
  simp [nW, sw, Finset.mem_union_left _ hi]

theorem CK (L : ℕ)
    (d : SD G)
    (weight : G × Finset G -> ℝ) (B : Finset G) :
    cS (nL d L) Prod.snd weight B =
      ∑ b ∈ pB L,
        cS (pL d L b.1 b.2) Prod.snd weight B := by
  classical
  let f : G × Finset G -> ℕ × ℕ := fun i => (sC d i.1, i.2.card)
  have hma : ∀ i ∈ nL d L, f i ∈ pB L := by
    intro i hi
    obtain ⟨hU, Hr, hpo, hbound⟩ := (mn d L i).mp hi
    apply (mb L (f i)).mpr
    dsimp [f]
    exact ⟨mem_range.mpr (by omega), mem_range.mpr (by omega), hpo, hbound⟩
  have hf (b : ℕ × ℕ) :
      (nL d L).filter (fun i => f i = b) =
        pL d L b.1 b.2 := by
    ext i
    simp [f, pL, Prod.ext_iff]
  unfold cS
  rw [← Finset.sum_fiberwise_of_maps_to hma]
  apply sum_congr rfl
  intro b hb
  rw [hf]

theorem oL (L c j : ℕ)
    (d : SD G) (X : Finset G)
    (i : G × Finset G)
    (hi : i ∈ (pL d L c j).filter (fun i => i.1 ∉ X)) :
    i.1 ∈ (Finset.univ \ X) /\ rC (ss d) d.2.2.2 i.1 = c /\
      i.2 ⊆ sU d /\ mS i.1 i.2 ⊆ d.2.2.2 /\ i.2.card = j := by
  obtain ⟨Hk, Hx⟩ := mem_filter.mp hi
  obtain ⟨HB, hc, hj⟩ := mem_filter.mp Hk
  exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Hx⟩, hc,
    LS d L i HB, LM d L i HB, hj⟩

theorem Bg (A T X : Finset G) (k L c j : ℕ)
    (d : SD G)
    (weight : G × Finset G -> ℝ)
    (hPA : ss d ⊆ A) (Ht : d.2.2.2 ⊆ T)
    (hn : k - d.2.2.1.card <= (sU d).card)
    {θ K Rx M : ℝ} (hθ : 0 <= θ) (hK : 0 <= K)
    (Hx : ((k - d.2.2.1.card : ℕ) : ℝ) / ((sU d).card : ℝ) <= Rx)
    (hzero : ∀ i, i.1 ∈ X -> weight i = 0)
    (Hw : ∀ i ∈ pL d L c j,
      0 <= weight i /\ weight i <= K / θ ^ (c + j))
    (HR : mM A T (Finset.univ \ X) c j θ K Rx d.2.2.2 <= M) :
    uM (sP k d)
      (cS (pL d L c j) Prod.snd weight) <= M := by
  classical
  let I := (pL d L c j).filter (fun i => i.1 ∉ X)
  have Hv : cS I Prod.snd weight =
      cS (pL d L c j) Prod.snd weight := by
    funext B
    apply FI
    intro i hi Hk
    exact hzero i (Classical.not_not.mp Hk)
  have HB := oL L c j d X
  have Hr := ag A T (Finset.univ \ X)
    (ss d) (sU d) d.2.2.2 c j hPA Ht
    (Fd d) I weight hθ hK
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) Hx
    HB (fun i hi => (Hw i (mem_filter.mp hi).1).2) HR
  rw [← Hv]
  exact (WC.eB
    (sU d) (k - d.2.2.1.card) hn I Prod.snd weight
    (fun i hi => (HB i hi).2.2.1)
    (fun i hi => (Hw i (mem_filter.mp hi).1).1)).trans Hr

theorem BG (A T X : Finset G) (k L c j : ℕ)
    (d : SD G)
    (weight : G × Finset G -> ℝ)
    (hPA : ss d ⊆ A) (Ht : d.2.2.2 ⊆ T)
    {θ K Rx D : ℝ} (hθ : 0 <= θ) (hK : 0 <= K)
    (Hx : ((k - d.2.2.1.card : ℕ) : ℝ) / ((sU d).card : ℝ) <= Rx)
    (hzero : ∀ i, i.1 ∈ X -> weight i = 0)
    (Hw : ∀ i ∈ pL d L c j,
      0 <= weight i /\ weight i <= K / θ ^ (c + j))
    (Hr : oM A T (Finset.univ \ X) c j θ K Rx d.2.2.2 <= D) :
    WC.wO (pL d L c j) Prod.snd weight
      (((k - d.2.2.1.card : ℕ) : ℝ) / ((sU d).card : ℝ)) <= D := by
  classical
  let I := (pL d L c j).filter (fun i => i.1 ∉ X)
  have HR : WC.wO I Prod.snd weight
      (((k - d.2.2.1.card : ℕ) : ℝ) / ((sU d).card : ℝ)) =
      WC.wO (pL d L c j) Prod.snd weight
        (((k - d.2.2.1.card : ℕ) : ℝ) / ((sU d).card : ℝ)) := by
    apply Wo
    intro i hi Hk
    exact hzero i (Classical.not_not.mp Hk)
  rw [← HR]
  exact aG A T (Finset.univ \ X)
    (ss d) (sU d) d.2.2.2 c j hPA Ht
    (Fd d) I weight hθ hK
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) Hx
    (oL L c j d X)
    (fun i hi => Hw i (mem_filter.mp hi).1) Hr

theorem PL (k L : ℕ)
    (d : SD G)
    (weight : G × Finset G -> ℝ) {M : ℝ} (hM : 0 <= M)
    (HB : ∀ b ∈ pB L,
      uM (sP k d)
        (cS (pL d L b.1 b.2) Prod.snd weight) <= M) :
    uM (sP k d) (cS (nL d L) Prod.snd weight) <=
      (((L + 1) ^ 2 : ℕ) : ℝ) * M := by
  change uM (sP k d)
    (fun B => cS (nL d L) Prod.snd weight B) <= _
  simp_rw [CK]
  rw [Us]
  calc
    _ <= ∑ _b ∈ pB L, M := Finset.sum_le_sum HB
    _ = ((pB L).card : ℝ) * M := by simp
    _ <= _ := mul_le_mul_of_nonneg_right (by exact_mod_cast pl L) hM

theorem Og
    (a : ℕ -> ℝ) (A T X : Finset G) (k L : ℕ)
    (d : SD G)
    (hPA : ss d ⊆ A) (Ht : d.2.2.2 ⊆ T)
    (hn : k - d.2.2.1.card <= (sU d).card)
    {θ K Rx M D : ℝ} (hθ : 0 <= θ) (hK : 0 <= K) (hM : 0 <= M)
    (Hx : ((k - d.2.2.1.card : ℕ) : ℝ) / ((sU d).card : ℝ) <= Rx)
    (hco : ∀ c j : ℕ, c + j <= L ->
      |PS.Sc a θ c j| <= K / θ ^ (c + j))
    (Hr : ∀ b ∈ pB L,
      mM A T (Finset.univ \ X) b.1 b.2 θ K Rx d.2.2.2 <= M /\
      oM A T (Finset.univ \ X) b.1 b.2 θ K Rx d.2.2.2 <= D) :
    oG a k L θ ((((L + 1) ^ 2 : ℕ) : ℝ) * M) D d X := by
  classical
  have Hw (c j : ℕ) (Hj : c + j <= L)
      (i : G × Finset G) (hi : i ∈ pL d L c j) :
      0 <= pW a θ d X i /\ pW a θ d X i <= K / θ ^ (c + j) := by
    obtain ⟨HB, hc, hj⟩ := mem_filter.mp hi
    refine ⟨Pn a θ d X i, ?_⟩
    apply (Pw a θ d X i).trans
    rw [hc, hj]
    exact hco c j Hj
  have Hn (c j : ℕ) (Hj : c + j <= L)
      (i : G × Finset G) (hi : i ∈ pL d L c j) :
      0 <= nW a θ d X i /\ nW a θ d X i <= K / θ ^ (c + j) := by
    obtain ⟨HB, hc, hj⟩ := mem_filter.mp hi
    refine ⟨nn a θ d X i, ?_⟩
    apply (Nw a θ d X i).trans
    rw [hc, hj]
    exact hco c j Hj
  refine ⟨?_, ?_, ?_⟩
  · apply PL k L d (pW a θ d X) hM
    intro b hb
    exact Bg A T X k L b.1 b.2 d (pW a θ d X)
      hPA Ht hn hθ hK Hx (pw a θ d X)
      (Hw b.1 b.2 ((mb L b).mp hb).2.2.2) (Hr b hb).1
  · apply PL k L d (nW a θ d X) hM
    intro b hb
    exact Bg A T X k L b.1 b.2 d (nW a θ d X)
      hPA Ht hn hθ hK Hx (nM a θ d X)
      (Hn b.1 b.2 ((mb L b).mp hb).2.2.2) (Hr b hb).1
  · intro c hc j hj HJ Hj
    have hb : (c, j) ∈ pB L :=
      (mb L (c, j)).mpr ⟨hc, hj, HJ, Hj⟩
    exact BG A T X k L c j d (pW a θ d X)
      hPA Ht hθ hK Hx (pw a θ d X)
      (Hw c j Hj) (Hr (c, j) hb).2

end At

end GS.SA

end

end

end
section
namespace GC
open gp gs GS GS.OG
open SM Filter
noncomputable section

def dC (d : ℕ) : ℝ := 2*d+1
def collision (d L : ℕ) : ℝ := L*(d:ℝ)^2 + 2*(L:ℝ)^2*d + 4*(2*(L:ℝ)^2+1)
def Pm (d L : ℕ) := aM L * dC d ^ L
def mC (d L : ℕ) := (blocks L : ℝ) * Pm d L
def oc (d L : ℕ) := (aM L)^2 * (2:ℝ)^L *
  ((L+1:ℕ) * dC d ^ (2*L)) * (4*(L:ℝ)*d + collision d L)

theorem pe (d L : ℕ) : 0 < Pm d L := by unfold Pm aM dC; positivity
theorem OP (d L : ℕ) : 0 < oc d L := by
  unfold oc collision dC aM
  positivity

theorem ga {L : ℕ} (hL : 2 <= L) :
    ∀ᶠ k : ℕ in atTop, ((theta L k)⁻¹)^(2*L) * ((cC k : ℝ)+1) <= k := by
  have h := ((iO L).pow (2*L)).mul
    ((fo (1/16)).add ((cco 1).raise (by norm_num : (0:ℝ) <= 1/16)))
  simpa only [Real.rpow_one,one_mul,cC] using
    h.small (b := 1) (by push_cast; linarith [su hL]) (c := 1) zero_lt_one

theorem bk (d L k p a z m J c j : ℕ) (θ : ℝ)
    (hk : 0 < k) (ha : a <= k) (hz : z <= p) (hp : p <= 4*k^2) (hm : m <= d*k)
    (hM : (1:ℝ) <= M L k) (Hj : c+j <= L) (Ht : 0 < θ) (hT1 : θ <= 1)
    (hgate : (θ⁻¹)^(2*L)*((J:ℝ)+1) <= k) :
    (z:ℝ) * (M L k:ℝ)^c * aM L * ((m:ℝ)*(2/k))^j <=
        Pm d L * p * (M L k : ℝ)^L /\
    Ob a z m c j (M L k) J θ (aM L) (2/k) <=
        oc d L * (k:ℝ)^3 * (M L k : ℝ)^(2*L) := by
  have Hk : (0:ℝ) < k := by exact_mod_cast hk
  have hm' : (m:ℝ) <= d*(k:ℝ) := by exact_mod_cast hm
  have hz' : (z:ℝ) <= 4*(k:ℝ)^2 := by exact_mod_cast hz.trans hp
  have ha' : (a:ℝ) <= k := by exact_mod_cast ha
  have HJ : (j:ℝ) <= L := by exact_mod_cast (show j <= L by omega)
  have hD : (1:ℝ) <= dC d := by unfold dC; linarith [Nat.cast_nonneg d (α:=ℝ)]
  have Hr : (m:ℝ)*(2/k) <= dC d := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ Hk).2
    unfold dC
    nlinarith
  have Hn {i n : ℕ} (HN : i <= n) :
      ((m:ℝ)*(2/k))^i <= dC d ^ n :=
    (pow_le_pow_left₀ (by positivity) Hr i).trans (pow_le_pow_right₀ hD HN)
  constructor
  · calc
      _ <= (p:ℝ) * (M L k:ℝ)^L * aM L * dC d ^ L := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul (by exact_mod_cast hz) (pow_le_pow_right₀ hM (by omega)) (by positivity)
            (Nat.cast_nonneg p)) (by positivity)) (Hn (by omega)) (by positivity) (by positivity)
      _ = _ := by unfold Pm; ring
  have hs : (∑ u ∈ Finset.Icc 1 j, ((m:ℝ)*(2/k))^(2*j-u)) <=
      ((L+1:ℕ):ℝ)*dC d^(2*L) := by
    calc
      _ <= ∑ _u ∈ Finset.Icc 1 j, dC d^(2*L) :=
        Finset.sum_le_sum fun u _ => Hn (by omega)
      _ <= _ := by
        simp only [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j <= L+1 by omega)) (by positivity)
  have hco : (j:ℝ)*(m:ℝ)^2*J + 2*(j:ℝ)^2*a*m + (2*(j:ℝ)^2+1)*z <=
      collision d L*(k:ℝ)^2*((J:ℝ)+1) := by
    calc
      _ <= (L:ℝ)*(d*(k:ℝ))^2*J + 2*(L:ℝ)^2*k*(d*(k:ℝ)) +
          (2*(L:ℝ)^2+1)*(4*(k:ℝ)^2) := by gcongr
      _ <= _ := by rw [← sub_nonneg]; unfold collision; ring_nf; positivity
  have hinv : 1 <= θ⁻¹ := (one_le_inv₀ Ht).mpr hT1
  have hci : (θ^(c+j))⁻¹^2*((J:ℝ)+1) <= k := by
    rw [← inv_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hinv (by omega)) (by positivity)).trans hgate
  have HB : (j:ℝ)*z*m + (θ^(c+j))⁻¹^2 *
      ((j:ℝ)*(m:ℝ)^2*J + 2*(j:ℝ)^2*a*m + (2*(j:ℝ)^2+1)*z) <=
      (4*(L:ℝ)*d + collision d L)*(k:ℝ)^3 := by
    calc
      _ <= (L:ℝ)*(4*(k:ℝ)^2)*(d*(k:ℝ)) +
          (θ^(c+j))⁻¹^2*(collision d L*(k:ℝ)^2*((J:ℝ)+1)) := by gcongr
      _ = (L:ℝ)*(4*(k:ℝ)^2)*(d*(k:ℝ)) +
          collision d L*(k:ℝ)^2*((θ^(c+j))⁻¹^2*((J:ℝ)+1)) := by ring
      _ <= (L:ℝ)*(4*(k:ℝ)^2)*(d*(k:ℝ)) + collision d L*(k:ℝ)^2*k := by
        have hcc : 0 <= collision d L := by unfold collision; positivity
        gcongr
      _ = _ := by ring
  unfold Ob
  calc
    _ <= (aM L)^2 * (M L k:ℝ)^(2*L) * (2:ℝ)^L *
        (((L+1:ℕ):ℝ)*dC d^(2*L)) * ((4*(L:ℝ)*d + collision d L)*(k:ℝ)^3) := by
      have hnn : 0 <= ∑ u ∈ Finset.Icc 1 j, ((m:ℝ)*(2/k))^(2*j-u) := Finset.sum_nonneg fun _ _ => by positivity
      gcongr
      all_goals first | omega | norm_num
    _ = _ := by unfold oc; ring

end
end GC

end

section
namespace GC
open gp gs GS
open DP HC PS SM Cm
open scoped Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem MR (d : ℕ) : 0 < mr d := Scalar.bP (Scalar.bg d)

theorem rN (d : ℕ) : 0 < Rw d := by
  unfold Rw aC
  positivity

theorem mmp {d k J : ℕ} {θ : ℝ} (A E S D T X : Finset G)
    (Ht : S ⊆ T) (hJ : CM.NB A J)
    (Hn : ∀ x, rC (A \ E) D x <= 5)
    (cal : BC d k θ (D,E,pI A E S D,S))
    (Hx : eO (D,E,pI A E S D,S) X (degree d) θ <=
      mr d * Fintype.card G / (16 * Rw d))
    (HN : (X.card : ℝ) + (T.card * 5 * (1 + D.card * J) : ℕ) +
      5 * (S.card : ℝ)^2 <= (Fintype.card G : ℝ)/4)
    (Hk : iB (coeff d) (degree d) θ *
      ((X.card : ℝ) + (T.card * 5 * (1 + D.card * J) : ℕ)) <=
      mr d * Fintype.card G / 16) :
    mr d * Fintype.card G / 4 <= uM (sP k (D,E,pI A E S D,S))
      (mP (coeff d) (degree d) θ (iB (coeff d) (degree d) θ)
        (D,E,pI A E S D,S) X) := by
  classical
  let t := (D,E,pI A E S D,S)
  have HB := Scalar.ao (d := d+1) (dg d).2.1.pos
  have hba := Fp.cbT A E S T D Ht (fun x _ => Hn x) hJ
  have hm : ((X ∪ bT t).card : ℝ) <=
      (X.card : ℝ) + (T.card * 5 * (1 + D.card * J) : ℕ) := by
    exact_mod_cast (Finset.card_union_le X (bT t)).trans (Nat.add_le_add_left hba X.card)
  have hf : (ss t).card <= 5 * S.card := by
    rw [show ss t = (A \ E) ∩ (S - D) from Si ..]
    calc
      _ <= _ := CD (A \ E) S D
      _ <= ∑ _x ∈ S, 5 := Finset.sum_le_sum fun x _ => Hn x
      _ = _ := by simp [Nat.mul_comm]
  have hf' : ((fT t).card : ℝ) <= 5 * (S.card : ℝ)^2 := by
    rw [pow_two, ← mul_assoc]
    exact_mod_cast (Fp.cft t).trans (Nat.mul_le_mul_right S.card hf)
  have hid (x : G) (c : ℕ) : iM d k c θ t x =
      pM (coeff d) (degree d) θ c (sU t).card
        (k-t.2.2.1.card) (rI t x).card :=
    uI _ _ _ _ _ _ _ (Rf ..) cal.slice.nv
  apply mq (coeff d) k (degree d) _ t X HB (MR d).le
    cal.slice.nv cal.slice.theta_pos cal.slice.tl
    (by exact_mod_cast Nat.le_add_left 1 d : (1:ℝ) <= (d+1 : ℕ)) cal.parameter
  · intro x hx he
    rw [← hid]
    have hp := Fp.Ei A E S D x
      (fun h => (Finset.mem_union.mp h).elim (fun hb => hx (Finset.mem_union_right X hb)) he)
    exact le_trans (by split_ifs <;> first | exact div_nonneg (MR d).le (by norm_num) | rfl)
      (cal.EV x hp)
  · intro x hx
    rw [← hid, hx]
    exact cal.zr x
  · exact (add_le_add hm hf').trans HN
  · have he := (le_div_iff₀ (mul_pos (by norm_num) (rN d))).mp Hx
    have hb := (mul_le_mul_of_nonneg_left hm (In (coeff d) (degree d) θ)).trans Hk
    change _ + Rw d * eO t X (degree d) θ <= _
    linarith

end
end GC

end

section
section

namespace GS.Sz

open scoped BigOperators Classical

open SP PS

universe u

variable {α : Type u} [DecidableEq α]

theorem vL (T : Finset α) {θ : ℝ}
    (hθ : 0 <= θ) (hT1 : θ <= 1) :
    bV T θ (fun S => (S.card : ℝ)) <=
      (T.card : ℝ) * θ * (1 - θ) := by
  have h := Bv T hθ hT1
    (fun S => (S.card : ℝ)) (K := 1) (by
      intro t HT S _hS Ht
      rw [Finset.card_insert_of_notMem Ht, Nat.cast_add, Nat.cast_one]
      norm_num)
  simpa using h

theorem vm (T : Finset α) {θ : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) :
    bV T θ (fun S => (S.card : ℝ)) <= (T.card : ℝ) * θ := by
  calc
    _ <= (T.card : ℝ) * θ * (1 - θ) := vL T Ht hT1
    _ <= (T.card : ℝ) * θ * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Nat.cast_nonneg _) Ht)
    _ = _ := mul_one _

theorem scu (T : Finset α) {θ a m : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) (ha : 0 < a)
    (hm : (T.card : ℝ) * θ <= m) :
    bm T θ (fun S => if m + a < (S.card : ℝ) then 1 else 0) <=
      m / a ^ 2 := by
  have h := SE.Up T Ht hT1 ha
    (fun S => (S.card : ℝ)) (by simpa only [RS.MN] using hm)
  exact h.trans (div_le_div_of_nonneg_right
    ((vm T Ht hT1).trans hm) (sq_nonneg a))

theorem mQ {m : ℝ} (hm : 0 < m) :
    m / (m ^ (3 / 4 : ℝ)) ^ 2 = m ^ (-1 / 2 : ℝ) := by
  have Hq : (m ^ (3 / 4 : ℝ)) ^ 2 = m ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hm.le]
    norm_num
  calc
    _ = m ^ (1 : ℝ) / m ^ (3 / 2 : ℝ) := by rw [Hq, Real.rpow_one]
    _ = m ^ (1 - 3 / 2 : ℝ) := (Real.rpow_sub hm _ _).symm
    _ = _ := by norm_num

theorem scn (T : Finset α) {θ m : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) (hm : 0 < m)
    (Hn : (T.card : ℝ) * θ <= m) :
    bm T θ
      (fun S => if m + m ^ (3 / 4 : ℝ) < (S.card : ℝ) then 1 else 0) <=
        m ^ (-1 / 2 : ℝ) := by
  have h := scu T Ht hT1
    (Real.rpow_pos_of_pos hm (3 / 4 : ℝ)) Hn
  rwa [mQ hm] at h

theorem sCN
    (T : Finset α) {N : ℕ} {θ : ℝ}
    (TN : T.card <= N) (hN : 0 < N) (Ht : 0 < θ) (hT1 : θ <= 1) :
    bm T θ (fun S =>
      if (N : ℝ) * θ + ((N : ℝ) * θ) ^ (3 / 4 : ℝ) < (S.card : ℝ)
      then 1 else 0) <= ((N : ℝ) * θ) ^ (-1 / 2 : ℝ) := by
  apply scn T Ht.le hT1
    (mul_pos (Nat.cast_pos.mpr hN) Ht)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast TN) Ht.le

end GS.Sz

end

end

section
open Finset (mem_sdiff range)
section
section

namespace GS.se

open scoped BigOperators Pointwise Classical

open SP PS SE SI

open DP SM OG

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

noncomputable def fB (a : ℕ -> ℝ) (A T X : Finset G)
    (blocks : Finset (ℕ × ℕ)) (L M Q J KA nR z : ℕ)
    (θ ssM eeC KI KG ρ mmC ooC : ℝ)
    (threshold : ℕ -> ℝ) : ℝ :=
  ((T.card : ℝ) * θ * (1 - θ) *
      ((A.card : ℝ) * (2 * iB a L θ)) ^ 2) / ssM ^ 2 +
    ((nR : ℝ) * θ) ^ (-1 / 2 : ℝ) +
    ((KA : ℝ) * (T.card : ℝ) ^ 2 * θ *
      ∑ j ∈ range L, ((M - 1).choose j : ℝ)) / eeC +
    (A.card : ℝ) * ib L M Q J nR z θ KI threshold +
    (∑ b ∈ blocks,
      ((((Finset.univ \ X).card : ℝ) * (M : ℝ) ^ b.1 * KG *
        ((T.card : ℝ) * ρ) ^ b.2) / mmC +
        Ob A.card (Finset.univ \ X).card T.card
          b.1 b.2 M J θ KG ρ / ooC))

theorem eg
    (a : ℕ -> ℝ) (A E0 T D X : Finset G) (blocks : Finset (ℕ × ℕ))
    (L M Q J KA nR z : ℕ)
    {θ ssE ssM eeC KI KG ρ mmC ooC : ℝ}
    (threshold : ℕ -> ℝ)
    (Ht : 0 < θ) (hT1 : θ <= 1) (hma : 0 < ssM) (hext : 0 < eeC)
    (Hk : 0 <= KI) (Gu : 0 <= KG) (hρ : 0 <= ρ)
    (hhC : 0 < mmC) (Hv : 0 < ooC)
    (hSC : ∀ r : ℕ, Th.Mp a L θ r <=
      (if r = 0 then 1 else 0) + ssE)
    (hE0 : E0 ⊆ A) (hT : T.card <= nR) (hO : 0 < nR)
    (hM : ∀ x : G, x ∉ X -> rC A T x <= M)
    (hQ : ∀ v : G, v ∉ D -> (T.filter (fun s => s - v ∈ A)).card <= Q)
    (hJ : CM.NB A J)
    (hhA : ∀ q ∈ T, rC (A \ E0) D q <= KA)
    (ht : ∀ j ∈ range L, 0 < threshold (j + 1)) (hz : 1 <= z)
    (hsm : fB a A T X blocks L M Q J KA nR z
      θ ssM eeC KI KG ρ mmC ooC threshold < 1) :
    ∃ S ⊆ T,
      fS a L θ A S <=
        (Hs A T).card + ssE * (Fintype.card G : ℝ) + ssM /\
      fS a L θ (A \ E0) S <=
        (Hs A T).card + ssE * (Fintype.card G : ℝ) + ssM +
          (E0.card : ℝ) * (S.card : ℝ) * (2 * iB a L θ) /\
      (S.card : ℝ) <= (nR : ℝ) * θ + ((nR : ℝ) * θ) ^ (3 / 4 : ℝ) /\
      (∑ x ∈ eT (D, E0, pI A E0 S D, S) \ X,
        if sC (D, E0, pI A E0 S D, S) x <= L then
          (θ⁻¹) ^ sC (D, E0, pI A E0 S D, S) x else 0)
          <= eeC /\
      (∀ u ∈ A \ pI A E0 S D,
        MD.ri L θ KI (A \ E0) S X u <=
          ∑ j ∈ range L, threshold (j + 1)) /\
      (∀ b ∈ blocks,
        mM A T (Finset.univ \ X) b.1 b.2 θ KG ρ S <= mmC /\
        oM A T (Finset.univ \ X) b.1 b.2 θ KG ρ S <= ooC) := by
  classical
  let ssC := (Hs A T).card + ssE * (Fintype.card G : ℝ) + ssM
  let SSc := (nR : ℝ) * θ + ((nR : ℝ) * θ) ^ (3 / 4 : ℝ)
  let ia := ∑ j ∈ range L, threshold (j + 1)
  let cha := tO (A \ E0) T D X L θ
  let bd : ℕ -> Finset G -> Prop := fun i S => match i with
    | 0 => ssC < fS a L θ A S
    | 1 => SSc < (S.card : ℝ)
    | 2 => eeC < cha S
    | 3 => ∃ u ∈ A \ E0, u ∉ pI A E0 S D /\
        ia < MD.ri L θ KI A S X u
    | _ => gF A T (Finset.univ \ X) blocks θ KG ρ mmC ooC S
  have Hsc := fSu a L Ht hT1 hma hSC A T
  have hsi := Sz.sCN T hT hO Ht hT1
  have Hn : ∀ x : G, x ∉ X -> rC (A \ E0) T x <= M := by
    intro x hx
    exact (Rm Finset.sdiff_subset (Finset.Subset.refl T) x).trans
      (hM x hx)
  have Hr : bm T θ (fun S => if eeC < cha S then 1 else 0) <=
      ((KA : ℝ) * (T.card : ℝ) ^ 2 * θ *
        ∑ j ∈ range L, ((M - 1).choose j : ℝ)) / eeC := by
    apply (le_div_iff₀ hext).mpr
    have hm := RS.Sm T Ht.le hT1 cha eeC
      (fun S _ => tN _ _ _ _ _ Ht.le S)
    simpa only [mul_comm] using hm.trans
      (Ou (A \ E0) T D X L KA M Ht hhA Hn)
  have hIN := AR threshold hT hM hQ hJ
    Ht hT1 Hk ht hz (E0 := E0)
  have hfg := gl A T (Finset.univ \ X) blocks M J
    (fun x hx => hM x (mem_sdiff.mp hx).2) hJ Ht hT1 Gu hρ hhC Hv
  have hsum : (∑ i ∈ range 5,
      bm T θ (fun S => if bd i S then 1 else 0)) <=
      fB a A T X blocks L M Q J KA nR z
        θ ssM eeC KI KG ρ mmC ooC threshold := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      bd, ssC, SSc, cha, ia, fB] using
      add_le_add (add_le_add (add_le_add (add_le_add Hsc hsi) Hr) hIN) hfg
  obtain ⟨S, hST, hgo⟩ := RS.ess
    T Ht.le hT1 (range 5) (fun i S => ¬ bd i S)
    (by
      refine lt_of_le_of_lt (le_trans ?_ hsum) hsm
      apply Finset.sum_le_sum
      intro i _
      apply Bm T Ht.le hT1
      intro S _
      by_cases h : bd i S <;> simp [h])
  have hhs : fS a L θ A S <= ssC := by
    exact le_of_not_gt (hgo 0 (by simp))
  have HN : fS a L θ (A \ E0) S <= ssC +
      (E0.card : ℝ) * (S.card : ℝ) * (2 * iB a L θ) := by
    have hd := (le_abs_self (fS a L θ (A \ E0) S - fS a L θ A S)).trans
      (aF a L θ A E0 S hE0)
    linarith
  have Hhs : (S.card : ℝ) <= SSc := le_of_not_gt (hgo 1 (by simp))
  have HR : cha S <= eeC := le_of_not_gt (hgo 2 (by simp))
  have hHS : ¬ ∃ u ∈ A \ E0, u ∉ pI A E0 S D /\
      ia < MD.ri L θ KI A S X u :=
    hgo 3 (by simp)
  have hhS : ¬ gF A T (Finset.univ \ X) blocks θ KG ρ mmC ooC S :=
    hgo 4 (by simp)
  refine ⟨S, hST, hhs, HN, Hhs,
    (aO A E0 T S D X hST L Ht.le).trans
      HR, ?_, ?_⟩
  · intro u hu
    obtain ⟨HU, Hu⟩ := mem_sdiff.mp hu
    have he0 : u ∉ E0 := fun h => Hu (Finset.mem_union_left _ h)
    have hhI : MD.ri L θ KI A S X u <= ia := by
      apply le_of_not_gt
      intro HB
      exact hHS ⟨u, mem_sdiff.mpr ⟨HU, he0⟩, Hu, HB⟩
    exact (rII A (A \ E0) S X u L
      Ht.le Hk Finset.sdiff_subset).trans hhI
  · intro b hb
    constructor
    · apply le_of_not_gt
      intro HB
      exact hhS ⟨b, hb, Or.inl HB⟩
    · apply le_of_not_gt
      intro HB
      exact hhS ⟨b, hb, Or.inr HB⟩

end GS.se

end

end

end
section
namespace GC
open gp gs GS SM se
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def eC (d p : ℕ) := mr d * p / (16*Rw d)
def FA (d k p : ℕ) (A T X : Finset G) : ℝ :=
  let L := degree d
  let θ := theta L k
  fB (coeff d) A T X (pB L) L (M L k) (oC k) (cC k) 5
    (d*k) (moment L) θ (mr d*p/256) (eC d p) 2 (aM L) (2/k)
    (mB L (Pm d L) p k) (oB L (oc d L) k)
    (fun _ => rt d L k)

end
end GC

end

section
namespace GC
open Filter Topology gp gs GS
open PS SM Cm se OG
noncomputable section
universe u

theorem Ea (d : ℕ) (hd : 0 < d) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
      k^2 <= Fintype.card G -> Fintype.card G <= 4*k^2 ->
      ∀ A T X : Finset G, A.card = k -> T.card <= d*k -> FA d k (Fintype.card G) A T X < 1 := by
  let L := degree d
  have hL : 2 <= L := (dg d).1
  have hβ := MR d
  have hR := rN d
  have hhM := (TO hL).inv_tendsto_atTop.const_mul (2* (pB L).card : ℝ)
  rw [mul_zero] at hhM
  filter_upwards [Vs d hL hβ,ees d hL hβ hR,sss hd hL,
    EI d hL,ga hL,hhM.eventually_le_const (by norm_num : (0:ℝ)<1/10),
    eventually_ge_atTop 1] with k hv he hs hi hg HK hk
  intro G _ _ _ hp H4 A T X hA hT
  let p := Fintype.card G
  let θ := theta L k
  let m := M L k
  have Hk : (1:ℝ) <= k := by exact_mod_cast hk
  have hp' : (k:ℝ)^2 <= p := by exact_mod_cast hp
  have pp : (0:ℝ) < p := (sq_pos_of_pos (zero_lt_one.trans_le Hk)).trans_le hp'
  have Ht : 0 < θ := Real.rpow_pos_of_pos (zero_lt_one.trans_le Hk) _
  have hT1 : θ <= 1 := Real.rpow_le_one_of_one_le_of_nonpos Hk (neg_nonpos.mpr (gT hL).sT.le)
  have hm : 0 < (m:ℝ) := zero_lt_one.trans_le (Mo hL hk)
  have hT' : (T.card:ℝ) <= d*(k:ℝ) := by exact_mod_cast hT
  have hB := il (coeff d) L Ht hT1 zero_le_one
    (fun i _ => Scalar.ao (d:=d+1) (dg d).2.1.pos i)
  rw [one_mul] at hB
  have hB0 := In (coeff d) L θ
  have Hv : ((T.card:ℝ)*θ*(1-θ)*((k:ℝ)*(2*iB (coeff d) L θ))^2) /
      (mr d*p/256)^2 <= 1/10 := by
    apply (div_le_iff₀ (by positivity : 0 < (mr d*p/256)^2)).2
    calc
      _ <= (d*(k:ℝ)*θ*1)*((k:ℝ)*(2*SL L k))^2 := by
        have hh : 0 <= 1-θ := by linarith
        gcongr
        all_goals first | linarith | exact hB
      _ <= (1/10)*(mr d*(k:ℝ)^2/256)^2 := by simpa only [mul_one] using hv
      _ <= _ := by gcongr
  have he' : (5:ℝ)*(T.card:ℝ)^2*θ*(∑ j ∈ Finset.range L, ((m-1).choose j : ℝ)) /
      eC d p <= 1/10 := by
    apply (div_le_iff₀ (show 0 < eC d p by unfold eC; positivity)).2
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hT' 2) (by norm_num)) Ht.le)
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)).trans (he.trans (by unfold eC; gcongr))
  let Z := (Finset.univ : Finset G) \ X
  have hz : Z.card <= p := Finset.card_le_univ _
  let μ := mB L (Pm d L) p k
  let Δ := oB L (oc d L) k
  have Hu := pe d L
  have hΔ := OP d L
  have hmp : 0 < μ := by unfold μ mB; positivity
  have hdp : 0 < Δ := by unfold Δ oB; positivity
  have hb (b : ℕ × ℕ) (hb : b ∈ pB L) := bk d L k p k Z.card T.card
    (cC k) b.1 b.2 θ hk le_rfl hz H4 hT (Mo hL hk) ((mb L b).mp hb).2.2.2 Ht hT1 hg
  have HB : (∑ b ∈ pB L,
      ((Z.card:ℝ)*(m:ℝ)^b.1*aM L*((T.card:ℝ)*(2/k))^b.2 / μ +
      Ob k Z.card T.card b.1 b.2 m (cC k) θ (aM L) (2/k) / Δ)) <= 1/10 := by
    calc
      _ <= ∑ _b ∈ pB L, ((m:ℝ)⁻¹ + (m:ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro b hme
        apply add_le_add
        · apply (div_le_iff₀ hmp).2
          refine (hb b hme).1.trans_eq ?_
          change _ = (m:ℝ)⁻¹*(Pm d L*p*(m:ℝ)^(L+1))
          rw [pow_succ]; field_simp
          rfl
        · apply (div_le_iff₀ hdp).2
          refine (hb b hme).2.trans_eq ?_
          change _ = (m:ℝ)⁻¹*(oc d L*(k:ℝ)^3*(m:ℝ)^(2*L+1))
          rw [pow_succ]; field_simp
          exact (pow_succ (m:ℝ) (2*L)).symm
      _ = 2*((pB L).card:ℝ)*(m:ℝ)⁻¹ := by simp; ring
      _ <= _ := HK
  unfold FA fB
  rw [hA]
  exact (add_le_add (add_le_add (add_le_add (add_le_add Hv hs) he') hi) HB).trans_lt (by norm_num)

end
end GC

end

section
namespace GC
open gp gs GS
open PS DP SM Cm HC
open DA So se Filter
open scoped Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem ssp {d k J : ℕ} (hd : 0 < d) (hk : 1 <= k)
    (hp : k^2 <= Fintype.card G) (hJ : J <= cC k)
    (A T X : Finset G) (hgate : Cg A J (cN k))
    (hT : T.card <= d*k) (hX : X.card <= mA (degree d) k)
    (hpr : ∀ x : G, x ∉ X -> (rC A T x : ℝ) <= pr (degree d) k)
    (hho : ((Hs A T).card : ℝ) < mr d/128 * Fintype.card G)
    (hD : (ME.Hc A T ((k:ℝ)^(3/4:ℝ))).card <= cN k)
    (hs : DB d (degree d) k (mr d))
    (HR : ∀ t : SD G,
      SC (es (degree d)) (2*d) k t ->
      (t.2.2.2.card : ℝ) <= bU d (es (degree d)) k ->
      pb k t /\ BC d k (theta (degree d) k) t)
    (hSC : ∀ r : ℕ, Th.Mp (coeff d) (degree d) (theta (degree d) k) r <=
      (if r=0 then 1 else 0) + mr d/256)
    (hsm : FA d k (Fintype.card G) A T X < 1) :
    ∃ D E S : Finset G, S ⊆ T /\ gs.Sa d (degree d) k (coeff d) (mr d)
      (mC d (degree d)) (oc d (degree d)) A X D E S := by
  classical
  let p := Fintype.card G
  let L := degree d
  let θ := theta L k
  let D := ME.Hc A T ((k:ℝ)^(3/4:ℝ))
  have hL : 2 <= L := (dg d).1
  have Hk : (1:ℝ) <= k := by exact_mod_cast hk
  have hp' : (k:ℝ)^2 <= p := by exact_mod_cast hp
  have pp : (0:ℝ) < p := lt_of_lt_of_le (by positivity : 0 < (k:ℝ)^2) hp'
  have Ht : 0 < θ := Real.rpow_pos_of_pos (zero_lt_one.trans_le Hk) _
  have hT1 : θ <= 1 := Real.rpow_le_one_of_one_le_of_nonpos Hk (neg_nonpos.mpr (gT hL).sT.le)
  have hm := zero_lt_one.trans_le (Mo hL hk)
  have hβ := MR d
  have hR := rN d
  have HB := Scalar.ao (d:=d+1) (dg d).2.1.pos
  have hco : CM.NB A (cC k) := fun x hx => (hgate.1 x hx).trans hJ
  obtain ⟨E,hEA,hE,H6⟩ := hgate.2 D hD
  have Hn (x : G) : rC (A \ E) D x <= 5 := by have := H6 x; omega
  have hPR (x : G) (hx : x ∉ X) : rC A T x <= M L k := by
    exact_mod_cast (hpr x hx).trans (Mb hL hk).1
  have hQ (v : G) (hv : v ∉ D) : (T.filter (fun t => t-v ∈ A)).card <= oC k :=
    Nat.le_floor (ME.Oc hv)
  have hμ := pe d L
  have hΔ := OP d L
  have Hu : 0 < mB L (Pm d L) p k := by unfold mB; positivity
  have hhc : 0 < oB L (oc d L) k := by unfold oB; positivity
  have HT : 0 < rt d L k := by unfold rt ro; positivity
  obtain ⟨S,hST,_,Hsc,hsi,Hx,HN,Hr⟩ := eg
    (coeff d) A E T D X (pB L) L (M L k) (oC k) (cC k) 5 (d*k) (moment L)
    (fun _ => rt d L k) Ht hT1
    (by positivity : 0 < mr d * p/256)
    (by unfold eC; positivity : 0 < eC d p)
    (by norm_num : (0:ℝ) <= 2) (by positivity : 0 <= aM L) (by positivity : (0:ℝ) <= 2/k)
    Hu hhc hSC hEA hT (Nat.mul_pos hd hk) hPR hQ hco (fun x _ => Hn x)
    (fun _ _ => HT) (Nat.le_add_left 1 _) hsm
  let t := (D,E,pI A E S D,S)
  have hS : (S.card:ℝ) <= d * gs.Ss L k + (d * gs.Ss L k)^(3/4:ℝ) := by
    simpa only [gs.Se hk, Nat.cast_mul,mul_assoc] using hsi
  have hs1 : 1 <= (d:ℝ) * gs.Ss L k := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hd) (Real.one_le_rpow Hk (by linarith [(gT hL).Eo,(gT hL).rH]))
  have hc : (S.card:ℝ) <= 2*d*gs.Ss L k := by
    have hu := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num : (3/4:ℝ) <= 1)
    rw [Real.rpow_one] at hu
    linarith
  have hSc : S.card <= cP d L k := Nat.le_floor hc
  have hca : SC (es L) (2*d) k t :=
    SC.oa hD hE (Ci A E S D 5 (fun x _ => Hn x))
      (by change (S.card:ℝ) <= 2*d*(k*theta L k); rwa [← gs.Se hk])
  obtain ⟨sizes,cal⟩ := HR t hca (by
    change (S.card:ℝ) <= d*(k*theta L k) + (d*(k*theta L k))^(3/4:ℝ)
    rwa [← gs.Se hk])
  have hCO (c j : ℕ) (Hj : c+j <= L) : |Sc (coeff d) θ c j| <= aM L/θ^(c+j) := by
    simpa only [one_mul,div_eq_mul_inv,inv_pow] using
      aa (coeff d) L Ht hT1 zero_le_one (fun i _ => HB i) c j Hj
  have hF : ss t ⊆ A := by
    rw [show ss t = (A \ E) ∩ (S - D) from Si ..]
    exact Finset.inter_subset_left.trans Finset.sdiff_subset
  have hO := SA.Og (coeff d) A T X k L t
    hF hST sizes.RF Ht.le (by positivity : 0 <= aM L) Hu.le
    sizes.density_le hCO Hr
  have hba : (T.card*5*(1+D.card*cC k)) <= bC d k :=
    Nat.mul_le_mul (Nat.mul_le_mul_right 5 hT) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hD) 1)
  have HK : (X.card:ℝ)+(T.card*5*(1+D.card*cC k):ℕ) <=
      (mA L k:ℝ)+(bC d k:ℝ) := by exact_mod_cast Nat.add_le_add hX hba
  have hhS : (S.card:ℝ) <= cP d L k := by exact_mod_cast hSc
  let B := iB (coeff d) L θ
  have hB : B <= SL L k := by
    change iB (coeff d) L θ <= 2^L*(θ⁻¹)^L
    simpa only [one_mul] using il (coeff d) L Ht hT1 zero_le_one (fun i _ => HB i)
  have hB0 : 0 <= B := In ..
  refine ⟨D,E,S,hST,hD,hEA,hE,Hn,hSc,hS,?_,?_,?_⟩
  · apply mmp A E S D T X hST hco Hn cal Hx
    · exact (add_le_add HK (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hhS 2)
        (by norm_num))).trans (hs.exc.trans (by gcongr))
    · exact (mul_le_mul hB HK (by positivity) (hB0.trans hB)).trans (hs.mas.trans (by gcongr))
  · convert hO using 1
    unfold mB mC blocks
    ring
  · intro Y hY hb
    have Hy : Y ⊆ A \ E := by
      intro u hu
      obtain ⟨HU,huP⟩ := Finset.mem_sdiff.mp (hY hu)
      exact Finset.mem_sdiff.mpr ⟨HU,fun he => huP (Finset.mem_union_left _ he)⟩
    have hDE := MD.fSd (coeff d) L
      (by omega) Ht hT1 zero_le_one (show 0 <= (L:ℝ)*rt d L k by positivity)
      (fun i _ => HB i) (A \ E) Y S X (Bd L k) Hy hb (fun u hu => by simpa using HN u (hY hu))
    have hE' : (E.card:ℝ) <= (30*cN k:ℕ) := by exact_mod_cast hE
    have heS : (E.card:ℝ)*S.card*(2*B) <= (30*cN k:ℕ)*(cP d L k:ℝ)*(2*SL L k) := by gcongr
    have heX : 2*B*(X.card:ℝ) <= 2*SL L k*(mA L k:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num)) (by exact_mod_cast hX)
        (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hB0.trans hB))
    have hhB := mul_le_mul_of_nonneg_left hp' hβ.le
    linarith only [hDE,Hsc,hho,heS,heX,hs.score,hhB]

end
end GC

end

section
namespace GC
open Filter Topology gp gs GS
open PS HC So
noncomputable section

theorem ey : ∀ᶠ p : ℕ in atTop, Pr.J p <= cC (Nat.sqrt p) := by
  have h := GS.Asymptotics.JZ (a:=-(1/16)) (by norm_num)
  filter_upwards [h.eventually_le_const zero_lt_one,GS.Asymptotics.nT.eventually_ge_atTop 1]
    with p hp hk
  have Hk : (0:ℝ) < Nat.sqrt p := by exact_mod_cast hk
  rw [Real.rpow_neg Hk.le,← div_eq_mul_inv] at hp
  exact Nat.le_floor ((show (Pr.J p:ℝ) <= (Pr.J p:ℝ)+1 by linarith).trans
    ((div_le_one (Real.rpow_pos_of_pos Hk _)).mp hp))

theorem sso (d : ℕ) (hd : 0 < d) :
    OB d (coeff d) (mr d)
      (mC d (degree d)) (oc d (degree d)) := by
  let _ : Inhabited RB := ⟨⟨d,hd⟩⟩
  let L := degree d
  have hL := (dg d).2.1
  have hβ := MR d
  have ht : Tendsto (theta L) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (bG d).sT).comp tendsto_natCast_atTop_atTop
  have hSC := Th.EM (coeff d) L (Scalar.Nz hL.pos)
    (Scalar.nN hL) (fun r hr => by
      change ∑ j ∈ Finset.range (Scalar.bD d + 1),
        Scalar.nC (Scalar.bD d) (d+1) j * (r.choose j : ℝ) <= 0
      simpa only [if_neg (Nat.ne_of_gt hr)] using Scalar.BW d r)
    (show 0 < mr d / 256 by positivity)
  have Hk := GS.Asymptotics.ps
  have hps := GS.Asymptotics.pv
  filter_upwards [Hk.eventually (ED d (dg d).1 hβ),
    Hk.eventually (Ea.{0} d hd),Hk.eventually (ht.eventually hSC),
    EA d,hps.eventually ey,
    hps.eventually Hg.eh] with p Ht hfa hsc HR hJ hHC
  intro A hA hgate T hT X hX hpr hho
  let k := Nat.sqrt (p:ℕ)
  have hk : 1 <= k := hHC.1
  have hpp : k^2 <= Fintype.card (ZMod (p:ℕ)) := by rw [ZMod.card]; exact Nat.sqrt_le' _
  have H4 : Fintype.card (ZMod (p:ℕ)) <= 4*k^2 := by
    rw [ZMod.card]
    exact (Nat.lt_succ_sqrt' _).le.trans (by nlinarith [Nat.mul_le_mul_left k hk])
  have hsm := hfa (ZMod (p:ℕ)) hpp H4 A T X hA hT
  have hD := Hg.Hh hk hA hT hgate.1 hHC.2
  obtain ⟨D,E,S,_,Hr⟩ := ssp hd hk hpp hJ A T X hgate hT hX hpr hho hD Ht HR
    (hsc (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (neg_nonpos.mpr (bG d).sT.le))) hsm
  exact ⟨D,E,S,Hr⟩

theorem Fx (d : ℕ) (hd : 0 < d) :
    ∃ Cμ Cδ : ℝ, 0 <= Cμ /\ 0 < Cδ /\ OB d
      (Scalar.nC (degree d) (d+1)) (Scalar.BD (degree d) (d+1)) Cμ Cδ :=
  ⟨mC d (degree d),oc d (degree d),
    mul_nonneg (Nat.cast_nonneg _) (pe ..).le,OP ..,sso d hd⟩

end
end GC

end


theorem OMA.disproof : ¬ (type_of% @Green39.green_39.variant_theta) :=
  GI.dR GC.Fx
