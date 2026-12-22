import OMAStatements.S_oeis_a179536
import Mathlib
open Nat renaming centralBinom → n2
open Finset renaming range → n3
open MvPowerSeries renaming X → n4
open PowerSeries renaming C → n5
open Finset renaming sum_range_succ → n6
open PowerSeries renaming coeff_zero_eq_constantCoeff → n7
open Finset renaming sum_congr → n8
open PowerSeries renaming coeff_zero_eq_constantCoeff_apply → n9
open Nat renaming centralBinom_eq_two_mul_choose → na
open ModularGroup renaming S → nb
open ZMod renaming intCast_zmod_eq_zero_iff_dvd → nc
open CongruenceSubgroup renaming Gamma0 → nd
open ModularGroup renaming T → nf
open UpperHalfPlane renaming differentiableOn_cuspFunction_ball → ng
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ_mk → nh
open PowerSeries renaming coeff_C_mul → ni
open SlashAction renaming slash_mul → nj
open Nat renaming succ_mul_centralBinom_succ → nk
open Metric renaming ball_mem_nhds → nm
open Function renaming comp_apply → nn
open Finset renaming mul_sum → np
open Finsupp renaming single → nq
open ModularForm renaming differentiableOn_tprod_one_sub_pow_pow → nr
open Real renaming sqrt → nt
open PowerSeries renaming mk → nv
open Nat renaming choose_eq_zero_of_lt → nw
open ModularForm renaming eta → nx
open ModularFormClass renaming analyticAt_cuspFunction_zero → ny
open CharP renaming cast_eq_zero_iff → nA
open PowerSeries renaming coeff_mk → nB
open Pi renaming smul_apply → nC
open Matrix renaming mul_apply → nE
open Fin renaming sum_univ_two → nG
open ModularForm renaming eta_q → nH
open PowerSeries renaming coeff_mul → nJ
open Polynomial renaming X → nK
open PowerSeries renaming X → nL
open Complex renaming exp_nat_mul → nM
open PowerSeries renaming coeff_one → nN
open Derivative renaming normalizedDerivOfComplex → nO
open Int renaming castRingHom → nP
open Finset renaming mem_range → nQ
open Metric renaming ball → nR
open Matrix renaming cons_val_fin_one → nS
open Polynomial renaming C → nT
open Finset.HasAntidiagonal renaming antidiagonal → nU
open Nat renaming cast_one → nV
open SlashInvariantFormClass renaming periodic_comp_ofComplex → nW
open Polynomial renaming aeval → nX
open Nat renaming factorial_succ → nY
open UpperHalfPlane renaming coe_smul_of_det_pos → nZ
open SlashInvariantFormClass renaming slash_action_eq → o0
open ModularForm renaming differentiableAt_eta_of_mem_upperHalfPlaneSet → o1
open Matrix.SpecialLinearGroup renaming coe_mul → o2
open Matrix renaming cons_val_zero → o3
open ZMod renaming natCast_self → o4
open Nat renaming le_of_dvd → o5
open Nat renaming factorial → o6
open PowerSeries renaming coeff_map → o7
open Nat renaming cast_ofNat → o8
open Matrix renaming cons_val_one → o9
open Nat renaming cast_mul → oa
open ZMod renaming natCast_eq_zero_iff → ob
open Algebra renaming algebraMap_eq_smul_one → oc
open Derivative renaming normalizedDerivOfComplex_mdifferentiable → od
open PadicInt renaming toZMod → oe
open Matrix renaming det_fin_two → og
open Polynomial renaming derivative → oh
open Nat renaming strong_induction_on → oi
open UpperHalfPlane renaming qParam_tendsto_atImInfty → oj
open Matrix.GeneralLinearGroup renaming val_det_apply → om
open PowerSeries renaming coeff → oo
section
namespace OMA.ej
open OMA.S_oeis_a179536 Finset
lemma fS (n m:ℕ):
   ((m:ℤ)+1)* (n.choose (m+1):ℤ)=((n:ℤ)-m)* (n.choose m:ℤ):=by
 by_cases h:m≤n
 · have e: ((n.choose (m+1):ℤ)* ((m:ℤ)+1))=(n.choose m:ℤ)* ((n:ℤ)-m):=by
     have :=congrArg (fun t:ℕ=> (t:ℤ)) (Nat.choose_succ_right_eq n m)
     push_cast [h] at this;exact this
   linear_combination e
 · simp [nw (by omega :n< m),
     nw (by omega :n< m+1)]
lemma i5 (n m:ℕ):
   ∑k∈range n,(2* (k:ℤ)-m+1)* (k.choose m:ℤ)^2=
     ((m:ℤ)+1)* (n.choose (m+1):ℤ)^2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   rw [sum_range_succ,ih,Nat.choose_succ_succ']
   have h:=fS n m
   push_cast
   linear_combination (-2* (n.choose m:ℤ))*h
lemma eK (n m:ℕ):
   ((m:ℤ)+1)*∑k∈range n,(k.choose m:ℤ)^2-
       2* (2* (m:ℤ)+3)*∑k∈range n,(k.choose (m+1):ℤ)^2=
     -(n.choose (m+1):ℤ)^2* (2* (n:ℤ)-3*m-3):=by
 induction n with
 | zero=>simp
 | succ n ih=>
   rw [sum_range_succ,sum_range_succ,Nat.choose_succ_succ']
   have h:=fS n m
   push_cast
   linear_combination ih+ (-4* (n.choose (m+1):ℤ)-2* (n.choose m:ℤ))*h
lemma lD (n m:ℕ): (n:ℤ)∣ ((m:ℤ)+1)* (n.choose (m+1):ℤ)^2:=by
 cases n with
 | zero=>simp
 | succ n=>
   have h:=congrArg (fun t:ℕ=> (t:ℤ)) (Nat.add_one_mul_choose_eq n m)
   push_cast at h
   refine ⟨(n.choose m:ℤ)* ((n+1).choose (m+1):ℤ), ?_⟩
   push_cast
   linear_combination (-((n+1).choose (m+1):ℤ))*h
lemma lq (n m:ℕ): (n:ℤ)∣-(n.choose (m+1):ℤ)^2* (2* (n:ℤ)-3*m-3):=by
 cases n with
 | zero=>simp
 | succ n=>
   have h:=congrArg (fun t:ℕ=> (t:ℤ)) (Nat.add_one_mul_choose_eq n m)
   push_cast at h
   refine ⟨((n+1).choose (m+1):ℤ)*
     (3* (n.choose m:ℤ)-2* ((n+1).choose (m+1):ℤ)), ?_⟩
   push_cast
   linear_combination (-3* ((n+1).choose (m+1):ℤ))*h
lemma dL (n m:ℕ) (h:n≤ m):∑k∈range n,(k.choose m:ℤ)^2=0:=by
 apply sum_eq_zero
 intro k hk
 rw [mem_range] at hk
 rw [nw (by omega)]
 simp
lemma cX (f:ℕ→ℤ) (hf:∀i,i%2=1 → f i=0) (m:ℕ):
   ∑i∈range (m+1),f i=∑j∈range (m/2+1),f (2*j):=by
 induction m with
 | zero=>simp
 | succ m ih=>
   rw [sum_range_succ,ih]
   rcases Nat.even_or_odd m with ⟨r,hr⟩ | ⟨r,hr⟩
   · rw [show (m+1)/2=m/2 by omega,hf (m+1) (by omega),add_zero]
   · rw [show (m+1)/2+1=m/2+1+1 by omega,n6 _ (m/2+1)]
     congr 2
     omega
lemma lS (N:ℕ):
   ∑p∈antidiagonal N,(n2 p.1:ℤ)* (n2 p.2:ℤ)=4^N:=by
 induction N with
 | zero=>simp
 | succ N ih=>
   have hv:∀k:ℕ,((k:ℤ)+1)* (n2 (k+1):ℤ)=
       2* (2* (k:ℤ)+1)* (n2 k:ℤ):=fun k=>by
     exact_mod_cast nk k
   have h1:∑p∈antidiagonal (N+1),(p.1:ℤ)* ((n2 p.1:ℤ)* (n2 p.2:ℤ))+
       ∑p∈antidiagonal (N+1),(p.2:ℤ)* ((n2 p.1:ℤ)* (n2 p.2:ℤ))=
       ((N:ℤ)+1)*∑p∈antidiagonal (N+1),(n2 p.1:ℤ)* (n2 p.2:ℤ):=by
     rw [← sum_add_distrib,mul_sum]
     apply sum_congr rfl
     intro p hp
     rw [HasAntidiagonal.mem_antidiagonal] at hp
     have e: (p.1:ℤ)+p.2=(N:ℤ)+1:=by exact_mod_cast hp
     linear_combination ((n2 p.1:ℤ)* (n2 p.2:ℤ))*e
   have h2:∑p∈antidiagonal (N+1),(p.2:ℤ)* ((n2 p.1:ℤ)* (n2 p.2:ℤ))=
       ∑p∈antidiagonal (N+1),(p.1:ℤ)* ((n2 p.1:ℤ)* (n2 p.2:ℤ)):=by
     rw [← Finset.Nat.sum_antidiagonal_swap]
     apply sum_congr rfl
     intro p _
     simp only [Prod.fst_swap,Prod.snd_swap]
     ring
   have h3:∑p∈antidiagonal (N+1),(p.1:ℤ)* ((n2 p.1:ℤ)* (n2 p.2:ℤ))=
       2*∑p∈antidiagonal N,(2* (p.1:ℤ)+1)* ((n2 p.1:ℤ)* (n2 p.2:ℤ)):=by
     rw [Finset.Nat.sum_antidiagonal_succ,mul_sum]
     simp only [Nat.cast_zero,zero_mul,zero_add]
     apply sum_congr rfl
     intro p _
     push_cast
     linear_combination (n2 p.2:ℤ)*hv p.1
   have h4:∑p∈antidiagonal N,(2* (p.2:ℤ)+1)* ((n2 p.1:ℤ)* (n2 p.2:ℤ))=
       ∑p∈antidiagonal N,(2* (p.1:ℤ)+1)* ((n2 p.1:ℤ)* (n2 p.2:ℤ)):=by
     rw [← Finset.Nat.sum_antidiagonal_swap]
     apply sum_congr rfl
     intro p _
     simp only [Prod.fst_swap,Prod.snd_swap]
     ring
   have h5:∑p∈antidiagonal N,(2* (p.1:ℤ)+1)* ((n2 p.1:ℤ)* (n2 p.2:ℤ))+
       ∑p∈antidiagonal N,(2* (p.2:ℤ)+1)* ((n2 p.1:ℤ)* (n2 p.2:ℤ))=
       (2* (N:ℤ)+2)*4^N:=by
     rw [← ih,← sum_add_distrib,mul_sum]
     apply sum_congr rfl
     intro p hp
     rw [HasAntidiagonal.mem_antidiagonal] at hp
     have e: (p.1:ℤ)+p.2=(N:ℤ):=by exact_mod_cast hp
     linear_combination (2* (n2 p.1:ℤ)* (n2 p.2:ℤ))*e
   have key: ((N:ℤ)+1)*∑p∈antidiagonal (N+1),(n2 p.1:ℤ)* (n2 p.2:ℤ)=
       ((N:ℤ)+1)*4^ (N+1):=by
     rw [pow_succ]
     linear_combination (-1:ℤ)*h1+h2+2*h3-2*h4+2*h5
   exact mul_left_cancel₀ (by positivity) key
open PowerSeries in
lemma lC (c:ℕ→ℤ) (N:ℕ):
   ∑p∈antidiagonal N,(∑q∈antidiagonal p.1,c q.1* (n2 q.2:ℤ))*
       (n2 p.2:ℤ)=
     ∑p∈antidiagonal N,c p.1*4^p.2:=by
 have a0: (nv fun k=> (n2 k:ℤ))* (nv fun k=> (n2 k:ℤ))=
     nv fun k=> (4:ℤ)^k:=by
   ext n
   rw [coeff_mul,coeff_mk]
   simp only [coeff_mk]
   exact lS n
 have h:=congrArg (coeff N) (mul_assoc (nv c) (nv fun k=> (n2 k:ℤ))
   (nv fun k=> (n2 k:ℤ)))
 rw [a0] at h
 simp only [coeff_mul,coeff_mk] at h
 exact h
lemma i6 (c E:ℕ→ℤ)
   (hE:∀m:ℕ,((m:ℤ)+1)*E m=∑q∈antidiagonal m,c q.1* (n2 q.2:ℤ))
   (m:ℕ):
   ((m:ℤ)+2)* (∑p∈antidiagonal (m+1),E p.1* (n2 p.2:ℤ))-
     2* (2* (m:ℤ)+3)* (∑p∈antidiagonal m,E p.1* (n2 p.2:ℤ))=
     c (m+1):=by
 have hv:∀k:ℕ,((k:ℤ)+1)* (n2 (k+1):ℤ)=
     2* (2* (k:ℤ)+1)* (n2 k:ℤ):=fun k=>by
   exact_mod_cast nk k
 have a1: ((m:ℤ)+2)*∑p∈antidiagonal m,E p.1* (n2 (p.2+1):ℤ)-
     2* (2* (m:ℤ)+3)*∑p∈antidiagonal m,E p.1* (n2 p.2:ℤ)=
     ∑p∈antidiagonal m,((p.1:ℤ)+1)*E p.1* (n2 (p.2+1):ℤ)-
       4*∑p∈antidiagonal m,((p.1:ℤ)+1)*E p.1* (n2 p.2:ℤ):=by
   rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
   apply sum_congr rfl
   intro p hp
   rw [HasAntidiagonal.mem_antidiagonal] at hp
   have e: (m:ℤ)=p.1+p.2:=by exact_mod_cast hp.symm
   rw [e]
   linear_combination E p.1*hv p.2
 have hG:∀N:ℕ,∑p∈antidiagonal N,((p.1:ℤ)+1)*E p.1* (n2 p.2:ℤ)=
     ∑p∈antidiagonal N,c p.1*4^p.2:=fun N=>by
   rw [← lC]
   apply sum_congr rfl
   intro p _
   rw [hE]
 have a0:=hG (m+1)
 have a2:=hG m
 rw [Finset.Nat.sum_antidiagonal_succ'] at a0
 rw [Finset.Nat.sum_antidiagonal_succ'] at a0
 rw [Finset.Nat.sum_antidiagonal_succ']
 have h4:∑p∈antidiagonal m,c p.1*4^ (p.2+1)=4*∑p∈antidiagonal m,c p.1*4^p.2:=by
   rw [mul_sum]
   apply sum_congr rfl
   intro p _
   ring
 simp only [Nat.centralBinom_zero,nV,mul_one,pow_zero] at a0⊢
 push_cast at a0
 linear_combination a1+a0-4*a2+h4
lemma abel (c B col:ℕ→ℤ) (h0:B 0=c 0)
   (hrec:∀m:ℕ,((m:ℤ)+2)*B (m+1)-2* (2* (m:ℤ)+3)*B m=c (m+1)) (M:ℕ):
   ∑m∈range (M+1),c m*col m=
     ∑m∈range (M+1),B m* (((m:ℤ)+1)*col m-2* (2* (m:ℤ)+3)*col (m+1))+
       2* (2* (M:ℤ)+3)*B M*col (M+1):=by
 induction M with
 | zero=>
   simp only [zero_add,sum_range_one,Nat.cast_zero]
   rw [h0]
   ring
 | succ M ih=>
   rw [n6 _ (M+1),n6 _ (M+1),ih,← hrec M]
   push_cast
   ring
lemma eQ (n k:ℕ) (hk:k<n):
   a k=∑j∈range n,(-324:ℤ)^j* (n2 j:ℤ)^2* (k.choose (2*j):ℤ)^2:=by
 unfold a
 rw [← sum_range_add_sum_Ico _ (show k+1≤n by omega)]
 have hz:∑j∈Ico (k+1) n,
     (-324:ℤ)^j* (n2 j:ℤ)^2* (k.choose (2*j):ℤ)^2=0:=by
   apply sum_eq_zero
   intro j hj
   rw [mem_Ico] at hj
   rw [nw (by omega :k<2*j)]
   simp
 rw [hz,add_zero]
 apply sum_congr rfl
 intro j hj
 rw [mem_range] at hj
 have key: (k.choose j)* ((k-j).choose j)=k.choose (2*j)*n2 j:=by
   by_cases h2:2*j≤k
   · rw [na]
     have :=Nat.choose_mul (n:=k) (k:=2*j) (s:=j) (by omega)
     rw [show 2*j-j=j by omega] at this
     exact this.symm
   · rw [nw (by omega :k-j<j),
       nw (by omega :k<2*j)]
     simp
 have a0: (k.choose j:ℤ)* ((k-j).choose j:ℤ)=
     (k.choose (2*j):ℤ)* (n2 j:ℤ):=by exact_mod_cast key
 calc (k.choose j:ℤ)^2* ((k-j).choose j:ℤ)^2* (-324)^j
     =((k.choose j:ℤ)* ((k-j).choose j:ℤ))^2* (-324)^j:=by ring
   _=_:=by rw [a0];ring
lemma lU
   (h3:∀m:ℕ,((m:ℤ)+1)∣∑j∈n3 (m/2+1),
     (260* (j:ℤ)+107)* (-324)^j* ((2*j).choose j:ℤ)^2*
       ((2* (m-2*j)).choose (m-2*j):ℤ)):
   ∀n:ℕ,1≤n → T n≡0 [ZMOD (n:ℤ)]:=by
 intro n hn
 rw [Int.modEq_zero_iff_dvd]
 let c:ℕ→ℤ:=fun i=>if i%2=0 then
   (260* ((i/2:ℕ):ℤ)+107)* (-324)^ (i/2)* (n2 (i/2):ℤ)^2 else 0
 have a1:∀j,c (2*j)=(260* (j:ℤ)+107)* (-324)^j* (n2 j:ℤ)^2:=by
   intro j
   simp only [c,show 2*j%2=0 by omega,if_true,show 2*j/2=j by omega]
 have a0:∀i,i%2=1 → c i=0:=by
   intro i hi
   simp only [c,show ¬ (i%2=0) by omega,if_false]
 let e:ℕ→ℤ:=fun m=>∑q∈antidiagonal m,c q.1* (n2 q.2:ℤ)
 have he:∀m:ℕ,((m:ℤ)+1)∣e m:=by
   intro m
   have af:e m=∑j∈n3 (m/2+1),
       (260* (j:ℤ)+107)* (-324)^j* ((2*j).choose j:ℤ)^2*
         ((2* (m-2*j)).choose (m-2*j):ℤ):=by
     simp only [e]
     rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>c i* (n2 j:ℤ)) m]
     rw [cX (fun i=>c i* (n2 (m-i):ℤ))
       (fun i hi=>by simp only [a0 i hi,zero_mul]) m]
     apply sum_congr rfl
     intro j _
     rw [a1,na,na]
   rw [af]
   exact h3 m
 let E:ℕ→ℤ:=fun m=>e m/ ((m:ℤ)+1)
 have hE:∀m:ℕ,((m:ℤ)+1)*E m=∑q∈antidiagonal m,c q.1* (n2 q.2:ℤ):=
   fun m=>Int.mul_ediv_cancel' (he m)
 let B:ℕ→ℤ:=fun m=>∑p∈antidiagonal m,E p.1* (n2 p.2:ℤ)
 have ai:B 0=c 0:=by
   have :=hE 0
   simp only [B,Nat.cast_zero,zero_add,one_mul,Finset.Nat.antidiagonal_zero,sum_singleton,
     Nat.centralBinom_zero,nV,mul_one] at this⊢
   exact this
 have hrec:∀m:ℕ,((m:ℤ)+2)*B (m+1)-2* (2* (m:ℤ)+3)*B m=c (m+1):=
   fun m=>i6 c E hE m
 let col:ℕ→ℤ:=fun m=>∑k∈range n,(k.choose m:ℤ)^2
 have hT:T n=∑j∈range n,(-324:ℤ)^j* (n2 j:ℤ)^2*
       (130* ((2* (j:ℤ)+1)* (n.choose (2*j+1):ℤ)^2))+
     ∑j∈range n,c (2*j)*col (2*j):=by
   have step:T n=∑j∈range n,(-324:ℤ)^j* (n2 j:ℤ)^2*
       ∑k∈range n,(260* (k:ℤ)+237)* (k.choose (2*j):ℤ)^2:=by
     unfold T
     rw [sum_congr rfl (fun k hk=>by rw [eQ n k (mem_range.mp hk)])]
     simp only [mul_sum]
     rw [sum_comm]
     apply sum_congr rfl
     intro j _
     apply sum_congr rfl
     intro k _
     ring
   rw [step,← sum_add_distrib]
   apply sum_congr rfl
   intro j _
   have hw:=i5 n (2*j)
   push_cast at hw
   have a3:∑k∈range n,(260* (k:ℤ)+237)* (k.choose (2*j):ℤ)^2=
       130*∑k∈range n,(2* (k:ℤ)-2*j+1)* (k.choose (2*j):ℤ)^2+
         (260* (j:ℤ)+107)*∑k∈range n,(k.choose (2*j):ℤ)^2:=by
     rw [mul_sum,mul_sum,← sum_add_distrib]
     apply sum_congr rfl
     intro k _
     ring
   rw [a3,hw,a1]
   simp only [col]
   ring
 rw [hT]
 apply dvd_add
 · apply dvd_sum
   intro j _
   apply Dvd.dvd.mul_left
   apply Dvd.dvd.mul_left
   have :=lD n (2*j)
   push_cast at this
   exact this
 · obtain ⟨n',rfl⟩:∃n',n=n'+1:=⟨n-1,by omega⟩
   have a2:=cX (fun i=>c i*col i) (fun i hi=>by simp only [a0 i hi,zero_mul])
     (2*n'+1)
   rw [show (2*n'+1)/2+1=n'+1 by omega] at a2
   rw [← a2,abel c B col ai hrec (2*n'+1)]
   have al:col (2*n'+1+1)=0:=dL (n'+1) _ (by omega)
   rw [al,mul_zero,add_zero]
   apply dvd_sum
   intro m _
   apply Dvd.dvd.mul_left
   have hr:=eK (n'+1) m
   have hd:=lq (n'+1) m
   simp only [col]
   rw [hr]
   exact hd
section cert
variable {P:Type*} [CommRing P] {Base:Type*} [CommSemiring Base] [Algebra Base P]
lemma fk (D:Derivation Base P P) (p z:P) (h:p*z=1):
   D z=-(D p)*z^2:=by
 have hh:=congrArg D h
 rw [Derivation.leibniz,Derivation.map_one_eq_zero] at hh
 simp only [smul_eq_mul] at hh
 linear_combination z*hh- (D z)*h
set_option maxHeartbeats 4000000 in
lemma gH (D0 D1:Derivation Base P P) (u v iF:P)
   (a1:D0 u=u) (a3:D0 v=0) (a2:D1 u=0) (af:D1 v=v)
   (hF: (-68024448*u^7*v^7-34012224*u^6*v^7+64245312*u^6*v^6-60466176*u^5*v^6-24420042*u^5*v^5+22694499*u^4*v^5+4794633*u^4*v^4+46656*u^3*v^4-492318*u^3*v^3-477576*u^2*v^3+34065*u^2*v^2+24912*u*v^2-416*u*v+68*v+16)*iF=1):
   ∃G H E:P,E=(1564562304*u^7*v^6-2074745664*u^6*v^6-1216881792*u^6*v^5+1107286848*u^5*v^5+367980246*u^5*v^4+70642287*u^4*v^4-53088696*u^4*v^3-58879872*u^3*v^3+4578606*u^3*v^2+3628152*u^2*v^2-83682*u^2*v+25344*u*v+3424*u-580)*iF∧
     (v* (G- (1-4*u^2)*D0 G)+u* (H- (1+1296*v^2)*D1 H)=
       v* (1-2*u*v)*E-214*u*v)∧
     (v* (1-4*u^2)*G+u* (1+1296*v^2)*H=
       v* (1-4*u*v)*E-260*u*v):=by
 have a0:∀ (D:Derivation Base P P) (n:ℕ) [n.AtLeastTwo],
     D (no_index (OfNat.ofNat n:P))=0:=fun D n _=>D.map_natCast n
 have ai:D0 (-68024448*u^7*v^7-34012224*u^6*v^7+64245312*u^6*v^6-60466176*u^5*v^6-24420042*u^5*v^5+22694499*u^4*v^5+4794633*u^4*v^4+46656*u^3*v^4-492318*u^3*v^3-477576*u^2*v^3+34065*u^2*v^2+24912*u*v^2-416*u*v+68*v+16)=(-476171136*u^7*v^7-204073344*u^6*v^7+385471872*u^6*v^6-302330880*u^5*v^6-122100210*u^5*v^5+90777996*u^4*v^5+19178532*u^4*v^4+139968*u^3*v^4-1476954*u^3*v^3-955152*u^2*v^3+68130*u^2*v^2+24912*u*v^2-416*u*v):=by
   simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
     nsmul_eq_mul,a1,a3,a0]
   ring
 have al:D1 (-68024448*u^7*v^7-34012224*u^6*v^7+64245312*u^6*v^6-60466176*u^5*v^6-24420042*u^5*v^5+22694499*u^4*v^5+4794633*u^4*v^4+46656*u^3*v^4-492318*u^3*v^3-477576*u^2*v^3+34065*u^2*v^2+24912*u*v^2-416*u*v+68*v+16)=(-476171136*u^7*v^7-238085568*u^6*v^7+385471872*u^6*v^6-362797056*u^5*v^6-122100210*u^5*v^5+113472495*u^4*v^5+19178532*u^4*v^4+186624*u^3*v^4-1476954*u^3*v^3-1432728*u^2*v^3+68130*u^2*v^2+49824*u*v^2-416*u*v+68*v):=by
   simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
     nsmul_eq_mul,a2,af,a0]
   ring
 have b1:D0 (-2857026816*u^6*v^7+2567922912*u^5*v^6+3306744*u^5*v^5-914550912*u^4*v^5+1778031*u^4*v^4+166072032*u^3*v^4-979776*u^3*v^3-13973472*u^2*v^3+56376*u^2*v^2+953856*u*v^2+9984*u*v-580)=(-17142160896*u^6*v^7+12839614560*u^5*v^6+16533720*u^5*v^5-3658203648*u^4*v^5+7112124*u^4*v^4+498216096*u^3*v^4-2939328*u^3*v^3-27946944*u^2*v^3+112752*u^2*v^2+953856*u*v^2+9984*u*v):=by
   simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
     nsmul_eq_mul,a1,a3,a0]
   ring
 have b2:D1 (13226976*u^6*v^6+2204496*u^5*v^6+7112124*u^5*v^5-1981422*u^4*v^5-3919104*u^4*v^4+705672*u^3*v^4+225504*u^3*v^3-128142*u^2*v^3+39936*u^2*v^2+10782*u*v^2-2320*u*v-736*v)=(79361856*u^6*v^6+13226976*u^5*v^6+35560620*u^5*v^5-9907110*u^4*v^5-15676416*u^4*v^4+2822688*u^3*v^4+676512*u^3*v^3-384426*u^2*v^3+79872*u^2*v^2+21564*u*v^2-2320*u*v-736*v):=by
   simp only [map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
     nsmul_eq_mul,a2,af,a0]
   ring
 have b3:D0 iF=-(-476171136*u^7*v^7-204073344*u^6*v^7+385471872*u^6*v^6-302330880*u^5*v^6-122100210*u^5*v^5+90777996*u^4*v^5+19178532*u^4*v^4+139968*u^3*v^4-1476954*u^3*v^3-955152*u^2*v^3+68130*u^2*v^2+24912*u*v^2-416*u*v)*iF^2:=by rw [fk D0 _ _ hF,ai]
 have bz:D1 iF=-(-476171136*u^7*v^7-238085568*u^6*v^7+385471872*u^6*v^6-362797056*u^5*v^6-122100210*u^5*v^5+113472495*u^4*v^5+19178532*u^4*v^4+186624*u^3*v^4-1476954*u^3*v^3-1432728*u^2*v^3+68130*u^2*v^2+49824*u*v^2-416*u*v+68*v)*iF^2:=by rw [fk D1 _ _ hF,al]
 refine ⟨(-2857026816*u^6*v^7+2567922912*u^5*v^6+3306744*u^5*v^5-914550912*u^4*v^5+1778031*u^4*v^4+166072032*u^3*v^4-979776*u^3*v^3-13973472*u^2*v^3+56376*u^2*v^2+953856*u*v^2+9984*u*v-580)*iF,(13226976*u^6*v^6+2204496*u^5*v^6+7112124*u^5*v^5-1981422*u^4*v^5-3919104*u^4*v^4+705672*u^3*v^4+225504*u^3*v^3-128142*u^2*v^3+39936*u^2*v^2+10782*u*v^2-2320*u*v-736*v)*iF,(1564562304*u^7*v^6-2074745664*u^6*v^6-1216881792*u^6*v^5+1107286848*u^5*v^5+367980246*u^5*v^4+70642287*u^4*v^4-53088696*u^4*v^3-58879872*u^3*v^3+4578606*u^3*v^2+3628152*u^2*v^2-83682*u^2*v+25344*u*v+3424*u-580)*iF,rfl, ?_, ?_⟩
 · rw [Derivation.leibniz,Derivation.leibniz,b3,bz,b1,b2]
   simp only [smul_eq_mul]
   linear_combination (-(214*u*v* (1+ (-68024448*u^7*v^7-34012224*u^6*v^7+64245312*u^6*v^6-60466176*u^5*v^6-24420042*u^5*v^5+22694499*u^4*v^5+4794633*u^4*v^4+46656*u^3*v^4-492318*u^3*v^3-477576*u^2*v^3+34065*u^2*v^2+24912*u*v^2-416*u*v+68*v+16)*iF)+ (-65439518976*u^8*v^8-107002456704*u^7*v^8+47360132352*u^7*v^7-2857026816*u^6*v^8-41797244160*u^6*v^7-12690994788*u^6*v^6+2567922912*u^5*v^7+19337405886*u^5*v^6+1526632434*u^5*v^5-914550912*u^4*v^6-1070495676*u^4*v^5-51658884*u^4*v^4+166072032*u^3*v^5-35418384*u^3*v^4-674262*u^3*v^3-13973472*u^2*v^4-627120*u^2*v^3+79748*u^2*v^2+953856*u*v^3-26504*u*v^2-3424*u*v)*iF))*hF
 · linear_combination (-260*u*v)*hF
end cert
section ps
open MvPowerSeries
variable {R:Type*} [CommRing R]
variable (ix:ℕ→ℕ→ (Fin 2 →₀ ℕ))
variable (hix:∀m k,ix m k=Finsupp.single 0 m+Finsupp.single 1 k)
section idx
include hix
lemma bP (m k:ℕ):ix m k 0=m:=by simp [hix]
lemma bR (m k:ℕ):ix m k 1=k:=by simp [hix]
lemma i4 (d:Fin 2 →₀ ℕ):ix (d 0) (d 1)=d:=by
 ext i
 fin_cases i
 · exact bP ix hix _ _
 · exact bR ix hix _ _
lemma jq (m k:ℕ):ix (m+1) k=nq 0 1+ix m k:=by
 ext i
 fin_cases i<;>simp [hix]<;>omega
lemma j7 (m k:ℕ):ix m (k+1)=nq 1 1+ix m k:=by
 ext i
 fin_cases i<;>simp [hix]<;>omega
lemma d4 (m k:ℕ) (f:MvPowerSeries (Fin 2) R):
   coeff (ix (m+1) k) ((X 0:MvPowerSeries (Fin 2) R)*f)=coeff (ix m k) f:=by
 rw [X_def,jq ix hix,coeff_add_monomial_mul,one_mul]
lemma c7 (m k:ℕ) (f:MvPowerSeries (Fin 2) R):
   coeff (ix m (k+1)) ((X 1:MvPowerSeries (Fin 2) R)*f)=coeff (ix m k) f:=by
 rw [X_def,j7 ix hix,coeff_add_monomial_mul,one_mul]
lemma dR (k:ℕ) (f:MvPowerSeries (Fin 2) R):
   coeff (ix 0 k) ((X 0:MvPowerSeries (Fin 2) R)*f)=0:=by
 rw [X_def,coeff_monomial_mul,if_neg]
 intro h
 have h0:=h 0
 simp [hix] at h0
lemma cn (m:ℕ) (f:MvPowerSeries (Fin 2) R):
   coeff (ix m 0) ((X 1:MvPowerSeries (Fin 2) R)*f)=0:=by
 rw [X_def,coeff_monomial_mul,if_neg]
 intro h
 have h0:=h 1
 simp [hix] at h0
end idx
lemma cZ (d:Fin 2 →₀ ℕ) (n:ℕ) [n.AtLeastTwo] (F:MvPowerSeries (Fin 2) R):
   coeff d ((OfNat.ofNat n:MvPowerSeries (Fin 2) R)*F)=(OfNat.ofNat n:R)*coeff d F:=by
 have e: (OfNat.ofNat n:MvPowerSeries (Fin 2) R)=C (OfNat.ofNat n:R):=(map_ofNat C n).symm
 rw [e,coeff_C_mul]
lemma c2 (d:Fin 2 →₀ ℕ) (F:MvPowerSeries (Fin 2) R):
   coeff d (2*F)=2*coeff d F:=cZ d 2 F
lemma c4 (d:Fin 2 →₀ ℕ) (F:MvPowerSeries (Fin 2) R):
   coeff d (4*F)=4*coeff d F:=cZ d 4 F
lemma lW (d:Fin 2 →₀ ℕ) (F:MvPowerSeries (Fin 2) R):
   coeff d (214*F)=214*coeff d F:=cZ d 214 F
lemma lX (d:Fin 2 →₀ ℕ) (F:MvPowerSeries (Fin 2) R):
   coeff d (260*F)=260*coeff d F:=cZ d 260 F
lemma dZ (d:Fin 2 →₀ ℕ) (F:MvPowerSeries (Fin 2) R):
   coeff d (1296*F)=1296*coeff d F:=cZ d 1296 F
lemma iA (i:Fin 2) (d:Fin 2 →₀ ℕ) (f:MvPowerSeries (Fin 2) R):
   coeff d ((X i:MvPowerSeries (Fin 2) R)*pderiv R i f)=(d i:R)*coeff d f:=by
 rw [X_def,coeff_monomial_mul]
 split_ifs with h
 · rw [coeff_pderiv,one_mul]
   have e:d-nq i 1+nq i 1=d:=tsub_add_cancel_of_le h
   rw [e]
   have h1:1≤d i:=by simpa using h i
   have a0: (d-nq i 1:Fin 2 →₀ ℕ) i+1=d i:=by
     simp only [Finsupp.coe_tsub,Pi.sub_apply,Finsupp.single_eq_same]
     omega
   have e2: (((d-nq i 1:Fin 2 →₀ ℕ) i:ℕ):R)+1=(d i:R):=by
     rw [← a0]
     push_cast
     ring
   rw [e2]
   ring
 · have h1:d i=0:=by
     by_contra a1
     apply h
     intro j
     by_cases hj:j=i
     · subst hj
       simp
       omega
     · simp [Finsupp.single_eq_of_ne hj]
   rw [h1]
   simp
variable (th:Fin 2 → Derivation R (MvPowerSeries (Fin 2) R) (MvPowerSeries (Fin 2) R))
variable (hth:∀i,th i=(X i:MvPowerSeries (Fin 2) R)•pderiv R i)
section euler
include hth
lemma eJ (i:Fin 2) (f:MvPowerSeries (Fin 2) R):
   th i f=(X i:MvPowerSeries (Fin 2) R)*pderiv R i f:=by
 rw [hth]
 rfl
lemma dJ (i:Fin 2):th i (X i:MvPowerSeries (Fin 2) R)=X i:=by
 rw [eJ th hth,pderiv_X_self,mul_one]
lemma dU {i j:Fin 2} (h:j≠i):th i (X j:MvPowerSeries (Fin 2) R)=0:=by
 rw [eJ th hth,pderiv_X_of_ne h,mul_zero]
lemma bo (i:Fin 2) (d:Fin 2 →₀ ℕ) (f:MvPowerSeries (Fin 2) R):
   coeff d (th i f)=(d i:R)*coeff d f:=by
 rw [eJ th hth]
 exact iA i d f
end euler
section xi
variable (cx cy:ℕ→ R) (xi:MvPowerSeries (Fin 2) R)
variable (hxi:∀m k,coeff (ix m k) xi=cx m*cy k)
variable (hcx1:cx 1=0) (hcx:∀i:ℕ,((i:R)+2)*cx (i+2)=4* ((i:R)+1)*cx i)
variable (hcy1:cy 1=0)
variable (hcy:∀j:ℕ,((j:R)+2)*cy (j+2)=-1296* ((j:R)+1)*cy j)
include hix hth hxi hcx1 hcx in
lemma m0:th 0 xi-4* ((X 0:MvPowerSeries (Fin 2) R)* ((X 0:MvPowerSeries (Fin 2) R)*th 0 xi))=
   4* ((X 0:MvPowerSeries (Fin 2) R)* ((X 0:MvPowerSeries (Fin 2) R)*xi)):=by
 ext d
 rw [← i4 ix hix d]
 generalize d 0=m
 generalize d 1=k
 rw [map_sub,c4,c4]
 rcases m with _ | m
 · rw [dR ix hix,dR ix hix,bo th hth,bP ix hix]
   simp
 rcases m with _ | i
 · simp only [d4 ix hix,dR ix hix,bo th hth,bP ix hix,hxi,hcx1]
   simp
 · simp only [d4 ix hix,bo th hth,bP ix hix,hxi]
   push_cast
   linear_combination cy k*hcx i
include hix hth hxi hcy1 hcy in
lemma m1:th 1 xi+1296* ((X 1:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)*th 1 xi))=
   -(1296* ((X 1:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)*xi))):=by
 ext d
 rw [← i4 ix hix d]
 generalize d 0=m
 generalize d 1=k
 rw [map_add,map_neg,dZ,dZ]
 rcases k with _ | k
 · rw [cn ix hix,cn ix hix,bo th hth,bR ix hix]
   simp
 rcases k with _ | j
 · simp only [c7 ix hix,cn ix hix,bo th hth,bR ix hix,hxi,hcy1]
   simp
 · simp only [c7 ix hix,bo th hth,bR ix hix,hxi]
   push_cast
   linear_combination cx m*hcy j
include hix hth hxi hcx1 hcx in
lemma lY (S:MvPowerSeries (Fin 2) R) (m:ℕ):
   coeff (ix (m+1) m) (((C (m:R)+1)*S-
     4*C (m:R)* ((X 0:MvPowerSeries (Fin 2) R)* ((X 0:MvPowerSeries (Fin 2) R)*S))-
     (th 0 S-4* ((X 0:MvPowerSeries (Fin 2) R)* ((X 0:MvPowerSeries (Fin 2) R)*th 0 S))))*xi)=0:=by
 have hL:th 0 (S*xi)=S*th 0 xi+xi*th 0 S:=by
   rw [Derivation.leibniz]
   simp only [smul_eq_mul]
 have hP:=m0 ix hix th hth cx cy xi hxi hcx1 hcx
 have key: ((C (m:R)+1)*S-
     4*C (m:R)* ((X 0:MvPowerSeries (Fin 2) R)* ((X 0:MvPowerSeries (Fin 2) R)*S))-
     (th 0 S-4* ((X 0:MvPowerSeries (Fin 2) R)* ((X 0:MvPowerSeries (Fin 2) R)*th 0 S))))*xi=
     C (m:R)* (S*xi)+S*xi-th 0 (S*xi)+
       4* ((X 0:MvPowerSeries (Fin 2) R)* ((X 0:MvPowerSeries (Fin 2) R)*th 0 (S*xi)))-
       4* (C (m:R)* ((X 0:MvPowerSeries (Fin 2) R)* ((X 0:MvPowerSeries (Fin 2) R)* (S*xi))))+
       4* ((X 0:MvPowerSeries (Fin 2) R)* ((X 0:MvPowerSeries (Fin 2) R)* (S*xi))):=by
   rw [hL]
   linear_combination S*hP
 rw [key]
 rcases m with _ | j
 · simp only [map_add,map_sub,coeff_C_mul,c4,bo th hth,bP ix hix,d4 ix hix,dR ix hix]
   push_cast
   ring
 · simp only [map_add,map_sub,coeff_C_mul,c4,bo th hth,bP ix hix,d4 ix hix]
   push_cast
   ring
include hix hth hxi hcy1 hcy in
lemma lZ (S:MvPowerSeries (Fin 2) R) (m:ℕ):
   coeff (ix m (m+1)) (((C (m:R)+1)*S+
     1296*C (m:R)* ((X 1:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)*S))-
     (th 1 S+1296* ((X 1:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)*th 1 S))))*xi)=0:=by
 have hL:th 1 (S*xi)=S*th 1 xi+xi*th 1 S:=by
   rw [Derivation.leibniz]
   simp only [smul_eq_mul]
 have hP:=m1 ix hix th hth cx cy xi hxi hcy1 hcy
 have key: ((C (m:R)+1)*S+
     1296*C (m:R)* ((X 1:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)*S))-
     (th 1 S+1296* ((X 1:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)*th 1 S))))*xi=
     C (m:R)* (S*xi)+S*xi-th 1 (S*xi)-
       1296* ((X 1:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)*th 1 (S*xi)))+
       1296* (C (m:R)* ((X 1:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)* (S*xi))))-
       1296* ((X 1:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)* (S*xi))):=by
   rw [hL]
   linear_combination S*hP
 rw [key]
 rcases m with _ | j
 · simp only [map_add,map_sub,coeff_C_mul,dZ,bo th hth,bR ix hix,c7 ix hix,cn ix hix]
   push_cast
   ring
 · simp only [map_add,map_sub,coeff_C_mul,dZ,bo th hth,bR ix hix,c7 ix hix]
   push_cast
   ring
variable (G H E:MvPowerSeries (Fin 2) R)
variable (I0: (X 1:MvPowerSeries (Fin 2) R)* (G- (1-4* (X 0:MvPowerSeries (Fin 2) R)^2)*th 0 G)+
   (X 0:MvPowerSeries (Fin 2) R)* (H- (1+1296* (X 1:MvPowerSeries (Fin 2) R)^2)*th 1 H)=
 (X 1:MvPowerSeries (Fin 2) R)* (1-2* (X 0:MvPowerSeries (Fin 2) R)* (X 1:MvPowerSeries (Fin 2) R))*E-
   214* (X 0:MvPowerSeries (Fin 2) R)* (X 1:MvPowerSeries (Fin 2) R))
variable (I1: (X 1:MvPowerSeries (Fin 2) R)* (1-4* (X 0:MvPowerSeries (Fin 2) R)^2)*G+
   (X 0:MvPowerSeries (Fin 2) R)* (1+1296* (X 1:MvPowerSeries (Fin 2) R)^2)*H=
 (X 1:MvPowerSeries (Fin 2) R)* (1-4* (X 0:MvPowerSeries (Fin 2) R)* (X 1:MvPowerSeries (Fin 2) R))*E-
   260* (X 0:MvPowerSeries (Fin 2) R)* (X 1:MvPowerSeries (Fin 2) R))
include hix hth hxi hcx1 hcx hcy1 hcy I0 I1 in
lemma gj (m:ℕ):
   ((m:R)+1)*coeff (ix (m+1) m) (E*xi)-
     (2+4* (m:R))*coeff (ix m m) ((X 1:MvPowerSeries (Fin 2) R)* (E*xi))-
     (214+260* (m:R))* (cx m*cy m)=0:=by
 have hA:=lY ix hix th hth cx cy xi hxi hcx1 hcx G m
 have hB:=lZ ix hix th hth cx cy xi hxi hcy1 hcy H m
 have a0: (X 1:MvPowerSeries (Fin 2) R)* (((C (m:R)+1)*G-
     4*C (m:R)* ((X 0:MvPowerSeries (Fin 2) R)* ((X 0:MvPowerSeries (Fin 2) R)*G))-
     (th 0 G-4* ((X 0:MvPowerSeries (Fin 2) R)* ((X 0:MvPowerSeries (Fin 2) R)*th 0 G))))*xi)+
     (X 0:MvPowerSeries (Fin 2) R)* (((C (m:R)+1)*H+
     1296*C (m:R)* ((X 1:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)*H))-
     (th 1 H+1296* ((X 1:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)*th 1 H))))*xi)=
     C (m:R)* ((X 1:MvPowerSeries (Fin 2) R)* (E*xi))+ (X 1:MvPowerSeries (Fin 2) R)* (E*xi)-
     2* ((X 0:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)*
       ((X 1:MvPowerSeries (Fin 2) R)* (E*xi))))-
     4* (C (m:R)* ((X 0:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)*
       ((X 1:MvPowerSeries (Fin 2) R)* (E*xi)))))-
     214* ((X 0:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)*xi))-
     260* (C (m:R)* ((X 0:MvPowerSeries (Fin 2) R)* ((X 1:MvPowerSeries (Fin 2) R)*xi))):=by
   linear_combination xi*I0+C (m:R)*xi*I1
 have hc:=congrArg (coeff (ix (m+1) (m+1))) a0
 simp only [map_add,map_sub,c7 ix hix,d4 ix hix,coeff_C_mul,c2,c4,lW,lX,hxi] at hc
 linear_combination-hc+hA+hB
end xi
end ps
section conv
open PowerSeries
variable {R:Type*} [CommRing R]
lemma p2 (k:ℕ) (F:R⟦X⟧):coeff k (2*F)=2*coeff k F:=by
 have e: (2:R⟦X⟧)=C (2:R):=(map_ofNat C 2).symm
 rw [e,coeff_C_mul]
lemma p4 (k:ℕ) (F:R⟦X⟧):coeff k (4*F)=4*coeff k F:=by
 have e: (4:R⟦X⟧)=C (4:R):=(map_ofNat C 4).symm
 rw [e,coeff_C_mul]
lemma p6 (k:ℕ) (F:R⟦X⟧):coeff k (6*F)=6*coeff k F:=by
 have e: (6:R⟦X⟧)=C (6:R):=(map_ofNat C 6).symm
 rw [e,coeff_C_mul]
lemma fL (f:R⟦X⟧) (n:ℕ):
   coeff n (X*derivative R f)=(n:R)*coeff n f:=by
 rcases n with _ | k
 · simp
 · rw [coeff_succ_X_mul,coeff_derivative]
   push_cast
   ring
lemma lG: (1-4*X)*derivative R (nv fun n=> (n2 n:R))=
   2* (nv fun n=> (n2 n:R)):=by
 ext n
 rw [sub_mul,one_mul,mul_assoc,map_sub,p4,p2,coeff_derivative,coeff_mk,coeff_mk]
 rcases n with _ | k
 · rw [coeff_zero_X_mul]
   have h1:n2 1=2:=rfl
   simp [h1]
 · rw [coeff_succ_X_mul,coeff_derivative,coeff_mk]
   have h1:=congrArg (Nat.cast:ℕ→ R) (nk (k+1))
   push_cast at h1
   push_cast
   linear_combination h1
lemma lF:derivative R (1-4*X:R⟦X⟧)=-4:=by
 have h4:derivative R (4:R⟦X⟧)=0:=(derivative R).map_natCast 4
 rw [map_sub,(derivative R).leibniz,derivative_X,h4,derivative_one]
 simp
lemma lH (β c:ℕ→ R) (h0:β 0=c 0)
   (hrec:∀j:ℕ,((j:R)+2)*β (j+1)-2* (2* (j:R)+3)*β j=c (j+1)):
   nv c=(1-4*X)*derivative R (X*nv β)-2* (X*nv β):=by
 have hl:derivative R (X*nv β)=X*derivative R (nv β)+nv β:=by
   rw [(derivative R).leibniz,derivative_X]
   simp only [smul_eq_mul,mul_one]
 rw [hl,show (1-4*X)* (X*derivative R (nv β)+nv β)-2* (X*nv β)=
   nv β+X*derivative R (nv β)-X* (6*nv β+4* (X*derivative R (nv β))) by ring]
 ext n
 rcases n with _ | k
 · simp [h0]
 · rw [map_sub,map_add,fL,coeff_succ_X_mul,map_add,p6,p4,fL]
   simp only [coeff_mk]
   have :=hrec k
   push_cast
   linear_combination-this
lemma lx (B:R⟦X⟧):
   derivative R (X* (B* ((1-4*X)*nv fun n=> (n2 n:R))))=
     ((1-4*X)*derivative R (X*B)-2* (X*B))* (nv fun n=> (n2 n:R)):=by
 rw [show X* (B* ((1-4*X)*nv fun n=> (n2 n:R)))=
     (X*B)* ((1-4*X)*nv fun n=> (n2 n:R)) by ring,
   (derivative R).leibniz (X*B),(derivative R).leibniz (1-4*X),lF]
 simp only [smul_eq_mul]
 linear_combination (X*B)* (lG (R:=R))
lemma kD (β c:ℕ→ R) (h0:β 0=c 0)
   (hrec:∀j:ℕ,((j:R)+2)*β (j+1)-2* (2* (j:R)+3)*β j=c (j+1)) (l:ℕ):
   ∃y:R,∑p∈antidiagonal l,c p.1* (n2 p.2:R)=((l:R)+1)*y:=by
 refine ⟨coeff l (nv β* ((1-4*X)*nv fun n=> (n2 n:R))), ?_⟩
 have hm:=coeff_mul l (nv c) (nv fun n=> (n2 n:R))
 simp only [coeff_mk] at hm
 rw [← hm,lH β c h0 hrec,← lx (nv β),coeff_derivative,coeff_succ_X_mul]
 ring
end conv
lemma ln (t:ℕ):∀k n:ℕ,2^t∣n+k+1 → 2^t∣2^k*n2 n:=by
 intro k
 induction k with
 | zero=>
   intro n h
   simpa using h.trans (Nat.succ_dvd_centralBinom n)
 | succ k ih=>
   intro n h
   have h1:=ih (n+1) (by rwa [show n+1+k+1=n+ (k+1)+1 by ring])
   have e:2^ (k+1)*n2 n* (2*n+1)=
       2^k*n2 (n+1)* (n+1):=by
     have :=nk n
     calc 2^ (k+1)*n2 n* (2*n+1)
         =2^k* (2* (2*n+1)*n2 n):=by ring
       _=2^k* ((n+1)*n2 (n+1)):=by rw [this]
       _=2^k*n2 (n+1)* (n+1):=by ring
   have h2:2^t∣2^ (k+1)*n2 n* (2*n+1):=by
     rw [e]
     exact Dvd.dvd.mul_right h1 _
   have a0:Nat.Coprime (2^t) (2*n+1):=by
     apply Nat.Coprime.pow_left
     rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
     omega
   exact a0.dvd_of_dvd_mul_right h2
section final
open MvPowerSeries
lemma gZ (R:Type*) [CommRing R] (cx:ℕ→ R)
   (a0:∀i,cx i=if i%2=0 then (n2 (i/2):R) else 0):cx 1=0:=by
 rw [a0]
 simp
lemma i2 (R:Type*) [CommRing R] (cy:ℕ→ R)
   (a0:∀i,cy i=if i%2=0 then (n2 (i/2):R)* (-324)^ (i/2) else 0):
   cy 1=0:=by
 rw [a0]
 simp
lemma gS (R:Type*) [CommRing R] (j:ℕ):
   ((j:R)+1)* (n2 (j+1):R)=2* (2* (j:R)+1)* (n2 j:R):=by
 have h:=congrArg (Nat.cast:ℕ→ R) (nk j)
 push_cast at h
 exact h
lemma h8 (R:Type*) [CommRing R] (cx:ℕ→ R)
   (a0:∀i,cx i=if i%2=0 then (n2 (i/2):R) else 0) (i:ℕ):
   ((i:R)+2)*cx (i+2)=4* ((i:R)+1)*cx i:=by
 obtain ⟨j,rfl | rfl⟩:=Nat.even_or_odd' i
 · simp only [a0,show (2*j+2)%2=0 by omega,show 2*j%2=0 by omega,if_true,
     show (2*j+2)/2=j+1 by omega,show 2*j/2=j by omega]
   push_cast
   linear_combination 2*gS R j
 · simp only [a0,show (2*j+1+2)%2=1 by omega,show (2*j+1)%2=1 by omega]
   simp
lemma i3 (R:Type*) [CommRing R] (cy:ℕ→ R)
   (a0:∀i,cy i=if i%2=0 then (n2 (i/2):R)* (-324)^ (i/2) else 0)
   (i:ℕ): ((i:R)+2)*cy (i+2)=-1296* ((i:R)+1)*cy i:=by
 obtain ⟨j,rfl | rfl⟩:=Nat.even_or_odd' i
 · simp only [a0,show (2*j+2)%2=0 by omega,show 2*j%2=0 by omega,if_true,
     show (2*j+2)/2=j+1 by omega,show 2*j/2=j by omega]
   push_cast
   linear_combination (-648:R)* (-324)^j*gS R j
 · simp only [a0,show (2*j+1+2)%2=1 by omega,show (2*j+1)%2=1 by omega]
   simp
lemma eE (R:Type*) [CommRing R] (cx cy:ℕ→ R) (cI:ℕ→ℤ)
   (a0:∀i,cx i=if i%2=0 then (n2 (i/2):R) else 0)
   (a1:∀i,cy i=if i%2=0 then (n2 (i/2):R)* (-324)^ (i/2) else 0)
   (a2:∀i,cI i=if i%2=0 then
     (260* ((i/2:ℕ):ℤ)+107)* (-324)^ (i/2)* (n2 (i/2):ℤ)^2 else 0)
   (i:ℕ): (214+260* (i:R))* (cx i*cy i)=2* ((cI i:ℤ):R):=by
 obtain ⟨j,rfl | rfl⟩:=Nat.even_or_odd' i
 · simp only [a0,a1,a2,show 2*j%2=0 by omega,if_true,show 2*j/2=j by omega]
   push_cast
   ring
 · simp only [a0,a1,a2,show (2*j+1)%2=1 by omega]
   simp
lemma gT (R:Type*) [CommRing R] (w:Rˣ) (hw: (w:R)=16):
   ∃iF:MvPowerSeries (Fin 2) R,(-68024448* (X 0:MvPowerSeries (Fin 2) R)^7* (X 1:MvPowerSeries (Fin 2) R)^7-34012224* (X 0:MvPowerSeries (Fin 2) R)^6* (X 1:MvPowerSeries (Fin 2) R)^7+64245312* (X 0:MvPowerSeries (Fin 2) R)^6* (X 1:MvPowerSeries (Fin 2) R)^6-60466176* (X 0:MvPowerSeries (Fin 2) R)^5* (X 1:MvPowerSeries (Fin 2) R)^6-24420042* (X 0:MvPowerSeries (Fin 2) R)^5* (X 1:MvPowerSeries (Fin 2) R)^5+22694499* (X 0:MvPowerSeries (Fin 2) R)^4* (X 1:MvPowerSeries (Fin 2) R)^5+4794633* (X 0:MvPowerSeries (Fin 2) R)^4* (X 1:MvPowerSeries (Fin 2) R)^4+46656* (X 0:MvPowerSeries (Fin 2) R)^3* (X 1:MvPowerSeries (Fin 2) R)^4-492318* (X 0:MvPowerSeries (Fin 2) R)^3* (X 1:MvPowerSeries (Fin 2) R)^3-477576* (X 0:MvPowerSeries (Fin 2) R)^2* (X 1:MvPowerSeries (Fin 2) R)^3+34065* (X 0:MvPowerSeries (Fin 2) R)^2* (X 1:MvPowerSeries (Fin 2) R)^2+24912* (X 0:MvPowerSeries (Fin 2) R)* (X 1:MvPowerSeries (Fin 2) R)^2-416* (X 0:MvPowerSeries (Fin 2) R)* (X 1:MvPowerSeries (Fin 2) R)+68* (X 1:MvPowerSeries (Fin 2) R)+16)*iF=1:=by
 refine ⟨invOfUnit _ w,mul_invOfUnit _ w ?_⟩
 have a0:constantCoeff (16:MvPowerSeries (Fin 2) R)=16:=map_ofNat _ 16
 rw [hw]
 simp [constantCoeff_X,a0]
lemma l4 (o:ℕ) (ho:Odd o) (m:ℕ) (hm: (o:ℤ)∣ (m:ℤ)+1) (cI:ℕ→ℤ)
   (ai:∀i,cI i=if i%2=0 then
     (260* ((i/2:ℕ):ℤ)+107)* (-324)^ (i/2)* (n2 (i/2):ℤ)^2 else 0):
   (o:ℤ)∣∑q∈antidiagonal m,cI q.1* (n2 q.2:ℤ):=by
 obtain ⟨r,hr⟩:=ho
 have h0: ((2*r+1:ℕ):ZMod o)=0:=by
   rw [← hr]
   exact o4 o
 have h2: (2:ZMod o)* (-(r:ZMod o))=1:=by
   push_cast at h0
   linear_combination-h0
 have af: (16:ZMod o)* (-(r:ZMod o))^4=1:=by
   linear_combination ((2:ZMod o)^3* (-(r:ZMod o))^3+ (2:ZMod o)^2* (-(r:ZMod o))^2+
     2* (-(r:ZMod o))+1)*h2
 obtain ⟨w,hw⟩:∃w: (ZMod o)ˣ,(w:ZMod o)=16:=
   ⟨⟨16,(-(r:ZMod o))^4,af,by rw [mul_comm];exact af⟩,rfl⟩
 obtain ⟨ix,a0⟩:∃ix:ℕ→ℕ→ (Fin 2 →₀ ℕ),
     ∀m k,ix m k=nq 0 m+nq 1 k:=⟨_,fun _ _=>rfl⟩
 obtain ⟨th,a1⟩:∃th:Fin 2 → Derivation (ZMod o) (MvPowerSeries (Fin 2) (ZMod o))
     (MvPowerSeries (Fin 2) (ZMod o)),
     ∀i,th i=(X i:MvPowerSeries (Fin 2) (ZMod o))•pderiv (ZMod o) i:=⟨_,fun _=>rfl⟩
 obtain ⟨cx,a2⟩:∃cx:ℕ→ ZMod o,
     ∀i,cx i=if i%2=0 then (n2 (i/2):ZMod o) else 0:=⟨_,fun _=>rfl⟩
 obtain ⟨cy,a3⟩:∃cy:ℕ→ ZMod o,
     ∀i,cy i=if i%2=0 then (n2 (i/2):ZMod o)* (-324)^ (i/2) else 0:=
   ⟨_,fun _=>rfl⟩
 obtain ⟨xi,b1⟩:∃xi:MvPowerSeries (Fin 2) (ZMod o),∀m k,coeff (ix m k) xi=cx m*cy k:=
   ⟨fun d=>cx (d 0)*cy (d 1),fun m k=>by
     show cx (ix m k 0)*cy (ix m k 1)=_
     rw [bP ix a0,bR ix a0]⟩
 obtain ⟨iF,hF⟩:=gT (ZMod o) w hw
 obtain ⟨G,H,E,-,I0,I1⟩:=gH (th 0) (th 1) (X 0:MvPowerSeries (Fin 2) (ZMod o)) (X 1) iF
   (dJ th a1 0) (dU th a1 (by decide)) (dU th a1 (by decide)) (dJ th a1 1) hF
 have star:=gj ix a0 th a1 cx cy xi b1 (gZ _ cx a2) (h8 _ cx a2)
   (i2 _ cy a3) (i3 _ cy a3) G H E I0 I1
 obtain ⟨y,hy⟩:=kD
   (fun j=>coeff (ix (j+1) j) (E*xi))
   (fun i=> (214+260* (i:ZMod o))* (cx i*cy i))
   (by
     have s:=star 0
     rw [cn ix a0] at s
     push_cast at s⊢
     linear_combination s)
   (by
     intro j
     have s:=star (j+1)
     rw [c7 ix a0] at s
     push_cast at s⊢
     linear_combination s) m
 have al: ((m:ZMod o)+1)=0:=by
   have :=(CharP.intCast_eq_zero_iff (ZMod o) o ((m:ℤ)+1)).mpr hm
   push_cast at this
   exact this
 rw [al,zero_mul] at hy
 have e1:∑p∈antidiagonal m,(214+260* (p.1:ZMod o))* (cx p.1*cy p.1)*
     (n2 p.2:ZMod o)=
     2* (((∑q∈antidiagonal m,cI q.1* (n2 q.2:ℤ):ℤ)):ZMod o):=by
   push_cast
   rw [mul_sum]
   apply sum_congr rfl
   intro p _
   rw [eE (ZMod o) cx cy cI a2 a3 ai]
   ring
 rw [e1] at hy
 have hz: (((∑q∈antidiagonal m,cI q.1* (n2 q.2:ℤ):ℤ)):ZMod o)=0:=by
   linear_combination (-(r:ZMod o))*hy-
     (((∑q∈antidiagonal m,cI q.1* (n2 q.2:ℤ):ℤ)):ZMod o)*h2
 exact (CharP.intCast_eq_zero_iff (ZMod o) o _).mp hz
lemma gI:∀m:ℕ,((m:ℤ)+1)∣∑j∈n3 (m/2+1),
   (260* (j:ℤ)+107)* (-324)^j* ((2*j).choose j:ℤ)^2*
     ((2* (m-2*j)).choose (m-2*j):ℤ):=by
 intro m
 obtain ⟨t,o,ho,a1⟩:=Nat.exists_eq_two_pow_mul_odd (n:=m+1) (by omega)
 have a2: (m:ℤ)+1=2^t* (o:ℤ):=by exact_mod_cast a1
 obtain ⟨cI,a0⟩:∃cI:ℕ→ℤ,∀i,cI i=if i%2=0 then
     (260* ((i/2:ℕ):ℤ)+107)* (-324)^ (i/2)* (n2 (i/2):ℤ)^2 else 0:=
   ⟨_,fun _=>rfl⟩
 have a3:∑q∈antidiagonal m,cI q.1* (n2 q.2:ℤ)=
     ∑j∈n3 (m/2+1),(260* (j:ℤ)+107)* (-324)^j* ((2*j).choose j:ℤ)^2*
       ((2* (m-2*j)).choose (m-2*j):ℤ):=by
   rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>cI i* (n2 j:ℤ)) m]
   rw [cX (fun i=>cI i* (n2 (m-i):ℤ))
     (fun i hi=>by simp only [a0,show ¬ (i%2=0) by omega,if_false,zero_mul]) m]
   apply sum_congr rfl
   intro j _
   simp only [a0,show 2*j%2=0 by omega,if_true,show 2*j/2=j by omega]
   rw [na,na]
 have ai: (o:ℤ)∣∑j∈n3 (m/2+1),(260* (j:ℤ)+107)* (-324)^j*
     ((2*j).choose j:ℤ)^2* ((2* (m-2*j)).choose (m-2*j):ℤ):=by
   rw [← a3]
   exact l4 o ho m ⟨2^t,by rw [a2];ring⟩ cI a0
 have al: (2:ℤ)^t∣∑j∈n3 (m/2+1),(260* (j:ℤ)+107)* (-324)^j*
     ((2*j).choose j:ℤ)^2* ((2* (m-2*j)).choose (m-2*j):ℤ):=by
   apply Finset.dvd_sum
   intro j hj
   have b2:2*j≤ m:=by
     have :=Finset.mem_range.mp hj
     omega
   have hd:=ln t (2*j) (m-2*j) ⟨o,by rw [← a1];omega⟩
   have b1: (2:ℤ)^t∣ (2:ℤ)^ (2*j)* (n2 (m-2*j):ℤ):=by
     exact_mod_cast hd
   rw [← na,← na]
   have e: (260* (j:ℤ)+107)* (-324)^j* (n2 j:ℤ)^2*
       (n2 (m-2*j):ℤ)=
       ((2:ℤ)^ (2*j)* (n2 (m-2*j):ℤ))*
         ((260* (j:ℤ)+107)* (-81)^j* (n2 j:ℤ)^2):=by
     rw [pow_mul,show (-324:ℤ)=2^2* (-81) by norm_num,mul_pow]
     ring
   rw [e]
   exact Dvd.dvd.mul_right b1 _
 have af:IsCoprime ((2:ℤ)^t) (o:ℤ):=by
   apply IsCoprime.pow_left
   obtain ⟨r,hr⟩:=ho
   exact ⟨-(r:ℤ),1,by rw [hr];push_cast;ring⟩
 rw [a2]
 exact af.mul_dvd al ai
end final
lemma fH (N i0:ℕ) (a0:i0<N) (f:ℕ→ℤ) (d v:ℤ) (hv:f i0=v)
   (hf:∀i,i<N → i≠i0 → d∣f i):
   d∣ (∑i∈range N,f i)-v:=by
 rw [← Finset.add_sum_erase (range N) f (mem_range.mpr a0),hv,
   show ∀a b:ℤ,a+b-a=b from fun a b=>by ring]
 apply dvd_sum
 intro i hi
 rw [mem_erase,mem_range] at hi
 exact hf i hi.2 hi.1
lemma gn (p k:ℕ) (a2:p.Prime) (a0:k≠0) (a1:k≠p):
   (p:ℤ)^2∣ (p.choose k:ℤ)^2:=by
 rcases lt_or_gt_of_ne a1 with h | h
 · apply pow_dvd_pow_of_dvd
   exact_mod_cast a2.dvd_choose_self a0 h
 · rw [nw h]
   simp
lemma gX (cI:ℕ→ℤ) (a0:∀i,cI i=if i%2=0 then
     (260* ((i/2:ℕ):ℤ)+107)* (-324)^ (i/2)* (n2 (i/2):ℤ)^2 else 0)
   (j:ℕ):
   cI (2*j)=(260* (j:ℤ)+107)* (-324)^j* (n2 j:ℤ)^2:=by
 rw [a0]
 simp only [show 2*j%2=0 by omega,if_true,show 2*j/2=j by omega]
lemma gz (cI:ℕ→ℤ) (a0:∀i,cI i=if i%2=0 then
     (260* ((i/2:ℕ):ℤ)+107)* (-324)^ (i/2)* (n2 (i/2):ℤ)^2 else 0)
   (i:ℕ) (hi:i%2=1):cI i=0:=by
 rw [a0]
 simp only [show ¬ (i%2=0) by omega,if_false]
lemma d7 (p m:ℕ) [Fact p.Prime] (hp:p=2*m+1) (r:ℕ) (hr:r≤ m):
   (n2 r:ZMod p)=(-4)^r* (m.choose r:ZMod p):=by
 induction r with
 | zero=>simp
 | succ r ih=>
   have a2:=ih (by omega)
   have h1: ((r:ZMod p)+1)* (n2 (r+1):ZMod p)=
       2* (2* (r:ZMod p)+1)* (n2 r:ZMod p):=by
     have :=congrArg (fun t:ℕ=> (t:ZMod p)) (nk r)
     push_cast at this
     linear_combination this
   have h2: (m.choose (r+1):ZMod p)* ((r:ZMod p)+1)=
       (m.choose r:ZMod p)* ((m:ZMod p)-r):=by
     have :=congrArg (fun t:ℕ=> (t:ZMod p)) (Nat.choose_succ_right_eq m r)
     push_cast [show r≤ m by omega] at this
     exact this
   have a1: (2* (m:ZMod p)+1)=0:=by
     have h0: ((2*m+1:ℕ):ZMod p)=0:=by
       rw [← hp];exact o4 p
     exact_mod_cast h0
   have a0: ((r:ZMod p)+1)≠0:=by
     have h': ((r+1:ℕ):ZMod p)≠0:=by
       rw [Ne,nA (ZMod p) p]
       intro hd
       have :=o5 (by omega) hd
       omega
     exact_mod_cast h'
   apply mul_left_cancel₀ a0
   linear_combination h1+2* (2* (r:ZMod p)+1)*a2+
     (2* (-4:ZMod p)^r* (m.choose r:ZMod p))*a1- (-4:ZMod p)^ (r+1)*h2
lemma kO (h3:∀m:ℕ,((m:ℤ)+1)∣∑j∈n3 (m/2+1),
     (260* (j:ℤ)+107)* (-324)^j* ((2*j).choose j:ℤ)^2*
       ((2* (m-2*j)).choose (m-2*j):ℤ))
   (cI:ℕ→ℤ) (a0:∀i,cI i=if i%2=0 then
     (260* ((i/2:ℕ):ℤ)+107)* (-324)^ (i/2)* (n2 (i/2):ℤ)^2 else 0):
   ∃B:ℕ→ℤ,B 0=cI 0∧
     ∀m:ℕ,((m:ℤ)+2)*B (m+1)-2* (2* (m:ℤ)+3)*B m=cI (m+1):=by
 have af:∀j,cI (2*j)=(260* (j:ℤ)+107)* (-324)^j* (n2 j:ℤ)^2:=
   gX cI a0
 have a1:∀i,i%2=1 → cI i=0:=gz cI a0
 let e:ℕ→ℤ:=fun m=>∑q∈antidiagonal m,cI q.1* (n2 q.2:ℤ)
 have he:∀m:ℕ,((m:ℤ)+1)∣e m:=by
   intro m
   have a2:e m=∑j∈n3 (m/2+1),
       (260* (j:ℤ)+107)* (-324)^j* ((2*j).choose j:ℤ)^2*
         ((2* (m-2*j)).choose (m-2*j):ℤ):=by
     simp only [e]
     rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>cI i* (n2 j:ℤ)) m]
     rw [cX (fun i=>cI i* (n2 (m-i):ℤ))
       (fun i hi=>by simp only [a1 i hi,zero_mul]) m]
     apply sum_congr rfl
     intro j _
     rw [af,na,na]
   rw [a2]
   exact h3 m
 let E:ℕ→ℤ:=fun m=>e m/ ((m:ℤ)+1)
 have hE:∀m:ℕ,((m:ℤ)+1)*E m=∑q∈antidiagonal m,cI q.1* (n2 q.2:ℤ):=
   fun m=>Int.mul_ediv_cancel' (he m)
 let B:ℕ→ℤ:=fun m=>∑p∈antidiagonal m,E p.1* (n2 p.2:ℤ)
 have a3:B 0=cI 0:=by
   have :=hE 0
   simp only [B,Nat.cast_zero,zero_add,one_mul,Finset.Nat.antidiagonal_zero,sum_singleton,
     Nat.centralBinom_zero,nV,mul_one] at this⊢
   exact this
 exact ⟨B,a3,fun m=>i6 cI E hE m⟩
lemma lQ (p m:ℕ) (af:p.Prime) (hp:p=2*m+1) (cI B:ℕ→ℤ)
   (a1:∀i,cI i=if i%2=0 then
     (260* ((i/2:ℕ):ℤ)+107)* (-324)^ (i/2)* (n2 (i/2):ℤ)^2 else 0)
   (b1:B 0=cI 0)
   (hrec:∀m:ℕ,((m:ℤ)+2)*B (m+1)-2* (2* (m:ℤ)+3)*B m=cI (m+1)):
   T p≡p* (130* ((-324)^m* (n2 m:ℤ)^2)+B (2*m)) [ZMOD (p:ℤ)^2]:=by
 have b3:∀j,cI (2*j)=(260* (j:ℤ)+107)* (-324)^j* (n2 j:ℤ)^2:=
   gX cI a1
 have al:∀i,i%2=1 → cI i=0:=gz cI a1
 let col:ℕ→ℤ:=fun k=>∑i∈range p,(i.choose k:ℤ)^2
 have hT:T p=∑j∈range p,(-324:ℤ)^j* (n2 j:ℤ)^2*
       (130* ((2* (j:ℤ)+1)* (p.choose (2*j+1):ℤ)^2))+
     ∑j∈range p,cI (2*j)*col (2*j):=by
   have step:T p=∑j∈range p,(-324:ℤ)^j* (n2 j:ℤ)^2*
       ∑k∈range p,(260* (k:ℤ)+237)* (k.choose (2*j):ℤ)^2:=by
     unfold T
     rw [sum_congr rfl (fun k hk=>by rw [eQ p k (mem_range.mp hk)])]
     simp only [mul_sum]
     rw [sum_comm]
     apply sum_congr rfl
     intro j _
     apply sum_congr rfl
     intro k _
     ring
   rw [step,← sum_add_distrib]
   apply sum_congr rfl
   intro j _
   have hw:=i5 p (2*j)
   push_cast at hw
   have ai:∑k∈range p,(260* (k:ℤ)+237)* (k.choose (2*j):ℤ)^2=
       130*∑k∈range p,(2* (k:ℤ)-2*j+1)* (k.choose (2*j):ℤ)^2+
         (260* (j:ℤ)+107)*∑k∈range p,(k.choose (2*j):ℤ)^2:=by
     rw [mul_sum,mul_sum,← sum_add_distrib]
     apply sum_congr rfl
     intro k _
     ring
   rw [ai,hw,b3]
   simp only [col]
   ring
 have b2:∑j∈range p,cI (2*j)*col (2*j)=
     ∑i∈range (4*m+1+1),B i* (-(p.choose (i+1):ℤ)^2*
       (2* (p:ℤ)-3* (i:ℤ)-3)):=by
   have a2:=cX (fun i=>cI i*col i) (fun i hi=>by simp only [al i hi,zero_mul])
     (4*m+1)
   rw [show (4*m+1)/2+1=p by omega] at a2
   rw [← a2,abel cI B col b1 hrec (4*m+1)]
   have bz:col (4*m+1+1)=0:=dL p _ (by omega)
   rw [bz,mul_zero,add_zero]
   apply sum_congr rfl
   intro i _
   simp only [col]
   rw [eK p i]
 rw [hT,b2,Int.modEq_iff_dvd]
 have a3: (p:ℤ)=2* (m:ℤ)+1:=by exact_mod_cast hp
 have a0:p.choose (2*m+1)=1:=by rw [← hp];exact Nat.choose_self p
 have d1: (p:ℤ)^2∣ (∑j∈range p,(-324:ℤ)^j* (n2 j:ℤ)^2*
       (130* ((2* (j:ℤ)+1)* (p.choose (2*j+1):ℤ)^2)))-
       (-324:ℤ)^m* (n2 m:ℤ)^2* (130* (p:ℤ)):=by
   apply fH p m (by omega)
   · simp only [a0,nV]
     linear_combination (-130* ((-324:ℤ)^m* (n2 m:ℤ)^2))*a3
   · intro j hj ch
     exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left
       (gn p (2*j+1) af (by omega) (by omega)) _) _) _
 have d2: (p:ℤ)^2∣ (∑i∈range (4*m+1+1),B i* (-(p.choose (i+1):ℤ)^2*
       (2* (p:ℤ)-3* (i:ℤ)-3)))-B (2*m)* (p:ℤ):=by
   apply fH (4*m+1+1) (2*m) (by omega)
   · simp only [a0,nV]
     push_cast
     linear_combination (-3*B (2*m))*a3
   · intro i hi c3
     apply Dvd.dvd.mul_left
     apply Dvd.dvd.mul_right
     rw [dvd_neg]
     exact gn p (i+1) af (by omega) (by omega)
 obtain ⟨k1,c0⟩:=d1
 obtain ⟨k2,c1⟩:=d2
 refine ⟨-(k1+k2), ?_⟩
 linear_combination (-1:ℤ)*c0-c1
lemma kB (p m:ℕ) (a0:p.Prime) (hp:p=2*m+1) (h5:5≤p):
   (-324:ℤ)^m* (n2 m:ℤ)^2≡ (-1)^m [ZMOD p]:=by
 have :=Fact.mk a0
 have a1:=d7 p m hp m le_rfl
 rw [Nat.choose_self,nV,mul_one] at a1
 have a3:¬p∣72:=by
   intro hd
   have h':p∣2^3*3^2:=by simpa using hd
   rcases (Nat.Prime.dvd_mul a0).mp h' with h | h
   · have :=o5 (by norm_num) (a0.dvd_of_dvd_pow h);omega
   · have :=o5 (by norm_num) (a0.dvd_of_dvd_pow h);omega
 have a2: (72:ZMod p)≠0:=by
   intro h0
   apply a3
   have h1: ((72:ℕ):ZMod p)=0:=by exact_mod_cast h0
   exact (nA (ZMod p) p 72).mp h1
 have hF:=ZMod.pow_card_sub_one_eq_one a2
 rw [show p-1=2*m by omega,pow_mul] at hF
 rw [← ZMod.intCast_eq_intCast_iff]
 push_cast
 rw [a1]
 have e1: ((-4:ZMod p)^m)^2=16^m:=by
   rw [← pow_mul,pow_mul'];norm_num
 have e2: (-324:ZMod p)^m*16^m=(-1)^m* (72^2)^m:=by
   rw [← mul_pow,← mul_pow];norm_num
 rw [e1,e2,hF,mul_one]
lemma g9 (p m:ℕ) (hp:p=2*m+1):jacobiSym (-1) p=(-1)^m:=by
 rw [jacobiSym.at_neg_one ⟨m,hp⟩]
 rcases Nat.even_or_odd m with he | ho
 · rw [ZMod.χ₄_nat_one_mod_four (by obtain ⟨r,hr⟩:=he;omega),he.neg_one_pow]
 · rw [ZMod.χ₄_nat_three_mod_four (by obtain ⟨r,hr⟩:=ho;omega),ho.neg_one_pow]
lemma l5 (p m:ℕ) (a0:p.Prime) (hp:p=2*m+1) (h5:5≤p) (cI B:ℕ→ℤ)
   (a2:∀i,cI i=if i%2=0 then
     (260* ((i/2:ℕ):ℤ)+107)* (-324)^ (i/2)* (n2 (i/2):ℤ)^2 else 0)
   (a1:B 0=cI 0)
   (hrec:∀m:ℕ,((m:ℤ)+2)*B (m+1)-2* (2* (m:ℤ)+3)*B m=cI (m+1))
   (hB:B (2*m)≡107 [ZMOD p]):
   T p≡p* (130*jacobiSym (-1) p+107) [ZMOD (p:ℤ)^2]:=by
 have h1:=lQ p m a0 hp cI B a2 a1 hrec
 have h2:=kB p m a0 hp h5
 rw [g9 p m hp]
 refine h1.trans ?_
 have h3:130* ((-324:ℤ)^m* (n2 m:ℤ)^2)+B (2*m)≡
     130* (-1)^m+107 [ZMOD p]:=(h2.mul_left 130).add hB
 have h4:=Int.ModEq.mul_left' (c:=(p:ℤ)) h3
 rw [sq (p:ℤ)]
 exact h4
lemma lB:T 5≡5* (130*jacobiSym (-1) 5+107) [ZMOD (5:ℤ)^2]:=by
 rw [g9 5 2 rfl]
 have hT:T 5=4753537385:=by
   unfold T a
   simp only [n6,Finset.sum_range_zero]
   norm_num [Nat.choose]
 rw [hT]
 decide
lemma iO (p m:ℕ) [Fact p.Prime] (hp:p=2*m+1) (j:ℕ) (hj:j≤2*m):
   ((2*m).choose j:ZMod p)=(-1)^j:=by
 induction j with
 | zero=>simp
 | succ j ih=>
   have h1:=Nat.choose_succ_succ (2*m) j
   have a0:p∣ (2*m+1).choose (j+1):=by
     rw [← hp]
     exact (Fact.out:p.Prime).dvd_choose_self (by omega) (by omega)
   have h0: (((2*m+1).choose (j+1):ℕ):ZMod p)=0:=
     (nA (ZMod p) p _).mpr a0
   rw [h1] at h0
   push_cast at h0
   rw [ih (by omega)] at h0
   rw [pow_succ]
   linear_combination h0
section mainpoly
open Polynomial
lemma k8 {A:Type*} [CommRing A] (m:ℕ) (b c:A)
   (a1:∀j≤2*m,((2*m).choose j:A)=(-1)^j) (j:ℕ):
   ((C b*X+C c)^ (2*m)).coeff j=
     if j≤2*m then (-1)^j*b^j*c^ (2*m-j) else 0:=by
 rw [add_pow,finsetSum_coeff]
 have a0:∀k∈range (2*m+1),
     ((C b*X)^k*C c^ (2*m-k)* ((2*m).choose k:A[X])).coeff j=
       if j=k then b^k*c^ (2*m-k)* ((2*m).choose k:A) else 0:=by
   intro k _
   rw [show (C b*X)^k*C c^ (2*m-k)* ((2*m).choose k:A[X])=
     C (b^k*c^ (2*m-k)* ((2*m).choose k:A))*X^k by
       simp only [mul_pow,map_mul,map_pow,map_natCast];ring]
   rw [coeff_C_mul_X_pow]
 rw [sum_congr rfl a0,sum_ite_eq]
 split_ifs with h1 h2 h2
 · rw [a1 j h2];ring
 · simp only [mem_range] at h1;omega
 · simp only [mem_range] at h1;omega
 · rfl
lemma kF {A:Type*} [CommRing A] (m:ℕ) (b c:A)
   (a3:∀j≤2*m,((2*m).choose j:A)=(-1)^j) (M:A[X])
   (hM:M.natDegree≤4*m+1):
   b^ (2*m+1)* (M* (C b*X+C c)^ (2*m)).coeff (2*m)-
       c^ (2*m+1)* (M* (C b*X+C c)^ (2*m)).coeff (4*m+1)=
     ∑i∈range (4*m+2),M.coeff i* (-c)^i*b^ (4*m+1-i):=by
 have a2:M=∑i∈range (4*m+2),C (M.coeff i)*X^i:=by
   conv_lhs=>rw [M.as_sum_range' (4*m+2) (by omega)]
   simp only [C_mul_X_pow_eq_monomial]
 have hc:∀n,(M* (C b*X+C c)^ (2*m)).coeff n=
     ∑i∈range (4*m+2),M.coeff i*
       (if i≤n then ((C b*X+C c)^ (2*m)).coeff (n-i) else 0):=by
   intro n
   conv_lhs=>rw [a2]
   rw [sum_mul,finsetSum_coeff]
   apply sum_congr rfl
   intro i _
   rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
 rw [hc,hc,mul_sum,mul_sum,← sum_sub_distrib]
 apply sum_congr rfl
 intro i hi
 rw [mem_range] at hi
 simp only [k8 m b c a3]
 by_cases h:i≤2*m
 · rw [if_pos h,if_pos (by omega :2*m-i≤2*m),if_pos (by omega :i≤4*m+1),
     if_neg (by omega :¬ (4*m+1-i≤2*m))]
   have a0:2*m- (2*m-i)=i:=by omega
   have a1:4*m+1-i=(2*m+1)+ (2*m-i):=by omega
   rw [a0,a1,neg_pow c i,neg_one_pow_eq_pow_mod_two (2*m-i),
     neg_one_pow_eq_pow_mod_two i,show (2*m-i)%2=i%2 by omega]
   ring
 · obtain ⟨k,rfl⟩:∃k,i=2*m+1+k:=⟨i- (2*m+1),by omega⟩
   rw [if_neg h,if_pos (by omega :2*m+1+k≤4*m+1),
     if_pos (by omega :4*m+1- (2*m+1+k)≤2*m)]
   have a0:4*m+1- (2*m+1+k)=2*m-k:=by omega
   have a1:2*m- (2*m-k)=k:=by omega
   rw [a0,a1,neg_pow c,neg_one_pow_eq_pow_mod_two (2*m-k),
     neg_one_pow_eq_pow_mod_two (2*m+1+k)]
   rcases Nat.mod_two_eq_zero_or_one k with hk | hk
   · rw [show (2*m-k)%2=0 by omega,show (2*m+1+k)%2=1 by omega]
     ring
   · rw [show (2*m-k)%2=1 by omega,show (2*m+1+k)%2=0 by omega]
     ring
lemma ga {A:Type*} [CommRing A] (m:ℕ) (G D t:A):
   ((C G+C D*X)* ((X^2+C (1296*t^2))* (1-C 4*X^2))^m).natDegree≤
     4*m+1:=by
 have h1: (C G+C D*X:A[X]).natDegree≤1:=by compute_degree
 have h2: ((X^2+C (1296*t^2))* (1-C 4*X^2):A[X]).natDegree≤4:=by
   compute_degree
 calc _≤ (C G+C D*X:A[X]).natDegree+
       (((X^2+C (1296*t^2))* (1-C 4*X^2):A[X])^m).natDegree:=natDegree_mul_le
   _≤1+m*4:=add_le_add h1 (natDegree_pow_le.trans (Nat.mul_le_mul_left m h2))
   _=4*m+1:=by ring
lemma l0 {A:Type*} [CommRing A] [IsDomain A] (m:ℕ) (b c G D t S h0:A) (hb:b≠0)
   (a3:b*G-c*D=-S)
   (af: (c^2+1296*t^2*b^2)* (b^2-4*c^2)=h0):
   ∑i∈range (4*m+2),
       ((C G+C D*X)* ((X^2+C (1296*t^2))* (1-C 4*X^2))^m).coeff i*
         (-c)^i*b^ (4*m+1-i)=-S*h0^m:=by
 have a1:=ga m G D t
 obtain ⟨M,hM⟩:∃M:A[X],
     M=(C G+C D*X)* ((X^2+C (1296*t^2))* (1-C 4*X^2))^m:=⟨_,rfl⟩
 rw [← hM] at a1⊢
 have hinj:Function.Injective (algebraMap A (FractionRing A)):=
   IsFractionRing.injective A (FractionRing A)
 have ai:algebraMap A (FractionRing A) b≠0:=(map_ne_zero_iff _ hinj).mpr hb
 obtain ⟨y,a0⟩:∃y:FractionRing A,
     algebraMap A (FractionRing A) b*y=-algebraMap A (FractionRing A) c:=
   ⟨-algebraMap A (FractionRing A) c/algebraMap A (FractionRing A) b,by field_simp⟩
 apply hinj
 have hsum:algebraMap A (FractionRing A)
     (∑i∈range (4*m+2),M.coeff i* (-c)^i*b^ (4*m+1-i))=
     algebraMap A (FractionRing A) b^ (4*m+1)*M.eval₂ (algebraMap A (FractionRing A)) y:=by
   rw [eval₂_eq_sum_range' (algebraMap A (FractionRing A)) (by omega :M.natDegree<4*m+2),
     map_sum,mul_sum]
   apply sum_congr rfl
   intro i hi
   rw [mem_range] at hi
   have e:4*m+1=i+ (4*m+1-i):=by omega
   rw [map_mul,map_mul,map_pow,map_pow,map_neg,← a0]
   conv_rhs=>rw [e]
   ring
 have hN:algebraMap A (FractionRing A) b*
     (C G+C D*X).eval₂ (algebraMap A (FractionRing A)) y=algebraMap A (FractionRing A) (-S):=by
   simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_X]
   rw [← a3,map_sub,map_mul,map_mul]
   linear_combination algebraMap A (FractionRing A) D*a0
 have hH:algebraMap A (FractionRing A) b^4*
     ((X^2+C (1296*t^2))* (1-C 4*X^2)).eval₂ (algebraMap A (FractionRing A)) y=
     algebraMap A (FractionRing A) h0:=by
   simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_pow,eval₂_sub,eval₂_one]
   rw [← af]
   simp only [map_mul,map_add,map_sub,map_pow,map_ofNat]
   linear_combination (algebraMap A (FractionRing A) b*y-algebraMap A (FractionRing A) c)*
     (algebraMap A (FractionRing A) b^2-
       4* ((algebraMap A (FractionRing A) b*y)^2+algebraMap A (FractionRing A) c^2)-
       4* (1296*algebraMap A (FractionRing A) t^2*algebraMap A (FractionRing A) b^2))*a0
 have a2:M.eval₂ (algebraMap A (FractionRing A)) y=
     (C G+C D*X).eval₂ (algebraMap A (FractionRing A)) y*
       (((X^2+C (1296*t^2))* (1-C 4*X^2)).eval₂ (algebraMap A (FractionRing A)) y)^m:=by
   rw [hM,eval₂_mul,eval₂_pow]
 rw [hsum,a2,show algebraMap A (FractionRing A) (-S*h0^m)=
     algebraMap A (FractionRing A) (-S)*algebraMap A (FractionRing A) h0^m by
   rw [map_mul,map_pow],← hN,← hH]
 ring
lemma j6 (p m:ℕ) [Fact p.Prime] (hp:p=2*m+1) (b c S U V: (ZMod p)[X])
   (h:b^p*U-c^p*V=-(S^p* (X^ (2*m)* (1-C 4*X)^m))):
   b*contract p (X*U)-c*contract p (X*V)=-(X*S):=by
 have a0:p≠0:=(Fact.out:p.Prime).ne_zero
 have a3:∀f g: (ZMod p)[X],contract p (f-g)=contract p f-contract p g:=by
   intro f g;ext n;simp only [coeff_contract a0,coeff_sub]
 have a2:∀f: (ZMod p)[X],contract p (-f)=-contract p f:=by
   intro f;ext n;simp only [coeff_contract a0,coeff_neg]
 have af: ((1-C 4*X)^m: (ZMod p)[X]).natDegree≤ m:=by
   have h1: (1-C 4*X: (ZMod p)[X]).natDegree≤1:=by compute_degree
   calc _≤ m* (1-C 4*X: (ZMod p)[X]).natDegree:=natDegree_pow_le
     _≤ m*1:=Nat.mul_le_mul_left m h1
     _=m:=by ring
 have hQ:contract p (X^p* (1-C 4*X)^m)=(X: (ZMod p)[X]):=by
   ext n
   rw [coeff_contract a0,coeff_X_pow_mul',coeff_X]
   by_cases h0:n=0
   · subst h0
     rw [if_neg (show ¬ (p≤0*p) by omega),if_neg (show ¬ (1=0) by omega)]
   by_cases h1:n=1
   · subst h1
     rw [if_pos (show p≤1*p by omega),if_pos rfl,show 1*p-p=0 by omega,
       coeff_zero_eq_eval_zero]
     simp
   · have h2:2*p≤n*p:=Nat.mul_le_mul_right p (by omega)
     rw [if_neg (show ¬ (1=n) by omega),if_pos (show p≤n*p by omega)]
     exact coeff_eq_zero_of_natDegree_lt (by omega)
 have a1: (X: (ZMod p)[X])^p=X*X^ (2*m):=by
   rw [← pow_succ']
   exact congrArg (fun k=> (X: (ZMod p)[X])^k) hp
 have h2: (X*U)*expand (ZMod p) p b- (X*V)*expand (ZMod p) p c=
     -((X^p* (1-C 4*X)^m)*expand (ZMod p) p S):=by
   rw [ZMod.expand_card,ZMod.expand_card,ZMod.expand_card,a1]
   linear_combination X*h
 have h3:=congrArg (contract p) h2
 rw [a3,a2,contract_mul_expand a0,contract_mul_expand a0,contract_mul_expand a0,
   hQ] at h3
 linear_combination h3
lemma jH (p:ℕ) [Fact p.Prime] (b c x y P Q: (ZMod p)[X]) (D:ZMod p) (hD:D≠0)
   (af:x*b+y*c=C D) (a1:b.natDegree=7) (bz:b.coeff 0≠0)
   (hQ:Q.natDegree≤7) (b3:Q.coeff 0=0) (b2:b*P=c*Q):Q=0:=by
 have b1:b∣C D*Q:=⟨x*Q+y*P,by linear_combination (-Q)*af-y*b2⟩
 have hu:IsUnit (C D: (ZMod p)[X]):=isUnit_C.mpr hD.isUnit
 obtain ⟨r,hr⟩:=hu.dvd_mul_left.mp b1
 have ai:b≠0:=by
   rintro rfl
   simp at a1
 by_contra a3
 have a0:r≠0:=by
   rintro rfl
   apply a3
   rw [hr,mul_zero]
 have al:=natDegree_mul ai a0
 rw [← hr,a1] at al
 have c0:r.natDegree=0:=by omega
 have a2:Q.coeff 0=b.coeff 0*r.coeff 0:=by rw [hr,mul_coeff_zero]
 rw [b3] at a2
 have c1:r.coeff 0=0:=by
   rcases mul_eq_zero.mp a2.symm with h | h
   · exact absurd h bz
   · exact h
 apply a0
 rw [eq_C_of_natDegree_eq_zero c0,c1,map_zero]
lemma eG {R:Type*} [CommRing R] (f g:R[X][X]) (d:ℕ)
   (hf:∀n,(f.coeff n).natDegree≤d) (hg:∀n,(g.coeff n).natDegree≤d):
   ∀n,((f+g).coeff n).natDegree≤d:=by
 intro n
 rw [coeff_add]
 exact (natDegree_add_le _ _).trans (max_le (hf n) (hg n))
lemma kV {R:Type*} [CommRing R] (f g:R[X][X]) (d:ℕ)
   (hf:∀n,(f.coeff n).natDegree≤d) (hg:∀n,(g.coeff n).natDegree≤d):
   ∀n,((f-g).coeff n).natDegree≤d:=by
 intro n
 rw [coeff_sub]
 exact (natDegree_sub_le _ _).trans (max_le (hf n) (hg n))
lemma c6 {R:Type*} [CommRing R] (f g:R[X][X]) (d e:ℕ)
   (hf:∀n,(f.coeff n).natDegree≤d) (hg:∀n,(g.coeff n).natDegree≤e):
   ∀n,((f*g).coeff n).natDegree≤d+e:=by
 intro n
 rw [coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro x _
 exact natDegree_mul_le.trans (add_le_add (hf _) (hg _))
lemma cp {R:Type*} [CommRing R] (a:R[X]):
   ∀n,((C a:R[X][X]).coeff n).natDegree≤a.natDegree:=by
 intro n
 rw [coeff_C]
 split_ifs <;>simp
lemma dW {R:Type*} [CommRing R]:∀n,((X:R[X][X]).coeff n).natDegree≤0:=by
 intro n
 rw [coeff_X]
 split_ifs <;>simp
lemma gG {R:Type*} [CommRing R]:∀n,((1:R[X][X]).coeff n).natDegree≤0:=by
 intro n
 rw [coeff_one]
 split_ifs <;>simp
lemma dK {R:Type*} [CommRing R] (f:R[X][X]) (d:ℕ)
   (hf:∀n,(f.coeff n).natDegree≤d) (k:ℕ):
   ∀n,((f^k).coeff n).natDegree≤k*d:=by
 induction k with
 | zero=>intro n;rw [pow_zero,zero_mul];exact gG n
 | succ k ih=>
   intro n
   rw [pow_succ,Nat.succ_mul]
   exact c6 _ _ _ _ ih hf n
lemma cE (p:ℕ) [Fact p.Prime] (h7:7≤p) (a b c:ℕ):
   ((2^a*3^b*5^c:ℕ):ZMod p)≠0:=by
 intro h
 rw [nA (ZMod p) p] at h
 have a0:p.Prime:=Fact.out
 rcases (Nat.Prime.dvd_mul a0).mp h with h | h
 · rcases (Nat.Prime.dvd_mul a0).mp h with h | h
   · have :=o5 (by norm_num) (a0.dvd_of_dvd_pow h);omega
   · have :=o5 (by norm_num) (a0.dvd_of_dvd_pow h);omega
 · have :=o5 (by norm_num) (a0.dvd_of_dvd_pow h);omega
lemma kG (p m:ℕ) [Fact p.Prime] (hp:p=2*m+1) (h7:7≤p)
   (al be G1 D1: (ZMod p)[X])
   (a1:al=68+24912*X-477576*X^2+46656*X^3+22694499*X^4-
     60466176*X^5-34012224*X^6)
   (a0:be=16-416*X+34065*X^2-492318*X^3+4794633*X^4-
     24420042*X^5+64245312*X^6-68024448*X^7)
   (b3:G1=-580+25344*X+3628152*X^2-58879872*X^3+70642287*X^4+
     1107286848*X^5-2074745664*X^6)
   (a3:D1=3424-83682*X+4578606*X^2-53088696*X^3+367980246*X^4-
     1216881792*X^5+1564562304*X^6):
   (((C G1+C D1*X)* (C be*X+C (X*al))^ (2*m)*
     ((X^2+C (1296*X^2))* (1-C 4*X^2))^m: (ZMod p)[X][X]).coeff
       (4*m+1)).coeff (2*m)=3424:=by
 subst hp
 have ai:2*m+1≠0:=by omega
 obtain ⟨S0,bz⟩:∃S0: (ZMod (2*m+1))[X],S0=9280-413952*X+51858684*X^2-
     2106059616*X^3+16617359628*X^4+257585594832*X^5-
     15093991356381*X^6+265863595803660*X^7-2233634618190159*X^8+
     10025674646191128*X^9-19544291290136448*X^10-20426643003515904*X^11+
     155401015571582976*X^12-194347672079597568*X^13:=⟨_,rfl⟩
 obtain ⟨xb,gK⟩:∃xb: (ZMod (2*m+1))[X],xb=238418579101562500+
     6532317306145219536*X-176622764467579475832*X^2+138643696147579031520*X^3+
     7925488708029940508067*X^4-22041332317889397955584*X^5-
     12305801957819567565888*X^6:=⟨_,rfl⟩
 obtain ⟨yb,h0⟩:∃yb: (ZMod (2*m+1))[X],yb=-78455117530492832-
     9174217328491267521*X+150600304603582774686*X^2-1604561279149235828745*X^3+
     8511501080592212577354*X^4-22915590467905516392000*X^5+
     24611603915639135131776*X^6:=⟨_,rfl⟩
 have c0:be*G1-X*al*D1=-S0:=by
   rw [a0,b3,a1,a3,bz];ring
 have h3: ((X*al)^2+1296*X^2*be^2)* (be^2-4* (X*al)^2)=
     X^2* (1-C 4*X)*S0^2:=by
   rw [a0,a1,bz,show (C 4: (ZMod (2*m+1))[X])=4 from map_ofNat C 4];ring
 have cI:xb*be+yb* (X*al)=C 3814697265625000000:=by
   rw [gK,h0,a0,a1,
     show (C 3814697265625000000: (ZMod (2*m+1))[X])=3814697265625000000 from
       map_ofNat C _]
   ring
 have b2: (16:ZMod (2*m+1))≠0:=by simpa using cE (2*m+1) h7 4 0 0
 have hD: (3814697265625000000:ZMod (2*m+1))≠0:=by
   simpa using cE (2*m+1) h7 6 0 24
 have a2:be.coeff 0=16:=by
   rw [a0,coeff_zero_eq_eval_zero];simp
 have cy:D1.coeff 0=3424:=by
   rw [a3,coeff_zero_eq_eval_zero];simp
 have d0:be≠0:=by
   intro h
   rw [h,coeff_zero] at a2
   exact b2 a2.symm
 have d3:be.natDegree≤7:=by rw [a0];compute_degree
 have cF:be.natDegree=7:=by
   apply natDegree_eq_of_le_of_coeff_ne_zero d3
   have f1:be.coeff 7=-68024448:=by
     rw [a0]
     simp only [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_X_pow,coeff_X]
     norm_num
   rw [f1,neg_ne_zero]
   simpa using cE (2*m+1) h7 7 12 0
 have d1:G1.natDegree≤6:=by rw [b3];compute_degree
 have h5:D1.natDegree≤6:=by rw [a3];compute_degree
 have d2: (X*al).natDegree≤7:=by rw [a1];compute_degree
 have c3: (1296*X^2: (ZMod (2*m+1))[X]).natDegree≤2:=by compute_degree
 have f3:∀j≤2*m,((2*m).choose j: (ZMod (2*m+1))[X])=(-1)^j:=by
   intro j hj
   have :=congrArg (C:ZMod (2*m+1)→ (ZMod (2*m+1))[X])
     (iO (2*m+1) m rfl j hj)
   simpa using this
 have c1: (C G1+C D1*X)* (C be*X+C (X*al))^ (2*m)*
     ((X^2+C (1296*X^2))* (1-C 4*X^2))^m=
     ((C G1+C D1*X)* ((X^2+C (1296*X^2))* (1-C 4*X^2))^m)*
       (C be*X+C (X*al))^ (2*m):=by ring
 obtain ⟨U0,eN⟩:∃U0,U0=((C G1+C D1*X)* (C be*X+C (X*al))^ (2*m)*
     ((X^2+C (1296*X^2))* (1-C 4*X^2))^m: (ZMod (2*m+1))[X][X]).coeff
       (2*m):=⟨_,rfl⟩
 obtain ⟨V0,af⟩:∃V0,V0=((C G1+C D1*X)* (C be*X+C (X*al))^ (2*m)*
     ((X^2+C (1296*X^2))* (1-C 4*X^2))^m: (ZMod (2*m+1))[X][X]).coeff
       (4*m+1):=⟨_,rfl⟩
 rw [← af]
 have E1:=kF m be (X*al) f3 _ (ga m G1 D1 X)
 rw [← c1,← eN,← af] at E1
 have E2:=l0 m be (X*al) G1 D1 X S0 _ d0 c0 h3
 have E4:be^ (2*m+1)*U0- (X*al)^ (2*m+1)*V0=
     -(S0^ (2*m+1)* (X^ (2*m)* (1-C 4*X)^m)):=by
   rw [E1,E2,mul_pow,mul_pow,← pow_mul,← pow_mul];ring
 have E5:=j6 (2*m+1) m rfl be (X*al) S0 U0 V0 E4
 have e3:be* (contract (2*m+1) (X*U0)-X*G1)=
     X*al* (contract (2*m+1) (X*V0)-X*D1):=by
   linear_combination E5-X*c0
 have cN:∀n,((C G1+C D1*X: (ZMod (2*m+1))[X][X]).coeff n).natDegree≤6:=
   eG _ _ 6 (fun n=> (cp G1 n).trans d1)
     (fun n=> (c6 _ _ _ _ (cp D1) dW n).trans (by omega))
 have cL:∀n,((C be*X+C (X*al): (ZMod (2*m+1))[X][X]).coeff n).natDegree≤7:=
   eG _ _ 7 (fun n=> (c6 _ _ _ _ (cp be) dW n).trans (by omega))
     (fun n=> (cp (X*al) n).trans d2)
 have ch:∀n,(((X^2+C (1296*X^2))* (1-C 4*X^2):
     (ZMod (2*m+1))[X][X]).coeff n).natDegree≤2+0:=
   c6 _ _ _ _
     (eG _ _ 2 (fun n=> (dK _ _ dW 2 n).trans (by omega))
       (fun n=> (cp _ n).trans c3))
     (kV _ _ 0 gG
       (fun n=> (c6 _ _ _ _ (cp 4) (dK _ _ dW 2) n).trans (by simp)))
 have cg:=c6 _ _ _ _ (c6 _ _ _ _ cN (dK _ _ cL (2*m))) (dK _ _ ch m)
 have h4:V0.natDegree≤16*m+6:=by
   rw [af]
   exact (cg (4*m+1)).trans (by ring_nf;omega)
 have f2: (contract (2*m+1) (X*V0)).natDegree≤7:=by
   rw [natDegree_le_iff_coeff_eq_zero]
   intro N hN
   rw [coeff_contract ai]
   apply coeff_eq_zero_of_natDegree_lt
   have h1: (X*V0).natDegree≤16*m+7:=
     natDegree_mul_le.trans (by have :=natDegree_X_le (R:=ZMod (2*m+1));omega)
   have h2:8* (2*m+1)≤N* (2*m+1):=Nat.mul_le_mul_right _ (by omega)
   linarith
 have cx: (contract (2*m+1) (X*V0)-X*D1).natDegree≤7:=by
   refine (natDegree_sub_le _ _).trans (max_le f2 ?_)
   exact natDegree_mul_le.trans (by have :=natDegree_X_le (R:=ZMod (2*m+1));omega)
 have e4: (contract (2*m+1) (X*V0)-X*D1).coeff 0=0:=by
   rw [coeff_sub,coeff_contract ai,zero_mul,coeff_X_mul_zero,coeff_X_mul_zero,sub_zero]
 have hQ:=jH (2*m+1) be (X*al) xb yb _ _ _ hD cI cF
   (by rw [a2];exact b2) cx e4 e3
 have b1: (contract (2*m+1) (X*V0)).coeff 1=(X*D1).coeff 1:=by
   rw [sub_eq_zero.mp hQ]
 have f0: (X*D1: (ZMod (2*m+1))[X]).coeff 1=D1.coeff 0:=coeff_X_mul D1 0
 rw [coeff_contract ai,one_mul,coeff_X_mul,f0,cy] at b1
 exact b1
end mainpoly
section bridge
open MvPowerSeries
lemma gW (x y x' y':ℕ):
   (nq 0 x+nq 1 y:Fin 2 →₀ ℕ)=nq 0 x'+nq 1 y'↔
     x=x'∧y=y':=by
 constructor
 · intro h
   have h0:=congrArg (fun f=>f 0) h
   have h1:=congrArg (fun f=>f 1) h
   simp at h0 h1
   exact ⟨h0,h1⟩
 · rintro ⟨rfl,rfl⟩;rfl
lemma jz {R:Type*} [CommRing R] (n k:ℕ) (r:R):
   Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (C:R →+*MvPowerSeries (Fin 2) R)
       ((X 0:MvPowerSeries (Fin 2) R)*X 1)) (X 0) (Polynomial.monomial n (Polynomial.monomial k r))
     =monomial (nq 0 (n+k)+nq 1 k) r:=by
 simp only [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial]
 rw [show (C r:MvPowerSeries (Fin 2) R)* ((X 0:MvPowerSeries (Fin 2) R)*X 1)^k*X 0^n
     =C r* (X 0^ (n+k)*X 1^k) by ring,X_pow_eq,X_pow_eq,monomial_mul_monomial,
   ← monomial_zero_eq_C_apply,monomial_mul_monomial]
 simp only [zero_add,mul_one]
lemma kJ {R:Type*} [CommRing R] (Y:Polynomial (Polynomial R)) (a b:ℕ):
   coeff (nq 0 (a+b)+nq 1 b)
     (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (C:R →+*MvPowerSeries (Fin 2) R)
       ((X 0:MvPowerSeries (Fin 2) R)*X 1)) (X 0) Y)=(Y.coeff a).coeff b:=by
 induction Y using Polynomial.induction_on' with
 | add p q hp hq=>simp only [map_add,Polynomial.coeff_add,hp,hq]
 | monomial n c=>
   induction c using Polynomial.induction_on' with
   | add p q hp hq=>simp only [map_add,Polynomial.coeff_add,hp,hq]
   | monomial k r=>
     rw [jz,MvPowerSeries.coeff_monomial]
     have key: (nq 0 (a+b)+nq 1 b:Fin 2 →₀ ℕ)=
         nq 0 (n+k)+nq 1 k ↔ n=a∧k=b:=by
       rw [gW];omega
     simp only [key]
     by_cases h1:n=a<;>by_cases h2:k=b<;>simp [h1,h2,Polynomial.coeff_monomial]
end bridge
section box
open MvPowerSeries
lemma cY {R:Type*} [CommRing R] (ix:ℕ→ℕ→ (Fin 2 →₀ ℕ))
   (a0:∀m k,ix m k=nq 0 m+nq 1 k)
   (A B:ℕ) (f f' g g':MvPowerSeries (Fin 2) R)
   (hf:∀a b,a≤A → b≤B → coeff (ix a b) f=coeff (ix a b) f')
   (hg:∀a b,a≤A → b≤B → coeff (ix a b) g=coeff (ix a b) g'):
   ∀a b,a≤A → b≤B → coeff (ix a b) (f*g)=coeff (ix a b) (f'*g'):=by
 intro a b ha hb
 rw [MvPowerSeries.coeff_mul,MvPowerSeries.coeff_mul]
 apply n8 rfl
 intro q hq
 rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
 have h0:q.1 0+q.2 0=a:=by
   have :=congrArg (fun f=>f 0) hq
   simpa [a0] using this
 have h1:q.1 1+q.2 1=b:=by
   have :=congrArg (fun f=>f 1) hq
   simpa [a0] using this
 have e1:q.1=ix (q.1 0) (q.1 1):=by
   rw [a0];ext i;fin_cases i<;>simp
 have e2:q.2=ix (q.2 0) (q.2 1):=by
   rw [a0];ext i;fin_cases i<;>simp
 rw [e1,e2,hf (q.1 0) (q.1 1) (by omega) (by omega),hg (q.2 0) (q.2 1) (by omega) (by omega)]
lemma lr (p:ℕ) [Fact p.Prime] (ix:ℕ→ℕ→ (Fin 2 →₀ ℕ))
   (a1:∀m k,ix m k=nq 0 m+nq 1 k)
   (Ft:MvPowerSeries (Fin 2) (ZMod p))
   (a0:Ft=-68024448* (X 0:MvPowerSeries (Fin 2) (ZMod p))^7* (X 1:MvPowerSeries (Fin 2) (ZMod p))^7-34012224* (X 0:MvPowerSeries (Fin 2) (ZMod p))^6* (X 1:MvPowerSeries (Fin 2) (ZMod p))^7+64245312* (X 0:MvPowerSeries (Fin 2) (ZMod p))^6* (X 1:MvPowerSeries (Fin 2) (ZMod p))^6-60466176* (X 0:MvPowerSeries (Fin 2) (ZMod p))^5* (X 1:MvPowerSeries (Fin 2) (ZMod p))^6-24420042* (X 0:MvPowerSeries (Fin 2) (ZMod p))^5* (X 1:MvPowerSeries (Fin 2) (ZMod p))^5+22694499* (X 0:MvPowerSeries (Fin 2) (ZMod p))^4* (X 1:MvPowerSeries (Fin 2) (ZMod p))^5+4794633* (X 0:MvPowerSeries (Fin 2) (ZMod p))^4* (X 1:MvPowerSeries (Fin 2) (ZMod p))^4+46656* (X 0:MvPowerSeries (Fin 2) (ZMod p))^3* (X 1:MvPowerSeries (Fin 2) (ZMod p))^4-492318* (X 0:MvPowerSeries (Fin 2) (ZMod p))^3* (X 1:MvPowerSeries (Fin 2) (ZMod p))^3-477576* (X 0:MvPowerSeries (Fin 2) (ZMod p))^2* (X 1:MvPowerSeries (Fin 2) (ZMod p))^3+34065* (X 0:MvPowerSeries (Fin 2) (ZMod p))^2* (X 1:MvPowerSeries (Fin 2) (ZMod p))^2+24912* (X 0:MvPowerSeries (Fin 2) (ZMod p))* (X 1:MvPowerSeries (Fin 2) (ZMod p))^2-416* (X 0:MvPowerSeries (Fin 2) (ZMod p))* (X 1:MvPowerSeries (Fin 2) (ZMod p))+68* (X 1:MvPowerSeries (Fin 2) (ZMod p))+16):
   ∀a b,a≤p → b≤p-1 →
     coeff (ix a b) (Ft^p)=coeff (ix a b) (16:MvPowerSeries (Fin 2) (ZMod p)):=by
 have a2:p.Prime:=Fact.out
 have a3:2≤p:=a2.two_le
 have hinj:Function.Injective (algebraMap (ZMod p) (MvPowerSeries (Fin 2) (ZMod p))):=by
   intro x y h
   rw [MvPowerSeries.algebraMap_apply,MvPowerSeries.algebraMap_apply] at h
   simpa using MvPowerSeries.C_injective h
 have :CharP (MvPowerSeries (Fin 2) (ZMod p)) p:=charP_of_injective_algebraMap hinj p
 obtain ⟨G,hG⟩:∃G:MvPowerSeries (Fin 2) (ZMod p),Ft=16+X 1*G:=
   ⟨-68024448*X 0^7*X 1^6-34012224*X 0^6*X 1^6+64245312*X 0^6*X 1^5
     -60466176*X 0^5*X 1^5-24420042*X 0^5*X 1^4+22694499*X 0^4*X 1^4
     +4794633*X 0^4*X 1^3+46656*X 0^3*X 1^3-492318*X 0^3*X 1^2
     -477576*X 0^2*X 1^2+34065*X 0^2*X 1+24912*X 0*X 1-416*X 0+68,
     by rw [a0];ring⟩
 intro a b ha hb
 rw [hG,← frobenius_def (R:=MvPowerSeries (Fin 2) (ZMod p)) p]
 simp only [map_add,map_mul,map_ofNat,frobenius_def]
 rw [X_pow_eq,coeff_monomial_mul,if_neg,add_zero]
 intro h
 have h1:=h 1
 rw [a1] at h1
 simp at h1
 omega
lemma lw (p:ℕ) [Fact p.Prime] (ix:ℕ→ℕ→ (Fin 2 →₀ ℕ))
   (a1:∀m k,ix m k=nq 0 m+nq 1 k)
   (Ft iF:MvPowerSeries (Fin 2) (ZMod p)) (hF:Ft*iF=1)
   (a3:∀a b,a≤p → b≤p-1 →
     coeff (ix a b) (Ft^p)=coeff (ix a b) (16:MvPowerSeries (Fin 2) (ZMod p)))
   (a0:ZMod p) (a2:16*a0=1):
   ∀a b,a≤p → b≤p-1 → coeff (ix a b) iF=coeff (ix a b) (Ft^ (p-1)*C a0):=by
 have ai:p.Prime:=Fact.out
 have af:1≤p:=ai.one_lt.le
 have e1:Ft^ (p-1)*iF^p=iF:=by
   calc Ft^ (p-1)*iF^p=Ft^ (p-1)* (iF^ (p-1)*iF):=by
         rw [← pow_succ,Nat.sub_add_cancel af]
     _=(Ft*iF)^ (p-1)*iF:=by rw [mul_pow,mul_assoc]
     _=iF:=by rw [hF,one_pow,one_mul]
 have e2:Ft^p*iF^p=1:=by rw [← mul_pow,hF,one_pow]
 have e3:C a0* (16:MvPowerSeries (Fin 2) (ZMod p))=1:=by
   rw [← map_ofNat (C:ZMod p →+*MvPowerSeries (Fin 2) (ZMod p)) 16,← map_mul,mul_comm,a2,
     map_one]
 have sA:∀a b,a≤p → b≤p-1 →
     coeff (ix a b) (16*iF^p)=coeff (ix a b) (1:MvPowerSeries (Fin 2) (ZMod p)):=by
   intro a b ha hb
   rw [← e2]
   exact cY ix a1 p (p-1) 16 (Ft^p) (iF^p) (iF^p)
     (fun a b ha hb=> (a3 a b ha hb).symm) (fun _ _ _ _=>rfl) a b ha hb
 have sB:∀a b,a≤p → b≤p-1 → coeff (ix a b) (iF^p)=coeff (ix a b) (C a0):=by
   intro a b ha hb
   calc coeff (ix a b) (iF^p)=coeff (ix a b) (C a0* (16*iF^p)):=by
         rw [← mul_assoc,e3,one_mul]
     _=coeff (ix a b) (C a0*1):=
         cY ix a1 p (p-1) _ _ _ _ (fun _ _ _ _=>rfl) sA a b ha hb
     _=coeff (ix a b) (C a0):=by rw [mul_one]
 intro a b ha hb
 calc coeff (ix a b) iF=coeff (ix a b) (Ft^ (p-1)*iF^p):=by rw [e1]
   _=coeff (ix a b) (Ft^ (p-1)*C a0):=
       cY ix a1 p (p-1) _ _ _ _ (fun _ _ _ _=>rfl) sB a b ha hb
lemma gy {R:Type*} [CommRing R] (i:Fin 2) (c:R) (m:ℕ):
   (1+C c*X i^2:MvPowerSeries (Fin 2) R)^m=
     ∑j∈n3 (m+1),monomial (nq i (2*j)) (c^j* (m.choose j:R)):=by
 rw [add_comm,add_pow]
 apply n8 rfl
 intro j _
 rw [one_pow,mul_one,mul_pow,← map_pow,← pow_mul,X_pow_eq,
   ← map_natCast (C:R →+*MvPowerSeries (Fin 2) R) (m.choose j),← monomial_zero_eq_C_apply,
   ← monomial_zero_eq_C_apply,monomial_mul_monomial,monomial_mul_monomial]
 simp only [zero_add,add_zero,mul_one]
lemma iR {R:Type*} [CommRing R] (a b x y:ℕ) (α β:R):
   coeff (nq 0 a+nq 1 b)
     (monomial (nq 0 x) α*monomial (nq 1 y) β:MvPowerSeries (Fin 2) R)=
     (if a=x then α else 0)* (if b=y then β else 0):=by
 rw [monomial_mul_monomial,coeff_monomial]
 simp only [gW]
 by_cases h1:a=x<;>by_cases h2:b=y<;>simp [h1,h2]
lemma g0 {R:Type*} [CommRing R] (m a:ℕ) (f:ℕ→ R):
   ∑j∈n3 (m+1),(if a=2*j then f j else 0)=
     if a%2=0∧a/2≤ m then f (a/2) else 0:=by
 split_ifs with h
 · rw [Finset.sum_eq_single (a/2)]
   · exact if_pos (by omega)
   · intro j _ hj;exact if_neg (by omega)
   · intro hj;simp at hj;omega
 · apply Finset.sum_eq_zero
   intro j hj
   rw [nQ] at hj
   exact if_neg (by omega)
lemma lP (p m:ℕ) [Fact p.Prime] (hp:p=2*m+1) (ix:ℕ→ℕ→ (Fin 2 →₀ ℕ))
   (af:∀m k,ix m k=nq 0 m+nq 1 k) (cx cy:ℕ→ ZMod p)
   (a2:∀i,cx i=if i%2=0 then (n2 (i/2):ZMod p) else 0)
   (a3:∀i,cy i=if i%2=0 then (n2 (i/2):ZMod p)* (-324)^ (i/2) else 0)
   (xi:MvPowerSeries (Fin 2) (ZMod p)) (ai:∀m k,coeff (ix m k) xi=cx m*cy k):
   ∀a b,a≤p → b≤p-1 → coeff (ix a b) xi=
     coeff (ix a b) (((1-4* (X 0:MvPowerSeries (Fin 2) (ZMod p))^2)*
       (1+1296* (X 1:MvPowerSeries (Fin 2) (ZMod p))^2))^m):=by
 intro a b ha hb
 have e0: (1-4* (X 0:MvPowerSeries (Fin 2) (ZMod p))^2)=1+C (-4)*X 0^2:=by
   rw [map_neg,map_ofNat];ring
 have e1: (1+1296* (X 1:MvPowerSeries (Fin 2) (ZMod p))^2)=1+C 1296*X 1^2:=by
   rw [map_ofNat]
 rw [ai,e0,e1,mul_pow,gy,gy,Finset.sum_mul_sum,af,map_sum]
 simp only [map_sum,iR]
 rw [← Finset.sum_mul_sum,g0,g0,a2,a3]
 by_cases a0:a%2=0
 · rw [if_pos a0,if_pos (show a%2=0∧a/2≤ m from ⟨a0,by omega⟩),
     d7 p m hp (a/2) (by omega)]
   by_cases a1:b%2=0
   · rw [if_pos a1,if_pos (show b%2=0∧b/2≤ m from ⟨a1,by omega⟩),
       d7 p m hp (b/2) (by omega)]
     have h4: ((-4:ZMod p))^ (b/2)* (-324)^ (b/2)=1296^ (b/2):=by
       rw [← mul_pow];norm_num
     rw [← h4];ring
   · rw [if_neg a1,if_neg (show ¬ (b%2=0∧b/2≤ m) by tauto)]
 · rw [if_neg a0,if_neg (show ¬ (a%2=0∧a/2≤ m) by tauto),zero_mul,zero_mul]
end box
section bridge_sec
open Polynomial
lemma jI (p m:ℕ) [Fact p.Prime] (hp:p=2*m+1) (h7:7≤p)
   (ix:ℕ→ℕ→ (Fin 2 →₀ ℕ)) (b3:∀m k,ix m k=nq 0 m+nq 1 k)
   (Kb Fb:MvPowerSeries (Fin 2) (ZMod p)) (b2:Kb=1564562304* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^7* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^6-2074745664* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^6* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^6-1216881792* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^6* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^5+1107286848* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^5* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^5+367980246* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^5* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^4+70642287* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^4* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^4-53088696* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^4* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^3-58879872* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^3* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^3+4578606* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^3* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^2+3628152* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^2* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^2-83682* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^2* (n4 1:MvPowerSeries (Fin 2) (ZMod p))+25344* (n4 0:MvPowerSeries (Fin 2) (ZMod p))* (n4 1:MvPowerSeries (Fin 2) (ZMod p))+3424* (n4 0:MvPowerSeries (Fin 2) (ZMod p))-580) (b1:Fb=-68024448* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^7* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^7-34012224* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^6* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^7+64245312* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^6* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^6-60466176* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^5* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^6-24420042* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^5* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^5+22694499* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^4* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^5+4794633* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^4* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^4+46656* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^3* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^4-492318* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^3* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^3-477576* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^2* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^3+34065* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^2* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^2+24912* (n4 0:MvPowerSeries (Fin 2) (ZMod p))* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^2-416* (n4 0:MvPowerSeries (Fin 2) (ZMod p))* (n4 1:MvPowerSeries (Fin 2) (ZMod p))+68* (n4 1:MvPowerSeries (Fin 2) (ZMod p))+16):
   MvPowerSeries.coeff (ix (2*m+1) (2*m)) (Kb*Fb^ (2*m)*
     ((1-4* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^2)*
       (1+1296* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^2))^m)=3424:=by
 obtain ⟨W,hW⟩:∃W:MvPowerSeries (Fin 2) (ZMod p),
     W=(1-4* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^2)*
       (1+1296* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^2):=⟨_,rfl⟩
 rw [← hW]
 obtain ⟨al,a3⟩:∃al: (ZMod p)[X],al=68+24912*X-477576*X^2+46656*X^3+
     22694499*X^4-60466176*X^5-34012224*X^6:=⟨_,rfl⟩
 obtain ⟨be,af⟩:∃be: (ZMod p)[X],be=16-416*X+34065*X^2-492318*X^3+
     4794633*X^4-24420042*X^5+64245312*X^6-68024448*X^7:=⟨_,rfl⟩
 obtain ⟨G1,a2⟩:∃G1: (ZMod p)[X],G1=-580+25344*X+3628152*X^2-
     58879872*X^3+70642287*X^4+1107286848*X^5-2074745664*X^6:=⟨_,rfl⟩
 obtain ⟨D1,a1⟩:∃D1: (ZMod p)[X],D1=3424-83682*X+4578606*X^2-
     53088696*X^3+367980246*X^4-1216881792*X^5+1564562304*X^6:=⟨_,rfl⟩
 have ai:=kG p m hp h7 al be G1 D1 a3 af a2 a1
 obtain ⟨ρ,a0⟩:∃ρ: (ZMod p)[X][X]→+*MvPowerSeries (Fin 2) (ZMod p),
     ρ=eval₂RingHom (eval₂RingHom (MvPowerSeries.C:ZMod p →+*MvPowerSeries (Fin 2) (ZMod p))
       ((n4 0:MvPowerSeries (Fin 2) (ZMod p))*n4 1))
       (n4 0):=⟨_,rfl⟩
 have hc:=kJ ((C G1+C D1*X)* (C be*X+C (X*al))^ (2*m)*
     ((X^2+C (1296*X^2))* (1-C 4*X^2))^m: (ZMod p)[X][X]) (4*m+1) (2*m)
 rw [ai,← a0] at hc
 have hN:ρ (C G1+C D1*X)=Kb:=by
   rw [a0,b2,a2,a1]
   simp only [coe_eval₂RingHom,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,
     eval₂_ofNat,eval₂_neg]
   ring
 have hL:ρ (C be*X+C (X*al))=n4 0*Fb:=by
   rw [a0,b1,af,a3]
   simp only [coe_eval₂RingHom,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,
     eval₂_ofNat]
   ring
 have hH:ρ ((X^2+C (1296*X^2))* (1-C 4*X^2))=n4 0^2*W:=by
   rw [a0,hW]
   simp only [coe_eval₂RingHom,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,
     eval₂_ofNat,eval₂_one]
   ring
 rw [map_mul ρ,map_mul ρ,map_pow ρ,map_pow ρ,hN,hL,hH] at hc
 have e1:nq 0 (4*m+1+2*m)+nq 1 (2*m)=
     nq (0:Fin 2) (4*m)+ix (2*m+1) (2*m):=by
   ext i
   fin_cases i<;>simp [b3]<;>omega
 have e2:Kb* (n4 0*Fb)^ (2*m)* (n4 0^2*W)^m=
     MvPowerSeries.monomial (nq (0:Fin 2) (4*m)) (1:ZMod p)*
       (Kb*Fb^ (2*m)*W^m):=by
   rw [← MvPowerSeries.X_pow_eq]
   ring
 rw [e1,e2,MvPowerSeries.coeff_add_monomial_mul,one_mul] at hc
 exact hc
end bridge_sec
section part5_sec
open MvPowerSeries
lemma kU (p m:ℕ) [h6:Fact p.Prime] (hp:p=2*m+1) (h7:7≤p) (cI B:ℕ→ℤ)
   (cF:∀i,cI i=if i%2=0 then
     (260* ((i/2:ℕ):ℤ)+107)* (-324)^ (i/2)* (n2 (i/2):ℤ)^2 else 0)
   (f2:B 0=cI 0)
   (hrec:∀m:ℕ,((m:ℤ)+2)*B (m+1)-2* (2* (m:ℤ)+3)*B m=cI (m+1)):
   ((B (2*m):ℤ):ZMod p)=107:=by
 have b2:p.Prime:=h6.out
 have :NeZero (p^2):=⟨pow_ne_zero 2 b2.ne_zero⟩
 have d0:Nat.Coprime 16 (p^2):=by
   have f1:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two b2).mpr (by omega)
   exact Nat.Coprime.pow 4 2 f1
 obtain ⟨w,hw⟩:∃w: (ZMod (p^2))ˣ,(w:ZMod (p^2))=16:=
   ⟨ZMod.unitOfCoprime 16 d0,by rw [ZMod.coe_unitOfCoprime];norm_num⟩
 obtain ⟨ix,a1⟩:∃ix:ℕ→ℕ→ (Fin 2 →₀ ℕ),
     ∀m k,ix m k=nq 0 m+nq 1 k:=⟨_,fun _ _=>rfl⟩
 obtain ⟨th,af⟩:∃th:Fin 2 → Derivation (ZMod (p^2)) (MvPowerSeries (Fin 2) (ZMod (p^2)))
     (MvPowerSeries (Fin 2) (ZMod (p^2))),
     ∀i,th i=(X i:MvPowerSeries (Fin 2) (ZMod (p^2)))•pderiv (ZMod (p^2)) i:=
   ⟨_,fun _=>rfl⟩
 obtain ⟨cx,a2⟩:∃cx:ℕ→ ZMod (p^2),
     ∀i,cx i=if i%2=0 then (n2 (i/2):ZMod (p^2)) else 0:=
   ⟨_,fun _=>rfl⟩
 obtain ⟨cy,a3⟩:∃cy:ℕ→ ZMod (p^2),
     ∀i,cy i=if i%2=0 then (n2 (i/2):ZMod (p^2))* (-324)^ (i/2)
       else 0:=⟨_,fun _=>rfl⟩
 obtain ⟨xi,cN⟩:∃xi:MvPowerSeries (Fin 2) (ZMod (p^2)),
     ∀m k,coeff (ix m k) xi=cx m*cy k:=
   ⟨fun d=>cx (d 0)*cy (d 1),fun m k=>by
     show cx (ix m k 0)*cy (ix m k 1)=_
     rw [bP ix a1,bR ix a1]⟩
 obtain ⟨iF,hF⟩:=gT (ZMod (p^2)) w hw
 obtain ⟨G,H,E,hE,I0,I1⟩:=gH (th 0) (th 1)
   (X 0:MvPowerSeries (Fin 2) (ZMod (p^2))) (X 1) iF
   (dJ th af 0) (dU th af (by decide)) (dU th af (by decide))
   (dJ th af 1) hF
 have star:=gj ix a1 th af cx cy xi cN (gZ _ cx a2) (h8 _ cx a2)
   (i2 _ cy a3) (i3 _ cy a3) G H E I0 I1
 obtain ⟨a0,ai⟩:∃a0:ℕ→ ZMod (p^2),∀j,a0 j=coeff (ix (j+1) j) (E*xi):=
   ⟨_,fun _=>rfl⟩
 have f3:a0 0-2* ((B 0:ℤ):ZMod (p^2))=0:=by
   have s:=star 0
   rw [cn ix a1,eE (ZMod (p^2)) cx cy cI a2 a3 cF 0,← ai 0] at s
   rw [f2]
   push_cast at s⊢
   linear_combination s
 have bz:∀j:ℕ,((j:ZMod (p^2))+2)*
     (a0 (j+1)-2* ((B (j+1):ℤ):ZMod (p^2)))=
     (4* (j:ZMod (p^2))+6)* (a0 j-2* ((B j:ℤ):ZMod (p^2))):=by
   intro j
   have s:=star (j+1)
   rw [c7 ix a1,eE (ZMod (p^2)) cx cy cI a2 a3 cF (j+1),← ai (j+1),
     ← ai j] at s
   have hr:=congrArg (Int.cast:ℤ→ ZMod (p^2)) (hrec j)
   push_cast at s hr⊢
   linear_combination s-2*hr
 have gK:∀j,j+1≤2*m → a0 j-2* ((B j:ℤ):ZMod (p^2))=0:=by
   intro j
   induction j with
   | zero=>intro _;exact f3
   | succ j ih=>
     intro hj
     have hu:IsUnit ((j:ZMod (p^2))+2):=by
       have e: ((j+2:ℕ):ZMod (p^2))=(j:ZMod (p^2))+2:=by push_cast;ring
       rw [← e,ZMod.isUnit_iff_coprime]
       apply Nat.Coprime.pow_right
       rw [Nat.coprime_comm,Nat.Prime.coprime_iff_not_dvd b2]
       intro hd
       have :=o5 (by omega) hd
       omega
     have h:=bz j
     rw [ih (by omega),mul_zero] at h
     exact hu.mul_right_eq_zero.mp h
 obtain ⟨k,hk⟩:∃k,2*m=k+1:=⟨2*m-1,by omega⟩
 have cL: ((p:ℕ):ZMod (p^2))* (a0 (2*m)-2* ((B (2*m):ℤ):ZMod (p^2)))=0:=by
   have h:=bz k
   rw [gK k (by omega),mul_zero,← hk] at h
   have e: ((p:ℕ):ZMod (p^2))=(k:ZMod (p^2))+2:=by
     rw [congrArg (Nat.cast:ℕ→ ZMod (p^2)) (show p=k+2 by omega)]
     push_cast
     ring
   rw [e]
   exact h
 have e3:p∣p^2:=dvd_pow_self p two_ne_zero
 obtain ⟨ψ,hh⟩:∃ψ:ZMod (p^2)→+*ZMod p,ψ=ZMod.castHom e3 (ZMod p):=⟨_,rfl⟩
 have hcast:ψ (a0 (2*m))=2* ((B (2*m):ℤ):ZMod p):=by
   obtain ⟨v,hv⟩:∃v:ℕ,((v:ℕ):ZMod (p^2))=
       a0 (2*m)-2* ((B (2*m):ℤ):ZMod (p^2)):=⟨_,ZMod.natCast_zmod_val _⟩
   rw [← hv] at cL
   have h1: ((p*v:ℕ):ZMod (p^2))=0:=by push_cast;exact cL
   rw [nA (ZMod (p^2)) (p^2),pow_two] at h1
   have h2:p∣v:=Nat.dvd_of_mul_dvd_mul_left b2.pos h1
   have h3:ψ (a0 (2*m)-2* ((B (2*m):ℤ):ZMod (p^2)))=0:=by
     rw [← hv,map_natCast,nA (ZMod p) p]
     exact h2
   rw [map_sub,map_mul,map_intCast,map_ofNat] at h3
   linear_combination h3
 have h9:ψ (a0 (2*m))=coeff (ix (2*m+1) (2*m)) (map ψ (E*xi)):=by
   rw [coeff_map,ai]
 obtain ⟨al,c0⟩:∃al:ℕ→ ZMod p,
     ∀i,al i=if i%2=0 then (n2 (i/2):ZMod p) else 0:=
   ⟨_,fun _=>rfl⟩
 obtain ⟨b1,c1⟩:∃b1:ℕ→ ZMod p,
     ∀i,b1 i=if i%2=0 then (n2 (i/2):ZMod p)* (-324)^ (i/2)
       else 0:=⟨_,fun _=>rfl⟩
 have f0:∀a b,coeff (ix a b) (map ψ xi)=al a*b1 b:=by
   intro a b
   have d3:ψ (324:ZMod (p^2))=324:=by
     rw [show (324:ZMod (p^2))=((324:ℕ):ZMod (p^2)) by norm_num,map_natCast]
     norm_num
   rw [coeff_map,cN,map_mul,a2,a3,c0,c1]
   split_ifs <;>simp [d3]
 obtain ⟨Kb,ch⟩:∃Kb:MvPowerSeries (Fin 2) (ZMod p),Kb=1564562304* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^7* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^6-2074745664* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^6* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^6-1216881792* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^6* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^5+1107286848* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^5* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^5+367980246* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^5* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^4+70642287* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^4* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^4-53088696* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^4* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^3-58879872* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^3* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^3+4578606* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^3* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^2+3628152* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^2* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^2-83682* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^2* (n4 1:MvPowerSeries (Fin 2) (ZMod p))+25344* (n4 0:MvPowerSeries (Fin 2) (ZMod p))* (n4 1:MvPowerSeries (Fin 2) (ZMod p))+3424* (n4 0:MvPowerSeries (Fin 2) (ZMod p))-580:=⟨_,rfl⟩
 obtain ⟨Fb,b3⟩:∃Fb:MvPowerSeries (Fin 2) (ZMod p),Fb=-68024448* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^7* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^7-34012224* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^6* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^7+64245312* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^6* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^6-60466176* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^5* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^6-24420042* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^5* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^5+22694499* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^4* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^5+4794633* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^4* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^4+46656* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^3* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^4-492318* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^3* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^3-477576* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^2* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^3+34065* (n4 0:MvPowerSeries (Fin 2) (ZMod p))^2* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^2+24912* (n4 0:MvPowerSeries (Fin 2) (ZMod p))* (n4 1:MvPowerSeries (Fin 2) (ZMod p))^2-416* (n4 0:MvPowerSeries (Fin 2) (ZMod p))* (n4 1:MvPowerSeries (Fin 2) (ZMod p))+68* (n4 1:MvPowerSeries (Fin 2) (ZMod p))+16:=⟨_,rfl⟩
 have d2:map ψ E=Kb*map ψ iF:=by
   rw [hE,ch]
   simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_X]
 have h0:Fb*map ψ iF=1:=by
   have h:=congrArg (map ψ) hF
   simp only [map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_X,map_one] at h
   rw [b3]
   exact h
 have c3: (16:ZMod p)≠0:=by simpa using cE p h7 4 0 0
 have h4:=lr p ix a1 Fb b3
 have h5:=lw p ix a1 Fb (map ψ iF) h0 h4 (16:ZMod p)⁻¹ (mul_inv_cancel₀ c3)
 have eN:=lP p m hp ix a1 al b1 c0 c1 (map ψ xi) f0
 have hK:∀a b,a≤p → b≤p-1 → coeff (ix a b) Kb=coeff (ix a b) Kb:=
   fun _ _ _ _=>rfl
 have hc:=cY ix a1 p (p-1) _ _ _ _ (cY ix a1 p (p-1) _ _ _ _ hK h5) eN
   (2*m+1) (2*m) (by omega) (by omega)
 have d1:=jI p m hp h7 ix a1 Kb Fb ch b3
 rw [show p-1=2*m by omega] at hc
 rw [show Kb* (Fb^ (2*m)*C (16:ZMod p)⁻¹)*
     ((1-4* (X 0:MvPowerSeries (Fin 2) (ZMod p))^2)*
       (1+1296* (X 1:MvPowerSeries (Fin 2) (ZMod p))^2))^m=
     C (16:ZMod p)⁻¹* (Kb*Fb^ (2*m)*
     ((1-4* (X 0:MvPowerSeries (Fin 2) (ZMod p))^2)*
       (1+1296* (X 1:MvPowerSeries (Fin 2) (ZMod p))^2))^m) by ring,
   coeff_C_mul,d1] at hc
 have e4:ψ (a0 (2*m))=214:=by
   rw [h9,map_mul,d2,hc,show (3424:ZMod p)=16*214 by norm_num,← mul_assoc,
     inv_mul_cancel₀ c3,one_mul]
 have h2: (2:ZMod p)≠0:=by simpa using cE p h7 1 0 0
 apply mul_left_cancel₀ h2
 linear_combination-hcast+e4
theorem lV:∀p:ℕ,p.Prime → 3<p →
   T p≡p* (130*jacobiSym (-1) p+107) [ZMOD (p:ℤ)^2]:=by
 intro p a1 a3
 obtain ⟨cI,a0⟩:∃cI:ℕ→ℤ,∀i,cI i=if i%2=0 then
     (260* ((i/2:ℕ):ℤ)+107)* (-324)^ (i/2)* (n2 (i/2):ℤ)^2 else 0:=
   ⟨_,fun _=>rfl⟩
 obtain ⟨B,a2,hrec⟩:=kO gI cI a0
 by_cases h5:p=5
 · subst h5
   exact lB
 obtain ⟨m,hm⟩:=a1.odd_of_ne_two (by omega)
 have :=Fact.mk a1
 have h7:7≤p:=by omega
 have hB:=kU p m hm h7 cI B a0 a2 hrec
 refine l5 p m a1 hm (by omega) cI B a0 a2 hrec ?_
 exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by rw [hB];norm_num)
end part5_sec
section t3fa
open Finset
theorem gc (p:ℕ) [Fact p.Prime] (cF:7≤p) (n e c:ℕ)
   (b1: (p=4*n+1∧e=n∧c=5)∨ (p=4*n+3∧e=n+1∧c=3))
   (af:∀ (n e:ℕ),(∀i:ℕ,0< i → i≤2*n+e → (i:ZMod p)≠0)→
     ∀ (β π:ℕ→ ZMod p),β 0=1 →
     (∀l:ℕ,β (l+1)* (((l:ZMod p)+1)* ((l:ZMod p)- ((2*n+e:ℕ):ZMod p)))=
       β l* ((l:ZMod p)- ((n+e:ℕ):ZMod p))^2)→
     π 0=1 →
     (∀j:ℕ,π (j+1)* (((j:ZMod p)+1)* ((j:ZMod p)- ((2*n+e:ℕ):ZMod p)))=
       π j* ((j:ZMod p)- (n:ZMod p))^2)→
     ∑l∈n3 (n+e+1),nT (β l)*nK^l=
       (1-nK)^e*∑j∈n3 (n+1),nT (π j)*nK^j)
   (a b:ℕ→ ZMod p)
   (ha:∀k,k<n+e → a (k+1)* (((k:ZMod p)+1)* (4* (k:ZMod p)+ (c:ZMod p)))=a k* (2*k+1)^2)
   (hz:∀k,k<e → a k=0) (a3:a e≠0)
   (bz:b 0=1)
   (hb:∀l,l<n+e → b (l+1)* (((l:ZMod p)+1)* (4* (l:ZMod p)+ ((8-c:ℕ):ZMod p)))=b l* (2*l+1)^2):
   ∃P:Polynomial (ZMod p),
     ∑k∈n3 (n+e+1),nT (a k)*nK^k=
       nT (a e)*nK^e*P∧
     ∑l∈n3 (n+e+1),nT (b l)*nK^l=(1-nK)^e*P:=by
 have h4: (4:ZMod p)≠0:=by
   intro h
   have h': ((4:ℕ):ZMod p)=0:=by exact_mod_cast h
   rw [nA (ZMod p) p] at h'
   have :=o5 (by norm_num) h'
   omega
 obtain ⟨F1,F2,F3,G1,G2,cy⟩:
     (∀j:ℕ,((e+j:ℕ):ZMod p)+1=(j:ZMod p)- ((2*n+e:ℕ):ZMod p))∧
     (∀j:ℕ,4* ((e+j:ℕ):ZMod p)+ (c:ZMod p)=4* ((j:ZMod p)+1))∧
     (∀j:ℕ,2* ((e+j:ℕ):ZMod p)+1=2* ((j:ZMod p)- (n:ZMod p)))∧
     (∀l:ℕ,4* (l:ZMod p)+ ((8-c:ℕ):ZMod p)=
       4* ((l:ZMod p)- ((2*n+e:ℕ):ZMod p)))∧
     (∀l:ℕ,2* (l:ZMod p)+1=2* ((l:ZMod p)- ((n+e:ℕ):ZMod p)))∧
     2*n+e<p:=by
   rcases b1 with ⟨hp,he,hc⟩ | ⟨hp,he,hc⟩
   · subst e c
     have h0: ((4*n+1:ℕ):ZMod p)=0:=by rw [← hp];exact o4 p
     push_cast at h0
     refine ⟨fun j=> ?_,fun j=> ?_,fun j=> ?_,fun l=> ?_,fun l=> ?_,by omega⟩
     · push_cast;linear_combination h0
     · push_cast;linear_combination h0
     · push_cast;linear_combination h0
     · rw [show (8-5:ℕ)=3 from rfl];push_cast;linear_combination 3*h0
     · push_cast;linear_combination h0
   · subst e c
     have h0: ((4*n+3:ℕ):ZMod p)=0:=by rw [← hp];exact o4 p
     push_cast at h0
     refine ⟨fun j=> ?_,fun j=> ?_,fun j=> ?_,fun l=> ?_,fun l=> ?_,by omega⟩
     · push_cast;linear_combination h0
     · push_cast;linear_combination h0
     · push_cast;linear_combination h0
     · rw [show (8-3:ℕ)=5 from rfl];push_cast;linear_combination 3*h0
     · push_cast;linear_combination h0
 obtain ⟨π,hπ⟩:∃π:ℕ→ ZMod p,∀j,π j=if j≤n then (a e)⁻¹*a (e+j) else 0:=
   ⟨fun j=>if j≤n then (a e)⁻¹*a (e+j) else 0,fun _=>rfl⟩
 obtain ⟨β,a0⟩:∃β:ℕ→ ZMod p,∀l,β l=if l≤n+e then b l else 0:=
   ⟨fun l=>if l≤n+e then b l else 0,fun _=>rfl⟩
 have b3:π 0=1:=by
   rw [hπ,if_pos (Nat.zero_le _),add_zero,inv_mul_cancel₀ a3]
 have b2:β 0=1:=by rw [a0,if_pos (Nat.zero_le _),bz]
 have al:∀j:ℕ,π (j+1)* (((j:ZMod p)+1)*
     ((j:ZMod p)- ((2*n+e:ℕ):ZMod p)))=π j* ((j:ZMod p)- (n:ZMod p))^2:=by
   intro j
   rcases Nat.lt_or_ge j n with hj | hj
   · rw [hπ,hπ,if_pos (show j+1≤n by omega),if_pos (show j≤n by omega),
       show e+ (j+1)=e+j+1 by ring]
     have H:=ha (e+j) (by omega)
     rw [F1 j,F2 j,F3 j] at H
     apply mul_left_cancel₀ h4
     linear_combination (a e)⁻¹*H
   · rw [hπ (j+1),if_neg (show ¬ (j+1≤n) by omega),zero_mul]
     rcases Nat.eq_or_lt_of_le hj with a1 | a1
     · rw [← a1,sub_self];ring
     · rw [hπ j,if_neg (show ¬ (j≤n) by omega),zero_mul]
 have ai:∀l:ℕ,β (l+1)* (((l:ZMod p)+1)*
     ((l:ZMod p)- ((2*n+e:ℕ):ZMod p)))=
     β l* ((l:ZMod p)- ((n+e:ℕ):ZMod p))^2:=by
   intro l
   rcases Nat.lt_or_ge l (n+e) with hl | hl
   · rw [a0,a0,if_pos (show l+1≤n+e by omega),if_pos (show l≤n+e by omega)]
     have H:=hb l hl
     rw [G1 l,G2 l] at H
     apply mul_left_cancel₀ h4
     linear_combination H
   · rw [a0 (l+1),if_neg (show ¬ (l+1≤n+e) by omega),zero_mul]
     rcases Nat.eq_or_lt_of_le hl with a2 | a2
     · rw [← a2,sub_self];ring
     · rw [a0 l,if_neg (show ¬ (l≤n+e) by omega),zero_mul]
 have ch:∀i:ℕ,0< i → i≤2*n+e → (i:ZMod p)≠0:=by
   intro i c0 hi h
   rw [nA (ZMod p) p] at h
   have :=o5 c0 h
   omega
 have HE:=af n e ch β π b2 ai b3 al
 refine ⟨∑j∈n3 (n+1),nT (π j)*nK^j, ?_, ?_⟩
 · have cx:∑k∈n3 e,nT (a k)*nK^k=0:=
     Finset.sum_eq_zero (fun k hk=>by rw [hz k (Finset.mem_range.mp hk),map_zero,zero_mul])
   rw [show n+e+1=e+ (n+1) by ring,Finset.sum_range_add,cx,zero_add,np]
   refine n8 rfl (fun j hj=> ?_)
   have c1:j≤n:=by have :=Finset.mem_range.mp hj;omega
   rw [hπ j,if_pos c1,
     show nT (a (e+j))=nT (a e)*nT ((a e)⁻¹*a (e+j)) by
       rw [← Polynomial.C_mul,mul_inv_cancel_left₀ a3],pow_add]
   ring
 · rw [← HE]
   refine n8 rfl (fun l hl=> ?_)
   have c3:l≤n+e:=by have :=Finset.mem_range.mp hl;omega
   rw [a0 l,if_pos c3]
end t3fa
section t3es
open Finset
open Polynomial in
lemma gb {F:Type*} [Field F] (α γ:F) (y:F[X]) (N:ℕ):
   (X* (1-X)*derivative (derivative y)+ (-C γ- (1-2*C α)*X)*derivative y-
       C α^2*y).coeff N=
     ((N:F)+1)* ((N:F)-γ)*y.coeff (N+1)- ((N:F)-α)^2*y.coeff N:=by
 have e1:X* (1-X)*derivative (derivative y)+ (-C γ- (1-2*C α)*X)*derivative y-
       C α^2*y=X*derivative (derivative y)-X* (X*derivative (derivative y))-
       C γ*derivative y-C (1-2*α)* (X*derivative y)-C (α^2)*y:=by
   simp only [map_sub,map_one,map_mul,map_pow,map_ofNat]
   ring
 rw [e1]
 rcases N with _ | _ | N<;>
   simp only [coeff_sub,coeff_C_mul,coeff_X_mul,coeff_X_mul_zero,
     coeff_derivative]<;>
   push_cast <;>ring
open Polynomial in
lemma j1 {F:Type*} [Field F] (e:ℕ) (α a0 γ:F[X])
   (he: (e:F[X])=2*α-γ) (a2:a0=γ-α) (w:F[X]):
   (1-X)^2* (X* (1-X)*derivative (derivative ((1-X)^e*w))+
       (-γ- (1-2*α)*X)*derivative ((1-X)^e*w)-α^2* ((1-X)^e*w))=
     (1-X)^ (e+2)* (X* (1-X)*derivative (derivative w)+
       (-γ- (1-2*a0)*X)*derivative w-a0^2*w):=by
 have a1:derivative (1-X:F[X])=-1:=by simp
 have h1: (1-X)*derivative ((1-X:F[X])^e)=-(e:F[X])* (1-X)^e:=by
   rw [derivative_pow,a1]
   rcases e with _ | e
   · simp
   · simp only [Nat.add_sub_cancel,map_natCast]
     push_cast
     ring
 have h2: (1-X)^2*derivative (derivative ((1-X:F[X])^e))=
     (e:F[X])* ((e:F[X])-1)* (1-X)^e:=by
   have h3:=congrArg derivative h1
   rw [derivative_mul,a1,derivative_mul,derivative_neg,derivative_natCast] at h3
   linear_combination (1-X)*h3+ (1- (e:F[X]))*h1
 simp only [derivative_mul,derivative_add]
 subst a2
 rw [pow_add]
 linear_combination (X* (1-X)*w)*h2+
   (2*X* (1-X)^2*derivative w+ (-γ- (1-2*α)*X)* (1-X)*w)*h1+
   ((1-X)^e*w* (1-X)* ((e:F[X])*X+γ* (1-X))-
     2*X* (1-X)^2* (1-X)^e*derivative w)*he
open Polynomial in
theorem gm {F:Type*} [Field F] (n e:ℕ)
   (hF:∀i:ℕ,0< i → i≤2*n+e → (i:F)≠0)
   (β π:ℕ→ F) (a3:β 0=1)
   (c0:∀l:ℕ,β (l+1)* (((l:F)+1)* ((l:F)- ((2*n+e:ℕ):F)))=
     β l* ((l:F)- ((n+e:ℕ):F))^2)
   (af:π 0=1)
   (hπ:∀j:ℕ,π (j+1)* (((j:F)+1)* ((j:F)- ((2*n+e:ℕ):F)))=
     π j* ((j:F)- (n:F))^2):
   ∑l∈n3 (n+e+1),nT (β l)*nK^l=
     (1-nK)^e*∑j∈n3 (n+1),nT (π j)*nK^j:=by
 have a1:∀ (f:ℕ→ F) (M N:ℕ),
     (∑l∈n3 M,C (f l)*X^l).coeff N=if N<M then f N else 0:=by
   intro f M N
   rw [finsetSum_coeff]
   simp only [coeff_C_mul_X_pow]
   rw [Finset.sum_ite_eq]
   simp [nQ]
 generalize hW: (∑j∈n3 (n+1),C (π j)*X^j)=W
 have a0:∀N,W.coeff N=if N<n+1 then π N else 0:=by
   intro N
   rw [← hW,a1]
 have al:X* (1-X)*derivative (derivative W)+
     (-C ((2*n+e:ℕ):F)- (1-2*C (n:F))*X)*derivative W-
     C (n:F)^2*W=0:=by
   ext N
   rw [gb,coeff_zero,a0,a0]
   rcases lt_trichotomy N n with h | h | h
   · rw [if_pos (by omega),if_pos (by omega)]
     linear_combination hπ N
   · subst h
     rw [if_neg (by omega),if_pos (by omega)]
     ring
   · rw [if_neg (by omega),if_neg (by omega)]
     ring
 have ai:X* (1-X)*derivative (derivative ((1-X)^e*W))+
     (-C ((2*n+e:ℕ):F)- (1-2*C ((n+e:ℕ):F))*X)*
       derivative ((1-X)^e*W)-
     C ((n+e:ℕ):F)^2* ((1-X)^e*W)=0:=by
   have ht:=j1 e (C ((n+e:ℕ):F)) (C (n:F)) (C ((2*n+e:ℕ):F))
     (by rw [← map_natCast C e,show (2:F[X])=C 2 from (map_ofNat C 2).symm,← map_mul,
       ← map_sub];congr 1;push_cast;ring)
     (by rw [← map_sub];congr 1;push_cast;ring) W
   rw [al,mul_zero] at ht
   have bz: (1-X:F[X])^2≠0:=by
     apply pow_ne_zero
     intro h
     have :=congrArg (fun p:F[X]=>p.coeff 0) h
     simp at this
   exact (mul_eq_zero.mp ht).resolve_left bz
 have hrec:∀N:ℕ,((N:F)+1)* ((N:F)- ((2*n+e:ℕ):F))*
     ((1-X)^e*W).coeff (N+1)=
     ((N:F)- ((n+e:ℕ):F))^2* ((1-X)^e*W).coeff N:=by
   intro N
   have h:=congrArg (fun p:F[X]=>p.coeff N) ai
   simp only [gb,coeff_zero] at h
   linear_combination h
 have b3: ((1-X)^e*W).coeff 0=1:=by
   rw [mul_coeff_zero,coeff_zero_eq_eval_zero ((1-X)^e),a0]
   simp [af]
 have a2:∀N,N≤n+e → ((1-X)^e*W).coeff N=β N:=by
   intro N
   induction N with
   | zero=>intro _;rw [b3,a3]
   | succ N ih=>
     intro hN
     have h1:=hrec N
     have h2:=c0 N
     rw [ih (by omega)] at h1
     have b1: (N:F)+1≠0:=by
       have :=hF (N+1) (by omega) (by omega)
       push_cast at this
       exact this
     have b2: (N:F)- ((2*n+e:ℕ):F)≠0:=by
       have :=hF (2*n+e-N) (by omega) (by omega)
       rw [Nat.cast_sub (by omega)] at this
       intro h
       apply this
       linear_combination-h
     apply mul_left_cancel₀ (mul_ne_zero b1 b2)
     linear_combination h1-h2
 have c1: ((1-X:F[X])^e*W).natDegree≤n+e:=by
   have h1: (1-X:F[X]).natDegree≤1:=(natDegree_sub_le _ _).trans (by simp)
   have h2:W.natDegree≤n:=by
     rw [← hW]
     apply natDegree_sum_le_of_forall_le
     intro j hj
     rw [nQ] at hj
     exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
   calc ((1-X:F[X])^e*W).natDegree≤ ((1-X:F[X])^e).natDegree+W.natDegree:=
         natDegree_mul_le
     _≤e*1+n:=add_le_add (natDegree_pow_le_of_le e h1) h2
     _=n+e:=by ring
 ext N
 rw [a1]
 by_cases hN:N≤n+e
 · rw [if_pos (by omega),a2 N hN]
 · rw [if_neg (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
lemma lk (k j:ℕ):
   ((j:ℚ)+1)* (k.choose (j+1):ℚ)=((k:ℚ)-j)* (k.choose j:ℚ):=by
 by_cases h:j≤k
 · have :=congrArg (fun t:ℕ=> (t:ℚ)) (Nat.choose_succ_right_eq k j)
   push_cast [h] at this
   linear_combination this
 · simp [nw (by omega :k<j),
     nw (by omega :k<j+1)]
lemma gP (k j:ℕ):
   (k.choose (j+1):ℚ)=((k:ℚ)-j)/ ((j:ℚ)+1)* (k.choose j:ℚ):=by
 have h:=lk k j
 have hj: (j:ℚ)+1≠0:=by positivity
 field_simp
 linear_combination h
lemma lj (k j:ℕ):
   ((k+1).choose (j+1):ℚ)=((k:ℚ)+1)/ ((j:ℚ)+1)* (k.choose j:ℚ):=by
 have h:=congrArg (fun t:ℕ=> (t:ℚ)) (Nat.add_one_mul_choose_eq k j)
 push_cast at h
 have hj: (j:ℚ)+1≠0:=by positivity
 field_simp
 linear_combination-h
lemma dT (k:ℕ):
   ((k:ℚ)+1)* ((2* (k+1)).choose (k+1):ℚ)=
     2* (2* (k:ℚ)+1)* ((2*k).choose k:ℚ):=by
 have :=nk k
 rw [na,na] at this
 exact_mod_cast this
lemma gO (k:ℕ):
   (2* (k:ℚ)+1)* (2* (k:ℚ)+2)* ((4* (k+1)).choose (2* (k+1)):ℚ)=
     4* (4* (k:ℚ)+1)* (4* (k:ℚ)+3)* ((4*k).choose (2*k):ℚ):=by
 have h1:=dT (2*k)
 have h2:=dT (2*k+1)
 rw [show 2* (2*k+1+1)=4* (k+1) by ring,show 2*k+1+1=2* (k+1) by ring] at h2
 rw [show 2* (2*k)=4*k by ring] at h1
 push_cast at h1 h2
 linear_combination (2* (k:ℚ)+1)*h2+2* (4* (k:ℚ)+3)*h1
lemma gU (m:ℕ) (f0 f1 f2 G:ℕ→ℚ) (c0 c1 c2:ℚ)
   (a0:∀k,k< m+1 → c0*f0 k+c1*f1 k+c2*f2 k=G (k+1)-G k)
   (a1:G 0=0)
   (a2:G (m+1)+c1*f1 (m+1)+c2*f2 (m+1)+c2*f2 (m+1+1)=0):
   c0*∑k∈range (m+1),f0 k+c1*∑k∈range (m+1+1),f1 k+
     c2*∑k∈range (m+1+1+1),f2 k=0:=by
 have hsum:∑k∈range (m+1),(c0*f0 k+c1*f1 k+c2*f2 k)=G (m+1)-G 0:=by
   rw [← Finset.sum_range_sub G (m+1)]
   exact n8 rfl (fun k hk=>a0 k (mem_range.mp hk))
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← np,← np,
   ← np] at hsum
 rw [n6 f1 (m+1),n6 f2 (m+1+1),
   n6 f2 (m+1)]
 linear_combination hsum+a2-a1
lemma kL (S T c0 c1 c2:ℕ→ℚ) (a0:∀m,c2 m≠0)
   (hS:∀m,c0 m*S m+c1 m*S (m+1)+c2 m*S (m+1+1)=0)
   (hT:∀m,c0 m*T m+c1 m*T (m+1)+c2 m*T (m+1+1)=0)
   (h0:S 0=T 0) (h1:S 1=T 1):∀m,S m=T m:=by
 have key:∀m,S m=T m∧S (m+1)=T (m+1):=by
   intro m
   induction m with
   | zero=>exact ⟨h0,h1⟩
   | succ m ih=>
     refine ⟨ih.2, ?_⟩
     have e:=hS m
     have f:=hT m
     rw [ih.1,ih.2] at e
     exact mul_left_cancel₀ (a0 m) (by linear_combination e-f)
 exact fun m=> (key m).1
theorem ll (n:ℕ):
   ∑k∈n3 (n+1),((2*k).choose k:ℤ)^2* ((4*k).choose (2*k):ℤ)*
       (k.choose (n-k):ℤ)* (-64)^ (n-k)=
     ∑k∈n3 (n+1),((2*k).choose k:ℤ)* ((4*k).choose (2*k):ℤ)*
       ((2* (n-k)).choose (n-k):ℤ)* ((4* (n-k)).choose (2* (n-k)):ℤ):=by
 obtain ⟨s,hs⟩:∃s:ℕ→ℚ,∀k,s k=
     ((2*k).choose k:ℚ)^2* ((4*k).choose (2*k):ℚ):=⟨_,fun _=>rfl⟩
 obtain ⟨g,hg⟩:∃g:ℕ→ℚ,∀k,g k=
     ((2*k).choose k:ℚ)* ((4*k).choose (2*k):ℚ):=⟨_,fun _=>rfl⟩
 have al:∀k:ℕ,s (k+1)=8* (2* (k:ℚ)+1)* (4* (k:ℚ)+1)*
     (4* (k:ℚ)+3)/ ((k:ℚ)+1)^3*s k:=by
   intro k
   have ha:=dT k
   have hb:=gO k
   have af:2* (2* (k:ℚ)+1)≠0:=by positivity
   have h': ((k:ℚ)+1)^3*s (k+1)=
       8* (2* (k:ℚ)+1)* (4* (k:ℚ)+1)* (4* (k:ℚ)+3)*s k:=by
     simp only [hs]
     apply mul_left_cancel₀ af
     linear_combination ((k:ℚ)+1)^2* ((2* (k+1)).choose (k+1):ℚ)^2*hb+
       4* (4* (k:ℚ)+1)* (4* (k:ℚ)+3)* ((4*k).choose (2*k):ℚ)*
         (((k:ℚ)+1)* ((2* (k+1)).choose (k+1):ℚ)+
           2* (2* (k:ℚ)+1)* ((2*k).choose k:ℚ))*ha
   rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
   linear_combination h'
 have a0:∀k:ℕ,g (k+1)=4* (4* (k:ℚ)+1)* (4* (k:ℚ)+3)/
     ((k:ℚ)+1)^2*g k:=by
   intro k
   have ha:=dT k
   have hb:=gO k
   have af:2* (2* (k:ℚ)+1)≠0:=by positivity
   have h': ((k:ℚ)+1)^2*g (k+1)=
       4* (4* (k:ℚ)+1)* (4* (k:ℚ)+3)*g k:=by
     simp only [hg]
     apply mul_left_cancel₀ af
     linear_combination ((k:ℚ)+1)* ((2* (k+1)).choose (k+1):ℚ)*hb+
       4* (4* (k:ℚ)+1)* (4* (k:ℚ)+3)* ((4*k).choose (2*k):ℚ)*ha
   rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
   linear_combination h'
 have ai:s 0=1:=by simp [hs]
 have a3:g 0=1:=by simp [hg]
 have b1:g 1=12:=by
   have h:=a0 0
   rw [a3] at h
   norm_num at h
   exact h
 have b2:s 1=24:=by
   have h:=al 0
   rw [ai] at h
   norm_num at h
   exact h
 obtain ⟨SL,a1⟩:∃SL:ℕ→ℚ,∀m,SL m=
     ∑k∈range (m+1),s k* (k.choose (m-k):ℚ)* (-64)^ (m-k):=⟨_,fun _=>rfl⟩
 obtain ⟨SR,a2⟩:∃SR:ℕ→ℚ,∀m,SR m=
     ∑k∈range (m+1),g k*g (m-k):=⟨_,fun _=>rfl⟩
 have b3:∀m:ℕ,1024* ((m:ℚ)+1)* (2* (m:ℚ)+1)* (2* (m:ℚ)+3)*SL m+
     (-8* (2* (m:ℚ)+3)* (8* (m:ℚ)^2+24* (m:ℚ)+19))*SL (m+1)+
     ((m:ℚ)+2)^3*SL (m+1+1)=0:=by
   intro m
   simp only [a1]
   refine gU m (fun k=>s k* (k.choose (m-k):ℚ)* (-64)^ (m-k))
     (fun k=>s k* (k.choose (m+1-k):ℚ)* (-64)^ (m+1-k))
     (fun k=>s k* (k.choose (m+1+1-k):ℚ)* (-64)^ (m+1+1-k))
     (fun k=>-((m:ℚ)+2)* (k:ℚ)^2*
       (s k* (k.choose (m+1+1-k):ℚ)* (-64)^ (m+1+1-k))) _ _ _ ?_ ?_ ?_
   · intro k hk
     obtain ⟨j,rfl⟩:∃j,m=k+j:=⟨m-k,by omega⟩
     rw [show k+j-k=j by omega,show k+j+1-k=j+1 by omega,
       show k+j+1+1-k=j+1+1 by omega,
       show k+j+1+1- (k+1)=j+1 by omega]
     rw [gP k (j+1),gP k j,lj k j,al k]
     have c0: (j:ℚ)+1≠0:=by positivity
     have c1: (j:ℚ)+1+1≠0:=by positivity
     have c3: (k:ℚ)+1≠0:=by positivity
     push_cast
     field_simp
     ring
   · simp
   · simp only [Nat.sub_self,show m+2- (m+1)=1 by omega,
       Nat.choose_zero_right,
       Nat.choose_one_right,pow_zero,pow_one,al (m+1)]
     have ch: (m:ℚ)+1+1≠0:=by positivity
     push_cast
     field_simp
     ring
 have bz:∀m:ℕ,1024* ((m:ℚ)+1)* (2* (m:ℚ)+1)* (2* (m:ℚ)+3)*SR m+
     (-8* (2* (m:ℚ)+3)* (8* (m:ℚ)^2+24* (m:ℚ)+19))*SR (m+1)+
     ((m:ℚ)+2)^3*SR (m+1+1)=0:=by
   intro m
   simp only [a2]
   refine gU m (fun k=>g k*g (m-k)) (fun k=>g k*g (m+1-k))
     (fun k=>g k*g (m+1+1-k))
     (fun k=>4* (k:ℚ)^2* (16* (m:ℚ)^2-16* (m:ℚ)*k+55* (m:ℚ)-
       26* (k:ℚ)+46)*g k*g (m+1-k)/ ((m+1+1-k:ℕ):ℚ)^2) _ _ _ ?_ ?_ ?_
   · intro k hk
     obtain ⟨j,rfl⟩:∃j,m=k+j:=⟨m-k,by omega⟩
     rw [show k+j-k=j by omega,show k+j+1-k=j+1 by omega,
       show k+j+1+1-k=j+1+1 by omega,
       show k+j+1+1- (k+1)=j+1 by omega,
       show k+j+1- (k+1)=j by omega]
     rw [a0 (j+1),a0 j,a0 k]
     have c0: (j:ℚ)+1≠0:=by positivity
     have c1: (j:ℚ)+1+1≠0:=by positivity
     have c3: (k:ℚ)+1≠0:=by positivity
     push_cast
     field_simp
     ring
   · simp
   · simp only [Nat.sub_self,show m+2- (m+1)=1 by omega,
       a0 (m+1),a3,b1]
     have ch: (m:ℚ)+1+1≠0:=by positivity
     push_cast
     field_simp
     ring
 have h0:SL 0=SR 0:=by
   rw [a1,a2]
   simp [ai,a3]
 have h1:SL 1=SR 1:=by
   rw [a1,a2]
   simp [n6,ai,a3,b1,b2]
   norm_num
 have key:=kL SL SR
   (fun m=>1024* ((m:ℚ)+1)* (2* (m:ℚ)+1)* (2* (m:ℚ)+3))
   (fun m=>-8* (2* (m:ℚ)+3)* (8* (m:ℚ)^2+24* (m:ℚ)+19))
   (fun m=> ((m:ℚ)+2)^3) (fun m=> (by positivity : ((m:ℚ)+2)^3≠0)) b3 bz h0 h1 n
 rw [a1,a2] at key
 simp only [hs,hg] at key
 apply Int.cast_injective (α:=ℚ)
 push_cast
 simp only [mul_assoc] at key⊢
 exact key
end t3es
section t3ca
open Finset Polynomial
set_option maxHeartbeats 4000000 in
theorem lL {R:Type*} [CommRing R] (x Na Nb Da Db Wa Wb:R)
   (a2:Na=-(6908733*x^13)-179627058*x^12-2714364432*x^11-25500389382*x^10-154096730775*x^9-626419426932*x^8-1769046115824*x^7-3522033556236*x^6-4931695770651*x^5-4753262635290*x^4-3000285808416*x^3-1115240571822*x^2-184790658481*x^1) (a3:Nb=32240754*x^12+695479122*x^11+6991126038*x^10+42685734780*x^9+173722394196*x^8+490643206092*x^7+976836253068*x^6+1367806303656*x^5+1318317858234*x^4+832129563330*x^3+309312082014*x^2+51251707260*x^1) (a0:Da=9477*x^6+34749*x^5+283257*x^4+638118*x^3+782145*x^2+450957*x^1+84305*x^0) (a1:Db=-(22113*x^5)-71604*x^4-177606*x^3-216918*x^2-125073*x^1-23382*x^0) (af:Wa=-(65474062641*x^18)-720214689051*x^17-15080859094977*x^16-165343832856072*x^15-1050640458512580*x^14-4664761294752468*x^13-15729437435535252*x^12-42292692879895224*x^11-96164502278594958*x^10-198959377186383138*x^9-393832240765858206*x^8-731973437322501816*x^7-1191864021680562516*x^6-1586200362756213204*x^5-1634893655231489796*x^4-1241490657651286536*x^3-650456005462605225*x^2-209416122313536411*x^1-31157552912233865*x^0) (ai:Wb=458318438487*x^17+6067263138066*x^16+48247109270568*x^15+288823065066432*x^14+1288515541864356*x^13+4360681785141864*x^12+11729970934612632*x^11+26671322714911056*x^10+55181409431575050*x^9+109229410580666220*x^8+203012904648070296*x^7+330563603349888480*x^6+439932826236700836*x^5+453437915682144744*x^4+344327555705478696*x^3+180404036932992912*x^2+58081582070022615*x^1+8641550357157042*x^0):
   234*Da^4*Na-845*Da^4*Nb-3380*Da^3*Db*Na+12168*Da^3*Db*Nb+18252*Da^2*Db^2*Na-65910*Da^2*Db^2*Nb+468*Da^2*Na^2+6084*Da^2*Nb^2-43940*Da*Db^3*Na+158184*Da*Db^3*Nb+24336*Da*Db*Na*Nb+39546*Db^4*Na-142805*Db^4*Nb+6084*Db^2*Na^2+79092*Db^2*Nb^2+117*Na^3+4563*Na*Nb^2+9*Wa^2*x^3+36*Wa^2*x^2+18*Wa^2*x-130*Wa*Wb*x+117*Wb^2*x^3+468*Wb^2*x^2+234*Wb^2*x=0:=by
 subst a2 a3 a0 a1 af ai
 ring
set_option maxHeartbeats 4000000 in
theorem lM {R:Type*} [CommRing R] (x Na Nb Da Db Wa Wb:R)
   (a2:Na=-(6908733*x^13)-179627058*x^12-2714364432*x^11-25500389382*x^10-154096730775*x^9-626419426932*x^8-1769046115824*x^7-3522033556236*x^6-4931695770651*x^5-4753262635290*x^4-3000285808416*x^3-1115240571822*x^2-184790658481*x^1) (a3:Nb=32240754*x^12+695479122*x^11+6991126038*x^10+42685734780*x^9+173722394196*x^8+490643206092*x^7+976836253068*x^6+1367806303656*x^5+1318317858234*x^4+832129563330*x^3+309312082014*x^2+51251707260*x^1) (a0:Da=9477*x^6+34749*x^5+283257*x^4+638118*x^3+782145*x^2+450957*x^1+84305*x^0) (a1:Db=-(22113*x^5)-71604*x^4-177606*x^3-216918*x^2-125073*x^1-23382*x^0) (af:Wa=-(65474062641*x^18)-720214689051*x^17-15080859094977*x^16-165343832856072*x^15-1050640458512580*x^14-4664761294752468*x^13-15729437435535252*x^12-42292692879895224*x^11-96164502278594958*x^10-198959377186383138*x^9-393832240765858206*x^8-731973437322501816*x^7-1191864021680562516*x^6-1586200362756213204*x^5-1634893655231489796*x^4-1241490657651286536*x^3-650456005462605225*x^2-209416122313536411*x^1-31157552912233865*x^0) (ai:Wb=458318438487*x^17+6067263138066*x^16+48247109270568*x^15+288823065066432*x^14+1288515541864356*x^13+4360681785141864*x^12+11729970934612632*x^11+26671322714911056*x^10+55181409431575050*x^9+109229410580666220*x^8+203012904648070296*x^7+330563603349888480*x^6+439932826236700836*x^5+453437915682144744*x^4+344327555705478696*x^3+180404036932992912*x^2+58081582070022615*x^1+8641550357157042*x^0):
   -65*Da^4*Na+234*Da^4*Nb+936*Da^3*Db*Na-3380*Da^3*Db*Nb-5070*Da^2*Db^2*Na+18252*Da^2*Db^2*Nb+936*Da^2*Na*Nb+12168*Da*Db^3*Na-43940*Da*Db^3*Nb+936*Da*Db*Na^2+12168*Da*Db*Nb^2-10985*Db^4*Na+39546*Db^4*Nb+12168*Db^2*Na*Nb+351*Na^2*Nb+1521*Nb^3-5*Wa^2*x+18*Wa*Wb*x^3+72*Wa*Wb*x^2+36*Wa*Wb*x-65*Wb^2*x=0:=by
 subst a2 a3 a0 a1 af ai
 ring
set_option maxHeartbeats 1000000 in
theorem kr {R:Type*} [CommRing R] (x Na Nb Da Db a2 a3 a0 a1 Wa:R)
   (bz:Na=-(6908733*x^13)-179627058*x^12-2714364432*x^11-25500389382*x^10-154096730775*x^9-626419426932*x^8-1769046115824*x^7-3522033556236*x^6-4931695770651*x^5-4753262635290*x^4-3000285808416*x^3-1115240571822*x^2-184790658481*x^1) (c0:Nb=32240754*x^12+695479122*x^11+6991126038*x^10+42685734780*x^9+173722394196*x^8+490643206092*x^7+976836253068*x^6+1367806303656*x^5+1318317858234*x^4+832129563330*x^3+309312082014*x^2+51251707260*x^1) (b2:Da=9477*x^6+34749*x^5+283257*x^4+638118*x^3+782145*x^2+450957*x^1+84305*x^0) (b3:Db=-(22113*x^5)-71604*x^4-177606*x^3-216918*x^2-125073*x^1-23382*x^0) (al:a2=-(89813529*x^12)-2155524696*x^11-29858008752*x^10-255003893820*x^9-1386870576975*x^8-5011355415456*x^7-12383322810768*x^6-21132201337416*x^5-24658478853255*x^4-19013050541160*x^3-9000857425248*x^2-2230481143644*x^1-184790658481*x^0) (b1:a3=386889048*x^11+7650270342*x^10+69911260380*x^9+384171613020*x^8+1389779153568*x^7+3434502442644*x^6+5861017518408*x^5+6839031518280*x^4+5273271432936*x^3+2496388689990*x^2+618624164028*x^1+51251707260*x^0) (af:a0=56862*x^5+173745*x^4+1133028*x^3+1914354*x^2+1564290*x^1+450957*x^0) (ai:a1=-(110565*x^4)-286416*x^3-532818*x^2-433836*x^1-125073*x^0)
   (c1:Wa=-(65474062641*x^18)-720214689051*x^17-15080859094977*x^16-165343832856072*x^15-1050640458512580*x^14-4664761294752468*x^13-15729437435535252*x^12-42292692879895224*x^11-96164502278594958*x^10-198959377186383138*x^9-393832240765858206*x^8-731973437322501816*x^7-1191864021680562516*x^6-1586200362756213204*x^5-1634893655231489796*x^4-1241490657651286536*x^3-650456005462605225*x^2-209416122313536411*x^1-31157552912233865*x^0):
   Wa=a2*Da+13*a3*Db-2*Na*a0-26*Nb*a1:=by
 subst bz c0 b2 b3 al b1 af ai c1
 ring
set_option maxHeartbeats 1000000 in
theorem ks {R:Type*} [CommRing R] (x Na Nb Da Db a2 a3 a0 a1 Wb:R)
   (bz:Na=-(6908733*x^13)-179627058*x^12-2714364432*x^11-25500389382*x^10-154096730775*x^9-626419426932*x^8-1769046115824*x^7-3522033556236*x^6-4931695770651*x^5-4753262635290*x^4-3000285808416*x^3-1115240571822*x^2-184790658481*x^1) (c0:Nb=32240754*x^12+695479122*x^11+6991126038*x^10+42685734780*x^9+173722394196*x^8+490643206092*x^7+976836253068*x^6+1367806303656*x^5+1318317858234*x^4+832129563330*x^3+309312082014*x^2+51251707260*x^1) (b2:Da=9477*x^6+34749*x^5+283257*x^4+638118*x^3+782145*x^2+450957*x^1+84305*x^0) (b3:Db=-(22113*x^5)-71604*x^4-177606*x^3-216918*x^2-125073*x^1-23382*x^0) (al:a2=-(89813529*x^12)-2155524696*x^11-29858008752*x^10-255003893820*x^9-1386870576975*x^8-5011355415456*x^7-12383322810768*x^6-21132201337416*x^5-24658478853255*x^4-19013050541160*x^3-9000857425248*x^2-2230481143644*x^1-184790658481*x^0) (b1:a3=386889048*x^11+7650270342*x^10+69911260380*x^9+384171613020*x^8+1389779153568*x^7+3434502442644*x^6+5861017518408*x^5+6839031518280*x^4+5273271432936*x^3+2496388689990*x^2+618624164028*x^1+51251707260*x^0) (af:a0=56862*x^5+173745*x^4+1133028*x^3+1914354*x^2+1564290*x^1+450957*x^0) (ai:a1=-(110565*x^4)-286416*x^3-532818*x^2-433836*x^1-125073*x^0)
   (c1:Wb=458318438487*x^17+6067263138066*x^16+48247109270568*x^15+288823065066432*x^14+1288515541864356*x^13+4360681785141864*x^12+11729970934612632*x^11+26671322714911056*x^10+55181409431575050*x^9+109229410580666220*x^8+203012904648070296*x^7+330563603349888480*x^6+439932826236700836*x^5+453437915682144744*x^4+344327555705478696*x^3+180404036932992912*x^2+58081582070022615*x^1+8641550357157042*x^0):
   Wb=a2*Db+a3*Da-2*Na*a1-2*Nb*a0:=by
 subst bz c0 b2 b3 al b1 af ai c1
 ring
set_option maxHeartbeats 1000000 in
theorem lg {R:Type*} [CommRing R] (P P1:R[X])
   (h:P=-(6908733*X^13)-179627058*X^12-2714364432*X^11-25500389382*X^10-154096730775*X^9-626419426932*X^8-1769046115824*X^7-3522033556236*X^6-4931695770651*X^5-4753262635290*X^4-3000285808416*X^3-1115240571822*X^2-184790658481*X^1)
   (h1:P1=-(89813529*X^12)-2155524696*X^11-29858008752*X^10-255003893820*X^9-1386870576975*X^8-5011355415456*X^7-12383322810768*X^6-21132201337416*X^5-24658478853255*X^4-19013050541160*X^3-9000857425248*X^2-2230481143644*X^1-184790658481*X^0):
   derivative P=P1:=by
 subst h h1
 simp only [derivative_sub,derivative_neg,derivative_mul,derivative_ofNat,derivative_X_pow,zero_mul,zero_add,map_ofNat,o8,nV,map_one]
 ring
set_option maxHeartbeats 1000000 in
theorem lh {R:Type*} [CommRing R] (P P1:R[X])
   (h:P=32240754*X^12+695479122*X^11+6991126038*X^10+42685734780*X^9+173722394196*X^8+490643206092*X^7+976836253068*X^6+1367806303656*X^5+1318317858234*X^4+832129563330*X^3+309312082014*X^2+51251707260*X^1)
   (h1:P1=386889048*X^11+7650270342*X^10+69911260380*X^9+384171613020*X^8+1389779153568*X^7+3434502442644*X^6+5861017518408*X^5+6839031518280*X^4+5273271432936*X^3+2496388689990*X^2+618624164028*X^1+51251707260*X^0):
   derivative P=P1:=by
 subst h h1
 simp only [derivative_add,derivative_mul,derivative_ofNat,derivative_X_pow,zero_mul,zero_add,map_ofNat,o8,nV,map_one]
 ring
set_option maxHeartbeats 1000000 in
theorem ld {R:Type*} [CommRing R] (P P1:R[X])
   (h:P=9477*X^6+34749*X^5+283257*X^4+638118*X^3+782145*X^2+450957*X^1+84305*X^0)
   (h1:P1=56862*X^5+173745*X^4+1133028*X^3+1914354*X^2+1564290*X^1+450957*X^0):
   derivative P=P1:=by
 subst h h1
 simp only [derivative_add,derivative_mul,derivative_ofNat,derivative_X_pow,zero_mul,zero_add,map_ofNat,o8,nV,map_one,Nat.cast_zero,map_zero,mul_zero,add_zero]
 ring
set_option maxHeartbeats 1000000 in
theorem lf {R:Type*} [CommRing R] (P P1:R[X])
   (h:P=-(22113*X^5)-71604*X^4-177606*X^3-216918*X^2-125073*X^1-23382*X^0)
   (h1:P1=-(110565*X^4)-286416*X^3-532818*X^2-433836*X^1-125073*X^0):
   derivative P=P1:=by
 subst h h1
 simp only [derivative_sub,derivative_neg,derivative_mul,derivative_ofNat,derivative_X_pow,zero_mul,zero_add,map_ofNat,o8,nV,map_one,Nat.cast_zero,map_zero,mul_zero,sub_zero]
 ring
set_option maxHeartbeats 1000000 in
theorem l9 {R:Type*} [CommRing R] (P:R[X])
   (h:P=9477*X^6+34749*X^5+283257*X^4+638118*X^3+782145*X^2+450957*X^1+84305*X^0):
   P.coeff 6=9477:=by
 subst h
 simp only [coeff_add,coeff_ofNat_mul,coeff_X_pow]
 norm_num
set_option maxHeartbeats 1000000 in
theorem la {R:Type*} [CommRing R] (P:R[X])
   (h:P=-(22113*X^5)-71604*X^4-177606*X^3-216918*X^2-125073*X^1-23382*X^0):
   P.coeff 6=0:=by
 subst h
 simp only [coeff_sub,coeff_neg,coeff_ofNat_mul,coeff_X_pow]
 norm_num
set_option maxHeartbeats 1000000 in
theorem lb {R:Type*} [CommRing R] (P:R[X])
   (h:P=-(65474062641*X^18)-720214689051*X^17-15080859094977*X^16-165343832856072*X^15-1050640458512580*X^14-4664761294752468*X^13-15729437435535252*X^12-42292692879895224*X^11-96164502278594958*X^10-198959377186383138*X^9-393832240765858206*X^8-731973437322501816*X^7-1191864021680562516*X^6-1586200362756213204*X^5-1634893655231489796*X^4-1241490657651286536*X^3-650456005462605225*X^2-209416122313536411*X^1-31157552912233865*X^0):
   P.coeff 18=-65474062641:=by
 subst h
 simp only [coeff_sub,coeff_neg,coeff_ofNat_mul,coeff_X_pow]
 norm_num
set_option maxHeartbeats 1000000 in
theorem lc {R:Type*} [CommRing R] (P:R[X])
   (h:P=458318438487*X^17+6067263138066*X^16+48247109270568*X^15+288823065066432*X^14+1288515541864356*X^13+4360681785141864*X^12+11729970934612632*X^11+26671322714911056*X^10+55181409431575050*X^9+109229410580666220*X^8+203012904648070296*X^7+330563603349888480*X^6+439932826236700836*X^5+453437915682144744*X^4+344327555705478696*X^3+180404036932992912*X^2+58081582070022615*X^1+8641550357157042*X^0):
   P.coeff 18=0:=by
 subst h
 simp only [coeff_add,coeff_ofNat_mul,coeff_X_pow]
 norm_num
theorem iZ {R:Type*} [CommRing R] (a0:R) (m:ℕ):
   ((X^3+4*X^2+C a0*X:R[X])^m).coeff (2*m)=
     ∑i∈n3 (m+1),(m.choose (2*i):R)* ((2*i).choose i:R)*
       4^ (m-2*i)*a0^i:=by
 have hf: (X^3+4*X^2+C a0*X:R[X])=(X^3+C a0*X)+C 4*X^2:=by
   rw [map_ofNat C 4]
   ring
 have a1: ((X^3+C a0*X)+C 4*X^2:R[X])^m=
     ∑j∈range (m+1),∑k∈range (j+1),
       C (a0^ (j-k)*4^ (m-j)* (j.choose k:R)* (m.choose j:R))*
         X^ (3*k+ (j-k)+2* (m-j)):=by
   rw [add_pow]
   refine n8 rfl (fun j _=> ?_)
   rw [add_pow,Finset.sum_mul,Finset.sum_mul]
   refine n8 rfl (fun k _=> ?_)
   simp only [map_mul,map_pow,map_natCast,map_ofNat]
   ring
 rw [hf,a1,finsetSum_coeff]
 simp_rw [finsetSum_coeff,coeff_C_mul_X_pow]
 have step1:∀j∈range (m+1),
     (∑k∈range (j+1),if 2*m=3*k+ (j-k)+2* (m-j) then
       a0^ (j-k)*4^ (m-j)* (j.choose k:R)* (m.choose j:R) else 0)=
     ∑k∈range (m+1),if j=2*k then
       a0^ (j-k)*4^ (m-j)* (j.choose k:R)* (m.choose j:R) else 0:=by
   intro j hj
   rw [nQ] at hj
   rw [← Finset.sum_subset (s₁:=range (j+1)) (s₂:=range (m+1))]
   · refine n8 rfl (fun k hk=> ?_)
     rw [nQ] at hk
     have e: (2*m=3*k+ (j-k)+2* (m-j))↔ (j=2*k):=by omega
     simp only [e]
   · intro k hk
     simp only [nQ] at hk⊢
     omega
   · intro k _ hk
     simp only [nQ] at hk
     have :¬ (j=2*k):=by omega
     simp only [this,if_false]
 rw [n8 rfl step1,Finset.sum_comm]
 refine n8 rfl (fun i hi=> ?_)
 rw [Finset.sum_ite_eq']
 split_ifs with h
 · have e:2*i-i=i:=by omega
   rw [e]
   ring
 · simp only [nQ,not_lt] at h
   rw [nw (by omega :m<2*i)]
   simp
theorem lN {R:Type*} [CommRing R] (S Na Nb Da Db a3 a1 a2 a0 Wa Wb:R)
   (hS:S^2=13)
   (af:Wa=a3*Da+13*a1*Db-2*Na*a2-26*Nb*a0)
   (ai:Wb=a3*Db+a1*Da-2*Na*a0-2*Nb*a2):
   (a3+S*a1)* (Da+S*Db)-2* (Na+S*Nb)* (a2+S*a0)=Wa+S*Wb:=by
 rw [af,ai]
 linear_combination (a1*Db-2*Nb*a0)*hS
theorem kt {R:Type*} [CommRing R] (N D W x a c S:R)
   (hE:13* (9*N^3+36*N^2*D^2+ (18-5*S)*N*D^4)+
     (9*x^3+36*x^2+ (18-5*S)*x)*W^2=0)
   (ha:9*a=18-5*S) (hc:13*c=-1):
   117* (N^3+4*N^2*D^2+a*N*D^4-c* (x^3+4*x^2+a*x)*W^2)=0:=by
 linear_combination hE+ (13*N*D^4+x*W^2)*ha-
   (9*x^3+36*x^2+9*a*x)*W^2*hc
set_option maxHeartbeats 1000000 in
theorem ku {R:Type*} [CommRing R] (S Na Nb Da Db Wa Wb x N D W:R)
   (hS:S^2=13) (hN:N=Na+S*Nb) (hD:D=Da+S*Db) (hW:W=Wa+S*Wb)
   (hA:234*Da^4*Na-845*Da^4*Nb-3380*Da^3*Db*Na+12168*Da^3*Db*Nb+18252*Da^2*Db^2*Na-65910*Da^2*Db^2*Nb+468*Da^2*Na^2+6084*Da^2*Nb^2-43940*Da*Db^3*Na+158184*Da*Db^3*Nb+24336*Da*Db*Na*Nb+39546*Db^4*Na-142805*Db^4*Nb+6084*Db^2*Na^2+79092*Db^2*Nb^2+117*Na^3+4563*Na*Nb^2+9*Wa^2*x^3+36*Wa^2*x^2+18*Wa^2*x-130*Wa*Wb*x+117*Wb^2*x^3+468*Wb^2*x^2+234*Wb^2*x=0)
   (hB:-65*Da^4*Na+234*Da^4*Nb+936*Da^3*Db*Na-3380*Da^3*Db*Nb-5070*Da^2*Db^2*Na+18252*Da^2*Db^2*Nb+936*Da^2*Na*Nb+12168*Da*Db^3*Na-43940*Da*Db^3*Nb+936*Da*Db*Na^2+12168*Da*Db*Nb^2-10985*Db^4*Na+39546*Db^4*Nb+12168*Db^2*Na*Nb+351*Na^2*Nb+1521*Nb^3-5*Wa^2*x+18*Wa*Wb*x^3+72*Wa*Wb*x^2+36*Wa*Wb*x-65*Wb^2*x=0):
   13* (9*N^3+36*N^2*D^2+ (18-5*S)*N*D^4)+
     (9*x^3+36*x^2+ (18-5*S)*x)*W^2=0:=by
 subst hN hD hW
 linear_combination hA+S*hB+ (-65*Da^4*Nb-260*Da^3*Db*Na-260*Da^3*Db*Nb*S+936*Da^3*Db*Nb-390*Da^2*Db^2*Na*S+1404*Da^2*Db^2*Na-390*Da^2*Db^2*Nb*S^2+1404*Da^2*Db^2*Nb*S-5070*Da^2*Db^2*Nb+468*Da^2*Nb^2-260*Da*Db^3*Na*S^2+936*Da*Db^3*Na*S-3380*Da*Db^3*Na-260*Da*Db^3*Nb*S^3+936*Da*Db^3*Nb*S^2-3380*Da*Db^3*Nb*S+12168*Da*Db^3*Nb+1872*Da*Db*Na*Nb+936*Da*Db*Nb^2*S-65*Db^4*Na*S^3+234*Db^4*Na*S^2-845*Db^4*Na*S+3042*Db^4*Na-65*Db^4*Nb*S^4+234*Db^4*Nb*S^3-845*Db^4*Nb*S^2+3042*Db^4*Nb*S-10985*Db^4*Nb+468*Db^2*Na^2+936*Db^2*Na*Nb*S+468*Db^2*Nb^2*S^2+6084*Db^2*Nb^2+351*Na*Nb^2+117*Nb^3*S-5*S*Wb^2*x-10*Wa*Wb*x+9*Wb^2*x^3+36*Wb^2*x^2+18*Wb^2*x)*hS
set_option maxHeartbeats 1000000 in
theorem iP (p:ℕ) [Fact p.Prime] (f0:7≤p) (eN:p≠13) (m:ℕ) (hm:p=2*m+1)
   {K:Type*} [Field K] [IsAlgClosed K] [CharP K p]
   (cI: (-13:K)^m=-1) (s:K) (hs:s^2=13)
   (cL:∀ (a0 c:K) (N D:Polynomial K),c^m=-1 → D≠0 →
     oh N*D-2*N*oh D≠0 →
     N^3+4*N^2*D^2+nT a0*N*D^4=
       nT c* (nK^3+4*nK^2+nT a0*nK)*
         (oh N*D-2*N*oh D)^2 →
     ((nK^3+4*nK^2+nT a0*nK)^m).coeff (p-1)=0):
   ∑i∈n3 (m+1),(m.choose (2*i):K)* ((2*i).choose i:K)*4^ (m-2*i)*
     (2-5*s/9)^i=0:=by
 have h3: (3:K)≠0:=by
   intro h
   have h': ((3:ℕ):K)=0:=by exact_mod_cast h
   rw [nA K p] at h'
   have :=o5 (by norm_num) h'
   omega
 have cx: (13:K)≠0:=by
   intro h
   have h': ((13:ℕ):K)=0:=by exact_mod_cast h
   rw [nA K p] at h'
   rcases (by norm_num :Nat.Prime 13).eq_one_or_self_of_dvd p h' with h1 | h1<;>omega
 have h9: (9:K)≠0:=by
   have e: (9:K)=3*3:=by norm_num
   rw [e];exact mul_ne_zero h3 h3
 obtain ⟨Na,a3⟩:∃q:K[X],q=-(6908733*X^13)-179627058*X^12-2714364432*X^11-25500389382*X^10-154096730775*X^9-626419426932*X^8-1769046115824*X^7-3522033556236*X^6-4931695770651*X^5-4753262635290*X^4-3000285808416*X^3-1115240571822*X^2-184790658481*X^1:=⟨_,rfl⟩
 obtain ⟨Nb,af⟩:∃q:K[X],q=32240754*X^12+695479122*X^11+6991126038*X^10+42685734780*X^9+173722394196*X^8+490643206092*X^7+976836253068*X^6+1367806303656*X^5+1318317858234*X^4+832129563330*X^3+309312082014*X^2+51251707260*X^1:=⟨_,rfl⟩
 obtain ⟨Da,a1⟩:∃q:K[X],q=9477*X^6+34749*X^5+283257*X^4+638118*X^3+782145*X^2+450957*X^1+84305*X^0:=⟨_,rfl⟩
 obtain ⟨Db,a2⟩:∃q:K[X],q=-(22113*X^5)-71604*X^4-177606*X^3-216918*X^2-125073*X^1-23382*X^0:=⟨_,rfl⟩
 obtain ⟨b1,c3⟩:∃q:K[X],q=-(89813529*X^12)-2155524696*X^11-29858008752*X^10-255003893820*X^9-1386870576975*X^8-5011355415456*X^7-12383322810768*X^6-21132201337416*X^5-24658478853255*X^4-19013050541160*X^3-9000857425248*X^2-2230481143644*X^1-184790658481*X^0:=⟨_,rfl⟩
 obtain ⟨b2,ch⟩:∃q:K[X],q=386889048*X^11+7650270342*X^10+69911260380*X^9+384171613020*X^8+1389779153568*X^7+3434502442644*X^6+5861017518408*X^5+6839031518280*X^4+5273271432936*X^3+2496388689990*X^2+618624164028*X^1+51251707260*X^0:=⟨_,rfl⟩
 obtain ⟨ai,c0⟩:∃q:K[X],q=56862*X^5+173745*X^4+1133028*X^3+1914354*X^2+1564290*X^1+450957*X^0:=⟨_,rfl⟩
 obtain ⟨al,c1⟩:∃q:K[X],q=-(110565*X^4)-286416*X^3-532818*X^2-433836*X^1-125073*X^0:=⟨_,rfl⟩
 obtain ⟨Wa,b3⟩:∃q:K[X],q=-(65474062641*X^18)-720214689051*X^17-15080859094977*X^16-165343832856072*X^15-1050640458512580*X^14-4664761294752468*X^13-15729437435535252*X^12-42292692879895224*X^11-96164502278594958*X^10-198959377186383138*X^9-393832240765858206*X^8-731973437322501816*X^7-1191864021680562516*X^6-1586200362756213204*X^5-1634893655231489796*X^4-1241490657651286536*X^3-650456005462605225*X^2-209416122313536411*X^1-31157552912233865*X^0:=⟨_,rfl⟩
 obtain ⟨Wb,bz⟩:∃q:K[X],q=458318438487*X^17+6067263138066*X^16+48247109270568*X^15+288823065066432*X^14+1288515541864356*X^13+4360681785141864*X^12+11729970934612632*X^11+26671322714911056*X^10+55181409431575050*X^9+109229410580666220*X^8+203012904648070296*X^7+330563603349888480*X^6+439932826236700836*X^5+453437915682144744*X^4+344327555705478696*X^3+180404036932992912*X^2+58081582070022615*X^1+8641550357157042*X^0:=⟨_,rfl⟩
 obtain ⟨N,hN⟩:∃q:K[X],q=Na+C s*Nb:=⟨_,rfl⟩
 obtain ⟨D,hD⟩:∃q:K[X],q=Da+C s*Db:=⟨_,rfl⟩
 obtain ⟨W,hW⟩:∃q:K[X],q=Wa+C s*Wb:=⟨_,rfl⟩
 have hS: (C s)^2=(13:K[X]):=by
   rw [← map_pow,hs,map_ofNat]
 have d1:=kr X Na Nb Da Db b1 b2 ai al Wa a3 af a1 a2 c3 ch c0 c1 b3
 have d2:=ks X Na Nb Da Db b1 b2 ai al Wb a3 af a1 a2 c3 ch c0 c1 bz
 have cF:derivative N*D-2*N*derivative D=W:=by
   rw [hN,hD,hW,derivative_add,derivative_add,derivative_C_mul,derivative_C_mul,
     lg Na b1 a3 c3,lh Nb b2 af ch,ld Da ai a1 c0,
     lf Db al a2 c1]
   exact lN (C s) Na Nb Da Db b1 b2 ai al Wa Wb hS d1 d2
 have hE:=ku (C s) Na Nb Da Db Wa Wb X N D W hS hN hD hW
   (lL X Na Nb Da Db Wa Wb a3 af a1 a2 b3 bz)
   (lM X Na Nb Da Db Wa Wb a3 af a1 a2 b3 bz)
 have hc: (-1/13:K)^m=-1:=by
   have e: (-1/13:K)=(-13)⁻¹:=by rw [inv_neg,neg_div,one_div]
   rw [e,inv_pow,cI,inv_neg,inv_one]
 have d0:D≠0:=by
   intro h0
   have h6:=congrArg (fun q:K[X]=>q.coeff 6) h0
   simp only [hD,coeff_add,coeff_C_mul,coeff_zero,l9 Da a1,la Db a2,
     mul_zero,add_zero] at h6
   have e: (9477:K)=3^6*13:=by norm_num
   rw [e] at h6
   exact mul_ne_zero (pow_ne_zero 6 h3) cx h6
 have d3:W≠0:=by
   intro h0
   have cy:=congrArg (fun q:K[X]=>q.coeff 18) h0
   simp only [hW,coeff_add,coeff_C_mul,coeff_zero,lb Wa b3,lc Wb bz,
     mul_zero,add_zero,neg_eq_zero] at cy
   have e: (65474062641:K)=3^18*13^2:=by norm_num
   rw [e] at cy
   exact mul_ne_zero (pow_ne_zero 18 h3) (pow_ne_zero 2 cx) cy
 have ha: (9:K[X])*C (2-5*s/9)=18-5*C s:=by
   have hK: (9:K)* (2-5*s/9)=18-5*s:=by
     field_simp
     ring
   rw [show (9:K[X])=C (9:K) from (map_ofNat C 9).symm,← map_mul,hK,map_sub,map_mul,
     map_ofNat,map_ofNat]
 have e3: (13:K[X])*C (-1/13)=-1:=by
   have hK: (13:K)* (-1/13)=-1:=by
     field_simp
   rw [show (13:K[X])=C (13:K) from (map_ofNat C 13).symm,← map_mul,hK,map_neg,map_one]
 have cN: (117:K[X])≠0:=by
   have e: (117:K[X])=C (3*3*13):=by
     rw [map_mul,map_mul,map_ofNat,map_ofNat];norm_num
   rw [e,Ne,C_eq_zero]
   exact mul_ne_zero (mul_ne_zero h3 h3) cx
 have h0:=kt N D W X (C (2-5*s/9)) (C (-1/13)) (C s) hE ha e3
 have e4:N^3+4*N^2*D^2+C (2-5*s/9)*N*D^4=
     C (-1/13)* (X^3+4*X^2+C (2-5*s/9)*X)*W^2:=by
   rcases mul_eq_zero.mp h0 with h | h
   · exact absurd h cN
   · exact sub_eq_zero.mp h
 have key:=cL (2-5*s/9) (-1/13) N D hc d0 (by rw [cF];exact d3)
   (by rw [cF];exact e4)
 rw [show p-1=2*m by omega] at key
 exact (iZ (2-5*s/9) m).symm.trans key
end t3ca
section t3nm
open OMA.S_oeis_a179536 Finset
lemma lA (p:ℕ) (hp:p.Prime): (p:ℤ)^2∣ ((2*p).choose p:ℤ)-2:=by
 obtain ⟨n,rfl⟩:∃n,p=n+1:=⟨p-1,by have :=hp.two_le;omega⟩
 have hv:=Nat.add_choose_eq (n+1) (n+1) (n+1)
 rw [nh,n6,
   Finset.sum_range_succ'] at hv
 simp only [Nat.choose_self,Nat.choose_zero_right,Nat.sub_self,Nat.sub_zero,mul_one] at hv
 have key: (((n+1+ (n+1)).choose (n+1):ℕ):ℤ)-2=
     ∑i∈range n,(((n+1).choose (i+1):ℕ):ℤ)* (((n+1).choose (n+1- (i+1)):ℕ):ℤ):=by
   rw [hv];push_cast;ring
 rw [show 2* (n+1)=n+1+ (n+1) by ring,key]
 apply Finset.dvd_sum
 intro i hi
 rw [nQ] at hi
 rw [pow_two]
 apply mul_dvd_mul
 · exact_mod_cast hp.dvd_choose_self (by omega) (by omega)
 · exact_mod_cast hp.dvd_choose_self (by omega) (by omega)
theorem lm (p:ℕ) (hp:p.Prime) (cx:5≤p) (m:ℕ) (hm:p=2*m+1) (r:ℕ) (hr:r≤2*m):
   ((p:ℤ)^2∣ (2*r+1)* ((2*r).choose r:ℤ)*∑k∈n3 p,(k.choose r:ℤ)^2-p)∧
   (m≤r → (p:ℤ)^3∣ (2*r+1)* ((2*r).choose r:ℤ)*∑k∈n3 p,(k.choose r:ℤ)^2-p):=by
 obtain ⟨E,hE⟩:∃E:ℕ→ℤ,∀r,E r=
     (2*r+1)* ((2*r).choose r:ℤ)*∑k∈n3 p,(k.choose r:ℤ)^2:=
   ⟨_,fun _=>rfl⟩
 rw [← hE]
 have c1: (p:ℤ)=2*m+1:=by rw [hm];push_cast;ring
 have a0:∀r:ℕ,((r:ℤ)+1)* (E (r+1)-E r)=
     (2*r+1)* ((2*r).choose r:ℤ)* (p.choose (r+1):ℤ)^2* (2*p-3*r-3):=by
   intro r
   have h1: ((r:ℤ)+1)* ((2* (r+1)).choose (r+1):ℤ)=
       2* (2*r+1)* ((2*r).choose r:ℤ):=by
     have :=nk r
     rw [na,na] at this
     exact_mod_cast this
   have h2:=eK p r
   rw [hE,hE]
   push_cast
   linear_combination (2* (r:ℤ)+3)* (∑k∈n3 p,(k.choose (r+1):ℤ)^2)*h1-
     (2* (r:ℤ)+1)* ((2*r).choose r:ℤ)*h2
 have af:∀r,m≤r → r<p → (p:ℤ)∣ (2*r+1)* ((2*r).choose r:ℤ):=by
   intro r cy cF
   have b2: (2*r+1).factorial=((2*r+1)* (2*r).choose r)* (r.factorial*r.factorial):=by
     rw [nY]
     have :=Nat.choose_mul_factorial_mul_factorial (show r≤2*r by omega)
     rw [show 2*r-r=r by omega] at this
     rw [← this];ring
   have h1:p∣ (2*r+1).factorial:=(hp.dvd_factorial).mpr (by omega)
   rw [b2] at h1
   rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
   · exact_mod_cast h
   · exfalso
     rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'<;>
     · have :=(hp.dvd_factorial).mp h';omega
 have a1:∀r,r+1<p →∀n:ℕ,IsCoprime ((p:ℤ)^n) ((r:ℤ)+1):=by
   intro r hr n
   have h1:Nat.Coprime p (r+1):=Nat.coprime_of_lt_prime (by omega) hr hp
   have h2:Nat.Coprime (p^n) (r+1):=Nat.Coprime.pow_left n h1
   have h3:=Nat.isCoprime_iff_coprime.mpr h2
   exact_mod_cast h3
 have al:∀r,r+1≤2*m →
     ((p:ℤ)^2∣E (r+1)-E r)∧ (m≤r → (p:ℤ)^3∣E (r+1)-E r):=by
   intro r hr
   have hK: (p:ℤ)∣ (p.choose (r+1):ℤ):=by
     exact_mod_cast hp.dvd_choose_self (by omega) (by omega)
   have a3: (p:ℤ)^2∣ (p.choose (r+1):ℤ)^2:=pow_dvd_pow_of_dvd hK 2
   constructor
   · apply (a1 r (by omega) 2).dvd_of_dvd_mul_left
     rw [a0]
     exact Dvd.dvd.mul_right (Dvd.dvd.mul_left a3 _) _
   · intro c0
     apply (a1 r (by omega) 3).dvd_of_dvd_mul_left
     rw [a0]
     have h3:=mul_dvd_mul (af r c0 (by omega)) a3
     rw [show (p:ℤ)* (p:ℤ)^2=(p:ℤ)^3 by ring] at h3
     exact Dvd.dvd.mul_right h3 _
 have ai: (p:ℤ)^3∣E (2*m)-p:=by
   have b1:∑k∈n3 p,(k.choose (2*m):ℤ)^2=1:=by
     rw [hm,n6,dL (2*m) (2*m) le_rfl,Nat.choose_self]<;>simp
   have a2: ((2*m+1:ℕ):ℤ)* ((2* (2*m+1)).choose (2*m+1):ℤ)=
       2* (2* ((2*m:ℕ):ℤ)+1)* ((2* (2*m)).choose (2*m):ℤ):=by
     have :=nk (2*m)
     rw [na,na] at this
     exact_mod_cast this
   obtain ⟨t,ht⟩:=lA p hp
   rw [hm] at ht
   push_cast at ht
   rw [hE,b1,mul_one]
   have h2:2* ((2* ((2*m:ℕ):ℤ)+1)* ((2* (2*m)).choose (2*m):ℤ)-p)=
       (p:ℤ)^3*t:=by
     rw [c1]
     push_cast at a2⊢
     linear_combination-a2+ (2* (m:ℤ)+1)*ht
   have b3:IsCoprime ((p:ℤ)^3) 2:=by
     have h1:Nat.Coprime p 2:=(Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
     have h3:=Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_left 3 h1)
     exact_mod_cast h3
   exact b3.dvd_of_dvd_mul_left ⟨t,h2⟩
 have main:∀d,d≤2*m →
     ((p:ℤ)^2∣E (2*m-d)-p)∧ (m≤2*m-d → (p:ℤ)^3∣E (2*m-d)-p):=by
   intro d
   induction d with
   | zero=>
     intro _
     have hb:=ai
     simp only [Nat.sub_zero]
     exact ⟨Dvd.dvd.trans (pow_dvd_pow _ (by norm_num)) hb,fun _=>hb⟩
   | succ d ih=>
     intro hd
     obtain ⟨c3,ch⟩:=ih (by omega)
     have hs:=al (2*m- (d+1)) (by omega)
     rw [show 2*m- (d+1)+1=2*m-d by omega] at hs
     have e:E (2*m- (d+1))-p=(E (2*m-d)-p)- (E (2*m-d)-E (2*m- (d+1))):=by
       ring
     rw [e]
     refine ⟨dvd_sub c3 hs.1,fun bz=>dvd_sub (ch (by omega)) (hs.2 bz)⟩
 have :=main (2*m-r) (by omega)
 rw [show 2*m- (2*m-r)=r by omega] at this
 exact this
lemma c8 (p:ℕ) [Fact p.Prime]:
   0< (p:ℝ)⁻¹∧ (p:ℝ)⁻¹<1∧ (p:ℝ)⁻¹*p=1:=by
 have hp: (1:ℝ)<p:=by exact_mod_cast (Fact.out:p.Prime).one_lt
 have a0: (0:ℝ)<p:=by linarith
 exact ⟨inv_pos.mpr a0,inv_lt_one_of_one_lt₀ hp,inv_mul_cancel₀ a0.ne'⟩
lemma ak (p:ℕ) [Fact p.Prime] (n c:ℕ) (h1:c*p<n) (h2:n<c*p+p):
   ‖(n:ℚ_[p])‖ =1:=by
 rw [Padic.norm_natCast_eq_one_iff,Nat.Prime.coprime_iff_not_dvd (Fact.out:p.Prime)]
 rintro ⟨k,rfl⟩
 have h3:c<k:=Nat.lt_of_mul_lt_mul_right (a:=p) (by rw [mul_comm k p];exact h1)
 have h4:k<c+1:=
   Nat.lt_of_mul_lt_mul_right (a:=p) (by rw [add_mul,one_mul,mul_comm k p];exact h2)
 omega
lemma eI (p:ℕ) [Fact p.Prime] (a0:7≤p): ‖((3*p:ℕ):ℚ_[p])‖ =(p:ℝ)⁻¹:=by
 rw [oa,norm_mul,Padic.norm_p,ak p 3 0 (by omega) (by omega),one_mul]
lemma gw (p:ℕ) [Fact p.Prime] (z:ℤ) (n:ℕ) (h: (p:ℤ)^n∣z):
   ‖(z:ℚ_[p])‖ ≤ (p:ℝ)⁻¹^n:=by
 have h1:=(Padic.norm_int_le_pow_iff_dvd z n).mpr h
 rwa [zpow_neg,zpow_natCast,← inv_pow] at h1
lemma cU (p:ℕ) [Fact p.Prime] {x y B:ℝ} (h:x* (p:ℝ)⁻¹=y)
   (hy:y≤B* (p:ℝ)⁻¹):x≤B:=by
 obtain ⟨a0,-,-⟩:=c8 p
 exact le_of_mul_le_mul_right (by rw [h];exact hy) a0
lemma gQ (p:ℕ) [Fact p.Prime] (a3:7≤p) (m:ℕ) (hm:p=2*m+1) (U:ℕ→ℚ_[p])
   (a2:U 0=1)
   (hU:∀j:ℕ,U (j+1)* (((j:ℚ_[p])+1)* (4*j+3)* (4*j+5))=
     U j* (2* (2*j+1)^3)):
   (∀j,2*j< m → ‖U j‖ ≤1)∧ (∀j,j≤ m → ‖U j‖ ≤p)∧
   (∀j,m<j → j<p → ‖U j‖ ≤ (if 4*j+3≤3*p then (p:ℝ)⁻¹^2 else (p:ℝ)⁻¹)):=by
 obtain ⟨b2,b3,a1⟩:=c8 p
 have af:∀j:ℕ,U (j+1)* (((j+1:ℕ):ℚ_[p])* ((4*j+3:ℕ):ℚ_[p])*
     ((4*j+5:ℕ):ℚ_[p]))=U j* (((2:ℕ):ℚ_[p])* ((2*j+1:ℕ):ℚ_[p])^3):=by
   intro j
   push_cast
   linear_combination hU j
 have hn:∀j:ℕ, ‖U (j+1)‖ * (‖((j+1:ℕ):ℚ_[p])‖ * ‖((4*j+3:ℕ):ℚ_[p])‖ *
     ‖((4*j+5:ℕ):ℚ_[p])‖)= ‖U j‖ * (‖((2:ℕ):ℚ_[p])‖ * ‖((2*j+1:ℕ):ℚ_[p])‖ ^3):=by
   intro j
   have h:=congrArg norm (af j)
   simp only [norm_mul,norm_pow] at h
   exact h
 have h2: ‖((2:ℕ):ℚ_[p])‖ =1:=ak p 2 0 (by omega) (by omega)
 have U1:∀j,2*j< m → ‖U j‖ ≤1:=by
   intro j
   induction j with
   | zero=>intro _;simp [a2]
   | succ j ih=>
     intro hj
     have h:=hn j
     rw [ak p (j+1) 0 (by omega) (by omega),ak p (4*j+3) 0 (by omega) (by omega),
       ak p (4*j+5) 0 (by omega) (by omega),h2,
       ak p (2*j+1) 0 (by omega) (by omega)] at h
     simp only [one_mul,mul_one,one_pow] at h
     rw [h]
     exact ih (by omega)
 have U2:∀j,j≤ m → ‖U j‖ ≤p:=by
   intro j
   induction j with
   | zero=>intro _;rw [a2,norm_one];exact_mod_cast (Fact.out:p.Prime).one_lt.le
   | succ j ih=>
     intro hj
     by_cases hA:2* (j+1)< m
     · exact le_trans (U1 _ hA) (by exact_mod_cast (Fact.out:p.Prime).one_lt.le)
     have h:=hn j
     by_cases hB:2*j< m
     · have hy:=U1 j hB
       rw [ak p (j+1) 0 (by omega) (by omega),h2,
         ak p (2*j+1) 0 (by omega) (by omega)] at h
       rcases (show m=2*j+1∨m=2*j+2 by omega) with ai | ai
       · rw [show 4*j+3=p by omega,Padic.norm_p,
           ak p (4*j+5) 1 (by omega) (by omega)] at h
         simp only [one_mul,mul_one,one_pow] at h
         apply cU p h
         rw [mul_comm,a1];exact hy
       · rw [show 4*j+5=p by omega,Padic.norm_p,
           ak p (4*j+3) 0 (by omega) (by omega)] at h
         simp only [one_mul,mul_one,one_pow] at h
         apply cU p h
         rw [mul_comm,a1];exact hy
     · rw [ak p (j+1) 0 (by omega) (by omega),ak p (4*j+3) 1 (by omega) (by omega),
         ak p (4*j+5) 1 (by omega) (by omega),h2,
         ak p (2*j+1) 0 (by omega) (by omega)] at h
       simp only [one_mul,mul_one,one_pow] at h
       rw [h]
       exact ih (by omega)
 refine ⟨U1,U2, ?_⟩
 have U3:∀d,m+1+d<p →
     ‖U (m+1+d)‖ ≤ (if 4* (m+1+d)+3≤3*p then (p:ℝ)⁻¹^2 else (p:ℝ)⁻¹):=by
   intro d
   induction d with
   | zero=>
     intro _
     have h:=hn m
     rw [ak p (m+1) 0 (by omega) (by omega),ak p (4*m+3) 2 (by omega) (by omega),
       ak p (4*m+5) 2 (by omega) (by omega),h2,show 2*m+1=p by omega,
       Padic.norm_p] at h
     simp only [one_mul,mul_one,one_pow] at h
     rw [show m+1+0=m+1 by omega,h,if_pos (show 4* (m+1)+3≤3*p by omega)]
     calc ‖U m‖ * (p:ℝ)⁻¹^3≤p* (p:ℝ)⁻¹^3:=by
           gcongr
           exact U2 m le_rfl
       _=(p:ℝ)⁻¹^2:=by
           rw [show (p:ℝ)* (p:ℝ)⁻¹^3=((p:ℝ)⁻¹*p)* (p:ℝ)⁻¹^2 by ring,a1,one_mul]
   | succ d ih=>
     intro hd
     have a0:=ih (by omega)
     have h:=hn (m+1+d)
     rw [show m+1+ (d+1)=m+1+d+1 by omega] at hd⊢
     generalize hj:m+1+d=j at h a0 hd⊢
     rw [ak p (j+1) 0 (by omega) (by omega),h2,
       ak p (2*j+1) 1 (by omega) (by omega)] at h
     by_cases hA:4* (j+1)+3≤3*p
     · rw [if_pos (show 4*j+3≤3*p by omega)] at a0
       rw [ak p (4*j+3) 2 (by omega) (by omega),
         ak p (4*j+5) 2 (by omega) (by omega)] at h
       simp only [one_mul,mul_one,one_pow] at h
       rw [h,if_pos hA]
       exact a0
     · rw [if_neg hA]
       by_cases hB:4*j+3≤3*p
       · rw [if_pos hB] at a0
         rcases (show 4*j+3=3*p∨4*j+5=3*p by omega) with hC | hC
         · rw [hC,eI p a3,ak p (4*j+5) 3 (by omega) (by omega)] at h
           simp only [one_mul,mul_one,one_pow] at h
           apply cU p h
           rw [← pow_two];exact a0
         · rw [hC,eI p a3,ak p (4*j+3) 2 (by omega) (by omega)] at h
           simp only [one_mul,mul_one,one_pow] at h
           apply cU p h
           rw [← pow_two];exact a0
       · rw [if_neg hB] at a0
         rw [ak p (4*j+3) 3 (by omega) (by omega),
           ak p (4*j+5) 3 (by omega) (by omega)] at h
         simp only [one_mul,mul_one,one_pow] at h
         rw [h]
         exact a0
 intro j al b1
 have :=U3 (j- (m+1)) (by omega)
 rwa [show m+1+ (j- (m+1))=j by omega] at this
theorem lO (p:ℕ) [Fact p.Prime] (af:7≤p) (m:ℕ) (hm:p=2*m+1) (U:ℕ→ℚ_[p])
   (a1:U 0=1)
   (hU:∀j:ℕ,U (j+1)* (((j:ℚ_[p])+1)* (4*j+3)* (4*j+5))=U j* (2* (2*j+1)^3)):
   (∀j,m<j → j<p → ‖(p:ℚ_[p])*U j‖ ≤ (p:ℝ)⁻¹^2)∧ (∀j,2*j< m → ‖(p:ℚ_[p])*U j‖ ≤ (p:ℝ)⁻¹):=by
 obtain ⟨a0,ai,al⟩:=c8 p
 obtain ⟨U1,-,U3⟩:=gQ p af m hm U a1 hU
 constructor
 · intro j a2 a3
   have h:=U3 j a2 a3
   have h': ‖U j‖ ≤ (p:ℝ)⁻¹:=by
     split_ifs at h with hc
     · exact le_trans h (by rw [pow_two];exact mul_le_of_le_one_left a0.le ai.le)
     · exact h
   rw [norm_mul,Padic.norm_p,pow_two]
   exact mul_le_mul_of_nonneg_left h' a0.le
 · intro j hj
   rw [norm_mul,Padic.norm_p]
   calc (p:ℝ)⁻¹* ‖U j‖ ≤ (p:ℝ)⁻¹*1:=mul_le_mul_of_nonneg_left (U1 j hj) a0.le
     _=(p:ℝ)⁻¹:=mul_one _
theorem dX (p:ℕ) [Fact p.Prime] (b3:7≤p) (m:ℕ) (hm:p=2*m+1) (c i0:ℕ) (hc:c=3∨c=5)
   (b2:p=4*i0+c) (P:ℕ→ℚ_[p]) (h0:P 0=1)
   (hP:∀k:ℕ,P (k+1)* (((k:ℚ_[p])+1)* (4* (k:ℚ_[p])+ (c:ℚ_[p])))=P k* (2*k+1)^2):
   (∀k≤ i0, ‖(p:ℚ_[p])*P k‖ ≤ (p:ℝ)⁻¹)∧
   (∀k,i0<k → k≤ m → ‖(p:ℚ_[p])*P k‖ =1)∧
   (∀k,m<k → k<p → ‖(p:ℚ_[p])*P k‖ ≤ (p:ℝ)⁻¹^2):=by
 obtain ⟨b1,bz,a3⟩:=c8 p
 have al:∀k:ℕ,P (k+1)* (((k+1:ℕ):ℚ_[p])* ((4*k+c:ℕ):ℚ_[p]))=
     P k* ((2*k+1:ℕ):ℚ_[p])^2:=by
   intro k
   push_cast
   linear_combination hP k
 have hn:∀k:ℕ, ‖P (k+1)‖ * (‖((k+1:ℕ):ℚ_[p])‖ * ‖((4*k+c:ℕ):ℚ_[p])‖)=
     ‖P k‖ * ‖((2*k+1:ℕ):ℚ_[p])‖ ^2:=by
   intro k
   have h:=congrArg norm (al k)
   simp only [norm_mul,norm_pow] at h
   exact h
 have F1:∀k≤ i0, ‖P k‖ =1:=by
   intro k
   induction k with
   | zero=>intro _;rw [h0,norm_one]
   | succ k ih=>
     intro hk
     have h:=hn k
     rw [ak p (k+1) 0 (by omega) (by omega),ak p (4*k+c) 0 (by omega) (by omega),
       ak p (2*k+1) 0 (by omega) (by omega),ih (by omega)] at h
     simpa using h
 have ai:i0< m:=by omega
 have F2:∀d,i0+1+d≤ m → ‖P (i0+1+d)‖ =p:=by
   intro d
   induction d with
   | zero=>
     intro _
     have h:=hn i0
     rw [ak p (i0+1) 0 (by omega) (by omega),show 4*i0+c=p by omega,Padic.norm_p,
       ak p (2*i0+1) 0 (by omega) (by omega),F1 i0 le_rfl] at h
     simp only [one_mul,mul_one,one_pow] at h
     rw [show i0+1+0=i0+1 by omega]
     calc ‖P (i0+1)‖ = ‖P (i0+1)‖ * ((p:ℝ)⁻¹*p):=by rw [a3,mul_one]
       _=(‖P (i0+1)‖ * (p:ℝ)⁻¹)*p:=by ring
       _=p:=by rw [h,one_mul]
   | succ d ih=>
     intro hd
     have a0:=ih (by omega)
     have h:=hn (i0+1+d)
     rw [show i0+1+ (d+1)=i0+1+d+1 by omega] at hd⊢
     generalize hk:i0+1+d=k at h a0 hd⊢
     rw [ak p (k+1) 0 (by omega) (by omega),ak p (4*k+c) 1 (by omega) (by omega),
       ak p (2*k+1) 0 (by omega) (by omega),a0] at h
     simpa using h
 have af:∀k,i0<k → k≤ m → ‖P k‖ =p:=by
   intro k a1 a2
   have :=F2 (k- (i0+1)) (by omega)
   rwa [show i0+1+ (k- (i0+1))=k by omega] at this
 have F3:∀d,m+1+d<p → ‖P (m+1+d)‖ ≤ (p:ℝ)⁻¹:=by
   intro d
   induction d with
   | zero=>
     intro _
     have h:=hn m
     rw [ak p (m+1) 0 (by omega) (by omega),ak p (4*m+c) 2 (by omega) (by omega),
       show 2*m+1=p by omega,Padic.norm_p,af m ai le_rfl] at h
     simp only [one_mul,mul_one,one_pow] at h
     rw [show m+1+0=m+1 by omega,h]
     exact le_of_eq (by
       rw [show (p:ℝ)* (p:ℝ)⁻¹^2=((p:ℝ)⁻¹*p)* (p:ℝ)⁻¹ by ring,a3,one_mul])
   | succ d ih=>
     intro hd
     have a0:=ih (by omega)
     have h:=hn (m+1+d)
     rw [show m+1+ (d+1)=m+1+d+1 by omega] at hd⊢
     generalize hk:m+1+d=k at h a0 hd⊢
     rw [ak p (k+1) 0 (by omega) (by omega),
       ak p (2*k+1) 1 (by omega) (by omega)] at h
     rcases lt_or_gt_of_ne (show 4*k+c≠3*p by omega) with h3 | h3
     · rw [ak p (4*k+c) 2 (by omega) (by omega)] at h
       simp only [one_mul,mul_one,one_pow] at h
       rw [h];exact a0
     · rw [ak p (4*k+c) 3 (by omega) (by omega)] at h
       simp only [one_mul,mul_one,one_pow] at h
       rw [h];exact a0
 refine ⟨?_, ?_, ?_⟩
 · intro k hk
   rw [norm_mul,Padic.norm_p,F1 k hk,mul_one]
 · intro k a1 a2
   rw [norm_mul,Padic.norm_p,af k a1 a2,a3]
 · intro k a1 a2
   have :=F3 (k- (m+1)) (by omega)
   rw [show m+1+ (k- (m+1))=k by omega] at this
   rw [norm_mul,Padic.norm_p,pow_two]
   exact mul_le_mul_of_nonneg_left this b1.le
theorem dY (p:ℕ) [Fact p.Prime] (b1:7≤p) (m:ℕ) (hm:p=2*m+1) (c i0:ℕ) (hc:c=3∨c=5)
   (b2:3*p=4*i0+c) (P:ℕ→ℚ_[p]) (h0:P 0=1)
   (hP:∀k:ℕ,P (k+1)* (((k:ℚ_[p])+1)* (4* (k:ℚ_[p])+ (c:ℚ_[p])))=P k* (2*k+1)^2):
   (∀l≤ m, ‖P l‖ ≤1)∧ (∀l,m<l → l<p → ‖P l‖ ≤ (p:ℝ)⁻¹)∧
   (∀l,m<l → l≤ i0 → ‖P l‖ ≤ (p:ℝ)⁻¹^2):=by
 obtain ⟨a3,af,b3⟩:=c8 p
 have ai:∀k:ℕ,P (k+1)* (((k+1:ℕ):ℚ_[p])* ((4*k+c:ℕ):ℚ_[p]))=
     P k* ((2*k+1:ℕ):ℚ_[p])^2:=by
   intro k
   push_cast
   linear_combination hP k
 have hn:∀k:ℕ, ‖P (k+1)‖ * (‖((k+1:ℕ):ℚ_[p])‖ * ‖((4*k+c:ℕ):ℚ_[p])‖)=
     ‖P k‖ * ‖((2*k+1:ℕ):ℚ_[p])‖ ^2:=by
   intro k
   have h:=congrArg norm (ai k)
   simp only [norm_mul,norm_pow] at h
   exact h
 have a1:∀k:ℕ, ‖((2*k+1:ℕ):ℚ_[p])‖ ^2≤1:=by
   intro k
   have h1: ‖((2*k+1:ℕ):ℚ_[p])‖ ≤1:=by
     have :=Padic.norm_int_le_one (p:=p) ((2*k+1:ℕ):ℤ)
     rwa [Int.cast_natCast] at this
   exact pow_le_one₀ (norm_nonneg _) h1
 have I1:∀l≤ m, ‖P l‖ ≤1:=by
   intro l
   induction l with
   | zero=>intro _;simp [h0]
   | succ l ih=>
     intro hl
     have h:=hn l
     rw [ak p (l+1) 0 (by omega) (by omega)] at h
     rcases lt_or_gt_of_ne (show 4*l+c≠p by omega) with h3 | h3
     · rw [ak p (4*l+c) 0 (by omega) (by omega)] at h
       simp only [one_mul,mul_one] at h
       rw [h]
       exact mul_le_one₀ (ih (by omega)) (by positivity) (a1 l)
     · rw [ak p (4*l+c) 1 (by omega) (by omega)] at h
       simp only [one_mul,mul_one] at h
       rw [h]
       exact mul_le_one₀ (ih (by omega)) (by positivity) (a1 l)
 have I2:∀d,m+1+d<p →
     ‖P (m+1+d)‖ ≤ (if m+1+d≤ i0 then (p:ℝ)⁻¹^2 else (p:ℝ)⁻¹):=by
   intro d
   induction d with
   | zero=>
     intro _
     have h:=hn m
     rw [ak p (m+1) 0 (by omega) (by omega),ak p (4*m+c) 2 (by omega) (by omega),
       show 2*m+1=p by omega,Padic.norm_p] at h
     simp only [one_mul,mul_one] at h
     rw [show m+1+0=m+1 by omega,h]
     have h4: ‖P m‖ * (p:ℝ)⁻¹^2≤ (p:ℝ)⁻¹^2:=
       mul_le_of_le_one_left (by positivity) (I1 m le_rfl)
     split_ifs
     · exact h4
     · exact le_trans h4 (by rw [pow_two];exact mul_le_of_le_one_left a3.le af.le)
   | succ d ih=>
     intro hd
     have a0:=ih (by omega)
     have h:=hn (m+1+d)
     rw [show m+1+ (d+1)=m+1+d+1 by omega] at hd⊢
     generalize hk:m+1+d=k at h a0 hd⊢
     rw [ak p (k+1) 0 (by omega) (by omega),
       ak p (2*k+1) 1 (by omega) (by omega)] at h
     by_cases hA:k+1≤ i0
     · rw [if_pos (show k≤ i0 by omega)] at a0
       rw [ak p (4*k+c) 2 (by omega) (by omega)] at h
       simp only [one_mul,mul_one,one_pow] at h
       rw [h,if_pos hA];exact a0
     · rw [if_neg hA]
       by_cases hB:k=i0
       · rw [if_pos (show k≤ i0 by omega)] at a0
         rw [show 4*k+c=3*p by omega,eI p b1] at h
         simp only [one_mul,mul_one,one_pow] at h
         apply cU p h
         rw [← pow_two];exact a0
       · rw [if_neg (show ¬k≤ i0 by omega)] at a0
         rw [ak p (4*k+c) 3 (by omega) (by omega)] at h
         simp only [one_mul,mul_one,one_pow] at h
         rw [h];exact a0
 refine ⟨I1, ?_, ?_⟩
 · intro l al a2
   have h:=I2 (l- (m+1)) (by omega)
   rw [show m+1+ (l- (m+1))=l by omega] at h
   split_ifs at h with hc
   · exact le_trans h (by rw [pow_two];exact mul_le_of_le_one_left a3.le af.le)
   · exact h
 · intro l al a2
   have h:=I2 (l- (m+1)) (by omega)
   rw [show m+1+ (l- (m+1))=l by omega,if_pos a2] at h
   exact h
lemma gV (p:ℕ) [Fact p.Prime] (m:ℕ) (hm:p=2*m+1) (i0 i1:ℕ)
   (hsum:i0+i1+1=2*m) (X Y:ℕ→ℚ_[p])
   (a0:∀k≤ i0, ‖(p:ℚ_[p])*X k‖ ≤ (p:ℝ)⁻¹)
   (a1:∀k,i0<k → k≤ m → ‖(p:ℚ_[p])*X k‖ =1)
   (a2:∀k,m<k → k<p → ‖(p:ℚ_[p])*X k‖ ≤ (p:ℝ)⁻¹^2)
   (a3:∀l≤ m, ‖Y l‖ ≤1) (af:∀l,m<l → l<p → ‖Y l‖ ≤ (p:ℝ)⁻¹)
   (ai:∀l,m<l → l≤ i1 → ‖Y l‖ ≤ (p:ℝ)⁻¹^2):
   ∀k l:ℕ,k+l≤2*m → (m<k∨m<l)→ ‖(p:ℚ_[p])*X k*Y l‖ ≤ (p:ℝ)⁻¹^2:=by
 obtain ⟨b1,b3,bz⟩:=c8 p
 intro k l b2 al
 rw [norm_mul]
 rcases al with hk | hl
 · calc ‖(p:ℚ_[p])*X k‖ * ‖Y l‖ ≤ (p:ℝ)⁻¹^2*1:=
         mul_le_mul (a2 k hk (by omega)) (a3 l (by omega)) (norm_nonneg _) (by positivity)
     _=(p:ℝ)⁻¹^2:=mul_one _
 · by_cases hk:k≤ i0
   · calc ‖(p:ℚ_[p])*X k‖ * ‖Y l‖ ≤ (p:ℝ)⁻¹* (p:ℝ)⁻¹:=
           mul_le_mul (a0 k hk) (af l hl (by omega)) (norm_nonneg _) b1.le
       _=(p:ℝ)⁻¹^2:=(pow_two _).symm
   · rw [a1 k (by omega) (by omega),one_mul]
     exact ai l hl (by omega)
theorem lz (p:ℕ) [Fact p.Prime] (a0:7≤p) (m:ℕ) (hm:p=2*m+1) (A B:ℕ→ℚ_[p])
   (a2:A 0=1) (hA:∀k:ℕ,A (k+1)* (((k:ℚ_[p])+1)* (4*k+5))=A k* (2*k+1)^2)
   (af:B 0=1) (hB:∀k:ℕ,B (k+1)* (((k:ℚ_[p])+1)* (4*k+3))=B k* (2*k+1)^2):
   ∀k l:ℕ,k+l≤2*m → (m<k∨m<l)→ ‖(p:ℚ_[p])*A k*B l‖ ≤ (p:ℝ)⁻¹^2:=by
 have a1:∀k:ℕ,A (k+1)* (((k:ℚ_[p])+1)* (4* (k:ℚ_[p])+ ((5:ℕ):ℚ_[p])))=
     A k* (2*k+1)^2:=by
   intro k
   push_cast
   linear_combination hA k
 have a3:∀k:ℕ,B (k+1)* (((k:ℚ_[p])+1)* (4* (k:ℚ_[p])+ ((3:ℕ):ℚ_[p])))=
     B k* (2*k+1)^2:=by
   intro k
   push_cast
   linear_combination hB k
 rcases Nat.even_or_odd m with ⟨t,ht⟩ | ⟨t,ht⟩
 · obtain ⟨F1,F2,F3⟩:=dX p a0 m hm 5 (t-1) (Or.inr rfl) (by omega) A a2 a1
   obtain ⟨I1,I2,I3⟩:=dY p a0 m hm 3 (3*t) (Or.inl rfl) (by omega) B af a3
   exact gV p m hm (t-1) (3*t) (by omega) A B F1 F2 F3 I1 I2 I3
 · obtain ⟨F1,F2,F3⟩:=dX p a0 m hm 3 t (Or.inl rfl) (by omega) B af a3
   obtain ⟨I1,I2,I3⟩:=dY p a0 m hm 5 (3*t+1) (Or.inr rfl) (by omega) A a2 a1
   intro k l al ai
   have :=gV p m hm t (3*t+1) (by omega) B A F1 F2 F3 I1 I2 I3 l k (by omega) ai.symm
   rwa [mul_assoc,mul_comm (B l),← mul_assoc] at this
theorem kw (p:ℕ) [Fact p.Prime] (al:7≤p) (m:ℕ) (hm:p=2*m+1) (U:ℕ→ℚ_[p])
   (a1:U 0=1)
   (hU:∀j:ℕ,U (j+1)* (((j:ℚ_[p])+1)* (4*j+3)* (4*j+5))=U j* (2* (2*j+1)^3)):
   ‖((S p:ℤ):ℚ_[p])-∑j∈n3 (m+1),(p:ℚ_[p])*U j* (-324)^j‖ ≤ (p:ℝ)⁻¹^2:=by
 have b1:p.Prime:=Fact.out
 obtain ⟨b3,bz,b2⟩:=c8 p
 obtain ⟨U1,U2,-⟩:=gQ p al m hm U a1 hU
 obtain ⟨col,a0⟩:∃col:ℕ→ℤ,∀r,col r=∑k∈n3 p,(k.choose r:ℤ)^2:=
   ⟨_,fun _=>rfl⟩
 have hS:S p=∑j∈n3 (m+1),
     (-324:ℤ)^j* (n2 j:ℤ)^2*col (2*j):=by
   have h1:S p=∑j∈n3 p,
       (-324:ℤ)^j* (n2 j:ℤ)^2*col (2*j):=by
     unfold S
     rw [n8 rfl (fun k hk=>eQ p k (Finset.mem_range.mp hk)),Finset.sum_comm]
     apply n8 rfl
     intro j _
     rw [a0,np]
   rw [h1,← Finset.sum_range_add_sum_Ico _ (show m+1≤p by omega)]
   have hz:∑j∈Finset.Ico (m+1) p,
       (-324:ℤ)^j* (n2 j:ℤ)^2*col (2*j)=0:=by
     apply Finset.sum_eq_zero
     intro j hj
     rw [Finset.mem_Ico] at hj
     rw [a0,dL p (2*j) (by omega),mul_zero]
   rw [hz,add_zero]
 have hD:∀j:ℕ,U j* (((2* (2*j)+1)*n2 (2*j):ℕ):ℚ_[p])=
     ((n2 j:ℕ):ℚ_[p])^2:=by
   intro j
   induction j with
   | zero=>simp [a1]
   | succ j ih=>
     have a3: ((j:ℚ_[p])+1)* (n2 (j+1):ℚ_[p])=
         2* (2*j+1)* (n2 j:ℚ_[p]):=by
       exact_mod_cast nk j
     have e1: (2* (j:ℚ_[p])+1)* (n2 (2*j+1):ℚ_[p])=
         2* (2* (2* (j:ℚ_[p]))+1)* (n2 (2*j):ℚ_[p]):=by
       exact_mod_cast nk (2*j)
     have e2: (2* ((j:ℚ_[p])+1))* (n2 (2* (j+1)):ℚ_[p])=
         2* (2* (2* (j:ℚ_[p])+1)+1)* (n2 (2*j+1):ℚ_[p]):=by
       have :=nk (2*j+1)
       rw [show 2*j+1+1=2* (j+1) by ring] at this
       exact_mod_cast this
     push_cast at ih⊢
     have hK: ((j:ℚ_[p])+1)^2* (2*j+1)* (4*j+3)* (4*j+5)≠0:=by
       have h: ((((j+1)^2* (2*j+1)* (4*j+3)* (4*j+5):ℕ)):ℚ_[p])≠0:=
         Nat.cast_ne_zero.mpr (by positivity)
       push_cast at h
       exact h
     refine mul_right_cancel₀ hK ?_
     have af: ((j:ℚ_[p])+1)* (2*j+1)* ((2* (2* ((j:ℚ_[p])+1))+1)*
         (n2 (2* (j+1)):ℚ_[p]))=
         2* (4*j+3)* (4*j+5)* ((2* (2* (j:ℚ_[p]))+1)*
         (n2 (2*j):ℚ_[p])):=by
       linear_combination ((2* (j:ℚ_[p])+1)* (4*j+5)/2)*e2+
         ((4* (j:ℚ_[p])+5)* (4*j+3))*e1
     linear_combination ((j:ℚ_[p])+1)* (2*j+1)* ((2* (2* ((j:ℚ_[p])+1))+1)*
         (n2 (2* (j+1)):ℚ_[p]))*hU j+
       U j*2* (2* (j:ℚ_[p])+1)^3*af+
       4* (2* (j:ℚ_[p])+1)^3* (4*j+3)* (4*j+5)*ih-
       (2* (j:ℚ_[p])+1)* (4*j+3)* (4*j+5)*
         (((j:ℚ_[p])+1)* (n2 (j+1):ℚ_[p])+
           2* (2*j+1)* (n2 j:ℚ_[p]))*a3
 have a2:∀j∈n3 (m+1),
     ‖(-324:ℚ_[p])^j*U j* (((2* ((2*j:ℕ):ℤ)+1)* (n2 (2*j):ℤ)*
       col (2*j)-p:ℤ):ℚ_[p])‖ ≤ (p:ℝ)⁻¹^2:=by
   intro j hj
   rw [nQ] at hj
   obtain ⟨h2,h3⟩:=lm p b1 (by omega) m hm (2*j) (by omega)
   rw [← a0 (2*j),← na] at h2 h3
   have hw: ‖(-324:ℚ_[p])^j‖ ≤1:=by
     rw [norm_pow]
     apply pow_le_one₀ (norm_nonneg _)
     have :=Padic.norm_int_le_one (p:=p) (-324)
     push_cast at this
     exact this
   rw [norm_mul,norm_mul]
   by_cases ai:2*j< m
   · calc ‖(-324:ℚ_[p])^j‖ * ‖U j‖ * ‖(((2* ((2*j:ℕ):ℤ)+1)* (n2 (2*j):ℤ)*
           col (2*j)-p:ℤ):ℚ_[p])‖ ≤1*1* (p:ℝ)⁻¹^2:=by
           gcongr
           · exact U1 j ai
           · exact gw p _ 2 h2
       _=(p:ℝ)⁻¹^2:=by ring
   · calc ‖(-324:ℚ_[p])^j‖ * ‖U j‖ * ‖(((2* ((2*j:ℕ):ℤ)+1)* (n2 (2*j):ℤ)*
           col (2*j)-p:ℤ):ℚ_[p])‖ ≤1*p* (p:ℝ)⁻¹^3:=by
           gcongr
           · exact U2 j (by omega)
           · exact gw p _ 3 (h3 (by omega))
       _=(p:ℝ)⁻¹^2:=by
           rw [show (1:ℝ)*p* (p:ℝ)⁻¹^3=((p:ℝ)⁻¹*p)* (p:ℝ)⁻¹^2 by ring,b2,one_mul]
 have heq: ((S p:ℤ):ℚ_[p])-∑j∈n3 (m+1),(p:ℚ_[p])*U j* (-324)^j=
     ∑j∈n3 (m+1),(-324:ℚ_[p])^j*U j*
       (((2* ((2*j:ℕ):ℤ)+1)* (n2 (2*j):ℤ)*col (2*j)-p:ℤ):ℚ_[p]):=by
   rw [hS]
   push_cast
   rw [← Finset.sum_sub_distrib]
   apply n8 rfl
   intro j _
   have h:=hD j
   push_cast at h
   linear_combination (-(-324:ℚ_[p])^j* (col (2*j):ℚ_[p]))*h
 rw [heq]
 exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) a2
end t3nm
section t3ch
open OMA.S_oeis_a179536 Finset
open Polynomial
lemma ib {R:Type*} [CommRing R] (j i:ℕ):
   (((1:R[X])-X)^j).coeff i=(-1)^i* (j.choose i:R):=by
 have h1: (1:R[X])-X=C (-1)* (X+C (-1)):=by
   simp only [map_neg,map_one];ring
 rw [h1,mul_pow,← C_pow,coeff_C_mul,coeff_X_add_C_pow]
 rcases le_or_gt i j with h | h
 · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
   rw [Nat.add_sub_cancel_left,pow_add]
   have hd: ((-1:R)^d)* ((-1)^d)=1:=by rw [← mul_pow];norm_num
   linear_combination ((-1:R)^i* ((i+d).choose i:R))*hd
 · rw [nw h];simp
lemma jZ {R:Type*} [CommRing R] (j n:ℕ):
   (((X:R[X])* (1-X))^j).coeff n=
     if j≤n then (-1)^ (n-j)* (j.choose (n-j):R) else 0:=by
 rw [mul_pow,coeff_X_pow_mul',ib]
lemma fy {R:Type*} [CommRing R] (f:ℕ→ R) (m n:ℕ):
   (∑k∈range (m+1),monomial k (f k)).coeff n=if n≤ m then f n else 0:=by
 simp [finsetSum_coeff,coeff_monomial]
lemma dC {p:ℕ} [Fact p.Prime] {ι:Type*} (s:Finset ι) (f:ι →ℚ_[p]) {C:ℝ}
   (hC:0≤C) (h:∀i∈s, ‖f i‖ ≤C):‖∑i∈s,f i‖ ≤C:=
 IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h
lemma j0 {p:ℕ} [Fact p.Prime] (M:Matrix (Fin 2) (Fin 2) ℚ_[p])
   (hM:M= !![0,81;1,1]) (n:ℕ) (i j:Fin 2): ‖(M^n) i j‖ ≤1:=by
 have hN:M=(!![0,81;1,1]:Matrix (Fin 2) (Fin 2) ℤ).map (nP ℚ_[p]):=by
   rw [hM];ext a b;fin_cases a<;>fin_cases b<;>simp
 rw [hN,← Matrix.map_pow]
 simp only [Matrix.map_apply,eq_intCast]
 exact Padic.norm_int_le_one _
lemma iL {p:ℕ} [Fact p.Prime] (M:Matrix (Fin 2) (Fin 2) ℚ_[p])
   (hM:∀n i j, ‖(M^n) i j‖ ≤1) (D:ℚ_[p][X]) {C:ℝ} (hC:0≤C)
   (hD:∀n, ‖D.coeff n‖ ≤C) (i j:Fin 2): ‖(aeval M D) i j‖ ≤C:=by
 rw [aeval_eq_sum_range,Matrix.sum_apply]
 refine dC _ _ hC fun n _=> ?_
 rw [Matrix.smul_apply,smul_eq_mul,norm_mul]
 calc ‖D.coeff n‖ * ‖(M^n) i j‖ ≤C*1:=mul_le_mul (hD n) (hM n i j) (norm_nonneg _) hC
   _=C:=mul_one C
lemma iy {p:ℕ} [Fact p.Prime] (c:ℚ_[p]) {C:ℝ} (hC:0≤C)
   (hc: ‖c‖ ≤C) (i j:Fin 2):
   ‖(c• (1:Matrix (Fin 2) (Fin 2) ℚ_[p])) i j‖ ≤C:=by
 rw [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
 split_ifs <;>simp [hc,hC]
lemma je {p:ℕ} [Fact p.Prime] (j n:ℕ):
   ‖(4:ℚ_[p])^j* ((-1)^ (n-j)* (j.choose (n-j):ℚ_[p]))‖ ≤1:=by
 have h: (4:ℚ_[p])^j* ((-1)^ (n-j)* (j.choose (n-j):ℚ_[p]))=
     (((4:ℤ)^j* ((-1)^ (n-j)* (j.choose (n-j):ℤ)):ℤ):ℚ_[p]):=by
   push_cast;ring
 rw [h]
 exact Padic.norm_int_le_one _
lemma jY (p:ℕ) [Fact p.Prime] (m:ℕ) (hm:p=2*m+1)
   (U A B:ℕ→ℚ_[p])
   (a3:∀j,m<j → j<p → ‖(p:ℚ_[p])*U j‖ ≤ (p:ℝ)⁻¹^2)
   (a0:∀k l:ℕ,k+l≤2*m → (m<k∨m<l)→
     ‖(p:ℚ_[p])*A k*B l‖ ≤ (p:ℝ)⁻¹^2)
   (a2:∀n:ℕ,∑j∈n3 (n+1),
     U j*4^j* ((j.choose (n-j):ℕ):ℚ_[p])* (-1)^ (n-j)=
     ∑k∈n3 (n+1),A k*B (n-k)) (n:ℕ):
   ‖((∑j∈range p,C ((p:ℚ_[p])*U j*4^j)* ((X:ℚ_[p][X])* (1-X))^j)-
     (∑k∈range (m+1),monomial k ((p:ℚ_[p])*A k))*
     (∑l∈range (m+1),monomial l (B l))).coeff n‖ ≤ (p:ℝ)⁻¹^2:=by
 have hC: (0:ℝ)≤ (p:ℝ)⁻¹^2:=by positivity
 have hA:∀k,(∑k∈range (m+1),monomial k ((p:ℚ_[p])*A k)).coeff k=
     if k≤ m then (p:ℚ_[p])*A k else 0:=fun k=>fy _ m k
 have hB:∀l,(∑l∈range (m+1),monomial l (B l)).coeff l=
     if l≤ m then B l else 0:=fun l=>fy _ m l
 rw [coeff_sub,coeff_mul]
 simp only [hA,hB]
 simp only [finsetSum_coeff,coeff_C_mul,jZ]
 rcases lt_or_ge n p with hn | hn
 ·
   have h1:∑j∈range p,(p:ℚ_[p])*U j*4^j*
       (if j≤n then (-1)^ (n-j)* (j.choose (n-j):ℚ_[p]) else 0)
       =∑x∈antidiagonal n,(p:ℚ_[p])*A x.1*B x.2:=by
     have hf: (range p).filter (fun j=>j≤n)=range (n+1):=by
       ext j;simp only [mem_filter,mem_range];omega
     simp only [mul_ite,mul_zero]
     rw [← sum_filter,hf,nh]
     have h2:=congrArg (fun t=> (p:ℚ_[p])*t) (a2 n)
     simp only [mul_sum] at h2
     rw [Nat.succ_eq_add_one]
     refine Eq.trans ?_ (h2.trans ?_)
     · refine sum_congr rfl fun j _=> ?_
       ring
     · refine sum_congr rfl fun j _=> ?_
       ring
   rw [h1,← sum_sub_distrib]
   refine dC _ _ hC fun x hx=> ?_
   rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
   by_cases h1:x.1≤ m
   · by_cases h2:x.2≤ m
     · simp [h1,h2]
     · simp only [h1,h2,if_true,if_false,mul_zero,sub_zero]
       exact a0 x.1 x.2 (by omega) (by omega)
   · simp only [h1,if_false,zero_mul,sub_zero]
     exact a0 x.1 x.2 (by omega) (by omega)
 ·
   have h0:∑x∈antidiagonal n,(if x.1≤ m then (p:ℚ_[p])*A x.1 else 0)*
       (if x.2≤ m then B x.2 else 0)=0:=by
     refine sum_eq_zero fun x hx=> ?_
     rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
     by_cases h1:x.1≤ m
     · have h2:¬x.2≤ m:=by omega
       simp [h2]
     · simp [h1]
   rw [h0,sub_zero]
   refine dC _ _ hC fun j hj=> ?_
   rw [mem_range] at hj
   by_cases a1:j≤n
   · rw [if_pos a1]
     by_cases af:m<j
     · have he: (p:ℚ_[p])*U j*4^j* ((-1)^ (n-j)* (j.choose (n-j):ℚ_[p]))=
           ((p:ℚ_[p])*U j)* ((4:ℚ_[p])^j* ((-1)^ (n-j)* (j.choose (n-j):ℚ_[p]))):=by
         ring
       rw [he,norm_mul]
       calc ‖(p:ℚ_[p])*U j‖ * ‖(4:ℚ_[p])^j* ((-1)^ (n-j)* (j.choose (n-j):ℚ_[p]))‖
           ≤ (p:ℝ)⁻¹^2*1:=
             mul_le_mul (a3 j af hj) (je j n) (norm_nonneg _) hC
         _=(p:ℝ)⁻¹^2:=mul_one _
     · rw [nw (by omega)]
       simp
   · rw [if_neg a1]
     simp
theorem kv (p:ℕ) [Fact p.Prime] (bz:7≤p) (m:ℕ) (hm:p=2*m+1)
   (U A B:ℕ→ℚ_[p])
   (a3: ‖((S p:ℤ):ℚ_[p])-∑j∈n3 (m+1),(p:ℚ_[p])*U j* (-324)^j‖ ≤ (p:ℝ)⁻¹^2)
   (a0:∀j,m<j → j<p → ‖(p:ℚ_[p])*U j‖ ≤ (p:ℝ)⁻¹^2)
   (b1:∀k l:ℕ,k+l≤2*m → (m<k∨m<l)→ ‖(p:ℚ_[p])*A k*B l‖ ≤ (p:ℝ)⁻¹^2)
   (a1:∀n:ℕ,∑j∈n3 (n+1),U j*4^j* ((j.choose (n-j):ℕ):ℚ_[p])* (-1)^ (n-j)=
     ∑k∈n3 (n+1),A k*B (n-k))
   (M:Matrix (Fin 2) (Fin 2) ℚ_[p]) (hM:M= !![0,81;1,1]):
   ∀i j:Fin 2, ‖(((S p:ℤ):ℚ_[p])• (1:Matrix (Fin 2) (Fin 2) ℚ_[p])-
     (∑k∈n3 (m+1),((p:ℚ_[p])*A k)•M^k)*
     (∑l∈n3 (m+1),B l•M^l)) i j‖ ≤ (p:ℝ)⁻¹^2:=by
 intro i j
 have hC: (0:ℝ)≤ (p:ℝ)⁻¹^2:=by positivity
 have b3:M* (1-M)=algebraMap ℚ_[p] (Matrix (Fin 2) (Fin 2) ℚ_[p]) (-81):=by
   rw [hM,oc]
   ext a b
   fin_cases a<;>fin_cases b<;>simp [nE,nG]
 have ai:aeval M (∑k∈range (m+1),monomial k ((p:ℚ_[p])*A k))=
     ∑k∈range (m+1),((p:ℚ_[p])*A k)•M^k:=by
   rw [map_sum]
   refine sum_congr rfl fun k _=> ?_
   rw [aeval_monomial,oc,smul_mul_assoc,one_mul]
 have al:aeval M (∑l∈range (m+1),monomial l (B l))=
     ∑l∈range (m+1),B l•M^l:=by
   rw [map_sum]
   refine sum_congr rfl fun l _=> ?_
   rw [aeval_monomial,oc,smul_mul_assoc,one_mul]
 have b2:aeval M (∑j∈range p,C ((p:ℚ_[p])*U j*4^j)* ((X:ℚ_[p][X])* (1-X))^j)
     =(∑j∈range p,(p:ℚ_[p])*U j* (-324)^j)• (1:Matrix (Fin 2) (Fin 2) ℚ_[p]):=by
   rw [map_sum,sum_smul]
   refine sum_congr rfl fun j _=> ?_
   have hQ:aeval M ((X:ℚ_[p][X])* (1-X))=M* (1-M):=by simp
   rw [map_mul,aeval_C,map_pow,hQ,b3,← map_pow,← map_mul,oc]
   congr 1
   rw [show (-324:ℚ_[p])=4* (-81) by norm_num,mul_pow]
   ring
 have a2: ((S p:ℤ):ℚ_[p])• (1:Matrix (Fin 2) (Fin 2) ℚ_[p])-
     (∑k∈n3 (m+1),((p:ℚ_[p])*A k)•M^k)*
     (∑l∈n3 (m+1),B l•M^l)=
     (((S p:ℤ):ℚ_[p])-∑j∈range p,(p:ℚ_[p])*U j* (-324)^j)•
       (1:Matrix (Fin 2) (Fin 2) ℚ_[p])+
     aeval M ((∑j∈range p,C ((p:ℚ_[p])*U j*4^j)* ((X:ℚ_[p][X])* (1-X))^j)-
       (∑k∈range (m+1),monomial k ((p:ℚ_[p])*A k))*
       (∑l∈range (m+1),monomial l (B l))):=by
   rw [map_sub,map_mul,b2,ai,al,sub_smul]
   abel
 rw [a2,Matrix.add_apply]
 refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ ?_)
 · refine iy _ hC ?_ i j
   rw [← sum_range_add_sum_Ico _ (show m+1≤p by omega),← sub_sub,sub_eq_add_neg]
   refine le_trans (Padic.nonarchimedean _ _) (max_le a3 ?_)
   rw [norm_neg]
   refine dC _ _ hC fun j hj=> ?_
   rw [mem_Ico] at hj
   rw [norm_mul]
   have af: ((-324:ℚ_[p]))^j=(((-324:ℤ)^j:ℤ):ℚ_[p]):=by push_cast;ring
   calc ‖(p:ℚ_[p])*U j‖ * ‖(-324:ℚ_[p])^j‖ ≤ (p:ℝ)⁻¹^2*1:=by
         refine mul_le_mul (a0 j (by omega) hj.2) ?_ (norm_nonneg _) hC
         rw [af];exact Padic.norm_int_le_one _
     _=(p:ℝ)⁻¹^2:=mul_one _
 · exact iL M (j0 M hM) _ hC
     (jY p m hm U A B a0 b1 a1) i j
end t3ch
section t3s6
open OMA.S_oeis_a179536 Finset
lemma d6 {R:Type*} [AddGroupWithOne R] (p:ℕ) [CharP R p] (n:ℕ) (h0:0<n) (hn:n<p):
   (n:R)≠0:=by
 rw [Ne,nA R p]
 intro h
 have :=o5 h0 h
 omega
lemma k0 (p:ℕ) [Fact p.Prime] (U:ℕ→ℚ_[p]) (a0:U 0=1)
   (hU:∀j:ℕ,U (j+1)* (((j:ℚ_[p])+1)* (4*j+3)* (4*j+5))=
     U j* (2* (2*j+1)^3))
   (j:ℕ):U j* (4*j+1)* (n2 (2*j):ℚ_[p])=
     (n2 j:ℚ_[p])^2:=by
 induction j with
 | zero=>simp [a0]
 | succ j ih=>
   have R1:=hU j
   have R3: ((j:ℚ_[p])+1)* (n2 (j+1):ℚ_[p])=
       2* (2*j+1)* (n2 j:ℚ_[p]):=by
     exact_mod_cast nk j
   have R4: (2* (j:ℚ_[p])+1)* (n2 (2*j+1):ℚ_[p])=
       2* (2* (2*j)+1)* (n2 (2*j):ℚ_[p]):=by
     exact_mod_cast nk (2*j)
   have R5: (2* (j:ℚ_[p])+1+1)* (n2 (2*j+1+1):ℚ_[p])=
       2* (2* (2*j+1)+1)* (n2 (2*j+1):ℚ_[p]):=by
     exact_mod_cast nk (2*j+1)
   have hM: (2* (j:ℚ_[p])+1)* (2*j+2)* (j+1)* (4*j+3)≠0:=by
     have h: (((2*j+1)* (2*j+2)* (j+1)* (4*j+3):ℕ):ℚ_[p])≠0:=by
       exact_mod_cast (by positivity : (2*j+1)* (2*j+2)* (j+1)* (4*j+3)≠0)
     push_cast at h
     exact h
   rw [show 2* (j+1)=2*j+1+1 by ring]
   push_cast
   apply mul_left_cancel₀ hM
   linear_combination
     U (j+1)* (4* (j:ℚ_[p])+5)* (2*j+1)* (j+1)* (4*j+3)*R5+
     2*U (j+1)* (4* (j:ℚ_[p])+5)* (j+1)* (4*j+3)^2*R4+
     4* (4* (j:ℚ_[p])+3)* (4*j+1)* (n2 (2*j):ℚ_[p])*R1+
     8* (4* (j:ℚ_[p])+3)* (2*j+1)^3*ih-
     2* (2* (j:ℚ_[p])+1)* (4*j+3)* ((j+1)* (n2 (j+1):ℚ_[p])+
       2* (2*j+1)* (n2 j:ℚ_[p]))*R3
lemma kN (k:ℕ):
   (((2* (k+1)).choose (k+1):ℕ):ℤ)^2* (((4* (k+1)).choose (2* (k+1)):ℕ):ℤ)*
       ((k:ℤ)+1)^3=
     8* (2*k+1)* (4*k+1)* (4*k+3)*
       ((((2*k).choose k:ℕ):ℤ)^2* (((4*k).choose (2*k):ℕ):ℤ)):=by
 have e1: (2* (k+1)).choose (k+1)=n2 (k+1):=
   (na _).symm
 have e2: (4* (k+1)).choose (2* (k+1))=n2 (2*k+1+1):=by
   rw [na]
   congr 1
   ring
 have e3: (2*k).choose k=n2 k:=(na _).symm
 have e4: (4*k).choose (2*k)=n2 (2*k):=by
   rw [na]
   congr 1
   ring
 rw [e1,e2,e3,e4]
 have R3: ((k:ℤ)+1)* (n2 (k+1):ℤ)=
     2* (2*k+1)* (n2 k:ℤ):=by
   exact_mod_cast nk k
 have R4: (2* (k:ℤ)+1)* (n2 (2*k+1):ℤ)=
     2* (2* (2*k)+1)* (n2 (2*k):ℤ):=by
   exact_mod_cast nk (2*k)
 have R5: (2* (k:ℤ)+1+1)* (n2 (2*k+1+1):ℤ)=
     2* (2* (2*k+1)+1)* (n2 (2*k+1):ℤ):=by
   exact_mod_cast nk (2*k+1)
 have a0: (2* (2* (k:ℤ)+1))≠0:=by positivity
 apply mul_left_cancel₀ a0
 linear_combination 4* (2* (k:ℤ)+1)^3* (n2 k:ℤ)^2*R5+
   8* (2* (k:ℤ)+1)^2* (4*k+3)* (n2 k:ℤ)^2*R4+
   ((k+1)* (n2 (k+1):ℤ)+2* (2*k+1)* (n2 k:ℤ))*
     2* (k+1)* (2*k+1)* (n2 (2*k+1+1):ℤ)*R3
lemma ky (p m:ℕ) [Fact p.Prime] (hm:p=2*m+1):
   (((4*m+1).choose (2*m+1):ℕ):ZMod p)=1:=by
 have h:=Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=4*m+1) (k:=2*m+1) (p:=p)
 have h1: (4*m+1)%p=2*m:=by
   rw [hm,show 4*m+1=2*m+1* (2*m+1) by ring,Nat.add_mul_mod_self_right]
   exact Nat.mod_eq_of_lt (by omega)
 have h2: (2*m+1)%p=0:=by rw [hm];exact Nat.mod_self _
 have h3: (4*m+1)/p=1:=by
   rw [hm,show 4*m+1=2*m+1* (2*m+1) by ring,Nat.add_mul_div_right _ _ (by omega),
     Nat.div_eq_of_lt (by omega)]
 have h4: (2*m+1)/p=1:=by rw [hm];exact Nat.div_self (by omega)
 rw [h1,h2,h3,h4,Nat.choose_zero_right,Nat.choose_self] at h
 rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
 simp
lemma gx (p:ℕ) [Fact p.Prime] (x:ℤ_[p]) (hx: ‖(x:ℚ_[p])‖ <1):
   oe x=0:=by
 have a0: ‖x‖ <1:=hx
 obtain ⟨c,rfl⟩:=(PadicInt.norm_lt_one_iff_dvd x).mp a0
 rw [map_mul,map_natCast,o4,zero_mul]
theorem kM (p:ℕ) [Fact p.Prime] (h4:7≤p) (gK:p≠13) (m:ℕ) (hm:p=2*m+1)
   (U:ℕ→ℚ_[p]) (b1:U 0=1)
   (hU:∀j:ℕ,U (j+1)* (((j:ℚ_[p])+1)* (4*j+3)* (4*j+5))=U j* (2* (2*j+1)^3))
   (c3: ‖((S p:ℤ):ℚ_[p])-∑j∈n3 (m+1),(p:ℚ_[p])*U j* (-324)^j‖ ≤ (p:ℝ)⁻¹^2):
   ((S p:ℤ):ZMod p)=(16* (-324))^m*∑k∈n3 (m/2+1),
     (((2*k).choose k:ℕ):ZMod p)^2* (((4*k).choose (2*k):ℕ):ZMod p)* ((256* (-324):ZMod p)⁻¹)^k:=by
 have a3:p.Prime:=Fact.out
 have e3: (1:ℝ)<p:=by exact_mod_cast a3.one_lt
 have f3: (p:ℝ)⁻¹<1:=inv_lt_one_of_one_lt₀ e3
 have c0:0≤ (p:ℝ)⁻¹:=by positivity
 have a0:∀n:ℕ,0<n → n<p → ‖(n:ℚ_[p])‖ =1:=by
   intro n h0 hn
   rw [Padic.norm_natCast_eq_one_iff]
   exact (Nat.Prime.coprime_iff_not_dvd a3).mpr (fun h=>by have :=o5 h0 h;omega)
 have ai:∀n:ℕ, ‖(n:ℚ_[p])‖ ≤1:=by
   intro n
   have :=Padic.norm_int_le_one (p:=p) (n:ℤ)
   simpa using this
 have hrec:∀j:ℕ, ‖U (j+1)‖ * ‖(((j+1)* (4*j+3)* (4*j+5):ℕ):ℚ_[p])‖ =
     ‖U j‖ * ‖((2* (2*j+1)^3:ℕ):ℚ_[p])‖ :=by
   intro j
   rw [← norm_mul,← norm_mul]
   congr 1
   push_cast
   exact hU j
 have hY:∀j:ℕ,j< m → ‖((2* (2*j+1)^3:ℕ):ℚ_[p])‖ =1:=by
   intro j hj
   rw [oa,Nat.cast_pow,norm_mul,norm_pow,a0 2 (by norm_num) (by omega),
     a0 (2*j+1) (by omega) (by omega)]
   norm_num
 have cF:∀j:ℕ,j< m → ‖U j‖ ≤ ‖U (j+1)‖ :=by
   intro j hj
   have h:=hrec j
   rw [hY j hj,mul_one] at h
   rw [← h]
   exact mul_le_of_le_one_right (norm_nonneg _) (ai _)
 have c1:∀j:ℕ,2*j< m → ‖U j‖ ≤1:=by
   intro j
   induction j with
   | zero=>intro _;simp [b1]
   | succ j ih=>
     intro hj
     have h:=hrec j
     rw [hY j (by omega),mul_one] at h
     have hX: ‖(((j+1)* (4*j+3)* (4*j+5):ℕ):ℚ_[p])‖ =1:=by
       rw [oa,oa,norm_mul,norm_mul,a0 (j+1) (by omega) (by omega),
         a0 (4*j+3) (by omega) (by omega),a0 (4*j+5) (by omega) (by omega)]
       norm_num
     rw [hX,mul_one] at h
     rw [h]
     exact ih (by omega)
 have hD: (((4*m+1).choose (2*m+1):ℕ):ZMod p)=1:=ky p m hm
 have bz: (p:ℚ_[p])=2* (m:ℚ_[p])+1:=by
   have h: ((2*m+1:ℕ):ℚ_[p])=2* (m:ℚ_[p])+1:=by push_cast;ring
   rw [← h,← hm]
 have al:U m* ((p:ℚ_[p])* ((4*m+1).choose (2*m+1):ℕ))=
     (n2 m:ℚ_[p])^2:=by
   have h:=k0 p U b1 hU m
   have hn: (4*m+1)*n2 (2*m)=
       (4*m+1).choose (2*m+1)* (2*m+1):=by
     rw [na,show 2* (2*m)=4*m by ring]
     exact Nat.add_one_mul_choose_eq (4*m) (2*m)
   have d2: (4* (m:ℚ_[p])+1)* (n2 (2*m):ℚ_[p])=
       ((4*m+1).choose (2*m+1):ℕ)* (2* (m:ℚ_[p])+1):=by
     exact_mod_cast hn
   rw [bz]
   linear_combination h-U m*d2
 have b3: ‖(((4*m+1).choose (2*m+1):ℕ):ℚ_[p])‖ =1:=by
   rw [Padic.norm_natCast_eq_one_iff,Nat.Prime.coprime_iff_not_dvd a3]
   intro hd
   rw [← nA (ZMod p) p,hD] at hd
   exact one_ne_zero hd
 have b2: ‖(p:ℚ_[p])*U m‖ ≤1:=by
   have h:=congrArg norm al
   rw [norm_mul,norm_mul,b3,mul_one,norm_pow] at h
   rw [norm_mul,mul_comm,h]
   exact pow_le_one₀ (norm_nonneg _) (ai _)
 have cy:∀d j:ℕ,j+d=m → ‖U j‖ ≤ ‖U m‖ :=by
   intro d
   induction d with
   | zero=>intro j hj;rw [show j=m by omega]
   | succ d ih=>intro j hj;exact (cF j (by omega)).trans (ih (j+1) (by omega))
 have hint:∀j:ℕ,j≤ m → ‖(p:ℚ_[p])*U j‖ ≤1:=by
   intro j hj
   refine le_trans ?_ b2
   rw [norm_mul,norm_mul]
   exact mul_le_mul_of_nonneg_left (cy (m-j) j (by omega)) (norm_nonneg _)
 have cL:∀j:ℕ,∃z:ℤ_[p],j≤ m → (z:ℚ_[p])=(p:ℚ_[p])*U j:=by
   intro j
   by_cases hj:j≤ m
   · exact ⟨⟨_,hint j hj⟩,fun _=>rfl⟩
   · exact ⟨0,fun h=>absurd h hj⟩
 choose Z hZ using cL
 have ch:∀j:ℕ,j< m → Z j* ((2* (2*j+1)^3:ℕ):ℤ_[p])=
     Z (j+1)* (((j+1)* (4*j+3)* (4*j+5):ℕ):ℤ_[p]):=by
   intro j hj
   apply PadicInt.ext
   simp only [PadicInt.coe_mul,PadicInt.coe_natCast,hZ j (by omega),hZ (j+1) (by omega)]
   push_cast
   linear_combination (-(p:ℚ_[p]))*hU j
 have eN:∀j:ℕ,2*j< m → oe (Z j)=0:=by
   intro j hj
   apply gx
   rw [hZ j (by omega),norm_mul,Padic.norm_p]
   calc (p:ℝ)⁻¹* ‖U j‖ ≤ (p:ℝ)⁻¹*1:=mul_le_mul_of_nonneg_left (c1 j hj) c0
     _<1:=by rwa [mul_one]
 have cx:Z m* (((4*m+1).choose (2*m+1):ℕ):ℤ_[p])=
     ((n2 m:ℕ):ℤ_[p])^2:=by
   apply PadicInt.ext
   simp only [PadicInt.coe_mul,PadicInt.coe_natCast,PadicInt.coe_pow,hZ m le_rfl]
   linear_combination al
 have cN: (n2 m:ZMod p)=(-4)^m:=by
   rw [d7 p m hm m le_rfl,Nat.choose_self,nV,mul_one]
 have f1:oe (Z m)=16^m:=by
   have h:=congrArg oe cx
   rw [map_mul,map_pow,map_natCast,map_natCast,hD,mul_one,cN] at h
   rw [h,← pow_mul,mul_comm m 2,pow_mul]
   norm_num
 have E2:2* (m:ZMod p)+1=0:=by
   have h: ((2*m+1:ℕ):ZMod p)=0:=by rw [← hm];exact o4 p
   exact_mod_cast h
 have h2: (2:ZMod p)≠0:=by exact_mod_cast d6 (R:=ZMod p) p 2 (by norm_num) (by omega)
 have h3: (3:ZMod p)≠0:=by exact_mod_cast d6 (R:=ZMod p) p 3 (by norm_num) (by omega)
 have f0:∀k:ℕ,k≤ m/2 → oe (Z (m-k))*256^k=
     16^m* ((((2*k).choose k:ℕ):ZMod p)^2* (((4*k).choose (2*k):ℕ):ZMod p)):=by
   intro k
   induction k with
   | zero=>intro _;simp [f1]
   | succ k ih=>
     intro hk
     have E3:=ih (by omega)
     have a1:=congrArg oe (ch (m- (k+1)) (by omega))
     rw [show m- (k+1)+1=m-k by omega] at a1
     simp only [map_mul,map_natCast] at a1
     push_cast [Nat.cast_sub (show k+1≤ m by omega),Nat.cast_sub (show k≤ m by omega)] at a1
     have E1:oe (Z (m- (k+1)))* (2* (2* ((m:ZMod p)-k-1)+1)^3)=
         oe (Z (m-k))* (((m:ZMod p)-k)* (4* ((m:ZMod p)-k-1)+3)*
           (4* ((m:ZMod p)-k-1)+5)):=by
       linear_combination a1
     have E4:=congrArg (Int.cast:ℤ→ ZMod p) (kN k)
     push_cast at E4
     have d1: ((k:ZMod p)+1)≠0:=by
       exact_mod_cast d6 (R:=ZMod p) p (k+1) (by omega) (by omega)
     have d3: (32* ((k:ZMod p)+1)^3)≠0:=by
       rw [show (32:ZMod p)=2^5 by norm_num]
       exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ d1)
     apply mul_left_cancel₀ d3
     set r0:=oe (Z (m-k))
     set r1:=oe (Z (m- (k+1)))
     set X:=(m:ZMod p)
     set K:=(k:ZMod p)
     linear_combination (-2*256* (256:ZMod p)^k)*E1+
       256* (2*K+1)* (4*K+1)* (4*K+3)*E3-32* (16:ZMod p)^m*E4+
       256* (256:ZMod p)^k* (-48*K^2*r0+48*K^2*r1+48*K*X*r0-48*K*X*r1-24*K*r0+
         72*K*r1-16*X^2*r0+16*X^2*r1+8*X*r0-32*X*r1-3*r0+28*r1)*E2
 have hS: ((S p:ℤ):ZMod p)=∑j∈range (m+1),oe (Z j)* (-324)^j:=by
   have af:oe (((S p:ℤ):ℤ_[p])-
       ∑j∈range (m+1),Z j* ((-324:ℤ):ℤ_[p])^j)=0:=by
     apply gx
     have hc: (((((S p:ℤ):ℤ_[p])-∑j∈range (m+1),Z j* ((-324:ℤ):ℤ_[p])^j:ℤ_[p])):
         ℚ_[p])=((S p:ℤ):ℚ_[p])-∑j∈range (m+1),(p:ℚ_[p])*U j* (-324)^j:=by
       rw [PadicInt.coe_sub,PadicInt.coe_intCast,PadicInt.coe_sum]
       congr 1
       refine sum_congr rfl (fun j hj=> ?_)
       rw [PadicInt.coe_mul,PadicInt.coe_pow,hZ j (by simp only [mem_range] at hj;omega),
         PadicInt.coe_intCast]
       push_cast
       ring
     rw [hc]
     refine lt_of_le_of_lt c3 ?_
     nlinarith
   rw [map_sub,sub_eq_zero,map_intCast] at af
   rw [af,map_sum]
   refine sum_congr rfl (fun j _=> ?_)
   rw [map_mul,map_pow,map_intCast]
   push_cast
   ring
 have f2: (-324:ZMod p)≠0:=by
   rw [show (-324:ZMod p)=-(2^2*3^4) by norm_num,neg_ne_zero]
   exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
 have cI: (256:ZMod p)≠0:=by
   rw [show (256:ZMod p)=2^8 by norm_num]
   exact pow_ne_zero _ h2
 rw [hS,mul_sum,← sum_range_reflect (fun j=>oe (Z j)* (-324:ZMod p)^j) (m+1)]
 simp only [show ∀j,m+1-1-j=m-j from fun j=>by omega]
 have d0:range (m/2+1)⊆range (m+1):=by
   intro x;simp only [mem_range];omega
 have key:∀ (k:ℕ) (w A r T:ZMod p),k≤ m → w≠0 → A≠0 → r*A^k=16^m*T →
     r*w^ (m-k)=(16*w)^m* (T* ((A*w)⁻¹)^k):=by
   intro k w A r T hk hw hA hr
   have e4:w^ (m-k)*w^k=w^m:=by rw [← pow_add,Nat.sub_add_cancel hk]
   have hinv: ((A*w)⁻¹)^k* (A*w)^k=1:=by
     rw [← mul_pow,inv_mul_cancel₀ (mul_ne_zero hA hw),one_pow]
   apply mul_right_cancel₀ (pow_ne_zero k (mul_ne_zero hA hw))
   linear_combination (w^ (m-k)*w^k)*hr+ (16^m*T)*e4- (16^m*w^m*T)*hinv
 rw [← sum_subset d0 ?_]
 · refine sum_congr rfl (fun k hk=> ?_)
   have a2:k≤ m/2:=by simp only [mem_range] at hk;omega
   exact key k (-324) 256 _ _ (by omega) f2 cI (f0 k a2)
 · intro k hk a2
   simp only [mem_range] at hk a2
   rw [eN (m-k) (by omega),zero_mul]
lemma jy {K:Type*} [CommRing K] (N:ℕ) (sK gK:ℕ→ K)
   (ai:∀k,N<k → k≤2*N → sK k=0) (a3:∀k,N<k → k≤2*N → gK k=0)
   (af:∀n,∑k∈range (n+1),sK k* (k.choose (n-k):K)* (-64)^ (n-k)=
     ∑k∈range (n+1),gK k*gK (n-k))
   (x:K):
   ∑k∈range (N+1),sK k* (x* (1-64*x))^k=(∑k∈range (N+1),gK k*x^k)^2:=by
 have hpow:∀k:ℕ,(x* (1-64*x))^k=
     ∑l∈range (k+1),(k.choose l:K)* (-64)^l*x^ (k+l):=by
   intro k
   rw [mul_pow,show (1-64*x)=(-64*x)+1 by ring,add_pow,mul_sum]
   refine sum_congr rfl (fun l _=> ?_)
   rw [one_pow,mul_one,pow_add,mul_pow]
   ring
 have a2:range (N+1)⊆range (2*N+1):=by intro y;simp only [mem_range];omega
 have hA:∑k∈range (2*N+1),∑l∈range (2*N+1-k),
     sK k* ((k.choose l:K)* (-64)^l*x^ (k+l))=
     ∑k∈range (N+1),sK k* (x* (1-64*x))^k:=by
   rw [← sum_subset a2 ?_]
   · refine sum_congr rfl (fun k hk=> ?_)
     have a0:k≤N:=by simp only [mem_range] at hk;omega
     rw [hpow,mul_sum]
     symm
     apply sum_subset
     · intro y;simp only [mem_range];omega
     · intro l hl a1
       simp only [mem_range] at hl a1
       rw [nw (by omega :k<l)]
       simp
   · intro k hk a0
     simp only [mem_range] at hk a0
     rw [ai k (by omega) (by omega)]
     simp
 have hB:∑k∈range (2*N+1),∑l∈range (2*N+1-k),gK k*gK l*x^ (k+l)=
     ∑k∈range (N+1),∑l∈range (N+1),gK k*gK l*x^ (k+l):=by
   rw [← sum_subset a2 ?_]
   · refine sum_congr rfl (fun k hk=> ?_)
     have a0:k≤N:=by simp only [mem_range] at hk;omega
     symm
     apply sum_subset
     · intro y;simp only [mem_range];omega
     · intro l hl a1
       simp only [mem_range] at hl a1
       rw [a3 l (by omega) (by omega)]
       ring
   · intro k hk a0
     simp only [mem_range] at hk a0
     rw [a3 k (by omega) (by omega)]
     simp
 have hF:∀n,∑k∈range (n+1),sK k* ((k.choose (n-k):K)* (-64)^ (n-k)*
     x^ (k+ (n-k)))=x^n*∑k∈range (n+1),gK k*gK (n-k):=by
   intro n
   rw [← af n,mul_sum]
   refine sum_congr rfl (fun k hk=> ?_)
   have :k+ (n-k)=n:=by simp only [mem_range] at hk;omega
   rw [this]
   ring
 have hG:∀n,∑k∈range (n+1),gK k*gK (n-k)*x^ (k+ (n-k))=
     x^n*∑k∈range (n+1),gK k*gK (n-k):=by
   intro n
   rw [mul_sum]
   refine sum_congr rfl (fun k hk=> ?_)
   have :k+ (n-k)=n:=by simp only [mem_range] at hk;omega
   rw [this]
   ring
 calc ∑k∈range (N+1),sK k* (x* (1-64*x))^k
     =∑k∈range (2*N+1),∑l∈range (2*N+1-k),
         sK k* ((k.choose l:K)* (-64)^l*x^ (k+l)):=hA.symm
   _=∑n∈range (2*N+1),∑k∈range (n+1),
         sK k* ((k.choose (n-k):K)* (-64)^ (n-k)*x^ (k+ (n-k))):=
       (sum_range_diag_flip (2*N+1)
         (fun k l=>sK k* ((k.choose l:K)* (-64)^l*x^ (k+l)))).symm
   _=∑n∈range (2*N+1),∑k∈range (n+1),gK k*gK (n-k)*x^ (k+ (n-k)):=by
       refine sum_congr rfl (fun n _=> ?_)
       rw [hF,hG]
   _=∑k∈range (2*N+1),∑l∈range (2*N+1-k),gK k*gK l*x^ (k+l):=
       sum_range_diag_flip (2*N+1) (fun k l=>gK k*gK l*x^ (k+l))
   _=∑k∈range (N+1),∑l∈range (N+1),gK k*gK l*x^ (k+l):=hB
   _=(∑k∈range (N+1),gK k*x^k)^2:=by
       rw [sq,sum_mul_sum]
       refine sum_congr rfl (fun k _=>sum_congr rfl (fun l _=> ?_))
       rw [pow_add]
       ring
theorem kx (p:ℕ) [Fact p.Prime] (d1:7≤p) (cL:p≠13) (m:ℕ) (hm:p=2*m+1)
   {K:Type*} [Field K] [Algebra (ZMod p) K] (s:K) (hs:s^2=13)
   (c1:∀n:ℕ,∑k∈n3 (n+1),((2*k).choose k:ℤ)^2* ((4*k).choose (2*k):ℤ)*
       (k.choose (n-k):ℤ)* (-64)^ (n-k)=
     ∑k∈n3 (n+1),((2*k).choose k:ℤ)* ((4*k).choose (2*k):ℤ)*
       ((2* (n-k)).choose (n-k):ℤ)* ((4* (n-k)).choose (2* (n-k)):ℤ)):
   algebraMap (ZMod p) K ((16* (-324))^m*∑k∈n3 (m/2+1),
     (((2*k).choose k:ℕ):ZMod p)^2* (((4*k).choose (2*k):ℕ):ZMod p)* ((256* (-324):ZMod p)⁻¹)^k)=
   (-324:K)^m* (∑i∈n3 (m+1),(m.choose (2*i):K)* ((2*i).choose i:K)*
     4^ (m-2*i)* (2-5*s/9)^i)^2:=by
 have cF:p.Prime:=Fact.out
 have :CharP K p:=charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
 have h2: (2:K)≠0:=by exact_mod_cast d6 (R:=K) p 2 (by norm_num) (by omega)
 have h3: (3:K)≠0:=by exact_mod_cast d6 (R:=K) p 3 (by norm_num) (by omega)
 have h9: (9:K)≠0:=by rw [show (9:K)=3^2 by norm_num];exact pow_ne_zero _ h3
 have c3: (16:K)≠0:=by rw [show (16:K)=2^4 by norm_num];exact pow_ne_zero _ h2
 have c0: (256:K)≠0:=by rw [show (256:K)=2^8 by norm_num];exact pow_ne_zero _ h2
 obtain ⟨sK,a3⟩:∃f:ℕ→ K,∀k,f k=((2*k).choose k:K)^2* ((4*k).choose (2*k):K):=
   ⟨_,fun _=>rfl⟩
 obtain ⟨gK,a1⟩:∃f:ℕ→ K,∀k,f k=((2*k).choose k:K)* ((4*k).choose (2*k):K):=
   ⟨_,fun _=>rfl⟩
 have ai:∀k,m/2<k → k≤2* (m/2)→ ((4*k).choose (2*k):K)=0:=by
   intro k cN d0
   have hd:p∣ (4*k).choose (2*k):=by
     have :=cF.dvd_choose_add (a:=2*k) (b:=2*k) (by omega) (by omega) (by omega)
     rwa [show 2*k+2*k=4*k by ring] at this
   exact (nA K p _).mpr hd
 have bz:∀n,∑k∈range (n+1),sK k* (k.choose (n-k):K)* (-64)^ (n-k)=
     ∑k∈range (n+1),gK k*gK (n-k):=by
   intro n
   have h:=congrArg (Int.cast:ℤ→ K) (c1 n)
   push_cast at h
   refine Eq.trans ?_ (h.trans ?_)
   · refine sum_congr rfl (fun k _=> ?_)
     rw [a3]
   · refine sum_congr rfl (fun k _=> ?_)
     rw [a1,a1]
     ring
 obtain ⟨a0,al⟩:∃a0:K,a0=2-5*s/9:=⟨_,rfl⟩
 obtain ⟨x0,b1⟩:∃x0:K,x0=a0/256:=⟨_,rfl⟩
 have ch:9*a0=18-5*s:=by
   rw [al]
   linear_combination (-5:K)*mul_div_cancel₀ s h9
 have b3:256*x0=a0:=by
   rw [b1]
   exact mul_div_cancel₀ a0 c0
 have cI: ((256:K)*-324)⁻¹=x0* (1-64*x0):=by
   apply inv_eq_of_mul_eq_one_right
   linear_combination 25*hs+ (2304*x0-18-5*s)* (9*b3+ch)
 have cy:=jy (m/2) sK gK
   (fun k h1 h2=>by rw [a3,ai k h1 h2];ring)
   (fun k h1 h2=>by rw [a1,ai k h1 h2];ring) bz x0
 have cx:∀i,2*i≤ m → ((4*i).choose (2*i):K)=16^i* (m.choose (2*i):K):=by
   intro i hi
   have h:=congrArg (algebraMap (ZMod p) K) (d7 p m hm (2*i) hi)
   rw [na,show 2* (2*i)=4*i by ring] at h
   simp only [map_mul,map_pow,map_natCast,map_neg,map_ofNat] at h
   rw [h,pow_mul]
   norm_num
 have hH: (∑k∈range (m/2+1),gK k*x0^k)*4^m=
     ∑i∈range (m+1),(m.choose (2*i):K)* ((2*i).choose i:K)*4^ (m-2*i)*a0^i:=by
   rw [sum_mul]
   symm
   rw [← sum_subset (show range (m/2+1)⊆range (m+1) by
     intro y;simp only [mem_range];omega) ?_]
   · refine sum_congr rfl (fun i hi=> ?_)
     have a2:2*i≤ m:=by simp only [mem_range] at hi;omega
     rw [a1,cx i a2,b1,div_pow]
     have h4: (4:K)^m=4^ (m-2*i)*16^i:=by
       rw [show (16:K)=4^2 by norm_num,← pow_mul,← pow_add,Nat.sub_add_cancel a2]
     have b2: (256:K)^i=16^i*16^i:=by
       rw [← mul_pow]
       norm_num
     rw [h4,b2]
     have af: (16:K)^i≠0:=pow_ne_zero _ c3
     have hq:=div_mul_cancel₀ (a0^i) (mul_ne_zero af af)
     linear_combination (-((m.choose (2*i):K)* ((2*i).choose i:K)*4^ (m-2*i)))*hq
   · intro i hi a2
     simp only [mem_range] at hi a2
     rw [nw (by omega :m<2*i)]
     simp
 simp only [map_mul,map_pow,map_sum,map_natCast,map_inv₀,map_neg,map_ofNat]
 rw [← al,← hH,cI]
 rw [show ∑k∈range (m/2+1),((2*k).choose k:K)^2* ((4*k).choose (2*k):K)*
     (x0* (1-64*x0))^k=∑k∈range (m/2+1),sK k* (x0* (1-64*x0))^k from
   sum_congr rfl (fun k _=>by rw [a3])]
 rw [cy,mul_pow (16:K) (-324) m,show (16:K)^m=4^m*4^m by rw [← mul_pow];norm_num]
 ring
end t3s6
section t3cb
open Finset
section t3cbmain
open Polynomial
section t3cbsec
variable {K:Type*} [Field K] (p:ℕ) [hpf:Fact p.Prime]
lemma fM (P:K[X]) (n:ℕ):
   (contract p (X*P)).coeff n=if n=0 then 0 else P.coeff (n*p-1):=by
 rw [coeff_contract hpf.out.ne_zero]
 split_ifs with h
 · subst h;simp
 · have a0:0<n*p:=Nat.mul_pos (Nat.pos_of_ne_zero h) hpf.out.pos
   obtain ⟨k,hk⟩:∃k,n*p=k+1:=⟨n*p-1,by omega⟩
   rw [hk,coeff_X_mul,Nat.add_sub_cancel]
lemma jU (P Q:K[X]):
   contract p (X* (P+Q))=contract p (X*P)+contract p (X*Q):=by
 rw [mul_add,contract_add hpf.out.ne_zero]
lemma jV (P:K[X]):contract p (X*-P)=-contract p (X*P):=by
 ext n
 simp only [coeff_contract hpf.out.ne_zero,coeff_neg,mul_neg]
lemma jW (P Q:K[X]):
   contract p (X* (P-Q))=contract p (X*P)-contract p (X*Q):=by
 ext n
 simp only [coeff_contract hpf.out.ne_zero,coeff_sub,mul_sub]
lemma fO (a:K) (P:K[X]):
   contract p (X* (C a*P))=C a*contract p (X*P):=by
 ext n
 rw [coeff_contract hpf.out.ne_zero,coeff_C_mul,coeff_contract hpf.out.ne_zero,
   mul_left_comm,coeff_C_mul]
lemma jX {ι:Type*} (s:Finset ι) (a:ι → K) (T:ι → K[X]):
   contract p (X*∑i∈s,C (a i)*T i)=∑i∈s,C (a i)*contract p (X*T i):=by
 ext n
 rw [coeff_contract hpf.out.ne_zero,mul_sum,finsetSum_coeff,finsetSum_coeff]
 apply sum_congr rfl
 intro i _
 rw [coeff_C_mul,mul_left_comm,coeff_C_mul,coeff_contract hpf.out.ne_zero]
lemma fP (P:K[X]) (h:P.natDegree<2*p-1):
   contract p (X*P)=C (P.coeff (p-1))*X:=by
 ext n
 rw [fM,coeff_C_mul_X]
 rcases Nat.lt_trichotomy n 1 with hn | hn | hn
 · have h0:n=0:=by omega
   simp [h0]
 · subst hn
   simp
 · rw [if_neg (by omega),if_neg (by omega)]
   apply coeff_eq_zero_of_natDegree_lt
   have :2*p≤n*p:=Nat.mul_le_mul_right p hn
   omega
variable [CharP K p]
lemma jd (Q:K[X]):contract p (X*derivative Q)=0:=by
 ext n
 rw [fM,coeff_zero]
 split_ifs with h
 · rfl
 · have a0:0<n*p:=Nat.mul_pos (Nat.pos_of_ne_zero h) hpf.out.pos
   rw [coeff_derivative]
   have h0: ((n*p-1:ℕ):K)+1=0:=by
     rw [← Nat.cast_succ,show (n*p-1).succ=n*p by omega,
       nA K p]
     exact dvd_mul_left p n
   rw [h0,mul_zero]
lemma iQ (A:K[X]):A^p=expand K p (map (frobenius K p) A):=by
 rw [← map_expand,map_frobenius_expand]
lemma cB (A B:K[X]):
   contract p (X* (A^p*B))=map (frobenius K p) A*contract p (X*B):=by
 rw [iQ p A,
   show X* (expand K p (map (frobenius K p) A)*B)=
     (X*B)*expand K p (map (frobenius K p) A) by ring,
   contract_mul_expand hpf.out.ne_zero,mul_comm]
lemma jc (N1 N2:K[X])
   (h1:contract p (X* (N1^ (p-1)*derivative N1))=
     X*map (frobenius K p) (derivative N1))
   (h2:contract p (X* (N2^ (p-1)*derivative N2))=
     X*map (frobenius K p) (derivative N2)):
   contract p (X* ((N1*N2)^ (p-1)*derivative (N1*N2)))=
     X*map (frobenius K p) (derivative (N1*N2)):=by
 have key:∀s:ℕ,(N1*N2)^s* (derivative N1*N2+N1*derivative N2)=
     N2^ (s+1)* (N1^s*derivative N1)+N1^ (s+1)* (N2^s*derivative N2):=by
   intro s
   ring
 have a0:p-1+1=p:=Nat.sub_add_cancel hpf.out.one_lt.le
 rw [derivative_mul,key,a0,jU,cB,cB,h1,h2,
   Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
 ring
lemma gv [IsAlgClosed K] (N:K[X]):
   contract p (X* (N^ (p-1)*derivative N))=X*map (frobenius K p) (derivative N):=by
 suffices hs:∀n,∀N:K[X],N.natDegree≤n →
     contract p (X* (N^ (p-1)*derivative N))=
       X*map (frobenius K p) (derivative N) from hs _ N le_rfl
 have hconst:∀a:K,contract p (X* (C a^ (p-1)*derivative (C a)))=
     X*map (frobenius K p) (derivative (C a)):=by
   intro a
   rw [derivative_C,mul_zero,mul_zero,Polynomial.map_zero,mul_zero,← C_0,contract_C]
 intro n
 induction n with
 | zero=>
   intro N hN
   rw [eq_C_of_natDegree_le_zero hN]
   exact hconst _
 | succ n ih=>
   intro N hN
   by_cases h0:N.natDegree=0
   · rw [eq_C_of_natDegree_eq_zero h0]
     exact hconst _
   · obtain ⟨α,a3⟩:=IsAlgClosed.exists_root N (fun hd=>
       h0 (natDegree_eq_zero_iff_degree_le_zero.mpr hd.le))
     have a1: (X-C α)* (N/ₘ (X-C α))=N:=mul_divByMonic_eq_iff_isRoot.mpr a3
     have hQ: (N/ₘ (X-C α)).natDegree≤n:=by
       rw [natDegree_divByMonic N (monic_X_sub_C α),natDegree_X_sub_C]
       omega
     rw [← a1]
     apply jc p _ _ _ (ih _ hQ)
     have a2: ((X-C α)^ (p-1)).natDegree=p-1:=by
       rw [natDegree_pow,natDegree_X_sub_C,mul_one]
     have a0: ((X-C α)^ (p-1)).coeff (p-1)=1:=by
       have h:=((monic_X_sub_C α).pow (p-1)).coeff_natDegree
       rwa [a2] at h
     have af:=hpf.out.two_le
     rw [derivative_X_sub_C,mul_one,fP p _ (by omega),a0,
       Polynomial.map_one,C_1]
     ring
end t3cbsec
lemma fN {K:Type*} [Field K] (F:K[X]) (d:ℕ) (hF:F.natDegree≤d)
   (N E:K[X]) (hE:E≠0):
   algebraMap K[X] (FractionRing K[X])
       (∑k∈range (d+1),C (F.coeff k)*N^k*E^ (d-k))=
     algebraMap K[X] (FractionRing K[X]) E^d*
       F.eval₂ ((algebraMap K[X] (FractionRing K[X])).comp C)
         (algebraMap K[X] (FractionRing K[X]) N/algebraMap K[X] (FractionRing K[X]) E):=by
 have a0:algebraMap K[X] (FractionRing K[X]) E≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective K[X] (FractionRing K[X]))).mpr hE
 rw [eval₂_eq_sum_range' _ (by omega :F.natDegree<d+1),map_sum,mul_sum]
 apply sum_congr rfl
 intro k hk
 rw [mem_range] at hk
 have e:d=k+ (d-k):=by omega
 rw [map_mul,map_mul,map_pow,map_pow,RingHom.comp_apply,div_pow]
 conv_rhs=>rw [e,pow_add]
 field_simp
lemma li {K:Type*} [Field K] (F:K[X]) (d m:ℕ) (hF:F.natDegree≤d)
   (N E:K[X]) (hE:E≠0):
   (∑k∈range (d+1),C (F.coeff k)*N^k*E^ (d-k))^m=
     ∑k∈range (d*m+1),C ((F^m).coeff k)*N^k*E^ (d*m-k):=by
 apply IsFractionRing.injective K[X] (FractionRing K[X])
 have a0: (F^m).natDegree≤d*m:=by
   calc (F^m).natDegree≤ m*F.natDegree:=natDegree_pow_le
     _≤ m*d:=Nat.mul_le_mul_left m hF
     _=d*m:=mul_comm m d
 rw [map_pow,fN F d hF N E hE,fN (F^m) (d*m) a0 N E hE,
   eval₂_pow,mul_pow,pow_mul]
theorem jx (p:ℕ) [Fact p.Prime] (d0:7≤p) (m:ℕ) (hm:p=2*m+1)
   {K:Type*} [Field K] [IsAlgClosed K] [CharP K p] (a0 c:K) (hc:c^m=-1)
   (N D:Polynomial K) (hD:D≠0)
   (hW:oh N*D-2*N*oh D≠0)
   (cF:N^3+4*N^2*D^2+nT a0*N*D^4=
     nT c* (nK^3+4*nK^2+nT a0*nK)*
       (oh N*D-2*N*oh D)^2):
   ((nK^3+4*nK^2+nT a0*nK)^m).coeff (p-1)=0:=by
 set f:K[X]:=X^3+4*X^2+C a0*X with hf
 set W:K[X]:=derivative N*D-2*N*derivative D with a1
 have a2:f.natDegree≤3:=by rw [hf];compute_degree
 have cN: (f^m).natDegree≤3*m:=by
   calc (f^m).natDegree≤ m*f.natDegree:=natDegree_pow_le
     _≤ m*3:=Nat.mul_le_mul_left m a2
     _=3*m:=mul_comm m 3
 have ai:∑k∈range (3+1),C (f.coeff k)*N^k* (D^2)^ (3-k)=
     N^3+4*N^2*D^2+C a0*N*D^4:=by
   have c0:f.coeff 0=0:=by rw [hf];simp
   have c1:f.coeff 1=a0:=by rw [hf];simp
   have c2:f.coeff 2=4:=by rw [hf];simp
   have c3:f.coeff 3=1:=by rw [hf];simp
   rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,
     c0,c1,c2,c3,C_0,C_1,map_ofNat C 4]
   norm_num only
   ring
 have a3:=li f 3 m a2 N (D^2) (pow_ne_zero 2 hD)
 rw [ai] at a3
 have al:∀k∈range (3*m+1),
     contract p (X* (N^k* ((D^2)^ (3*m-k)*W)))=
       if k=p-1 then X*map (frobenius K p) W else 0:=by
   intro k hk
   rw [mem_range] at hk
   split_ifs with cL
   · have e1:∀A B:K[X],A^ (2*m)* ((B^2)^m* (derivative A*B-2*A*derivative B))=
         B^ (2*m+1)* (A^ (2*m)*derivative A)-
           C 2* (A^ (2*m+1)* (B^ (2*m)*derivative B)):=by
       intro A B
       rw [map_ofNat C 2]
       ring
     rw [cL,show p-1=2*m by omega,show 3*m-2*m=m by omega,a1,e1 N D,← hm,
       show 2*m=p-1 by omega,jW,cB,fO,cB,
       gv,gv]
     simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_ofNat]
     rw [map_ofNat C 2]
     ring
   · set J:=3*m-k with hJ
     have cx:2*J+1+2* (k+1)=3*p:=by omega
     have ch: (2* (J:K)+1)=-2* ((k:K)+1):=by
       have h3: ((2*J+1+2* (k+1):ℕ):K)=0:=by
         rw [cx,nA K p]
         exact dvd_mul_left p 3
       push_cast at h3
       linear_combination h3
     have b2:C ((k:K)+1)* (N^k* ((D^2)^J*W))=
         derivative (N^ (k+1)*D^ (2*J+1)):=by
       rw [derivative_mul,derivative_pow_succ,derivative_pow_succ]
       push_cast
       rw [ch,a1]
       simp only [map_mul,map_neg,map_add,map_one,map_natCast,map_ofNat]
       ring
     have cI: ((k:K)+1)≠0:=by
       rw [Ne,← Nat.cast_succ,nA K p]
       intro b3
       have :=Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero k) b3 (by omega)
       omega
     have h0:=congrArg (contract p) (congrArg (X* ·) b2)
     rw [fO,jd] at h0
     exact (mul_eq_zero.mp h0).resolve_left (by rw [C_eq_zero];exact cI)
 have hs:∀k∈range (3*m+1),
     C ((f^m).coeff k)*contract p (X* (N^k* ((D^2)^ (3*m-k)*W)))=
       if k=p-1 then C ((f^m).coeff (p-1))* (X*map (frobenius K p) W) else 0:=by
   intro k hk
   rw [al k hk]
   split_ifs with h
   · rw [h]
   · rw [mul_zero]
 have hL:contract p (X* ((N^3+4*N^2*D^2+C a0*N*D^4)^m*W))=
     C ((f^m).coeff (p-1))* (X*map (frobenius K p) W):=by
   rw [a3,sum_mul]
   simp_rw [mul_assoc]
   rw [jX,sum_congr rfl hs,sum_ite_eq',if_pos (mem_range.mpr (by omega))]
 have hR: (N^3+4*N^2*D^2+C a0*N*D^4)^m*W=-(W^p*f^m):=by
   have key:∀Y Z:K[X],(C c*Z*Y^2)^m*Y=-(Y^ (2*m+1)*Z^m):=by
     intro Y Z
     rw [mul_pow,mul_pow,← C_pow,hc,map_neg,map_one]
     ring
   rw [cF,hm]
   exact key W f
 have cy:contract p (X* (W^p*f^m))=
     map (frobenius K p) W* (C ((f^m).coeff (p-1))*X):=by
   rw [cB,fP p (f^m) (by omega)]
 rw [hR,jV,cy] at hL
 have h2:C (2* (f^m).coeff (p-1))* (X*map (frobenius K p) W)=0:=by
   rw [map_mul,map_ofNat C 2]
   linear_combination-hL
 have hσ:map (frobenius K p) W≠0:=
   (Polynomial.map_ne_zero_iff (frobenius K p).injective).mpr hW
 have af:C (2* (f^m).coeff (p-1))=0:=(mul_eq_zero.mp h2).resolve_right (mul_ne_zero X_ne_zero hσ)
 rw [C_eq_zero] at af
 have b1: (2:K)≠0:=by
   have bz: ((2:ℕ):K)≠0:=by
     rw [Ne,nA K p]
     intro hd
     have :=o5 (by norm_num) hd
     omega
   exact_mod_cast bz
 exact (mul_eq_zero.mp af).resolve_left b1
end t3cbmain
end t3cb
section t3ba
open Finset
lemma fx {K:Type*} [Field K] (j i:ℕ):
   ((j.choose (i+1):ℕ):K)* ((i:K)+1)=((j.choose i:ℕ):K)* ((j:K)-i):=by
 rcases le_or_gt i j with h | h
 · have h2: ((j.choose (i+1)* (i+1):ℕ):K)=((j.choose i* (j-i):ℕ):K):=by
     rw [Nat.choose_succ_right_eq]
   push_cast [Nat.cast_sub h] at h2
   exact h2
 · rw [nw h,nw (by omega)]
   simp
lemma iY {K:Type*} [Field K] (A B C:ℕ→ K)
   (hA:∀k:ℕ,A (k+1)* (((k:K)+1)* (4*k+5))=A k* (2*k+1)^2)
   (a0:∀l:ℕ,C l* (2* (l:K)+1)^2=B (l+1))
   (a1:∀l:ℕ,C l* (((l:K)+1)* (4*l+3))=B l)
   (G:ℕ→ℕ→ K)
   (hG:∀m k,G m k=A k*C (m+1-k)* (-(k:K)* (4* (k:K)+1)
     * (4* (k:K)^2+4* (k:K)* (m:K)+4* (k:K)-8* (m:K)^2-24* (m:K)-17)))
   (n k:ℕ) (hk:k≤n):
   16* ((n:K)+1)^3* (A k*B (n-k))
     -8* (2* (n:K)+3)* (2* (n:K)^2+6*n+5)* (A k*B (n+1-k))
     + ((n:K)+2)* (4*n+7)* (4*n+9)* (A k*B (n+1+1-k))
     =G n (k+1)-G n k:=by
 obtain ⟨t,rfl⟩:∃t,n=k+t:=⟨n-k,by omega⟩
 rw [hG,hG]
 have e0:k+t-k=t:=by omega
 have e1:k+t+1-k=t+1:=by omega
 have e2:k+t+1+1-k=t+1+1:=by omega
 have e3:k+t+1- (k+1)=t:=by omega
 simp only [e0,e1,e2,e3]
 have h1:=hA k
 have h2:=a1 t
 have h3:=a0 t
 have h4:=a0 (t+1)
 have h5:=a1 (t+1)
 push_cast at h4 h5⊢
 have a2:C (t+1)* (((t:K)+1+1)* (4* ((t:K)+1)+3))=C t* (2* (t:K)+1)^2:=by
   linear_combination h5-h3
 linear_combination (-16*A k*((k:K)+ (t:K)+1)^3)*h2+ (8*A k*(2*(k:K)+2*(t:K)+3)*(2*(k:K)^2+4*(k:K)*(t:K)+6*(k:K)+2*(t:K)^2+6*(t:K)+5))*h3+ (-A k*((k:K)+ (t:K)+2)*(4*(k:K)+4*(t:K)+7)*(4*(k:K)+4*(t:K)+9))*h4+ (-C t*(12*(k:K)*(t:K)+8*(k:K)+8*(t:K)^2+20*(t:K)+9))*h1+ (A k*(16*(k:K)^3+48*(k:K)^2*(t:K)+68*(k:K)^2+48*(k:K)*(t:K)^2+156*(k:K)*(t:K)+124*(k:K)+16*(t:K)^3+84*(t:K)^2+144*(t:K)+81))*a2
lemma jT {K:Type*} [Field K] [CharZero K] (U:ℕ→ K)
   (hU:∀j:ℕ,U (j+1)* (((j:K)+1)* (4*j+3)* (4*j+5))=U j* (2* (2*j+1)^3))
   (F:ℕ→ℕ→ K) (hF:∀m j,F m j=U j*4^j* ((j.choose (m-j):ℕ):K)* (-1)^ (m-j))
   (H:ℕ→ℕ→ K) (hH:∀m j,H m j=U j*4^j* ((j.choose (m+2-j):ℕ):K)
     * (-1)^ (m+j)* (-(4* (j:K)-1)* (4* (j:K)+1)* ((m:K)+2)))
   (n j:ℕ) (hj:j≤n):
   16* ((n:K)+1)^3*F n j-8* (2* (n:K)+3)* (2* (n:K)^2+6*n+5)*F (n+1) j
     + ((n:K)+2)* (4*n+7)* (4*n+9)*F (n+1+1) j=H n (j+1)-H n j:=by
 obtain ⟨i,rfl⟩:∃i,n=j+i:=⟨n-j,by omega⟩
 rw [hF,hF,hF,hH,hH]
 have e0:j+i-j=i:=by omega
 have e1:j+i+1-j=i+1:=by omega
 have e2:j+i+1+1-j=i+1+1:=by omega
 have e3:j+i+2- (j+1)=i+1:=by omega
 simp only [e0,e1,e2,e3]
 rw [Nat.choose_succ_succ']
 have s1: (-1:K)^ (j+i+j)=(-1)^i:=by
   rw [show j+i+j=i+2*j by ring,pow_add,pow_mul];simp
 have s2: (-1:K)^ (j+i+ (j+1))=-(-1)^i:=by
   rw [show j+i+ (j+1)=i+2*j+1 by ring,pow_succ,pow_add,pow_mul];simp
 rw [s1,s2]
 have hy:=fx (K:=K) j i
 have hz:=fx (K:=K) j (i+1)
 have a0:=hU j
 push_cast at hy hz a0⊢
 have hD: ((i:K)+1)* ((i:K)+1+1)≠0:=by
   have : ((i+1)* (i+1+1):ℕ)≠0:=by positivity
   exact_mod_cast this
 apply mul_left_cancel₀ hD
 linear_combination (16*(4:K)^j*(-1:K)^i*U j*((i:K)+1)*((i:K)+2)*((i:K)+ (j:K)+2)*((i:K)+2*(j:K)+2))*hz+ (4*(4:K)^j*(-1:K)^i*((i:K)+2)*(4*(i:K)^3*U j+16*(i:K)^2*(j:K)*U j+16*(i:K)^2*U j-16*(i:K)*(j:K)^2*U (j+1)+28*(i:K)*(j:K)^2*U j-32*(i:K)*(j:K)*U (j+1)+52*(i:K)*(j:K)*U j-15*(i:K)*U (j+1)+24*(i:K)*U j-16*(j:K)^3*U (j+1)+16*(j:K)^3*U j-64*(j:K)^2*U (j+1)+52*(j:K)^2*U j-79*(j:K)*U (j+1)+48*(j:K)*U j-30*U (j+1)+14*U j))*hy+ (-4*(4:K)^j*(-1:K)^i*((j.choose i:ℕ):K)*((i:K)+2)*((i:K)+ (j:K)+2))*a0
lemma kp {K:Type*} [Field K] [CharZero K] (U:ℕ→ K)
   (hU:∀j:ℕ,U (j+1)* (((j:K)+1)* (4*j+3)* (4*j+5))=U j* (2* (2*j+1)^3))
   (F:ℕ→ℕ→ K) (hF:∀m j,F m j=U j*4^j* ((j.choose (m-j):ℕ):K)* (-1)^ (m-j))
   (n:ℕ):
   16* ((n:K)+1)^3* (∑j∈range (n+1),F n j)
     -8* (2* (n:K)+3)* (2* (n:K)^2+6*n+5)* (∑j∈range (n+1+1),F (n+1) j)
     + ((n:K)+2)* (4*n+7)* (4*n+9)* (∑j∈range (n+1+1+1),F (n+1+1) j)
     =0:=by
 obtain ⟨H,hH⟩:∃H:ℕ→ℕ→ K,∀m j,H m j=U j*4^j* ((j.choose (m+2-j):ℕ):K)
     * (-1)^ (m+j)* (-(4* (j:K)-1)* (4* (j:K)+1)* ((m:K)+2)):=
   ⟨_,fun _ _=>rfl⟩
 have key:∑j∈range (n+1),(16* ((n:K)+1)^3*F n j
     -8* (2* (n:K)+3)* (2* (n:K)^2+6*n+5)*F (n+1) j
     + ((n:K)+2)* (4*n+7)* (4*n+9)*F (n+1+1) j)=H n (n+1)-H n 0:=by
   rw [← Finset.sum_range_sub (H n)]
   refine n8 rfl (fun j hj=> ?_)
   exact jT U hU F hF H hH n j (by simp at hj;omega)
 rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← np,← np,
   ← np] at key
 have e1:∑j∈range (n+1+1),F (n+1) j
     =∑j∈range (n+1),F (n+1) j+F (n+1) (n+1):=n6 _ _
 have e2:∑j∈range (n+1+1+1),F (n+1+1) j
     =∑j∈range (n+1),F (n+1+1) j+F (n+1+1) (n+1)+F (n+1+1) (n+1+1):=by
   rw [n6 _ (n+1+1),n6 _ (n+1)]
 have b1:F (n+1) (n+1)=U (n+1)*4^ (n+1):=by rw [hF];simp
 have b2:F (n+1+1) (n+1)=-(((n:K)+1)* (U (n+1)*4^ (n+1))):=by
   rw [hF,show n+1+1- (n+1)=1 by omega,Nat.choose_one_right];push_cast;ring
 have b3:F (n+1+1) (n+1+1)=U (n+1+1)*4^ (n+1+1):=by rw [hF];simp
 have h0:H n 0=0:=by rw [hH,nw (by omega)];simp
 have h1:H n (n+1)=U (n+1)*4^ (n+1)* ((n:K)+1)* (4*n+3)* (4*n+5)
     * ((n:K)+2):=by
   have s: (-1:K)^ (n+ (n+1))=-1:=by
     rw [show n+ (n+1)=2*n+1 by ring,pow_succ,pow_mul];simp
   rw [hH,show n+2- (n+1)=1 by omega,Nat.choose_one_right,s]
   push_cast
   ring
 have a0:=hU (n+1)
 push_cast at a0
 rw [e1,e2,b1,b2,b3]
 rw [h0,h1] at key
 linear_combination key+4^ (n+1+1)*a0
lemma kq {K:Type*} [Field K] [CharZero K] (A B:ℕ→ K)
   (hA:∀k:ℕ,A (k+1)* (((k:K)+1)* (4*k+5))=A k* (2*k+1)^2)
   (hB:∀k:ℕ,B (k+1)* (((k:K)+1)* (4*k+3))=B k* (2*k+1)^2)
   (P:ℕ→ℕ→ K) (hP:∀m k,P m k=A k*B (m-k))
   (n:ℕ):
   16* ((n:K)+1)^3* (∑k∈range (n+1),P n k)
     -8* (2* (n:K)+3)* (2* (n:K)^2+6*n+5)* (∑k∈range (n+1+1),P (n+1) k)
     + ((n:K)+2)* (4*n+7)* (4*n+9)* (∑k∈range (n+1+1+1),P (n+1+1) k)
     =0:=by
 have hl:∀l:ℕ,(2* (l:K)+1)≠0:=fun l=>by
   exact_mod_cast (show 2*l+1≠0 by omega)
 obtain ⟨C,hC⟩:∃C:ℕ→ K,∀l,C l=B (l+1)/ (2* (l:K)+1)^2:=⟨_,fun _=>rfl⟩
 have a0:∀l:ℕ,C l* (2* (l:K)+1)^2=B (l+1):=fun l=>by
   rw [hC];exact div_mul_cancel₀ _ (pow_ne_zero 2 (hl l))
 have af:∀l:ℕ,C l* (((l:K)+1)* (4*l+3))=B l:=fun l=>by
   apply mul_right_cancel₀ (pow_ne_zero 2 (hl l))
   linear_combination (((l:K)+1)* (4*l+3))*a0 l+hB l
 obtain ⟨G,hG⟩:∃G:ℕ→ℕ→ K,∀m k,G m k=A k*C (m+1-k)* (-(k:K)* (4* (k:K)+1)
     * (4* (k:K)^2+4* (k:K)* (m:K)+4* (k:K)-8* (m:K)^2-24* (m:K)-17)):=
   ⟨_,fun _ _=>rfl⟩
 have key:∑k∈range (n+1),(16* ((n:K)+1)^3*P n k
     -8* (2* (n:K)+3)* (2* (n:K)^2+6*n+5)*P (n+1) k
     + ((n:K)+2)* (4*n+7)* (4*n+9)*P (n+1+1) k)=G n (n+1)-G n 0:=by
   rw [← Finset.sum_range_sub (G n)]
   refine n8 rfl (fun k hk=> ?_)
   rw [hP,hP,hP]
   exact iY A B C hA a0 af G hG n k (by simp at hk;omega)
 rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← np,← np,
   ← np] at key
 have e1:∑k∈range (n+1+1),P (n+1) k
     =∑k∈range (n+1),P (n+1) k+P (n+1) (n+1):=n6 _ _
 have e2:∑k∈range (n+1+1+1),P (n+1+1) k
     =∑k∈range (n+1),P (n+1+1) k+P (n+1+1) (n+1)+P (n+1+1) (n+1+1):=by
   rw [n6 _ (n+1+1),n6 _ (n+1)]
 have b1:P (n+1) (n+1)=A (n+1)*B 0:=by rw [hP];simp
 have b2:P (n+1+1) (n+1)=A (n+1)*B 1:=by
   rw [hP,show n+1+1- (n+1)=1 by omega]
 have b3:P (n+1+1) (n+1+1)=A (n+1+1)*B 0:=by rw [hP];simp
 have h0:G n 0=0:=by rw [hG];simp
 have h1:G n (n+1)=A (n+1)*C 0* (((n:K)+1)* (4*n+5)* (8*n+9)):=by
   rw [hG,show n+1- (n+1)=0 by omega]
   push_cast
   ring
 have a3:C 0=B 1:=by
   have h:=a0 0
   simp only [Nat.cast_zero,mul_zero,zero_add,one_pow,mul_one] at h
   linear_combination h
 have a1:=hA (n+1)
 push_cast at a1
 have a2:B 1*3=B 0:=by
   have h:=hB 0
   simp only [Nat.cast_zero,zero_add,mul_zero] at h
   linear_combination h
 rw [e1,e2,b1,b2,b3]
 rw [h0,h1] at key
 linear_combination key+ (4* (n:K)+7)*B 0*a1
   +A (n+1)* (16* (n:K)^3+68* (n:K)^2+104* (n:K)+57)*a2
   +A (n+1)* (((n:K)+1)* (4*n+5)* (8*n+9))*a3
theorem jS {K:Type*} [Field K] [CharZero K] (U A B:ℕ→ K)
   (a3:U 0=1)
   (hU:∀j:ℕ,U (j+1)* (((j:K)+1)* (4*j+3)* (4*j+5))=U j* (2* (2*j+1)^3))
   (a0:A 0=1) (hA:∀k:ℕ,A (k+1)* (((k:K)+1)* (4*k+5))=A k* (2*k+1)^2)
   (a2:B 0=1) (hB:∀k:ℕ,B (k+1)* (((k:K)+1)* (4*k+3))=B k* (2*k+1)^2)
   (n:ℕ):
   ∑j∈n3 (n+1),U j*4^j* ((j.choose (n-j):ℕ):K)* (-1)^ (n-j)=
     ∑k∈n3 (n+1),A k*B (n-k):=by
 obtain ⟨F,hF⟩:∃F:ℕ→ℕ→ K,∀m j,
     F m j=U j*4^j* ((j.choose (m-j):ℕ):K)* (-1)^ (m-j):=⟨_,fun _ _=>rfl⟩
 obtain ⟨P,hP⟩:∃P:ℕ→ℕ→ K,∀m k,P m k=A k*B (m-k):=⟨_,fun _ _=>rfl⟩
 have hL:∑j∈n3 (n+1),U j*4^j* ((j.choose (n-j):ℕ):K)* (-1)^ (n-j)
     =∑j∈range (n+1),F n j:=by simp only [hF]
 have hR:∑k∈n3 (n+1),A k*B (n-k)=∑k∈range (n+1),P n k:=by
   simp only [hP]
 rw [hL,hR]
 have u1:U 1=2/15:=by
   have h:=hU 0
   simp only [Nat.cast_zero,zero_add,mul_zero,a3] at h
   linear_combination h/15
 have a1:A 1=1/5:=by
   have h:=hA 0
   simp only [Nat.cast_zero,zero_add,mul_zero,a0] at h
   linear_combination h/5
 have b1:B 1=1/3:=by
   have h:=hB 0
   simp only [Nat.cast_zero,zero_add,mul_zero,a2] at h
   linear_combination h/3
 have main:∀m,(∑j∈range (m+1),F m j=∑k∈range (m+1),P m k)∧
     (∑j∈range (m+1+1),F (m+1) j=∑k∈range (m+1+1),P (m+1) k):=by
   intro m
   induction m with
   | zero=>
     constructor
     · simp [hF,hP,a3,a0,a2]
     · simp [n6,hF,hP,a3,a0,a2,u1,a1,b1]
       norm_num
   | succ m ih=>
     refine ⟨ih.2, ?_⟩
     have h1:=kp U hU F hF m
     have h2:=kq A B hA hB P hP m
     rw [ih.1,ih.2] at h1
     have ha: ((m:K)+2)* (4*m+7)* (4*m+9)≠0:=by
       have : ((m+2)* (4*m+7)* (4*m+9):ℕ)≠0:=by positivity
       exact_mod_cast this
     apply mul_left_cancel₀ ha
     linear_combination h1-h2
 exact (main n).1
end t3ba
section t3as
open Polynomial
open OMA.S_oeis_a179536 Finset Polynomial
lemma fZ {R:Type*} [CommRing R]:
   nX (!![0,81;1,1]:Matrix (Fin 2) (Fin 2) R) (X^2-X-C 81:R[X])=0:=by
 simp only [map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
 ext i j
 fin_cases i<;>fin_cases j<;>
   simp [sq,Matrix.algebraMap_matrix_apply]
lemma gl {R:Type*} [CommRing R] [Nontrivial R]: (X^2-X-C 81:R[X]).Monic:=by
 monicity!
lemma iX {R:Type*} [CommRing R] [Nontrivial R] (g:R[X])
   (h:nX (!![0,81;1,1]:Matrix (Fin 2) (Fin 2) R) g=0):
   (X^2-X-C 81:R[X])∣g:=by
 have hQ:=gl (R:=R)
 rw [← Polynomial.modByMonic_eq_zero_iff_dvd hQ]
 set r:=g%ₘ (X^2-X-C 81) with hr
 have a0:nX (!![0,81;1,1]:Matrix (Fin 2) (Fin 2) R) r=0:=by
   have :=Polynomial.modByMonic_add_div g (X^2-X-C 81)
   rw [← this,map_add,map_mul,fZ,zero_mul,add_zero] at h
   exact h
 have a1:r.degree<2:=by
   have :=Polynomial.degree_modByMonic_lt g hQ
   rwa [show (X^2-X-C 81:R[X]).degree=2 by compute_degree!] at this
 have h1:r.degree≤1:=by
   by_cases h0:r=0
   · rw [h0];simp
   · rw [Polynomial.degree_eq_natDegree h0] at a1⊢
     exact_mod_cast (show r.natDegree≤1 by
       have :r.natDegree<2:=by exact_mod_cast a1
       omega)
 have af:=Polynomial.eq_X_add_C_of_degree_le_one h1
 rw [af] at a0⊢
 simp only [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,
   oc,smul_mul_assoc,one_mul] at a0
 have a2:=congrFun (congrFun a0 0) 0
 have a3:=congrFun (congrFun a0 1) 0
 simp at a2 a3
 rw [a2,a3]
 simp
lemma cz {p:ℕ} [Fact p.Prime] (x:ℤ_[p]):oe x=0 ↔ ‖x‖ <1:=by
 rw [← RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits]
lemma fw {p:ℕ} [Fact p.Prime] (x:ℤ_[p]) (h: ‖x‖ <1): ‖x‖ ≤ (p:ℝ)⁻¹:=by
 obtain ⟨y,rfl⟩:=(PadicInt.norm_lt_one_iff_dvd x).mp h
 rw [norm_mul,PadicInt.norm_p]
 exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)
lemma dA {p:ℕ} [Fact p.Prime] {K:Type*} [Field K] [CharP K p] (a2:7≤p) (a0:p≠13)
   (q:ℕ) (hq:q=2∨q=3∨q=5∨q=13): (q:K)≠0:=by
 rw [Ne,nA K p]
 intro hd
 have a1:p.Prime:=Fact.out
 rcases hq with rfl | rfl | rfl | rfl
 · have :=o5 (by norm_num) hd;omega
 · have :=o5 (by norm_num) hd;omega
 · have :=o5 (by norm_num) hd;omega
 · exact a0 ((Nat.prime_dvd_prime_iff_eq a1 (by norm_num)).mp hd)
lemma ko (p:ℕ) [Fact p.Prime] (a3:7≤p) (a2:p≠13) (κ:ZMod p) (e3:κ≠0)
   (e:ℕ) (P: (ZMod p)[X])
   (hdiv: (X^2-X-C 81: (ZMod p)[X])∣C κ*X^e* (1-X)^e*P^2):
   (X^2-X-C 81: (ZMod p)[X])∣P:=by
 set K:=AlgebraicClosure (ZMod p)
 set φ:=algebraMap (ZMod p) K
 obtain ⟨s,hs⟩:=IsAlgClosed.exists_pow_nat_eq (13:K) (by norm_num :0<2)
 have h2: (2:K)≠0:=by exact_mod_cast dA (K:=K) a3 a2 2 (by norm_num)
 have h5: (5:K)≠0:=by exact_mod_cast dA (K:=K) a3 a2 5 (by norm_num)
 have cL: (13:K)≠0:=by exact_mod_cast dA (K:=K) a3 a2 13 (by norm_num)
 have h3: (3:K)≠0:=by exact_mod_cast dA (K:=K) a3 a2 3 (by norm_num)
 have b3: (81:K)≠0:=by
   have : (81:K)=3^4:=by norm_num
   rw [this];exact pow_ne_zero _ h3
 have d3:s≠0:=by
   rintro rfl;apply cL;rw [← hs];ring
 have hi: (2:K)* (2:K)⁻¹=1:=mul_inv_cancel₀ h2
 obtain ⟨r1,a0⟩:∃r:K,r=(1+5*s)* (2:K)⁻¹:=⟨_,rfl⟩
 obtain ⟨r2,a1⟩:∃r:K,r=(1-5*s)* (2:K)⁻¹:=⟨_,rfl⟩
 have hsum:r1+r2=1:=by rw [a0,a1];linear_combination hi
 have ai:r1*r2=-81:=by
   rw [a0,a1]
   linear_combination (-81* (2* (2:K)⁻¹+1))*hi+ (-25* ((2:K)⁻¹)^2)*hs
 have b1: (X^2-X-C 81: (ZMod p)[X]).map φ=(X-C r1)* (X-C r2):=by
   have e1: (X^2-X-C 81: (ZMod p)[X]).map φ=X^2-X-C 81:=by
     simp [Polynomial.map_sub,Polynomial.map_pow,map_ofNat]
   rw [e1]
   have e2: (X-C r1)* (X-C r2)=X^2-C (r1+r2)*X+C (r1*r2):=by
     simp only [C_add,C_mul];ring
   rw [e2,hsum,ai,C_1,C_neg];ring
 have af:=Polynomial.map_dvd φ hdiv
 rw [b1] at af
 have b2:∀r:K,(X-C r)∣ (C κ*X^e* (1-X)^e*P^2).map φ → r* (1-r)≠0 →
     (P.map φ).IsRoot r:=by
   intro r hr c0
   rw [Polynomial.dvd_iff_isRoot,Polynomial.IsRoot] at hr
   simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
     Polynomial.map_sub,Polynomial.map_one,Polynomial.eval_mul,Polynomial.eval_pow,
     Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_one] at hr
   have cI:φ κ≠0:=by
     intro h;apply e3;exact (map_eq_zero_iff φ φ.injective).mp h
   have a0:r≠0:=left_ne_zero_of_mul c0
   have a1:1-r≠0:=right_ne_zero_of_mul c0
   have : (P.map φ).eval r^2=0:=by
     rcases mul_eq_zero.mp hr with h | h
     · exfalso
       rcases mul_eq_zero.mp h with h' | h'
       · rcases mul_eq_zero.mp h' with al | al
         · exact cI al
         · exact pow_ne_zero e a0 al
       · exact pow_ne_zero e a1 h'
     · exact h
   exact pow_eq_zero_iff (by norm_num) |>.mp this
 have cy: (X-C r1)∣ (C κ*X^e* (1-X)^e*P^2).map φ:=
   (dvd_mul_right _ _).trans af
 have cF: (X-C r2)∣ (C κ*X^e* (1-X)^e*P^2).map φ:=
   (dvd_mul_left _ _).trans af
 have c3:1-r1=r2:=by linear_combination-hsum
 have ch:1-r2=r1:=by linear_combination-hsum
 have cN:=b2 r1 cy (by rw [c3,ai];exact neg_ne_zero.mpr b3)
 have d0:=b2 r2 cF (by rw [ch,mul_comm,ai];exact neg_ne_zero.mpr b3)
 obtain ⟨Q1,bz⟩:=Polynomial.dvd_iff_isRoot.mpr cN
 have cx:Q1.IsRoot r2:=by
   have h:=d0
   rw [bz,Polynomial.IsRoot,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
     Polynomial.eval_C] at h
   have d2:r2-r1≠0:=by
     have hd:r2-r1=-5*s:=by rw [a0,a1];linear_combination (-5*s)*hi
     rw [hd,neg_mul]
     exact neg_ne_zero.mpr (mul_ne_zero h5 d3)
   exact (mul_eq_zero.mp h).resolve_left d2
 obtain ⟨Q2,d1⟩:=Polynomial.dvd_iff_isRoot.mpr cx
 have c1: (X^2-X-C 81: (ZMod p)[X]).map φ∣P.map φ:=by
   rw [b1,bz,d1,← mul_assoc];exact dvd_mul_right _ _
 exact (Polynomial.map_dvd_map φ φ.injective gl).mp c1
lemma ci {α β:Type*} [CommRing α] [CommRing β] (f:α →+*β) (c:α)
   (A:Matrix (Fin 2) (Fin 2) α):f.mapMatrix (c•A)=f c•f.mapMatrix A:=by
 ext i j;simp [RingHom.mapMatrix_apply]
theorem gk (p:ℕ) [Fact p.Prime] (hK:7≤p) (hh:p≠13) (m n e cF cI:ℕ)
   (hm:p=2*m+1) (e3:m=n+e)
   (Fs Is:ℕ→ℚ_[p])
   (hF:∀k:ℕ,Fs (k+1)* (((k:ℚ_[p])+1)* (4* (k:ℚ_[p])+ (cF:ℚ_[p])))=
     Fs k* (2*k+1)^2)
   (ht:Is 0=1)
   (hI:∀k:ℕ,Is (k+1)* (((k:ℚ_[p])+1)* (4* (k:ℚ_[p])+ (cI:ℚ_[p])))=
     Is k* (2*k+1)^2)
   (eN:∀k,k<e → ‖(p:ℚ_[p])*Fs k‖ ≤ (p:ℝ)⁻¹)
   (f0:∀k,e≤k → k≤ m → ‖(p:ℚ_[p])*Fs k‖ =1)
   (hO:∀l≤ m, ‖Is l‖ ≤1)
   (h3:∀a b:ℕ→ ZMod p,
     (∀k,k<n+e → a (k+1)* (((k:ZMod p)+1)* (4* (k:ZMod p)+ (cF:ZMod p)))=
       a k* (2*k+1)^2)→
     (∀k,k<e → a k=0)→ a e≠0 → b 0=1 →
     (∀l,l<n+e → b (l+1)* (((l:ZMod p)+1)* (4* (l:ZMod p)+ (cI:ZMod p)))=
       b l* (2*l+1)^2)→
     ∃P:Polynomial (ZMod p),
       ∑k∈n3 (n+e+1),nT (a k)*nK^k=
         nT (a e)*nK^e*P∧
       ∑l∈n3 (n+e+1),nT (b l)*nK^l=
         (1-nK)^e*P)
   (hC: ((S p:ℤ):ZMod p)=0)
   (M:Matrix (Fin 2) (Fin 2) ℚ_[p]) (hM:M= !![0,81;1,1])
   (f1:∀i j:Fin 2, ‖(((S p:ℤ):ℚ_[p])• (1:Matrix (Fin 2) (Fin 2) ℚ_[p])-
     (∑k∈n3 (m+1),((p:ℚ_[p])*Fs k)•M^k)*
     (∑l∈n3 (m+1),Is l•M^l)) i j‖ ≤ (p:ℝ)⁻¹^2):
   (p:ℤ)^2∣S p:=by
 classical
 have hN:p.Prime:=Fact.out
 have hJ: (1:ℝ)<p:=by exact_mod_cast hN.one_lt
 have a1: (p:ℝ)⁻¹<1:=inv_lt_one_of_one_lt₀ hJ
 have ai: (0:ℝ)≤ (p:ℝ)⁻¹:=by positivity
 have h4: (p:ℝ)⁻¹^2<1:=by
   calc (p:ℝ)⁻¹^2≤ (p:ℝ)⁻¹:=by
         rw [sq];exact mul_le_of_le_one_left ai a1.le
     _<1:=a1
 have d3:e≤ m:=by omega
 have gK:∀k≤ m, ‖(p:ℚ_[p])*Fs k‖ ≤1:=by
   intro k hk
   rcases lt_or_ge k e with h | h
   · exact (eN k h).trans a1.le
   · exact (f0 k h hk).le
 have f2:∀k,∃y:ℤ_[p],k≤ m → (y:ℚ_[p])=(p:ℚ_[p])*Fs k:=by
   intro k
   by_cases hk:k≤ m
   · exact ⟨⟨_,gK k hk⟩,fun _=>rfl⟩
   · exact ⟨0,fun h=>absurd h hk⟩
 have f3:∀k,∃y:ℤ_[p],k≤ m → (y:ℚ_[p])=Is k:=by
   intro k
   by_cases hk:k≤ m
   · exact ⟨⟨_,hO k hk⟩,fun _=>rfl⟩
   · exact ⟨0,fun h=>absurd h hk⟩
 choose az a0 using f2
 choose bz a3 using f3
 have d1: ((2:ℤ_[p]):ℚ_[p])=2:=map_ofNat (PadicInt.Coe.ringHom (p:=p)) 2
 have d2: ((4:ℤ_[p]):ℚ_[p])=4:=map_ofNat (PadicInt.Coe.ringHom (p:=p)) 4
 have h9: ((81:ℤ_[p]):ℚ_[p])=81:=map_ofNat (PadicInt.Coe.ringHom (p:=p)) 81
 set ρ:ℤ_[p]→+*ZMod p:=oe with af
 have h5:∀k,k<n+e → az (k+1)* (((k:ℤ_[p])+1)* (4* (k:ℤ_[p])+ (cF:ℤ_[p])))=
     az k* (2*k+1)^2:=by
   intro k hk
   apply Subtype.ext
   simp only [PadicInt.coe_mul,PadicInt.coe_add,PadicInt.coe_pow,PadicInt.coe_natCast,
     PadicInt.coe_one,d1,d2]
   rw [a0 (k+1) (by omega),a0 k (by omega)]
   linear_combination (p:ℚ_[p])*hF k
 have h6:∀k,k<n+e → bz (k+1)* (((k:ℤ_[p])+1)* (4* (k:ℤ_[p])+ (cI:ℤ_[p])))=
     bz k* (2*k+1)^2:=by
   intro k hk
   apply Subtype.ext
   simp only [PadicInt.coe_mul,PadicInt.coe_add,PadicInt.coe_pow,PadicInt.coe_natCast,
     PadicInt.coe_one,d1,d2]
   rw [a3 (k+1) (by omega),a3 k (by omega)]
   exact hI k
 have ha:∀k,k<n+e → ρ (az (k+1))* (((k:ZMod p)+1)* (4* (k:ZMod p)+ (cF:ZMod p)))=
     ρ (az k)* (2*k+1)^2:=by
   intro k hk
   have :=congrArg ρ (h5 k hk)
   simpa only [map_mul,map_add,map_natCast,map_pow,map_ofNat,map_one] using this
 have hb:∀k,k<n+e → ρ (bz (k+1))* (((k:ZMod p)+1)* (4* (k:ZMod p)+ (cI:ZMod p)))=
     ρ (bz k)* (2*k+1)^2:=by
   intro k hk
   have :=congrArg ρ (h6 k hk)
   simpa only [map_mul,map_add,map_natCast,map_pow,map_ofNat,map_one] using this
 have hz:∀k,k<e → ρ (az k)=0:=by
   intro k hk
   rw [af,cz,PadicInt.norm_def,a0 k (by omega)]
   exact (eN k hk).trans_lt a1
 have e4:ρ (az e)≠0:=by
   rw [af,Ne,cz,PadicInt.norm_def,a0 e d3,f0 e le_rfl d3]
   exact lt_irrefl 1
 have hH:ρ (bz 0)=1:=by
   have :bz 0=1:=Subtype.ext (by rw [a3 0 (by omega),ht];rfl)
   rw [this,map_one]
 obtain ⟨P,cN,d0⟩:=h3 (fun k=>ρ (az k)) (fun k=>ρ (bz k)) ha hz e4 hH hb
 set Mz:Matrix (Fin 2) (Fin 2) ℤ_[p]:= !![0,81;1,1] with cy
 set Fz:=∑k∈range (m+1),az k•Mz^k with c0
 set Iz:=∑l∈range (m+1),bz l•Mz^l with c3
 set κ:ℤ_[p]→+*ℚ_[p]:=PadicInt.Coe.ringHom with hQ
 have a2:∀x:ℤ_[p],κ x=(x:ℚ_[p]):=fun x=>rfl
 have ch:κ.mapMatrix Mz=M:=by
   rw [hM];ext i j;fin_cases i<;>fin_cases j<;>simp [cy,RingHom.mapMatrix_apply,a2,h9]
 have ho:κ.mapMatrix Fz=∑k∈range (m+1),((p:ℚ_[p])*Fs k)•M^k:=by
   rw [c0,map_sum]
   apply sum_congr rfl
   intro k hk
   rw [ci,map_pow,ch,a2,a0 k (by simp at hk;omega)]
 have hu:κ.mapMatrix Iz=∑l∈range (m+1),Is l•M^l:=by
   rw [c3,map_sum]
   apply sum_congr rfl
   intro k hk
   rw [ci,map_pow,ch,a2,a3 k (by simp at hk;omega)]
 have hE:κ.mapMatrix (((S p:ℤ):ℤ_[p])• (1:Matrix (Fin 2) (Fin 2) ℤ_[p])-Fz*Iz)=
     ((S p:ℤ):ℚ_[p])• (1:Matrix (Fin 2) (Fin 2) ℚ_[p])-
       (∑k∈n3 (m+1),((p:ℚ_[p])*Fs k)•M^k)*
       (∑l∈n3 (m+1),Is l•M^l):=by
   rw [map_sub,map_mul,ci,map_one,ho,hu,map_intCast]
 have b1:∀i j, ‖(((S p:ℤ):ℤ_[p])• (1:Matrix (Fin 2) (Fin 2) ℤ_[p])-Fz*Iz) i j‖ ≤
     (p:ℝ)⁻¹^2:=by
   intro i j
   have :=f1 i j
   rw [← hE,RingHom.mapMatrix_apply,Matrix.map_apply,a2] at this
   rwa [PadicInt.norm_def]
 set Mr:Matrix (Fin 2) (Fin 2) (ZMod p):= !![0,81;1,1] with cx
 have b2:ρ.mapMatrix Mz=Mr:=by
   ext i j;fin_cases i<;>fin_cases j<;>simp [cy,cx,RingHom.mapMatrix_apply,map_ofNat ρ 81]
 have b3:ρ.mapMatrix Fz=nX Mr
     (∑k∈n3 (n+e+1),nT (ρ (az k))*nK^k):=by
   rw [c0,← e3,map_sum,map_sum]
   apply sum_congr rfl
   intro k _
   rw [ci,map_pow,b2,map_mul,Polynomial.aeval_C,Polynomial.aeval_X_pow,
     oc,smul_mul_assoc,one_mul]
 have c1:ρ.mapMatrix Iz=nX Mr
     (∑l∈n3 (n+e+1),nT (ρ (bz l))*nK^l):=by
   rw [c3,← e3,map_sum,map_sum]
   apply sum_congr rfl
   intro k _
   rw [ci,map_pow,b2,map_mul,Polynomial.aeval_C,Polynomial.aeval_X_pow,
     oc,smul_mul_assoc,one_mul]
 have hzero:ρ.mapMatrix (((S p:ℤ):ℤ_[p])• (1:Matrix (Fin 2) (Fin 2) ℤ_[p])-Fz*Iz)=0:=by
   ext i j
   rw [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.zero_apply,af,cz]
   exact (b1 i j).trans_lt h4
 have al:ρ.mapMatrix (Fz*Iz)=0:=by
   have h1:=hzero
   have hB:ρ ((S p:ℤ):ℤ_[p])=0:=by rw [map_intCast];exact hC
   rw [map_sub,ci,map_one,hB,zero_smul,zero_sub,neg_eq_zero] at h1
   exact h1
 rw [map_mul,b3,c1,← map_mul,cN,d0] at al
 have hdiv:=iX _ al
 have h0: (X^2-X-C 81: (ZMod p)[X])∣C (ρ (az e))*X^e* (1-X)^e*P^2:=by
   have :C (ρ (az e))*X^e*P* ((1-X)^e*P)=C (ρ (az e))*X^e* (1-X)^e*P^2:=by
     ring
   rwa [this] at hdiv
 have hA:=ko p hK hh (ρ (az e)) e4 e P h0
 have cL:nX Mr P=0:=by
   obtain ⟨q,hq⟩:=hA
   rw [hq,map_mul,cx,fZ,zero_mul]
 have hl:ρ.mapMatrix Fz=0:=by rw [b3,cN,map_mul,cL,mul_zero]
 have h7:ρ.mapMatrix Iz=0:=by rw [c1,d0,map_mul,cL,mul_zero]
 have hr:∀i j, ‖Fz i j‖ ≤ (p:ℝ)⁻¹:=by
   intro i j
   apply fw
   rw [← cz]
   have :=congrFun (congrFun hl i) j
   rwa [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.zero_apply] at this
 have hv:∀i j, ‖Iz i j‖ ≤ (p:ℝ)⁻¹:=by
   intro i j
   apply fw
   rw [← cz]
   have :=congrFun (congrFun h7 i) j
   rwa [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.zero_apply] at this
 have hn: ‖(Fz*Iz) 0 0‖ ≤ (p:ℝ)⁻¹^2:=by
   rw [nE,nG]
   refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ ?_)<;>rw [norm_mul,sq]<;>
     exact mul_le_mul (hr _ _) (hv _ _) (norm_nonneg _) ai
 have hS: ‖((S p:ℤ):ℤ_[p])‖ ≤ (p:ℝ)⁻¹^2:=by
   have e0: ((S p:ℤ):ℤ_[p])=(((S p:ℤ):ℤ_[p])• (1:Matrix (Fin 2) (Fin 2) ℤ_[p])-Fz*Iz) 0 0+
       (Fz*Iz) 0 0:=by
     simp [Matrix.sub_apply,Matrix.smul_apply]
   rw [e0]
   exact (PadicInt.nonarchimedean _ _).trans (max_le (b1 0 0) hn)
 have h2: ‖((S p:ℤ):ℤ_[p])‖ ≤ (p:ℝ)^ (-((2:ℕ):ℤ)):=by
   rwa [zpow_neg,zpow_natCast,← inv_pow]
 exact_mod_cast PadicInt.norm_int_le_pow_iff_dvd.mp h2
lemma kn (p:ℕ) [Fact p.Prime] (af:3<p) (hj:jacobiSym p 13=-jacobiSym (-1) p)
   (m:ℕ) (hm:p=2*m+1):p≠13∧ (-13:ZMod p)^m=-1:=by
 have a2:p≠13:=by
   rintro rfl
   norm_num at hj
 refine ⟨a2, ?_⟩
 have a1:Odd p:=⟨m,hm⟩
 have hrec:jacobiSym ((13:ℕ):ℤ) p=jacobiSym (p:ℤ) 13:=
   jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) a1
 have a3:jacobiSym (-1) p^2=1:=by
   apply jacobiSym.sq_one
   simp
 have a0:jacobiSym (-13) p=-1:=by
   rw [show (-13:ℤ)=-1*13 by norm_num,jacobiSym.mul_left]
   push_cast at hrec
   rw [hrec,hj]
   linear_combination-a3
 have hl:=legendreSym.eq_pow p (-13)
 rw [jacobiSym.legendreSym.to_jacobiSym,a0,show p/2=m by omega] at hl
 push_cast at hl
 exact hl.symm
lemma gN (p:ℕ) [Fact p.Prime] (c:ℕ) (hc:0<c):∃P:ℕ→ℚ_[p],P 0=1∧
   ∀k:ℕ,P (k+1)* (((k:ℚ_[p])+1)* (4* (k:ℚ_[p])+ (c:ℚ_[p])))=P k* (2*k+1)^2:=by
 refine ⟨fun k=>Nat.rec (1:ℚ_[p])
   (fun k x=>x* (2*k+1)^2/ (((k:ℚ_[p])+1)* (4* (k:ℚ_[p])+ (c:ℚ_[p])))) k,rfl,
   fun k=> ?_⟩
 dsimp only
 rw [div_mul_cancel₀]
 have : (((k+1)* (4*k+c):ℕ):ℚ_[p])≠0:=Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
 push_cast at this
 exact this
theorem l8 (p:ℕ) [Fact p.Prime] (a1:7≤p) (a2:p≠13) (m:ℕ) (hm:p=2*m+1)
   (cy: (-13:ZMod p)^m=-1): (p:ℤ)^2∣S p:=by
 obtain ⟨U,b1,hU⟩:∃U:ℕ→ℚ_[p],U 0=1∧∀j:ℕ,
     U (j+1)* (((j:ℚ_[p])+1)* (4*j+3)* (4*j+5))=U j* (2* (2*j+1)^3):=by
   refine ⟨fun j=>Nat.rec (1:ℚ_[p])
     (fun j x=>x* (2* (2*j+1)^3)/ (((j:ℚ_[p])+1)* (4*j+3)* (4*j+5))) j,rfl,
     fun j=> ?_⟩
   dsimp only
   rw [div_mul_cancel₀]
   have : (((j+1)* (4*j+3)* (4*j+5):ℕ):ℚ_[p])≠0:=Nat.cast_ne_zero.mpr (by positivity)
   push_cast at this
   exact this
 obtain ⟨A,af,a3⟩:=gN p 5 (by norm_num)
 obtain ⟨B,al,ai⟩:=gN p 3 (by norm_num)
 have hA:∀k:ℕ,A (k+1)* (((k:ℚ_[p])+1)* (4*k+5))=A k* (2*k+1)^2:=by
   intro k;have :=a3 k;push_cast at this;exact this
 have hB:∀k:ℕ,B (k+1)* (((k:ℚ_[p])+1)* (4*k+3))=B k* (2*k+1)^2:=by
   intro k;have :=ai k;push_cast at this;exact this
 have cx:=jS U A B b1 hU af hA al hB
 have c0:=kw p a1 m hm U b1 hU
 have d0:=(lO p a1 m hm U b1 hU).1
 have cL:=lz p a1 m hm A B af hA al hB
 have ch:=kv p a1 m hm U A B c0 d0 cL cx _ rfl
 obtain ⟨s,hs⟩:=IsAlgClosed.exists_pow_nat_eq (13:AlgebraicClosure (ZMod p)) (by norm_num :0<2)
 have cI: (-13:AlgebraicClosure (ZMod p))^m=-1:=by
   have :=congrArg (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) cy
   rw [map_pow,map_neg,map_neg,map_one,map_ofNat] at this
   exact this
 have hH:=iP p a1 a2 m hm cI s hs
   (fun a0 c N D hc hD hW d1=>jx p a1 m hm a0 c hc N D hD hW d1)
 have cN:=kM p a1 a2 m hm U b1 hU c0
 have c1:=kx p a1 a2 m hm s hs ll
 rw [← cN,hH] at c1
 have c3: ((S p:ℤ):ZMod p)=0:=by
   have :algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((S p:ℤ):ZMod p)=0:=by
     rw [c1];ring
   exact (map_eq_zero_iff _ (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective).mp this
 rcases Nat.even_or_odd m with ⟨n,hn⟩ | ⟨n,hn⟩
 · have hp:p=4*n+1:=by omega
   have nF:=dX p a1 m hm 5 (n-1) (by norm_num) (by omega) A af a3
   have nI:=dY p a1 m hm 3 (3*n) (by norm_num) (by omega) B al ai
   refine gk p a1 a2 m n n 5 3 hm (by omega) A B a3 al ai ?_ ?_ nI.1 ?_ c3 _ rfl ch
   · intro k hk;exact nF.1 k (by omega)
   · intro k d2 b3;exact nF.2.1 k (by omega) b3
   · intro a b ha hz bz b2 hb
     exact gc p a1 n n 5 (Or.inl ⟨hp,rfl,rfl⟩) (fun n e=>gm (F:=ZMod p) n e)
       a b ha hz bz b2 hb
 · have hp:p=4*n+3:=by omega
   have nF:=dX p a1 m hm 3 n (by norm_num) (by omega) B al ai
   have nI:=dY p a1 m hm 5 (3*n+1) (by norm_num) (by omega) A af a3
   have cF: (∑k∈n3 (m+1),((p:ℚ_[p])*B k)• (!![0,81;1,1]:Matrix (Fin 2) (Fin 2) ℚ_[p])^k)*
       (∑l∈n3 (m+1),A l• (!![0,81;1,1]:Matrix (Fin 2) (Fin 2) ℚ_[p])^l)=
       (∑k∈n3 (m+1),((p:ℚ_[p])*A k)• (!![0,81;1,1]:Matrix (Fin 2) (Fin 2) ℚ_[p])^k)*
       (∑l∈n3 (m+1),B l• (!![0,81;1,1]:Matrix (Fin 2) (Fin 2) ℚ_[p])^l):=by
     rw [Finset.sum_mul_sum,Finset.sum_mul_sum,Finset.sum_comm]
     apply n8 rfl;intro k _;apply n8 rfl;intro l _
     rw [smul_mul_smul,smul_mul_smul,← pow_add,← pow_add,add_comm l k]
     congr 1;ring
   refine gk p a1 a2 m n (n+1) 3 5 hm (by omega) B A ai af a3 ?_ ?_ nI.1 ?_ c3 _ rfl
     (by rw [cF];exact ch)
   · intro k hk;exact nF.1 k (by omega)
   · intro k d2 b3;exact nF.2.1 k (by omega) b3
   · intro a b ha hz bz b2 hb
     exact gc p a1 n (n+1) 3 (Or.inr ⟨hp,rfl,rfl⟩) (fun n e=>gm (F:=ZMod p) n e)
       a b ha hz bz b2 hb
lemma ly: (5:ℤ)^2∣S 5:=by
 have hS:S 5=3719525:=by
   unfold S a
   simp only [n6,Finset.sum_range_zero]
   norm_num [Nat.choose]
 rw [hS];norm_num
theorem lT:∀p:ℕ,p.Prime → 3<p → jacobiSym p 13=-jacobiSym (-1) p →
   S p≡0 [ZMOD (p:ℤ)^2]:=by
 intro p a0 a3 hj
 rw [Int.modEq_zero_iff_dvd]
 by_cases h5:p=5
 · subst h5
   exact_mod_cast ly
 obtain ⟨m,hm⟩:=a0.odd_of_ne_two (by omega)
 have :=Fact.mk a0
 have af:7≤p:=by omega
 obtain ⟨a2,a1⟩:=kn p a3 hj m hm
 exact l8 p af a2 m hm a1
end t3as
def H1:Prop:=
 ∀p:ℕ,p.Prime → p≠2 → jacobiSym p 13=1 → jacobiSym (-1) p=1 →
   ∀x y:ℤ,(p:ℤ)=x^2+13*y^2 → S p≡4*x^2-2*p [ZMOD (p:ℤ)^2]
def H2:Prop:=
 ∀p:ℕ,p.Prime → p≠2 → jacobiSym p 13=-1 → jacobiSym (-1) p=-1 →
   ∀x y:ℤ,2* (p:ℤ)=x^2+13*y^2 → S p≡2*x^2-2*p [ZMOD (p:ℤ)^2]
theorem main:H1 → H2 → type_of%@OMA.S_oeis_a179536.main:=by
 intro h1 h2
 exact ⟨h1,h2,lT,lU gI,lV⟩
end OMA.ej
end
section
namespace OMA
section Combinatorics
open Finset Nat
private abbrev R2 (p:ℕ):=ZMod (p^2)
private def red (p:ℕ):R2 p →+*ZMod p:=
 ZMod.castHom (dvd_pow_self p (by decide)) _
private lemma b6 (p:ℕ): (p:R2 p)^2=0:=by
 rw [← Nat.cast_pow,o4]
private lemma bO {p:ℕ} (hp:p.Prime) {x:R2 p} (hx:red p x≠0):IsUnit x:=by
 have :NeZero (p^2):=⟨pow_ne_zero _ hp.ne_zero⟩
 rw [← ZMod.natCast_zmod_val x,ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)]
 intro hd
 apply hx
 conv_lhs=>rw [← ZMod.natCast_zmod_val x]
 rw [map_natCast,ob]
 exact hd
private lemma aZ {p:ℕ} (hp:p.Prime) {n:ℕ} (hn:0<n) (a0:n<p):
   IsUnit (n:R2 p):=by
 apply bO hp
 rw [map_natCast]
 intro hz
 exact Nat.not_dvd_of_pos_of_lt hn a0 ((ob n p).mp hz)
private lemma convolution (m k N:ℕ):
   ∑i∈range (N+1),(i+m).choose m* (N-i+k).choose k=
     (N+m+k+1).choose (m+k+1):=by
 induction k generalizing N with
 | zero=>simpa using Nat.sum_range_add_choose N m
 | succ k ih=>
   induction N with
   | zero=>simp [Nat.add_assoc]
   | succ N jh=>
     rw [sum_range_succ]
     have eq (i:ℕ) (hi:i∈range (N+1)):
         (N+1-i+ (k+1)).choose (k+1)=
           (N-i+ (k+1)).choose (k+1)+ (N+1-i+k).choose k:=by
       rw [show N+1-i+ (k+1)=(N+1-i+k)+1 by omega,
         Nat.choose_succ_succ',add_comm]
       congr 2
       simp only [mem_range] at hi
       omega
     rw [sum_congr rfl (show ∀i∈range (N+1),
         (i+m).choose m* (N+1-i+ (k+1)).choose (k+1)=
           (i+m).choose m* (N-i+ (k+1)).choose (k+1)+
           (i+m).choose m* (N+1-i+k).choose k from fun i hi=>by rw [eq i hi,mul_add])]
     simp only [Nat.sub_self,Nat.zero_add,Nat.choose_self,mul_one]
     rw [sum_add_distrib,jh,add_assoc]
     have hh:=ih (N+1)
     rw [sum_range_succ] at hh
     simp only [Nat.sub_self,Nat.zero_add,Nat.choose_self,mul_one] at hh
     rw [hh]
     rw [show N+1+m+ (k+1)+1=(N+m+ (k+1)+1)+1 by omega,
       show m+ (k+1)+1=(m+k+1)+1 by omega,Nat.choose_succ_succ',add_comm]
     congr 1
     · congr 1;omega
private lemma df {R:Type*} [CommRing R] {n m:ℕ} (hm:m≤n):
   (m.factorial:R)* (n.choose m:R)=∏i∈range m,((n:R)- (i:R)):=by
 rw [← oa,← Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_prod_range,
   Nat.cast_prod]
 exact prod_congr rfl fun i hi=>Nat.cast_sub (by have :=mem_range.mp hi;omega)
private lemma iV (p m n:ℕ) (hp:p.Prime) (hm:m<p)
   (hn:n∈Ico m p) (he:Even m):
   (n.choose m:ZMod p)=((p+m-1-n).choose m:ZMod p):=by
 have a2:=mem_Ico.mp hn
 have a1:IsUnit (m.factorial:ZMod p):=by
   have h:=ZMod.coe_mul_inv_eq_one m.factorial (hp.coprime_factorial_of_lt hm).symm
   exact ⟨⟨_,_,h,by rw [mul_comm];exact h⟩,rfl⟩
 apply a1.mul_left_cancel
 rw [df a2.1,df (by omega)]
 rw [← prod_range_reflect (fun i=> ((n:ZMod p)- (i:ZMod p))) m]
 have a0: (∏i∈range m,-((n:ZMod p)- (↑(m-1-i):ZMod p)))=
     ∏i∈range m,((n:ZMod p)- (↑(m-1-i):ZMod p)):=by
   rw [prod_neg,card_range,he.neg_one_pow,one_mul]
 rw [← a0]
 apply prod_congr rfl
 intro i hi
 have a3:=mem_range.mp hi
 push_cast [show i≤ m-1 by omega,show 1≤ m by omega,
   show n≤p+m-1 by omega,show 1≤p+m by omega]
 rw [o4]
 ring
private lemma iE (p m:ℕ) (hp:p.Prime) (a3:2<p) (hm:m<p)
   (he:Even m):
   (∑n∈range p,(n.choose m:R2 p)^2)=((p+m).choose (2*m+1):ℕ):=by
 let b (n:ℕ):R2 p:=n.choose m
 let r (n:ℕ):=p+m-1-n
 have hr:∀n∈Ico m p,r n∈Ico m p:=by
   intro n hn;simp only [mem_Ico,r] at *;omega
 have a0:∀n∈Ico m p,r (r n)=n:=by
   intro n hn;simp only [mem_Ico,r] at *;omega
 have af (n:ℕ) (hn:n∈Ico m p): (b n-b (r n))^2=0:=by
   have h:=iV p m n hp hm hn he
   have a1: (p:ℤ)∣ (n.choose m:ℤ)- ((r n).choose m:ℤ):=by
     apply (nc _ _).mp
     push_cast
     exact sub_eq_zero.mpr h
   obtain ⟨d,hd⟩:=a1
   have hx:b n-b (r n)=(p:R2 p)* (d:R2 p):=by
     dsimp [b]
     simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
       congrArg (fun x:ℤ=> (x:R2 p)) hd
   rw [hx,mul_pow,b6,zero_mul]
 have hsum: (∑n∈Ico m p,b (r n)^2)=∑n∈Ico m p,b n^2:=
   sum_nbij' r r hr hr a0 a0 (fun _ _=>rfl)
 have hb: (∑n∈range p,b n^2)=∑n∈Ico m p,b n^2:=by
   symm
   apply sum_subset
   · intro n hn;exact mem_range.mpr (mem_Ico.mp hn).2
   · intro n hn a2
     have h:n< m:=by simpa [mem_Ico,mem_range.mp hn] using a2
     simp [b,nw h]
 have hc: (∑n∈Ico m p,b n*b (r n))=((p+m).choose (2*m+1):R2 p):=by
   rw [sum_Ico_eq_sum_range]
   have hlen:p-m=(p-m-1)+1:=by omega
   rw [hlen]
   have eq (i:ℕ) (hi:i∈range (p-m-1+1)):r (m+i)=(p-m-1)-i+m:=by
     simp only [r,mem_range] at *;omega
   rw [sum_congr rfl (fun i hi=>show b (m+i)*b (r (m+i))=
     ((m+i).choose m* (p-m-1-i+m).choose m:ℕ) by simp [b,eq i hi]),← Nat.cast_sum]
   rw [show (∑x∈range (p-m-1+1),(m+x).choose m*
         (p-m-1-x+m).choose m)=
         ((p-m-1)+m+m+1).choose (m+m+1) from by
     simpa only [add_comm m] using convolution m m (p-m-1)]
   congr 2<;>omega
 change (∑n∈range p,b n^2)=_
 rw [hb,← hc]
 have ht:=sum_congr rfl af
 simp only [sum_const_zero] at ht
 have exp (n:ℕ): (b n-b (r n))^2=b n^2+b (r n)^2-2* (b n*b (r n)):=by ring
 simp_rw [exp,sum_sub_distrib,sum_add_distrib,← mul_sum,hsum,← two_mul] at ht
 apply (aZ hp (by decide :0<2) a3).mul_left_cancel
 exact sub_eq_zero.mp ht
private lemma collapse (p:ℕ) (hp:p.Prime) (a3:2<p):
   (∑n∈range p,(S_oeis_a179536.a n:R2 p))=
     ∑k∈range ((p-1)/2+1),(-324:R2 p)^k*
       ((2*k).choose k:R2 p)^2* ((p+2*k).choose (4*k+1):ℕ):=by
 let h:=(p-1)/2+1
 have ha (n:ℕ) (hn:n<p):
     (S_oeis_a179536.a n:R2 p)=
       ∑k∈range h,(-324:R2 p)^k* ((2*k).choose k:R2 p)^2*
         (n.choose (2*k):R2 p)^2:=by
   simp only [S_oeis_a179536.a,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,
     Int.cast_ofNat,Int.cast_natCast]
   have he (k:ℕ):
       (n.choose k:R2 p)^2* ((n-k).choose k:R2 p)^2* (-324:R2 p)^k=
         (-324:R2 p)^k* ((2*k).choose k:R2 p)^2* (n.choose (2*k):R2 p)^2:=by
     have hx:=Nat.choose_mul (n:=n) (k:=2*k) (s:=k) (by omega)
     rw [show 2*k-k=k by omega] at hx
     have a2:=congrArg (fun x:ℕ=> (x:R2 p)) hx
     simp only [oa] at a2
     linear_combination ((-324:R2 p)^k* ((n.choose (2*k):R2 p)* ((2*k).choose k:R2 p)+
       (n.choose k:R2 p)* ((n-k).choose k:R2 p)))* (-a2)
   simp_rw [he]
   rcases le_total (n+1) h with hh | hh
   · apply sum_subset (range_mono hh)
     intro k hk a0
     have a1:n<2*k:=by simp only [mem_range,not_lt] at a0;omega
     simp [nw a1]
   · symm
     apply sum_subset (range_mono hh)
     intro k hk a0
     have a1:n<2*k:=by dsimp [h] at a0;simp only [mem_range,not_lt] at a0;omega
     simp [nw a1]
 rw [sum_congr rfl (fun n hn=>ha n (mem_range.mp hn)),sum_comm]
 apply sum_congr rfl
 intro k hk
 change k∈range h at hk
 rw [← mul_sum,iE p (2*k) hp a3 (by
   dsimp [h] at hk;simp only [mem_range] at hk;omega) ⟨k,by omega⟩]
 congr 3
 omega
private def aw (p h j:ℕ):R2 p:=
 if j≤h then ((2* (h-j)).choose (h-j):R2 p)^2* ((p+2* (h-j)).choose (2*j):ℕ)
 else 0
private lemma eZ {p h:ℕ} (hp:p.Prime) (a1:2<p) (ai:3<p) (hh:p=2*h+1):
   (∑n∈range p,(S_oeis_a179536.a n:R2 p))=
     (-324:R2 p)^h*∑j∈range (h+1),aw p h j* ((-324:R2 p)⁻¹)^j:=by
 rw [collapse p hp a1,show (p-1)/2=h by omega]
 rw [← sum_range_reflect (fun k=> (-324:R2 p)^k* ((2*k).choose k:R2 p)^2*
   ((p+2*k).choose (4*k+1):ℕ)) (h+1),mul_sum]
 have al:IsUnit (-324:R2 p):=by
   have h2:IsUnit (2:R2 p):=aZ hp (by decide :0<2) a1
   have h3:IsUnit (3:R2 p):=aZ hp (by decide :0<3) ai
   rw [show (-324:R2 p)=-(2^2*3^4) by norm_num]
   exact ((h2.pow 2).mul (h3.pow 4)).neg
 have a2: (-324:R2 p)* (-324:R2 p)⁻¹=1:=ZMod.mul_inv_of_unit _ al
 apply sum_congr rfl
 intro j hj
 have a0:j≤h:=by simp only [mem_range] at hj;omega
 have a3:h+1-1-j=h-j:=by omega
 rw [a3,aw,if_pos a0]
 have af: (p+2* (h-j)).choose (4* (h-j)+1)=(p+2* (h-j)).choose (2*j):=by
   rw [← Nat.choose_symm (by omega :4* (h-j)+1≤p+2* (h-j))]
   congr 1
   omega
 rw [af]
 have hpow: (-324:R2 p)^h* ((-324:R2 p)⁻¹)^j=(-324:R2 p)^ (h-j):=by
   calc
     (-324:R2 p)^h* ((-324:R2 p)⁻¹)^j
         =(-324:R2 p)^ ((h-j)+j)* ((-324:R2 p)⁻¹)^j:=by rw [Nat.sub_add_cancel a0]
     _=(-324:R2 p)^ (h-j)* ((-324:R2 p)* (-324:R2 p)⁻¹)^j:=by
         rw [pow_add,mul_assoc,← mul_pow]
     _=(-324:R2 p)^ (h-j):=by rw [a2,one_pow,mul_one]
 linear_combination ((2* (h-j)).choose (h-j):R2 p)^2*
   ((p+2* (h-j)).choose (2*j):R2 p)* (-hpow)
private lemma jK (u w:ℕ):
   (u+w+2).choose (u+2)* ((u+1)* (u+2)* (u+w+4)* (u+w+3))=
     (u+w+4).choose u* ((w+4)* (w+3)* (w+2)* (w+1)):=by
 have h1:=Nat.choose_mul_factorial_mul_factorial (show u+2≤u+w+2 by omega)
 have h2:=Nat.choose_mul_factorial_mul_factorial (show u≤u+w+4 by omega)
 rw [show u+w+2- (u+2)=w by omega,nY,nY u] at h1
 rw [show u+w+4-u=w+4 by omega,nY (w+3),nY (w+2),
   nY (w+1),nY w,
   nY (u+w+3),nY (u+w+2),← h1] at h2
 have he: (u+w+2).choose (u+2)* ((u+1)* (u+2)* (u+w+4)* (u+w+3))*
     (u.factorial*w.factorial)=
     (u+w+4).choose u* ((w+4)* (w+3)* (w+2)* (w+1))* (u.factorial*w.factorial):=by
   convert h2.symm using 1<;>ring
 exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) he
private def aX (p:ℕ):R2 p:=(2:R2 p)⁻¹
private lemma gC {p:ℕ} (hp:p.Prime) (a0:2<p):2*aX p=1:=
 ZMod.mul_inv_of_unit _ (aZ hp (by decide :0<2) a0)
private lemma iz {p h:ℕ} (hp:p.Prime) (a2:2<p) (hh:p=2*h+1)
   (j:ℕ) (_hj:j+1<p):
   ((j:R2 p)+1)* ((j:R2 p)+1- (p:R2 p)*aX p)* ((j:R2 p)+1- (p:R2 p))*
       aw p h (j+1)=
     ((j:R2 p)+ (1-2* (p:R2 p))*aX p^2)*
       ((j:R2 p)+ (3-2* (p:R2 p))*aX p^2)*
       ((j:R2 p)- (h:R2 p))*aw p h j:=by
 have hi:=gC hp a2
 have hP: (p:R2 p)=2* (h:R2 p)+1:=by
   simpa only [Nat.cast_add,oa,o8,nV] using
     congrArg (fun n:ℕ=> (n:R2 p)) hh
 rcases lt_trichotomy j h with b1 | rfl | b1
 · rw [aw,if_pos (by omega :j+1≤h),aw,if_pos (by omega :j≤h)]
   let J:R2 p:=j
   let P:R2 p:=p
   let v:R2 p:=2*J+1
   let w:R2 p:=v+1
   let A:R2 p:=(2* (h-j-1)).choose (h-j-1)
   let B:R2 p:=(2* (h-j)).choose (h-j)
   let D:R2 p:=(p+2* (h-j-1)).choose (2* (j+1))
   let E:R2 p:=(p+2* (h-j)).choose (2*j)
   have hC:4* (P-w)*A=(P-v)*B:=by
     have he:=nk (h-j-1)
     rw [show h-j-1+1=h-j by omega] at he
     have a0:=congrArg (fun n:ℕ=> (n:R2 p)) he
     simp only [n2,oa,Nat.cast_add,Nat.cast_sub (by omega :j≤h),
       Nat.cast_sub (by omega :1≤h-j),nV,o8] at a0
     change ((h:R2 p)-J)*B=2* (2* ((h:R2 p)-J-1)+1)*A at a0
     dsimp [w,v]
     linear_combination-2*a0+ ((4*A)-B)*hP
   let z:=p+2* (h-j)-2*j-4
   have hD:D* (v*w* (2*P-v)* (2*P-w))=
       E* ((2*P-4*J-1)* (2*P-4*J-3)*4* (P-v)* (P-w)):=by
     have he:=jK (2*j) z
     have hz:2*j+z+2=p+2* (h-j-1):=by dsimp [z];omega
     have bz:2*j+z+4=p+2* (h-j):=by dsimp [z];omega
     have ai:2*j+z+3=p+2* (h-j)-1:=by dsimp [z];omega
     rw [hz,bz,ai] at he
     have a0:=congrArg (fun n:ℕ=> (n:R2 p)) he
     have a3: (z:R2 p)=P+2* ((h:R2 p)-J)-2*J-4:=by
       dsimp [z,P,J]
       push_cast [show 2*j≤p+2* (h-j) by omega,show 4≤p+2* (h-j)-2*j by omega,
         show j≤h by omega]
       ring
     simp only [oa,Nat.cast_add,nV,o8,
       show 2*j+2=2* (j+1) by omega,Nat.cast_sub (by omega :1≤p+2* (h-j)),
       Nat.cast_sub (by omega :j≤h),a3] at a0
     change D* ((2*J+1)* (2* (J+1))* (P+2* ((h:R2 p)-J))*
         (P+2* ((h:R2 p)-J)-1))=
       E* ((P+2* ((h:R2 p)-J)-2*J-4+4)*
         (P+2* ((h:R2 p)-J)-2*J-4+3)*
         (P+2* ((h:R2 p)-J)-2*J-4+2)*
         (P+2* ((h:R2 p)-J)-2*J-4+1)) at a0
     dsimp [w,v]
     have hr (X:R2 p):2* ((h:R2 p)-X)=P-1-2*X:=by linear_combination-hP
     rw [hr J] at a0
     linear_combination a0
   have :Fact p.Prime:=⟨hp⟩
   have hv:IsUnit v:=by
     dsimp [v,J]
     simpa only [Nat.cast_add,oa,o8,nV] using
       aZ hp (by omega :0<2*j+1) (by omega :2*j+1<p)
   have a1:red p P=0:=(map_natCast (red p) p).trans (o4 p)
   have hu:IsUnit (2*P-v):=by
     apply bO hp
     rw [map_sub,map_mul,a1,mul_zero,zero_sub,neg_ne_zero]
     exact (hv.map (red p)).ne_zero
   have hw:IsUnit (P-w):=by
     apply bO hp
     have b3:IsUnit w:=by
       dsimp [w,v,J]
       simpa only [Nat.cast_add,oa,o8,nV] using
         aZ hp (by omega :0<2*j+1+1) (by omega :2*j+1+1<p)
     rw [map_sub,a1,zero_sub,neg_ne_zero]
     exact (b3.map (red p)).ne_zero
   have b2: (P-v)^2=-(v* (2*P-v)):=by
     have hz:P^2=0:=b6 p
     linear_combination hz
   have hrec:4* (P-w)*w* (2*P-w)* (A^2*D)=
       (v-P)* (2*P-4*J-1)* (2*P-4*J-3)* (B^2*E):=by
     apply (hv.mul hu).mul_left_cancel
     apply hw.mul_left_cancel
     have al: (4* (P-w)*A)^2=((P-v)*B)^2:=congrArg (fun x:R2 p=>x^2) hC
     linear_combination (4*A^2* (P-w)^2)*hD+
       (E* (2*P-4*J-1)* (2*P-4*J-3)* (P-v)* (P-w))* (al+B^2*b2)
   have k1:2* (J+1)=w:=by dsimp [w,v];ring
   have k2:2* (J+1-P*aX p)=w-P:=by linear_combination k1-P*hi
   have k3:2* (J+1-P)=w-2*P:=by linear_combination k1
   have k4:4* (J+ (1-2*P)*aX p^2)=4*J+1-2*P:=by
     linear_combination (1-2*P)* (2*aX p+1)*hi
   have k5:4* (J+ (3-2*P)*aX p^2)=4*J+3-2*P:=by
     linear_combination (3-2*P)* (2*aX p+1)*hi
   have k6:2* (J- (h:R2 p))=v-P:=by dsimp [v];linear_combination hP
   have af:h- (j+1)=h-j-1:=by omega
   rw [af]
   change (J+1)* (J+1-P*aX p)* (J+1-P)* (A^2*D)=
     (J+ (1-2*P)*aX p^2)* (J+ (3-2*P)*aX p^2)*
       (J- (h:R2 p))* (B^2*E)
   apply ((aZ hp (by decide :0<2) a2).pow 5).mul_left_cancel
   calc
     _=4* (2* (J+1))* (2* (J+1-P*aX p))* (2* (J+1-P))* (A^2*D):=by ring
     _=(4* (J+ (1-2*P)*aX p^2))* (4* (J+ (3-2*P)*aX p^2))*
         (2* (J- (h:R2 p)))* (B^2*E):=by
       rw [k1,k2,k3,k4,k5,k6]
       linear_combination hrec
     _=_:=by ring
 · rw [aw,if_neg (by omega :¬j+1≤j)]
   ring
 · rw [aw,if_neg (by omega :¬j+1≤h),aw,if_neg (by omega :¬j≤h)]
   ring
private lemma kH {p h:ℕ} (hp:p.Prime) (al:2<p) (hh:p=2*h+1):
   ((2*h).choose h:R2 p)^2=(16:R2 p)^ (p-1):=by
 have :Fact p.Prime:=⟨hp⟩
 have h1:∀k∈Ico 1 p,
     ((p.choose k:R2 p))=(p:R2 p)* (-1:R2 p)^ (k-1)* (k:R2 p)⁻¹:=by
   intro k hk
   have a0:=mem_Ico.mp hk
   have c1:IsUnit (k:R2 p):=aZ hp a0.1 a0.2
   have hmul:k*p.choose k=p* (p-1).choose (k-1):=by
     have :=Nat.add_one_mul_choose_eq (p-1) (k-1)
     rw [show p-1+1=p by omega,show k-1+1=k by omega] at this
     linarith
   have h9: ((p-1).choose (k-1):ZMod p)=(-1:ZMod p)^ (k-1):=by
     have a3:IsUnit ((k-1).factorial:ZMod p):=by
       have h:=ZMod.coe_mul_inv_eq_one (k-1).factorial
         (hp.coprime_factorial_of_lt (by omega)).symm
       exact ⟨⟨_,_,h,by rw [mul_comm];exact h⟩,rfl⟩
     apply a3.mul_left_cancel
     rw [df (by omega :k-1≤p-1)]
     rw [Nat.factorial_eq_prod_range_add_one (k-1),Nat.cast_prod]
     have af: (∏x∈range (k-1),((x+1:ℕ):ZMod p))* (-1:ZMod p)^ (k-1)=
         ∏x∈range (k-1),-((x:ZMod p)+1):=by
       rw [prod_neg,card_range,mul_comm]
       congr 1
       exact prod_congr rfl fun i _=>by push_cast;ring
     rw [af]
     apply prod_congr rfl
     intro i hi
     push_cast [show 1≤p by omega]
     rw [o4]
     ring
   have a1: (p:ℤ)∣ ((p-1).choose (k-1):ℤ)- (-1:ℤ)^ (k-1):=by
     apply (nc _ _).mp
     push_cast
     exact sub_eq_zero.mpr h9
   obtain ⟨d,hd⟩:=a1
   have eN: (p:R2 p)* ((p-1).choose (k-1):R2 p)=
       (p:R2 p)* (-1:R2 p)^ (k-1):=by
     have hcast:=congrArg (fun x:ℤ=> (x:R2 p)) hd
     push_cast at hcast
     linear_combination (p:R2 p)*hcast+ (d:R2 p)*b6 p
   apply c1.mul_left_cancel
   rw [← mul_assoc,mul_comm (k:R2 p) ((p:R2 p)* (-1:R2 p)^ (k-1)),mul_assoc,
     ZMod.mul_inv_of_unit _ c1,mul_one,← eN]
   have d2:=congrArg (fun n:ℕ=> (n:R2 p)) hmul
   simpa only [oa] using d2
 have h4: (2:R2 p)^p-2=
     (p:R2 p)*∑k∈Ico 1 p,(-1:R2 p)^ (k-1)* (k:R2 p)⁻¹:=by
   have e4: (2:ℕ)^p=∑k∈range (p+1),p.choose k:=by
     simpa using (Nat.sum_range_choose p).symm
   have a2:∑k∈range (p+1),p.choose k=2+∑k∈Ico 1 p,p.choose k:=by
     rw [sum_range_succ,Nat.choose_self,sum_range_eq_add_Ico _ (by omega :0<p),
       Nat.choose_zero_right]
     ring
   have hcast: (2:R2 p)^p-2=∑k∈Ico 1 p,(p.choose k:R2 p):=by
     have :=congrArg (fun n:ℕ=> (n:R2 p)) (e4.trans a2)
     push_cast at this
     linear_combination this
   rw [hcast,sum_congr rfl h1,mul_sum]
   exact sum_congr rfl fun k _=>by ring
 have c3: (∑k∈Ico 1 p,(k:ZMod p)⁻¹)=0:=by
   have b1: (∑k∈Ico 1 p,(k:ZMod p)⁻¹)=∑k∈Ico 1 p,((p-k:ℕ):ZMod p)⁻¹:=by
     refine sum_nbij' (fun k=>p-k) (fun k=>p-k) ?_ ?_ ?_ ?_ ?_
     · intro k hk;simp only [mem_Ico] at *;omega
     · intro k hk;simp only [mem_Ico] at *;omega
     · intro k hk;simp only [mem_Ico] at *;omega
     · intro k hk;simp only [mem_Ico] at *;omega
     · intro k hk;simp only [mem_Ico] at hk;congr 2;omega
   have af:∀k∈Ico 1 p,((p-k:ℕ):ZMod p)⁻¹=-(k:ZMod p)⁻¹:=by
     intro k hk
     have a0:=mem_Ico.mp hk
     rw [Nat.cast_sub (by omega :k≤p),o4,zero_sub,inv_neg]
   rw [sum_congr rfl af,sum_neg_distrib] at b1
   have ai: (2:ZMod p)≠0:=by
     intro h0
     exact Nat.not_dvd_of_pos_of_lt (by decide :0<2) al ((ob 2 p).mp h0)
   have h5: (2:ZMod p)*∑k∈Ico 1 p,(k:ZMod p)⁻¹=0:=by linear_combination b1
   exact (mul_eq_zero.mp h5).resolve_left ai
 have cx: (∑k∈Ico 1 p,(-1:ZMod p)^ (k-1)* (k:ZMod p)⁻¹)=
     -∑m∈Ico 1 (h+1),(m:ZMod p)⁻¹:=by
   have a2:∑k∈Ico 1 p,(-1:ZMod p)^ (k-1)* (k:ZMod p)⁻¹=
       (∑k∈Ico 1 p,(k:ZMod p)⁻¹)-
         2*∑m∈Ico 1 (h+1),((2*m:ℕ):ZMod p)⁻¹:=by
     have h6:∑k∈Ico 1 p,((-1:ZMod p)^ (k-1)-1)* (k:ZMod p)⁻¹=
         -2*∑m∈Ico 1 (h+1),((2*m:ℕ):ZMod p)⁻¹:=by
       rw [mul_sum]
       have gK: (Ico 1 (h+1)).image (2* ·)⊆Ico 1 p:=by
         intro x hx
         rcases mem_image.mp hx with ⟨m,hm,rfl⟩
         simp only [mem_Ico] at hm⊢;omega
       rw [← sum_subset gK]
       · rw [sum_image (fun a _ b _ hab=>by omega)]
         apply sum_congr rfl
         intro m hm
         have b3:=mem_Ico.mp hm
         have hpow: (-1:ZMod p)^ (2*m-1)=-1:=by
           have f3:Odd (2*m-1):=⟨m-1,by omega⟩
           exact f3.neg_one_pow
         rw [hpow];ring
       · intro k hk hnot
         simp only [mem_Ico] at hk
         rcases Nat.even_or_odd k with ⟨m,rfl⟩ | ⟨m,rfl⟩
         · exfalso;apply hnot
           exact mem_image.mpr ⟨m,mem_Ico.mpr (by omega),by omega⟩
         · have hpow: (-1:ZMod p)^ (2*m+1-1)=1:=by
             rw [show 2*m+1-1=2*m by omega,pow_mul];norm_num
           rw [hpow];ring
     have f2:∑k∈Ico 1 p,((-1:ZMod p)^ (k-1)-1)* (k:ZMod p)⁻¹=
         (∑k∈Ico 1 p,(-1:ZMod p)^ (k-1)* (k:ZMod p)⁻¹)-
           ∑k∈Ico 1 p,(k:ZMod p)⁻¹:=by
       rw [← sum_sub_distrib]
       exact sum_congr rfl fun k _=>by ring
     linear_combination h6-f2
   rw [a2,c3,zero_sub]
   rw [mul_sum]
   have ai: (2:ZMod p)≠0:=by
     intro h0
     exact Nat.not_dvd_of_pos_of_lt (by decide :0<2) al ((ob 2 p).mp h0)
   congr 1
   apply sum_congr rfl
   intro m _
   push_cast
   rw [mul_inv,← mul_assoc,mul_inv_cancel₀ ai,one_mul]
 have hlift: (p:R2 p)*∑k∈Ico 1 p,(-1:R2 p)^ (k-1)* (k:R2 p)⁻¹=
     -(p:R2 p)*∑m∈Ico 1 (h+1),(m:R2 p)⁻¹:=by
   have cI:red p ((∑k∈Ico 1 p,(-1:R2 p)^ (k-1)* (k:R2 p)⁻¹)+
       ∑m∈Ico 1 (h+1),(m:R2 p)⁻¹)=0:=by
     rw [map_add,map_sum,map_sum]
     have hinv:∀n:ℕ,0<n → n<p → red p ((n:R2 p)⁻¹)=(n:ZMod p)⁻¹:=by
       intro n hn bz
       have hu:IsUnit (n:R2 p):=aZ hp hn bz
       have c0: (n:ZMod p)≠0:=by
         intro h0;exact Nat.not_dvd_of_pos_of_lt hn bz ((ob n p).mp h0)
       apply mul_left_cancel₀ c0
       rw [mul_inv_cancel₀ c0,← map_natCast (red p),← map_mul,
         ZMod.mul_inv_of_unit _ hu,map_one]
     have s1:∑k∈Ico 1 p,red p ((-1:R2 p)^ (k-1)* (k:R2 p)⁻¹)=
         ∑k∈Ico 1 p,(-1:ZMod p)^ (k-1)* (k:ZMod p)⁻¹:=by
       apply sum_congr rfl
       intro k hk
       have a0:=mem_Ico.mp hk
       rw [map_mul,map_pow,map_neg,map_one,hinv k a0.1 a0.2]
     have s2:∑m∈Ico 1 (h+1),red p ((m:R2 p)⁻¹)=
         ∑m∈Ico 1 (h+1),(m:ZMod p)⁻¹:=by
       apply sum_congr rfl
       intro m hm
       have b3:=mem_Ico.mp hm
       exact hinv m b3.1 (by omega)
     rw [s1,s2,cx,neg_add_cancel]
   have :NeZero (p^2):=⟨pow_ne_zero _ hp.ne_zero⟩
   set S:=(∑k∈Ico 1 p,(-1:R2 p)^ (k-1)* (k:R2 p)⁻¹)+
       ∑m∈Ico 1 (h+1),(m:R2 p)⁻¹
   have a1:p∣S.val:=by
     rw [← ob]
     conv_lhs=>rw [← map_natCast (red p),ZMod.natCast_zmod_val]
     exact cI
   obtain ⟨d,hd⟩:=a1
   have hS:S=(p:R2 p)* (d:R2 p):=by
     conv_lhs=>rw [← ZMod.natCast_zmod_val S,hd,oa]
   have ho: (p:R2 p)*S=0:=by rw [hS,← mul_assoc,← sq,b6,zero_mul]
   linear_combination ho
 have h7: ((2*h).choose h:R2 p)=
     (-1:R2 p)^h* (1- (p:R2 p)*∑m∈Ico 1 (h+1),(m:R2 p)⁻¹):=by
   have a3:IsUnit (h.factorial:R2 p):=by
     have f0:Nat.Coprime h.factorial (p^2):=
       (hp.coprime_factorial_of_lt (by omega :h<p)).symm.pow_right 2
     have h:=ZMod.coe_mul_inv_eq_one h.factorial f0
     exact ⟨⟨_,_,h,by rw [mul_comm];exact h⟩,rfl⟩
   apply a3.mul_left_cancel
   rw [df (by omega :h≤2*h)]
   have cF:∏i∈range h,((2*h:R2 p)- (i:R2 p))=
       ∏m∈Ico 1 (h+1),((p:R2 p)- (m:R2 p)):=by
     refine prod_nbij' (fun i=>i+1) (fun m=>m-1) ?_ ?_ ?_ ?_ ?_
     · intro i hi;simp only [mem_range,mem_Ico] at *;omega
     · intro m hm;simp only [mem_range,mem_Ico] at *;omega
     · intro i _;omega
     · intro m hm;simp only [mem_Ico] at hm;omega
     · intro i _
       have hP: (p:R2 p)=(2*h:R2 p)+1:=by
         simpa [Nat.cast_add,oa,o8,nV] using
           congrArg (fun n:ℕ=> (n:R2 p)) hh
       push_cast
       linear_combination-hP
   rw [show ((2*h:ℕ):R2 p)=(2*h:R2 p) by push_cast;rfl,cF]
   have ch: (h.factorial:R2 p)=∏m∈Ico 1 (h+1),(m:R2 p):=by
     rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
     refine prod_nbij' (fun i=>i+1) (fun m=>m-1) ?_ ?_ ?_ ?_ ?_
     · intro i hi;simp only [mem_range,mem_Ico] at *;omega
     · intro m hm;simp only [mem_range,mem_Ico] at *;omega
     · intro i _;omega
     · intro m hm;simp only [mem_Ico] at hm;omega
     · intro i _;push_cast;rfl
   have cy:∀s:Finset ℕ,(∀m∈s,0< m∧m<p)→
       ∏m∈s,((p:R2 p)- (m:R2 p))=
         (-1:R2 p)^s.card* (∏m∈s,(m:R2 p))*
           (1- (p:R2 p)*∑m∈s,(m:R2 p)⁻¹):=by
     intro s
     induction s using Finset.induction_on with
     | empty=>intro _;simp
     | insert a s ha ih=>
       intro hs
       have b2:=hs a (mem_insert_self a s)
       have hr:IsUnit (a:R2 p):=aZ hp b2.1 b2.2
       have d1: (a:R2 p)* (a:R2 p)⁻¹=1:=ZMod.mul_inv_of_unit _ hr
       rw [prod_insert ha,prod_insert ha,sum_insert ha,card_insert_of_notMem ha,
         ih (fun m hm=>hs m (mem_insert_of_mem hm))]
       have d3: ((p:R2 p)- (a:R2 p))* (1- (p:R2 p)*∑m∈s,(m:R2 p)⁻¹)=
           -(a:R2 p)* (1- (p:R2 p)* ((a:R2 p)⁻¹+∑m∈s,(m:R2 p)⁻¹)):=by
         linear_combination-(p:R2 p)*d1-
           (∑m∈s,(m:R2 p)⁻¹)*b6 p
       calc
         ((p:R2 p)- (a:R2 p))*
             ((-1:R2 p)^s.card* (∏m∈s,(m:R2 p))*
               (1- (p:R2 p)*∑m∈s,(m:R2 p)⁻¹))
           =(-1:R2 p)^s.card* (∏m∈s,(m:R2 p))*
               (((p:R2 p)- (a:R2 p))* (1- (p:R2 p)*∑m∈s,(m:R2 p)⁻¹)):=by ring
         _=(-1:R2 p)^s.card* (∏m∈s,(m:R2 p))*
               (-(a:R2 p)* (1- (p:R2 p)* ((a:R2 p)⁻¹+∑m∈s,(m:R2 p)⁻¹))):=by
             rw [d3]
         _=(-1:R2 p)^ (s.card+1)* ((a:R2 p)*∏m∈s,(m:R2 p))*
               (1- (p:R2 p)* ((a:R2 p)⁻¹+∑m∈s,(m:R2 p)⁻¹)):=by
             rw [pow_succ (-1:R2 p) s.card];ring
   rw [cy (Ico 1 (h+1)) (fun m hm=>by simp only [mem_Ico] at hm;omega),
     Nat.card_Ico,show h+1-1=h by omega,← ch]
   ring
 have f1: ((2:R2 p)^ (p-1)-1)^2=0:=by
   have e3: (2:ZMod p)≠0:=by
     intro h0
     exact Nat.not_dvd_of_pos_of_lt (by decide :0<2) al ((ob 2 p).mp h0)
   have hf: (2:ZMod p)^ (p-1)=1:=ZMod.pow_card_sub_one_eq_one e3
   have a1: (p:ℤ)∣ (2:ℤ)^ (p-1)-1:=by
     apply (nc _ _).mp
     push_cast
     exact sub_eq_zero.mpr hf
   obtain ⟨d,hd⟩:=a1
   have hcast:=congrArg (fun x:ℤ=> (x:R2 p)) hd
   push_cast at hcast
   linear_combination ((2:R2 p)^ (p-1)-1+ (p:R2 p)* (d:R2 p))*hcast+
     (d:R2 p)^2*b6 p
 have h3: (16:R2 p)^ (p-1)=1+4* ((2:R2 p)^ (p-1)-1):=by
   have d0: (16:R2 p)^ (p-1)=((2:R2 p)^ (p-1))^4:=by
     rw [show (16:R2 p)=2^4 by norm_num,← pow_mul,mul_comm,pow_mul]
   rw [d0]
   set t:=(2:R2 p)^ (p-1)-1
   have ht: (2:R2 p)^ (p-1)=1+t:=by simp [t]
   rw [ht]
   linear_combination (6+4*t+t^2)*f1
 have cN: (2:R2 p)^p-2=2* ((2:R2 p)^ (p-1)-1):=by
   have hl: (2:R2 p)^p=(2:R2 p)^ (p-1)*2:=by
     rw [← pow_succ (2:R2 p) (p-1),Nat.sub_add_cancel (by omega)]
   linear_combination hl
 rw [h7,mul_pow,← pow_mul,mul_comm h 2,pow_mul,show (-1:R2 p)^2=1 by norm_num,
   one_pow,one_mul,h3]
 have cL: (1- (p:R2 p)*∑m∈Ico 1 (h+1),(m:R2 p)⁻¹)^2=
     1-2* ((p:R2 p)*∑m∈Ico 1 (h+1),(m:R2 p)⁻¹):=by
   linear_combination (∑m∈Ico 1 (h+1),(m:R2 p)⁻¹)^2*b6 p
 rw [cL]
 linear_combination-2*h4-2*hlift+2*cN
end Combinatorics
section ModularGamma02
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup EisensteinSeries
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm ArithmeticFunction.sigma
private abbrev ao:Subgroup (GL (Fin 2) ℝ):=
 (nd 2:Subgroup (GL (Fin 2) ℝ))
private lemma ef: (-1:SL(2,ℤ))∈nd 2:=by
 rw [CongruenceSubgroup.Gamma0_mem]
 decide
private lemma eu:nf∈nd 2:=by
 rw [CongruenceSubgroup.Gamma0_mem]
 decide
private lemma aP (A:SL(2,ℤ)) (i j:Fin 2):
   ((mapGL ℝ A:GL (Fin 2) ℝ):Matrix (Fin 2) (Fin 2) ℝ) i j=(A i j:ℝ):=rfl
private lemma ar: (1:ℝ)∈ao.strictPeriods:=by
 rw [Subgroup.mem_strictPeriods_iff]
 refine ⟨nf,eu, ?_⟩
 ext i j
 rw [aP]
 fin_cases i<;>fin_cases j<;>
   simp [nf,Matrix.GeneralLinearGroup.upperRightHom]
private def a7 (τ:ℍ):ℍ:=
 ⟨2* (τ:ℂ),by simpa using mul_pos two_pos τ.im_pos⟩
@[simp]
private lemma aB (τ:ℍ): (a7 τ:ℂ)=2* (τ:ℂ):=rfl
private lemma br {f:ℍ→ℂ} (hf:MDiff f):MDiff (fun τ:ℍ↦f (a7 τ)):=by
 rw [UpperHalfPlane.mdifferentiable_iff] at hf⊢
 have h2:DifferentiableOn ℂ (fun z:ℂ↦2*z) upperHalfPlaneSet:=by fun_prop
 have a0:Set.MapsTo (fun z:ℂ↦2*z) upperHalfPlaneSet upperHalfPlaneSet:=fun z hz=>by
   change 0< (2*z).im
   have :0<z.im:=hz
   simpa using mul_pos two_pos this
 refine (hf.comp h2 a0).congr fun z hz=> ?_
 have a1:0< (2*z).im:=a0 hz
 simp [nn,a7,ofComplex_apply_of_im_pos hz,ofComplex_apply_of_im_pos a1]
private noncomputable def W2:GL (Fin 2) ℝ:=
 Matrix.GeneralLinearGroup.mkOfDetNeZero
   !![(0:ℝ),-(nt 2)⁻¹;nt 2,0]
   (by
     rw [Matrix.det_fin_two_of]
     have a0:nt 2≠0:=Real.sqrt_ne_zero'.mpr two_pos
     field_simp [a0]
     norm_num)
private lemma co: (W2:Matrix (Fin 2) (Fin 2) ℝ)=
   !![(0:ℝ),-(nt 2)⁻¹;nt 2,0]:=rfl
private lemma aT:W2.det.val=1:=by
 rw [om,co,Matrix.det_fin_two_of]
 have a0:nt 2≠0:=Real.sqrt_ne_zero'.mpr two_pos
 field_simp [a0]
 ring
private lemma ka: (W2:Matrix (Fin 2) (Fin 2) ℝ).det=1:=by
 rw [← om,aT]
private lemma lR:W2*W2=-1:=by
 ext i j
 have a0:nt 2≠0:=Real.sqrt_ne_zero'.mpr two_pos
 fin_cases i<;>fin_cases j<;>
   simp [co,nE,nG,a0]
private lemma gY:W2⁻¹=-W2:=by
 apply inv_eq_of_mul_eq_one_right
 rw [mul_neg,lR,neg_neg]
private lemma cV (τ:ℍ):denom W2 τ=(nt 2:ℂ)* (τ:ℂ):=by
 simp [denom,co]
private lemma cJ (τ:ℍ): ((W2•τ:ℍ):ℂ)=-(2* (τ:ℂ))⁻¹:=by
 rw [nZ (by rw [aT];norm_num)]
 simp only [num,denom,co,Matrix.of_apply,Matrix.cons_val',o3,
   o9,nS,Complex.ofReal_zero,zero_mul,zero_add,
   Complex.ofReal_neg,Complex.ofReal_inv,add_zero]
 have a1: (nt 2:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
 have a0: (nt 2:ℂ)^2=2:=by
   rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)];norm_num
 have a2: (τ:ℂ)≠0:=τ.ne_zero
 field_simp [a1,a2]
 linear_combination a0
private lemma ey (τ:ℍ):a7 (W2•τ)=nb•τ:=by
 ext
 rw [aB,cJ,UpperHalfPlane.modular_S_smul]
 have a0: (τ:ℂ)≠0:=τ.ne_zero
 field_simp [a0]
private lemma ek (τ:ℍ):W2•τ=nb•a7 τ:=by
 ext
 rw [cJ,UpperHalfPlane.modular_S_smul]
 simp [aB]
private lemma c9 (z:ℂ):UpperHalfPlane.σ W2 z=z:=by
 simp [UpperHalfPlane.σ,ka]
private lemma bl (N:ℤ) (f:ℍ→ℂ) (τ:ℍ):
   (f∣[2*N] W2) τ=f (W2•τ)* (2* (τ:ℂ)^2)^ (-N):=by
 rw [ModularForm.slash_apply,c9,aT,abs_one,Complex.ofReal_one,one_zpow,
   mul_one,cV]
 congr 1
 have a0: (nt 2:ℂ)^2=2:=by
   rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)];norm_num
 rw [show (-(2*N):ℤ)=2* (-N) by ring,zpow_mul,zpow_two]
 congr 1
 linear_combination (τ:ℂ)^2*a0
private noncomputable def aW:GL (Fin 2) ℝ:=
 Matrix.GeneralLinearGroup.mkOfDetNeZero
   !![(nt 2)⁻¹,(0:ℝ);0,nt 2]
   (by
     rw [Matrix.det_fin_two_of]
     have a0:nt 2≠0:=Real.sqrt_ne_zero'.mpr two_pos
     field_simp [a0]
     norm_num)
private lemma dy:W2*aW=mapGL ℝ nb:=by
 ext i j
 have a0:nt 2≠0:=Real.sqrt_ne_zero'.mpr two_pos
 have a1:nt 2*nt 2=2:=Real.mul_self_sqrt (by norm_num)
 rw [aP]
 fin_cases i<;>fin_cases j<;>
   simp [W2,aW,nb,nE,nG,a0]
private lemma gE:aW 1 0=0:=rfl
private lemma fC: (aW*mapGL ℝ nf) 1 0=0:=by
 change (aW.1* (mapGL ℝ nf).1) 1 0=0
 simp only [nE,nG,aP]
 simp [aW,nf]
private lemma S_mul_S_eq:nb*nb=-1:=by
 ext i j;fin_cases i<;>fin_cases j<;>decide
private lemma gq: (nf⁻¹:SL(2,ℤ)).1= !![1,-1;0,1]:=by
 let M:SL(2,ℤ):=⟨!![1,-1;0,1],by decide⟩
 have hmul:nf*M=1:=by
   ext i j;fin_cases i<;>fin_cases j<;>decide
 have hinv:nf⁻¹=M:=inv_eq_of_mul_eq_one_right hmul
 rw [hinv]
private lemma f9 (γ:SL(2,ℤ)):
   γ∈nd 2∨
     (∃g∈nd 2,γ=g* (-nb))∨
     (∃g∈nd 2,γ=g* (-nb)*nf):=by
 have a0:∀A:SL(2,ℤ),A∈nd 2 ↔ (2:ℤ)∣A 1 0:=fun A=>by
   rw [CongruenceSubgroup.Gamma0_mem,nc]
   rfl
 by_cases hc: (2:ℤ)∣γ 1 0
 · exact Or.inl ((a0 γ).mpr hc)
 · by_cases hd: (2:ℤ)∣γ 1 1
   · right;left
     refine ⟨γ*nb, ?_, ?_⟩
     · rw [a0]
       have a1: (γ*nb) 1 0=γ 1 1:=by
         change (γ.1*ModularGroup.S.1) 1 0=γ 1 1
         simp [nb,nE,nG]
       rw [a1];exact hd
     · rw [mul_neg,mul_assoc,S_mul_S_eq,mul_neg,mul_one,neg_neg]
   · right;right
     refine ⟨γ*nf⁻¹*nb, ?_, ?_⟩
     · rw [a0]
       have a1: (γ*nf⁻¹*nb) 1 0=γ 1 1-γ 1 0:=by
         change ((γ.1* (nf⁻¹:SL(2,ℤ)).1)*ModularGroup.S.1) 1 0=_
         rw [gq]
         simp [nb,nE,nG]
         ring
       rw [a1]
       omega
     · rw [mul_neg,mul_assoc (γ*nf⁻¹),S_mul_S_eq,
         mul_neg,mul_one,neg_neg,mul_assoc,inv_mul_cancel,mul_one]
private lemma cD:mapGL ℝ (-1:SL(2,ℤ))=(-1:GL (Fin 2) ℝ):=by
 ext i j
 rw [aP]
 fin_cases i<;>fin_cases j<;>simp
private lemma dH (A:SL(2,ℤ)):mapGL ℝ (-A)=-(mapGL ℝ A):=by
 ext i j
 rw [aP]
 change ((-A).1 i j:ℝ)=-((mapGL ℝ A:Matrix (Fin 2) (Fin 2) ℝ) i j)
 rw [aP]
 simp
private lemma cu {k:ℤ} {f:ℍ→ℂ} {ε:ℂ}
   (a0:∀γ∈nd 2,f∣[k] γ=f)
   (hW:f∣[k] W2=ε•f)
   (a2:IsBoundedAtImInfty f):
   ∀ {c:OnePoint ℝ},IsCusp c ao → c.IsBoundedAt f k:=by
 intro c hc
 rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
 rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
 intro γ _
 have a3:f∣[k] (-1:GL (Fin 2) ℝ)=f:=by
   have h2:f∣[k] (mapGL ℝ (-1:SL(2,ℤ)))=f:=a0 (-1) ef
   rwa [cD] at h2
 rcases f9 γ with af | ⟨g,hg,rfl⟩ | ⟨g,hg,rfl⟩
 · rw [a0 γ af];exact a2
 · have a1:f∣[k] (g*-nb)=(f∣[k] W2)∣[k] aW:=by
     change f∣[k] mapGL ℝ (g*-nb)=_
     rw [map_mul,dH,nj]
     have hg':f∣[k] mapGL ℝ g=f:=a0 g hg
     rw [hg',show -(mapGL ℝ nb)=(-1:GL (Fin 2) ℝ)*mapGL ℝ nb by simp,
       nj,a3,← dy,nj]
   rw [a1,hW,ModularForm.smul_slash]
   exact (a2.slash k gE).const_smul_left _
 · have a1:f∣[k] (g*-nb*nf)=
       (f∣[k] W2)∣[k] (aW*mapGL ℝ nf):=by
     change f∣[k] mapGL ℝ (g*-nb*nf)=_
     rw [map_mul,map_mul,dH,nj,nj]
     have hg':f∣[k] mapGL ℝ g=f:=a0 g hg
     rw [hg',show -(mapGL ℝ nb)=(-1:GL (Fin 2) ℝ)*mapGL ℝ nb by simp,
       nj,a3,← dy,nj,
       ← nj]
   rw [a1,hW,ModularForm.smul_slash]
   exact (a2.slash k fC).const_smul_left _
private lemma iC {k:ℤ} {f:ℍ→ℂ} {ε:ℂ}
   (a0:∀γ∈nd 2,f∣[k] γ=f)
   (hW:f∣[k] W2=ε•f)
   (hzero:IsZeroAtImInfty f):
   ∀ {c:OnePoint ℝ},IsCusp c ao → c.IsZeroAt f k:=by
 intro c hc
 rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
 rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
 intro γ _
 have a2:f∣[k] (-1:GL (Fin 2) ℝ)=f:=by
   have h2:f∣[k] (mapGL ℝ (-1:SL(2,ℤ)))=f:=a0 (-1) ef
   rwa [cD] at h2
 rcases f9 γ with a3 | ⟨g,hg,rfl⟩ | ⟨g,hg,rfl⟩
 · rw [a0 γ a3];exact hzero
 · have a1:f∣[k] (g*-nb)=(f∣[k] W2)∣[k] aW:=by
     change f∣[k] mapGL ℝ (g*-nb)=_
     rw [map_mul,dH,nj]
     have hg':f∣[k] mapGL ℝ g=f:=a0 g hg
     rw [hg',show -(mapGL ℝ nb)=(-1:GL (Fin 2) ℝ)*mapGL ℝ nb by simp,
       nj,a2,← dy,nj]
   rw [a1,hW,ModularForm.smul_slash]
   change Tendsto (fun x=> (UpperHalfPlane.σ aW ε)• (f∣[k] aW) x) atImInfty (𝓝 0)
   simpa only [smul_zero] using (hzero.slash k gE).const_smul (UpperHalfPlane.σ aW ε)
 · have a1:f∣[k] (g*-nb*nf)=
       (f∣[k] W2)∣[k] (aW*mapGL ℝ nf):=by
     change f∣[k] mapGL ℝ (g*-nb*nf)=_
     rw [map_mul,map_mul,dH,nj,nj]
     have hg':f∣[k] mapGL ℝ g=f:=a0 g hg
     rw [hg',show -(mapGL ℝ nb)=(-1:GL (Fin 2) ℝ)*mapGL ℝ nb by simp,
       nj,a2,← dy,nj,
       ← nj]
   rw [a1,hW,ModularForm.smul_slash]
   change Tendsto (fun x=> (UpperHalfPlane.σ (aW*mapGL ℝ nf) ε)•
     (f∣[k] (aW*mapGL ℝ nf)) x) atImInfty (𝓝 0)
   simpa only [smul_zero] using
     (hzero.slash k fC).const_smul (UpperHalfPlane.σ (aW*mapGL ℝ nf) ε)
private noncomputable def a5 (τ:ℍ):ℂ:=2*E2 (a7 τ)-E2 τ
private lemma dw:MDiff a5:=
 (mdifferentiable_const.mul (br E2_mdifferentiable)).sub E2_mdifferentiable
private lemma eb (γ:SL(2,ℤ)) (al:γ∈nd 2):
   a5∣[(2:ℤ)] γ=a5:=by
 have hc: (2:ℤ)∣γ 1 0:=(nc (γ 1 0) 2).mp al
 obtain ⟨c',hc'⟩:=hc
 let a0:SL(2,ℤ):=⟨!![γ 0 0,2*γ 0 1;c',γ 1 1],by
   have a2:=γ.2
   rw [og] at a2⊢
   simp only [Matrix.of_apply,Matrix.cons_val',o3,o9,
     nS]
   linear_combination a2+γ 0 1*hc'⟩
 have a1:∀τ:ℍ,denom (mapGL ℝ a0) (a7 τ)=denom (mapGL ℝ γ) τ:=fun τ=>by
   simp only [denom,aP,aB]
   change (c':ℂ)* (2* (τ:ℂ))+ (γ 1 1:ℂ)=(γ 1 0:ℂ)* (τ:ℂ)+ (γ 1 1:ℂ)
   rw [hc'];push_cast;ring
 have hsmul:∀τ:ℍ,a7 (γ•τ)=a0•a7 τ:=fun τ=>by
   ext
   have h1: ((γ•τ:ℍ):ℂ)=num (mapGL ℝ γ) τ/denom (mapGL ℝ γ) τ:=
     nZ (by simp) τ
   have h2: ((a0•a7 τ:ℍ):ℂ)=num (mapGL ℝ a0) (a7 τ)/denom (mapGL ℝ a0) (a7 τ):=
     nZ (by simp) (a7 τ)
   rw [aB,h1,h2,a1 τ]
   have ai:2*num (mapGL ℝ γ) τ=num (mapGL ℝ a0) (a7 τ):=by
     simp only [num,aP,aB]
     change 2* ((γ 0 0:ℂ)* (τ:ℂ)+ (γ 0 1:ℂ))=
       (γ 0 0:ℂ)* (2* (τ:ℂ))+ ((2*γ 0 1:ℤ):ℂ)
     push_cast;ring
   rw [← mul_div_assoc,ai]
 ext τ
 rw [ModularForm.SL_slash_def]
 simp only [a5,hsmul τ]
 have h1:=congrFun (E2_slash_action γ) τ
 have h2:=congrFun (E2_slash_action a0) (a7 τ)
 simp only [ModularForm.SL_slash_def,Pi.sub_apply,nC,smul_eq_mul,D2] at h1 h2
 have af:denom a0 (a7 τ)=denom γ τ:=a1 τ
 rw [af] at h2
 have a3: (γ 1 0:ℂ)=2* (a0 1 0:ℂ):=by
   change (γ 1 0:ℂ)=2* (c':ℂ)
   rw [hc'];push_cast;ring
 rw [a3] at h1
 linear_combination 2*h2-h1
private lemma bV:a5∣[(2:ℤ)] W2=-a5:=by
 ext τ
 have h1:=congrFun (E2_slash_action nb) τ
 have h2:=congrFun (E2_slash_action nb) (a7 τ)
 simp only [ModularForm.SL_slash_def,Pi.sub_apply,nC,smul_eq_mul,D2_S,
   ModularGroup.denom_S,zpow_neg,zpow_two] at h1 h2
 rw [aB] at h2
 have hW: (a5∣[(2:ℤ)] W2) τ=a5 (W2•τ)* (2* (τ:ℂ)^2)⁻¹:=by
   simpa using bl 1 a5 τ
 rw [hW,a5,ey,ek]
 simp only [Pi.neg_apply,a5]
 have a1: (τ:ℂ)≠0:=τ.ne_zero
 have a2: (2* (τ:ℂ))≠0:=mul_ne_zero two_ne_zero a1
 have a3:E2 (nb•τ)=
     (τ:ℂ)^2* (E2 τ- (1/ (2*riemannZeta 2))* (2*π*I/τ)):=by
   have hmul:=congrArg (· * (τ:ℂ)^2) h1
   have a0:E2 (nb•τ)* ((τ:ℂ)* (τ:ℂ))⁻¹* (τ:ℂ)^2=
       E2 (nb•τ):=by field_simp [a1]
   linear_combination hmul-a0
 have af:E2 (nb•a7 τ)=
     (2* (τ:ℂ))^2* (E2 (a7 τ)- (1/ (2*riemannZeta 2))* (2*π*I/ (2*τ))):=by
   have hmul:=congrArg (· * (2* (τ:ℂ))^2) h2
   have a0:E2 (nb•a7 τ)* (2* (τ:ℂ)* (2* (τ:ℂ)))⁻¹* (2* (τ:ℂ))^2=
       E2 (nb•a7 τ):=by field_simp [a2]
   linear_combination hmul-a0
 rw [a3,af]
 field_simp [a1]
 ring
private def b9 (m:ℕ):ℤ:=
 if m=0 then 1
 else 24* (σ 1 m:ℤ)- (if 2∣m then 48* (σ 1 (m/2):ℤ) else 0)
private lemma eW (τ:ℍ):
   HasSum (fun m:ℕ↦ (b9 m:ℂ)•Periodic.qParam 1 τ^m) (a5 τ):=by
 have h1:=hasSum_qExpansion_E2 (z:=τ)
 have h2:=hasSum_qExpansion_E2 (z:=a7 τ)
 have b1:∀k:ℕ,cexp (2*π*I* (a7 τ:ℂ))^k=Periodic.qParam 1 τ^ (2*k):=fun k=>by
   simp only [aB,Periodic.qParam,ofReal_one,div_one,← exp_nat_mul]
   congr 1;push_cast;ring
 have a2:HasSum (fun m:ℕ↦ (if m=0 then 1 else -24* (σ 1 m:ℂ))•Periodic.qParam 1 τ^m)
     (E2 τ):=by
   simpa only [Periodic.qParam,ofReal_one,div_one] using h1
 have a0:HasSum (fun m:ℕ↦
     (if 2∣m then (if m/2=0 then 1 else -24* (σ 1 (m/2):ℂ)) else 0)•
       Periodic.qParam 1 τ^m) (E2 (a7 τ)):=by
   have hinj:Function.Injective (fun k:ℕ↦2*k):=fun a b hab=>by dsimp at hab;omega
   rw [← hinj.hasSum_iff (f:=fun m:ℕ↦
     (if 2∣m then (if m/2=0 then 1 else -24* (σ 1 (m/2):ℂ)) else 0)•
       Periodic.qParam 1 τ^m)]
   · convert h2 using 1
     ext k
     have af:2∣2*k:=⟨k,rfl⟩
     have hdiv: (2*k)/2=k:=Nat.mul_div_right k two_pos
     dsimp only [nn]
     rw [if_pos af,hdiv,b1 k]
   · intro m hm
     have ai:¬2∣m:=by
       intro ⟨k,hk⟩;exact hm ⟨k,hk.symm⟩
     simp [ai]
 have a1:=(a0.mul_left 2).sub a2
 have a3: (fun m:ℕ↦ (b9 m:ℂ)•Periodic.qParam 1 τ^m)=
     (fun m:ℕ↦2* ((if 2∣m then (if m/2=0 then 1 else -24* (σ 1 (m/2):ℂ)) else 0)•
       Periodic.qParam 1 τ^m)-
       (if m=0 then 1 else -24* (σ 1 m:ℂ))•Periodic.qParam 1 τ^m):=by
   ext m
   simp only [b9,smul_eq_mul]
   by_cases hm:m=0
   · subst hm;simp;ring
   · by_cases hd:2∣m
     · have al:m/2≠0:=by obtain ⟨k,hk⟩:=hd;omega
       simp [hm,hd,al];ring
     · simp [hm,hd]
 rw [a3]
 exact a1
private lemma e6:IsBoundedAtImInfty a5:=
 isBoundedAtImInfty_of_hasSum_qExpansion one_pos eW
private noncomputable def aq:ModularForm ao 2 where
 toFun:=a5
 slash_action_eq':=by
   rintro _ ⟨γ,a0,rfl⟩
   exact eb γ a0
 holo':=dw
 bdd_at_cusps' hc:=cu (ε:=-1) eb
   (by simpa using bV) e6 hc
private lemma ca (m:ℕ):
   (qExpansion 1 (aq:ℍ→ℂ)).coeff m=(b9 m:ℂ):=
 (ModularFormClass.qExpansion_coeff_unique (f:=aq) one_pos ar
   eW m).symm
private def aN:SL(2,ℤ):=⟨!![1,0;2,1],by decide⟩
private lemma fr:aN∈nd 2:=by
 rw [CongruenceSubgroup.Gamma0_mem]
 decide
private lemma jg: (aN⁻¹:SL(2,ℤ)).1= !![1,0;-2,1]:=by
 let M:SL(2,ℤ):=⟨!![1,0;-2,1],by decide⟩
 have hmul:aN*M=1:=by
   ext i j;fin_cases i<;>fin_cases j<;>decide
 have hinv:aN⁻¹=M:=inv_eq_of_mul_eq_one_right hmul
 rw [hinv]
private lemma j4:
   W2* (mapGL ℝ (nf⁻¹:SL(2,ℤ)))*W2⁻¹=mapGL ℝ aN:=by
 rw [gY]
 ext i j
 have a1:nt 2≠0:=Real.sqrt_ne_zero'.mpr two_pos
 have a0:nt 2*nt 2=2:=Real.mul_self_sqrt (by norm_num)
 change ((W2.1* (mapGL ℝ (nf⁻¹:SL(2,ℤ))).1)* (-W2.1)) i j=
   (mapGL ℝ aN:Matrix (Fin 2) (Fin 2) ℝ) i j
 simp only [nE,nG,Matrix.neg_apply,aP,
   show ∀r c,(nf⁻¹:SL(2,ℤ)) r c=(!![1,-1;0,1]:Matrix (Fin 2) (Fin 2) ℤ) r c from
     fun r c=>congrFun (congrFun gq r) c]
 fin_cases i<;>fin_cases j<;>
   simp [co,aN,a1,a0]
private lemma dq:
   nd 2=
     Subgroup.closure ({(-1:SL(2,ℤ)),nf,aN}:Set SL(2,ℤ)):=by
 let H:=Subgroup.closure ({(-1:SL(2,ℤ)),nf,aN}:Set SL(2,ℤ))
 have cF:H≤nd 2:=by
   rw [Subgroup.closure_le]
   intro g hg
   rcases hg with rfl | rfl | rfl
   · exact ef
   · exact eu
   · exact fr
 apply le_antisymm _ cF
 have af:nf∈H:=Subgroup.subset_closure (by simp)
 have cy:aN∈H:=Subgroup.subset_closure (by simp)
 have c3: (-1:SL(2,ℤ))∈H:=Subgroup.subset_closure (by simp)
 have key:∀n:ℕ,∀γ:SL(2,ℤ),γ∈nd 2 →
     (γ 0 0).natAbs+ (γ 1 0).natAbs=n → γ∈H:=by
   intro n
   induction n using oi with
   | h n ih=>
     intro γ a2 hn
     have c1: (2:ℤ)∣γ 1 0:=(nc (γ 1 0) 2).mp a2
     have b3:γ 0 0*γ 1 1-γ 0 1*γ 1 0=1:=by
       have hd:=γ.2
       rwa [og] at hd
     by_cases b1:γ 1 0=0
     · have a3:γ 0 0*γ 1 1=1:=by linear_combination b3+γ 0 1*b1
       have ha:γ 0 0=1∨γ 0 0=-1:=by
         rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp a3 with ⟨h1,_⟩ | ⟨h1,_⟩
         · exact Or.inl h1
         · exact Or.inr h1
       rcases ha with a1 | a1
       · have b2:γ 1 1=1:=by rw [a1,one_mul] at a3;exact a3
         have heq:γ=nf^ (γ 0 1):=by
           ext i j
           fin_cases i<;>fin_cases j<;>simp [ModularGroup.coe_T_zpow,a1,b2,b1]
         rw [heq];exact Subgroup.zpow_mem _ af _
       · have b2:γ 1 1=-1:=by rw [a1,neg_one_mul] at a3;linarith
         have heq:γ=(-1)*nf^ (-(γ 0 1)):=by
           ext i j
           fin_cases i<;>fin_cases j<;>simp [ModularGroup.coe_T_zpow,a1,b2,b1]
         rw [heq];exact Subgroup.mul_mem _ c3 (Subgroup.zpow_mem _ af _)
     · have cx:¬ (2:ℤ)∣γ 0 0:=by
         intro ⟨k,hk⟩
         obtain ⟨m,hm⟩:=c1
         have :2* (k*γ 1 1-γ 0 1*m)=1:=by
           linear_combination b3-γ 1 1*hk+γ 0 1*hm
         omega
       have ch: (γ 0 0).natAbs≠ (γ 1 0).natAbs:=by
         intro heq
         obtain ⟨m,hm⟩:=c1
         have : (2:ℤ)∣γ 0 0:=by
           rcases Int.natAbs_eq_natAbs_iff.mp heq with h1 | h1
           · exact ⟨m,by omega⟩
           · exact ⟨-m,by omega⟩
         exact cx this
       rcases lt_or_gt_of_ne ch with cN | cL
       · let s:ℤ:=if (0<γ 0 0 ↔ 0<γ 1 0) then -1 else 1
         let a0:SL(2,ℤ):=aN^s*γ
         have al:a0∈nd 2:=
           Subgroup.mul_mem _ (Subgroup.zpow_mem _ fr s) a2
         have bz: (aN^s:SL(2,ℤ)).1= !![1,0;2*s,1]:=by
           dsimp [s]
           split_ifs
           · rw [zpow_neg_one,jg];norm_num
           · rw [zpow_one];rfl
         have c0:a0 0 0=γ 0 0:=by
           change (aN^s*γ).1 0 0=γ 0 0
           rw [o2,bz]
           simp [nE,nG]
         have hc':a0 1 0=γ 1 0+2*s*γ 0 0:=by
           change (aN^s*γ).1 1 0=_
           rw [o2,bz]
           simp [nE,nG]
           ring
         have cI: (a0 1 0).natAbs< (γ 1 0).natAbs:=by
           rw [hc'];dsimp [s]
           split_ifs with hs<;>omega
         have ai:a0∈H:=ih _ (by omega) a0 al rfl
         have heq:γ=aN^ (-s)*a0:=by
           simp [a0,← mul_assoc]
         rw [heq]
         exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ cy _) ai
       · let s:ℤ:=if (0<γ 0 0 ↔ 0<γ 1 0) then -1 else 1
         let a0:SL(2,ℤ):=nf^s*γ
         have al:a0∈nd 2:=
           Subgroup.mul_mem _ (Subgroup.zpow_mem _ eu s) a2
         have c0:a0 0 0=γ 0 0+s*γ 1 0:=by
           change (nf^s*γ).1 0 0=_
           rw [o2,ModularGroup.coe_T_zpow]
           simp [nE,nG]
         have hc':a0 1 0=γ 1 0:=by
           change (nf^s*γ).1 1 0=_
           rw [o2,ModularGroup.coe_T_zpow]
           simp [nE,nG]
         have cI: (a0 0 0).natAbs< (γ 0 0).natAbs:=by
           rw [c0];dsimp [s]
           split_ifs with hs<;>omega
         have ai:a0∈H:=ih _ (by omega) a0 al rfl
         have heq:γ=nf^ (-s)*a0:=by
           simp [a0,← mul_assoc]
         rw [heq]
         exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ af _) ai
 intro γ a2
 exact key _ γ a2 rfl
private def am (M:Matrix (Fin 2) (Fin 2) ℤ):ℂ:=
 if Even (M 0 1+M 1 0/2) then 1 else -1
private lemma cQ (M:Matrix (Fin 2) (Fin 2) ℤ):am M^2=1:=by
 unfold am;split_ifs <;>norm_num
private lemma dD {a0 a1:Matrix (Fin 2) (Fin 2) ℤ}
   (ch: (2:ℤ)∣a0 1 0) (cx: (2:ℤ)∣a1 1 0)
   (cy:Odd a0.det) (cF:Odd a1.det):
   am (a0*a1)=am a0*am a1:=by
 obtain ⟨c1,ai⟩:=ch
 obtain ⟨c2,al⟩:=cx
 have b2:a0 0 0*a0 1 1-a0 0 1* (2*c1)=a0.det:=by
   rw [og,ai]
 have b3:a1 0 0*a1 1 1-a1 0 1* (2*c2)=a1.det:=by
   rw [og,al]
 have e3: (a0*a1) 1 0=2* (c1*a1 0 0+a0 1 1*c2):=by
   simp only [nE,nG,ai,al];ring
 have c3: (a0*a1) 0 1=a0 0 0*a1 0 1+a0 0 1*a1 1 1:=by
   simp only [nE,nG]
 have bz:a0 1 0/2=c1:=by omega
 have c0:a1 1 0/2=c2:=by omega
 have b1: (a0*a1) 1 0/2=c1*a1 0 0+a0 1 1*c2:=by omega
 have af:∀a b:ℤ,Odd (a*b)→ a%2=1∧b%2=1:=by
   intro a b ⟨k,hk⟩
   have hm: (a*b)%2=1:=by omega
   rw [Int.mul_emod] at hm
   have a2:a%2=0∨a%2=1:=by omega
   have a3:b%2=0∨b%2=1:=by omega
   rcases a2 with a2 | a2<;>rcases a3 with a3 | a3<;>simp [a2,a3] at hm⊢
 have eN:a0 0 0%2=1∧a0 1 1%2=1:=by
   rcases cy with ⟨k,hk⟩
   exact af (a0 0 0) (a0 1 1) ⟨k+a0 0 1*c1,by linear_combination b2+hk⟩
 have f0:a1 0 0%2=1∧a1 1 1%2=1:=by
   rcases cF with ⟨k,hk⟩
   exact af (a1 0 0) (a1 1 1) ⟨k+a1 0 1*c2,by linear_combination b3+hk⟩
 have d3: ((a0*a1) 0 1+ (a0*a1) 1 0/2)%2=
     ((a0 0 1+a0 1 0/2)+ (a1 0 1+a1 1 0/2))%2:=by
   rw [c3,b1,bz,c0]
   obtain ⟨k1,cL⟩: (2:ℤ)∣ (a0 0 0-1):=⟨(a0 0 0-1)/2,by omega⟩
   obtain ⟨k2,cN⟩: (2:ℤ)∣ (a1 1 1-1):=⟨(a1 1 1-1)/2,by omega⟩
   obtain ⟨k3,d0⟩: (2:ℤ)∣ (a1 0 0-1):=⟨(a1 0 0-1)/2,by omega⟩
   obtain ⟨k4,d1⟩: (2:ℤ)∣ (a0 1 1-1):=⟨(a0 1 1-1)/2,by omega⟩
   have d2: (a0 0 0*a1 0 1+a0 0 1*a1 1 1+ (c1*a1 0 0+a0 1 1*c2))-
       ((a0 0 1+c1)+ (a1 0 1+c2))=
       2* (k1*a1 0 1+a0 0 1*k2+c1*k3+k4*c2):=by
     linear_combination a1 0 1*cL+a0 0 1*cN+c1*d0+c2*d1
   omega
 unfold am
 have cI:∀n:ℤ,Even n ↔ n%2=0:=fun n=>by
   constructor
   · rintro ⟨k,rfl⟩;omega
   · intro h;exact ⟨n/2,by omega⟩
 simp only [cI]
 split_ifs with e4 h1 h2 h2<;>norm_num <;>omega
private lemma ge:am (1:Matrix (Fin 2) (Fin 2) ℤ)=1:=by
 simp [am]
private lemma iT:am (-1:Matrix (Fin 2) (Fin 2) ℤ)=1:=by
 simp [am]
private lemma kW:am ModularGroup.T.1=-1:=by
 simp [am,nf]
private lemma kX:am aN.1=-1:=by
 simp [am,aN]
private noncomputable def aa (τ:ℍ):ℂ:=
 nx τ^4*nx (a7 τ)^4
private lemma cG (τ:ℍ):aa τ≠0:=
 mul_ne_zero (pow_ne_zero 4 (ModularForm.eta_ne_zero τ.2))
   (pow_ne_zero 4 (ModularForm.eta_ne_zero (a7 τ).2))
private lemma eD:MDiff aa:=by
 rw [UpperHalfPlane.mdifferentiable_iff]
 have h1:DifferentiableOn ℂ (fun z:ℂ↦nx z^4) upperHalfPlaneSet:=
   fun z hz=> ((o1 hz).pow 4).differentiableWithinAt
 have h2:DifferentiableOn ℂ (fun z:ℂ↦nx (2*z)^4) upperHalfPlaneSet:=by
   intro z hz
   have a0:2*z∈upperHalfPlaneSet:=by
     change 0< (2*z).im
     have :0<z.im:=hz
     simpa using mul_pos two_pos this
   exact (((o1 a0).comp z
     (differentiableAt_id.const_mul 2)).pow 4).differentiableWithinAt
 exact (h1.mul h2).congr fun z hz=>by simp [aa,a7,ofComplex_apply_of_im_pos hz]
private lemma eH {z:ℂ} (hz:z≠0):Complex.sqrt z^2=z:=by
 change (z^ (2⁻¹:ℂ))^2=z
 rw [Complex.cpow_def_of_ne_zero hz,← nM]
 have : (2:ℕ)* (Complex.log z* (2⁻¹:ℂ))=Complex.log z:=by push_cast;ring
 rw [this,Complex.exp_log hz]
private lemma cf:aa∣[(4:ℤ)] W2=aa:=by
 ext τ
 have hW: (aa∣[(4:ℤ)] W2) τ=aa (W2•τ)* (2* (τ:ℂ)^2)^ (-2:ℤ):=by
   simpa using bl 2 aa τ
 rw [hW,aa,ey,ek]
 have b1:nx ((nb•τ:ℍ):ℂ)=
     (Complex.sqrt Complex.I)⁻¹* (Complex.sqrt τ*nx τ):=by
   have h:=ModularForm.eta_comp_eq_csqrt_I_inv τ.2
   have a0: ((nb•τ:ℍ):ℂ)=-1/ (τ:ℂ):=by
     rw [UpperHalfPlane.modular_S_smul];ring
   rw [a0]
   simpa [nn,nC,Pi.mul_apply,smul_eq_mul] using h
 have b2:nx ((nb•a7 τ:ℍ):ℂ)=
     (Complex.sqrt Complex.I)⁻¹* (Complex.sqrt (a7 τ)*nx (a7 τ)):=by
   have h:=ModularForm.eta_comp_eq_csqrt_I_inv (a7 τ).2
   have a0: ((nb•a7 τ:ℍ):ℂ)=-1/ (a7 τ:ℂ):=by
     rw [UpperHalfPlane.modular_S_smul];ring
   rw [a0]
   simpa [nn,nC,Pi.mul_apply,smul_eq_mul] using h
 rw [b1,b2]
 have a2: (τ:ℂ)≠0:=τ.ne_zero
 have af: (a7 τ:ℂ)≠0:=(a7 τ).ne_zero
 have a1:Complex.sqrt Complex.I^8=1:=by
   calc Complex.sqrt Complex.I^8=(Complex.sqrt Complex.I^2)^4:=by ring
     _=Complex.I^4:=by rw [eH Complex.I_ne_zero]
     _=1:=Complex.I_pow_four
 have ai:Complex.sqrt (τ:ℂ)^4=(τ:ℂ)^2:=by
   calc Complex.sqrt (τ:ℂ)^4=(Complex.sqrt (τ:ℂ)^2)^2:=by ring
     _=(τ:ℂ)^2:=by rw [eH a2]
 have al:Complex.sqrt (a7 τ:ℂ)^4=(2* (τ:ℂ))^2:=by
   calc Complex.sqrt (a7 τ:ℂ)^4=(Complex.sqrt (a7 τ:ℂ)^2)^2:=by ring
     _=(2* (τ:ℂ))^2:=by rw [eH af,aB]
 have a3:Complex.sqrt Complex.I≠0:=by
   intro h0;rw [h0] at a1;norm_num at a1
 simp only [mul_pow,inv_pow,ai,al,zpow_neg,zpow_two,aa]
 field_simp [a2,a3]
 linear_combination-(nx τ^4*nx (a7 τ)^4)*a1
private lemma eB (z:ℂ):
   nx (z+1)=cexp (π*Complex.I/12)*nx z:=by
 unfold nx
 have hq:Periodic.qParam 24 (z+1)=cexp (π*Complex.I/12)*Periodic.qParam 24 z:=by
   simp only [Periodic.qParam,← Complex.exp_add]
   congr 1;push_cast;ring
 have a0:∀n:ℕ,nH n (z+1)=nH n z:=fun n=>by
   simp only [ModularForm.eta_q_eq_cexp]
   rw [mul_add,mul_one,Complex.exp_add]
   have a1:cexp (2*π*Complex.I* ((n:ℂ)+1))=1:=by
     have :=Complex.exp_nat_mul_two_pi_mul_I (n+1)
     push_cast at this
     simpa [mul_comm,mul_left_comm,mul_assoc] using this
   rw [a1,mul_one]
 simp_rw [a0,hq,mul_assoc]
private lemma fU:aa∣[(4:ℤ)] nf=-aa:=by
 ext τ
 rw [ModularForm.SL_slash_def]
 have hT: (nf•τ:ℍ)=(1:ℝ)+ᵥ τ:=UpperHalfPlane.modular_T_smul τ
 have a0:denom (mapGL ℝ nf) τ=1:=by
   simp only [denom,aP]
   simp [nf]
 change aa (nf•τ)*denom (mapGL ℝ nf) τ^ (-4:ℤ)=-aa τ
 rw [hT,a0,one_zpow,mul_one]
 simp only [aa,coe_vadd,aB]
 have h1: ((1:ℝ):ℂ)+ (τ:ℂ)=(τ:ℂ)+1:=by push_cast;ring
 have h2: (2:ℂ)* ((τ:ℂ)+1)=(2* (τ:ℂ)+1)+1:=by ring
 rw [h1,h2,eB,eB,eB]
 have a1:cexp (π*Complex.I/12)^4*
     (cexp (π*Complex.I/12)*cexp (π*Complex.I/12))^4=-1:=by
   rw [← Complex.exp_add,← nM,← nM,← Complex.exp_add]
   have : (4:ℕ)* (π*Complex.I/12)+ (4:ℕ)* (π*Complex.I/12+π*Complex.I/12)=
       π*Complex.I:=by push_cast;ring
   rw [this,Complex.exp_pi_mul_I]
 linear_combination (nx τ^4*nx (2* (τ:ℂ))^4)*a1
private lemma fl:aa∣[(4:ℤ)] (-1:SL(2,ℤ))=aa:=by
 ext τ
 rw [ModularForm.SL_slash_def]
 have a1: (-1:SL(2,ℤ))•τ=τ:=by
   ext
   change ((mapGL ℝ (-1:SL(2,ℤ))•τ:ℍ):ℂ)=(τ:ℂ)
   have a0:0< ((-1:GL (Fin 2) ℝ).det:ℝ):=by
     rw [om]
     change 0< (-(1:Matrix (Fin 2) (Fin 2) ℝ)).det
     rw [og];norm_num
   rw [cD,nZ a0]
   simp [num,denom]
 change aa ((-1:SL(2,ℤ))•τ)*denom (mapGL ℝ (-1:SL(2,ℤ))) τ^ (-4:ℤ)=aa τ
 rw [a1,cD,denom_neg,denom_one]
 norm_num
private lemma jo:aa∣[(4:ℤ)] aN=-aa:=by
 have a2:aa∣[(4:ℤ)] (nf⁻¹:SL(2,ℤ))=-aa:=by
   have h:=congrArg (fun f=>f∣[(4:ℤ)] (nf⁻¹:SL(2,ℤ))) fU
   rw [← nj,mul_inv_cancel,SlashAction.slash_one,SlashAction.neg_slash] at h
   exact neg_eq_iff_eq_neg.mp h.symm
 have a1:aa∣[(4:ℤ)] (-1:GL (Fin 2) ℝ)=aa:=by
   have h2:aa∣[(4:ℤ)] mapGL ℝ (-1:SL(2,ℤ))=aa:=fl
   rwa [cD] at h2
 change aa∣[(4:ℤ)] mapGL ℝ aN=-aa
 rw [← j4,nj,nj,
   cf]
 have a0:aa∣[(4:ℤ)] mapGL ℝ (nf⁻¹:SL(2,ℤ))=-aa:=a2
 rw [a0,SlashAction.neg_slash,gY,
   show (-W2:GL (Fin 2) ℝ)=W2* (-1:GL (Fin 2) ℝ) by simp,
   nj,cf,a1]
private lemma eg (γ:SL(2,ℤ)) (a3:γ∈nd 2):
   aa∣[(4:ℤ)] γ=am γ.1•aa:=by
 rw [dq] at a3
 induction a3 using Subgroup.closure_induction with
 | mem x hx=>
   rcases hx with rfl | rfl | rfl
   · rw [Matrix.SpecialLinearGroup.coe_neg,Matrix.SpecialLinearGroup.coe_one,iT,one_smul]
     exact fl
   · rw [kW,neg_one_smul];exact fU
   · rw [kX,neg_one_smul];exact jo
 | one=>
   rw [Matrix.SpecialLinearGroup.coe_one,ge,one_smul,SlashAction.slash_one]
 | mul x y hx hy ihx ihy=>
   have a0:x∈nd 2:=by rw [dq];exact hx
   have b3:y∈nd 2:=by rw [dq];exact hy
   have a1: (2:ℤ)∣x.1 1 0:=(nc _ 2).mp a0
   have b1: (2:ℤ)∣y.1 1 0:=(nc _ 2).mp b3
   rw [nj,ihx,ModularForm.SL_smul_slash,ihy,smul_smul,
     o2,
     dD a1 b1 (by simp [x.2]) (by simp [y.2]),mul_comm]
 | inv x hx ihx=>
   have a0:x∈nd 2:=by rw [dq];exact hx
   have b2:x⁻¹∈nd 2:=Subgroup.inv_mem _ a0
   have a1: (2:ℤ)∣x.1 1 0:=(nc _ 2).mp a0
   have al: (2:ℤ)∣ (x⁻¹).1 1 0:=(nc _ 2).mp b2
   have ai:Odd (x⁻¹).1.det:=by
     have : (x⁻¹).1.det=1:=(x⁻¹).2
     rw [this];exact odd_one
   have af:am (x⁻¹).1=am x.1:=by
     have hm:=dD a1 al (by simp [x.2]) ai
     rw [← o2,mul_inv_cancel,
       Matrix.SpecialLinearGroup.coe_one,ge] at hm
     have a2:=cQ x.1
     linear_combination-am (x⁻¹).1*a2+am x.1*hm.symm
   have h:=congrArg (fun f=>f∣[(4:ℤ)] x⁻¹) ihx
   rw [← nj,mul_inv_cancel,SlashAction.slash_one,
     ModularForm.SL_smul_slash] at h
   rw [af]
   have a2:=cQ x.1
   have h2:=congrArg (fun f=>am x.1•f) h.symm
   rw [smul_smul,← sq,a2,one_smul] at h2
   exact h2
private noncomputable def a9 (τ:ℍ):ℂ:=aa τ^2
private lemma j2:a9=aa*aa:=by
 ext τ;simp [a9,sq]
private lemma cC (τ:ℍ):a9 τ≠0:=pow_ne_zero 2 (cG τ)
private lemma ex:MDiff a9:=eD.pow 2
private lemma ea (γ:SL(2,ℤ)) (a1:γ∈nd 2):
   a9∣[(8:ℤ)] γ=a9:=by
 rw [j2,show (8:ℤ)=4+4 by norm_num,ModularForm.mul_slash_SL2,
   eg γ a1]
 ext τ
 simp only [Pi.mul_apply,nC,smul_eq_mul]
 have a0:=cQ γ.1
 linear_combination (aa τ*aa τ)*a0
private lemma eo:a9∣[(8:ℤ)] W2=a9:=by
 ext τ
 have hW: (a9∣[(8:ℤ)] W2) τ=a9 (W2•τ)* (2* (τ:ℂ)^2)^ (-4:ℤ):=by
   simpa using bl 4 a9 τ
 rw [hW]
 have h:=congrFun cf τ
 have a1: (aa∣[(4:ℤ)] W2) τ=aa (W2•τ)* (2* (τ:ℂ)^2)^ (-2:ℤ):=by
   simpa using bl 2 aa τ
 rw [a1] at h
 have a0:=congrArg (fun x:ℂ=>x^2) h
 have hpow: ((2* (τ:ℂ)^2)^ (-2:ℤ))^2=(2* (τ:ℂ)^2)^ (-4:ℤ):=by
   rw [← zpow_natCast,← zpow_mul];norm_num
 rw [mul_pow,hpow] at a0
 exact a0
private lemma en (τ:ℍ):
   a9 τ=Periodic.qParam 1 τ*
     (∏' n:ℕ,(1-nH n τ)^8)*
     (∏' n:ℕ,(1-nH n (a7 τ))^8):=by
 simp only [a9,aa,nx,mul_pow,← pow_mul]
 have hq:Periodic.qParam 24 (τ:ℂ)^8*Periodic.qParam 24 (a7 τ:ℂ)^8=
     Periodic.qParam 1 τ:=by
   simp only [Periodic.qParam,aB,← nM,← Complex.exp_add]
   congr 1;push_cast;ring
 have a0: (∏' n:ℕ,(1-nH n τ))^8=
     ∏' n:ℕ,(1-nH n τ)^8:=
   ((ModularForm.multipliableLocallyUniformlyOn_eta.multipliable τ.2).tprod_pow 8).symm
 have a1: (∏' n:ℕ,(1-nH n (a7 τ)))^8=
     ∏' n:ℕ,(1-nH n (a7 τ))^8:=
   ((ModularForm.multipliableLocallyUniformlyOn_eta.multipliable (a7 τ).2).tprod_pow 8).symm
 rw [a0,a1]
 linear_combination (∏' n,(1-nH n τ)^8)*
   (∏' n,(1-nH n (a7 τ))^8)*hq
private lemma eR (k:ℕ):
   Tendsto (fun q:ℂ↦∏' n:ℕ,(1-q^ (n+1))^k) (𝓝 0) (𝓝 1):=by
 have a0:Tendsto (fun q:ℂ↦∏' n:ℕ,(1-q^ (n+1))) (𝓝 0) (𝓝 1):=by
   have :=tendsto_tprod_one_add_of_dominated_convergence (𝓕:=𝓝 (0:ℂ)) (g:=0)
     (f:=fun (q:ℂ) (n:ℕ)↦-q^ (n+1)) (bound:=fun n↦ (1/2:ℝ)^ (n+1))
   simp only [Pi.zero_apply,norm_neg,norm_pow,add_zero,tprod_one] at this
   simp_rw [sub_eq_add_neg]
   refine this
     (by simpa only [pow_succ'] using (summable_geometric_of_abs_lt_one (by norm_num)).mul_left _)
     (fun m↦by simpa using ((continuous_pow (M:=ℂ) (m+1)).tendsto 0).neg) ?_
   filter_upwards [nm (0:ℂ) (by norm_num : (0:ℝ)<1/2)] with q hq m
   exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq).le _
 have hpow:=a0.pow k
 rw [one_pow] at hpow
 refine hpow.congr' ?_
 filter_upwards [nm (0:ℂ) zero_lt_one] with q hq
 exact ((ModularForm.multipliable_one_sub_pow (mem_ball_zero_iff.mp hq)).tprod_pow k).symm
private lemma fe:
   Tendsto (fun τ:ℍ↦ (∏' n:ℕ,(1-nH n τ)^8)*
     (∏' n:ℕ,(1-nH n (a7 τ))^8)) atImInfty (𝓝 1):=by
 have h1:=(eR 8).comp (oj one_pos)
 have a0:Tendsto (fun τ:ℍ↦Periodic.qParam 1 τ^2) atImInfty (𝓝 0):=by
   have ht:=((continuous_pow (M:=ℂ) 2).tendsto 0).comp (oj one_pos)
   rw [zero_pow two_ne_zero] at ht
   exact ht
 have h2:=(eR 8).comp a0
 have hmul:=h1.mul h2
 rw [mul_one] at hmul
 refine hmul.congr fun τ=> ?_
 simp only [nn,nH]
 congr 2
 ext n
 have a1:Periodic.qParam 1 (a7 τ:ℂ)=Periodic.qParam 1 τ^2:=by
   simp only [Periodic.qParam,aB,ofReal_one,div_one,← nM]
   congr 1;push_cast;ring
 rw [a1]
private lemma e7:IsZeroAtImInfty a9:=by
 apply Tendsto.congr (fun τ=> (en τ).symm)
 rw [show (0:ℂ)=0*1 by ring]
 have h:=(oj one_pos).mul fe
 simpa only [mul_assoc] using h
private lemma iG: (fun τ:ℍ↦Real.exp (-2*π*τ.im))=O[atImInfty] a9:=by
 refine .of_bound 2 ?_
 have a2:=fe.eventually
   (nm 1 (by norm_num : (0:ℝ)<1/2))
 filter_upwards [a2] with τ a3
 rw [en,mul_assoc (Periodic.qParam 1 τ),norm_mul,
   Real.norm_of_nonneg (Real.exp_pos _).le]
 have a1: ‖Periodic.qParam 1 τ‖ =Real.exp (-2*π*τ.im):=by
   rw [Periodic.norm_qParam]
   change Real.exp (-2*π*τ.im/1)=Real.exp (-2*π*τ.im)
   ring_nf
 rw [← a1]
 have af: ‖(∏' n,(1-nH n τ)^8)*
     (∏' n,(1-nH n (a7 τ))^8)-1‖ <1/2:=by
   rwa [Complex.dist_eq] at a3
 have h1:=norm_sub_norm_le 1 ((∏' n,(1-nH n τ)^8)*
     (∏' n,(1-nH n (a7 τ))^8))
 have a0:1/2≤ ‖(∏' n,(1-nH n τ)^8)*
     (∏' n,(1-nH n (a7 τ))^8)‖ :=by
   rw [norm_one,norm_sub_rev] at h1;linarith
 linarith [norm_nonneg (Periodic.qParam 1 τ),
   mul_le_mul_of_nonneg_left a0 (norm_nonneg (Periodic.qParam 1 τ))]
private noncomputable def gF:CuspForm ao 8 where
 toFun:=a9
 slash_action_eq':=by
   rintro _ ⟨γ,a0,rfl⟩
   exact ea γ a0
 holo':=ex
 zero_at_cusps' hc:=iC (ε:=1) ea
   (by simpa using eo) e7 hc
private noncomputable def ax:ModularForm ao 8:=gF
private lemma dg:
   Set.EqOn (cuspFunction 1 a9)
     (fun q↦q* (∏' n:ℕ,(1-q^ (n+1))^8)* (∏' n:ℕ,(1- (q^2)^ (n+1))^8))
     (nR 0 1):=by
 intro q hq
 by_cases a0:q=0
 · subst a0
   simp only [zero_mul]
   exact Periodic.cuspFunction_zero_of_zero_at_inf one_pos
     e7.zero_at_infty_comp_ofComplex
 · have a2:=Periodic.im_invQParam_pos_of_norm_lt_one one_pos
     (by simpa [dist_zero_right] using hq) a0
   let τ:ℍ:=⟨Periodic.invQParam 1 q,a2⟩
   have a1:Periodic.qParam 1 τ=q:=Periodic.qParam_right_inv one_ne_zero a0
   have a3:Periodic.qParam 1 (a7 τ:ℂ)=q^2:=by
     rw [← a1]
     simp only [Periodic.qParam,aB,ofReal_one,div_one,← nM]
     congr 1;push_cast;ring
   simp only [cuspFunction,Periodic.cuspFunction_eq_of_nonzero 1 _ a0,nn,
     ofComplex_apply_of_im_pos a2]
   rw [en τ]
   simp only [nH,a1,a3]
private lemma i8 {ι:Type*} (s:Finset ι) (a:ι →ℂ):
   ‖(∏i∈s,(1+a i))-1‖ ≤Real.exp (∑i∈s, ‖a i‖)-1:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert x s hx ih=>
   rw [Finset.prod_insert hx,Finset.sum_insert hx,Real.exp_add]
   set P:=∏i∈s,(1+a i)
   set S:=∑i∈s, ‖a i‖
   have a0: (1+a x)*P-1=(P-1)+a x* (P-1)+a x:=by ring
   have h1: ‖(1+a x)*P-1‖ ≤ ‖P-1‖ + ‖a x‖ * ‖P-1‖ + ‖a x‖ :=by
     rw [a0]
     calc ‖(P-1)+a x* (P-1)+a x‖
         ≤ ‖(P-1)+a x* (P-1)‖ + ‖a x‖ :=norm_add_le _ _
       _≤ ‖P-1‖ + ‖a x* (P-1)‖ + ‖a x‖ :=by gcongr;exact norm_add_le _ _
       _= ‖P-1‖ + ‖a x‖ * ‖P-1‖ + ‖a x‖ :=by rw [norm_mul]
   have h2: ‖P-1‖ + ‖a x‖ * ‖P-1‖ + ‖a x‖ =(1+ ‖a x‖)* (‖P-1‖ +1)-1:=by ring
   have a1:1+ ‖a x‖ ≤Real.exp ‖a x‖ :=by linarith [Real.add_one_le_exp ‖a x‖]
   have hP: ‖P-1‖ +1≤Real.exp S:=by linarith
   have hmul: (1+ ‖a x‖)* (‖P-1‖ +1)≤Real.exp ‖a x‖ *Real.exp S:=
     mul_le_mul a1 hP (by positivity) (Real.exp_pos _).le
   linarith
private lemma i7 {f:ℂ→ℂ} {m:ℕ}
   (hf:AnalyticAt ℂ f 0)
   (hO:∃C>0,∀ᶠ q in 𝓝 (0:ℂ), ‖f q‖ ≤C* ‖q‖ ^ (m+1)):
   ∀j≤ m,iteratedDeriv j f 0=0:=by
 let p:FormalMultilinearSeries ℂ ℂ ℂ:=
   FormalMultilinearSeries.ofScalars ℂ (fun n↦iteratedDeriv n f 0/n.factorial)
 obtain ⟨r,a1⟩:=hf.hasFPowerSeriesAt
 have cy:0<r:=a1.r_pos
 have al:∀j,(j.factorial:ℂ)⁻¹*iteratedDeriv j f 0=p.coeff j:=fun j=>by
   simp [p,FormalMultilinearSeries.coeff_ofScalars,div_eq_inv_mul]
 obtain ⟨r0,b1,bz⟩:∃r0:ℝ,0<r0∧ENNReal.ofReal r0<r:=by
   rcases eq_or_ne r ⊤ with rfl | a3
   · exact ⟨1,one_pos,ENNReal.ofReal_lt_top⟩
   · refine ⟨r.toReal/2,half_pos (ENNReal.toReal_pos cy.ne' a3), ?_⟩
     rw [ENNReal.ofReal_div_of_pos two_pos,ENNReal.ofReal_toReal a3,ENNReal.ofReal_ofNat]
     exact ENNReal.half_lt_self cy.ne' a3
 intro j
 induction j using oi with
 | h j ih=>
   intro hn
   have cL:∀i<j,p.coeff i=0:=fun i hi=>by
     rw [← al i,ih i hi (by omega),mul_zero]
   suffices hpj:p.coeff j=0 by
     have hc:=al j
     rw [hpj] at hc
     exact (mul_eq_zero.mp hc).resolve_left
       (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
   obtain ⟨C,a0,c1⟩:=hO
   rw [Metric.eventually_nhds_iff] at c1
   obtain ⟨δ,h4,f3⟩:=c1
   have d0:∀ᶠ q:ℂ in 𝓝 (0:ℂ),
       f q=q^j* (p.coeff j+q*∑' k:ℕ,p.coeff (k+j+1)*q^k):=by
     filter_upwards [nm (0:ℂ) b1] with q hq
     have d2:q∈Metric.eball (0:ℂ) r:=by
       rw [Metric.mem_eball,edist_zero_right,← ofReal_norm]
       exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hq).le) bz
     have ch:=a1.hasSum (by simpa using d2)
     rw [zero_add] at ch
     have a2:HasSum (fun n:ℕ↦p.coeff n*q^n) (f q):=by
       refine ch.congr_fun fun n=> ?_
       rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,mul_comm]
     rw [← hasSum_nat_add_iff' (j+1)] at a2
     have gK:∑i∈n3 (j+1),p.coeff i*q^i=p.coeff j*q^j:=by
       rw [n6,Finset.sum_eq_zero (fun i hi=>by
         rw [cL i (Finset.mem_range.mp hi),zero_mul]),zero_add]
     rw [gK] at a2
     have cF:=a2.tsum_eq
     have h3:∑' k:ℕ,p.coeff (k+ (j+1))*q^ (k+ (j+1))=
         q^ (j+1)*∑' k:ℕ,p.coeff (k+j+1)*q^k:=by
       rw [← tsum_mul_left]
       refine tsum_congr fun k=> ?_
       rw [show k+ (j+1)=k+j+1 by omega,pow_add];ring
     rw [h3] at cF
     linear_combination-cF
   have d3:Tendsto (fun q:ℂ↦f q/q^j) (𝓝[≠] (0:ℂ)) (𝓝 0):=by
     rw [Metric.tendsto_nhds]
     intro ε hε
     rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff]
     refine ⟨min δ (min 1 (ε/ (2*C))),lt_min h4 (lt_min one_pos (by positivity)),fun q hq ai=> ?_⟩
     have h0:dist q 0<δ:=lt_of_lt_of_le hq (min_le_left _ _)
     have h5: ‖q‖ <1:=by
       rw [← dist_zero_right];exact lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _))
     have af: ‖q‖ <ε/ (2*C):=by
       rw [← dist_zero_right];exact lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _))
     have hbound:=f3 h0
     rw [dist_zero_right,norm_div,norm_pow]
     have h6:0< ‖q‖ :=norm_pos_iff.mpr ai
     have cN: ‖q‖ ^ (m+1)/ ‖q‖ ^j≤ ‖q‖ :=by
       have h1: ‖q‖ ^ (m+1)= ‖q‖ ^j* ‖q‖ ^ (m+1-j):=by
         rw [← pow_add,Nat.add_sub_cancel' (by omega)]
       rw [h1,mul_div_cancel_left₀ _ (pow_ne_zero j h6.ne')]
       exact pow_le_of_le_one (norm_nonneg _) h5.le (by omega)
     calc ‖f q‖ / ‖q‖ ^j
         ≤C* ‖q‖ ^ (m+1)/ ‖q‖ ^j:=div_le_div_of_nonneg_right hbound (by positivity)
       _=C* (‖q‖ ^ (m+1)/ ‖q‖ ^j):=by ring
       _≤C* ‖q‖ :=mul_le_mul_of_nonneg_left cN a0.le
       _<C* (ε/ (2*C)):=mul_lt_mul_of_pos_left af a0
       _=ε/2:=by field_simp [a0.ne']
       _<ε:=half_lt_self hε
   have e3:Tendsto (fun q:ℂ↦f q/q^j) (𝓝[≠] (0:ℂ)) (𝓝 (p.coeff j)):=by
     have b2: (0:ℝ)<r0/2:=half_pos b1
     have cI:Summable (fun n:ℕ↦ ‖p.coeff n‖ * (r0/2)^n):=by
       let r3:ℝ:=3*r0/4
       have b3:0<r3:=by dsimp [r3];linarith
       have f0:ENNReal.ofReal r3<r:=
         lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by dsimp [r3];linarith)) bz
       have e4: ((r3:ℝ):ℂ)∈Metric.eball (0:ℂ) r:=by
         rw [Metric.mem_eball,edist_zero_right,← ofReal_norm,Complex.norm_real,
           Real.norm_of_nonneg b3.le]
         exact f0
       have h7:Summable (fun n:ℕ↦p n (fun _=> ((r3:ℝ):ℂ))):=
         (a1.hasSum (by simpa using e4)).summable
       have hh:=Metric.tendsto_atTop.mp h7.tendsto_atTop_zero 1 one_pos
       obtain ⟨N,hN⟩:=hh
       have eN:Summable (fun k:ℕ↦ (2/3:ℝ)^ (k+N)):=
         (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
       have d1:Summable (fun k:ℕ↦ ‖p.coeff (k+N)‖ * (r0/2)^ (k+N)):=
         eN.of_nonneg_of_le (fun _=>by positivity) (fun k=>by
           have hk:=hN (k+N) (Nat.le_add_left N k)
           rw [dist_zero_right,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,
             norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg b3.le] at hk
           have f1:r0/2=r3* (2/3):=by dsimp [r3];ring
           rw [f1,mul_pow]
           calc ‖p.coeff (k+N)‖ * (r3^ (k+N)* (2/3)^ (k+N))
               =(r3^ (k+N)* ‖p.coeff (k+N)‖)* (2/3)^ (k+N):=by ring
             _≤1* (2/3)^ (k+N):=mul_le_mul_of_nonneg_right hk.le (by positivity)
             _=(2/3)^ (k+N):=one_mul _)
       exact (summable_nat_add_iff N).mp d1
     have c0:Summable (fun k:ℕ↦ ‖p.coeff (k+j+1)‖ * (r0/2)^k):=by
       have h9:=(summable_nat_add_iff (j+1)).mpr cI
       have hmul:=h9.mul_right ((r0/2)^ (j+1))⁻¹
       refine hmul.congr fun k=> ?_
       rw [pow_add (r0/2) k (j+1),mul_assoc,mul_assoc,
         mul_inv_cancel₀ (pow_ne_zero _ b2.ne'),mul_one,
         show k+ (j+1)=k+j+1 by omega]
     let M:=∑' k:ℕ, ‖p.coeff (k+j+1)‖ * (r0/2)^k
     have hl:0≤M:=tsum_nonneg fun k=>by positivity
     have f2:Tendsto (fun q:ℂ↦p.coeff j+q*∑' k:ℕ,p.coeff (k+j+1)*q^k)
         (𝓝[≠] (0:ℂ)) (𝓝 (p.coeff j)):=by
       rw [Metric.tendsto_nhds]
       intro ε hε
       rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff]
       refine ⟨min (r0/2) (ε/ (M+1)),lt_min b2 (by positivity),fun q hq _=> ?_⟩
       rw [dist_eq_norm,add_sub_cancel_left,norm_mul]
       have cx: ‖q‖ ≤r0/2:=by
         rw [← dist_zero_right];exact (lt_of_lt_of_le hq (min_le_left _ _)).le
       have af: ‖q‖ <ε/ (M+1):=by
         rw [← dist_zero_right];exact lt_of_lt_of_le hq (min_le_right _ _)
       have c3:Summable (fun k:ℕ↦ ‖p.coeff (k+j+1)*q^k‖):=
         c0.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>by
           rw [norm_mul,norm_pow]
           exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) cx k) (norm_nonneg _))
       have hle:‖∑' k:ℕ,p.coeff (k+j+1)*q^k‖ ≤M:=
         (norm_tsum_le_tsum_norm c3).trans<| Summable.tsum_le_tsum (fun k=>by
           rw [norm_mul,norm_pow]
           exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) cx k) (norm_nonneg _))
           c3 c0
       calc ‖q‖ *‖∑' k:ℕ,p.coeff (k+j+1)*q^k‖
           ≤ ‖q‖ *M:=mul_le_mul_of_nonneg_left hle (norm_nonneg _)
         _≤ ‖q‖ * (M+1):=mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
         _< (ε/ (M+1))* (M+1):=mul_lt_mul_of_pos_right af (by linarith)
         _=ε:=by field_simp [(by linarith :M+1≠0)]
     refine f2.congr' ?_
     filter_upwards [nhdsWithin_le_nhds d0,self_mem_nhdsWithin] with q hq ai
     rw [hq,mul_div_cancel_left₀ _ (pow_ne_zero j ai)]
   exact tendsto_nhds_unique e3 d3
private lemma iw (u:ℂ) (k:ℕ):
   ‖u^k-1‖ ≤ (1+ ‖u-1‖)^k-1:=by
 induction k with
 | zero=>simp
 | succ k ih=>
   rw [pow_succ,pow_succ]
   have a0:u^k*u-1=(u^k-1)+ (u^k-1)* (u-1)+ (u-1):=by ring
   rw [a0]
   have a1: ‖(u^k-1)+ (u^k-1)* (u-1)+ (u-1)‖ ≤
       ‖u^k-1‖ + ‖u^k-1‖ * ‖u-1‖ + ‖u-1‖ :=by
     calc ‖(u^k-1)+ (u^k-1)* (u-1)+ (u-1)‖
         ≤ ‖(u^k-1)+ (u^k-1)* (u-1)‖ + ‖u-1‖ :=norm_add_le _ _
       _≤ ‖u^k-1‖ + ‖(u^k-1)* (u-1)‖ + ‖u-1‖ :=by gcongr;exact norm_add_le _ _
       _= ‖u^k-1‖ + ‖u^k-1‖ * ‖u-1‖ + ‖u-1‖ :=by rw [norm_mul]
   have hn:=norm_nonneg (u-1)
   nlinarith
private lemma dd (d k:ℕ) (hd:0<d) (m:ℕ):
   ∃a:ℤ,((m.factorial:ℂ)⁻¹*
     iteratedDeriv m (fun q:ℂ↦∏' n:ℕ,(1- (q^d)^ (n+1))^k) 0)=a:=by
 let g:ℂ→ℂ:=fun q=>∏' n:ℕ,(1- (q^d)^ (n+1))^k
 let P:Polynomial ℤ:=∏n∈n3 (m+1),(1-nK^ (d* (n+1)))^k
 let R:ℂ→ℂ:=fun q=>∏' n:ℕ,(1- (q^d)^ (n+m+2))^k
 have af:∀q∈nR (0:ℂ) 1,
     g q=(nX q P)*R q:=by
   intro q hq
   have h5: ‖q^d‖ <1:=by
     rw [norm_pow]
     exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) (by omega)
   have bz:Multipliable fun n:ℕ↦1- (q^d)^ ((n+ (m+1))+1):=by
     simp_rw [sub_eq_add_neg]
     apply multipliable_one_add_of_summable
     have a1:=(summable_nat_add_iff (m+2)).mpr
       (summable_geometric_of_lt_one (norm_nonneg (q^d)) h5)
     exact a1.congr fun n=>by
       rw [norm_neg,norm_pow (q^d),show n+ (m+2)=n+ (m+1)+1 by omega]
   have c0:Multipliable fun n:ℕ↦ (1- (q^d)^ ((n+ (m+1))+1))^k:=
     bz.pow k
   have cF:HasProd (fun n:ℕ↦ (1- (q^d)^ (n+1))^k)
       ((∏n∈n3 (m+1),(1- (q^d)^ (n+1))^k)*
         ∏' n:ℕ,(1- (q^d)^ ((n+ (m+1))+1))^k):=
     HasProd.prod_range_mul (f:=fun n:ℕ↦ (1- (q^d)^ (n+1))^k) (k:=m+1)
       c0.hasProd
   have ht:=cF.tprod_eq
   dsimp [g,R]
   rw [ht]
   congr 1
   simp only [P,map_prod,map_pow,map_sub,map_one,Polynomial.aeval_X]
   apply Finset.prod_congr rfl
   intro n _
   rw [pow_mul]
 have al:∀q∈nR (0:ℂ) (1/2),(nX q P:ℂ)≠0:=by
   intro q hq
   simp only [P,map_prod,map_pow,map_sub,map_one,Polynomial.aeval_X]
   rw [Finset.prod_ne_zero_iff]
   intro n _
   apply pow_ne_zero
   rw [sub_ne_zero]
   intro heq
   have h1: ‖q^ (d* (n+1))‖ =1:=by rw [← heq,norm_one]
   have h2: ‖q^ (d* (n+1))‖ <1:=by
     rw [norm_pow]
     exact pow_lt_one₀ (norm_nonneg _) (lt_trans (mem_ball_zero_iff.mp hq) (by norm_num))
       (Nat.mul_pos hd (Nat.succ_pos n)).ne'
   linarith
 have ch:DifferentiableOn ℂ g (nR 0 1):=by
   refine (nr k).comp
     (differentiable_pow d).differentiableOn ?_
   intro q hq
   rw [mem_ball_zero_iff,norm_pow]
   exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) (by omega)
 have ai:DifferentiableOn ℂ (fun q:ℂ↦ (nX q P:ℂ)) (nR 0 1):=by
   have : (fun q:ℂ↦ (nX q P:ℂ))=fun q=> (P.map (nP ℂ)).eval q:=by
     ext q;simp [Polynomial.aeval_def,Polynomial.eval_map]
   rw [this]
   exact (P.map (nP ℂ)).differentiable.differentiableOn
 have c1:DifferentiableOn ℂ R (nR 0 (1/2)):=by
   have hdiv:DifferentiableOn ℂ (fun q=>g q/ (nX q P:ℂ)) (nR 0 (1/2)):=
     (ch.mono (Metric.ball_subset_ball (by norm_num))).div
       (ai.mono (Metric.ball_subset_ball (by norm_num))) al
   refine hdiv.congr fun q hq=> ?_
   have h4:q∈nR (0:ℂ) 1:=Metric.ball_subset_ball (by norm_num) hq
   rw [af q h4,mul_div_cancel_left₀ _ (al q hq)]
 have a0:AnalyticAt ℂ R 0:=
   c1.analyticAt (nm (0:ℂ) (by norm_num))
 have d3:∃C>0,∀ᶠ q in 𝓝 (0:ℂ), ‖R q-1‖ ≤C* ‖q‖ ^ (m+1):=by
   let C:ℝ:=(2* (k:ℝ)+1)*Real.exp (2* (k:ℝ)+1)
   refine ⟨C,by positivity, ?_⟩
   filter_upwards [nm (0:ℂ) (by norm_num : (0:ℝ)<1/2)] with q hq
   have e4: ‖q‖ <1/2:=mem_ball_zero_iff.mp hq
   have b2: ‖q^d‖ ≤ ‖q‖ :=by
     rw [norm_pow];exact pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
   have a2: ‖q^d‖ <1/2:=lt_of_le_of_lt b2 e4
   have b1:Multipliable fun n:ℕ↦1- (q^d)^ (n+m+2):=by
     simp_rw [sub_eq_add_neg]
     apply multipliable_one_add_of_summable
     have a1:=(summable_nat_add_iff (m+2)).mpr
       (summable_geometric_of_lt_one (norm_nonneg (q^d)) (lt_trans a2 (by norm_num)))
     exact a1.congr fun n=>by
       rw [norm_neg,norm_pow (q^d),show n+ (m+2)=n+m+2 by omega]
   have cy:R q=(∏' n:ℕ,(1- (q^d)^ (n+m+2)))^k:=
     b1.tprod_pow k
   let S0:ℝ:= ‖q^d‖ ^ (m+2)/ (1- ‖q^d‖)
   have hl:S0≤2* ‖q‖ ^ (m+1):=by
     have f0:1/2≤1- ‖q^d‖ :=by linarith
     have hpow: ‖q^d‖ ^ (m+2)≤ ‖q‖ ^ (m+1):=calc
       ‖q^d‖ ^ (m+2)≤ ‖q‖ ^ (m+2):=pow_le_pow_left₀ (norm_nonneg _) b2 _
       _= ‖q‖ ^ (m+1)* ‖q‖ :=pow_succ _ _
       _≤ ‖q‖ ^ (m+1)*1:=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
       _= ‖q‖ ^ (m+1):=mul_one _
     calc S0= ‖q^d‖ ^ (m+2)/ (1- ‖q^d‖):=rfl
       _≤ ‖q^d‖ ^ (m+2)/ (1/2):=div_le_div_of_nonneg_left (by positivity) (by norm_num) f0
       _=2* ‖q^d‖ ^ (m+2):=by ring
       _≤2* ‖q‖ ^ (m+1):=by linarith
   have h7:0≤S0:=div_nonneg (by positivity) (by linarith)
   have h9: ‖(∏' n:ℕ,(1- (q^d)^ (n+m+2)))-1‖ ≤Real.exp S0-1:=by
     have d2:Tendsto (fun N:ℕ↦ ‖(∏n∈n3 N,(1- (q^d)^ (n+m+2)))-1‖)
         atTop (𝓝 ‖(∏' n:ℕ,(1- (q^d)^ (n+m+2)))-1‖):=
       ((b1.hasProd.tendsto_prod_nat).sub tendsto_const_nhds).norm
     refine le_of_tendsto d2 (Eventually.of_forall fun N=> ?_)
     have hb:=i8 (n3 N) (fun n=>-(q^d)^ (n+m+2))
     have heq: (∏n∈n3 N,(1+-(q^d)^ (n+m+2)))=
         ∏n∈n3 N,(1- (q^d)^ (n+m+2)):=
       Finset.prod_congr rfl fun _ _=>by ring
     rw [heq] at hb
     refine hb.trans ?_
     have cx: (∑n∈n3 N,‖-(q^d)^ (n+m+2)‖)≤S0:=by
       have gK:Summable (fun n:ℕ↦ ‖q^d‖ ^ (m+2)* ‖q^d‖ ^n):=
         (summable_geometric_of_lt_one (norm_nonneg _) (lt_trans a2 (by norm_num))).mul_left _
       have h6:∑' n:ℕ, ‖q^d‖ ^ (m+2)* ‖q^d‖ ^n=S0:=by
         rw [tsum_mul_left,tsum_geometric_of_lt_one (norm_nonneg _) (lt_trans a2 (by norm_num))]
         ring
       rw [← h6]
       calc ∑n∈n3 N,‖-(q^d)^ (n+m+2)‖
           =∑n∈n3 N, ‖q^d‖ ^ (m+2)* ‖q^d‖ ^n:=
             n8 rfl fun n _=>by
               rw [norm_neg,norm_pow,show n+m+2=(m+2)+n by omega,pow_add]
         _≤∑' n:ℕ, ‖q^d‖ ^ (m+2)* ‖q^d‖ ^n:=
             gK.sum_le_tsum (n3 N) (fun _ _=>by positivity)
     exact sub_le_sub_right (Real.exp_le_exp.mpr cx) 1
   have b3: ‖R q-1‖ ≤Real.exp ((k:ℝ)*S0)-1:=by
     rw [cy]
     have h1:=iw (∏' n:ℕ,(1- (q^d)^ (n+m+2))) k
     have h2: (1+ ‖(∏' n:ℕ,(1- (q^d)^ (n+m+2)))-1‖)^k≤Real.exp ((k:ℝ)*S0):=by
       calc (1+ ‖(∏' n:ℕ,(1- (q^d)^ (n+m+2)))-1‖)^k
           ≤ (Real.exp S0)^k:=pow_le_pow_left₀ (by positivity) (by linarith) k
         _=Real.exp ((k:ℝ)*S0):=by rw [← Real.exp_nat_mul]
     linarith
   have c3:∀x:ℝ,Real.exp x-1≤x*Real.exp x:=fun x=>by
     have h:=Real.add_one_le_exp (-x)
     have hmul:=mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
     rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hmul
     linarith
   have hh: (k:ℝ)*S0≤2* (k:ℝ)+1:=by
     have hn: ‖q‖ ^ (m+1)≤1:=pow_le_one₀ (norm_nonneg _) (by linarith)
     nlinarith
   calc ‖R q-1‖
       ≤Real.exp ((k:ℝ)*S0)-1:=b3
     _≤ ((k:ℝ)*S0)*Real.exp ((k:ℝ)*S0):=c3 _
     _≤ ((k:ℝ)* (2* ‖q‖ ^ (m+1)))*Real.exp (2* (k:ℝ)+1):=by gcongr
     _≤C* ‖q‖ ^ (m+1):=by
         dsimp [C]
         have :0≤ ‖q‖ ^ (m+1)*Real.exp (2* (k:ℝ)+1):=by positivity
         nlinarith
 have a3:∀j≤ m,iteratedDeriv j (fun q=>R q-1) 0=0:=
   i7 (a0.sub analyticAt_const) d3
 have f2:R 0=1:=by
   have h0:=a3 0 (Nat.zero_le m)
   rw [iteratedDeriv_zero] at h0
   exact sub_eq_zero.mp h0
 have f3:∀j,1≤j → j≤ m → iteratedDeriv j R 0=0:=by
   intro j hr h3
   have h0:=a3 j h3
   have eN:iteratedDeriv j (fun q=>R q-1) 0=
       iteratedDeriv j R 0-iteratedDeriv j (fun _:ℂ=> (1:ℂ)) 0:=
     iteratedDeriv_sub (a0.contDiffAt.of_le le_top) contDiffAt_const
   rw [eN,iteratedDeriv_const,if_neg (by omega),sub_zero] at h0
   exact h0
 have f1:g=ᶠ[𝓝 (0:ℂ)] ((fun q=> (nX q P:ℂ))*R):=by
   filter_upwards [nm (0:ℂ) zero_lt_one] with q hq
   exact af q hq
 have cI:ContDiffAt ℂ m (fun q:ℂ↦ (nX q P:ℂ)) 0:=
   (ai.analyticAt (nm (0:ℂ) zero_lt_one)).contDiffAt.of_le le_top
 have cL:ContDiffAt ℂ m R 0:=a0.contDiffAt.of_le le_top
 have d0:iteratedDeriv m g 0=iteratedDeriv m (fun q:ℂ↦ (nX q P:ℂ)) 0:=by
   rw [f1.iteratedDeriv_eq,iteratedDeriv_mul cI cL]
   rw [Finset.sum_eq_single m]
   · simp [f2]
   · intro i hi hu
     have ho:i< m:=by have :=Finset.mem_range.mp hi;omega
     rw [f3 (m-i) (by omega) (by omega),mul_zero]
   · intro hnot;exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
 refine ⟨P.coeff m, ?_⟩
 change (m.factorial:ℂ)⁻¹*iteratedDeriv m g 0=(P.coeff m:ℂ)
 rw [d0]
 have d1:∀Q:Polynomial ℤ,∀n:ℕ,
     (n.factorial:ℂ)⁻¹*iteratedDeriv n (fun q:ℂ↦ (nX q Q:ℂ)) 0=(Q.coeff n:ℂ):=by
   intro Q n
   have e3: (fun q:ℂ↦ (nX q Q:ℂ))=fun q=> (Q.map (nP ℂ)).eval q:=by
     ext q;simp [Polynomial.aeval_def,Polynomial.eval_map]
   rw [e3]
   have cN:∀k:ℕ,∀R0:Polynomial ℂ,
       iteratedDeriv k (fun q:ℂ↦R0.eval q) 0=(oh^[k] R0).eval 0:=by
     intro k
     induction k with
     | zero=>intro R0;simp
     | succ k ih=>
       intro R0
       rw [iteratedDeriv_succ',Function.iterate_succ_apply]
       have hd:deriv (fun q:ℂ↦R0.eval q)=fun q=> (oh R0).eval q:=by
         ext q;exact Polynomial.deriv R0
       rw [hd,ih]
   rw [cN n (Q.map (nP ℂ)),← Polynomial.coeff_zero_eq_eval_zero,
     Polynomial.coeff_iterate_derivative,zero_add,Nat.descFactorial_self,
     Polynomial.coeff_map,Int.coe_castRingHom,nsmul_eq_mul]
   field_simp [Nat.factorial_ne_zero]
 exact d1 P m
private lemma dc:
   (qExpansion 1 (ax:ℍ→ℂ)).coeff 0=0:=
 CuspFormClass.qExpansion_coeff_zero gF one_pos ar
private lemma eT:
   (qExpansion 1 (ax:ℍ→ℂ)).coeff 1=1:=by
 have a0: (0:ℂ)∈nR (0:ℂ) 1:=Metric.mem_ball_self one_pos
 have h1:DifferentiableOn ℂ (fun q:ℂ↦∏' n:ℕ,(1-q^ (n+1))^8) (nR 0 1):=
   nr 8
 have h2:DifferentiableOn ℂ (fun q:ℂ↦∏' n:ℕ,(1- (q^2)^ (n+1))^8) (nR 0 1):=by
   refine h1.comp (differentiable_pow 2).differentiableOn fun q hq=> ?_
   rw [mem_ball_zero_iff,norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) two_ne_zero
 calc (qExpansion 1 (ax:ℍ→ℂ)).coeff 1
     =derivWithin (cuspFunction 1 a9) (nR 0 1) 0:=by
       rw [show (ax:ℍ→ℂ)=a9 from rfl]
       simp [qExpansion_coeff,← derivWithin_of_isOpen Metric.isOpen_ball a0]
   _=derivWithin (fun q:ℂ↦q* (∏' n:ℕ,(1-q^ (n+1))^8)*
         (∏' n:ℕ,(1- (q^2)^ (n+1))^8)) (nR 0 1) 0:=
       derivWithin_congr dg (dg a0)
   _=1:=by
       let G:ℂ→ℂ:=fun q=> (∏' n:ℕ,(1-q^ (n+1))^8)*
           (∏' n:ℕ,(1- (q^2)^ (n+1))^8)
       have a2:DifferentiableWithinAt ℂ G (nR 0 1) 0:=(h1.mul h2) 0 a0
       have a1: (fun q:ℂ↦q* (∏' n:ℕ,(1-q^ (n+1))^8)*
           (∏' n:ℕ,(1- (q^2)^ (n+1))^8))=fun q:ℂ↦q*G q:=by
         ext q;dsimp [G];ring
       rw [a1,derivWithin_fun_mul differentiableWithinAt_fun_id a2,
         derivWithin_id' _ _ (Metric.isOpen_ball.uniqueDiffWithinAt a0)]
       simp [G]
private lemma ii (m:ℕ):
   ∃a:ℤ,(qExpansion 1 (ax:ℍ→ℂ)).coeff m=a:=by
 let f1:ℂ→ℂ:=fun q=>∏' n:ℕ,(1- (q^1)^ (n+1))^8
 let f2:ℂ→ℂ:=fun q=>∏' n:ℕ,(1- (q^2)^ (n+1))^8
 have a0:AnalyticAt ℂ f1 0:=
   ((nr 8).congr fun q _=>by simp [f1]).analyticAt
     (nm (0:ℂ) zero_lt_one)
 have a3:AnalyticAt ℂ f2 0:=by
   have hd:DifferentiableOn ℂ f2 (nR 0 1):=
     (nr 8).comp
       (differentiable_pow 2).differentiableOn fun q hq=>by
         rw [mem_ball_zero_iff,norm_pow]
         exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) two_ne_zero
   exact hd.analyticAt (nm (0:ℂ) zero_lt_one)
 have b1:cuspFunction 1 a9=ᶠ[𝓝 (0:ℂ)] ((id:ℂ→ℂ)* (f1*f2)):=by
   filter_upwards [nm (0:ℂ) zero_lt_one] with q hq
   simpa [f1,f2,mul_assoc] using dg hq
 cases m with
 | zero=>exact ⟨0,by simp [dc]⟩
 | succ m=>
   have ai: (qExpansion 1 (ax:ℍ→ℂ)).coeff (m+1)=
       ((m.factorial:ℂ)⁻¹*iteratedDeriv m (f1*f2) 0):=by
     rw [qExpansion_coeff]
     change (((m+1).factorial:ℂ)⁻¹*iteratedDeriv (m+1) (cuspFunction 1 a9) 0)=_
     rw [b1.iteratedDeriv_eq]
     have af:ContDiffAt ℂ (m+1) (f1*f2) 0:=
       (a0.mul a3).contDiffAt.of_le le_top
     rw [iteratedDeriv_mul contDiffAt_id af]
     rw [Finset.sum_eq_single 1]
     · simp only [Nat.choose_one_right,iteratedDeriv_one,deriv_id,Nat.add_sub_cancel,
         nY,oa,Nat.cast_add,nV]
       field_simp [Nat.factorial_ne_zero]
     · intro i hi c0
       rcases i with _ | _ | i
       · simp
       · exact absurd rfl c0
       · have :iteratedDeriv (i+2) (id:ℂ→ℂ) 0=0:=by
           rw [iteratedDeriv_succ',deriv_id',iteratedDeriv_const,if_neg (by omega)]
         simp [this]
     · intro hnot;exact absurd (Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.succ_pos m))) hnot
   rw [ai,iteratedDeriv_mul (a0.contDiffAt.of_le le_top) (a3.contDiffAt.of_le le_top)]
   have hsum: ((m.factorial:ℂ)⁻¹*∑i∈n3 (m+1),
       (m.choose i:ℂ)*iteratedDeriv i f1 0*iteratedDeriv (m-i) f2 0)=
       ∑i∈n3 (m+1),
         ((i.factorial:ℂ)⁻¹*iteratedDeriv i f1 0)*
         (((m-i).factorial:ℂ)⁻¹*iteratedDeriv (m-i) f2 0):=by
     rw [np]
     refine n8 rfl fun i hi=> ?_
     have bz:i≤ m:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
     rw [Nat.cast_choose (K:=ℂ) bz]
     field_simp [Nat.factorial_ne_zero]
   rw [hsum]
   have al:∀i∈n3 (m+1),∃a:ℤ,
       ((i.factorial:ℂ)⁻¹*iteratedDeriv i f1 0)*
         (((m-i).factorial:ℂ)⁻¹*iteratedDeriv (m-i) f2 0)=a:=by
     intro i _
     obtain ⟨a1,b2⟩:=dd 1 8 one_pos i
     obtain ⟨a2,b3⟩:=dd 2 8 two_pos (m-i)
     exact ⟨a1*a2,by rw [b2,b3,Int.cast_mul]⟩
   choose a ha using al
   refine ⟨∑i∈ (n3 (m+1)).attach,a i.1 i.2, ?_⟩
   rw [Int.cast_sum,← Finset.sum_attach (n3 (m+1))]
   exact n8 rfl fun i _=>ha i.1 i.2
private noncomputable def cS {k:ℤ} (f:ModularForm ao k) (ε:ℂ)
   (hW: (f:ℍ→ℂ)∣[k] W2=ε• (f:ℍ→ℂ))
   (h0: (qExpansion 1 (f:ℍ→ℂ)).coeff 0=0):ModularForm ao (k-8):=by
 have a1:Periodic ((f:ℍ→ℂ)∘ofComplex) 1:=
   nW f ar
 have b3:AnalyticAt ℂ (cuspFunction 1 (f:ℍ→ℂ)) 0:=
   ny f one_pos ar
 have bz:valueAtInfty (f:ℍ→ℂ)=0:=by
   rw [← UpperHalfPlane.qExpansion_coeff_zero one_pos b3 a1]
   exact h0
 have hf_zero:IsZeroAtImInfty (f:ℍ→ℂ):=by
   have a2:=UpperHalfPlane.exp_decay_sub_atImInfty one_pos a1 f.holo' (ModularFormClass.bdd_at_infty f)
   rw [bz] at a2
   simp only [sub_zero,div_one] at a2
   have ch:Tendsto (fun τ:ℍ↦Real.exp (-2*π*τ.im)) atImInfty (𝓝 0):=by
     have :Tendsto (fun τ:ℍ↦-2*π*τ.im) atImInfty atBot:=by
       have h1:Tendsto (fun τ:ℍ↦τ.im) atImInfty atTop:=tendsto_comap
       have h2: (-2*π:ℝ)<0:=by linarith [Real.pi_pos]
       exact Tendsto.const_mul_atTop_of_neg h2 h1
     exact Real.tendsto_exp_atBot.comp this
   exact a2.trans_tendsto ch
 have af: (f:ℍ→ℂ)=O[atImInfty] a9:=
   (hf_zero.exp_decay_atImInfty one_pos a1 f.holo' (ModularFormClass.bdd_at_infty f)).trans
     (by simpa [div_one] using iG)
 have a3:∀γ∈nd 2,
     (fun τ:ℍ↦f τ/a9 τ)∣[k-8] γ=fun τ↦f τ/a9 τ:=by
   intro γ a0
   change ((f:ℍ→ℂ)/a9)∣[k-8] γ=(f:ℍ→ℂ)/a9
   have c1:mapGL ℝ γ∈ao:=⟨γ,a0,rfl⟩
   have c0: (f:ℍ→ℂ)∣[k] γ=(f:ℍ→ℂ):=
     o0 f (mapGL ℝ γ) c1
   rw [ModularForm.div_slash_SL2,c0,ea γ a0]
 have b1: (fun τ:ℍ↦f τ/a9 τ)∣[k-8] W2=
     ε• (fun τ:ℍ↦f τ/a9 τ):=by
   ext τ
   have al:=congrFun hW τ
   have ai:=congrFun eo τ
   simp only [ModularForm.slash_apply,c9,aT,abs_one,Complex.ofReal_one,one_zpow,
     mul_one,nC,smul_eq_mul] at al ai⊢
   have c3:denom W2 τ≠0:=UpperHalfPlane.denom_ne_zero W2 τ
   have hpow:denom W2 τ^ (-(k-8))=denom W2 τ^ (-k)/denom W2 τ^ (-8:ℤ):=by
     rw [← zpow_sub₀ c3];congr 1;ring
   rw [hpow]
   calc f (W2•τ)/a9 (W2•τ)* (denom W2 τ^ (-k)/denom W2 τ^ (-8:ℤ))
       =(f (W2•τ)*denom W2 τ^ (-k))/ (a9 (W2•τ)*denom W2 τ^ (-8:ℤ)):=by ring
     _=(ε*f τ)/a9 τ:=by rw [al,ai]
     _=ε* (f τ/a9 τ):=by ring
 have b2:IsBoundedAtImInfty (fun τ:ℍ↦f τ/a9 τ):=by
   rw [Asymptotics.isBigO_iff] at af
   obtain ⟨C,hC⟩:=af
   refine Asymptotics.IsBigO.of_bound C ?_
   filter_upwards [hC] with τ cx
   rw [norm_div,Pi.one_apply,norm_one,mul_one]
   exact (div_le_iff₀ (norm_pos_iff.mpr (cC τ))).mpr cx
 exact {
   toFun:=fun τ=>f τ/a9 τ
   slash_action_eq':=by rintro _ ⟨γ,a0,rfl⟩;exact a3 γ a0
   holo':=f.holo'.div ex cC
   bdd_at_cusps':=cu a3 b1 b2}
private lemma iB {k:ℤ} (f:ModularForm ao k) (ε:ℂ)
   (hW: (f:ℍ→ℂ)∣[k] W2=ε• (f:ℍ→ℂ))
   (h0: (qExpansion 1 (f:ℍ→ℂ)).coeff 0=0):
   ((cS f ε hW h0:ModularForm ao (k-8)):ℍ→ℂ)∣[k-8] W2=
     ε• ((cS f ε hW h0:ModularForm ao (k-8)):ℍ→ℂ):=by
 ext τ
 have a1:=congrFun hW τ
 have a0:=congrFun eo τ
 change ((fun τ=>f τ/a9 τ)∣[k-8] W2) τ=ε* (f τ/a9 τ)
 simp only [ModularForm.slash_apply,c9,aT,abs_one,Complex.ofReal_one,one_zpow,
   mul_one,nC,smul_eq_mul] at a1 a0⊢
 have a2:denom W2 τ≠0:=UpperHalfPlane.denom_ne_zero W2 τ
 have hpow:denom W2 τ^ (-(k-8))=denom W2 τ^ (-k)/denom W2 τ^ (-8:ℤ):=by
   rw [← zpow_sub₀ a2];congr 1;ring
 rw [hpow]
 calc f (W2•τ)/a9 (W2•τ)* (denom W2 τ^ (-k)/denom W2 τ^ (-8:ℤ))
     =(f (W2•τ)*denom W2 τ^ (-k))/ (a9 (W2•τ)*denom W2 τ^ (-8:ℤ)):=by ring
   _=(ε*f τ)/a9 τ:=by rw [a1,a0]
   _=ε* (f τ/a9 τ):=by ring
private lemma e9 {k:ℤ} (f:ModularForm ao k) (ε:ℂ)
   (hW: (f:ℍ→ℂ)∣[k] W2=ε• (f:ℍ→ℂ))
   (h0: (qExpansion 1 (f:ℍ→ℂ)).coeff 0=0) (τ:ℍ):
   a9 τ* (cS f ε hW h0) τ=f τ:=
 mul_div_cancel₀ (f τ) (cC τ)
private lemma ie {d:ℤ} {f g h:PowerSeries ℂ}
   (hf:∀m,∃a:ℤ,f.coeff m=(d:ℂ)*a)
   (hg:∀m,∃b:ℤ,g.coeff m=b)
   (c1:g.coeff 0=0) (c3:g.coeff 1=1)
   (c0:f=g*h):
   ∀m,∃a:ℤ,h.coeff m=(d:ℂ)*a:=by
 intro m
 induction m using oi with
 | h m ih=>
   have a0:=congrArg (oo (m+1)) c0
   rw [nJ,nh] at a0
   have a3:∑i∈n3 (m+2),g.coeff i*h.coeff (m+1-i)=
       h.coeff m+∑i∈Finset.Ico 2 (m+2),g.coeff i*h.coeff (m+1-i):=by
     rw [Finset.sum_range_eq_add_Ico _ (by omega :0< m+2),c1,zero_mul,zero_add]
     have h1:Finset.Ico 1 (m+2)=insert 1 (Finset.Ico 2 (m+2)):=by
       ext x;simp only [Finset.mem_Ico,Finset.mem_insert];omega
     rw [h1,Finset.sum_insert (by simp),c3,one_mul,Nat.add_sub_cancel]
   rw [a3] at a0
   obtain ⟨af,b1⟩:=hf (m+1)
   have al:∀i∈Finset.Ico 2 (m+2),∃a:ℤ,g.coeff i*h.coeff (m+1-i)=(d:ℂ)*a:=by
     intro i hi
     have ch:=Finset.mem_Ico.mp hi
     obtain ⟨bi,bz⟩:=hg i
     obtain ⟨ai,b2⟩:=ih (m+1-i) (by omega)
     exact ⟨bi*ai,by rw [bz,b2,Int.cast_mul];ring⟩
   choose a1 b3 using al
   refine ⟨af-∑i∈ (Finset.Ico 2 (m+2)).attach,a1 i.1 i.2, ?_⟩
   have a2:∑i∈Finset.Ico 2 (m+2),g.coeff i*h.coeff (m+1-i)=
       (d:ℂ)* ((∑i∈ (Finset.Ico 2 (m+2)).attach,a1 i.1 i.2:ℤ):ℂ):=by
     rw [Int.cast_sum,np,← Finset.sum_attach (Finset.Ico 2 (m+2))]
     exact n8 rfl fun i _=>b3 i.1 i.2
   rw [Int.cast_sub]
   linear_combination b1-a0-a2
private lemma f4 {d:ℤ} {f g:PowerSeries ℂ}
   (hf:∀m,∃a:ℤ,f.coeff m=(d:ℂ)*a)
   (hg:∀m,∃b:ℤ,g.coeff m=b):
   ∀m,∃a:ℤ,(f*g).coeff m=(d:ℂ)*a:=by
 intro m
 rw [nJ,nh]
 have a0:∀i∈n3 (m+1),∃a:ℤ,f.coeff i*g.coeff (m-i)=(d:ℂ)*a:=by
   intro i _
   obtain ⟨a1,a3⟩:=hf i
   obtain ⟨b2,ai⟩:=hg (m-i)
   exact ⟨a1*b2,by rw [a3,ai,Int.cast_mul];ring⟩
 choose a2 af using a0
 refine ⟨∑i∈ (n3 (m+1)).attach,a2 i.1 i.2, ?_⟩
 rw [Int.cast_sum,np,← Finset.sum_attach (n3 (m+1))]
 exact n8 rfl fun i _=>af i.1 i.2
private lemma ia (N:ℕ) (m:ℕ):
   ∃a:ℤ,(qExpansion 1 ((aq.pow N:ModularForm ao (N*2)):ℍ→ℂ)).coeff m=a:=by
 rw [ModularForm.qExpansion_pow one_pos ar]
 induction N generalizing m with
 | zero=>
   rw [pow_zero]
   by_cases hm:m=0
   · subst hm;exact ⟨1,by simp⟩
   · exact ⟨0,by simp [nN,hm]⟩
 | succ N ih=>
   rw [pow_succ]
   have h1:=f4 (d:=1) (f:=(qExpansion 1 (aq:ℍ→ℂ))^N)
     (g:=qExpansion 1 (aq:ℍ→ℂ))
     (fun k=>by obtain ⟨a,ha⟩:=ih k;exact ⟨a,by simpa using ha⟩)
     (fun k=> ⟨b9 k,ca k⟩) m
   obtain ⟨a,ha⟩:=h1
   exact ⟨a,by simpa using ha⟩
private lemma ip (N:ℕ):
   (fun τ:ℍ↦a5 τ^N)∣[(2* (N:ℤ))] W2=
     ((-1:ℂ)^N)• (fun τ:ℍ↦a5 τ^N):=by
 ext τ
 have h1:=congrFun bV τ
 have a0: (a5∣[(2:ℤ)] W2) τ=a5 (W2•τ)* (2* (τ:ℂ)^2)⁻¹:=by
   simpa using bl 1 a5 τ
 rw [a0,Pi.neg_apply] at h1
 rw [bl (N:ℤ) (fun z=>a5 z^N) τ]
 simp only [nC,smul_eq_mul,zpow_neg,zpow_natCast]
 rw [← inv_pow,← mul_pow,h1,neg_eq_neg_one_mul,mul_pow]
private theorem cv (N:ℕ) (d:ℤ) (f:ModularForm ao (2* (N:ℤ)))
   (hW: (f:ℍ→ℂ)∣[2* (N:ℤ)] W2=((-1:ℂ)^N)• (f:ℍ→ℂ))
   (hd:∀m,∃a:ℤ,(qExpansion 1 (f:ℍ→ℂ)).coeff m=(d:ℂ)*a):
   ∃c:ℕ→ℤ,
     ∀τ:ℍ,f τ=∑j∈n3 (N/4+1),
       ((d:ℂ)* (c j:ℂ))*a9 τ^j*a5 τ^ (N-4*j):=by
 induction N using oi with
 | h N ih=>
   obtain ⟨c0,e3⟩:=hd 0
   let eN:ModularForm ao (2* (N:ℤ)):=
     ModularForm.mcast (by ring) (aq.pow N)
   let g:ModularForm ao (2* (N:ℤ)):=f- ((d:ℂ)* (c0:ℂ))•eN
   have a3: (eN:ℍ→ℂ)=fun τ=>a5 τ^N:=by
     ext τ;simp [eN,ModularForm.coe_pow];rfl
   have cy: (eN:ℍ→ℂ)∣[2* (N:ℤ)] W2=((-1:ℂ)^N)• (eN:ℍ→ℂ):=by
     rw [a3];exact ip N
   have a2: (g:ℍ→ℂ)∣[2* (N:ℤ)] W2=((-1:ℂ)^N)• (g:ℍ→ℂ):=by
     change ((f:ℍ→ℂ)- ((d:ℂ)* (c0:ℂ))• (eN:ℍ→ℂ))∣[2* (N:ℤ)] W2=_
     rw [sub_eq_add_neg,SlashAction.add_slash,SlashAction.neg_slash,ModularForm.smul_slash,
       hW,cy,c9,smul_comm]
     ext τ
     simp only [Pi.add_apply,Pi.neg_apply,nC,smul_eq_mul]
     change (-1:ℂ)^N*f τ+-((-1:ℂ)^N* (((d:ℂ)* (c0:ℂ))*eN τ))=
       (-1:ℂ)^N* (f τ- ((d:ℂ)* (c0:ℂ))*eN τ)
     ring
   have al:qExpansion 1 (g:ℍ→ℂ)=
       qExpansion 1 (f:ℍ→ℂ)- ((d:ℂ)* (c0:ℂ))•qExpansion 1 (eN:ℍ→ℂ):=by
     have h1: (g:ℍ→ℂ)=(f:ℍ→ℂ)- (((d:ℂ)* (c0:ℂ))•eN:ModularForm ao _):=rfl
     have h2: ((((d:ℂ)* (c0:ℂ))•eN:ModularForm ao _):ℍ→ℂ)=
         ((d:ℂ)* (c0:ℂ))• (eN:ℍ→ℂ):=rfl
     rw [h1,ModularForm.qExpansion_sub one_pos ar,h2,
       ModularForm.qExpansion_smul one_pos ar]
   have bz: (qExpansion 1 (eN:ℍ→ℂ)).coeff 0=1:=by
     have hq:qExpansion 1 (eN:ℍ→ℂ)=(qExpansion 1 (aq:ℍ→ℂ))^N:=by
       simpa [eN] using ModularForm.qExpansion_pow one_pos ar aq N
     rw [hq,n7,map_pow,
       ← n7,ca 0]
     simp [b9]
   have a1: (qExpansion 1 (g:ℍ→ℂ)).coeff 0=0:=by
     rw [al,map_sub,PowerSeries.coeff_smul,e3,bz,smul_eq_mul,mul_one,sub_self]
   have c1:∀m,∃a:ℤ,(qExpansion 1 (g:ℍ→ℂ)).coeff m=(d:ℂ)*a:=by
     intro m
     rw [al,map_sub,PowerSeries.coeff_smul,smul_eq_mul]
     obtain ⟨af,d3⟩:=hd m
     obtain ⟨ae,d2⟩:=ia N m
     have cN: (qExpansion 1 (eN:ℍ→ℂ)).coeff m=ae:=by simpa [eN] using d2
     exact ⟨af-c0*ae,by rw [d3,cN,Int.cast_sub,Int.cast_mul];ring⟩
   let qg:ModularForm ao (2* (N:ℤ)-8):=cS g ((-1:ℂ)^N) a2 a1
   by_cases b1:N<4
   · have d1:qg=0:=ModularForm.isZero_of_neg_weight (by omega) qg
     refine ⟨fun j=>if j=0 then c0 else 0,fun τ=> ?_⟩
     have cx:N/4=0:=Nat.div_eq_of_lt b1
     rw [cx,Finset.range_one,Finset.sum_singleton]
     simp only [↓reduceIte,pow_zero,mul_one,Nat.mul_zero,Nat.sub_zero]
     have ai:g τ=0:=by
       have :=e9 g ((-1:ℂ)^N) a2 a1 τ
       rw [show cS g ((-1:ℂ)^N) a2 a1=qg from rfl,d1] at this
       simpa using this.symm
     change f τ- (d:ℂ)* (c0:ℂ)*eN τ=0 at ai
     rw [a3] at ai
     exact sub_eq_zero.mp ai
   · have f0:4≤N:=Nat.le_of_not_lt b1
     have b2:2* (N:ℤ)-8=2* ((N-4:ℕ):ℤ):=by omega
     let a0:ModularForm ao (2* ((N-4:ℕ):ℤ)):=ModularForm.mcast b2 qg
     have ch: (a0:ℍ→ℂ)∣[2* ((N-4:ℕ):ℤ)] W2=
         ((-1:ℂ)^ (N-4))• (a0:ℍ→ℂ):=by
       have h: (qg:ℍ→ℂ)∣[2* (N:ℤ)-8] W2=((-1:ℂ)^N)• (qg:ℍ→ℂ):=
         iB g ((-1:ℂ)^N) a2 a1
       have cI: (-1:ℂ)^N=(-1:ℂ)^ (N-4):=by
         rw [show N=(N-4)+4 by omega,pow_add];norm_num
       have d0: (a0:ℍ→ℂ)=(qg:ℍ→ℂ):=rfl
       rw [d0,← b2,h,cI]
     have b3:∀m,∃a:ℤ,(qExpansion 1 (a0:ℍ→ℂ)).coeff m=(d:ℂ)*a:=by
       have hmul:qExpansion 1 (g:ℍ→ℂ)=
           qExpansion 1 (ax:ℍ→ℂ)*qExpansion 1 (a0:ℍ→ℂ):=by
         have e4: (g:ℍ→ℂ)=(ax:ℍ→ℂ)* (a0:ℍ→ℂ):=by
           ext τ
           exact (e9 g ((-1:ℂ)^N) a2 a1 τ).symm
         rw [e4]
         exact ModularForm.qExpansion_mul_coe one_pos ar ax a0
       exact ie c1 ii
         dc eT hmul
     obtain ⟨c',hc'⟩:=ih (N-4) (by omega) a0 ch b3
     refine ⟨fun j=>if j=0 then c0 else c' (j-1),fun τ=> ?_⟩
     have hdiv:N/4+1=((N-4)/4+1)+1:=by omega
     rw [hdiv,Finset.sum_range_succ']
     simp only [↓reduceIte,pow_zero,mul_one,Nat.mul_zero,Nat.sub_zero,Nat.add_eq_zero_iff,
       one_ne_zero,and_false,Nat.add_sub_cancel]
     have cL:∑k∈n3 ((N-4)/4+1),
         ((d:ℂ)* (c' k:ℂ))*a9 τ^ (k+1)*a5 τ^ (N-4* (k+1))=
         a9 τ*a0 τ:=by
       rw [hc' τ,np]
       refine n8 rfl fun k _=> ?_
       rw [pow_succ,show N-4* (k+1)=(N-4)-4*k by omega]
       ring
     rw [cL]
     have c3:a9 τ*a0 τ=g τ:=e9 g ((-1:ℂ)^N) a2 a1 τ
     rw [c3]
     have cF:g τ=f τ- (d:ℂ)* (c0:ℂ)*a5 τ^N:=by
       change f τ- (d:ℂ)* (c0:ℂ)*eN τ=_
       rw [a3]
     rw [cF];ring
end ModularGamma02
section RamanujanODEs
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup EisensteinSeries
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm ArithmeticFunction.sigma
private noncomputable abbrev nD: (ℍ→ℂ)→ (ℍ→ℂ):=nO
private lemma aS (z:ℂ):Periodic.qParam 1 z=cexp (2*π*I*z):=by
 simp [Periodic.qParam]
private lemma de {f:ℍ→ℂ}
   (a0:Periodic (f∘ofComplex) 1) (a3:MDiff f) (a2:IsBoundedAtImInfty f)
   (τ:ℍ):
   nD f τ=Periodic.qParam 1 τ*deriv (cuspFunction 1 f) (Periodic.qParam 1 τ):=by
 let g:ℂ→ℂ:=cuspFunction 1 f
 have a1:DifferentiableOn ℂ g (nR 0 1):=
   ng one_pos a0 a3 a2
 have af:Periodic.qParam 1 τ∈nR (0:ℂ) 1:=by
   rw [mem_ball_zero_iff]
   exact Periodic.norm_qParam_lt_one one_pos τ.im_pos
 have ai:HasDerivAt g (deriv g (Periodic.qParam 1 τ)) (Periodic.qParam 1 τ):=
   (a1.differentiableAt (Metric.isOpen_ball.mem_nhds af)).hasDerivAt
 have al:HasDerivAt (Periodic.qParam 1) (2*π*I*Periodic.qParam 1 τ) (τ:ℂ):=by
   have b1:Periodic.qParam 1=fun z:ℂ↦cexp ((2*π*I)*z):=by
     ext z;exact aS z
   rw [b1]
   have h1:HasDerivAt (fun z:ℂ↦ (2*π*I)*z) (2*π*I) (τ:ℂ):=by
     simpa using (hasDerivAt_id (τ:ℂ)).const_mul (2*π*I)
   simpa [mul_comm,aS] using h1.cexp
 have hcomp: (f∘ofComplex)=ᶠ[𝓝 (τ:ℂ)] (g∘Periodic.qParam 1):=by
   filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
   have b2:=UpperHalfPlane.eq_cuspFunction (⟨z,hz⟩:ℍ) one_ne_zero a0
   simpa [g,nn,ofComplex_apply_of_im_pos hz] using b2.symm
 have hd:deriv (f∘ofComplex) (τ:ℂ)=
     deriv g (Periodic.qParam 1 τ)* (2*π*I*Periodic.qParam 1 τ):=
   ((ai.comp (τ:ℂ) al).congr_of_eventuallyEq hcomp).deriv
 simp only [nD,nO,hd]
 have b3: (2*π*I:ℂ)≠0:=by
   exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
     Complex.I_ne_zero
 dsimp [g]
 field_simp [b3]
private lemma ei {f:ℍ→ℂ}
   (a2:Periodic (f∘ofComplex) 1) (a1:MDiff f) (a0:IsBoundedAtImInfty f):
   IsZeroAtImInfty (nD f):=by
 let g:ℂ→ℂ:=cuspFunction 1 f
 have af:DifferentiableOn ℂ g (nR 0 1):=
   ng one_pos a2 a1 a0
 have a3:ContinuousAt (deriv g) 0:=
   ((af.deriv Metric.isOpen_ball).differentiableAt
     (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).continuousAt
 have h1:Tendsto (Periodic.qParam 1∘ ((↑):ℍ→ℂ)) atImInfty (𝓝 0):=
   oj one_pos
 have h2:Tendsto (fun τ:ℍ↦deriv g (Periodic.qParam 1 τ)) atImInfty (𝓝 (deriv g 0)):=
   a3.tendsto.comp h1
 have hmul:Tendsto (fun τ:ℍ↦Periodic.qParam 1 τ*deriv g (Periodic.qParam 1 τ))
     atImInfty (𝓝 (0*deriv g 0)):=h1.mul h2
 rw [zero_mul] at hmul
 exact hmul.congr fun τ=> (de a2 a1 a0 τ).symm
private lemma dm {f:ℍ→ℂ}
   (a2:Periodic (f∘ofComplex) 1) (a1:MDiff f) (a0:IsBoundedAtImInfty f):
   IsBoundedAtImInfty (nD f):=
 (ei a2 a1 a0).isBigO_one ℝ
private lemma eC {f:ℍ→ℂ}
   (a3:Periodic (f∘ofComplex) 1) (a2:MDiff f) (a1:IsBoundedAtImInfty f):
   Periodic ((nD f)∘ofComplex) 1:=by
 intro z
 by_cases hz:0<z.im
 · have a0:0< (z+1).im:=by simpa using hz
   simp only [nn,ofComplex_apply_of_im_pos hz,ofComplex_apply_of_im_pos a0]
   rw [de a3 a2 a1 ⟨z+1,a0⟩,
     de a3 a2 a1 ⟨z,hz⟩]
   have af:Periodic.qParam 1 (z+1)=Periodic.qParam 1 z:=by
     simp only [aS,mul_add,mul_one,Complex.exp_add]
     have h1:cexp (2*π*I)=1:=Complex.exp_two_pi_mul_I
     rw [h1,mul_one]
   change Periodic.qParam 1 (z+1)*deriv (cuspFunction 1 f) (Periodic.qParam 1 (z+1))=
     Periodic.qParam 1 z*deriv (cuspFunction 1 f) (Periodic.qParam 1 z)
   rw [af]
 · have a0:¬0< (z+1).im:=by simpa using hz
   simp only [nn,ofComplex_apply_of_im_nonpos (not_lt.mp hz),
     ofComplex_apply_of_im_nonpos (not_lt.mp a0)]
private lemma dv {f:ℍ→ℂ}
   (a2:Periodic (f∘ofComplex) 1) (a1:MDiff f) (a0:IsBoundedAtImInfty f):
   qExpansion 1 (nD f)=nL*PowerSeries.derivative ℂ (qExpansion 1 f):=by
 let g:ℂ→ℂ:=cuspFunction 1 f
 have af:DifferentiableOn ℂ g (nR 0 1):=
   ng one_pos a2 a1 a0
 have bz:AnalyticAt ℂ g 0:=
   af.analyticAt (nm (0:ℂ) one_pos)
 have al:AnalyticAt ℂ (deriv g) 0:=
   (af.deriv Metric.isOpen_ball).analyticAt (nm (0:ℂ) one_pos)
 have b1:cuspFunction 1 (nD f)=ᶠ[𝓝 (0:ℂ)] ((id:ℂ→ℂ)*deriv g):=by
   filter_upwards [nm (0:ℂ) one_pos] with q hq
   by_cases a3:q=0
   · subst a3
     simp only [Pi.mul_apply,id_eq,zero_mul]
     exact (ei a2 a1 a0).cuspFunction_apply_zero one_pos
   · have ai:=Periodic.im_invQParam_pos_of_norm_lt_one one_pos (mem_ball_zero_iff.mp hq) a3
     let τ:ℍ:=⟨Periodic.invQParam 1 q,ai⟩
     have b2:Periodic.qParam 1 τ=q:=Periodic.qParam_right_inv one_ne_zero a3
     simp only [cuspFunction,Periodic.cuspFunction_eq_of_nonzero 1 _ a3,nn,
       ofComplex_apply_of_im_pos ai,Pi.mul_apply,id_eq]
     rw [de a2 a1 a0 τ,b2]
 ext m
 cases m with
 | zero=>
   rw [PowerSeries.coeff_zero_X_mul,qExpansion_coeff]
   simp only [Nat.factorial_zero,nV,inv_one,iteratedDeriv_zero,one_mul]
   exact (ei a2 a1 a0).cuspFunction_apply_zero one_pos
 | succ m=>
   rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,qExpansion_coeff,qExpansion_coeff]
   rw [b1.iteratedDeriv_eq,iteratedDeriv_mul contDiffAt_id (al.contDiffAt.of_le le_top)]
   rw [Finset.sum_eq_single 1]
   · simp only [Nat.choose_one_right,iteratedDeriv_one,deriv_id,Nat.add_sub_cancel,
       ← iteratedDeriv_succ',nY,oa,Nat.cast_add,nV]
     dsimp [g]
     field_simp [Nat.factorial_ne_zero]
   · intro i _ b3
     rcases i with _ | _ | i
     · simp
     · exact absurd rfl b3
     · have :iteratedDeriv (i+2) (id:ℂ→ℂ) 0=0:=by
         rw [iteratedDeriv_succ',deriv_id',iteratedDeriv_const,if_neg (by omega)]
       simp [this]
   · intro hnot
     exact absurd (Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.succ_pos m))) hnot
private lemma bs:Periodic (E2∘ofComplex) 1:=by
 intro z
 by_cases hz:0<z.im
 · have a0:0< (z+1).im:=by simpa using hz
   let τ:ℍ:=⟨z,hz⟩
   let a1:ℍ:=⟨z+1,a0⟩
   simp only [nn,ofComplex_apply_of_im_pos hz,ofComplex_apply_of_im_pos a0]
   have hT:=congrFun (E2_slash_action nf) τ
   rw [D2_T,smul_zero,sub_zero,ModularForm.SL_slash_def] at hT
   have a2:denom (mapGL ℝ nf) τ=1:=by
     rw [denom,aP,aP]
     simp [nf]
   have a3:nf•τ=a1:=by
     ext
     rw [UpperHalfPlane.modular_T_smul]
     simp [τ,a1,add_comm]
   change E2 (nf•τ)*denom (mapGL ℝ nf) τ^ (-2:ℤ)=E2 τ at hT
   rw [a3,a2,one_zpow,mul_one] at hT
   exact hT
 · have a0:¬0< (z+1).im:=by simpa using hz
   simp only [nn,ofComplex_apply_of_im_nonpos (not_lt.mp hz),
     ofComplex_apply_of_im_nonpos (not_lt.mp a0)]
private lemma e5 {f:ℍ→ℂ} {c:ℕ→ℂ}
   (a0:AnalyticAt ℂ (cuspFunction 1 f) 0)
   (hf:∀τ:ℍ,HasSum (fun m↦c m•Periodic.qParam 1 τ^m) (f τ)) (m:ℕ):
   c m=(qExpansion 1 f).coeff m:=by
 have h1:=(hasFPowerSeriesOnBall_cuspFunction one_pos a0 hf).hasFPowerSeriesAt
 have h2:=a0.hasFPowerSeriesAt
 have :=congr_arg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)
 simp only [FormalMultilinearSeries.coeff_ofScalars] at this
 rw [this,qExpansion_coeff,div_eq_inv_mul]
private lemma io (m:ℕ):
   (qExpansion 1 E2).coeff m=if m=0 then 1 else -24* (σ 1 m:ℂ):=by
 have a0:AnalyticAt ℂ (cuspFunction 1 E2) 0:=
   (ng one_pos bs
     E2_mdifferentiable isBoundedAtImInfty_E2).analyticAt (nm (0:ℂ) one_pos)
 exact (e5 (c:=fun n=>if n=0 then 1 else -24* (σ 1 n:ℂ)) a0
   (fun τ=>by simpa only [Function.Periodic.qParam,ofReal_one,div_one] using
     hasSum_qExpansion_E2 (z:=τ)) m).symm
private lemma l2 (γ:SL(2,ℤ)) (τ:ℍ):
   nD (D2 γ) τ=-(γ 1 0:ℂ)^2/denom (mapGL ℝ γ) τ^2:=by
 have a0: (γ 1 0:ℂ)* (τ:ℂ)+ (γ 1 1:ℂ)≠0:=by
   have :=UpperHalfPlane.denom_ne_zero (mapGL ℝ γ) τ
   simpa [denom,aP] using this
 have a3:HasDerivAt (fun z:ℂ↦ (γ 1 0:ℂ)*z+ (γ 1 1:ℂ)) (γ 1 0:ℂ) (τ:ℂ):=by
   simpa using ((hasDerivAt_id (τ:ℂ)).const_mul (γ 1 0:ℂ)).add_const (γ 1 1:ℂ)
 have hmul:HasDerivAt (fun z:ℂ↦ (2*π*I* (γ 1 0:ℂ))* ((γ 1 0:ℂ)*z+ (γ 1 1:ℂ))⁻¹)
     ((2*π*I* (γ 1 0:ℂ))* (-(γ 1 0:ℂ)/ ((γ 1 0:ℂ)* (τ:ℂ)+ (γ 1 1:ℂ))^2)) (τ:ℂ):=
   (a3.inv a0).const_mul (2*π*I* (γ 1 0:ℂ))
 have hcomp: (D2 γ∘ofComplex)=ᶠ[𝓝 (τ:ℂ)]
     fun z:ℂ↦ (2*π*I* (γ 1 0:ℂ))* ((γ 1 0:ℂ)*z+ (γ 1 1:ℂ))⁻¹:=by
   filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
   simp only [nn,ofComplex_apply_of_im_pos hz,D2,denom,div_eq_mul_inv]
   rfl
 have a2:deriv (D2 γ∘ofComplex) (τ:ℂ)=
     (2*π*I* (γ 1 0:ℂ))* (-(γ 1 0:ℂ)/ ((γ 1 0:ℂ)* (τ:ℂ)+ (γ 1 1:ℂ))^2):=
   (hmul.congr_of_eventuallyEq hcomp).deriv
 simp only [nD,nO,a2]
 have a1:denom (mapGL ℝ γ) τ=(γ 1 0:ℂ)* (τ:ℂ)+ (γ 1 1:ℂ):=by
   simp [denom,aP]
 rw [a1]
 have af: (2*π*I:ℂ)≠0:=
   mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
 field_simp [af,a0]
private lemma gD (γ:SL(2,ℤ)):MDiff (D2 γ):=by
 rw [UpperHalfPlane.mdifferentiable_iff]
 have hd:DifferentiableOn ℂ
     (fun z:ℂ↦ (2*π*I* (γ 1 0:ℂ))/ ((γ 1 0:ℂ)*z+ (γ 1 1:ℂ)))
     upperHalfPlaneSet:=by
   refine (differentiableOn_const _).div
     ((differentiableOn_const _).mul differentiableOn_id |>.add (differentiableOn_const _)) ?_
   intro z hz
   have :=UpperHalfPlane.denom_ne_zero (mapGL ℝ γ) ⟨z,hz⟩
   simpa [denom,aP] using this
 refine hd.congr fun z hz=> ?_
 simp only [nn,ofComplex_apply_of_im_pos hz,D2,denom]
 rfl
private lemma iD (γ:SL(2,ℤ)):
   (fun τ:ℍ↦nD E2 τ-E2 τ^2/12)∣[(4:ℤ)] γ=
     fun τ:ℍ↦nD E2 τ-E2 τ^2/12:=by
 have h1:=Derivative.normalizedDerivOfComplex_SL_slash (k:=2) E2_mdifferentiable (γ:=γ)
 have h2:=E2_slash_action γ
 have al:nD (E2∣[(2:ℤ)] γ)=nD E2- (1/ (2*riemannZeta 2))•nD (D2 γ):=by
   dsimp [nD]
   rw [h2,Derivative.normalizedDerivOfComplex_sub _ _ E2_mdifferentiable
     ((gD γ).const_smul _),Derivative.normalizedDerivOfComplex_smul _ _ (gD γ)]
 ext τ
 have a1:=congrFun h1 τ
 have a3:=congrFun al τ
 have a2:=congrFun h2 τ
 have b2:=l2 γ τ
 simp only [Pi.sub_apply,nC,smul_eq_mul] at a1 a3 a2
 have af: ((fun z:ℍ↦nD E2 z-E2 z^2/12)∣[(4:ℤ)] γ) τ=
     (nD E2∣[(4:ℤ)] γ) τ- ((E2∣[(2:ℤ)] γ) τ)^2/12:=by
   simp only [ModularForm.SL_slash_def]
   have hpow:∀w:ℂ,w^ (-4:ℤ)=(w^ (-2:ℤ))^2:=fun w=>by
     rw [← zpow_natCast,← zpow_mul];norm_num
   rw [hpow];ring
 rw [af]
 have c1: (riemannZeta 2:ℂ)=π^2/6:=riemannZeta_two
 have c0: (π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
 have a0:denom γ τ=denom (mapGL ℝ γ) τ:=rfl
 have ai:denom (mapGL ℝ γ) τ≠0:=UpperHalfPlane.denom_ne_zero (mapGL ℝ γ) τ
 have b1:nD (E2∣[(2:ℤ)] γ) τ=(nD E2∣[(4:ℤ)] γ) τ-
     (2:ℂ)* (2*π*I)⁻¹* ((γ 1 0:ℂ)/denom γ τ)* (E2∣[(2:ℤ)] γ) τ:=by
   simpa [nD] using a1
 have b3: (nD E2∣[(4:ℤ)] γ) τ=
     nD E2 τ-1/ (2*riemannZeta 2)*nD (D2 γ) τ+
     (2:ℂ)* (2*π*I)⁻¹* ((γ 1 0:ℂ)/denom γ τ)* (E2∣[(2:ℤ)] γ) τ:=by
   linear_combination a3-b1
 rw [b3,a2,b2,c1,a0]
 simp only [D2,a0]
 field_simp [c0,Complex.I_ne_zero,ai]
 have bz: (I:ℂ)^3=-I:=by rw [pow_succ,Complex.I_sq];ring
 ring_nf
 rw [bz,Complex.I_sq]
 ring
private lemma dO (τ:ℍ):nD E2 τ=(E2 τ^2-E₄ τ)/12:=by
 let a0:ℍ→ℂ:=fun z=>nD E2 z-E2 z^2/12+E₄ z/12
 have b1:∀γ:SL(2,ℤ),a0∣[(4:ℤ)] γ=a0:=by
   intro γ
   have cy: (E₄:ℍ→ℂ)∣[(4:ℤ)] γ=(E₄:ℍ→ℂ):=
     o0 E₄ (mapGL ℝ γ) ⟨γ,rfl⟩
   have h1:=iD γ
   have cx:a0=(fun z=>nD E2 z-E2 z^2/12)+ ((1/12:ℂ)• (E₄:ℍ→ℂ)):=by
     ext z;simp [a0,div_eq_inv_mul]
   rw [cx,SlashAction.add_slash,h1,ModularForm.SL_smul_slash,cy]
 have c0:MDiff a0:=by
   have cF:a0=fun z=>nD E2 z-E2 z^2* (12:ℂ)⁻¹+E₄ z* (12:ℂ)⁻¹:=by
     ext z;simp [a0,div_eq_mul_inv]
   rw [cF]
   exact ((od E2_mdifferentiable).sub
     ((E2_mdifferentiable.pow 2).mul mdifferentiable_const)).add (E₄.holo'.mul mdifferentiable_const)
 have c1:IsBoundedAtImInfty a0:=by
   have h1:IsBoundedAtImInfty (nD E2):=
     dm bs E2_mdifferentiable isBoundedAtImInfty_E2
   have h2:IsBoundedAtImInfty (fun z:ℍ↦-(1/12:ℂ)* (E2 z*E2 z)):=
     (isBoundedAtImInfty_E2.mul isBoundedAtImInfty_E2).const_mul_left _
   have h3:IsBoundedAtImInfty (fun z:ℍ↦ (1/12:ℂ)*E₄ z):=
     (ModularFormClass.bdd_at_infty E₄).const_mul_left _
   have heq:a0=fun z=>nD E2 z+ (-(1/12:ℂ)* (E2 z*E2 z))+ (1/12:ℂ)*E₄ z:=by
     ext z;simp [a0];ring
   rw [heq]
   exact (h1.add h2).add h3
 let al:ModularForm 𝒮ℒ 4:={
   toFun:=a0
   slash_action_eq':=by rintro _ ⟨γ,rfl⟩;exact b1 γ
   holo':=c0
   bdd_at_cusps':=fun {c} hc=>by
     rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
     rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
     intro γ _
     rw [b1 γ]
     exact c1}
 have cI: (qExpansion 1 (al:ℍ→ℂ)).coeff 0=0:=by
   have a1:AnalyticAt ℂ (cuspFunction 1 E2) 0:=
     (ng one_pos bs
       E2_mdifferentiable isBoundedAtImInfty_E2).analyticAt (nm (0:ℂ) one_pos)
   have a3:AnalyticAt ℂ (cuspFunction 1 (nD E2)) 0:=
     (ng one_pos
       (eC bs E2_mdifferentiable isBoundedAtImInfty_E2)
       (od E2_mdifferentiable)
       (dm bs E2_mdifferentiable isBoundedAtImInfty_E2)).analyticAt
         (nm (0:ℂ) one_pos)
   have ai:AnalyticAt ℂ (cuspFunction 1 (E₄:ℍ→ℂ)) 0:=
     ny E₄ one_pos one_mem_strictPeriods_SL
   have a2:AnalyticAt ℂ (cuspFunction 1 (E2*E2)) 0:=by
     rw [UpperHalfPlane.cuspFunction_mul a1.continuousAt a1.continuousAt]
     exact a1.mul a1
   have af:AnalyticAt ℂ (cuspFunction 1 ((1/12:ℂ)• (E2*E2))) 0:=by
     rw [UpperHalfPlane.cuspFunction_smul a2.continuousAt]
     exact analyticAt_const.smul a2
   have bz:AnalyticAt ℂ (cuspFunction 1 (nD E2- (1/12:ℂ)• (E2*E2))) 0:=by
     rw [UpperHalfPlane.cuspFunction_sub a3.continuousAt af.continuousAt]
     exact a3.sub af
   have b3:AnalyticAt ℂ (cuspFunction 1 ((1/12:ℂ)• (E₄:ℍ→ℂ))) 0:=by
     rw [UpperHalfPlane.cuspFunction_smul ai.continuousAt]
     exact analyticAt_const.smul ai
   have c3: (al:ℍ→ℂ)=(nD E2- (1/12:ℂ)• (E2*E2))+ (1/12:ℂ)• (E₄:ℍ→ℂ):=by
     ext z;change nD E2 z-E2 z^2/12+E₄ z/12=_;simp [sq,div_eq_inv_mul]
   rw [c3,UpperHalfPlane.qExpansion_add bz b3,
     UpperHalfPlane.qExpansion_sub a3 af,
     UpperHalfPlane.qExpansion_smul a2,UpperHalfPlane.qExpansion_mul a1 a1,
     UpperHalfPlane.qExpansion_smul ai,map_add,map_sub,PowerSeries.coeff_smul,
     PowerSeries.coeff_smul,n7,map_mul,
     ← n7,io 0,
     EisensteinSeries.E_qExpansion_coeff_zero (k:=4) (by norm_num) ⟨2,rfl⟩,
     dv bs E2_mdifferentiable isBoundedAtImInfty_E2,
     PowerSeries.coeff_zero_X_mul]
   norm_num
 have ch:ModularForm.toCuspForm al cI=0:=
   rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num)) _
 have b2:a0 τ=0:=congrFun (congrArg DFunLike.coe ch) τ
 dsimp [a0] at b2
 linear_combination b2
end RamanujanODEs
section RamanujanODEs
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup EisensteinSeries
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm ArithmeticFunction.sigma
private lemma jf {f:ℍ→ℂ} {k:ℤ} {γ:SL(2,ℤ)} (h:f∣[k] mapGL ℝ γ=f) (τ:ℍ):
   f (γ•τ)*denom (mapGL ℝ γ) τ^ (-k)=f τ:=
 (ModularForm.SL_slash_apply (f:=f) (k:=k) γ τ).symm.trans (congrFun h τ)
private lemma fJ {f:ℍ→ℂ} {k:ℤ} {γ:SL(2,ℤ)} (h:f∣[k] mapGL ℝ γ=f) (τ:ℍ):
   f (γ•τ)*denom (γ:GL (Fin 2) ℝ) τ^ (-k)=f τ:=
 (ModularForm.SL_slash_apply (f:=f) (k:=k) γ τ).symm.trans (congrFun h τ)
private noncomputable def aI (τ:ℍ):ℂ:=E₄ (a7 τ)
private lemma fo (γ:SL(2,ℤ)) (_:γ∈nd 2):
   (E₄:ℍ→ℂ)∣[(4:ℤ)] γ=(E₄:ℍ→ℂ):=
 o0 E₄ (mapGL ℝ γ) ⟨γ,rfl⟩
private lemma fi (γ:SL(2,ℤ)) (af:γ∈nd 2):
   aI∣[(4:ℤ)] γ=aI:=by
 have hc: (2:ℤ)∣γ 1 0:=(nc (γ 1 0) 2).mp af
 obtain ⟨c',hc'⟩:=hc
 let a0:SL(2,ℤ):=⟨!![γ 0 0,2*γ 0 1;c',γ 1 1],by
   have a2:=γ.2
   rw [og] at a2⊢
   simp only [Matrix.of_apply,Matrix.cons_val',o3,o9,
     nS]
   linear_combination a2+γ 0 1*hc'⟩
 have a1:∀τ:ℍ,denom (mapGL ℝ a0) (a7 τ)=denom (mapGL ℝ γ) τ:=fun τ=>by
   simp only [denom,aP,aB]
   change (c':ℂ)* (2* (τ:ℂ))+ (γ 1 1:ℂ)=(γ 1 0:ℂ)* (τ:ℂ)+ (γ 1 1:ℂ)
   rw [hc'];push_cast;ring
 have hsmul:∀τ:ℍ,a7 (γ•τ)=a0•a7 τ:=fun τ=>by
   ext
   have h1: ((γ•τ:ℍ):ℂ)=num (mapGL ℝ γ) τ/denom (mapGL ℝ γ) τ:=
     nZ (by simp) τ
   have h2: ((a0•a7 τ:ℍ):ℂ)=num (mapGL ℝ a0) (a7 τ)/denom (mapGL ℝ a0) (a7 τ):=
     nZ (by simp) (a7 τ)
   rw [aB,h1,h2,a1 τ]
   have a3:2*num (mapGL ℝ γ) τ=num (mapGL ℝ a0) (a7 τ):=by
     simp only [num,aP,aB]
     change 2* ((γ 0 0:ℂ)* (τ:ℂ)+ (γ 0 1:ℂ))=
       (γ 0 0:ℂ)* (2* (τ:ℂ))+ ((2*γ 0 1:ℤ):ℂ)
     push_cast;ring
   rw [← mul_div_assoc,a3]
 ext τ
 rw [ModularForm.SL_slash_def]
 simp only [aI,hsmul τ]
 have h:E₄ (a0•a7 τ)*denom (mapGL ℝ a0) (a7 τ)^ (-4:ℤ)=E₄ (a7 τ):=by
   exact jf (o0 E₄ (mapGL ℝ a0) ⟨a0,rfl⟩) (a7 τ)
 rw [a1 τ] at h
 exact h
private lemma g2: (E₄:ℍ→ℂ)∣[(4:ℤ)] W2=(4:ℂ)•aI:=by
 ext τ
 have hW: ((E₄:ℍ→ℂ)∣[(4:ℤ)] W2) τ=E₄ (W2•τ)* (2* (τ:ℂ)^2)^ (-2:ℤ):=by
   simpa using bl 2 (E₄:ℍ→ℂ) τ
 rw [hW,ek]
 have hS:E₄ (nb•a7 τ)*denom (nb:GL (Fin 2) ℝ) (a7 τ)^ (-4:ℤ)=
     E₄ (a7 τ):=
   fJ (o0 E₄ (mapGL ℝ nb) ⟨nb,rfl⟩) (a7 τ)
 rw [ModularGroup.denom_S,aB] at hS
 have a0: (τ:ℂ)≠0:=τ.ne_zero
 have a1: (2* (τ:ℂ))^ (-4:ℤ)=((2* (τ:ℂ))^4)⁻¹:=by rw [zpow_neg];norm_cast
 have a2: (2* (τ:ℂ)^2)^ (-2:ℤ)=((2* (τ:ℂ)^2)^2)⁻¹:=by rw [zpow_neg];norm_cast
 rw [a1] at hS
 rw [a2]
 simp only [nC,smul_eq_mul,aI]
 have a3:E₄ (nb•a7 τ)=E₄ (a7 τ)* (2* (τ:ℂ))^4:=by
   have hm:=congrArg (· * (2* (τ:ℂ))^4) hS
   have hc:E₄ (nb•a7 τ)* ((2* (τ:ℂ))^4)⁻¹* (2* (τ:ℂ))^4=
       E₄ (nb•a7 τ):=by field_simp [a0]
   linear_combination hm-hc
 rw [a3]
 field_simp [a0]
 ring
private lemma fI:aI∣[(4:ℤ)] W2=(1/4:ℂ)• (E₄:ℍ→ℂ):=by
 ext τ
 have hW: (aI∣[(4:ℤ)] W2) τ=aI (W2•τ)* (2* (τ:ℂ)^2)^ (-2:ℤ):=by
   simpa using bl 2 aI τ
 rw [hW,aI,ey]
 have hS:E₄ (nb•τ)*denom (nb:GL (Fin 2) ℝ) τ^ (-4:ℤ)=E₄ τ:=
   fJ (o0 E₄ (mapGL ℝ nb) ⟨nb,rfl⟩) τ
 rw [ModularGroup.denom_S] at hS
 have a0: (τ:ℂ)≠0:=τ.ne_zero
 have a1: (τ:ℂ)^ (-4:ℤ)=((τ:ℂ)^4)⁻¹:=by rw [zpow_neg];norm_cast
 have a2: (2* (τ:ℂ)^2)^ (-2:ℤ)=((2* (τ:ℂ)^2)^2)⁻¹:=by rw [zpow_neg];norm_cast
 rw [a1] at hS
 rw [a2]
 simp only [nC,smul_eq_mul]
 have a3:E₄ (nb•τ)=E₄ τ* (τ:ℂ)^4:=by
   have hm:=congrArg (· * (τ:ℂ)^4) hS
   have hc:E₄ (nb•τ)* ((τ:ℂ)^4)⁻¹* (τ:ℂ)^4=
       E₄ (nb•τ):=by field_simp [a0]
   linear_combination hm-hc
 rw [a3]
 field_simp [a0]
 ring
private def b8 (m:ℕ):ℤ:=
 if m=0 then 1 else 240* (σ 3 m:ℤ)
private lemma iq (m:ℕ):
   (qExpansion 1 (E₄:ℍ→ℂ)).coeff m=(b8 m:ℂ):=by
 have h:=EisensteinSeries.E_qExpansion_coeff (k:=4) (by norm_num) ⟨2,rfl⟩ m
 rw [show bernoulli 4=-1/30 by decide +kernel] at h
 change (qExpansion 1 (E₄:ℍ→ℂ)).coeff m=_
 rw [h]
 unfold b8
 split_ifs <;>push_cast <;>ring
private lemma ec (τ:ℍ):
   HasSum (fun m:ℕ↦ (b8 m:ℂ)•Periodic.qParam 1 τ^m) (E₄ τ):=by
 have h:=ModularForm.hasSum_qExpansion (f:=E₄) one_pos one_mem_strictPeriods_SL τ
 refine h.congr_fun fun m=> ?_
 rw [iq m,smul_eq_mul]
private lemma f5 (τ:ℍ):
   HasSum (fun m:ℕ↦ (if 2∣m then (b8 (m/2):ℂ) else 0)•Periodic.qParam 1 τ^m)
     (aI τ):=by
 have h2:=ec (a7 τ)
 have a2:∀k:ℕ,Periodic.qParam 1 (a7 τ)^k=Periodic.qParam 1 τ^ (2*k):=fun k=>by
   simp only [aS,aB,← nM]
   congr 1;push_cast;ring
 have hinj:Function.Injective (fun k:ℕ↦2*k):=fun a b hab=>by dsimp at hab;omega
 rw [← hinj.hasSum_iff (f:=fun m:ℕ↦
   (if 2∣m then (b8 (m/2):ℂ) else 0)•Periodic.qParam 1 τ^m)]
 · dsimp [aI]
   convert h2 using 1
   ext k
   have a0:2∣2*k:=⟨k,rfl⟩
   have hdiv: (2*k)/2=k:=Nat.mul_div_right k two_pos
   dsimp only [nn]
   rw [if_pos a0,hdiv,a2 k]
   simp only [smul_eq_mul]
 · intro m hm
   have a1:¬2∣m:=fun ⟨k,hk⟩=>hm ⟨k,hk.symm⟩
   simp [a1]
private noncomputable def H4 (τ:ℍ):ℂ:=(4*aI τ-E₄ τ)/3
private def bx (m:ℕ):ℤ:=
 if m=0 then 1
 else (if 2∣m then 320* (σ 3 (m/2):ℤ) else 0)-80* (σ 3 m:ℤ)
private lemma fa (τ:ℍ):
   HasSum (fun m:ℕ↦ (bx m:ℂ)•Periodic.qParam 1 τ^m) (H4 τ):=by
 have a0:=(((f5 τ).mul_left 4).sub (ec τ)).mul_left (3:ℂ)⁻¹
 have a1: (3:ℂ)⁻¹* (4*aI τ-E₄ τ)=H4 τ:=by simp [H4,div_eq_inv_mul]
 rw [a1] at a0
 refine a0.congr_fun fun m=> ?_
 simp only [bx,b8,smul_eq_mul]
 by_cases hm:m=0
 · subst hm;simp;ring
 · by_cases hd:2∣m
   · have a2:m/2≠0:=by obtain ⟨k,hk⟩:=hd;omega
     simp [hm,hd,a2];ring
   · simp [hm,hd];ring
private lemma fp (γ:SL(2,ℤ)) (a0:γ∈nd 2):
   H4∣[(4:ℤ)] γ=H4:=by
 have a1:H4=(4/3:ℂ)•aI+ (-(1/3:ℂ))• (E₄:ℍ→ℂ):=by
   ext τ;simp [H4];ring
 rw [a1,SlashAction.add_slash,ModularForm.SL_smul_slash,ModularForm.SL_smul_slash,
   fi γ a0,fo γ a0]
private lemma g3:H4∣[(4:ℤ)] W2=-H4:=by
 have a0:H4=(4/3:ℂ)•aI+ (-(1/3:ℂ))• (E₄:ℍ→ℂ):=by
   ext τ;simp [H4];ring
 rw [a0,SlashAction.add_slash,ModularForm.smul_slash,ModularForm.smul_slash,
   c9,c9,fI,g2]
 ext τ;simp;ring
private lemma kP:MDiff H4:=by
 have a0:H4=fun z=> ((4:ℂ)*E₄ (a7 z)-E₄ z)* (3:ℂ)⁻¹:=by
   ext z;simp [H4,aI,div_eq_mul_inv]
 rw [a0]
 exact ((mdifferentiable_const.mul (br E₄.holo')).sub E₄.holo').mul
   mdifferentiable_const
private noncomputable def aU:ModularForm ao 4 where
 toFun:=H4
 slash_action_eq':=by rintro _ ⟨γ,a0,rfl⟩;exact fp γ a0
 holo':=kP
 bdd_at_cusps' hc:=cu (ε:=-1) fp
   (by simpa using g3)
   (isBoundedAtImInfty_of_hasSum_qExpansion one_pos fa) hc
private lemma cw (m:ℕ):
   (qExpansion 1 (aU:ℍ→ℂ)).coeff m=(bx m:ℂ):=
 (ModularFormClass.qExpansion_coeff_unique (f:=aU) one_pos ar
   fa m).symm
private lemma iH (τ:ℍ):E₄ τ+4*E₄ (a7 τ)=5*a5 τ^2:=by
 let f:ℍ→ℂ:=fun z=>E₄ z+4*aI z
 have af:∀γ∈nd 2,f∣[(4:ℤ)] γ=f:=by
   intro γ a1
   have a2:f=(E₄:ℍ→ℂ)+ (4:ℂ)•aI:=by ext z;simp [f]
   rw [a2,SlashAction.add_slash,fo γ a1,ModularForm.SL_smul_slash,
     fi γ a1]
 have al:f∣[(4:ℤ)] W2=((-1:ℂ)^2)•f:=by
   have a2:f=(E₄:ℍ→ℂ)+ (4:ℂ)•aI:=by ext z;simp [f]
   rw [a2,SlashAction.add_slash,g2,ModularForm.smul_slash,c9,fI]
   ext z;simp;ring
 have a3:∀z:ℍ,HasSum (fun m:ℕ↦
     ((b8 m+if 2∣m then 4*b8 (m/2) else 0:ℤ):ℂ)•Periodic.qParam 1 z^m)
     (f z):=fun z=>by
   have h:=(ec z).add ((f5 z).mul_left 4)
   refine h.congr_fun fun m=> ?_
   simp only [smul_eq_mul];split_ifs <;>push_cast <;>ring
 let a0:ModularForm ao (2* ((2:ℕ):ℤ)):={
   toFun:=f
   slash_action_eq':=by rintro _ ⟨γ,a1,rfl⟩;exact af γ a1
   holo':=E₄.holo'.add (mdifferentiable_const.mul (br E₄.holo'))
   bdd_at_cusps':=cu af al
     (isBoundedAtImInfty_of_hasSum_qExpansion one_pos a3)}
 have b1:∀m,(qExpansion 1 (a0:ℍ→ℂ)).coeff m=
     ((b8 m+if 2∣m then 4*b8 (m/2) else 0:ℤ):ℂ):=fun m=>
   (ModularFormClass.qExpansion_coeff_unique (f:=a0) one_pos ar
     a3 m).symm
 obtain ⟨c,hc⟩:=cv 2 1 a0 al
   (fun m=> ⟨b8 m+if 2∣m then 4*b8 (m/2) else 0,by rw [b1 m];simp⟩)
 have ai:∀z:ℍ,f z=(c 0:ℂ)*a5 z^2:=fun z=>by
   have hz:f z=∑j∈n3 (2/4+1),
       (((1:ℤ):ℂ)* (c j:ℂ))*a9 z^j*a5 z^ (2-4*j):=hc z
   rw [show (2:ℕ)/4+1=1 by decide,Finset.range_one,Finset.sum_singleton] at hz
   simpa [a0] using hz
 have bz: (c 0:ℂ)=5:=by
   have b3:qExpansion 1 (a0:ℍ→ℂ)=(c 0:ℂ)• (qExpansion 1 (aq:ℍ→ℂ)^2):=by
     have c0: (a0:ℍ→ℂ)=(c 0:ℂ)• ((aq.pow 2:ModularForm ao _):ℍ→ℂ):=by
       ext z;simp only [nC,smul_eq_mul,ModularForm.coe_pow];exact ai z
     rw [c0,ModularForm.qExpansion_smul one_pos ar,
       ModularForm.qExpansion_pow one_pos ar]
   have h0:=congrArg (oo 0) b3
   rw [b1 0,PowerSeries.coeff_smul,n7,map_pow,
     ← n7,ca 0] at h0
   simp [b8,b9] at h0
   linear_combination-h0
 have b2:=ai τ
 rw [bz] at b2
 exact b2
private lemma kQ (τ:ℍ):H4 τ^2=a5 τ^4-256*a9 τ:=by
 let a0:ModularForm ao (2* ((4:ℕ):ℤ)):=ModularForm.mcast (by norm_num) (aU.mul aU)
 have c0: (a0:ℍ→ℂ)=fun z=>H4 z^2:=by
   ext z;change H4 z*H4 z=H4 z^2;ring
 have c3: (a0:ℍ→ℂ)∣[2* ((4:ℕ):ℤ)] W2=((-1:ℂ)^4)• (a0:ℍ→ℂ):=by
   ext z
   rw [c0,bl ((4:ℕ):ℤ)]
   have h1:=congrFun g3 z
   have cy: (H4∣[(4:ℤ)] W2) z=H4 (W2•z)* (2* (z:ℂ)^2)^ (-2:ℤ):=by
     simpa using bl 2 H4 z
   rw [cy] at h1
   have a3:=congrArg (fun x:ℂ=>x^2) h1
   simp only [Pi.neg_apply,neg_sq,mul_pow] at a3
   have hpow: ((2* (z:ℂ)^2)^ (-2:ℤ))^2=(2* (z:ℂ)^2)^ (-4:ℤ):=by
     rw [← zpow_natCast,← zpow_mul];norm_num
   rw [hpow] at a3
   simp only [nC,smul_eq_mul,show ((-1:ℂ)^4)=1 by norm_num,one_mul]
   simpa using a3
 have a2:qExpansion 1 (a0:ℍ→ℂ)=qExpansion 1 (aU:ℍ→ℂ)^2:=by
   rw [sq]
   simpa [a0] using ModularForm.qExpansion_mul one_pos ar aU aU
 have c1:∀m,∃a:ℤ,(qExpansion 1 (a0:ℍ→ℂ)).coeff m=(1:ℤ)*a:=by
   intro m
   rw [a2,sq]
   exact f4 (d:=1)
     (fun k=> ⟨bx k,by rw [cw k];simp⟩)
     (fun k=> ⟨bx k,cw k⟩) m
 obtain ⟨c,hc⟩:=cv 4 1 a0 c3 c1
 have ai:∀z:ℍ,H4 z^2=(c 0:ℂ)*a5 z^4+ (c 1:ℂ)*a9 z:=fun z=>by
   have hz:=hc z
   rw [show (4:ℕ)/4+1=2 by decide,n6,Finset.range_one,
     Finset.sum_singleton] at hz
   change H4 z*H4 z=_ at hz
   rw [← sq] at hz
   simpa [add_comm] using hz
 have al:qExpansion 1 (a0:ℍ→ℂ)=
     (c 0:ℂ)• (qExpansion 1 (aq:ℍ→ℂ)^4)+
     (c 1:ℂ)•qExpansion 1 (ax:ℍ→ℂ):=by
   let e4:ModularForm ao 8:=ModularForm.mcast (by norm_num) (aq.pow 4)
   have cI: (a0:ℍ→ℂ)=((c 0:ℂ)•e4:ModularForm ao 8)+
       ((c 1:ℂ)•ax:ModularForm ao 8):=by
     ext z
     change H4 z*H4 z=(c 0:ℂ)*a5 z^4+ (c 1:ℂ)*a9 z
     rw [← sq];exact ai z
   rw [cI,ModularForm.qExpansion_add one_pos ar]
   have cL: (((c 0:ℂ)•e4:ModularForm ao 8):ℍ→ℂ)=(c 0:ℂ)• (e4:ℍ→ℂ):=rfl
   have cN: (((c 1:ℂ)•ax:ModularForm ao 8):ℍ→ℂ)=(c 1:ℂ)• (ax:ℍ→ℂ):=rfl
   rw [cL,cN,ModularForm.qExpansion_smul one_pos ar,
     ModularForm.qExpansion_smul one_pos ar]
   congr 2
   simpa [e4] using ModularForm.qExpansion_pow one_pos ar aq 4
 have b3: (qExpansion 1 (aU:ℍ→ℂ)).coeff 0=1:=by
   rw [cw 0];simp [bx]
 have cx: (qExpansion 1 (aU:ℍ→ℂ)).coeff 1=-80:=by
   rw [cw 1]
   simp [bx,show σ 3 1=1 by decide]
 have b2: (qExpansion 1 (aq:ℍ→ℂ)).coeff 0=1:=by
   rw [ca 0];simp [b9]
 have ch: (qExpansion 1 (aq:ℍ→ℂ)).coeff 1=24:=by
   rw [ca 1]
   simp [b9,show σ 1 1=1 by decide]
 have a1:∀ (F:PowerSeries ℂ) (n:ℕ),(F^n).coeff 0=F.coeff 0^n:=fun F n=>by
   rw [n7,map_pow,← n7]
 have af:∀ (F:PowerSeries ℂ) (n:ℕ),
     (F^n).coeff 1=(n:ℂ)*F.coeff 0^ (n-1)*F.coeff 1:=fun F n=>by
   induction n with
   | zero=>simp
   | succ n ih=>
     rw [pow_succ,nJ,nh,
       n6,Finset.range_one,Finset.sum_singleton]
     simp only [Nat.sub_zero,Nat.sub_self,a1,ih]
     cases n with
     | zero=>simp
     | succ n=>
       rw [show n+1-1=n by omega,show n+1+1-1=n+1 by omega,pow_succ]
       push_cast;ring
 have bz: (c 0:ℂ)=1:=by
   have h0:=congrArg (oo 0) al
   rw [a2,map_add,PowerSeries.coeff_smul,PowerSeries.coeff_smul,smul_eq_mul,smul_eq_mul,
     a1,a1,b3,b2,dc] at h0
   linear_combination-h0
 have cF: (c 1:ℂ)=-256:=by
   have h1:=congrArg (oo 1) al
   rw [a2,map_add,PowerSeries.coeff_smul,PowerSeries.coeff_smul,smul_eq_mul,smul_eq_mul,
     af,af,b3,cx,b2,ch,eT,bz] at h1
   norm_num at h1
   linear_combination-h1
 have b1:=ai τ
 rw [bz,cF] at b1
 linear_combination b1
private noncomputable def ap (τ:ℍ):ℂ:=(E2 τ+2*E2 (a7 τ))/3
private def cT (m:ℕ):ℤ:=
 if m=0 then 1
 else -8* (σ 1 m:ℤ)- (if 2∣m then 16* (σ 1 (m/2):ℤ) else 0)
private lemma eY (τ:ℍ):
   HasSum (fun m:ℕ↦ (cT m:ℂ)•Periodic.qParam 1 τ^m) (ap τ):=by
 have h1:=hasSum_qExpansion_E2 (z:=τ)
 have h2:=hasSum_qExpansion_E2 (z:=a7 τ)
 have b1:∀k:ℕ,cexp (2*π*I* (a7 τ:ℂ))^k=Periodic.qParam 1 τ^ (2*k):=fun k=>by
   simp only [aB,aS,← nM]
   congr 1;push_cast;ring
 have a3:HasSum (fun m:ℕ↦ (if m=0 then 1 else -24* (σ 1 m:ℂ))•Periodic.qParam 1 τ^m)
     (E2 τ):=by simpa only [aS] using h1
 have a1:HasSum (fun m:ℕ↦
     (if 2∣m then (if m/2=0 then 1 else -24* (σ 1 (m/2):ℂ)) else 0)•
       Periodic.qParam 1 τ^m) (E2 (a7 τ)):=by
   have hinj:Function.Injective (fun k:ℕ↦2*k):=fun a b hab=>by dsimp at hab;omega
   rw [← hinj.hasSum_iff (f:=fun m:ℕ↦
     (if 2∣m then (if m/2=0 then 1 else -24* (σ 1 (m/2):ℂ)) else 0)•
       Periodic.qParam 1 τ^m)]
   · convert h2 using 1
     ext k
     have af:2∣2*k:=⟨k,rfl⟩
     have hdiv: (2*k)/2=k:=Nat.mul_div_right k two_pos
     dsimp only [nn]
     rw [if_pos af,hdiv,b1 k]
   · intro m hm
     have ai:¬2∣m:=fun ⟨k,hk⟩=>hm ⟨k,hk.symm⟩
     simp [ai]
 have a0:=(a3.add (a1.mul_left 2)).mul_left (3:ℂ)⁻¹
 have a2: (3:ℂ)⁻¹* (E2 τ+2*E2 (a7 τ))=ap τ:=by simp [ap,div_eq_inv_mul]
 rw [a2] at a0
 refine a0.congr_fun fun m=> ?_
 simp only [cT,smul_eq_mul]
 by_cases hm:m=0
 · subst hm;simp;ring
 · by_cases hd:2∣m
   · have al:m/2≠0:=by obtain ⟨k,hk⟩:=hd;omega
     simp [hm,hd,al];ring
   · simp [hm,hd];ring
private lemma bW:Periodic (ap∘ofComplex) 1:=by
 intro z
 by_cases hz:0<z.im
 · have a0:0< (z+1).im:=by simpa using hz
   simp only [nn,ofComplex_apply_of_im_pos hz,ofComplex_apply_of_im_pos a0]
   have h1:=bs z
   simp only [nn,ofComplex_apply_of_im_pos hz,ofComplex_apply_of_im_pos a0] at h1
   have a3:=bs (2*z)
   have af:=bs (2*z+1)
   have a1:0< (2*z).im:=by simpa using mul_pos two_pos hz
   have ai:0< (2*z+1).im:=by simpa using a1
   have a2:0< (2*z+1+1).im:=by simpa using a1
   simp only [nn,ofComplex_apply_of_im_pos a1,ofComplex_apply_of_im_pos ai,
     ofComplex_apply_of_im_pos a2] at a3 af
   have b1:a7 ⟨z+1,a0⟩=⟨2*z+1+1,a2⟩:=by ext;simp [aB];ring
   have al:a7 ⟨z,hz⟩=⟨2*z,a1⟩:=by ext;simp [aB]
   simp only [ap,h1,b1,al,af,a3]
 · have a0:¬0< (z+1).im:=by simpa using hz
   simp only [nn,ofComplex_apply_of_im_nonpos (not_lt.mp hz),
     ofComplex_apply_of_im_nonpos (not_lt.mp a0)]
private lemma bJ:MDiff ap:=by
 have a0:ap=fun z=> (E2 z+ (2:ℂ)*E2 (a7 z))* (3:ℂ)⁻¹:=by
   ext z;simp [ap,div_eq_mul_inv]
 rw [a0]
 exact (E2_mdifferentiable.add (mdifferentiable_const.mul (br E2_mdifferentiable))).mul
   mdifferentiable_const
private lemma bZ:IsBoundedAtImInfty ap:=
 isBoundedAtImInfty_of_hasSum_qExpansion one_pos eY
private lemma ig (m:ℕ):
   (qExpansion 1 ap).coeff m=(cT m:ℂ):=by
 have a0:AnalyticAt ℂ (cuspFunction 1 ap) 0:=
   (ng one_pos bW
     bJ bZ).analyticAt (nm (0:ℂ) one_pos)
 exact (e5 (c:=fun n=> (cT n:ℂ))
   a0 eY m).symm
private lemma fV {f:ℍ→ℂ} (hf:MDiff f) (τ:ℍ):
   nD (fun z:ℍ↦f (a7 z)) τ=2*nD f (a7 τ):=by
 have a0:HasDerivAt (f∘ofComplex) (deriv (f∘ofComplex) (a7 τ:ℂ)) (a7 τ:ℂ):=
   (UpperHalfPlane.mdifferentiableAt_iff.mp (hf (a7 τ))).hasDerivAt
 have h2:HasDerivAt (fun z:ℂ↦2*z) 2 (τ:ℂ):=by
   simpa using (hasDerivAt_id (τ:ℂ)).const_mul (2:ℂ)
 have hcomp: ((fun z:ℍ↦f (a7 z))∘ofComplex)=ᶠ[𝓝 (τ:ℂ)]
     ((f∘ofComplex)∘fun z:ℂ↦2*z):=by
   filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
   have a1:0< (2*z).im:=by simpa using mul_pos two_pos hz
   simp [nn,a7,ofComplex_apply_of_im_pos hz,ofComplex_apply_of_im_pos a1]
 have hd:=((a0.comp (τ:ℂ) h2).congr_of_eventuallyEq hcomp).deriv
 simp only [nD,nO,hd]
 ring
private lemma jr (τ:ℍ):nD a9 τ=ap τ*a9 τ:=by
 have h1:HasDerivAt nx ((π*I/12)*E2 τ*nx τ) (τ:ℂ):=by
   have a0:=ModularForm.logDeriv_eta_eq_E2 τ
   have hd:=(o1 τ.im_pos).hasDerivAt
   have a1:nx τ≠0:=ModularForm.eta_ne_zero τ.im_pos
   simp only [logDeriv_apply] at a0
   have a2:deriv nx τ=(π*I/12)*E2 τ*nx τ:=by
     have hm:=congrArg (· *nx τ) a0
     rwa [div_mul_cancel₀ _ a1] at hm
   rwa [← a2]
 have h2:HasDerivAt (fun z:ℂ↦nx (2*z))
     (2* ((π*I/12)*E2 (a7 τ)*nx (a7 τ))) (τ:ℂ):=by
   have a0:=ModularForm.logDeriv_eta_eq_E2 (a7 τ)
   have hd:=(o1 (a7 τ).im_pos).hasDerivAt
   have a1:nx (a7 τ)≠0:=ModularForm.eta_ne_zero (a7 τ).im_pos
   simp only [logDeriv_apply] at a0
   have a2:deriv nx (a7 τ)=(π*I/12)*E2 (a7 τ)*nx (a7 τ):=by
     have hm:=congrArg (· *nx (a7 τ)) a0
     rwa [div_mul_cancel₀ _ a1] at hm
   have ai:HasDerivAt (fun z:ℂ↦2*z) 2 (τ:ℂ):=by
     simpa using (hasDerivAt_id (τ:ℂ)).const_mul (2:ℂ)
   have hc:=hd.comp (τ:ℂ) ai
   rw [a2] at hc
   have af: (fun z:ℂ↦nx (2*z))=nx∘ (fun z:ℂ↦2*z):=rfl
   rw [af]
   exact hc.congr_deriv (by ring)
 have a3:=(h1.pow 8).mul (h2.pow 8)
 have hcomp: (a9∘ofComplex)=ᶠ[𝓝 (τ:ℂ)]
     fun z:ℂ↦nx z^8*nx (2*z)^8:=by
   filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
   simp only [nn,ofComplex_apply_of_im_pos hz,a9,aa,aB]
   ring
 have hd:=(a3.congr_of_eventuallyEq hcomp).deriv
 simp only [nD,nO,hd,a9,aa,ap,aB,Pi.pow_apply]
 have a1: (2*π*I:ℂ)≠0:=
   mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
 field_simp [a1]
 ring
private lemma js (τ:ℍ):nD a5 τ=(ap τ*a5 τ-H4 τ)/4:=by
 have a0:a5=(2:ℂ)• (fun z=>E2 (a7 z))-E2:=by ext z;simp [a5]
 have h1:=congrFun (Derivative.normalizedDerivOfComplex_sub _ _
   ((br E2_mdifferentiable).const_smul (2:ℂ)) E2_mdifferentiable) τ
 have h2:=congrFun (Derivative.normalizedDerivOfComplex_smul (2:ℂ) _
   (br E2_mdifferentiable)) τ
 change nD ((2:ℂ)• (fun z=>E2 (a7 z))-E2) τ=_ at h1
 simp only [Pi.sub_apply,nC,smul_eq_mul] at h1 h2
 rw [← a0,h2] at h1
 have h3:nO (fun z=>E2 (a7 z)) τ=2*nD E2 (a7 τ):=
   fV E2_mdifferentiable τ
 have h4:nO E2 τ=(E2 τ^2-E₄ τ)/12:=dO τ
 rw [h1,h3,dO (a7 τ),h4]
 simp only [ap,a5,H4,aI]
 ring
private lemma jO (τ:ℍ):nD ap τ=(ap τ^2-a5 τ^2)/8:=by
 have a1:ap=(1/3:ℂ)• (E2+ (2:ℂ)• (fun z=>E2 (a7 z))):=by
   ext z;simp [ap];ring
 have h1:=congrFun (Derivative.normalizedDerivOfComplex_smul (1/3:ℂ) _
   (E2_mdifferentiable.add ((br E2_mdifferentiable).const_smul (2:ℂ)))) τ
 have h2:=congrFun (Derivative.normalizedDerivOfComplex_add E2 _
   E2_mdifferentiable ((br E2_mdifferentiable).const_smul (2:ℂ))) τ
 have h3:=congrFun (Derivative.normalizedDerivOfComplex_smul (2:ℂ) _
   (br E2_mdifferentiable)) τ
 change nD ((1/3:ℂ)• (E2+ (2:ℂ)• (fun z=>E2 (a7 z)))) τ=_ at h1
 simp only [Pi.add_apply,nC,smul_eq_mul] at h1 h2 h3
 rw [← a1,h2,h3] at h1
 have h4:nO (fun z=>E2 (a7 z)) τ=2*nD E2 (a7 τ):=
   fV E2_mdifferentiable τ
 have h5:nO E2 τ=(E2 τ^2-E₄ τ)/12:=dO τ
 rw [h1,h4,dO (a7 τ),h5]
 have a0:=iH τ
 simp only [ap,a5] at a0⊢
 linear_combination-(1/36:ℂ)*a0
private noncomputable def ab {R:Type*} [CommRing R] (f:PowerSeries R):PowerSeries R:=
 nL*PowerSeries.derivative R f
private lemma bH {R:Type*} [CommRing R] (f:PowerSeries R) (n:ℕ):
   (ab f).coeff n=(n:R)*f.coeff n:=by
 cases n with
 | zero=>simp [ab]
 | succ n=>
   simp [ab,PowerSeries.coeff_derivative,mul_comm]
private lemma k7 {R:Type*} [CommRing R]:ab (0:PowerSeries R)=0:=by
 ext n;simp [bH]
private lemma dP {R:Type*} [CommRing R] (r:R):
   ab (n5 r)=0:=by
 simp [ab]
private lemma gp {R:Type*} [CommRing R]:ab (1:PowerSeries R)=0:=by
 rw [← map_one (n5 (R:=R))];exact dP _
private lemma m6 {R:Type*} [CommRing R] (k:ℕ):
   ab (k:PowerSeries R)=0:=by
 rw [← map_natCast (n5 (R:=R)) k];exact dP _
private lemma jA {R:Type*} [CommRing R] (k:ℕ) [k.AtLeastTwo]:
   ab (ofNat(k):PowerSeries R)=0:=by
 rw [← map_ofNat (n5 (R:=R)) k];exact dP _
private lemma ds {R:Type*} [CommRing R] (k:ℕ) [k.AtLeastTwo] (f:PowerSeries R):
   ab (ofNat(k)*f)=ofNat(k)*ab f:=by
 rw [← map_ofNat (n5 (R:=R)) k]
 ext n;simp only [bH,ni];ring
private lemma go {R:Type*} [CommRing R] (f g:PowerSeries R):
   ab (f+g)=ab f+ab g:=by
 ext n;simp [bH,mul_add]
private lemma cP {R:Type*} [CommRing R] (f g:PowerSeries R):
   ab (f-g)=ab f-ab g:=by
 ext n;simp [bH,mul_sub]
private lemma g1 {R:Type*} [CommRing R] (r:R) (f:PowerSeries R):
   ab (n5 r*f)=n5 r*ab f:=by
 ext n;simp [bH];ring
private lemma bb {R:Type*} [CommRing R] (f g:PowerSeries R):
   ab (f*g)=ab f*g+f*ab g:=by
 simp only [ab,Derivation.leibniz,smul_eq_mul];ring
private lemma bL {R:Type*} [CommRing R] (f:PowerSeries R) (n:ℕ):
   ab (f^n)=(n:PowerSeries R)*f^ (n-1)*ab f:=by
 simp only [ab,PowerSeries.derivative_pow];ring
private lemma gR {R:Type*} [CommRing R]:
   ab (nL:PowerSeries R)=nL:=by
 simp [ab]
private lemma bY {R S:Type*} [CommRing R] [CommRing S] (φ:R →+*S) (f:PowerSeries R):
   ab (f.map φ)=(ab f).map φ:=by
 ext n;simp [bH]
private def a8:PowerSeries ℤ:=nv b9
private def aD:PowerSeries ℤ:=nv bx
private def bm:PowerSeries ℤ:=nv cT
private lemma dn:
   a8.map (nP ℂ)=qExpansion 1 (aq:ℍ→ℂ):=by
 ext m;simp [a8,ca]
private lemma fz:
   aD.map (nP ℂ)=qExpansion 1 (aU:ℍ→ℂ):=by
 ext m;simp [aD,cw]
private lemma er:
   bm.map (nP ℂ)=qExpansion 1 ap:=by
 ext m;simp [bm,ig]
private noncomputable def aM (q:ℂ):ℂ:=
 (∏' n:ℕ,(1- (q^1)^ (n+1))^4)* (∏' n:ℕ,(1- (q^2)^ (n+1))^4)
private lemma fd (m:ℕ):
   ∃a:ℤ,((m.factorial:ℂ)⁻¹*iteratedDeriv m aM 0)=a:=by
 let f1:ℂ→ℂ:=fun q=>∏' n:ℕ,(1- (q^1)^ (n+1))^4
 let f2:ℂ→ℂ:=fun q=>∏' n:ℕ,(1- (q^2)^ (n+1))^4
 have a0:AnalyticAt ℂ f1 0:=
   ((nr 4).congr fun q _=>by simp [f1]).analyticAt
     (nm (0:ℂ) one_pos)
 have a3:AnalyticAt ℂ f2 0:=
   ((nr 4).comp
     (differentiable_pow 2).differentiableOn fun q hq=>by
       rw [mem_ball_zero_iff,norm_pow]
       exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) two_ne_zero).analyticAt
     (nm (0:ℂ) one_pos)
 have b1:aM=f1*f2:=rfl
 rw [b1,iteratedDeriv_mul (a0.contDiffAt.of_le le_top) (a3.contDiffAt.of_le le_top)]
 have hsum: ((m.factorial:ℂ)⁻¹*∑i∈n3 (m+1),
     (m.choose i:ℂ)*iteratedDeriv i f1 0*iteratedDeriv (m-i) f2 0)=
     ∑i∈n3 (m+1),
       ((i.factorial:ℂ)⁻¹*iteratedDeriv i f1 0)*
       (((m-i).factorial:ℂ)⁻¹*iteratedDeriv (m-i) f2 0):=by
   rw [np]
   refine n8 rfl fun i hi=> ?_
   have b2:i≤ m:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
   rw [Nat.cast_choose (K:=ℂ) b2]
   field_simp [Nat.factorial_ne_zero]
 rw [hsum]
 have af:∀i∈n3 (m+1),∃a:ℤ,
     ((i.factorial:ℂ)⁻¹*iteratedDeriv i f1 0)*
       (((m-i).factorial:ℂ)⁻¹*iteratedDeriv (m-i) f2 0)=a:=by
   intro i _
   obtain ⟨a1,ai⟩:=dd 1 4 one_pos i
   obtain ⟨a2,al⟩:=dd 2 4 two_pos (m-i)
   exact ⟨a1*a2,by rw [ai,al,Int.cast_mul]⟩
 choose a ha using af
 refine ⟨∑i∈ (n3 (m+1)).attach,a i.1 i.2, ?_⟩
 rw [Int.cast_sum,← Finset.sum_attach (n3 (m+1))]
 exact n8 rfl fun i _=>ha i.1 i.2
private noncomputable def b5:PowerSeries ℤ:=
 nv fun m=>Classical.choose (fd m)
private lemma dh (m:ℕ):
   (b5.coeff m:ℂ)=(m.factorial:ℂ)⁻¹*iteratedDeriv m aM 0:=by
 simp only [b5,nB]
 exact (Classical.choose_spec (fd m)).symm
private lemma ct:b5.coeff 0=1:=by
 apply Int.cast_injective (α:=ℂ)
 rw [dh 0]
 simp [aM]
private noncomputable def aC:PowerSeries ℤ:=nL*b5^2
private lemma ee:
   aC.map (nP ℂ)=qExpansion 1 (ax:ℍ→ℂ):=by
 have a0:AnalyticAt ℂ aM 0:=by
   have b1:DifferentiableOn ℂ (fun q:ℂ↦∏' n:ℕ,(1- (q^1)^ (n+1))^4) (nR 0 1):=
     (nr 4).congr fun q _=>by simp
   have b2:DifferentiableOn ℂ (fun q:ℂ↦∏' n:ℕ,(1- (q^2)^ (n+1))^4) (nR 0 1):=
     (nr 4).comp
       (differentiable_pow 2).differentiableOn fun q hq=>by
         rw [mem_ball_zero_iff,norm_pow]
         exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) two_ne_zero
   exact (b1.mul b2).analyticAt (nm (0:ℂ) one_pos)
 have af:cuspFunction 1 a9=ᶠ[𝓝 (0:ℂ)] ((id:ℂ→ℂ)* (aM*aM)):=by
   filter_upwards [nm (0:ℂ) one_pos] with q hq
   rw [dg hq]
   simp only [Pi.mul_apply,id_eq,aM]
   have a1: ‖q‖ <1:=mem_ball_zero_iff.mp hq
   have c0: ‖q^2‖ <1:=by
     rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) a1 two_ne_zero
   have a2:=ModularForm.multipliable_one_sub_pow a1
   have a3:=ModularForm.multipliable_one_sub_pow c0
   have h1: (∏' n:ℕ,(1-q^ (n+1))^8)=(∏' n:ℕ,(1- (q^1)^ (n+1))^4)^2:=by
     simp_rw [pow_one]
     rw [a2.tprod_pow 8,a2.tprod_pow 4,← pow_mul]
   have h2: (∏' n:ℕ,(1- (q^2)^ (n+1))^8)=(∏' n:ℕ,(1- (q^2)^ (n+1))^4)^2:=by
     rw [a3.tprod_pow 8,a3.tprod_pow 4,← pow_mul]
   rw [h1,h2];ring
 ext m
 cases m with
 | zero=>
   simp [aC,dc]
 | succ m=>
   rw [aC,map_mul,PowerSeries.map_X,map_pow,
     PowerSeries.coeff_succ_X_mul,sq,nJ,
     nh]
   rw [qExpansion_coeff]
   change _=((m+1).factorial:ℂ)⁻¹*iteratedDeriv (m+1) (cuspFunction 1 a9) 0
   rw [af.iteratedDeriv_eq,iteratedDeriv_mul contDiffAt_id
     ((a0.mul a0).contDiffAt.of_le le_top)]
   rw [Finset.sum_eq_single (s:=n3 (m+1+1)) 1]
   · have al:iteratedDeriv 1 (id:ℂ→ℂ) 0=1:=by simp
     rw [al,Nat.choose_one_right,Nat.add_sub_cancel,mul_one]
     rw [iteratedDeriv_mul (a0.contDiffAt.of_le le_top) (a0.contDiffAt.of_le le_top)]
     have ai: (((m+1).factorial:ℂ)⁻¹* ((m+1:ℕ):ℂ))=(m.factorial:ℂ)⁻¹:=by
       rw [nY,oa];field_simp [Nat.factorial_ne_zero]
     rw [← mul_assoc,ai,np]
     refine n8 rfl fun i hi=> ?_
     have b3:i≤ m:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
     rw [o7,o7,Int.coe_castRingHom]
     dsimp only
     rw [dh i,dh (m-i),
       Nat.cast_choose (K:=ℂ) b3]
     field_simp [Nat.factorial_ne_zero]
   · intro i _ bz
     rcases i with _ | _ | i
     · simp
     · exact absurd rfl bz
     · have :iteratedDeriv (i+2) (id:ℂ→ℂ) 0=0:=by
         rw [iteratedDeriv_succ',deriv_id',iteratedDeriv_const,if_neg (by omega)]
       simp [this]
   · intro hnot
     exact absurd (Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.succ_pos m))) hnot
private lemma bG {R:Type*} [CommRing R] {f:PowerSeries R}
   (hf:f.coeff 0=1):IsUnit f:=by
 rw [PowerSeries.isUnit_iff_constantCoeff,← n7,hf]
 exact isUnit_one
private lemma aO:a8.coeff 0=1:=by
 simp [a8,b9]
private lemma fb:aD.coeff 0=1:=by
 simp [aD,bx]
private noncomputable def b7:PowerSeries ℤ:=
 ((bG aO).unit⁻¹: (PowerSeries ℤ)ˣ)
private lemma dl:a8*b7=1:=
 (bG aO).unit.mul_inv
private noncomputable def aE:PowerSeries ℤ:=b5*b7^2
private noncomputable def aQ:PowerSeries ℤ:=nL*aE^2
private lemma dp:aE.coeff 0=1:=by
 have a0:b7.coeff 0=1:=by
   have h:=congrArg PowerSeries.constantCoeff dl
   rw [map_mul,map_one,← n7,aO,
     one_mul] at h
   exact h
 rw [aE,n7,map_mul,map_pow,
   ← n7,ct,a0]
 norm_num
private lemma il:aQ.coeff 0=0:=by
 simp [aQ]
private lemma m3:aQ.coeff 1=1:=by
 rw [aQ,PowerSeries.coeff_succ_X_mul,n7,map_pow,
   ← n7,dp,one_pow]
private lemma dj:aQ*a8^4=aC:=by
 calc aQ*a8^4
     =nL*b5^2* (a8*b7)^4:=by
       simp only [aQ,aE];ring
   _=nL*b5^2:=by rw [dl,one_pow,mul_one]
   _=aC:=rfl
private lemma cK {f g:PowerSeries ℤ}
   (h:f.map (nP ℂ)=g.map (nP ℂ)):f=g:=by
 ext m
 apply Int.cast_injective (α:=ℂ)
 have :=congrArg (oo m) h
 simpa using this
private lemma dx:
   aD^2=a8^4-256*aC:=by
 apply cK
 simp only [map_sub,map_pow,map_mul,map_ofNat,fz,dn,
   ee]
 have a2:AnalyticAt ℂ (cuspFunction 1 (aU:ℍ→ℂ)) 0:=
   ny aU one_pos ar
 have hE:AnalyticAt ℂ (cuspFunction 1 (aq:ℍ→ℂ)) 0:=
   ny aq one_pos ar
 have hD:AnalyticAt ℂ (cuspFunction 1 (ax:ℍ→ℂ)) 0:=
   ny ax one_pos ar
 have a0: ((aU.mul aU:ModularForm ao _):ℍ→ℂ)=
     ((aq.pow 4:ModularForm ao _):ℍ→ℂ)-
       ((256:ℂ)•ax:ModularForm ao _):=by
   ext τ
   change H4 τ*H4 τ=a5 τ^4-256*a9 τ
   rw [← sq];exact kQ τ
 have hq:=congrArg (qExpansion 1) a0
 have a1: (((256:ℂ)•ax:ModularForm ao _):ℍ→ℂ)=(256:ℂ)• (ax:ℍ→ℂ):=rfl
 rw [ModularForm.qExpansion_mul one_pos ar,← sq,
   ModularForm.qExpansion_sub one_pos ar,
   ModularForm.qExpansion_pow one_pos ar,a1,
   ModularForm.qExpansion_smul one_pos ar] at hq
 rw [show (256:PowerSeries ℂ)=n5 256 from (map_ofNat _ 256).symm]
 simpa [PowerSeries.smul_eq_C_mul] using hq
private lemma fn:ab aC=bm*aC:=by
 apply cK
 rw [← bY,map_mul,ee,er]
 have af:=nW ax ar
 have a3:=ax.holo'
 have a2:=ModularFormClass.bdd_at_infty ax
 dsimp [ab]
 rw [← dv af a3 a2]
 have ai:nD (ax:ℍ→ℂ)=ap* (ax:ℍ→ℂ):=by
   ext τ;exact jr τ
 rw [ai]
 have a1:AnalyticAt ℂ (cuspFunction 1 ap) 0:=
   (ng one_pos bW
     bJ bZ).analyticAt (nm (0:ℂ) one_pos)
 have a0:AnalyticAt ℂ (cuspFunction 1 (ax:ℍ→ℂ)) 0:=
   ny ax one_pos ar
 exact UpperHalfPlane.qExpansion_mul a1 a0
private lemma em:
   4*ab a8=bm*a8-aD:=by
 apply cK
 rw [map_mul,map_ofNat,← bY,map_sub,map_mul,dn,er,
   fz]
 have af:=nW aq ar
 have a0:=aq.holo'
 have a3:=ModularFormClass.bdd_at_infty aq
 dsimp [ab]
 rw [← dv af a0 a3]
 have a2:AnalyticAt ℂ (cuspFunction 1 ap) 0:=
   (ng one_pos bW
     bJ bZ).analyticAt (nm (0:ℂ) one_pos)
 have a1:AnalyticAt ℂ (cuspFunction 1 (aq:ℍ→ℂ)) 0:=
   ny aq one_pos ar
 have b1:AnalyticAt ℂ (cuspFunction 1 (aU:ℍ→ℂ)) 0:=
   ny aU one_pos ar
 have ai:AnalyticAt ℂ (cuspFunction 1 (nD (aq:ℍ→ℂ))) 0:=
   (ng one_pos (eC af a0 a3)
     (od a0)
     (dm af a0 a3)).analyticAt (nm (0:ℂ) one_pos)
 have al:AnalyticAt ℂ (cuspFunction 1 (ap* (aq:ℍ→ℂ))) 0:=by
   rw [UpperHalfPlane.cuspFunction_mul a2.continuousAt a1.continuousAt]
   exact a2.mul a1
 have b2: (4:ℂ)•nD (aq:ℍ→ℂ)=ap* (aq:ℍ→ℂ)- (aU:ℍ→ℂ):=by
   ext τ
   change 4*nD a5 τ=ap τ*a5 τ-H4 τ
   rw [js τ];ring
 have hq:=congrArg (qExpansion 1) b2
 rw [UpperHalfPlane.qExpansion_smul ai,UpperHalfPlane.qExpansion_sub al b1,
   UpperHalfPlane.qExpansion_mul a2 a1] at hq
 rw [show (4:PowerSeries ℂ)=n5 4 from (map_ofNat _ 4).symm]
 simpa [PowerSeries.smul_eq_C_mul] using hq
private lemma ju:
   8*ab bm=bm^2-a8^2:=by
 apply cK
 rw [map_mul,map_ofNat,← bY,map_sub,map_pow,map_pow,er,
   dn]
 dsimp [ab]
 rw [← dv bW bJ bZ]
 have a1:AnalyticAt ℂ (cuspFunction 1 ap) 0:=
   (ng one_pos bW
     bJ bZ).analyticAt (nm (0:ℂ) one_pos)
 have a0:AnalyticAt ℂ (cuspFunction 1 (aq:ℍ→ℂ)) 0:=
   ny aq one_pos ar
 have a2:AnalyticAt ℂ (cuspFunction 1 (nD ap)) 0:=
   (ng one_pos
     (eC bW bJ bZ)
     (od bJ)
     (dm bW bJ bZ)).analyticAt
       (nm (0:ℂ) one_pos)
 have af:AnalyticAt ℂ (cuspFunction 1 (ap*ap)) 0:=by
   rw [UpperHalfPlane.cuspFunction_mul a1.continuousAt a1.continuousAt]
   exact a1.mul a1
 have a3:AnalyticAt ℂ (cuspFunction 1 ((aq:ℍ→ℂ)* (aq:ℍ→ℂ))) 0:=by
   rw [UpperHalfPlane.cuspFunction_mul a0.continuousAt a0.continuousAt]
   exact a0.mul a0
 have ai: (8:ℂ)•nD ap=ap*ap- (aq:ℍ→ℂ)* (aq:ℍ→ℂ):=by
   ext τ
   change 8*nD ap τ=ap τ*ap τ-a5 τ*a5 τ
   rw [jO τ];ring
 have hq:=congrArg (qExpansion 1) ai
 rw [UpperHalfPlane.qExpansion_smul a2,UpperHalfPlane.qExpansion_sub af a3,
   UpperHalfPlane.qExpansion_mul a1 a1,UpperHalfPlane.qExpansion_mul a0 a0] at hq
 rw [show (8:PowerSeries ℂ)=n5 8 from (map_ofNat _ 8).symm]
 simpa [PowerSeries.smul_eq_C_mul,sq] using hq
private lemma jb:
   2*ab aD=bm*aD-a8^3:=by
 have a0:=congrArg ab dx
 rw [bL,cP,bL,ds,fn] at a0
 have hmul:aD* (2*ab aD)=
     aD* (bm*aD-a8^3):=by
   have hE:=em
   have a2:=dx
   simp only [o8,Nat.reduceSub,pow_one] at a0
   linear_combination a0+a8^3*hE-bm*a2
 have a1:aD≠0:=by
   intro h0
   have :=congrArg (oo 0) h0
   simp [fb] at this
 exact mul_left_cancel₀ a1 hmul
private lemma jv:
   2*a8*ab aE=(aD-a8)*aE:=by
 have a0:=congrArg ab dj
 rw [bb,bL,fn,← dj] at a0
 have a3:ab aQ=aQ+2*nL*aE*ab aE:=by
   rw [aQ,bb,gR,bL]
   simp only [o8,Nat.reduceSub,pow_one];ring
 rw [a3] at a0
 have a1:aQ=nL*aE^2:=rfl
 rw [a1] at a0
 have hmul: (nL*aE*a8^3)* (2*a8*ab aE)=
     (nL*aE*a8^3)* ((aD-a8)*aE):=by
   have hE:=em
   simp only [o8,Nat.reduceSub] at a0
   linear_combination a0- (nL*aE^2*a8^3)*hE
 have a2:nL*aE*a8^3≠0:=by
   have hX: (nL:PowerSeries ℤ)≠0:=PowerSeries.X_ne_zero
   have hU:aE≠0:=fun h0=>by
     have :=congrArg (oo 0) h0;simp [dp] at this
   have hE:a8≠0:=fun h0=>by
     have :=congrArg (oo 0) h0;simp [aO] at this
   exact mul_ne_zero (mul_ne_zero hX hU) (pow_ne_zero 3 hE)
 exact mul_left_cancel₀ a2 hmul
set_option maxHeartbeats 1000000 in
private theorem i9 {p h:ℕ}
   (hp:p.Prime) (f1:2<p) (hh:p=2*h+1):
   let φ:ℤ→+*R2 p:=nP (R2 p)
   let a0:PowerSeries (R2 p):=a8.map φ
   let ai:PowerSeries (R2 p):=aE.map φ
   let b2:PowerSeries (R2 p):=aQ.map φ
   ∀m<p,
     (n5 ((16:R2 p)^ (p-1))*ai^p*a0).coeff m=
     (∑j∈n3 (h+1),
       n5 (aw p h j)* (n5 (256:R2 p)*b2)^j).coeff m:=by
 intro φ a0 ai b2
 let af:PowerSeries (R2 p):=bm.map φ
 let a1:PowerSeries (R2 p):=aD.map φ
 let h2:R2 p:=aX p
 have c3: (2:R2 p)*h2=1:=gC hp f1
 let a2:PowerSeries (R2 p):=n5 h2
 have b3: (2:PowerSeries (R2 p))*a2=1:=by
   rw [show (2:PowerSeries (R2 p))=n5 2 from (map_ofNat n5 2).symm,
     ← map_mul,c3,map_one]
 let ps:PowerSeries (R2 p):=n5 (p:R2 p)
 have mC:ps^2=0:=by rw [← map_pow,b6 p,map_zero]
 have cy:a0.coeff 0=1:=by simp [a0,aO]
 have d3:a1.coeff 0=1:=by simp [a1,fb]
 have mL:ai.coeff 0=1:=by simp [ai,dp]
 have mq:b2.coeff 0=0:=by simp [b2,il]
 let al:PowerSeries (R2 p):=((bG cy).unit⁻¹: (PowerSeries (R2 p))ˣ)
 let a3:PowerSeries (R2 p):=((bG d3).unit⁻¹: (PowerSeries (R2 p))ˣ)
 have c0:a0*al=1:=(bG cy).unit.mul_inv
 have bz:a1*a3=1:=(bG d3).unit.mul_inv
 have mT:al.coeff 0=1:=by
   have h0:=congrArg PowerSeries.constantCoeff c0
   rw [map_mul,map_one,← n7,cy,one_mul] at h0
   exact h0
 have hU:a3.coeff 0=1:=by
   have h0:=congrArg PowerSeries.constantCoeff bz
   rw [map_mul,map_one,← n7,d3,one_mul] at h0
   exact h0
 have c1:4*ab a0=af*a0-a1:=by
   have h:=congrArg (PowerSeries.map φ) em
   simpa [a0,af,a1,bY,map_ofNat] using h
 have d1:8*ab af=af^2-a0^2:=by
   have h:=congrArg (PowerSeries.map φ) ju
   simpa [a0,af,bY,map_ofNat] using h
 have cx:2*ab a1=af*a1-a0^3:=by
   have h:=congrArg (PowerSeries.map φ) jb
   simpa [a0,af,a1,bY,map_ofNat] using h
 have mB:2*a0*ab ai=(a1-a0)*ai:=by
   have h:=congrArg (PowerSeries.map φ) jv
   simpa [a0,a1,ai,bY,map_ofNat] using h
 have mA:a1^2=a0^4-256*b2*a0^4:=by
   have h1:=congrArg (PowerSeries.map φ) dx
   have h2:=congrArg (PowerSeries.map φ) dj
   simp only [map_sub,map_pow,map_mul,map_ofNat] at h1 h2
   rw [← h2] at h1
   change a1^2=a0^4-256* (b2*a0^4) at h1
   linear_combination h1
 have mU:ab a0=a2^2* (af*a0-a1):=by
   linear_combination a2^2*c1+ab a0* (2*a2+1)* (-b3)
 have mW:ab af=a2^3* (af^2-a0^2):=by
   linear_combination a2^3*d1+
     ab af* (4*a2^2+2*a2+1)* (-b3)
 have mV:ab a1=a2* (af*a1-a0^3):=by
   linear_combination a2*cx+ab a1* (-b3)
 have hC:ab ai=a2* (a1*al-1)*ai:=by
   linear_combination a2*al*mB+ab ai* (-b3)+
     2*a2*ab ai* (-c0)+a2*ai* (-c0)
 have hl:ab a3=-a3^2*ab a1:=by
   have h0:=congrArg ab bz
   rw [bb,gp] at h0
   linear_combination a3*h0-ab a3*bz
 let b1:PowerSeries (R2 p):=n5 (256:R2 p)*b2
 have mr:b1=1-a1^2*al^4:=by
   change n5 (256:R2 p)*b2=1-a1^2*al^4
   rw [show n5 (256:R2 p)=(256:PowerSeries (R2 p)) from map_ofNat n5 256]
   have cF:a0^4*al^4=1:=by rw [← mul_pow,c0,one_pow]
   linear_combination al^4*mA+ (1-256*b2)*cF
 have hF:b1.coeff 0=0:=by simp [b1,mq]
 let tz (f:PowerSeries (R2 p)):PowerSeries (R2 p):=(a0*a3)*ab f
 have k2:∀f g,tz (f+g)=tz f+tz g:=fun f g=>by simp [tz,go,mul_add]
 have k4:∀f g,tz (f-g)=tz f-tz g:=fun f g=>by simp [tz,cP,mul_sub]
 have hO:∀r f,tz (n5 r*f)=n5 r*tz f:=fun r f=>by
   simp [tz,g1];ring
 have k3:∀f g,tz (f*g)=tz f*g+f*tz g:=fun f g=>by
   simp [tz,bb];ring
 have mo:tz b1=b1:=by
   have hR:ab b2=(a1*al)*b2:=by
     have h1:ab b2=b2+2*nL*ai*ab ai:=by
       have d2:b2=nL*ai^2:=by
         simp [b2,ai,aQ]
       rw [d2,bb,gR,bL]
       simp only [o8,Nat.reduceSub,pow_one];ring
     rw [h1,hC]
     have d2:b2=nL*ai^2:=by simp [b2,ai,aQ]
     rw [d2]
     linear_combination nL*ai^2* (a1*al-1)*b3
   dsimp [tz,b1]
   rw [g1,hR]
   linear_combination n5 (256:R2 p)*b2* (a0*al*bz+c0)
 have hQ:∀j:ℕ,tz (b1^j)=n5 (j:R2 p)*b1^j:=by
   intro j
   induction j with
   | zero=>simp [tz,gp]
   | succ j ih=>
     rw [pow_succ,k3,ih,mo,Nat.cast_succ,map_add,map_one]
     ring
 let Dp (f:PowerSeries (R2 p)):PowerSeries (R2 p):=tz f- (ps*a2)*f
 have hS:∀f g,Dp (f+g)=Dp f+Dp g:=fun f g=>by
   dsimp [Dp];rw [k2];ring
 have hT:∀f g,Dp (f-g)=Dp f-Dp g:=fun f g=>by
   dsimp [Dp];rw [k4];ring
 have f3:∀r f,Dp (n5 r*f)=n5 r*Dp f:=fun r f=>by
   dsimp [Dp];rw [hO];ring
 have hK:∀j:ℕ,Dp (b1^j)=n5 ((j:R2 p)- (p:R2 p)*h2)*b1^j:=by
   intro j
   dsimp [Dp]
   rw [hQ j]
   simp only [ps,a2,map_sub,map_mul]
   ring
 let Lp (f:PowerSeries (R2 p)):PowerSeries (R2 p):=
   Dp (Dp (Dp f))-b1* (Dp (Dp (Dp f))+
     (3*a2)*Dp (Dp f)+ (11*a2^4)*Dp f+ (3*a2^5)*f)
 have hX:∀f g,Lp (f+g)=Lp f+Lp g:=fun f g=>by
   dsimp [Lp];simp only [hS];ring
 have hY:∀f g,Lp (f-g)=Lp f-Lp g:=fun f g=>by
   dsimp [Lp];simp only [hT];ring
 have gK:∀r f,Lp (n5 r*f)=n5 r*Lp f:=fun r f=>by
   dsimp [Lp];simp only [f3];ring
 have hZ:∀ (s:Finset ℕ) (F:ℕ→ PowerSeries (R2 p)),
     Lp (∑j∈s,F j)=∑j∈s,Lp (F j):=by
   intro s F
   classical
   induction s using Finset.induction_on with
   | empty=>simp [Lp,Dp,tz,k7]
   | insert a s ha ih=>rw [Finset.sum_insert ha,hX,ih,Finset.sum_insert ha]
 let Tp (f:PowerSeries (R2 p)):PowerSeries (R2 p):=ab f- (ps*a2)*f
 let J (f:PowerSeries (R2 p)):PowerSeries (R2 p):=(a0*a3)*Tp f
 have cI:∀f:PowerSeries (R2 p),Dp (ai^p*f)=ai^p*J f:=by
   intro f
   have mM:ab (ai^p)=(ps*a2)* (a1*al-1)*ai^p:=by
     rw [bL,hC]
     have mQ:ai^ (p-1)*ai=ai^p:=by
       rw [← pow_succ,Nat.sub_add_cancel hp.pos]
     have mS: (p:PowerSeries (R2 p))=ps:=by simp [ps]
     rw [mS]
     linear_combination (ps*a2* (a1*al-1))*mQ
   dsimp [Dp,tz,J,Tp]
   rw [bb,mM]
   have i0: (a0*a3)* (a1*al)=1:=by
     linear_combination a0*al*bz+c0
   linear_combination (ps*a2*ai^p*f)*i0
 have hV:Lp (ai^p*a0)=0:=by
   have hr:Dp (ai^p*a0)=ai^p*J a0:=cI a0
   have ht:Dp (Dp (ai^p*a0))=ai^p*J (J a0):=by
     rw [hr,cI]
   have mH:Dp (Dp (Dp (ai^p*a0)))=ai^p*J (J (J a0)):=by
     rw [ht,cI]
   let q1:PowerSeries (R2 p):=a0*Tp a0
   let q2:PowerSeries (R2 p):=a0* (a1*Tp q1-q1*ab a1)
   let q3:PowerSeries (R2 p):=a0* (a1*Tp q2-3*q2*ab a1)
   have hz:J a0=q1*a3:=by dsimp [J,q1];ring
   have hA:J (J a0)=q2*a3^3:=by
     rw [hz]
     dsimp [J,Tp,q2]
     rw [bb,hl]
     linear_combination-a0*a3^2* (ab q1-ps*a2*q1)*bz
   have mK:J (J (J a0))=q3*a3^5:=by
     rw [hA]
     dsimp [J,Tp,q3]
     rw [bb,bL,hl]
     simp only [o8,Nat.reduceSub]
     linear_combination-a0*a3^4* (ab q2-ps*a2*q2)*bz
   have cN:4*q1=a0* (af*a0-a1-2*ps*a0):=by
     dsimp [q1,Tp]
     linear_combination a0*c1-2*ps*a0^2*b3
   have ho:ab ps=0:=dP (p:R2 p)
   have hM:8*ab (4*q1)=
       2* (af*a0-a1)* (af*a0-a1-2*ps*a0)+
       a0* ((af^2-a0^2)*a0+2*af* (af*a0-a1)-
         4* (af*a1-a0^3)-4*ps* (af*a0-a1)):=by
     rw [cN,bb,cP,cP,bb,bb,
       ds,ho,mul_zero,zero_mul,zero_add]
     linear_combination 2* (af*a0-a1-2*ps*a0)*c1+
       a0^2*d1+2*a0*af*c1-4*a0*cx-4*a0*ps*c1
   have iF:32*q2=
       a0* (a1* (8*ab (4*q1)-4*ps* (4*q1))-4* (4*q1)* (af*a1-a0^3)):=by
     have f2:ab (4*q1)=4*ab q1:=ds 4 q1
     dsimp [q2,Tp]
     rw [f2]
     linear_combination-16*a0*a1*ps*q1*b3-16*a0*q1*cx
   have h9:32*q2=
       2*a0*a1^3+12*a0^2*a1^2*ps-6*a0^2*af*a1^2+
       8*a0^3*a1*ps^2-4*a0^3*af*a1*ps+
       a0^3*af^2*a1-a0^5*a1-8*a0^6*ps+
       4*a0^6*af:=by
     rw [iF,hM,cN]
     ring
   have hN:8*ab (32*q2)=
       (2* (af*a0-a1))*
         (2*a1^3+24*a0*a1^2*ps-12*a0*af*a1^2+
          24*a0^2*a1*ps^2-12*a0^2*af*a1*ps+
          3*a0^2*af^2*a1-5*a0^4*a1-48*a0^5*ps+
          24*a0^5*af)+
       (af^2-a0^2)*
         (-6*a0^2*a1^2-4*a0^3*a1*ps+
          2*a0^3*af*a1+4*a0^6)+
       (4* (af*a1-a0^3))*
         (6*a0*a1^2+24*a0^2*a1*ps-12*a0^2*af*a1+
          8*a0^3*ps^2-4*a0^3*af*ps+
          a0^3*af^2-a0^5):=by
     rw [h9]
     simp only [go,cP,bb,bL,jA,ho,
       o8,Nat.reduceSub,pow_one,zero_mul,mul_zero,add_zero,zero_add]
     linear_combination
       2* (2*a1^3+24*a0*a1^2*ps-12*a0*af*a1^2+
         24*a0^2*a1*ps^2-12*a0^2*af*a1*ps+
         3*a0^2*af^2*a1-5*a0^4*a1-48*a0^5*ps+
         24*a0^5*af)*c1+
       (-6*a0^2*a1^2-4*a0^3*a1*ps+
         2*a0^3*af*a1+4*a0^6)*d1+
       4* (6*a0*a1^2+24*a0^2*a1*ps-12*a0^2*af*a1+
         8*a0^3*ps^2-4*a0^3*af*ps+
         a0^3*af^2-a0^5)*cx
   have jh:256*q3=
       a0* (a1* (8*ab (32*q2)-4*ps* (32*q2))-
         12* (32*q2)* (af*a1-a0^3)):=by
     have f2:ab (32*q2)=32*ab q2:=ds 32 q2
     dsimp [q3,Tp]
     rw [f2]
     linear_combination-128*a0*a1*ps*q2*b3-384*a0*q2*cx
   have h6:
       a1^2* (256*q3)- (a0^4-a1^2)*
         (12*a1^2* (32*q2)+44*a1^4* (4*q1)+24*a1^5*a0)=
       -32*ps^3*a0^4*a1^4:=by
     rw [jh,hN,h9,cN]
     ring
   have mD:ps^3=0:=by rw [show (3:ℕ)=2+1 by decide,pow_add,mC,zero_mul]
   rw [mD,mul_zero,zero_mul,zero_mul] at h6
   dsimp [Lp]
   rw [mH,ht,hr,mK,hA,hz,mr]
   have cF:a0^4*al^4=1:=by rw [← mul_pow,c0,one_pow]
   have hv:a1^5*a3^5=1:=by rw [← mul_pow,bz,one_pow]
   have my: (256:PowerSeries (R2 p))*a2^8=1:=by
     rw [show (256:PowerSeries (R2 p))=2^8 by norm_num,← mul_pow,b3,one_pow]
   have k1: (256:PowerSeries (R2 p))*a0^4*a1^5*
       (q3*a3^5- (1-a1^2*al^4)*
         (q3*a3^5+ (3*a2)* (q2*a3^3)+
           (11*a2^4)* (q1*a3)+ (3*a2^5)*a0))=0:=by
     have mI:a1^5*a3=a1^4:=by
       linear_combination a1^4*bz
     have mJ:a1^5*a3^3=a1^2:=by
       have h3:a1^3*a3^3=1:=by rw [← mul_pow,bz,one_pow]
       linear_combination a1^2*h3
     have mv: (256:PowerSeries (R2 p))* (3*a2)=384:=by
       linear_combination 384*b3
     have mw: (256:PowerSeries (R2 p))* (11*a2^4)=176:=by
       have h4: (16:PowerSeries (R2 p))*a2^4=1:=by
         rw [show (16:PowerSeries (R2 p))=2^4 by norm_num,← mul_pow,b3,one_pow]
       linear_combination 176*h4
     have mx: (256:PowerSeries (R2 p))* (3*a2^5)=24:=by
       have h5: (32:PowerSeries (R2 p))*a2^5=1:=by
         rw [show (32:PowerSeries (R2 p))=2^5 by norm_num,← mul_pow,b3,one_pow]
       linear_combination 24*h5
     calc (256:PowerSeries (R2 p))*a0^4*a1^5*
           (q3*a3^5- (1-a1^2*al^4)*
             (q3*a3^5+ (3*a2)* (q2*a3^3)+
               (11*a2^4)* (q1*a3)+ (3*a2^5)*a0))
         =(256*q3)*a1^2* (a1^5*a3^5)* (a0^4*al^4)-
           (a0^4-a1^2* (a0^4*al^4))*
             ((256* (3*a2))* (a1^5*a3^3)*q2+
              (256* (11*a2^4))* (a1^5*a3)*q1+
              (256* (3*a2^5))*a1^5*a0):=by ring
       _=a1^2* (256*q3)- (a0^4-a1^2)*
             (12*a1^2* (32*q2)+44*a1^4* (4*q1)+24*a1^5*a0):=by
           rw [hv,cF,mJ,mI,mv,mw,mx];ring
       _=0:=h6
   have ma:q3*a3^5- (1-a1^2*al^4)*
       (q3*a3^5+ (3*a2)* (q2*a3^3)+
         (11*a2^4)* (q1*a3)+ (3*a2^5)*a0)=0:=by
     set X:=q3*a3^5- (1-a1^2*al^4)*
       (q3*a3^5+ (3*a2)* (q2*a3^3)+
         (11*a2^4)* (q1*a3)+ (3*a2^5)*a0) with hXdef
     have hmul:=congrArg (fun x=> (a2^8*al^4*a3^5)*x) k1
     simp only [mul_zero] at hmul
     linear_combination hmul-X*my-X* (256*a2^8)*cF-
       X* (256*a2^8)* (a0^4*al^4)*hv
   have ix:ai^p* (q3*a3^5)- (1-a1^2*al^4)*
       (ai^p* (q3*a3^5)+3*a2* (ai^p* (q2*a3^3))+
         11*a2^4* (ai^p* (q1*a3))+3*a2^5* (ai^p*a0))=
       ai^p* (q3*a3^5- (1-a1^2*al^4)*
         (q3*a3^5+ (3*a2)* (q2*a3^3)+
           (11*a2^4)* (q1*a3)+ (3*a2^5)*a0)):=by ring
   rw [ix,ma,mul_zero]
 let ch:PowerSeries (R2 p):=
   ∑j∈n3 (h+1),n5 (aw p h j)*b1^j
 have k6:Lp ch=0:=by
   dsimp [ch]
   rw [hZ]
   have mn:∀j:ℕ,Lp (n5 (aw p h j)*b1^j)=
       n5 (aw p h j* ((j:R2 p)- (p:R2 p)*h2)^3)*b1^j-
       n5 (aw p h j*
         ((j:R2 p)+ (1-2* (p:R2 p))*h2^2)*
         ((j:R2 p)+ (3-2* (p:R2 p))*h2^2)*
         ((j:R2 p)- (h:R2 p)))*b1^ (j+1):=by
     intro j
     rw [gK]
     dsimp [Lp]
     simp only [hK,f3]
     have hP: (p:R2 p)=2* (h:R2 p)+1:=by
       simpa only [Nat.cast_add,oa,o8,nV] using
         congrArg (fun n:ℕ=> (n:R2 p)) hh
     have mm:∀a:R2 p,
         a^3+ (3*h2)*a^2+ (11*h2^4)*a+ (3*h2^5)=
         (a+h2^2)* (a+3*h2^2)* (a+h2):=by
       intro a
       linear_combination (4*h2^3*a-2*h2*a^2)*c3
     have mg: ((j:R2 p)- (p:R2 p)*h2)+h2^2=
         (j:R2 p)+ (1-2* (p:R2 p))*h2^2:=by
       linear_combination (p:R2 p)*h2*c3
     have mh: ((j:R2 p)- (p:R2 p)*h2)+3*h2^2=
         (j:R2 p)+ (3-2* (p:R2 p))*h2^2:=by
       linear_combination (p:R2 p)*h2*c3
     have mi: ((j:R2 p)- (p:R2 p)*h2)+h2=(j:R2 p)- (h:R2 p):=by
       linear_combination-(h2*hP)- (h:R2 p)*c3
     have mf: ((j:R2 p)- (p:R2 p)*h2)^3+
         (3*h2)* ((j:R2 p)- (p:R2 p)*h2)^2+
         (11*h2^4)* ((j:R2 p)- (p:R2 p)*h2)+ (3*h2^5)=
         ((j:R2 p)+ (1-2* (p:R2 p))*h2^2)*
         ((j:R2 p)+ (3-2* (p:R2 p))*h2^2)*
         ((j:R2 p)- (h:R2 p)):=by
       rw [mm,mg,mh,mi]
     have hn:n5 (((j:R2 p)- (p:R2 p)*h2)^3)+
         (3*a2)*n5 (((j:R2 p)- (p:R2 p)*h2)^2)+
         (11*a2^4)*n5 ((j:R2 p)- (p:R2 p)*h2)+
         (3*a2^5)=
         n5 (((j:R2 p)+ (1-2* (p:R2 p))*h2^2)*
           ((j:R2 p)+ (3-2* (p:R2 p))*h2^2)* ((j:R2 p)- (h:R2 p))):=by
       rw [← mf];simp only [a2,map_add,map_mul,map_pow,map_ofNat]
     rw [pow_succ b1 j]
     simp only [map_mul,map_pow] at hn⊢
     linear_combination-(n5 (aw p h j)*b1*b1^j)*hn
   rw [n8 rfl fun j _=>mn j,Finset.sum_sub_distrib]
   rw [Finset.sum_range_succ' _ h,n6 _ h]
   have mc: ((0:ℕ):R2 p)- (p:R2 p)*h2=-(p:R2 p)*h2:=by simp
   have hJ: (((0:ℕ):R2 p)- (p:R2 p)*h2)^3=0:=by
     rw [mc];linear_combination-(p:R2 p)*h2^3*b6 p
   rw [hJ,mul_zero,map_zero,zero_mul,add_zero]
   have md: ((h:R2 p)- (h:R2 p))=0:=sub_self _
   rw [md,mul_zero,map_zero,zero_mul,add_zero,sub_eq_zero]
   refine n8 rfl fun j hj=> ?_
   have mZ:j<h:=Finset.mem_range.mp hj
   have hrec:=iz hp f1 hh j (by omega)
   have i1: ((j:R2 p)+1)* ((j:R2 p)+1- (p:R2 p)*h2)*
       ((j:R2 p)+1- (p:R2 p))=((j:R2 p)+1- (p:R2 p)*h2)^3:=by
     have mR: (p:R2 p)=2* ((p:R2 p)*h2):=by linear_combination-(p:R2 p)*c3
     have mE: ((p:R2 p)*h2)^2=0:=by linear_combination h2^2*b6 p
     linear_combination-((j:R2 p)+1- (p:R2 p)*h2)*mE+
       ((j:R2 p)+1)* ((j:R2 p)+1- (p:R2 p)*h2)* (-mR)
   rw [show ((j+1:ℕ):R2 p)=(j:R2 p)+1 by push_cast;ring]
   congr 2
   rw [mul_comm (aw p h (j+1)),← i1]
   linear_combination hrec
 let Δ:PowerSeries (R2 p):=
   n5 ((16:R2 p)^ (p-1))* (ai^p*a0)-ch
 have m9:Lp Δ=0:=by
   dsimp [Δ]
   rw [hY,gK,hV,k6,mul_zero,sub_zero]
 have mF:Δ.coeff 0=0:=by
   dsimp [Δ,ch]
   have mj: (n5 ((16:R2 p)^ (p-1))* (ai^p*a0)).coeff 0=
       (16:R2 p)^ (p-1):=by
     rw [ni,n7,map_mul,map_pow,
       ← n9 ai,
       ← n9 a0,mL,cy,one_pow,mul_one,mul_one]
   rw [map_sub,mj]
   rw [map_sum,Finset.sum_range_succ' _ h]
   have mb:∑k∈n3 h,
       (n5 (aw p h (k+1))*b1^ (k+1)).coeff 0=0:=by
     refine Finset.sum_eq_zero fun k _=> ?_
     rw [n7,map_mul,map_pow,
       ← n7,hF,zero_pow (Nat.succ_ne_zero k),mul_zero]
   rw [mb,zero_add,pow_zero,mul_one,PowerSeries.coeff_zero_C]
   rw [aw,if_pos (Nat.zero_le h),Nat.sub_zero,Nat.mul_zero,Nat.choose_zero_right,
     nV,mul_one,kH hp f1 hh,sub_self]
 have mz: (a0*a3).coeff 0=1:=by
   rw [n7,map_mul,← n7,
     cy,hU,mul_one]
 have cL:∀ (f:PowerSeries (R2 p)) (m:ℕ),
     (∀k< m,f.coeff k=0)→
     (∀k< m,(Dp f).coeff k=0)∧
       (Dp f).coeff m=((m:R2 p)- (p:R2 p)*h2)*f.coeff m:=by
   intro f m eN
   have h7:∀n≤ m,(tz f).coeff n=(n:R2 p)*f.coeff n:=by
     intro n n1
     dsimp [tz]
     rw [nJ,nh]
     rw [Finset.sum_eq_single 0]
     · simp [mz,bH]
     · intro i hi n0
       have mY:i≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
       rw [bH,eN (n-i) (by omega),mul_zero,mul_zero]
     · intro hnot;exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
   constructor
   · intro k hk
     dsimp [Dp]
     rw [map_sub,h7 k hk.le,eN k hk,mul_zero,nJ,
       nh]
     have h0:∑i∈n3 (k+1),(ps*a2).coeff i*f.coeff (k-i)=0:=
       Finset.sum_eq_zero fun i _=>by rw [eN (k-i) (by omega),mul_zero]
     rw [h0,sub_zero]
   · dsimp [Dp]
     rw [map_sub,h7 m le_rfl,show ps*a2=n5 ((p:R2 p)*h2) by simp [ps,a2],
       ni]
     ring
 have k5:∀m<p,Δ.coeff m=0:=by
   intro m
   induction m using oi with
   | h m ih=>
     intro f0
     cases m with
     | zero=>exact mF
     | succ m=>
       have hE:∀k< m+1,Δ.coeff k=0:=fun k hk=>ih k hk (by omega)
       have e3:=cL Δ (m+1) hE
       have e4:=cL (Dp Δ) (m+1) e3.1
       have hB:=cL (Dp (Dp Δ)) (m+1) e4.1
       have hH:∀ (G:PowerSeries (R2 p)),(∀k< m+1,G.coeff k=0)→
           (b1*G).coeff (m+1)=0:=by
         intro G hG
         rw [nJ,nh]
         refine Finset.sum_eq_zero fun i hi=> ?_
         cases i with
         | zero=>rw [hF,zero_mul]
         | succ i=>
           have mX:i+1≤ m+1:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
           rw [hG (m+1- (i+1)) (by omega),mul_zero]
       have me:∀k< m+1,
           (Dp (Dp (Dp Δ))+ (3*a2)*Dp (Dp Δ)+ (11*a2^4)*Dp Δ+ (3*a2^5)*Δ).coeff k=0:=by
         intro k hk
         have mN: (3*a2:PowerSeries (R2 p))=n5 (3*h2):=by
           simp [a2,map_ofNat]
         have mO: (11*a2^4:PowerSeries (R2 p))=n5 (11*h2^4):=by
           simp [a2,map_ofNat]
         have mP: (3*a2^5:PowerSeries (R2 p))=n5 (3*h2^5):=by
           simp [a2,map_ofNat]
         rw [mN,mO,mP]
         simp only [map_add,ni,hB.1 k hk,e4.1 k hk,e3.1 k hk,hE k hk,
           mul_zero,add_zero]
       have d0:=congrArg (oo (m+1)) m9
       dsimp [Lp] at d0
       rw [map_sub,hH _ me,sub_zero,hB.2,e4.2,e3.2,map_zero] at d0
       have hu:IsUnit (((m+1:ℕ):R2 p)- (p:R2 p)*h2):=by
         apply bO hp
         rw [map_sub,map_mul,map_natCast (red p) p,o4,zero_mul,sub_zero]
         have mG:IsUnit ((m+1:ℕ):R2 p):=aZ hp (Nat.succ_pos m) f0
         have :Fact p.Prime:=⟨hp⟩
         exact (mG.map (red p)).ne_zero
       have ml: (((m+1:ℕ):R2 p)- (p:R2 p)*h2)^3*Δ.coeff (m+1)=0:=by
         linear_combination d0
       exact (hu.pow 3).mul_right_eq_zero.mp ml
 intro m f0
 have h0:=k5 m f0
 dsimp [Δ,ch] at h0
 rw [map_sub,sub_eq_zero] at h0
 simpa [mul_assoc,b1] using h0
end RamanujanODEs
section HeckeCosets
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
private def a6 (p:ℕ):Option (ZMod p)→ Matrix (Fin 2) (Fin 2) ℤ
 | none=> !![(p:ℤ),0;0,1]
 | some j=> !![1,(j.val:ℤ);0,(p:ℤ)]
private lemma ay (p:ℕ) (m:Option (ZMod p)): (a6 p m).det=p:=by
 cases m<;>simp [a6,og]
private lemma lv (p:ℕ) (m:Option (ZMod p)):a6 p m 1 0=0:=by
 cases m<;>simp [a6]
private lemma it {p:ℕ} (hp:p.Prime) {m:Option (ZMod p)}
   {σ M:Matrix (Fin 2) (Fin 2) ℤ} (h:σ*a6 p m=M) (hM:M.det=p):σ.det=1:=by
 have h1:=congrArg Matrix.det h
 rw [Matrix.det_mul,ay,hM] at h1
 have a0: (p:ℤ)≠0:=by exact_mod_cast hp.ne_zero
 exact mul_right_cancel₀ a0 (by rw [h1,one_mul])
private lemma iM {p:ℕ} (hp:p.Prime) (a2:2<p) {c:ℤ} (h: (2:ℤ)∣p*c):
   (2:ℤ)∣c:=by
 have a0:¬ (2:ℤ)∣p:=by
   intro h2
   have a1: (2:ℕ)∣p:=by exact_mod_cast h2
   have :=(Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp a1
   omega
 exact (Int.prime_two.dvd_or_dvd h).resolve_left a0
private lemma jk {p:ℕ} (hp:p.Prime) (b1:2<p) (M:Matrix (Fin 2) (Fin 2) ℤ)
   (a0:M.det=p) (hc: (2:ℤ)∣M 1 0):
   ∃m:Option (ZMod p),∃σ:SL(2,ℤ),σ∈Gamma0 2∧
     (σ:Matrix (Fin 2) (Fin 2) ℤ)*a6 p m=M:=by
 have :Fact p.Prime:=⟨hp⟩
 suffices H:∃m:Option (ZMod p),∃σ:Matrix (Fin 2) (Fin 2) ℤ,(2:ℤ)∣σ 1 0∧
     σ*a6 p m=M by
   obtain ⟨m,σ,a2,hσ⟩:=H
   refine ⟨m,(⟨σ,it hp hσ a0⟩:SL(2,ℤ)), ?_,hσ⟩
   refine CongruenceSubgroup.Gamma0_mem.mpr ?_
   exact (nc _ 2).mpr a2
 have a1:M 0 0*M 1 1-M 0 1*M 1 0=p:=by rw [← a0,og]
 by_cases h0: (p:ℤ)∣M 0 0∧ (p:ℤ)∣M 1 0
 · obtain ⟨⟨a,ha⟩,⟨c,hc'⟩⟩:=h0
   refine ⟨none, !![a,M 0 1;c,M 1 1], ?_, ?_⟩
   · simp only [Matrix.of_apply,Matrix.cons_val',o3,o9,
       nS]
     exact iM hp b1 (hc'▸hc)
   · ext i j
     fin_cases i<;>fin_cases j<;>
       simp [a6,nE,nG,ha,hc']<;>ring
 ·
   have hZ: ((M 0 0:ℤ):ZMod p)* (M 1 1:ZMod p)- (M 0 1:ZMod p)* (M 1 0:ZMod p)=0:=by
     have :=congrArg (fun z:ℤ=> (z:ZMod p)) a1
     simpa using this
   have hex:∃j:ZMod p,(M 0 1:ZMod p)=j* (M 0 0:ZMod p)∧
       (M 1 1:ZMod p)=j* (M 1 0:ZMod p):=by
     by_cases hA: ((M 0 0:ℤ):ZMod p)=0
     · have hC: ((M 1 0:ℤ):ZMod p)≠0:=by
         intro hC
         exact h0 ⟨(nc _ p).mp hA,
           (nc _ p).mp hC⟩
       refine ⟨(M 1 1:ZMod p)/ (M 1 0:ZMod p), ?_,by field_simp⟩
       rw [hA,mul_zero]
       rw [hA,zero_mul,zero_sub,neg_eq_zero] at hZ
       exact (mul_eq_zero.mp hZ).resolve_right hC
     · refine ⟨(M 0 1:ZMod p)/ (M 0 0:ZMod p),by field_simp, ?_⟩
       field_simp
       linear_combination hZ
   obtain ⟨j,ai,al⟩:=hex
   have a3: (p:ℤ)∣M 0 1- (j.val:ℤ)*M 0 0:=by
     rw [← nc]
     push_cast
     rw [ZMod.natCast_zmod_val,ai,sub_self]
   have af: (p:ℤ)∣M 1 1- (j.val:ℤ)*M 1 0:=by
     rw [← nc]
     push_cast
     rw [ZMod.natCast_zmod_val,al,sub_self]
   obtain ⟨b,hb⟩:=a3
   obtain ⟨d,hd⟩:=af
   refine ⟨some j, !![M 0 0,b;M 1 0,d], ?_, ?_⟩
   · simpa using hc
   · ext i k
     fin_cases i<;>fin_cases k<;>
       simp [a6,nE,nG,-ZMod.natCast_val]<;>
       first | linear_combination-(hb) | linear_combination-(hd)
private lemma jl {p:ℕ} (hp:p.Prime) {σ σ':SL(2,ℤ)} {m m':Option (ZMod p)}
   (h: (σ:Matrix (Fin 2) (Fin 2) ℤ)*a6 p m=(σ':Matrix (Fin 2) (Fin 2) ℤ)*a6 p m'):
   m=m':=by
 have :Fact p.Prime:=⟨hp⟩
 have ai (τ:SL(2,ℤ)): ((τ 0 0:ℤ):ZMod p)* (τ 1 1:ZMod p)-
     (τ 0 1:ZMod p)* (τ 1 0:ZMod p)=1:=by
   have :=congrArg (fun z:ℤ=> (z:ZMod p)) (og (τ:Matrix (Fin 2) (Fin 2) ℤ))
   simp only [Matrix.SpecialLinearGroup.det_coe,Int.cast_one,Int.cast_sub,Int.cast_mul] at this
   exact this.symm
 have a2 (τ:SL(2,ℤ)): ((τ 0 0:ℤ):ZMod p)≠0∨ ((τ 1 0:ℤ):ZMod p)≠0:=by
   by_contra hc
   simp only [not_or,not_not] at hc
   have :=ai τ
   rw [hc.1,hc.2,zero_mul,mul_zero,sub_zero] at this
   exact zero_ne_one this
 have hE:∀i k,(((σ:Matrix (Fin 2) (Fin 2) ℤ)*a6 p m) i k:ZMod p)=
     (((σ':Matrix (Fin 2) (Fin 2) ℤ)*a6 p m') i k:ZMod p):=fun i k=>by rw [h]
 have al: ((p:ℤ):ZMod p)=0:=by simp
 cases m with
 | none=>
   cases m' with
   | none=>rfl
   | some j'=>
     exfalso
     have a0:=hE 0 0
     have a1:=hE 1 0
     simp [a6,nE,nG] at a0 a1
     rcases a2 σ' with h1 | h1
     · exact h1 a0.symm
     · exact h1 a1.symm
 | some j=>
   cases m' with
   | none=>
     exfalso
     have a0:=hE 0 0
     have a1:=hE 1 0
     simp [a6,nE,nG] at a0 a1
     rcases a2 σ with h1 | h1
     · exact h1 a0
     · exact h1 a1
   | some j'=>
     have a0:=hE 0 0
     have a1:=hE 1 0
     have a3:=hE 0 1
     have af:=hE 1 1
     simp [a6,nE,nG] at a0 a1 a3 af
     rw [a0] at a3
     rw [a1] at af
     congr 1
     rcases a2 σ' with h1 | h1
     · exact mul_right_cancel₀ h1 (by linear_combination a3)
     · exact mul_right_cancel₀ h1 (by linear_combination af)
open Classical in
private noncomputable def b0 (p:ℕ) (M:Matrix (Fin 2) (Fin 2) ℤ):Option (ZMod p):=
 if h:∃m:Option (ZMod p),∃σ:SL(2,ℤ),σ∈Gamma0 2∧
     (σ:Matrix (Fin 2) (Fin 2) ℤ)*a6 p m=M then Classical.choose h else none
private lemma bX {p:ℕ} (hp:p.Prime) (a1:2<p) {M:Matrix (Fin 2) (Fin 2) ℤ}
   (a0:M.det=p) (hc: (2:ℤ)∣M 1 0):
   ∃σ:SL(2,ℤ),σ∈Gamma0 2∧ (σ:Matrix (Fin 2) (Fin 2) ℤ)*a6 p (b0 p M)=M:=by
 have h:=jk hp a1 M a0 hc
 rw [b0,dif_pos h]
 exact Classical.choose_spec h
private lemma bU {σ:SL(2,ℤ)} (hσ:σ∈Gamma0 2): (2:ℤ)∣σ 1 0:=
 (nc _ 2).mp (Gamma0_mem.mp hσ)
private lemma et {A B:Matrix (Fin 2) (Fin 2) ℤ} (hA: (2:ℤ)∣A 1 0) (hB: (2:ℤ)∣B 1 0):
   (2:ℤ)∣ (A*B) 1 0:=by
 rw [nE,nG]
 exact dvd_add (hA.mul_right _) (hB.mul_left _)
private lemma ba (p:ℕ) (m:Option (ZMod p)): (2:ℤ)∣a6 p m 1 0:=by
 rw [lv];exact dvd_zero _
private lemma g6 {p:ℕ} (hp:p.Prime) (a1:2<p) {M:Matrix (Fin 2) (Fin 2) ℤ}
   {σ:SL(2,ℤ)} (hσ:σ∈Gamma0 2) {m:Option (ZMod p)}
   (h: (σ:Matrix (Fin 2) (Fin 2) ℤ)*a6 p m=M):
   b0 p M=m:=by
 have a0:M.det=p:=by rw [← h,Matrix.det_mul,ay,σ.2,one_mul]
 have hc: (2:ℤ)∣M 1 0:=h▸et (bU hσ) (ba p m)
 obtain ⟨σ',_,hσ'⟩:=bX hp a1 a0 hc
 exact jl hp (hσ'.trans h.symm)
private lemma fF {S Si X Y:Matrix (Fin 2) (Fin 2) ℤ} (hS:Si*S=1) (h:S*X=Y):
   X=Si*Y:=by
 rw [← h,← Matrix.mul_assoc,hS,Matrix.one_mul]
private lemma l1 {S Si G Gi X Y:Matrix (Fin 2) (Fin 2) ℤ} (hS:Si*S=1) (hG:Gi*G=1)
   (h:S*X=Y*Gi):Si*Y=X*G:=by
 rw [fF hS h,Matrix.mul_assoc,Matrix.mul_assoc,hG,Matrix.mul_one]
private lemma es (σ:SL(2,ℤ)):
   ((σ⁻¹:SL(2,ℤ)):Matrix (Fin 2) (Fin 2) ℤ)* (σ:Matrix (Fin 2) (Fin 2) ℤ)=1:=by
 rw [← o2,inv_mul_cancel,Matrix.SpecialLinearGroup.coe_one]
private noncomputable def eO (p:ℕ) (g:SL(2,ℤ)) (m:Option (ZMod p)):Option (ZMod p):=
 b0 p (a6 p m* (g:Matrix (Fin 2) (Fin 2) ℤ))
private lemma kh {p:ℕ} (hp:p.Prime) (a0:2<p) {g:SL(2,ℤ)} (hg:g∈Gamma0 2)
   (m:Option (ZMod p)):
   ∃σ:SL(2,ℤ),σ∈Gamma0 2∧ (σ:Matrix (Fin 2) (Fin 2) ℤ)*a6 p (eO p g m)=
     a6 p m* (g:Matrix (Fin 2) (Fin 2) ℤ):=
 bX hp a0 (by rw [Matrix.det_mul,ay,g.2,mul_one])
   (et (ba p m) (bU hg))
private lemma ki {p:ℕ} (hp:p.Prime) (a1:2<p) {g:SL(2,ℤ)} (hg:g∈Gamma0 2):
   Function.Surjective (eO p g):=by
 intro n
 have hg':g⁻¹∈Gamma0 2:=Subgroup.inv_mem _ hg
 obtain ⟨σ,hσ,a0⟩:=bX hp a1 (M:=a6 p n* ((g⁻¹:SL(2,ℤ)):Matrix _ _ ℤ))
   (by rw [Matrix.det_mul,ay,(g⁻¹).2,mul_one])
   (et (ba p n) (bU hg'))
 refine ⟨b0 p (a6 p n* ((g⁻¹:SL(2,ℤ)):Matrix _ _ ℤ)), ?_⟩
 generalize b0 p (a6 p n* ((g⁻¹:SL(2,ℤ)):Matrix _ _ ℤ))=m at a0
 show b0 p _=n
 exact g6 hp a1 (Subgroup.inv_mem _ hσ)
   (l1 (es σ) (es g) a0)
private def aA (M:Matrix (Fin 2) (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ:=
 !![M 1 1,-(M 1 0/2);-(2*M 0 1),M 0 0]
private lemma bp {M:Matrix (Fin 2) (Fin 2) ℤ} {c:ℤ} (hc:M 1 0=2*c):
   aA M= !![M 1 1,-c;-(2*M 0 1),M 0 0]:=by
 simp [aA,hc]
private lemma cR {M:Matrix (Fin 2) (Fin 2) ℤ} (hc: (2:ℤ)∣M 1 0): (aA M).det=M.det:=by
 obtain ⟨c,hc⟩:=hc
 rw [bp hc,Matrix.det_fin_two_of,og,hc]
 ring
private lemma dM (M:Matrix (Fin 2) (Fin 2) ℤ): (2:ℤ)∣aA M 1 0:=by
 simp [aA]
private lemma kC {A B:Matrix (Fin 2) (Fin 2) ℤ} (hA: (2:ℤ)∣A 1 0) (hB: (2:ℤ)∣B 1 0):
   aA (A*B)=aA A*aA B:=by
 obtain ⟨a,ha⟩:=hA
 obtain ⟨b,hb⟩:=hB
 have hab: (A*B) 1 0=2* (a*B 0 0+A 1 1*b):=by
   rw [nE,nG,ha,hb];ring
 rw [bp hab,bp ha,bp hb]
 ext i j
 fin_cases i<;>fin_cases j<;>
   simp [nE,nG,ha,hb]<;>ring
private lemma jM {M:Matrix (Fin 2) (Fin 2) ℤ} (hc: (2:ℤ)∣M 1 0):aA (aA M)=M:=by
 obtain ⟨c,hc⟩:=hc
 have h1:aA M 1 0=2* (-M 0 1):=by rw [bp hc];simp
 rw [bp h1,bp hc]
 ext i j
 fin_cases i<;>fin_cases j<;>simp [hc]
private def lp (σ:SL(2,ℤ)) (hσ:σ∈Gamma0 2):SL(2,ℤ):=
 ⟨aA σ,by rw [cR (bU hσ)];exact σ.2⟩
private lemma jL (σ:SL(2,ℤ)) (hσ:σ∈Gamma0 2):lp σ hσ∈Gamma0 2:=
 Gamma0_mem.mpr ((nc _ 2).mpr (dM _))
private noncomputable def eP (p:ℕ) (m:Option (ZMod p)):Option (ZMod p):=
 b0 p (aA (a6 p m))
private lemma kj {p:ℕ} (hp:p.Prime) (a0:2<p) (m:Option (ZMod p)):
   ∃σ:SL(2,ℤ),σ∈Gamma0 2∧ (σ:Matrix (Fin 2) (Fin 2) ℤ)*a6 p (eP p m)=
     aA (a6 p m):=
 bX hp a0 (by rw [cR (ba p m),ay]) (dM _)
private lemma kk {p:ℕ} (hp:p.Prime) (a2:2<p):Function.Surjective (eP p):=by
 intro n
 obtain ⟨τ,a3,a0⟩:=bX hp a2 (M:=aA (a6 p n))
   (by rw [cR (ba p n),ay]) (dM _)
 refine ⟨b0 p (aA (a6 p n)), ?_⟩
 generalize b0 p (aA (a6 p n))=m at a0
 have hg:a6 p m=((τ⁻¹:SL(2,ℤ)):Matrix (Fin 2) (Fin 2) ℤ)*aA (a6 p n):=
   fF (es τ) a0
 have a1:τ⁻¹∈Gamma0 2:=Subgroup.inv_mem _ a3
 show b0 p _=n
 apply g6 hp a2 (jL _ a1)
 rw [hg,kC (bU a1) (dM _),jM (ba p n)]
 rfl
private noncomputable def ad (M:Matrix (Fin 2) (Fin 2) ℤ):GL (Fin 2) ℝ:=
 if h: ((nP ℝ).mapMatrix M).det≠0 then
   Matrix.GeneralLinearGroup.mkOfDetNeZero _ h else 1
private lemma d5 {M:Matrix (Fin 2) (Fin 2) ℤ} (hM:M.det≠0):
   (ad M:Matrix (Fin 2) (Fin 2) ℝ)=(nP ℝ).mapMatrix M:=by
 have h: ((nP ℝ).mapMatrix M).det≠0:=by
   rw [← RingHom.map_det]
   show ((M.det:ℤ):ℝ)≠0
   exact_mod_cast hM
 rw [ad,dif_pos h]
 rfl
private lemma c5 {M:Matrix (Fin 2) (Fin 2) ℤ} (hM:M.det≠0) (i j:Fin 2):
   (ad M:Matrix (Fin 2) (Fin 2) ℝ) i j=(M i j:ℝ):=by
 rw [d5 hM];rfl
private lemma bw {M:Matrix (Fin 2) (Fin 2) ℤ} (hM:M.det≠0): (ad M).det.val=(M.det:ℝ):=by
 rw [om,d5 hM,← RingHom.map_det]
 rfl
private lemma dS {M N:Matrix (Fin 2) (Fin 2) ℤ} (hM:M.det≠0) (hN:N.det≠0):
   ad (M*N)=ad M*ad N:=by
 have a0: (M*N).det≠0:=by rw [Matrix.det_mul];exact mul_ne_zero hM hN
 apply Units.ext
 rw [Units.val_mul,d5 hM,d5 hN,d5 a0,map_mul]
private lemma cH (σ:SL(2,ℤ)):mapGL ℝ σ=ad (σ:Matrix (Fin 2) (Fin 2) ℤ):=by
 have h1: (σ:Matrix (Fin 2) (Fin 2) ℤ).det≠0:=by rw [σ.2];exact one_ne_zero
 apply Units.ext
 ext i j
 rw [aP,c5 h1]
private lemma gg {M:Matrix (Fin 2) (Fin 2) ℤ} (hM:M.det≠0) (hc: (2:ℤ)∣M 1 0):
   ad M*W2=W2*ad (aA M):=by
 have a0: (aA M).det≠0:=by rw [cR hc];exact hM
 obtain ⟨c,hc⟩:=hc
 have a2:nt 2≠0:=Real.sqrt_ne_zero'.mpr two_pos
 have a1:nt 2*nt 2=2:=Real.mul_self_sqrt (by norm_num)
 apply Units.ext
 ext i j
 rw [Units.val_mul,Units.val_mul,nE,nG,nE,
   nG,c5 hM,c5 hM,c5 a0,c5 a0,co,bp hc]
 fin_cases i<;>fin_cases j<;>simp [hc]<;> (try field_simp)<;>
   simp only [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]
 ring
private lemma bM {M:Matrix (Fin 2) (Fin 2) ℤ} (hM:M.det≠0) (τ:ℍ):
   denom (ad M) τ=(M 1 0:ℂ)*τ+M 1 1:=by
 simp [denom,c5 hM]
private lemma dz {M:Matrix (Fin 2) (Fin 2) ℤ} (hM:0<M.det) (τ:ℍ):
   ((ad M•τ:ℍ):ℂ)=((M 0 0:ℂ)*τ+M 0 1)/ ((M 1 0:ℂ)*τ+M 1 1):=by
 have a0:M.det≠0:=hM.ne'
 rw [nZ (by rw [bw a0];exact_mod_cast hM)]
 simp [num,denom,c5 a0]
private lemma aY {k:ℤ} {g:GL (Fin 2) ℝ} (hg:0<g.det.val) (f:ℍ→ℂ) (τ:ℍ):
   (f∣[k] g) τ=f (g•τ)* ((g.det.val:ℂ))^ (k-1)*denom g τ^ (-k):=by
 have hg':0< (g:Matrix (Fin 2) (Fin 2) ℝ).det:=by
   rwa [om] at hg
 rw [ModularForm.slash_apply,abs_of_pos hg]
 simp [UpperHalfPlane.σ,hg']
private lemma cd {k:ℤ} (A B:GL (Fin 2) ℝ) (hB:B.det.val=1) (f:ℍ→ℂ) (τ:ℍ):
   (f∣[k] A) (B•τ)=denom B τ^k* (f∣[k] (A*B)) τ:=by
 rw [nj,aY (g:=B) (by rw [hB];exact one_pos) (f∣[k] A),hB]
 have hd:denom B τ≠0:=denom_ne_zero B τ
 rw [Complex.ofReal_one,one_zpow,mul_one,zpow_neg,mul_comm,
   inv_mul_cancel_right₀ (zpow_ne_zero _ hd)]
private lemma cl (σ:SL(2,ℤ)): (mapGL ℝ σ).det.val=1:=by
 have h1: (σ:Matrix (Fin 2) (Fin 2) ℤ).det≠0:=by rw [σ.2];exact one_ne_zero
 rw [cH,bw h1,σ.2,Int.cast_one]
end HeckeCosets
section BranchFamilies
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
structure aV (p n:ℕ) (Φ:Matrix (Fin 2) (Fin 2) ℤ→ℍ→ℂ):Prop where
 left :∀σ:SL(2,ℤ),σ∈Gamma0 2 →∀M:Matrix (Fin 2) (Fin 2) ℤ,M.det=p →
   (2:ℤ)∣M 1 0 → Φ ((σ:Matrix (Fin 2) (Fin 2) ℤ)*M)=Φ M
 right :∀σ:SL(2,ℤ),σ∈Gamma0 2 →∀M:Matrix (Fin 2) (Fin 2) ℤ,M.det=p →
   (2:ℤ)∣M 1 0 →∀τ:ℍ,Φ M (mapGL ℝ σ•τ)=
     denom (mapGL ℝ σ) τ^ (2* (n:ℤ))*Φ (M* (σ:Matrix (Fin 2) (Fin 2) ℤ)) τ
 fricke:∀M:Matrix (Fin 2) (Fin 2) ℤ,M.det=p → (2:ℤ)∣M 1 0 →∀τ:ℍ,
   Φ M (W2•τ)=(-1)^n*denom W2 τ^ (2* (n:ℤ))*Φ (aA M) τ
private noncomputable def ag (p:ℕ) [NeZero p] (Φ:Matrix (Fin 2) (Fin 2) ℤ→ℍ→ℂ) (k:ℕ)
   (τ:ℍ):ℂ:=
 ∑t∈Finset.powersetCard k (Finset.univ:Finset (Option (ZMod p))),∏m∈t,Φ (a6 p m) τ
private lemma eV {α:Type*} [Fintype α] [DecidableEq α] (e:α ≃ α) (k:ℕ)
   (f:α →ℂ):
   ∑t∈Finset.powersetCard k (Finset.univ:Finset α),∏m∈t,f (e m)=
     ∑t∈Finset.powersetCard k (Finset.univ:Finset α),∏m∈t,f m:=by
 refine Finset.sum_nbij' (fun t=>t.map e.toEmbedding) (fun t=>t.map e.symm.toEmbedding)
   ?_ ?_ ?_ ?_ ?_
 · intro t ht
   simp only [Finset.mem_powersetCard,Finset.subset_univ,true_and] at ht⊢
   rwa [Finset.card_map]
 · intro t ht
   simp only [Finset.mem_powersetCard,Finset.subset_univ,true_and] at ht⊢
   rwa [Finset.card_map]
 · intro t _
   ext x;simp
 · intro t _
   ext x;simp
 · intro t _
   rw [Finset.prod_map]
   rfl
private lemma eU {α:Type*} [Fintype α] [DecidableEq α] (k:ℕ) (c:ℂ)
   (f:α →ℂ):
   ∑t∈Finset.powersetCard k (Finset.univ:Finset α),∏m∈t,(c*f m)=
     c^k*∑t∈Finset.powersetCard k (Finset.univ:Finset α),∏m∈t,f m:=by
 rw [np]
 refine n8 rfl fun t ht=> ?_
 rw [Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp ht).2]
variable {p n:ℕ} {Φ:Matrix (Fin 2) (Fin 2) ℤ→ℍ→ℂ}
private lemma aV.iN (hF:aV p n Φ) (hp:p.Prime) (a1:2<p)
   {σ:SL(2,ℤ)} (hσ:σ∈Gamma0 2) (m:Option (ZMod p)) (τ:ℍ):
   Φ (a6 p m) (mapGL ℝ σ•τ)=
     denom (mapGL ℝ σ) τ^ (2* (n:ℤ))*Φ (a6 p (eO p σ m)) τ:=by
 rw [hF.right σ hσ (a6 p m) (ay p m) (ba p m) τ]
 obtain ⟨σ',hσ',a0⟩:=kh hp a1 hσ m
 rw [← a0,hF.left σ' hσ' _ (ay p _) (ba p _)]
private lemma aV.j5 (hF:aV p n Φ) (hp:p.Prime) (a1:2<p)
   (m:Option (ZMod p)) (τ:ℍ):
   Φ (a6 p m) (W2•τ)=
     ((-1)^n*denom W2 τ^ (2* (n:ℤ)))*Φ (a6 p (eP p m)) τ:=by
 rw [hF.fricke (a6 p m) (ay p m) (ba p m) τ]
 obtain ⟨σ',hσ',a0⟩:=kj hp a1 m
 rw [← a0,hF.left σ' hσ' _ (ay p _) (ba p _)]
private lemma aV.kz (hF:aV p n Φ) (hp:p.Prime) (a1:2<p)
   [NeZero p] {σ:SL(2,ℤ)} (hσ:σ∈Gamma0 2) (k:ℕ) (τ:ℍ):
   ag p Φ k (mapGL ℝ σ•τ)=(denom (mapGL ℝ σ) τ^ (2* (n:ℤ)))^k*ag p Φ k τ:=by
 have a0:=ki (p:=p) hp a1 hσ
 let e:Option (ZMod p)≃ Option (ZMod p):=
   Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr a0,a0⟩
 simp only [ag,hF.iN hp a1 hσ]
 rw [eU]
 congr 1
 exact eV e k (fun m=>Φ (a6 p m) τ)
private lemma aV.lo (hF:aV p n Φ) (hp:p.Prime) (a1:2<p)
   [NeZero p] (k:ℕ) (τ:ℍ):
   ag p Φ k (W2•τ)=((-1)^n*denom W2 τ^ (2* (n:ℤ)))^k*ag p Φ k τ:=by
 have a0:=kk (p:=p) hp a1
 let e:Option (ZMod p)≃ Option (ZMod p):=
   Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr a0,a0⟩
 simp only [ag,hF.j5 hp a1]
 rw [eU]
 congr 1
 exact eV e k (fun m=>Φ (a6 p m) τ)
private lemma aV.gd (hF:aV p n Φ) (hp:p.Prime) (a0:2<p)
   [NeZero p] (k:ℕ) (σ:SL(2,ℤ)) (hσ:σ∈Gamma0 2):
   ag p Φ k∣[2* ((k*n:ℕ):ℤ)] σ=ag p Φ k:=by
 ext τ
 change (ag p Φ k∣[2* ((k*n:ℕ):ℤ)] mapGL ℝ σ) τ=_
 rw [aY (by rw [cl];exact one_pos),cl,hF.kz hp a0 hσ,
   Complex.ofReal_one,one_zpow,mul_one]
 have hd:denom (mapGL ℝ σ) τ≠0:=denom_ne_zero _ τ
 rw [← zpow_natCast,← zpow_mul,mul_comm,← mul_assoc,← zpow_add₀ hd]
 push_cast
 rw [show -(2* ((k:ℤ)*n))+2*n*k=0 by ring,zpow_zero,one_mul]
private lemma aV.dt (hF:aV p n Φ) (hp:p.Prime) (a0:2<p)
   [NeZero p] (k:ℕ):
   ag p Φ k∣[2* ((k*n:ℕ):ℤ)] W2=((-1:ℂ)^ (k*n))•ag p Φ k:=by
 ext τ
 rw [aY (by rw [aT];exact one_pos),aT,hF.lo hp a0,
   Complex.ofReal_one,one_zpow,mul_one,nC,smul_eq_mul]
 have hd:denom W2 τ≠0:=denom_ne_zero _ τ
 rw [mul_pow,← pow_mul,← zpow_natCast (denom W2 τ^ (2* (n:ℤ))),← zpow_mul]
 have :denom W2 τ^ (2* (n:ℤ)* (k:ℤ))*denom W2 τ^ (-(2* ((k*n:ℕ):ℤ)))=1:=by
   rw [← zpow_add₀ hd];push_cast;rw [show 2* (n:ℤ)*k+-(2* (k*n))=0 by ring,zpow_zero]
 rw [mul_comm n k]
 linear_combination ((-1:ℂ)^ (k*n)*ag p Φ k τ)*this
private lemma fq (p:ℕ) [NeZero p] (Φ:Matrix (Fin 2) (Fin 2) ℤ→ℍ→ℂ) (k:ℕ):
   ag p Φ k=∑t∈Finset.powersetCard k (Finset.univ:Finset (Option (ZMod p))),
     ∏m∈t,Φ (a6 p m):=by
 ext τ
 simp [ag,Finset.sum_apply,Finset.prod_apply]
private lemma k9 [NeZero p] (a0:∀m:Option (ZMod p),MDiff (Φ (a6 p m))) (k:ℕ):
   MDiff (ag p Φ k):=by
 rw [fq]
 refine Finset.sum_induction _ (fun f:ℍ→ℂ=>MDiff f) (fun f g hf hg=>hf.add hg)
   mdifferentiable_const ?_
 intro t _
 exact Finset.prod_induction _ (fun f:ℍ→ℂ=>MDiff f) (fun f g hf hg=>hf.mul hg)
   mdifferentiable_const (fun m _=>a0 m)
private lemma kR [NeZero p] (a0:∀m:Option (ZMod p),IsBoundedAtImInfty (Φ (a6 p m)))
   (k:ℕ):IsBoundedAtImInfty (ag p Φ k):=by
 rw [fq]
 refine Finset.sum_induction _ (fun f:ℍ→ℂ=>IsBoundedAtImInfty f) (fun f g hf hg=>hf.add hg)
   (zero_form_isBoundedAtImInfty) ?_
 intro t _
 exact Finset.prod_induction _ (fun f:ℍ→ℂ=>IsBoundedAtImInfty f) (fun f g hf hg=>hf.mul hg)
   (Filter.const_boundedAtFilter _ (1:ℂ)) (fun m _=>a0 m)
private noncomputable def dV (hF:aV p n Φ) (hp:p.Prime) (a0:2<p) [NeZero p]
   (a3:∀m:Option (ZMod p),MDiff (Φ (a6 p m)))
   (a2:∀m:Option (ZMod p),IsBoundedAtImInfty (Φ (a6 p m))) (k:ℕ):
   ModularForm ao (2* ((k*n:ℕ):ℤ)) where
 toFun:=ag p Φ k
 slash_action_eq':=by
   rintro _ ⟨γ,a1,rfl⟩
   exact hF.gd hp a0 k γ a1
 holo':=k9 a3 k
 bdd_at_cusps' hc:=cu (ε:=(-1:ℂ)^ (k*n))
   (fun γ a1=>hF.gd hp a0 k γ a1) (hF.dt hp a0 k) (kR a2 k) hc
private lemma m5 (hF:aV p n Φ) (hp:p.Prime) (a1:2<p) [NeZero p]
   (a2:∀m:Option (ZMod p),MDiff (Φ (a6 p m)))
   (a0:∀m:Option (ZMod p),IsBoundedAtImInfty (Φ (a6 p m))) (k:ℕ):
   (dV hF hp a1 a2 a0 k:ℍ→ℂ)=ag p Φ k:=rfl
private lemma ed (p:ℕ) [NeZero p] (Φ:Matrix (Fin 2) (Fin 2) ℤ→ℍ→ℂ) (τ:ℍ)
   (Y:ℂ):
   ∏m:Option (ZMod p),(Y-Φ (a6 p m) τ)=
     ∑k∈n3 (p+1+1),(-1)^k*ag p Φ k τ*Y^ (p+1-k):=by
 have hv:=Multiset.prod_X_add_C_eq_sum_esymm
   ((Finset.univ:Finset (Option (ZMod p))).val.map fun m=>-Φ (a6 p m) τ)
 have a0:=congrArg (Polynomial.eval Y) hv
 rw [Polynomial.eval_multiset_prod,Multiset.map_map,Polynomial.eval_finsetSum] at a0
 simp only [Multiset.card_map,Finset.card_val,Finset.card_univ,Fintype.card_option,
   ZMod.card,nn,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
   Polynomial.eval_mul,Polynomial.eval_pow,Finset.esymm_map_val] at a0
 have hL: (∏m:Option (ZMod p),(Y-Φ (a6 p m) τ))=
     (Multiset.map (fun x=>Y+x)
       (Multiset.map (fun m=>-Φ (a6 p m) τ) Finset.univ.val)).prod:=by
   rw [Multiset.map_map,Finset.prod_eq_multiset_prod]
   congr 1
 rw [hL,a0]
 refine n8 rfl fun k _=> ?_
 rw [ag,np,Finset.sum_mul,Finset.sum_mul]
 refine n8 rfl fun t ht=> ?_
 rw [Finset.prod_neg,(Finset.mem_powersetCard.mp ht).2]
end BranchFamilies
section QCalculus
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
structure ac (f:ℍ→ℂ):Prop where
 per:Periodic (f∘ofComplex) 1
 mdiff:MDiff f
 bdd:IsBoundedAtImInfty f
private lemma fG (z:ℂ):Periodic.qParam 1 (z+1)=Periodic.qParam 1 z:=by
 rw [aS,aS,mul_add,mul_one,Complex.exp_add,
   Complex.exp_two_pi_mul_I,mul_one]
namespace ac
variable {f g:ℍ→ℂ}
private lemma bt (hf:ac f):AnalyticAt ℂ (cuspFunction 1 f) 0:=
 analyticAt_cuspFunction_zero one_pos hf.per hf.mdiff hf.bdd
private lemma mul (hf:ac f) (hg:ac g):ac (f*g):=
 ⟨fun z=>by
   show (f∘ofComplex) (z+1)* (g∘ofComplex) (z+1)=(f∘ofComplex) z* (g∘ofComplex) z
   rw [hf.per z,hg.per z],hf.mdiff.mul hg.mdiff,hf.bdd.mul hg.bdd⟩
private lemma add (hf:ac f) (hg:ac g):ac (f+g):=
 ⟨fun z=>by
   show (f∘ofComplex) (z+1)+ (g∘ofComplex) (z+1)=(f∘ofComplex) z+ (g∘ofComplex) z
   rw [hf.per z,hg.per z],hf.mdiff.add hg.mdiff,hf.bdd.add hg.bdd⟩
private lemma const (c:ℂ):ac (fun _=>c):=
 ⟨fun _=>rfl,mdifferentiable_const,Filter.const_boundedAtFilter _ c⟩
private lemma one:ac (1:ℍ→ℂ):=const 1
private lemma zero:ac (0:ℍ→ℂ):=const 0
private lemma smul (c:ℂ) (hf:ac f):ac (c•f):=by
 have h:c•f=(fun _=>c)*f:=by ext τ;simp
 rw [h];exact (const c).mul hf
private lemma neg (hf:ac f):ac (-f):=by
 have h:-f=(-1:ℂ)•f:=by ext τ;simp
 rw [h];exact hf.smul _
private lemma sub (hf:ac f) (hg:ac g):ac (f-g):=by
 rw [sub_eq_add_neg];exact hf.add hg.neg
private lemma pow (hf:ac f) (n:ℕ):ac (f^n):=by
 induction n with
 | zero=>rw [pow_zero];exact one
 | succ n ih=>rw [pow_succ];exact ih.mul hf
private lemma sum {ι:Type*} (s:Finset ι) {F:ι →ℍ→ℂ} (hF:∀i∈s,ac (F i)):
   ac (∑i∈s,F i):=
 Finset.sum_induction _ ac (fun _ _ h1 h2=>h1.add h2) zero hF
private lemma prod {ι:Type*} (s:Finset ι) {F:ι →ℍ→ℂ} (hF:∀i∈s,ac (F i)):
   ac (∏i∈s,F i):=
 Finset.prod_induction _ ac (fun _ _ h1 h2=>h1.mul h2) one hF
private lemma cW (hf:ac f) (hg:ac g):
   qExpansion 1 (f*g)=qExpansion 1 f*qExpansion 1 g:=
 qExpansion_mul hf.bt hg.bt
private lemma gL (hf:ac f) (hg:ac g):
   qExpansion 1 (f+g)=qExpansion 1 f+qExpansion 1 g:=
 qExpansion_add hf.bt hg.bt
private lemma l7 (hf:ac f) (hg:ac g):
   qExpansion 1 (f-g)=qExpansion 1 f-qExpansion 1 g:=
 qExpansion_sub hf.bt hg.bt
private lemma cm (c:ℂ) (hf:ac f):
   qExpansion 1 (c•f)=n5 c*qExpansion 1 f:=by
 rw [qExpansion_smul hf.bt,PowerSeries.smul_eq_C_mul]
private lemma kl (c:ℂ):qExpansion 1 (fun _:ℍ=>c)=n5 c:=by
 have h: (fun _:ℍ=>c)=c• (1:ℍ→ℂ):=by ext τ;simp
 rw [h,cm c one,qExpansion_one,mul_one]
private lemma l6 (hf:ac f) (n:ℕ):qExpansion 1 (f^n)=qExpansion 1 f^n:=by
 induction n with
 | zero=>rw [pow_zero,pow_zero,qExpansion_one]
 | succ n ih=>rw [pow_succ,pow_succ,cW (hf.pow n) hf,ih]
private lemma gM {ι:Type*} [DecidableEq ι] (s:Finset ι) {F:ι →ℍ→ℂ}
   (hF:∀i∈s,ac (F i)):
   qExpansion 1 (∑i∈s,F i)=∑i∈s,qExpansion 1 (F i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using qExpansion_zero 1
 | insert a s ha ih=>
   rw [Finset.sum_insert ha,Finset.sum_insert ha,
     gL (hF a (Finset.mem_insert_self a s))
       (sum s fun i hi=>hF i (Finset.mem_insert_of_mem hi)),
     ih fun i hi=>hF i (Finset.mem_insert_of_mem hi)]
private lemma kI {ι:Type*} [DecidableEq ι] (s:Finset ι) {F:ι →ℍ→ℂ}
   (hF:∀i∈s,ac (F i)):
   qExpansion 1 (∏i∈s,F i)=∏i∈s,qExpansion 1 (F i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using qExpansion_one 1
 | insert a s ha ih=>
   rw [Finset.prod_insert ha,Finset.prod_insert ha,
     cW (hF a (Finset.mem_insert_self a s))
       (prod s fun i hi=>hF i (Finset.mem_insert_of_mem hi)),
     ih fun i hi=>hF i (Finset.mem_insert_of_mem hi)]
end ac
private lemma ep {f:ℍ→ℂ} {c:ℕ→ℂ} (hf:MDiff f)
   (hs:∀τ:ℍ,HasSum (fun m=>c m•Periodic.qParam 1 τ^m) (f τ)):
   ac f∧qExpansion 1 f=nv c:=by
 have a1:Periodic (f∘ofComplex) 1:=by
   intro z
   by_cases hz:0<z.im
   · have a0:0< (z+1).im:=by simpa using hz
     simp only [nn,ofComplex_apply_of_im_pos hz,ofComplex_apply_of_im_pos a0]
     have e:Periodic.qParam 1 ((⟨z+1,a0⟩:ℍ):ℂ)=
         Periodic.qParam 1 ((⟨z,hz⟩:ℍ):ℂ):=by
       exact fG z
     have h1:=hs ⟨z+1,a0⟩
     rw [e] at h1
     exact h1.unique (hs ⟨z,hz⟩)
   · have a0:¬0< (z+1).im:=by simpa using hz
     simp only [nn,ofComplex_apply_of_im_nonpos (not_lt.mp hz),
       ofComplex_apply_of_im_nonpos (not_lt.mp a0)]
 have hN:ac f:=⟨a1,hf,isBoundedAtImInfty_of_hasSum_qExpansion one_pos hs⟩
 refine ⟨hN, ?_⟩
 ext m
 rw [nB]
 exact (e5 hN.bt hs m).symm
private lemma el {F:ℂ→ℂ} (hF:DifferentiableOn ℂ F (nR 0 1)):
   ac (fun τ:ℍ=>F (Periodic.qParam 1 τ))∧
     ∀m,(qExpansion 1 (fun τ:ℍ=>F (Periodic.qParam 1 τ))).coeff m=
       (m.factorial:ℂ)⁻¹*iteratedDeriv m F 0:=by
 set f:ℍ→ℂ:=fun τ=>F (Periodic.qParam 1 τ) with a0
 have al:Periodic (f∘ofComplex) 1:=by
   intro z
   by_cases hz:0<z.im
   · have a2:0< (z+1).im:=by simpa using hz
     simp only [a0,nn,ofComplex_apply_of_im_pos hz,
       ofComplex_apply_of_im_pos a2,UpperHalfPlane.coe_mk,fG]
   · have a2:¬0< (z+1).im:=by simpa using hz
     simp only [nn,ofComplex_apply_of_im_nonpos (not_lt.mp hz),
       ofComplex_apply_of_im_nonpos (not_lt.mp a2)]
 have af:Set.MapsTo (Periodic.qParam 1) upperHalfPlaneSet (nR 0 1):=
   fun z hz=>mem_ball_zero_iff.mpr (Periodic.norm_qParam_lt_one one_pos hz)
 have b3:MDiff f:=by
   rw [UpperHalfPlane.mdifferentiable_iff]
   refine (hF.comp (Periodic.differentiable_qParam.differentiableOn) af).congr fun z hz=> ?_
   simp [a0,nn,ofComplex_apply_of_im_pos hz]
 have a3:ContinuousAt F 0:=
   hF.continuousOn.continuousAt (nm (0:ℂ) one_pos)
 have ai:IsBoundedAtImInfty f:=
   (a3.tendsto.comp (oj one_pos)).isBigO_one ℝ
 have hN:ac f:=⟨al,b3,ai⟩
 refine ⟨hN,fun m=> ?_⟩
 have b1:cuspFunction 1 f=ᶠ[𝓝 (0:ℂ)] F:=by
   refine (hN.bt.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE a3).mp ?_
   filter_upwards [self_mem_nhdsWithin,
     nhdsWithin_le_nhds (nm (0:ℂ) one_pos)] with q a1 hq
   have b2:=Periodic.im_invQParam_pos_of_norm_lt_one one_pos
     (by simpa [dist_zero_right] using hq) a1
   simp only [cuspFunction,Periodic.cuspFunction_eq_of_nonzero 1 _ a1,nn,
     ofComplex_apply_of_im_pos b2,a0,UpperHalfPlane.coe_mk,
     Periodic.qParam_right_inv one_ne_zero a1]
 rw [qExpansion_coeff,b1.iteratedDeriv_eq]
private def cq (a:ℝ) (ha:0<a) (b:ℝ) (τ:ℍ):ℍ:=
 ⟨(a:ℂ)*τ+b,by simpa using mul_pos ha τ.im_pos⟩
@[simp]
private lemma m7 (a:ℝ) (ha:0<a) (b:ℝ) (τ:ℍ):
   (cq a ha b τ:ℂ)=(a:ℂ)*τ+b:=rfl
private lemma fA {f:ℍ→ℂ} (hf:MDiff f) (a:ℝ) (ha:0<a) (b:ℝ):
   MDiff (fun τ:ℍ=>f (cq a ha b τ)):=by
 rw [UpperHalfPlane.mdifferentiable_iff] at hf⊢
 have h2:DifferentiableOn ℂ (fun z:ℂ=> (a:ℂ)*z+b) upperHalfPlaneSet:=by fun_prop
 have a0:Set.MapsTo (fun z:ℂ=> (a:ℂ)*z+b) upperHalfPlaneSet upperHalfPlaneSet:=
   fun z hz=>by
     change 0< ((a:ℂ)*z+b).im
     have :0<z.im:=hz
     simpa using mul_pos ha this
 refine (hf.comp h2 a0).congr fun z hz=> ?_
 have a1:0< ((a:ℂ)*z+b).im:=a0 hz
 simp only [nn,ofComplex_apply_of_im_pos hz,ofComplex_apply_of_im_pos a1]
 rfl
private noncomputable def aH (n:ℕ) [NeZero n] (τ:ℍ):ℍ:=
 cq n (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)) 0 τ
@[simp]
private lemma ck (n:ℕ) [NeZero n] (τ:ℍ): (aH n τ:ℂ)=(n:ℂ)*τ:=by
 simp [aH]
private lemma jw (n:ℕ) [NeZero n] (τ:ℍ):
   Periodic.qParam 1 (aH n τ:ℂ)=Periodic.qParam 1 τ^n:=by
 rw [ck,aS,aS,← nM]
 congr 1;ring
private lemma ac.cj {f:ℍ→ℂ} (hf:ac f) (n:ℕ) [NeZero n]:
   ac (fun τ=>f (aH n τ))∧
     qExpansion 1 (fun τ=>f (aH n τ))=
       PowerSeries.expand n (NeZero.ne n) (qExpansion 1 f):=by
 have hn:0<n:=Nat.pos_of_ne_zero (NeZero.ne n)
 have a1:MDiff (fun τ=>f (aH n τ)):=fA hf.mdiff _ _ 0
 have hs:∀τ:ℍ,HasSum (fun m=> ((PowerSeries.expand n (NeZero.ne n) (qExpansion 1 f)).coeff m)•
     Periodic.qParam 1 τ^m) (f (aH n τ)):=by
   intro τ
   have h0:=hasSum_qExpansion one_pos hf.per hf.mdiff hf.bdd (aH n τ)
   rw [jw] at h0
   have hinj:Function.Injective (fun k:ℕ=>n*k):=fun a b h=>by
     simpa [hn.ne'] using h
   rw [← hasSum_extend_zero hinj] at h0
   convert h0 using 1
   ext m
   rw [PowerSeries.coeff_expand]
   split_ifs with a0
   · obtain ⟨k,rfl⟩:=a0
     rw [hinj.extend_apply,Nat.mul_div_cancel_left _ hn,← pow_mul]
   · rw [Function.extend_apply' _ _ _ (by rintro ⟨k,rfl⟩;exact a0 ⟨k,rfl⟩)]
     simp
 obtain ⟨hN,hq⟩:=ep a1 hs
 refine ⟨hN, ?_⟩
 rw [hq]
 ext m;simp
private noncomputable def aR (p:ℕ) [NeZero p] (j:ℕ) (τ:ℍ):ℍ:=
 cq (1/p) (by
   have : (0:ℝ)<p:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
   positivity) (j/p) τ
@[simp]
private lemma cM (p:ℕ) [NeZero p] (j:ℕ) (τ:ℍ):
   (aR p j τ:ℂ)=((τ:ℂ)+j)/p:=by
 simp [aR]
 ring
private lemma fY (p:ℕ) [NeZero p] (j:ℕ) (τ:ℍ):
   (aH p (aR p j τ):ℂ)=(τ:ℂ)+j:=by
 have : (p:ℂ)≠0:=by exact_mod_cast NeZero.ne p
 rw [ck,cM];field_simp
private noncomputable def bg (p:ℕ) [NeZero p] (F:ℍ→ℂ) (τ:ℍ):ℂ:=
 ∑j∈n3 p,F (aR p j τ)
private lemma ik (p:ℕ) [NeZero p] (hp:p.Prime) (τ:ℍ) (n:ℕ):
   ∑j∈n3 p,Periodic.qParam 1 (aR p j τ:ℂ)^n=
     if p∣n then (p:ℂ)*Periodic.qParam 1 τ^ (n/p) else 0:=by
 have al: (p:ℂ)≠0:=by exact_mod_cast hp.ne_zero
 set ζ:ℂ:=Complex.exp (2*π*I/p) with ai
 have a3 (j:ℕ):Periodic.qParam 1 (aR p j τ:ℂ)^n=
     Complex.exp (2*π*I*τ*n/p)* (ζ^n)^j:=by
   rw [cM,aS,← nM,ai,← nM,
     ← nM,← Complex.exp_add]
   congr 1;field_simp
 simp only [a3,← np]
 have a0:IsPrimitiveRoot ζ p:=Complex.isPrimitiveRoot_exp p hp.ne_zero
 split_ifs with a1
 · obtain ⟨k,rfl⟩:=a1
   have h1:ζ^ (p*k)=1:=by rw [pow_mul,a0.pow_eq_one,one_pow]
   rw [h1]
   simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
   rw [Nat.mul_div_cancel_left _ hp.pos,aS,← nM,mul_comm]
   congr 2;push_cast;field_simp
 · have af:Nat.Coprime n p:=(Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr a1))
   have a2:IsPrimitiveRoot (ζ^n) p:=a0.pow_of_coprime n af
   rw [a2.geom_sum_eq_zero hp.one_lt,mul_zero]
private lemma ac.dI {F:ℍ→ℂ} (hF:ac F) (p:ℕ) [NeZero p] (hp:p.Prime):
   ac (OMA.bg p F)∧
     qExpansion 1 (OMA.bg p F)=
       nv fun m=> (p:ℂ)* (qExpansion 1 F).coeff (p*m):=by
 have a1:MDiff (OMA.bg p F):=by
   have :OMA.bg p F=∑j∈n3 p,fun τ=>F (aR p j τ):=by
     ext τ;simp [bg,Finset.sum_apply]
   rw [this]
   exact Finset.sum_induction _ (fun f:ℍ→ℂ=>MDiff f) (fun f g hf hg=>hf.add hg)
     mdifferentiable_const (fun j _=>fA hF.mdiff _ _ _)
 have hs:∀τ:ℍ,HasSum (fun m=> ((p:ℂ)* (qExpansion 1 F).coeff (p*m))•
     Periodic.qParam 1 τ^m) (OMA.bg p F τ):=by
   intro τ
   have h0:HasSum (fun n=>∑j∈n3 p,
       (qExpansion 1 F).coeff n•Periodic.qParam 1 (aR p j τ:ℂ)^n) (OMA.bg p F τ):=
     hasSum_sum fun j _=>hasSum_qExpansion one_pos hF.per hF.mdiff hF.bdd (aR p j τ)
   simp only [smul_eq_mul,← np,ik p hp τ] at h0
   have hinj:Function.Injective (fun k:ℕ=>p*k):=fun a b h=>by
     simpa [hp.ne_zero] using h
   rw [← hasSum_extend_zero hinj]
   convert h0 using 1
   ext n
   split_ifs with a0
   · obtain ⟨k,rfl⟩:=a0
     rw [hinj.extend_apply,Nat.mul_div_cancel_left _ hp.pos,smul_eq_mul]
     ring
   · rw [Function.extend_apply' _ _ _ (by rintro ⟨k,rfl⟩;exact a0 ⟨k,rfl⟩)]
     simp
 exact ep a1 hs
private lemma ft (k:ℕ):
   ac (fun τ:ℍ=>Periodic.qParam 1 τ^k)∧
     qExpansion 1 (fun τ:ℍ=>Periodic.qParam 1 τ^k)=nL^k:=by
 have a0:MDiff (fun τ:ℍ=>Periodic.qParam 1 τ^k):=by
   have h:=(el (F:=fun q:ℂ=>q^k) (by fun_prop)).1.mdiff
   exact h
 have hs:∀τ:ℍ,HasSum (fun m=> (if m=k then (1:ℂ) else 0)•Periodic.qParam 1 τ^m)
     (Periodic.qParam 1 τ^k):=by
   intro τ
   convert hasSum_ite_eq k (Periodic.qParam 1 (τ:ℂ)^k) using 1
   ext m
   split_ifs with h<;>simp [h]
 obtain ⟨hN,hq⟩:=ep a0 hs
 refine ⟨hN, ?_⟩
 rw [hq]
 ext m
 simp [PowerSeries.coeff_X_pow]
private def ah (f:ℍ→ℂ) (F:PowerSeries ℤ):Prop:=
 ac f∧qExpansion 1 f=F.map (nP ℂ)
namespace ah
variable {f g:ℍ→ℂ} {F G:PowerSeries ℤ}
private lemma mul (hf:ah f F) (hg:ah g G):ah (f*g) (F*G):=
 ⟨hf.1.mul hg.1,by rw [hf.1.cW hg.1,hf.2,hg.2,map_mul]⟩
private lemma add (hf:ah f F) (hg:ah g G):ah (f+g) (F+G):=
 ⟨hf.1.add hg.1,by rw [hf.1.gL hg.1,hf.2,hg.2,map_add]⟩
private lemma sub (hf:ah f F) (hg:ah g G):ah (f-g) (F-G):=
 ⟨hf.1.sub hg.1,by rw [hf.1.l7 hg.1,hf.2,hg.2,map_sub]⟩
private lemma const (c:ℤ):ah (fun _=> (c:ℂ)) (n5 c):=
 ⟨ac.const _,by rw [ac.kl,PowerSeries.map_C];rfl⟩
private lemma one:ah 1 1:=⟨ac.one,by rw [qExpansion_one,map_one]⟩
private lemma zsmul (c:ℤ) (hf:ah f F):ah ((c:ℂ)•f) (n5 c*F):=
 ⟨hf.1.smul _,by rw [ac.cm _ hf.1,hf.2,map_mul,PowerSeries.map_C];rfl⟩
private lemma pow (hf:ah f F) (n:ℕ):ah (f^n) (F^n):=
 ⟨hf.1.pow n,by rw [hf.1.l6 n,hf.2,map_pow]⟩
private lemma sum {ι:Type*} [DecidableEq ι] (s:Finset ι) {f:ι →ℍ→ℂ} {F:ι → PowerSeries ℤ}
   (hf:∀i∈s,ah (f i) (F i)):ah (∑i∈s,f i) (∑i∈s,F i):=
 ⟨ac.sum s fun i hi=> (hf i hi).1,by
   rw [ac.gM s fun i hi=> (hf i hi).1,map_sum]
   exact n8 rfl fun i hi=> (hf i hi).2⟩
private lemma prod {ι:Type*} [DecidableEq ι] (s:Finset ι) {f:ι →ℍ→ℂ} {F:ι → PowerSeries ℤ}
   (hf:∀i∈s,ah (f i) (F i)):ah (∏i∈s,f i) (∏i∈s,F i):=
 ⟨ac.prod s fun i hi=> (hf i hi).1,by
   rw [ac.kI s fun i hi=> (hf i hi).1,map_prod]
   exact Finset.prod_congr rfl fun i hi=> (hf i hi).2⟩
private lemma congr_fun (hf:ah f F) (h:f=g):ah g F:=h▸hf
private lemma cj (hf:ah f F) (n:ℕ) [NeZero n]:
   ah (fun τ=>f (aH n τ)) (PowerSeries.expand n (NeZero.ne n) F):=by
 obtain ⟨hN,hq⟩:=hf.1.cj n
 exact ⟨hN,by rw [hq,hf.2,PowerSeries.map_expand]⟩
private lemma dI (hf:ah f F) (p:ℕ) [NeZero p] (hp:p.Prime):
   ah (OMA.bg p f) (nv fun m=> (p:ℤ)*F.coeff (p*m)):=by
 obtain ⟨hN,hq⟩:=hf.1.dI p hp
 refine ⟨hN, ?_⟩
 rw [hq,hf.2]
 ext m
 simp
private lemma km (k:ℕ):
   ah (fun τ:ℍ=>Periodic.qParam 1 τ^k) (nL^k):=
 ⟨(ft k).1,by rw [(ft k).2,map_pow,PowerSeries.map_X]⟩
private lemma unique (hf:ah f F) (hg:ah f G):F=G:=by
 apply cK
 rw [← hf.2,← hg.2]
end ah
end QCalculus
section EtaQSeries
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
private lemma eS:DifferentiableOn ℂ aM (nR 0 1):=by
 have a0:DifferentiableOn ℂ (fun q:ℂ↦∏' n:ℕ,(1- (q^1)^ (n+1))^4)
     (nR 0 1):=
   (nr 4).congr fun q _=>by simp
 have a1:DifferentiableOn ℂ (fun q:ℂ↦∏' n:ℕ,(1- (q^2)^ (n+1))^4)
     (nR 0 1):=
   (nr 4).comp
     (differentiable_pow 2).differentiableOn fun q hq=>by
       rw [mem_ball_zero_iff,norm_pow]
       exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) two_ne_zero
 exact a0.mul a1
private lemma cA (τ:ℍ):
   aa τ=cexp (π*I*τ)*aM (Periodic.qParam 1 τ):=by
 have a0: ‖Periodic.qParam 1 (τ:ℂ)‖ <1:=Periodic.norm_qParam_lt_one one_pos τ.im_pos
 have a1: ‖Periodic.qParam 1 (τ:ℂ)^2‖ <1:=by
   rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) a0 two_ne_zero
 have a2:=ModularForm.multipliable_one_sub_pow a0
 have a3:=ModularForm.multipliable_one_sub_pow a1
 have e1:∀n,nH n (τ:ℂ)=Periodic.qParam 1 (τ:ℂ)^ (n+1):=by
   intro n;rw [ModularForm.eta_q_eq_pow,aS]
 have e2:∀n,nH n (a7 τ:ℂ)=(Periodic.qParam 1 (τ:ℂ)^2)^ (n+1):=by
   intro n
   have h2:cexp (2*π*I* (2* (τ:ℂ)))=cexp (2*π*I*τ)^2:=by
     rw [← nM];congr 1;push_cast;ring
   rw [ModularForm.eta_q_eq_pow,aS,aB,h2]
 have hq:Periodic.qParam 24 (τ:ℂ)^4*Periodic.qParam 24 (a7 τ:ℂ)^4=
     cexp (π*I*τ):=by
   simp only [Periodic.qParam,aB,← nM,← Complex.exp_add]
   congr 1;push_cast;ring
 have hV:aM (Periodic.qParam 1 τ)=
     (∏' n:ℕ,(1-Periodic.qParam 1 (τ:ℂ)^ (n+1)))^4*
       (∏' n:ℕ,(1- (Periodic.qParam 1 (τ:ℂ)^2)^ (n+1)))^4:=by
   rw [aM]
   simp only [pow_one]
   rw [a2.tprod_pow 4,a3.tprod_pow 4]
 simp only [aa,nx,mul_pow,e1,e2]
 rw [hV]
 linear_combination (∏' n:ℕ,(1-Periodic.qParam 1 (τ:ℂ)^ (n+1)))^4*
   (∏' n:ℕ,(1- (Periodic.qParam 1 (τ:ℂ)^2)^ (n+1)))^4*hq
private lemma fc {q:ℂ} (hq:q∈nR (0:ℂ) 1):aM q≠0:=by
 by_cases a0:q=0
 · subst a0;simp [aM]
 · have a2:=Periodic.im_invQParam_pos_of_norm_lt_one one_pos
     (by simpa [dist_zero_right] using hq) a0
   let τ:ℍ:=⟨Periodic.invQParam 1 q,a2⟩
   have a1:Periodic.qParam 1 (τ:ℂ)=q:=Periodic.qParam_right_inv one_ne_zero a0
   have h:=cG τ
   rw [cA,a1] at h
   exact right_ne_zero_of_mul h
private noncomputable def b4 (τ:ℍ):ℂ:=aM (Periodic.qParam 1 τ)
private noncomputable def bq (τ:ℍ):ℂ:=(aM (Periodic.qParam 1 τ))⁻¹
private lemma eA (τ:ℍ):b4 τ≠0:=
 fc (mem_ball_zero_iff.mpr (Periodic.norm_qParam_lt_one one_pos τ.im_pos))
private lemma ji:bq*b4=1:=by
 ext τ
 simp only [Pi.mul_apply,Pi.one_apply,bq]
 exact inv_mul_cancel₀ (eA τ)
private noncomputable def bn:PowerSeries ℤ:=
 ((bG ct).unit⁻¹: (PowerSeries ℤ)ˣ)
private lemma fR:b5*bn=1:=
 (bG ct).unit.mul_inv
private lemma ir:bn.coeff 0=1:=by
 have h:=congrArg (oo 0) fR
 rw [n9,map_mul,
   ← n9,ct,one_mul,
   n9,map_one] at h
 rw [n9]
 exact h
private lemma dB:ah b4 b5:=by
 obtain ⟨hN,hc⟩:=el eS
 refine ⟨hN, ?_⟩
 ext m
 rw [o7,Int.coe_castRingHom]
 exact (hc m).trans (dh m).symm
private lemma jp:ah bq bn:=by
 have hd:DifferentiableOn ℂ (fun q=> (aM q)⁻¹) (nR 0 1):=
   eS.inv fun q hq=>fc hq
 have hN:ac bq:=(el hd).1
 refine ⟨hN, ?_⟩
 have h1:qExpansion 1 bq*qExpansion 1 b4=1:=by
   rw [← hN.cW dB.1,ji,qExpansion_one]
 calc qExpansion 1 bq
     =qExpansion 1 bq* (b5.map (nP ℂ)*
         bn.map (nP ℂ)):=by
       rw [← map_mul,fR,map_one,mul_one]
   _=bn.map (nP ℂ):=by
       rw [← mul_assoc,← dB.2,h1,one_mul]
private lemma fW:ac a5:=
 ⟨nW (f:=aq) ar,
   dw,e6⟩
private lemma ce:ah a5 a8:=
 ⟨fW,dn.symm⟩
private lemma jt:ac a9:=
 ⟨nW (f:=ax) ar,
   ex,e7.isBoundedAtImInfty⟩
private lemma fE:ah a9 aC:=
 ⟨jt,ee.symm⟩
private noncomputable def d8:ℍ→ℂ:=a5*bq
private lemma g8:ah d8 (a8*bn):=
 ce.mul jp
private lemma jD (τ:ℍ) (j:ℕ) (z:ℍ) (hz: (z:ℂ)=τ+j):b4 z=b4 τ:=by
 have hq:Periodic.qParam 1 (z:ℂ)=Periodic.qParam 1 (τ:ℂ):=by
   rw [hz,aS,aS,mul_add,Complex.exp_add,
     show 2*π*I* (j:ℂ)=(j:ℂ)* (2*π*I) by ring,Complex.exp_nat_mul_two_pi_mul_I,
     mul_one]
 simp only [b4,hq]
end EtaQSeries
section NuFamily
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
private lemma cc {k:ℤ} {g:GL (Fin 2) ℝ} (hg:g.det.val=1) {f:ℍ→ℂ} {c:ℂ}
   (h:f∣[k] g=c•f) (τ:ℍ):f (g•τ)=c*denom g τ^k*f τ:=by
 have h1:=congrFun h τ
 rw [aY (by rw [hg];exact one_pos),hg,Complex.ofReal_one,one_zpow,
   mul_one,nC,smul_eq_mul] at h1
 have hd:denom g τ^k≠0:=zpow_ne_zero _ (denom_ne_zero g τ)
 rw [zpow_neg] at h1
 field_simp at h1
 linear_combination h1
private lemma e8 {k:ℤ} {g:GL (Fin 2) ℝ} (hg:0<g.det.val) (f:ℍ→ℂ) (c:ℂ):
   (c•f)∣[k] g=c• (f∣[k] g):=by
 ext τ
 simp only [aY hg,nC,smul_eq_mul]
 ring
private lemma jj {M:Matrix (Fin 2) (Fin 2) ℤ} (hc: (2:ℤ)∣M 1 0):
   am (aA M)=am M:=by
 obtain ⟨c,hc⟩:=hc
 have h1:aA M 1 0/2=-M 0 1:=by rw [bp hc];simp;omega
 have h2:aA M 0 1=-c:=by rw [bp hc];simp
 have h3:M 1 0/2=c:=by rw [hc];omega
 unfold am
 rw [h1,h2,h3]
 simp only [show -c+-M 0 1=-(M 0 1+c) by ring,even_neg]
private lemma iU (M:Matrix (Fin 2) (Fin 2) ℤ) (h:ℕ):am M^ (2*h+1)=am M:=by
 rw [pow_succ,pow_mul,cQ,one_pow,one_mul]
private def Cn (p:ℕ):ℤ:=16^ (p-1)
private noncomputable def aj (p:ℕ) (M:Matrix (Fin 2) (Fin 2) ℤ) (τ:ℍ):ℂ:=
 ((Cn p:ℂ)* (p:ℂ)^2*am M)*aa τ^p*
   (a5∣[(2:ℤ)] ad M) τ/ (aa∣[(4:ℤ)] ad M) τ
private lemma bK {p:ℕ} (hp:p.Prime) {M:Matrix (Fin 2) (Fin 2) ℤ} (hM:M.det=p):
   0< (ad M).det.val:=by
 rw [bw (by rw [hM];exact_mod_cast hp.ne_zero),hM]
 exact_mod_cast hp.pos
private lemma di {p:ℕ} (hp:p.Prime) {M:Matrix (Fin 2) (Fin 2) ℤ}
   (hM:M.det=p) (τ:ℍ): (aa∣[(4:ℤ)] ad M) τ≠0:=by
 have a0:=bK hp hM
 rw [aY a0]
 refine mul_ne_zero (mul_ne_zero (cG _) (zpow_ne_zero _ ?_)) (zpow_ne_zero _
   (denom_ne_zero _ _))
 exact_mod_cast a0.ne'
private lemma f7 {σ:SL(2,ℤ)} (hσ:σ∈Gamma0 2) {M:Matrix (Fin 2) (Fin 2) ℤ}
   (hM:M.det≠0):
   a5∣[(2:ℤ)] ad ((σ:Matrix (Fin 2) (Fin 2) ℤ)*M)=a5∣[(2:ℤ)] ad M:=by
 have h1: (σ:Matrix (Fin 2) (Fin 2) ℤ).det≠0:=by rw [σ.2];exact one_ne_zero
 rw [dS h1 hM,← cH,nj]
 have h2:a5∣[(2:ℤ)] mapGL ℝ σ=a5:=eb σ hσ
 rw [h2]
private lemma iu {σ:SL(2,ℤ)} (hσ:σ∈Gamma0 2) {M:Matrix (Fin 2) (Fin 2) ℤ}
   (a0:0< (ad M).det.val) (hM:M.det≠0):
   aa∣[(4:ℤ)] ad ((σ:Matrix (Fin 2) (Fin 2) ℤ)*M)=
     am σ.1• (aa∣[(4:ℤ)] ad M):=by
 have h1: (σ:Matrix (Fin 2) (Fin 2) ℤ).det≠0:=by rw [σ.2];exact one_ne_zero
 rw [dS h1 hM,← cH,nj]
 have h2:aa∣[(4:ℤ)] mapGL ℝ σ=am σ.1•aa:=eg σ hσ
 rw [h2,e8 a0]
private lemma gi (σ:SL(2,ℤ)):Odd (σ:Matrix (Fin 2) (Fin 2) ℤ).det:=by
 rw [σ.2];exact odd_one
private lemma eM {p:ℕ} (hp:p.Prime) (a0:2<p):Odd (p:ℤ):=by
 have :=hp.odd_of_ne_two (by omega)
 exact_mod_cast this
private lemma cb {p:ℕ} (hp:p.Prime) (al:2<p):
   aV p (2*p-1) (aj p):=by
 obtain ⟨h,hh⟩:=hp.odd_of_ne_two (by omega)
 have hn: ((2*p-1:ℕ):ℤ)=4*h+1:=by rw [hh];omega
 have c0: (2*p-1:ℕ)=4*h+1:=by omega
 refine ⟨?_, ?_, ?_⟩
 · intro σ hσ M hM hc
   have a0:M.det≠0:=by rw [hM];exact_mod_cast hp.ne_zero
   have b3:=bK hp hM
   ext τ
   simp only [aj]
   rw [f7 hσ a0,iu hσ b3 a0,
     dD (bU hσ) hc (gi σ) (by rw [hM];exact eM hp al)]
   have ai:=di hp hM τ
   have hχ:am σ.1^2=1:=cQ _
   have c1:am σ.1≠0:=by intro h0;rw [h0] at hχ;norm_num at hχ
   rw [nC,smul_eq_mul]
   field_simp
 · intro σ hσ M hM hc τ
   have a0:M.det≠0:=by rw [hM];exact_mod_cast hp.ne_zero
   have b2: (σ:Matrix (Fin 2) (Fin 2) ℤ).det≠0:=by rw [σ.2];exact one_ne_zero
   have b1: (M* (σ:Matrix (Fin 2) (Fin 2) ℤ)).det=p:=by
     rw [Matrix.det_mul,hM,σ.2,mul_one]
   have a1:ad (M* (σ:Matrix (Fin 2) (Fin 2) ℤ))=ad M*mapGL ℝ σ:=by
     rw [dS a0 b2,← cH]
   have hE:=cd (k:=2) (ad M) (mapGL ℝ σ) (cl σ) a5 τ
   have hη:=cd (k:=4) (ad M) (mapGL ℝ σ) (cl σ) aa τ
   have a2:aa (mapGL ℝ σ•τ)=am σ.1*denom (mapGL ℝ σ) τ^ (4:ℤ)*aa τ:=
     cc (cl σ) (eg σ hσ) τ
   rw [← a1] at hE hη
   simp only [aj]
   rw [hE,hη,a2,dD hc (bU hσ) (by rw [hM];exact eM hp al)
     (gi σ)]
   have ai:=di hp b1 τ
   have hd:denom (mapGL ℝ σ) τ≠0:=denom_ne_zero _ τ
   rw [hn]
   have af:denom (mapGL ℝ σ) τ^ (4:ℤ)=denom (mapGL ℝ σ) τ^ (4:ℕ):=by
     norm_cast
   have a3:denom (mapGL ℝ σ) τ^ (2:ℤ)=denom (mapGL ℝ σ) τ^ (2:ℕ):=by
     norm_cast
   have hz:denom (mapGL ℝ σ) τ^ (2* (4* (h:ℤ)+1))=
       denom (mapGL ℝ σ) τ^ (8*h+2:ℕ):=by
     rw [← zpow_natCast];congr 1;push_cast;ring
   rw [af,a3,hz]
   have hχ:=iU σ.1 h
   subst hh
   rw [mul_pow,mul_pow,hχ]
   field_simp
   ring
 · intro M hM hc τ
   have a0:M.det≠0:=by rw [hM];exact_mod_cast hp.ne_zero
   have bz: (aA M).det=p:=by rw [cR hc,hM]
   have a1:ad M*W2=W2*ad (aA M):=gg a0 hc
   have hE:=cd (k:=2) (ad M) W2 aT a5 τ
   have hη:=cd (k:=4) (ad M) W2 aT aa τ
   rw [a1,nj,bV,SlashAction.neg_slash] at hE
   rw [a1,nj,cf] at hη
   have a2:aa (W2•τ)=1*denom W2 τ^ (4:ℤ)*aa τ:=
     cc aT (by rw [one_smul];exact cf) τ
   simp only [aj]
   rw [hE,hη,a2,jj hc,Pi.neg_apply]
   have ai:=di hp bz τ
   have hd:denom W2 τ≠0:=denom_ne_zero _ τ
   rw [hn,c0]
   have af:denom W2 τ^ (4:ℤ)=denom W2 τ^ (4:ℕ):=by
     norm_cast
   have a3:denom W2 τ^ (2:ℤ)=denom W2 τ^ (2:ℕ):=by
     norm_cast
   have hz:denom W2 τ^ (2* (4* (h:ℤ)+1))=denom W2 τ^ (8*h+2:ℕ):=by
     rw [← zpow_natCast];congr 1;push_cast;ring
   rw [af,a3,hz]
   subst hh
   rw [show (-1:ℂ)^ (4*h+1)=-1 by rw [pow_succ,pow_mul];norm_num]
   field_simp
   ring
private lemma jR {p:ℕ} (hp:p.Prime) {M:Matrix (Fin 2) (Fin 2) ℤ} (hM:M.det=p):
   MDiff (aj p M):=by
 have h1:MDiff (fun τ=> ((Cn p:ℂ)* (p:ℂ)^2*am M)*aa τ^p*
     (a5∣[(2:ℤ)] ad M) τ):=
   (mdifferentiable_const.mul (eD.pow p)).mul (dw.slash 2 (ad M))
 exact h1.div (eD.slash 4 (ad M)) (di hp hM)
private lemma iI (p:ℕ):am (a6 p none)=1:=by
 simp [am,a6]
private lemma iJ (p:ℕ) (j:ZMod p):am (a6 p (some j))=(-1)^j.val:=by
 rcases Nat.even_or_odd j.val with he | ho
 · simp [am,a6,he,he.neg_one_pow,Int.even_coe_nat]
 · have :¬Even (j.val:ℤ):=by
     rw [Int.even_coe_nat];exact Nat.not_even_iff_odd.mpr ho
   simp [am,a6,this,ho.neg_one_pow]
private lemma fm {p:ℕ} [NeZero p] (hp:p.Prime) (τ:ℍ):
   ad (a6 p none)•τ=aH p τ:=by
 ext
 rw [dz (by rw [ay];exact_mod_cast hp.pos),ck]
 simp [a6]
private lemma eh {p:ℕ} [NeZero p] (hp:p.Prime) (j:ZMod p) (τ:ℍ):
   ad (a6 p (some j))•τ=aR p j.val τ:=by
 ext
 rw [dz (by rw [ay];exact_mod_cast hp.pos),cM]
 simp [a6]
private lemma gf (z:ℂ) (n:ℕ):cexp (π*I*z)^n=cexp (π*I* ((n:ℂ)*z)):=by
 rw [← nM];congr 1;ring
private lemma ke {p:ℕ} [NeZero p] (hp:p.Prime):
   aj p (a6 p none)=(Cn p:ℂ)• (b4^p*fun τ=>d8 (aH p τ)):=by
 have a0: (a6 p none).det≠0:=by rw [ay];exact_mod_cast hp.ne_zero
 have af:0< (ad (a6 p none)).det.val:=bK hp (ay p none)
 have a3 (τ:ℍ):denom (ad (a6 p none)) τ=1:=by
   rw [bM a0];simp [a6]
 have a2: ((ad (a6 p none)).det.val:ℂ)=p:=by
   rw [bw a0,ay];push_cast;rfl
 ext τ
 simp only [aj,aY af,fm hp,a3,a2,
   iI,one_zpow,mul_one,nC,Pi.mul_apply,Pi.pow_apply,smul_eq_mul,
   d8,bq]
 rw [cA,cA,mul_pow,gf,ck]
 have b2: (p:ℂ)≠0:=by exact_mod_cast hp.ne_zero
 have a1:=eA (aH p τ)
 have b1:cexp (π*I* ((p:ℂ)*τ))≠0:=Complex.exp_ne_zero _
 simp only [b4] at a1⊢
 rw [ck] at a1
 have ai: ((2:ℤ)-1)=1:=by norm_num
 have al: ((4:ℤ)-1)=3:=by norm_num
 rw [ai,al,zpow_one,show ((p:ℂ)^ (3:ℤ))=(p:ℂ)^ (3:ℕ) by norm_cast]
 field_simp
private noncomputable def cr (p:ℕ) [NeZero p]:ℍ→ℂ:=
 (fun w:ℍ=>Periodic.qParam 1 (w:ℂ)^ (2* (p/2)* (p/2+1)))*
   (fun w:ℍ=>b4 (aH p w)^p)*d8
private lemma gh {p:ℕ} [NeZero p] (hp:p.Prime) (cF:2<p) (j:ZMod p) (τ:ℍ):
   aj p (a6 p (some j)) τ=((Cn p:ℂ)* (p:ℂ)^2)*cr p (aR p j.val τ):=by
 obtain ⟨h,hh⟩:=hp.odd_of_ne_two (by omega)
 have b2:p/2=h:=by omega
 have a3: (a6 p (some j)).det≠0:=by rw [ay];exact_mod_cast hp.ne_zero
 have af:0< (ad (a6 p (some j))).det.val:=bK hp (ay p (some j))
 have a2:denom (ad (a6 p (some j))) τ=p:=by
   rw [bM a3];simp [a6]
 have a1: ((ad (a6 p (some j))).det.val:ℂ)=p:=by
   rw [bw a3,ay];push_cast;rfl
 have cy: (p:ℂ)≠0:=by exact_mod_cast hp.ne_zero
 set w:=aR p j.val τ with hw
 have c0: (a5∣[(2:ℤ)] ad (a6 p (some j))) τ=a5 w/p:=by
   rw [aY af,eh hp,a2,a1,← hw]
   rw [show ((2:ℤ)-1)=1 by norm_num,zpow_one,
     show ((p:ℂ)^ (-(2:ℤ)))=((p:ℂ)^ (2:ℕ))⁻¹ by rw [zpow_neg];norm_cast]
   field_simp
 have bz: (aa∣[(4:ℤ)] ad (a6 p (some j))) τ=aa w/p:=by
   rw [aY af,eh hp,a2,a1,← hw]
   rw [show ((4:ℤ)-1)=3 by norm_num,show ((p:ℂ)^ (3:ℤ))=(p:ℂ)^ (3:ℕ) by norm_cast,
     show ((p:ℂ)^ (-(4:ℤ)))=((p:ℂ)^ (4:ℕ))⁻¹ by rw [zpow_neg];norm_cast]
   field_simp
 have c3: (τ:ℂ)=(p:ℂ)*w-j.val:=by
   have :=fY p j.val τ
   rw [ck,← hw] at this
   linear_combination-this
 have hV1:aM (Periodic.qParam 1 (τ:ℂ))=b4 (aH p w):=
   (jD τ j.val (aH p w) (by rw [hw,fY])).symm
 set a:=cexp (π*I*w) with ha
 set sg:ℂ:=(-1)^j.val with a0
 have ai:sg*sg=1:=by
   rw [a0,← mul_pow,show (-1:ℂ)*-1=1 by norm_num,one_pow]
 have al:cexp (π*I*τ)=a^p*sg:=by
   rw [c3,ha,a0]
   have e:π*I* ((p:ℂ)*w-j.val)=(p:ℂ)* (π*I*w)+ (j.val:ℂ)* (-(π*I)):=by
     ring
   rw [e,Complex.exp_add,nM,nM,Complex.exp_neg,
     Complex.exp_pi_mul_I]
   norm_num
 have b3:sg^p=sg:=by
   rw [hh,pow_succ,pow_mul,sq,ai,one_pow,one_mul]
 have hη:sg*aa τ^p=a^ (p*p)*b4 (aH p w)^p:=by
   rw [cA τ,al,hV1,mul_pow,mul_pow,b3,← pow_mul]
   linear_combination (a^ (p*p)*b4 (aH p w)^p)*ai
 have hq:Periodic.qParam 1 (w:ℂ)=a^2:=by
   rw [aS,ha,gf];congr 1;push_cast;ring
 have c1:a^ (p*p)=(a^2)^ (2*h* (h+1))*a:=by
   rw [← pow_mul,← pow_succ];congr 1;rw [hh];ring
 have b1:aa w=a*aM (Periodic.qParam 1 (w:ℂ)):=cA w
 have ch:aM (Periodic.qParam 1 (w:ℂ))≠0:=eA w
 have cx:a≠0:=Complex.exp_ne_zero _
 simp only [aj,c0,bz,iJ,cr,Pi.mul_apply,d8,bq,← a0]
 rw [show (Cn p:ℂ)* (p:ℂ)^2*sg*aa τ^p* (a5 w/p)/ (aa w/p)=
   (Cn p:ℂ)* (p:ℂ)^2* (sg*aa τ^p)* (a5 w/p)/ (aa w/p) by ring,
   hη,c1,b1,hq,b2]
 field_simp
end NuFamily
section NuIntegrality
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
private lemma IsBoundedAtImInfty.gs {f:ℍ→ℂ} (hf:IsBoundedAtImInfty f) (a:ℝ) (ha:0<a)
   (b:ℝ):IsBoundedAtImInfty (fun τ=>f (cq a ha b τ)):=by
 have ht:Tendsto (cq a ha b) atImInfty atImInfty:=by
   refine tendsto_comap_iff.mpr ?_
   have h1:Tendsto (fun τ:ℍ=>a*τ.im) atImInfty atTop:=
     Tendsto.const_mul_atTop ha tendsto_comap
   refine h1.congr fun τ=> ?_
   change a*τ.im=((a:ℂ)*τ+b).im
   simp
 exact hf.comp_tendsto ht
private def an (d:ℤ) (f:ℍ→ℂ):Prop:=
 ∃F:PowerSeries ℤ,ah f F∧∀m,d∣F.coeff m
namespace an
variable {d e:ℤ} {f g:ℍ→ℂ}
private lemma cO {F:PowerSeries ℤ} (hf:ah f F):an 1 f:=
 ⟨F,hf,fun _=>one_dvd _⟩
private lemma mul (hf:an d f) (hg:an e g):an (d*e) (f*g):=by
 obtain ⟨F,hF,a0⟩:=hf
 obtain ⟨G,hG,a1⟩:=hg
 refine ⟨F*G,hF.mul hG,fun m=> ?_⟩
 rw [nJ]
 exact Finset.dvd_sum fun x _=>mul_dvd_mul (a0 _) (a1 _)
private lemma add (hf:an d f) (hg:an d g):an d (f+g):=by
 obtain ⟨F,hF,a0⟩:=hf
 obtain ⟨G,hG,a1⟩:=hg
 exact ⟨F+G,hF.add hG,fun m=>by rw [map_add];exact dvd_add (a0 m) (a1 m)⟩
private lemma zsmul (c:ℤ) (hf:an d f):an (d*c) ((c:ℂ)•f):=by
 obtain ⟨F,hF,a0⟩:=hf
 refine ⟨n5 c*F,hF.zsmul c,fun m=> ?_⟩
 rw [ni,mul_comm d c]
 exact mul_dvd_mul_left c (a0 m)
private lemma eL (c:ℤ) (hf:an d f):an d ((c:ℂ)•f):=by
 obtain ⟨F,hF,a0⟩:=hf
 exact ⟨n5 c*F,hF.zsmul c,fun m=>by
   rw [ni];exact (a0 m).mul_left c⟩
private lemma of_dvd (a1:d∣e) (hf:an e f):an d f:=by
 obtain ⟨F,hF,a0⟩:=hf
 exact ⟨F,hF,fun m=>a1.trans (a0 m)⟩
private lemma zero:an d (0:ℍ→ℂ):=
 ⟨0,⟨ac.zero,by rw [qExpansion_zero,map_zero]⟩,fun m=>by simp⟩
private lemma sum {ι:Type*} [DecidableEq ι] (s:Finset ι) {f:ι →ℍ→ℂ}
   (hf:∀i∈s,an d (f i)):an d (∑i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using (zero:an d (0:ℍ→ℂ))
 | insert a s ha ih=>
   rw [Finset.sum_insert ha]
   exact (hf a (Finset.mem_insert_self a s)).add
     (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi))
private lemma congr (hf:an d f) (h:f=g):an d g:=h▸hf
private lemma m8 (hf:an d f):∃F,ah f F:=⟨hf.choose,hf.choose_spec.1⟩
end an
variable {p:ℕ}
private noncomputable def m2 (p:ℕ) [NeZero p]:PowerSeries ℤ:=
 nL^ (2* (p/2)* (p/2+1))*
   PowerSeries.expand p (NeZero.ne p) (b5^p)* (a8*bn)
private lemma g7 [NeZero p]:ah (cr p) (m2 p):=by
 have h1:=(dB.pow p).cj p
 have h2: (fun τ=> (b4^p) (aH p τ))=fun τ=>b4 (aH p τ)^p:=rfl
 rw [h2] at h1
 exact ((ah.km _).mul h1).mul g8
private noncomputable def bQ (p:ℕ) [NeZero p]:PowerSeries ℤ:=
 n5 (Cn p)*
   (b5^p*PowerSeries.expand p (NeZero.ne p) (a8*bn))
private lemma ev [NeZero p] (hp:p.Prime):ah (aj p (a6 p none)) (bQ p):=by
 rw [ke hp]
 exact ((dB.pow p).mul (g8.cj p)).zsmul (Cn p)
private lemma iW [NeZero p] (hp:p.Prime) (a0:2<p) (j:ZMod p):
   aj p (a6 p (some j))=
     fun τ=> ((Cn p:ℂ)* (p:ℂ)^2)*cr p (aR p j.val τ):=by
 ext τ;exact gh hp a0 j τ
private lemma gu [NeZero p] (hp:p.Prime) (a0:2<p) (m:Option (ZMod p)):
   IsBoundedAtImInfty (aj p (a6 p m)):=by
 cases m with
 | none=>exact (ev hp).1.bdd
 | some j=>
   rw [iW hp a0]
   exact (Filter.const_boundedAtFilter _ _).mul
     (IsBoundedAtImInfty.gs g7.1.bdd _ _ _)
private lemma fX (hp:p.Prime) (m:Option (ZMod p)):MDiff (aj p (a6 p m)):=
 jR hp (ay p m)
private noncomputable def da (p:ℕ) (j:ZMod p):ℍ→ℂ:=aj p (a6 p (some j))
private noncomputable def aF (p:ℕ) [NeZero p] (r:ℕ) (τ:ℍ):ℂ:=
 ∑t∈Finset.powersetCard r (Finset.univ:Finset (ZMod p)),∏j∈t,da p j τ
private noncomputable def db (p:ℕ) [NeZero p] (b:ℕ) (τ:ℍ):ℂ:=
 ∑j:ZMod p,da p j τ^b
private lemma f8 (p:ℕ) [NeZero p] (F:ℕ→ℂ):
   ∑j:ZMod p,F j.val=∑j∈n3 p,F j:=by
 refine Finset.sum_nbij (fun j=>j.val) (fun j _=>Finset.mem_range.mpr (ZMod.val_lt j))
   (fun a _ b _ h=>ZMod.val_injective p h) ?_ (fun _ _=>rfl)
 intro k hk
 refine ⟨(k:ZMod p),Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
 exact ZMod.val_cast_of_lt (Finset.mem_range.mp hk)
private lemma lI [NeZero p] (hp:p.Prime) (a0:2<p) (b:ℕ):
   db p b=(((Cn p* (p:ℤ)^2)^b:ℤ):ℂ)•bg p (cr p^b):=by
 ext τ
 simp only [db,da,gh hp a0,nC,smul_eq_mul,bg,Pi.pow_apply]
 rw [np,← f8 p (fun j=> (((Cn p* (p:ℤ)^2)^b:ℤ):ℂ)*
   cr p (aR p j τ)^b)]
 refine n8 rfl fun j _=> ?_
 push_cast
 ring
private lemma gJ [NeZero p] (hp:p.Prime) (a0:2<p) (b:ℕ):
   an ((p:ℤ)^ (2*b+1)) (db p b):=by
 rw [lI hp a0]
 have h:=(g7 (p:=p)).pow b
 have h2:=h.dI p hp
 refine ⟨_,h2.zsmul _,fun m=> ?_⟩
 rw [ni,nB,mul_pow,← pow_mul,pow_succ]
 exact mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_right _ _)
private lemma gt [NeZero p]:aF p 0=1:=by
 ext τ;simp [aF]
private lemma jn [NeZero p] {r:ℕ} (hr:p<r):aF p r=0:=by
 ext τ
 simp only [aF,Pi.zero_apply]
 rw [Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ,ZMod.card];exact hr),
   Finset.sum_empty]
private lemma jN [NeZero p] (r:ℕ) (τ:ℍ):
   (r:ℂ)*aF p r τ=(-1)^ (r+1)*∑a∈nU r with a.1<r,
     (-1)^a.1*aF p a.1 τ*db p a.2 τ:=by
 have h:=congrArg (MvPolynomial.aeval (R:=ℂ) (fun j:ZMod p=>da p j τ))
   (MvPolynomial.mul_esymm_eq_sum (ZMod p) ℂ r)
 simp only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,
   MvPolynomial.aeval_esymm_eq_multiset_esymm,Finset.esymm_map_val,MvPolynomial.psum,
   MvPolynomial.aeval_X] at h
 exact h
private lemma eF [NeZero p] (hp:p.Prime) (a1:2<p) (r:ℕ) (hr:1≤r):
   an ((p:ℤ)^ (2*r+1)) (((r.factorial:ℤ):ℂ)•aF p r):=by
 induction r using oi with
 | h r ih=>
   obtain ⟨r',rfl⟩:∃r',r=r'+1:=⟨r-1,by omega⟩
   have a3: ((((r'+1).factorial:ℤ):ℂ)•aF p (r'+1))=
       ∑a∈nU (r'+1) with a.1<r'+1,
         ((((-1)^ (r'+1+1)* (-1)^a.1* (r'.descFactorial (r'-a.1):ℤ)):ℤ):ℂ)•
           ((((a.1.factorial:ℤ):ℂ)•aF p a.1)*db p a.2):=by
     ext τ
     simp only [nC,smul_eq_mul,Finset.sum_apply,Pi.mul_apply]
     rw [nY,oa,Int.cast_mul,mul_assoc]
     have hN:=jN (p:=p) (r'+1) τ
     push_cast at hN⊢
     rw [mul_left_comm,hN,np,np]
     refine n8 rfl fun a ha=> ?_
     have a0:a.1<r'+1:=(Finset.mem_filter.mp ha).2
     have a2: (r'.factorial:ℂ)=(a.1.factorial:ℂ)* (r'.descFactorial (r'-a.1):ℂ):=by
       have :=Nat.factorial_mul_descFactorial (n:=r') (k:=r'-a.1) (by omega)
       rw [show r'- (r'-a.1)=a.1 by omega] at this
       exact_mod_cast this.symm
     rw [a2]
     ring
   rw [a3]
   refine an.sum _ fun a ha=> ?_
   have a0:a.1<r'+1:=(Finset.mem_filter.mp ha).2
   have hsum:a.1+a.2=r'+1:=Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
   refine an.eL _ ?_
   rcases Nat.eq_zero_or_pos a.1 with h0 | af
   · have hP:=gJ hp a1 a.2
     have hb:a.2=r'+1:=by omega
     rw [hb] at hP
     have h1:an 1 (((a.1.factorial:ℤ):ℂ)•aF p a.1):=by
       rw [h0,gt]
       exact an.cO (ah.one.zsmul _)
     have :=h1.mul hP
     rw [hb];rwa [one_mul] at this
   · have hE:=ih a.1 a0 af
     have hP:=gJ hp a1 a.2
     refine (hE.mul hP).of_dvd ?_
     rw [← pow_add]
     exact pow_dvd_pow _ (by omega)
private lemma fT [NeZero p] (hp:p.Prime) (a3:2<p) (r:ℕ) (hr:1≤r):
   an ((p:ℤ)^2) ((((p-1).factorial:ℤ):ℂ)•aF p r):=by
 rcases lt_trichotomy r p with a0 | a0 | a0
 · have hE:=eF hp a3 r hr
   have af: ((p-1).factorial:ℤ)=(r.factorial:ℤ)* ((p-1).descFactorial (p-1-r):ℤ):=by
     have :=Nat.factorial_mul_descFactorial (n:=p-1) (k:=p-1-r) (by omega)
     rw [show p-1- (p-1-r)=r by omega] at this
     exact_mod_cast this.symm
   have h2: (((p-1).factorial:ℤ):ℂ)•aF p r=
       ((((p-1).descFactorial (p-1-r):ℤ)):ℂ)• ((((r.factorial:ℤ)):ℂ)•aF p r):=by
     rw [af,smul_smul];push_cast;ring_nf
   rw [h2]
   exact (hE.eL _).of_dvd (pow_dvd_pow _ (by omega))
 · obtain ⟨F,hF,a1⟩:=eF hp a3 r hr
   have b1 (m:ℕ): (p:ℤ)∣F.coeff m:=(dvd_pow_self _ (by omega)).trans (a1 m)
   let G:PowerSeries ℤ:=nv fun m=>F.coeff m/p
   have ai:F=n5 (p:ℤ)*G:=by
     ext m
     simp only [G,ni,nB]
     exact (Int.mul_ediv_cancel' (b1 m)).symm
   have a2: (p:ℂ)≠0:=by exact_mod_cast hp.ne_zero
   have al: ((r.factorial:ℤ):ℂ)=(p:ℂ)* (((p-1).factorial:ℤ):ℂ):=by
     rw [a0,← Nat.mul_factorial_pred hp.ne_zero];push_cast;ring
   have h2: (((p-1).factorial:ℤ):ℂ)•aF p r=
       (p:ℂ)⁻¹• ((((r.factorial:ℤ)):ℂ)•aF p r):=by
     rw [al,smul_smul,← mul_assoc,inv_mul_cancel₀ a2,one_mul]
   have hN:ac ((((p-1).factorial:ℤ):ℂ)•aF p r):=by
     rw [h2];exact hF.1.smul _
   refine ⟨G,⟨hN, ?_⟩,fun m=> ?_⟩
   · rw [h2,ac.cm _ hF.1,hF.2,ai,map_mul,PowerSeries.map_C,← mul_assoc,
       ← map_mul]
     simp [a2]
   · simp only [G,nB]
     have h3: (p:ℤ)^ (2*r+1)=(p:ℤ)* (p:ℤ)^ (2*r):=by ring
     obtain ⟨y,hy⟩:=a1 m
     rw [hy,h3,mul_assoc,Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)]
     exact (pow_dvd_pow _ (by omega)).mul_right _
 · rw [jn a0,smul_zero];exact an.zero
private lemma iv {R:Type*} [CommRing R] (a:R) (s:Multiset R) (k:ℕ):
   (a::ₘ s).esymm (k+1)=s.esymm (k+1)+a*s.esymm k:=by
 simp only [Multiset.esymm,Multiset.powersetCard_cons,Multiset.map_add,Multiset.sum_add,
   Multiset.map_map,Function.comp_def,Multiset.prod_cons,Multiset.sum_map_mul_left]
private lemma fQ [NeZero p] (k:ℕ) (τ:ℍ):
   ag p (aj p) (k+1) τ=aF p (k+1) τ+aj p (a6 p none) τ*aF p k τ:=by
 have hu: (Finset.univ:Finset (Option (ZMod p))).val=
     none::ₘ (Finset.univ:Finset (ZMod p)).val.map some:=by
   rw [univ_option];rfl
 simp only [ag,aF,da,← Finset.esymm_map_val,hu,Multiset.map_cons,Multiset.map_map,
   Function.comp_def]
 exact iv _ _ k
end NuIntegrality
section NuStructure
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
variable {p:ℕ}
private lemma is {R:Type*} [CommRing R] (p:ℕ) (hp:p≠0) (A G:PowerSeries R)
   {m:ℕ} (hm:m<p):
   (A*PowerSeries.expand p hp G).coeff m=(A*n5 (G.coeff 0)).coeff m:=by
 rw [nJ,nJ]
 refine n8 rfl fun x hx=> ?_
 have a1:=Finset.HasAntidiagonal.mem_antidiagonal.mp hx
 congr 1
 rcases Nat.eq_zero_or_pos x.2 with h0 | a0
 · rw [h0,PowerSeries.coeff_C,if_pos rfl,PowerSeries.coeff_expand,if_pos (dvd_zero p),
     Nat.zero_div]
 · rw [PowerSeries.coeff_C,if_neg a0.ne',PowerSeries.coeff_expand_of_not_dvd p hp G]
   intro hd
   have :=o5 a0 hd
   omega
private lemma triangular_zero {R:Type*} [CommRing R] (W:PowerSeries R) (hW:W.coeff 0=1)
   (n:ℕ) (a:ℕ→ R)
   (h:∀m<n,
     (∑j∈n3 n,n5 (a j)* (nL*W)^j).coeff m=0):
   ∀m<n,a m=0:=by
 intro m
 induction m using oi with
 | h m ih=>
   intro hm
   have h1:=h m hm
   rw [map_sum,Finset.sum_eq_single m] at h1
   · rw [ni,mul_pow,PowerSeries.coeff_X_pow_mul',if_pos le_rfl,
       Nat.sub_self,n9,map_pow,
       ← n9,hW,one_pow,mul_one] at h1
     exact h1
   · intro j _ a0
     rcases lt_or_gt_of_ne a0 with a1 | a3
     · rw [ih j a1 (by omega),map_zero,zero_mul,map_zero]
     · rw [ni,mul_pow,PowerSeries.coeff_X_pow_mul',if_neg (by omega),
         mul_zero]
   · intro a2
     exact absurd (Finset.mem_range.mpr hm) a2
private lemma ff [NeZero p] (hp:p.Prime) (a2:2<p):
   ∃F:PowerSeries ℤ,ah (ag p (aj p) 1) (bQ p+F)∧
     ∀m,(p:ℤ)^3∣F.coeff m:=by
 obtain ⟨F,hF,a1⟩:=eF hp a2 1 le_rfl
 have a0:ag p (aj p) 1=aj p (a6 p none)+
     (((o6 1:ℤ)):ℂ)•aF p 1:=by
   ext τ
   rw [fQ 0 τ,gt]
   simp only [Pi.add_apply,nC,Pi.one_apply,smul_eq_mul,Nat.factorial_one,
     nV,Int.cast_one,one_mul,mul_one]
   ring
 exact ⟨F,((ev hp).add hF).congr_fun a0.symm,a1⟩
private lemma jm [NeZero p] (hp:p.Prime) (a0:2<p) (k:ℕ) (hk:2≤k):
   an ((p:ℤ)^2) ((((p-1).factorial:ℤ):ℂ)•ag p (aj p) k):=by
 obtain ⟨k',rfl⟩:∃k',k=k'+1:=⟨k-1,by omega⟩
 have a1: (((p-1).factorial:ℤ):ℂ)•ag p (aj p) (k'+1)=
     (((p-1).factorial:ℤ):ℂ)•aF p (k'+1)+
       aj p (a6 p none)* ((((p-1).factorial:ℤ):ℂ)•aF p k'):=by
   ext τ
   simp only [Pi.add_apply,Pi.mul_apply,nC,smul_eq_mul,fQ]
   ring
 rw [a1]
 refine (fT hp a0 _ (by omega)).add ?_
 have :=(an.cO (ev hp)).mul (fT hp a0 k' (by omega))
 rwa [one_mul] at this
private lemma fB [NeZero p] (hp:p.Prime) (a0:2<p) (k:ℕ) (hk:2≤k):
   ∃c:ℕ→ℤ,∀τ:ℍ,(((p-1).factorial:ℤ):ℂ)*ag p (aj p) k τ=
     ∑j∈n3 (k* (2*p-1)/4+1),
       ((((p:ℤ)^2:ℤ):ℂ)* (c j:ℂ))*a9 τ^j*
         a5 τ^ (k* (2*p-1)-4*j):=by
 let f:ModularForm ao (2* ((k* (2*p-1):ℕ):ℤ)):=
   (((p-1).factorial:ℤ):ℂ)•dV (cb hp a0) hp a0
     (fX hp) (gu hp a0) k
 have hf: (f:ℍ→ℂ)=(((p-1).factorial:ℤ):ℂ)•ag p (aj p) k:=rfl
 obtain ⟨F,hF,a1⟩:=jm hp a0 k hk
 have hW: (f:ℍ→ℂ)∣[2* ((k* (2*p-1):ℕ):ℤ)] W2=
     ((-1:ℂ)^ (k* (2*p-1)))• (f:ℍ→ℂ):=by
   rw [hf,e8 (by rw [aT];exact one_pos),
     (cb hp a0).dt hp a0,smul_comm]
 obtain ⟨c,hc⟩:=cv (k* (2*p-1)) ((p:ℤ)^2) f hW (fun m=>by
   obtain ⟨a,ha⟩:=a1 m
   refine ⟨a, ?_⟩
   rw [hf,hF.2,o7,ha]
   simp)
 refine ⟨c,fun τ=> ?_⟩
 rw [← hc τ]
 rfl
private lemma ij [NeZero p] (hp:p.Prime) (a0:2<p) {h:ℕ}
   (hh:p=2*h+1):
   ∃c:ℕ→ℤ,∀τ:ℍ,ag p (aj p) 1 τ=
     ∑j∈n3 (h+1),(c j:ℂ)*a9 τ^j*a5 τ^ (2*p-1-4*j):=by
 obtain ⟨F,hF,-⟩:=ff hp a0
 let f:ModularForm ao (2* ((1* (2*p-1):ℕ):ℤ)):=
   dV (cb hp a0) hp a0 (fX hp) (gu hp a0) 1
 have hf: (f:ℍ→ℂ)=ag p (aj p) 1:=rfl
 have hW: (f:ℍ→ℂ)∣[2* ((1* (2*p-1):ℕ):ℤ)] W2=
     ((-1:ℂ)^ (1* (2*p-1)))• (f:ℍ→ℂ):=
   (cb hp a0).dt hp a0 1
 obtain ⟨c,hc⟩:=cv (1* (2*p-1)) 1 f hW (fun m=>by
   refine ⟨(bQ p+F).coeff m, ?_⟩
   rw [hf,hF.2,o7]
   simp)
 refine ⟨c,fun τ=> ?_⟩
 have h4:1* (2*p-1)/4=h:=by omega
 rw [← hf,hc τ,h4]
 refine n8 rfl fun j _=> ?_
 simp only [Int.cast_one,one_mul]
private theorem fj [NeZero p] (hp:p.Prime) (a0:2<p) {h:ℕ}
   (hh:p=2*h+1):
   ∃c:ℕ→ℤ,(∀τ:ℍ,ag p (aj p) 1 τ=
     ∑j∈n3 (h+1),(c j:ℂ)*a9 τ^j*a5 τ^ (2*p-1-4*j))∧
     ∀j≤h,(c j:R2 p)=aw p h j*256^j:=by
 obtain ⟨F,hF,c1⟩:=ff hp a0
 obtain ⟨c,hc⟩:=ij hp a0 hh
 refine ⟨c,hc, ?_⟩
 set N:=2*p-1 with hN
 let G:PowerSeries ℤ:=∑j∈n3 (h+1),
   n5 (c j)* (aC^j*a8^ (N-4*j))
 have hG:ah (ag p (aj p) 1) G:=by
   have h1:ah (∑j∈n3 (h+1),
       ((c j:ℂ)• (a9^j*a5^ (N-4*j)))) G:=
     ah.sum _ fun j _=> ((fE.pow j).mul (ce.pow _)).zsmul (c j)
   refine h1.congr_fun ?_
   ext τ
   rw [hc τ,Finset.sum_apply]
   refine n8 rfl fun j _=> ?_
   simp only [nC,Pi.mul_apply,Pi.pow_apply,smul_eq_mul]
   ring
 have c0:bQ p+F=G:=hF.unique hG
 let Q:PowerSeries ℤ:=∑j∈n3 (h+1),n5 (c j)*aQ^j
 have c3:G=a8^N*Q:=by
   simp only [G,Q,np]
   refine n8 rfl fun j hj=> ?_
   have cy:4*j≤N:=by simp only [nQ] at hj;omega
   rw [← dj,mul_pow,← pow_mul]
   have ai:a8^N=a8^ (4*j)*a8^ (N-4*j):=by
     rw [← pow_add,Nat.add_sub_cancel' cy]
   rw [ai]
   ring
 have al:a8^N*b7^N=1:=by
   rw [← mul_pow,dl,one_pow]
 have hQ:Q=(bQ p+F)*b7^N:=by
   rw [c0,c3]
   linear_combination Q*al.symm
 have b3:∀m<p,(bQ p*b7^N).coeff m=
     (n5 (Cn p)*aE^p*a8).coeff m:=by
   intro m hm
   have h1:bQ p*b7^N=
       (n5 (Cn p)*b5^p*b7^N)*
         PowerSeries.expand p (NeZero.ne p) (a8*bn):=by
     simp only [bQ];ring
   have h0: (a8*bn).coeff 0=1:=by
     rw [n9,map_mul,
       ← n9,
       ← n9,aO,
       ir,one_mul]
   rw [h1,is p (NeZero.ne p) _ _ hm,h0,map_one,mul_one]
   congr 1
   have ch:2*p=N+1:=by omega
   have bz:a8*b7=1:=dl
   simp only [aE]
   rw [mul_pow,← pow_mul,ch,pow_succ]
   linear_combination (n5 (Cn p)*b5^p*b7^N)*
     bz.symm
 let φ:ℤ→+*R2 p:=nP (R2 p)
 have af:∀m,(p:ℤ)^2∣ (F*b7^N).coeff m:=by
   intro m
   rw [nJ]
   exact Finset.dvd_sum fun x _=>
     ((pow_dvd_pow (p:ℤ) (by norm_num :2≤3)).trans (c1 x.1)).mul_right _
 have b1:∀m<p,φ (Q.coeff m)=φ ((n5 (Cn p)*aE^p*
     a8).coeff m):=by
   intro m hm
   rw [hQ,add_mul,map_add,b3 m hm,map_add]
   have hz:φ ((F*b7^N).coeff m)=0:=by
     have :=af m
     simp only [φ,eq_intCast]
     rw [nc]
     exact_mod_cast this
   rw [hz,add_zero]
 have a1:=i9 hp a0 hh
 simp only at a1
 let W:PowerSeries (R2 p):=(aE.map φ)^2
 have cx:W.coeff 0=1:=by
   simp only [W,n9,map_pow]
   rw [← n9,o7,
     dp,map_one,one_pow]
 have a3:aQ.map φ=nL*W:=by
   simp only [aQ,W,map_mul,map_pow,PowerSeries.map_X]
 let a:ℕ→ R2 p:=fun j=>φ (c j)-aw p h j*256^j
 have b2:∀m<h+1,
     (∑j∈n3 (h+1),n5 (a j)* (nL*W)^j).coeff m=0:=by
   intro m hm
   have a2:m<p:=by omega
   have e1: (Q.map φ).coeff m=(n5 ((16:R2 p)^ (p-1))*
       (aE.map φ)^p*a8.map φ).coeff m:=by
     rw [o7,b1 m a2,← o7]
     congr 1
     simp only [map_mul,map_pow,Cn,φ,map_ofNat]
   rw [a1 m a2] at e1
   have e2:Q.map φ=∑j∈n3 (h+1),
       n5 (φ (c j))* (nL*W)^j:=by
     simp only [Q,map_sum,map_mul,map_pow,PowerSeries.map_C,a3]
   rw [e2] at e1
   have e3: (∑j∈n3 (h+1),n5 (a j)* (nL*W)^j)=
       (∑j∈n3 (h+1),n5 (φ (c j))* (nL*W)^j)-
       ∑j∈n3 (h+1),n5 (aw p h j)*
         (n5 (256:R2 p)*aQ.map φ)^j:=by
     rw [← Finset.sum_sub_distrib]
     refine n8 rfl fun j _=> ?_
     simp only [a,a3,map_sub,map_mul,map_pow,mul_pow]
     ring
   rw [e3,map_sub,e1,sub_self]
 intro j hj
 have :=triangular_zero W cx (h+1) a b2 j (by omega)
 simp only [a,φ,eq_intCast] at this
 exact sub_eq_zero.mp this
end NuStructure
section HeckeE2
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
variable {p:ℕ}
private noncomputable def bS (p:ℕ) [NeZero p] (Φ:Matrix (Fin 2) (Fin 2) ℤ→ℍ→ℂ) (b:ℕ)
   (τ:ℍ):ℂ:=
 ∑m:Option (ZMod p),Φ (a6 p m) τ^b
private lemma dE [NeZero p] (Φ:Matrix (Fin 2) (Fin 2) ℤ→ℍ→ℂ):ag p Φ 0=1:=by
 ext τ;simp [ag]
private lemma g4 [NeZero p] (Φ:Matrix (Fin 2) (Fin 2) ℤ→ℍ→ℂ) (r:ℕ) (τ:ℍ):
   (r:ℂ)*ag p Φ r τ=(-1)^ (r+1)*
     ∑a∈nU r with a.1<r,
       (-1)^a.1*ag p Φ a.1 τ*bS p Φ a.2 τ:=by
 have h:=congrArg (MvPolynomial.aeval (R:=ℂ) (fun m:Option (ZMod p)=>Φ (a6 p m) τ))
   (MvPolynomial.mul_esymm_eq_sum (Option (ZMod p)) ℂ r)
 simp only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,
   MvPolynomial.aeval_esymm_eq_multiset_esymm,Finset.esymm_map_val,MvPolynomial.psum,
   MvPolynomial.aeval_X] at h
 exact h
private lemma fK [NeZero p] (Φ:Matrix (Fin 2) (Fin 2) ℤ→ℍ→ℂ)
   (hP:∀b,1≤b → an 1 (bS p Φ b)) (r:ℕ):
   an 1 (((r.factorial:ℤ):ℂ)•ag p Φ r):=by
 induction r using oi with
 | h r ih=>
   rcases Nat.eq_zero_or_pos r with h0 | hr
   · subst h0
     rw [dE]
     exact an.cO (ah.one.zsmul _)
   obtain ⟨r',rfl⟩:∃r',r=r'+1:=⟨r-1,by omega⟩
   have a2: ((((r'+1).factorial:ℤ):ℂ)•ag p Φ (r'+1))=
       ∑a∈nU (r'+1) with a.1<r'+1,
         ((((-1)^ (r'+1+1)* (-1)^a.1* (r'.descFactorial (r'-a.1):ℤ)):ℤ):ℂ)•
           ((((a.1.factorial:ℤ):ℂ)•ag p Φ a.1)*bS p Φ a.2):=by
     ext τ
     simp only [nC,smul_eq_mul,Finset.sum_apply,Pi.mul_apply]
     rw [nY,oa,Int.cast_mul,mul_assoc]
     have hN:=g4 (p:=p) Φ (r'+1) τ
     push_cast at hN⊢
     rw [mul_left_comm,hN,np,np]
     refine n8 rfl fun a ha=> ?_
     have a0:a.1<r'+1:=(Finset.mem_filter.mp ha).2
     have a1: (r'.factorial:ℂ)=
         (a.1.factorial:ℂ)* (r'.descFactorial (r'-a.1):ℂ):=by
       have :=Nat.factorial_mul_descFactorial (n:=r') (k:=r'-a.1) (by omega)
       rw [show r'- (r'-a.1)=a.1 by omega] at this
       exact_mod_cast this.symm
     rw [a1]
     ring
   rw [a2]
   refine an.sum _ fun a ha=> ?_
   have a0:a.1<r'+1:=(Finset.mem_filter.mp ha).2
   have hsum:a.1+a.2=r'+1:=
     Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
   refine an.eL _ ?_
   have :=(ih a.1 a0).mul (hP a.2 (by omega))
   rwa [one_mul] at this
private noncomputable def av (p:ℕ) (M:Matrix (Fin 2) (Fin 2) ℤ) (τ:ℍ):ℂ:=
 (p:ℂ)* (a5∣[(2:ℤ)] ad M) τ
private lemma fg (hp:p.Prime):aV p 1 (av p):=by
 have a2: (2:ℤ)* ((1:ℕ):ℤ)=2:=by norm_num
 refine ⟨?_, ?_, ?_⟩
 · intro σ hσ M hM _
   have a0:M.det≠0:=by rw [hM];exact_mod_cast hp.ne_zero
   ext τ
   simp only [av]
   rw [f7 hσ a0]
 · intro σ _ M hM _ τ
   have a0:M.det≠0:=by rw [hM];exact_mod_cast hp.ne_zero
   have a3: (σ:Matrix (Fin 2) (Fin 2) ℤ).det≠0:=by rw [σ.2];exact one_ne_zero
   have a1:ad (M* (σ:Matrix (Fin 2) (Fin 2) ℤ))=ad M*mapGL ℝ σ:=by
     rw [dS a0 a3,← cH]
   have hE:=cd (k:=2) (ad M) (mapGL ℝ σ) (cl σ) a5 τ
   rw [← a1] at hE
   simp only [av]
   rw [hE,a2]
   ring
 · intro M hM hc τ
   have a0:M.det≠0:=by rw [hM];exact_mod_cast hp.ne_zero
   have a1:ad M*W2=W2*ad (aA M):=gg a0 hc
   have hE:=cd (k:=2) (ad M) W2 aT a5 τ
   rw [a1,nj,bV,SlashAction.neg_slash] at hE
   simp only [av]
   rw [hE,Pi.neg_apply,a2]
   ring
private lemma kb (m:Option (ZMod p)):MDiff (av p (a6 p m)):=
 mdifferentiable_const.mul (dw.slash 2 (ad (a6 p m)))
private lemma gr [NeZero p] (hp:p.Prime) (τ:ℍ):
   av p (a6 p none) τ=(p:ℂ)^2*a5 (aH p τ):=by
 have a0: (a6 p none).det≠0:=by rw [ay];exact_mod_cast hp.ne_zero
 have a3:0< (ad (a6 p none)).det.val:=bK hp (ay p none)
 have a2:denom (ad (a6 p none)) τ=1:=by
   rw [bM a0];simp [a6]
 have a1: ((ad (a6 p none)).det.val:ℂ)=p:=by
   rw [bw a0,ay];push_cast;rfl
 simp only [av]
 rw [aY a3,fm hp,a2,a1,
   show ((2:ℤ)-1)=1 by norm_num,zpow_one,one_zpow]
 ring
private lemma dF [NeZero p] (hp:p.Prime) (j:ZMod p) (τ:ℍ):
   av p (a6 p (some j)) τ=a5 (aR p j.val τ):=by
 have a0: (a6 p (some j)).det≠0:=by rw [ay];exact_mod_cast hp.ne_zero
 have a3:0< (ad (a6 p (some j))).det.val:=bK hp (ay p (some j))
 have a2:denom (ad (a6 p (some j))) τ=p:=by
   rw [bM a0];simp [a6]
 have a1: ((ad (a6 p (some j))).det.val:ℂ)=p:=by
   rw [bw a0,ay];push_cast;rfl
 have af: (p:ℂ)≠0:=by exact_mod_cast hp.ne_zero
 simp only [av]
 rw [aY a3,eh hp,a2,a1,
   show ((2:ℤ)-1)=1 by norm_num,zpow_one,
   show ((p:ℂ)^ (-(2:ℤ)))=((p:ℂ)^ (2:ℕ))⁻¹ by rw [zpow_neg];norm_cast]
 field_simp
private lemma kT [NeZero p] (hp:p.Prime) (m:Option (ZMod p)):
   IsBoundedAtImInfty (av p (a6 p m)):=by
 cases m with
 | none=>
   have h:=((ce.cj p).zsmul ((p:ℤ)^2)).1.bdd
   convert h using 1
   ext τ
   simp only [nC,smul_eq_mul,gr hp]
   push_cast;ring
 | some j=>
   have h:=IsBoundedAtImInfty.gs e6 (1/p) (by
     have : (0:ℝ)<p:=by exact_mod_cast hp.pos
     positivity) (j.val/p)
   convert h using 1
   ext τ
   rw [dF hp]
   rfl
private noncomputable def cs (p:ℕ) [NeZero p] (b:ℕ):PowerSeries ℤ:=
 n5 (((p:ℤ)^2)^b)*PowerSeries.expand p (NeZero.ne p) (a8^b)+
   nv fun m=> (p:ℤ)* (a8^b).coeff (p*m)
private lemma dr [NeZero p] (hp:p.Prime) (b:ℕ):
   ah (bS p (av p) b) (cs p b):=by
 have h1:=(((ce.pow b).cj p).zsmul (((p:ℤ)^2)^b))
 have h2:=(ce.pow b).dI p hp
 refine (h1.add h2).congr_fun ?_
 ext τ
 simp only [bS,Fintype.sum_option,gr hp,dF hp,Pi.add_apply,nC,
   smul_eq_mul,Pi.pow_apply,bg]
 rw [f8 p (fun j=>a5 (aR p j τ)^b)]
 push_cast
 ring
private lemma f6 (b:ℕ): (a8^b).coeff 0=1:=by
 rw [n9,map_pow,
   ← n9,aO,one_pow]
private lemma iS [NeZero p] (b:ℕ): (cs p b).coeff 0=((p:ℤ)^2)^b+p:=by
 simp only [cs,map_add,ni,nB,mul_zero]
 rw [PowerSeries.coeff_expand,if_pos (dvd_zero p),Nat.zero_div,f6]
 ring
private lemma j3 [NeZero p] (a0:1<p) (b:ℕ):
   (cs p b).coeff 1=p* (a8^b).coeff p:=by
 simp only [cs,map_add,ni,nB,mul_one]
 rw [PowerSeries.coeff_expand_of_not_dvd p _ _ (by
   intro h;have :=o5 one_pos h;omega)]
 ring
private lemma iK (A:PowerSeries ℤ):
   (A*a8).coeff 1=A.coeff 0*24+A.coeff 1∧
   (A*a8).coeff 2=A.coeff 0*24+A.coeff 1*24+A.coeff 2∧
   (A*a8).coeff 3=
     A.coeff 0*96+A.coeff 1*24+A.coeff 2*24+A.coeff 3:=by
 have h0:a8.coeff 0=1:=aO
 have h1:a8.coeff 1=24:=by
   simp only [a8,nB];decide
 have h2:a8.coeff 2=24:=by
   simp only [a8,nB];decide
 have h3:a8.coeff 3=96:=by
   simp only [a8,nB];decide
 refine ⟨?_, ?_, ?_⟩<;>
 simp [nJ,Finset.Nat.sum_antidiagonal_succ,h0,h1,h2,h3]<;>ring
private lemma dk (b:ℕ):
   (a8^ (b+1)).coeff 1=
     (a8^b).coeff 0*24+ (a8^b).coeff 1∧
   (a8^ (b+1)).coeff 2=(a8^b).coeff 0*24+
     (a8^b).coeff 1*24+ (a8^b).coeff 2∧
   (a8^ (b+1)).coeff 3=(a8^b).coeff 0*96+
     (a8^b).coeff 1*24+ (a8^b).coeff 2*24+
       (a8^b).coeff 3:=by
 rw [pow_succ];exact iK _
private lemma m4:
   (a8^1).coeff 3=96∧ (a8^2).coeff 3=1344∧
   (a8^3).coeff 3=17568∧ (a8^4).coeff 3=62592∧
   (a8^4).coeff 1=96:=by
 have c0:=f6
 have z1: (a8^0).coeff 1=0:=by simp [nN]
 have z2: (a8^0).coeff 2=0:=by simp [nN]
 have z3: (a8^0).coeff 3=0:=by simp [nN]
 obtain ⟨a1,a2,a3⟩:=dk 0
 obtain ⟨b1,b2,b3⟩:=dk 1
 obtain ⟨d1,d2,d3⟩:=dk 2
 obtain ⟨f1,-,f3⟩:=dk 3
 simp only [c0,z1,z2,z3,Nat.reduceAdd] at a1 a2 a3 b1 b2 b3 d1 d2 d3 f1 f3
 simp only [a1,a2,a3] at b1 b2 b3
 simp only [b1,b2,b3] at d1 d2 d3
 simp only [d1,d2,d3] at f1 f3
 norm_num at a3 b3 d3 f1 f3
 exact ⟨by rw [pow_one];exact a3,b3,d3,f3,f1⟩
end HeckeE2
section B7Power
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open scoped ModularForm
private def bT (b i:ℕ):ℤ:=
 (([
   [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [1,24,24,96,24,144,96,192,24,312,144,288,96,336,192],
   [1,48,624,1344,5232,6048,17472,16512,42096,36336,78624,63936,146496,105504,214656],
   [1,72,1800,17568,57096,225072,439200,1210176,1826568,4269096,5626800,11595744,13931424,26733168,30254400],
   [1,96,3552,62592,528864,2191680,8951424,23321856,67105248,134971872,319970880,550300032,1147717248,1771816512,3371135232],
   [1,120,5880,150240,2125560,16730064,80352480,343550400,1074130680,3300009240,8002059984,20074327200,41273292000,90329139600,165297094080],
   [1,144,8784,294336,5883984,71916768,547468992,2882049408,12927121488,45761350608,150532923744,416276152128,1118182645440,2614241349216,6094718050176],
   [1,168,12264,508704,13172712,221043312,2443174944,18320513088,102324043752,480341718024,1859849898480,6524390680416,19906555552800,57237588602544,147668696574528],
   [1,192,16320,807168,25692096,550578816,8113513728,83540322816,622263322560,3617608981440,17694426471552,73327372561152,272612527097088,898626102559872,2752745559618048]]:List (List ℤ))[b]?.getD [])[i]?.getD 0
private def d9 (b i:ℕ):ℤ:=
 (([
   [8,0,0],
   [56,1344,1344],
   [2408,115584,1502592],
   [117656,8471232,211780800],
   [5764808,163252992,23597946624],
   [282475256,2404852800,1157079658560],
   [13841287208,20174345856,42663026351232],
   [678223072856,128243591616,1033680876021696],
   [33232930569608,584782259712,19269218917326336]]:List (List ℤ))[b]?.getD [])[i]?.getD 0
private def aG (b i:ℕ):ℤ:=
 (([
   [1,0,0],
   [56,1344,1344],
   [364,17472,227136],
   [1064,76608,1915200],
   [1750,97710144,-774121152],
   [1736,-835867200,-13367000640],
   [1036,11621598912,464867089344],
   [344,-33482776128,-2142897152064],
   [49,174112736448,-22433911983168]]:List (List ℤ))[b]?.getD [])[i]?.getD 0
private lemma g5 (b i:ℕ) (hb:b≤8) (hi:i≤14):
   (a8^b).coeff i=bT b i:=by
 induction b generalizing i with
 | zero=>
   have hz:∀s:Fin 15,bT 0 s=if (s:ℕ)=0 then 1 else 0:=by decide +kernel
   rw [pow_zero,nN,hz ⟨i,by omega⟩]
 | succ b ih=>
   have he:∀s:Fin 15,b9 s=bT 1 s:=by decide +kernel
   have hrec:∀r:Fin 8,∀s:Fin 15,
       bT (r+1:ℕ) s=∑j∈n3 ((s:ℕ)+1),
         bT r j*bT 1 ((s:ℕ)-j):=by decide +kernel
   rw [pow_succ,nJ,nh,
     hrec ⟨b,by omega⟩ ⟨i,by omega⟩]
   refine n8 rfl fun j hj=> ?_
   have a0:=Finset.mem_range.mp hj
   rw [ih j (by omega) (by omega)]
   simp only [a8,nB]
   rw [he ⟨i-j,by omega⟩]
private lemma kS (b i:ℕ) (hb:b≤8) (hi:i≤2):
   (qExpansion 1 (bS 7 (av 7) b)).coeff i=(d9 b i:ℂ):=by
 rw [(dr (show Nat.Prime 7 by decide) b).2,o7]
 apply congrArg (nP ℂ)
 interval_cases i
 · rw [iS]
   have ht:∀r:Fin 9,(7^2:ℤ)^ (r:ℕ)+7=d9 r 0:=by decide +kernel
   exact ht ⟨b,by omega⟩
 · rw [j3 (by decide),g5 b 7 hb (by decide)]
   have ht:∀r:Fin 9,7*bT r 7=d9 r 1:=by decide +kernel
   exact ht ⟨b,by omega⟩
 · simp only [cs,map_add,ni,nB]
   rw [PowerSeries.coeff_expand_of_not_dvd 7 _ _ (by decide)]
   simp only [mul_zero,zero_add]
   rw [show 7*2=14 by decide,g5 b 14 hb (by decide)]
   have ht:∀r:Fin 9,7*bT r 14=d9 r 2:=by decide +kernel
   exact ht ⟨b,by omega⟩
end B7Power
section NewtonSeven
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
private lemma ew (b:ℕ):ac (bS 7 (av 7) b):=
 (dr (by decide :Nat.Prime 7) b).1
private lemma du (r:ℕ):ac (ag 7 (av 7) r):=by
 obtain ⟨G,hG,-⟩:=fK (av 7)
   (fun b _=>an.cO (dr (by decide :Nat.Prime 7) b)) r
 have h:=hG.1.smul (((r.factorial:ℤ):ℂ))⁻¹
 have a0: (((r.factorial:ℤ):ℂ))≠0:=by exact_mod_cast r.factorial_ne_zero
 rwa [smul_smul,inv_mul_cancel₀ a0,one_smul] at h
private lemma jP (r:ℕ):
   (r:ℂ)•ag 7 (av 7) r=
     ∑a∈nU r with a.1<r,
       ((-1:ℂ)^ (r+1)* (-1)^a.1)•
         (ag 7 (av 7) a.1*bS 7 (av 7) a.2):=by
 ext τ
 simp only [nC,smul_eq_mul,Finset.sum_apply,Pi.mul_apply]
 rw [g4,np]
 refine n8 rfl fun a _=> ?_
 ring
private lemma ja:
   ∀k:Fin 8,∀i:Fin 3,
     let r:ℕ:=k.val+1
     (r:ℤ)*aG r i.val=
       ∑a∈nU r with a.1<r,
         ((-1:ℤ)^ (r+1)* (-1)^a.1)*
           ∑j∈nU i.val,
             aG a.1 j.1*d9 a.2 j.2:=by decide +kernel
private theorem kA (r i:ℕ) (hr:r≤8) (hi:i≤2):
   (qExpansion 1 (ag 7 (av 7) r)).coeff i=(aG r i:ℂ):=by
 induction r using oi generalizing i with
 | h r ih=>
   rcases Nat.eq_zero_or_pos r with h0 | a2
   · subst r
     rw [dE,qExpansion_one,nN]
     interval_cases i<;>norm_num [aG]
   obtain ⟨k,rfl⟩:∃k,r=k+1:=⟨r-1,by omega⟩
   have hn: ((k+1:ℕ):ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero k
   apply mul_left_cancel₀ hn
   have hc:=congrArg (fun f:ℍ→ℂ=> (qExpansion 1 f).coeff i) (jP (k+1))
   try dsimp only at hc
   rw [ac.cm _ (du _),ni,
     ac.gM _ (fun a _=> ((du a.1).mul (ew a.2)).smul _),
     map_sum] at hc
   rw [hc]
   have ht:=ja ⟨k,by omega⟩ ⟨i,by omega⟩
   try dsimp only at ht
   have a1:=congrArg (Int.cast:ℤ→ℂ) ht
   push_cast at a1
   rw [show ((k+1:ℕ):ℂ)=k+1 by push_cast;rfl,a1]
   refine n8 rfl fun a ha=> ?_
   have a0:=Finset.mem_filter.mp ha
   have hab:=Finset.HasAntidiagonal.mem_antidiagonal.mp a0.1
   rw [ac.cm _ ((du _).mul (ew _)),ni,
     ac.cW (du _) (ew _),nJ]
   congr 1
   refine n8 rfl fun j hj=> ?_
   have a3:=Finset.HasAntidiagonal.mem_antidiagonal.mp hj
   rw [ih a.1 a0.2 _ (by omega) (by omega),kS a.2 j.2 (by omega) (by omega)]
end NewtonSeven
section TauProjection
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
def bh:ℕ→ℤ
 | 0=>1
 | 1=>56
 | 2=>364
 | 3=>1064
 | 4=>1750
 | 5=>1736
 | 6=>1036
 | 7=>344
 | 8=>49
 | _=>0
def bj:ℕ→ℤ
 | 4=>97542144
 | 5=>-836075520
 | 6=>11621449728
 | 7=>-33482833920
 | 8=>174112727040
 | _=>0
def bk:ℕ→ℤ
 | 8=>-37755832762368
 | _=>0
private lemma bd (A B:PowerSeries ℤ):
   (A*B).coeff 0=A.coeff 0*B.coeff 0:=by simp [nJ]
private lemma bf (A B:PowerSeries ℤ):
   (A*B).coeff 1=A.coeff 0*B.coeff 1+A.coeff 1*B.coeff 0:=by
 rw [nJ,nh]
 simp [n6]
private lemma bc (A B:PowerSeries ℤ):
   (A*B).coeff 2=A.coeff 0*B.coeff 2+A.coeff 1*B.coeff 1+A.coeff 2*B.coeff 0:=by
 rw [nJ,nh]
 simp [n6]
private lemma dG (n:ℕ):
   (a8^n).coeff 0=1∧
   (a8^n).coeff 1=24* (n:ℤ)∧
   (a8^n).coeff 2=288* (n:ℤ)^2-264*n:=by
 have e1:a8.coeff 1=24:=by simp only [a8,nB];decide
 have e2:a8.coeff 2=24:=by simp only [a8,nB];decide
 induction n with
 | zero=>norm_num [nN]
 | succ n ih=>
   rw [pow_succ,bd,bf,bc,ih.1,ih.2.1,ih.2.2,e1,e2,aO]
   push_cast
   constructor <;>first | assumption | constructor <;>ring
private lemma au:
   aC.coeff 0=0∧aC.coeff 1=1∧aC.coeff 2=-8:=by
 have d0:aC.coeff 0=0:=by simp [aC]
 have d1:aC.coeff 1=1:=by
   rw [aC,PowerSeries.coeff_succ_X_mul,n9,
     map_pow,← n9,ct,one_pow]
 refine ⟨d0,d1, ?_⟩
 have h0:aD.coeff 0=1:=by simp only [aD,nB];decide
 have h1:aD.coeff 1=-80:=by simp only [aD,nB];decide
 have h2:aD.coeff 2=-400:=by simp only [aD,nB];decide
 have h:=congrArg (oo 2) dx
 simp only [sq,bc,h0,h1,h2,map_sub,
   show (256:PowerSeries ℤ)=n5 256 by norm_num,
   ni,(dG 4).2.2] at h
 omega
private lemma jE (r:ℕ):
   ∃c:ℕ→ℤ,(∀τ:ℍ,(r.factorial:ℂ)*ag 7 (av 7) r τ=
     ∑j∈n3 (r/4+1),(c j:ℂ)*a9 τ^j*a5 τ^ (r-4*j))∧
     ∀i≤2,r≤8 → (r.factorial:ℤ)*aG r i=
       (∑j∈n3 (r/4+1),n5 (c j)*
           (aC^j*a8^ (r-4*j))).coeff i:=by
 have hp:Nat.Prime 7:=by decide
 have hDiv:=fK (av 7)
   (fun b _=>an.cO (dr hp b)) r
 obtain ⟨G,hG,-⟩:=hDiv
 have a1:ac (ag 7 (av 7) r):=by
   have h:=hG.1.smul (((r.factorial:ℤ):ℂ))⁻¹
   have hn: (((r.factorial:ℤ):ℂ))≠0:=by exact_mod_cast r.factorial_ne_zero
   rwa [smul_smul,inv_mul_cancel₀ hn,one_smul] at h
 let f:ModularForm ao (2* ((r*1:ℕ):ℤ)):=
   (((r.factorial:ℤ):ℂ))•dV (fg hp) hp (by norm_num) kb (kT hp) r
 have a0: (f:ℍ→ℂ)=(((r.factorial:ℤ):ℂ))•ag 7 (av 7) r:=rfl
 have hw: (f:ℍ→ℂ)∣[2* ((r*1:ℕ):ℤ)] W2=
     ((-1:ℂ)^ (r*1))• (f:ℍ→ℂ):=by
   rw [a0,e8 (by rw [aT];exact one_pos),
     (fg hp).dt hp (by norm_num),smul_comm]
 obtain ⟨c,hc⟩:=cv (r*1) 1 f hw (fun n=>by
   refine ⟨G.coeff n, ?_⟩
   rw [a0,hG.2,o7]
   simp)
 simp only [Nat.mul_one,Int.cast_one,one_mul] at hc
 have hf (τ:ℍ): (r.factorial:ℂ)*ag 7 (av 7) r τ=
     ∑j∈n3 (r/4+1),(c j:ℂ)*a9 τ^j*a5 τ^ (r-4*j):=by
   have h:=hc τ
   change (f:ℍ→ℂ) τ=_ at h
   rw [a0] at h
   simpa only [nC,smul_eq_mul,Int.cast_natCast] using h
 refine ⟨c,hf, ?_⟩
 let Q:PowerSeries ℤ:=∑j∈n3 (r/4+1),n5 (c j)*
           (aC^j*a8^ (r-4*j))
 have hQ:ah (f:ℍ→ℂ) Q:=by
   have ht:ah (∑j∈n3 (r/4+1),
       ((c j:ℂ)• (a9^j*a5^ (r-4*j)))) Q:=
     ah.sum _ fun j _=> ((fE.pow j).mul (ce.pow _)).zsmul (c j)
   refine ht.congr_fun ?_
   ext τ
   rw [Finset.sum_apply,hc τ]
   exact n8 rfl fun j _=>by simp [mul_assoc]
 intro i hi hr
 have hg:=congrArg (oo i) hQ.2
 rw [a0,ac.cm _ a1,ni,kA r i hr hi,
   o7] at hg
 change (((r.factorial:ℤ):ℂ)* (aG r i:ℂ))=(((Q.coeff i:ℤ):ℂ)) at hg
 exact_mod_cast hg
private lemma bD (n:ℕ): (a8^n).coeff 0=1:=(dG n).1
private lemma bE (n:ℕ): (a8^n).coeff 1=24* (n:ℤ):=(dG n).2.1
private lemma bF (n:ℕ): (a8^n).coeff 2=288* (n:ℤ)^2-264*n:=(dG n).2.2
private lemma bA: (aC^2).coeff 0=0:=by rw [sq,bd,au.1];norm_num
private lemma bB: (aC^2).coeff 1=0:=by rw [sq,bf,au.1];ring
private lemma bC: (aC^2).coeff 2=1:=by rw [sq,bc,au.1,au.2.1];ring
private lemma bv (z:ℤ) (n:ℕ): (z:PowerSeries ℤ).coeff n=if n=0 then z else 0:=by
 have hc:n5 z=(z:PowerSeries ℤ):=by
   simpa only [Int.cast_id] using (map_intCast (n5:ℤ→+*PowerSeries ℤ) z)
 rw [← hc,PowerSeries.coeff_C]
lemma bu (r:ℕ) (hr:r≤8) (τ:ℍ):
   ag 7 (av 7) r τ=(bh r:ℂ)*a5 τ^r+
   (bj r:ℂ)*a9 τ*a5 τ^ (r-4)+ (bk r:ℂ)*a9 τ^2:=by
 obtain ⟨c,hc,a0⟩:=jE r
 have hf:=hc τ
 have a1:a8.coeff 1=24:=by simp only [a8,nB];decide
 have a2:a8.coeff 2=24:=by simp only [a8,nB];decide
 interval_cases r
 · have q0:=a0 0 (by norm_num) (by norm_num)
   rw [show aG 0 0=1 by decide] at q0
   norm_num [o6,n6,map_add,ni,
     bD,bE,bF,bA,bB,bC,bd,bf,bc,
     au.1,au.2.1,au.2.2,aO,a1,a2,
     nN,bv] at q0
   have c0:c 0=1:=by omega
   norm_num [o6,n6,c0] at hf
   norm_num [bh,bj,bk]
   linear_combination hf/1
 · have q0:=a0 0 (by norm_num) (by norm_num)
   rw [show aG 1 0=56 by decide] at q0
   norm_num [o6,n6,map_add,ni,
     bD,bE,bF,bA,bB,bC,bd,bf,bc,
     au.1,au.2.1,au.2.2,aO,a1,a2,
     nN,bv] at q0
   have c0:c 0=56:=by omega
   norm_num [o6,n6,c0] at hf
   norm_num [bh,bj,bk]
   linear_combination hf/1
 · have q0:=a0 0 (by norm_num) (by norm_num)
   rw [show aG 2 0=364 by decide] at q0
   norm_num [o6,n6,map_add,ni,
     bD,bE,bF,bA,bB,bC,bd,bf,bc,
     au.1,au.2.1,au.2.2,aO,a1,a2,
     nN,bv] at q0
   have c0:c 0=728:=by omega
   norm_num [o6,n6,c0] at hf
   norm_num [bh,bj,bk]
   linear_combination hf/2
 · have q0:=a0 0 (by norm_num) (by norm_num)
   rw [show aG 3 0=1064 by decide] at q0
   norm_num [o6,n6,map_add,ni,
     bD,bE,bF,bA,bB,bC,bd,bf,bc,
     au.1,au.2.1,au.2.2,aO,a1,a2,
     nN,bv] at q0
   have c0:c 0=6384:=by omega
   norm_num [o6,n6,c0] at hf
   norm_num [bh,bj,bk]
   linear_combination hf/6
 · have q0:=a0 0 (by norm_num) (by norm_num)
   rw [show aG 4 0=1750 by decide] at q0
   have q1:=a0 1 (by norm_num) (by norm_num)
   rw [show aG 4 1=97710144 by decide] at q1
   norm_num [o6,n6,map_add,ni,
     bD,bE,bF,bA,bB,bC,bd,bf,bc,
     au.1,au.2.1,au.2.2,aO,a1,a2,
     nN,bv] at q0 q1
   have c0:c 0=42000:=by omega
   have c1:c 1=2341011456:=by omega
   norm_num [o6,n6,c0,c1] at hf
   norm_num [bh,bj,bk]
   linear_combination hf/24
 · have q0:=a0 0 (by norm_num) (by norm_num)
   rw [show aG 5 0=1736 by decide] at q0
   have q1:=a0 1 (by norm_num) (by norm_num)
   rw [show aG 5 1=-835867200 by decide] at q1
   norm_num [o6,n6,map_add,ni,
     bD,bE,bF,bA,bB,bC,bd,bf,bc,
     au.1,au.2.1,au.2.2,aO,a1,a2,
     nN,bv] at q0 q1
   have c0:c 0=208320:=by omega
   have c1:c 1=-100329062400:=by omega
   norm_num [o6,n6,c0,c1] at hf
   norm_num [bh,bj,bk]
   linear_combination hf/120
 · have q0:=a0 0 (by norm_num) (by norm_num)
   rw [show aG 6 0=1036 by decide] at q0
   have q1:=a0 1 (by norm_num) (by norm_num)
   rw [show aG 6 1=11621598912 by decide] at q1
   norm_num [o6,n6,map_add,ni,
     bD,bE,bF,bA,bB,bC,bd,bf,bc,
     au.1,au.2.1,au.2.2,aO,a1,a2,
     nN,bv] at q0 q1
   have c0:c 0=745920:=by omega
   have c1:c 1=8367443804160:=by omega
   norm_num [o6,n6,c0,c1] at hf
   norm_num [bh,bj,bk]
   linear_combination hf/720
 · have q0:=a0 0 (by norm_num) (by norm_num)
   rw [show aG 7 0=344 by decide] at q0
   have q1:=a0 1 (by norm_num) (by norm_num)
   rw [show aG 7 1=-33482776128 by decide] at q1
   norm_num [o6,n6,map_add,ni,
     bD,bE,bF,bA,bB,bC,bd,bf,bc,
     au.1,au.2.1,au.2.2,aO,a1,a2,
     nN,bv] at q0 q1
   have c0:c 0=1733760:=by omega
   have c1:c 1=-168753482956800:=by omega
   norm_num [o6,n6,c0,c1] at hf
   norm_num [bh,bj,bk]
   linear_combination hf/5040
 · have q0:=a0 0 (by norm_num) (by norm_num)
   rw [show aG 8 0=49 by decide] at q0
   have q1:=a0 1 (by norm_num) (by norm_num)
   rw [show aG 8 1=174112736448 by decide] at q1
   have q2:=a0 2 (by norm_num) (by norm_num)
   rw [show aG 8 2=-22433911983168 by decide] at q2
   norm_num [o6,n6,map_add,ni,
     bD,bE,bF,bA,bB,bC,bd,bf,bc,
     au.1,au.2.1,au.2.2,aO,a1,a2,
     nN,bv] at q0 q1 q2
   have c0:c 0=1975680:=by omega
   have c1:c 1=7020225154252800:=by omega
   have c2:c 2=-1522315176978677760:=by omega
   norm_num [o6,n6,c0,c1,c2] at hf
   norm_num [bh,bj,bk]
   linear_combination hf/40320
end TauProjection
section TauSpecial
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
private noncomputable def a4:ℍ:=⟨(1+I* (nt 13:ℂ))/2,by
 have h: ((1+I* (nt 13:ℂ))/2).im=nt 13/2:=by simp
 rw [h]
 positivity⟩
private lemma bN: (a4:ℂ)=(1+I* (nt 13:ℂ))/2:=rfl
private lemma kK: ((nt 13:ℝ):ℂ)^2=13:=by
 rw [← ofReal_pow,Real.sq_sqrt (by norm_num)];norm_num
private lemma bI: (I* (nt 13:ℂ))^2=-13:=by
 rw [mul_pow,I_sq,kK];ring
private lemma fD (z w:ℍ) (h: (z:ℂ)=(w:ℂ)+1):a5 z=a5 w:=by
 have :=fW.per (w:ℂ)
 rw [← h] at this
 simpa [ofComplex_apply] using this
private lemma eX: (1+I* (nt 13:ℂ))≠0:=by
 intro h0
 have hu:=bI
 have h':I* (nt 13:ℂ)=-1:=by linear_combination h0
 rw [h'] at hu;norm_num at hu
private lemma jF:av 7 (a6 7 (some 6)) a4=(6-I* (nt 13:ℂ))*a5 a4:=by
 rw [dF (by decide :Nat.Prime 7)]
 have hv: (6:ZMod 7).val=6:=rfl
 rw [hv]
 have hu:=bI
 have a1:=eX
 have h1:a5 (aR 7 6 a4)=a5 (W2•a4):=by
   apply fD
   rw [cM,cJ,bN]
   push_cast
   field_simp
   linear_combination hu
 have h2:=cc (k:=2) aT
   (show a5∣[(2:ℤ)] W2=(-1:ℂ)•a5 by rw [bV,neg_one_smul]) a4
 rw [h1,h2,cV,bN]
 have a0: ((nt 2:ℂ)* ((1+I* (nt 13:ℂ))/2))^ (2:ℤ)=
     2* ((1+I* (nt 13:ℂ))/2)^2:=by
   rw [show ((2:ℤ))=((2:ℕ):ℤ) by norm_num,zpow_natCast,mul_pow,← ofReal_pow,
     Real.sq_sqrt (by norm_num)]
   push_cast;ring
 rw [a0]
 linear_combination (-(1:ℂ)/2)*a5 a4*hu
private lemma jG:av 7 (a6 7 (some 0)) a4=
   (6+I* (nt 13:ℂ))*a5 a4:=by
 rw [dF (by decide :Nat.Prime 7)]
 have hv: (0:ZMod 7).val=0:=rfl
 rw [hv]
 let t:ℍ:=⟨(-1+I* (nt 13:ℂ))/2,by
   have h: ((-1+I* (nt 13:ℂ))/2).im=nt 13/2:=by simp
   rw [h]
   positivity⟩
 have ht: (t:ℂ)=(-1+I* (nt 13:ℂ))/2:=rfl
 have a0:a5 t=a5 a4:=(fD a4 t (by rw [bN,ht];ring)).symm
 have hu:=bI
 have a2: (-1+I* (nt 13:ℂ))≠0:=by
   intro h
   have hs:I* (nt 13:ℂ)=1:=by linear_combination h
   rw [hs] at hu
   norm_num at hu
 have h1:aR 7 0 a4=W2•t:=by
   apply UpperHalfPlane.ext
   rw [cM,cJ,bN,ht]
   push_cast
   field_simp
   linear_combination hu
 have h2:=cc (k:=2) aT
   (show a5∣[(2:ℤ)] W2=(-1:ℂ)•a5 by rw [bV,neg_one_smul]) t
 rw [h1,h2,cV,ht,a0]
 have a1: ((nt 2:ℂ)* ((-1+I* (nt 13:ℂ))/2))^ (2:ℤ)=
     2* ((-1+I* (nt 13:ℂ))/2)^2:=by
   rw [show (2:ℤ)=((2:ℕ):ℤ) by norm_num,zpow_natCast,mul_pow,← ofReal_pow,
     Real.sq_sqrt (by norm_num)]
   push_cast;ring
 rw [a1]
 linear_combination (-(1:ℂ)/2)*a5 a4*hu
private lemma fs (v:ℂ) (hv:v^2=-13)
   (i:ZMod 7) (a1:av 7 (a6 7 (some i)) a4=(6+v)*a5 a4):
   (5988496+3691776*v)*a5 a4^8+
   (496254615552+306210668544*v)*a5 a4^4*a9 a4-
   37755832762368*a9 a4^2=0:=by
 have a0:=ed 7 (av 7) a4 (av 7 (a6 7 (some i)) a4)
 rw [Finset.prod_eq_zero (Finset.mem_univ (some i)) (sub_self _),a1] at a0
 norm_num only [n6,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceSub] at a0
 rw [bu 0 (by decide) a4] at a0
 rw [bu 1 (by decide) a4] at a0
 rw [bu 2 (by decide) a4] at a0
 rw [bu 3 (by decide) a4] at a0
 rw [bu 4 (by decide) a4] at a0
 rw [bu 5 (by decide) a4] at a0
 rw [bu 6 (by decide) a4] at a0
 rw [bu 7 (by decide) a4] at a0
 rw [bu 8 (by decide) a4] at a0
 norm_num [bh,bj,bk] at a0
 linear_combination-a0-
   ((v^6-8*v^5-993*v^4-18096*v^3-153341*v^2-
     639752*v-719067)*a5 a4^8+
   (97542144*v^2+3177086976*v+46471864320)*
     a5 a4^4*a9 a4)*hv
private theorem fh:a5 a4^4+82944*a9 a4=0:=by
 let v:ℂ:=I* (nt 13:ℂ)
 have hv:v^2=-13:=bI
 have a0:=fs v hv 0 jG
 have a1:=fs (-v) (by rw [neg_sq,hv]) 6
   (by simpa [v,sub_eq_add_neg] using jF)
 have a2:v≠0:=by intro h;rw [h] at hv;norm_num at hv
 have h:v* (a5 a4^4* (a5 a4^4+82944*a9 a4))=0:=by
   linear_combination (a0-a1)/7383552
 rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left a2) with hz | ht
 · have hE:a5 a4=0:=(pow_eq_zero_iff (by decide :4≠0)).mp hz
   rw [hE] at a0⊢
   have hD:a9 a4^2=0:=by linear_combination-a0/37755832762368
   rw [(pow_eq_zero_iff (by decide :2≠0)).mp hD]
   norm_num
 · exact ht
end TauSpecial
section CMRoots
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
private lemma gA:2* (a4:ℂ)^2-2*a4+7=0:=by
 rw [bN];linear_combination (1/2:ℂ)*bI
private def aL (x y:ℤ):Matrix (Fin 2) (Fin 2) ℤ:= !![x+y,-7*y;2*y,x-y]
private lemma lt (x y:ℤ): (aL x y).det=x^2+13*y^2:=by
 simp [aL,og];ring
private lemma lE (x y:ℤ): (2:ℤ)∣aL x y 1 0:=by
 simp [aL]
private lemma kc (x y:ℤ):am (aL x y)=1:=by
 have h:aL x y 0 1+aL x y 1 0/2=2* (-3*y):=by
   simp only [aL,Matrix.of_apply,Matrix.cons_val',o3,o9,
     Matrix.empty_val',nS]
   rw [Int.mul_ediv_cancel_left _ two_ne_zero]
   ring
 unfold am
 rw [h,if_pos (even_two_mul _)]
private lemma kE (x y:ℤ):
   (aL x y 1 0:ℂ)*a4+aL x y 1 1=x+y* (I* (nt 13:ℂ)):=by
 simp only [aL,Matrix.of_apply,Matrix.cons_val',o3,o9,
   Matrix.empty_val',nS]
 rw [bN]
 push_cast
 ring
private lemma lu {x y:ℤ} (a0:0< (aL x y).det):ad (aL x y)•a4=a4:=by
 have a1: (aL x y).det≠0:=a0.ne'
 have hd: (aL x y 1 0:ℂ)*a4+aL x y 1 1≠0:=by
   rw [← bM a1];exact denom_ne_zero _ _
 ext
 rw [dz a0,div_eq_iff hd]
 have hq:=gA
 simp only [aL,Matrix.of_apply,Matrix.cons_val',o3,o9,
   Matrix.empty_val',nS]
 push_cast
 linear_combination (-(y:ℂ))*hq
private lemma l3 {p:ℕ} (hp:p.Prime) {M:Matrix (Fin 2) (Fin 2) ℤ} (hM:M.det=p)
   (a3:ad M•a4=a4) (hχ:am M=1):
   aj p M a4=(Cn p:ℂ)*aa a4^ (p-1)*a5 a4*
     ((M 1 0:ℂ)*a4+M 1 1)^2:=by
 have a0:=bK hp hM
 have a1:M.det≠0:=by rw [hM];exact_mod_cast hp.ne_zero
 have a2: ((ad M).det.val:ℂ)=p:=by rw [bw a1,hM];push_cast;rfl
 have af:denom (ad M) a4≠0:=denom_ne_zero _ _
 have al: (p:ℂ)≠0:=by exact_mod_cast hp.ne_zero
 have ai:=cG a4
 simp only [aj]
 rw [aY a0,aY a0,a3,a2,hχ,
   ← bM a1]
 have hpow:aa a4^p=aa a4^ (p-1)*aa a4:=by
   rw [← pow_succ,Nat.sub_add_cancel hp.pos]
 rw [show ((2:ℤ)-1)=1 by norm_num,show ((4:ℤ)-1)=3 by norm_num,zpow_one,
   show ((p:ℂ)^ (3:ℤ))=(p:ℂ)^ (3:ℕ) by norm_cast,
   show denom (ad M) a4^ (-(2:ℤ))=(denom (ad M) a4^ (2:ℕ))⁻¹ by
     rw [zpow_neg];norm_cast,
   show denom (ad M) a4^ (-(4:ℤ))=(denom (ad M) a4^ (4:ℕ))⁻¹ by
     rw [zpow_neg];norm_cast]
 rw [hpow]
 field_simp
private lemma kf {p:ℕ} [NeZero p] (hp:p.Prime) (a1:2<p) {x y:ℤ}
   (af: (p:ℤ)=x^2+13*y^2):
   ∃m:Option (ZMod p),aj p (a6 p m) a4=(Cn p:ℂ)*aa a4^ (p-1)*
     a5 a4* ((x:ℂ)+y* (I* (nt 13:ℂ)))^2:=by
 have a0: (aL x y).det=p:=by rw [lt,af]
 have a2:0< (aL x y).det:=by rw [a0];exact_mod_cast hp.pos
 obtain ⟨σ,hσ,a3⟩:=bX hp a1 a0 (lE x y)
 refine ⟨b0 p (aL x y), ?_⟩
 have hl:=(cb hp a1).left σ hσ (a6 p (b0 p (aL x y)))
   (ay p _) (ba p _)
 rw [a3] at hl
 rw [← hl,l3 hp a0 (lu a2) (kc x y),kE]
end CMRoots
section Final
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
private def aK (σ q:ℤ):ℕ→ℤ
 | 0=>2
 | 1=>σ
 | (n+2)=>σ*aK σ q (n+1)-q*aK σ q n
private lemma gB (σ q:ℤ) (b1 b2:ℂ) (hs:b1+b2=σ) (hq:b1*b2=q) (n:ℕ):
   (aK σ q n:ℂ)=b1^n+b2^n:=by
 have key:∀n,(aK σ q n:ℂ)=b1^n+b2^n∧
     (aK σ q (n+1):ℂ)=b1^ (n+1)+b2^ (n+1):=by
   intro n
   induction n with
   | zero=>exact ⟨by norm_num [aK],by simp [aK,hs]⟩
   | succ n ih=>
     refine ⟨ih.2, ?_⟩
     rw [aK]
     push_cast
     rw [ih.2,ih.1,← hs,← hq]
     ring
 exact (key n).1
private lemma dQ (p:ℕ) (σ:ℤ) (n:ℕ) (hn:1≤n):
   ((aK σ ((p:ℤ)^2) n:ℤ):R2 p)=(σ:R2 p)^n:=by
 have a0: (((p:ℤ)^2:ℤ):R2 p)=0:=by push_cast;exact b6 p
 have key:∀n,((aK σ ((p:ℤ)^2) (n+1):ℤ):R2 p)=(σ:R2 p)^ (n+1)∧
     ((aK σ ((p:ℤ)^2) (n+2):ℤ):R2 p)=(σ:R2 p)^ (n+2):=by
   intro n
   induction n with
   | zero=>
     refine ⟨by simp [aK], ?_⟩
     rw [aK]
     push_cast
     rw [show ((p:R2 p))^2=0 from b6 p]
     simp [aK]
     ring
   | succ n ih=>
     refine ⟨ih.2, ?_⟩
     rw [show n+1+2=(n+1)+2 from rfl,aK,Int.cast_sub,Int.cast_mul,Int.cast_mul,
       a0,zero_mul,sub_zero,ih.2]
     ring
 obtain ⟨m,rfl⟩:∃m,n=m+1:=⟨n-1,by omega⟩
 exact (key m).1
private lemma dN (E D:ℂ) (h:E^4+82944*D=0) {L j M:ℕ} (a0:j≤L) (a1:4*j≤M):
   (82944:ℂ)^L* (D^j*E^ (M-4*j))=
     (((-1)^j*82944^ (L-j):ℤ):ℂ)*E^M:=by
 obtain ⟨a,rfl⟩:∃a,L=j+a:=⟨L-j,by omega⟩
 obtain ⟨b,rfl⟩:∃b,M=4*j+b:=⟨M-4*j,by omega⟩
 rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
 have h1: (82944:ℂ)^j*D^j=(-1)^j*E^ (4*j):=by
   rw [← mul_pow,show (82944:ℂ)*D=(-1)*E^4 by linear_combination h,mul_pow,pow_mul]
 push_cast
 rw [pow_add,pow_add]
 linear_combination (82944^a*E^b)*h1
private lemma jB {p:ℕ} (hp:p.Prime) (a2:p≠13) {x y:ℤ}
   (a1: (p:ℤ)=x^2+13*y^2): (x:ZMod p)≠0:=by
 intro hx
 rw [nc] at hx
 have a0:Prime (p:ℤ):=Nat.prime_iff_prime_int.mp hp
 obtain ⟨a,rfl⟩:=hx
 have a3: (p:ℤ)∣13*y^2:=⟨1-p*a^2,by linear_combination-a1⟩
 rcases a0.dvd_or_dvd a3 with h | h
 · have h':p∣13:=by exact_mod_cast h
   rcases ((by decide :Nat.Prime 13).eq_one_or_self_of_dvd p h') with h1 | h1
   · exact hp.one_lt.ne' h1
   · exact a2 h1
 · obtain ⟨b,rfl⟩:=a0.dvd_of_dvd_pow h
   have af: (p:ℤ)≠0:=by exact_mod_cast hp.ne_zero
   have h1: (p:ℤ)* (a^2+13*b^2)=1:=by
     apply mul_left_cancel₀ af
     linear_combination-a1
   have h2:=Int.eq_one_of_mul_eq_one_right (by positivity) h1
   have :p=1:=by exact_mod_cast h2
   exact hp.one_lt.ne' this
private lemma fu {p:ℕ} [NeZero p] (hp:p.Prime) (b3:2<p) {h:ℕ} (hh:p=2*h+1)
   (A:ℕ→ℤ) (F:ℤ) (L:ℕ) (ai:a5 a4^4+82944*a9 a4=0)
   (af:a5 a4≠0)
   (hK:∀k≤p+1,(F:ℂ)*82944^L*ag p (aj p) k a4=
     (A k:ℂ)*a5 a4^ (k* (2*p-1)))
   (x yy:ℤ) (bz: (p:ℤ)=x^2+13*yy^2):
   ∑k∈n3 (p+1+1),(-1:ℂ)^k* (A k:ℂ)*324^ (h*k)*
     ((-1)^h* ((x:ℂ)+yy* (I* (nt 13:ℂ)))^2)^ (p+1-k)=0:=by
 obtain ⟨m,hm⟩:=kf hp b3 bz
 have a1:=ed p (aj p) a4 (aj p (a6 p m) a4)
 rw [Finset.prod_eq_zero (Finset.mem_univ m) (sub_self _)] at a1
 set N:=2*p-1 with hN
 have b1:N=4*h+1:=by omega
 set Y:=aj p (a6 p m) a4 with c1
 set β:=(-1:ℂ)^h* ((x:ℂ)+yy* (I* (nt 13:ℂ)))^2 with c0
 have hY: (324:ℂ)^h*Y=a5 a4^N*β:=by
   rw [hm]
   have hη:aa a4^ (p-1)=a9 a4^h:=by
     rw [show p-1=2*h by omega,pow_mul];rfl
   have a3: (Cn p:ℂ)=256^h:=by
     simp only [Cn];push_cast;rw [show p-1=2*h by omega,pow_mul];norm_num
   have h4: (324:ℂ)^h* (256^h*a9 a4^h)=(-1)^h* (a5 a4^4)^h:=by
     rw [← mul_pow,← mul_pow,show (324:ℂ)* (256*a9 a4)=-(a5 a4^4) by
       linear_combination ai,neg_pow]
   rw [hη,a3,b1,c0]
   linear_combination (a5 a4* ((x:ℂ)+yy* (I* (nt 13:ℂ)))^2)*h4
 clear_value β Y
 have a0:a5 a4^ (N* (p+1))*∑k∈n3 (p+1+1),
     (-1:ℂ)^k* (A k:ℂ)*324^ (h*k)*β^ (p+1-k)=
     ((F:ℂ)*82944^L)*324^ (h* (p+1))*∑k∈n3 (p+1+1),
       (-1)^k*ag p (aj p) k a4*Y^ (p+1-k):=by
   rw [np,np]
   refine n8 rfl fun k hk=> ?_
   have b2:k≤p+1:=by simp only [nQ] at hk;omega
   obtain ⟨n,hn⟩:∃n,p+1=k+n:=⟨p+1-k,by omega⟩
   have a2:p+1-k=n:=by omega
   rw [a2]
   have e1:a5 a4^ (N* (p+1))=a5 a4^ (k*N)* (a5 a4^N)^n:=by
     rw [← pow_mul,← pow_add,hn];congr 1;ring1
   have e2: (324:ℂ)^ (h* (p+1))=324^ (h*k)* ((324:ℂ)^h)^n:=by
     rw [← pow_mul,← pow_add,hn];congr 1;ring1
   rw [e1,e2]
   have al:=hK k b2
   calc _=(-1)^k* ((A k:ℂ)*a5 a4^ (k*N))*324^ (h*k)*
         (a5 a4^N*β)^n:=by ring1
     _=(-1)^k* ((F:ℂ)*82944^L*ag p (aj p) k a4)*324^ (h*k)*
         ((324:ℂ)^h*Y)^n:=by rw [al,hY]
     _=_:=by ring1
 rw [← a1,mul_zero] at a0
 exact (mul_eq_zero.mp a0).resolve_left (pow_ne_zero _ af)
private theorem j8 {p:ℕ} (hp:p.Prime) (a1:2<p) (cx:3<p) (f0:p≠13) (x y:ℤ)
   (a2: (p:ℤ)=x^2+13*y^2):
   ((∑k∈n3 p,OMA.S_oeis_a179536.a k:ℤ):R2 p)=
     ((4*x^2-2* (p:ℤ):ℤ):R2 p):=by
 have :NeZero p:=⟨hp.ne_zero⟩
 have :Fact p.Prime:=⟨hp⟩
 obtain ⟨h,hh⟩:∃h,p=2*h+1:=by
   obtain ⟨h,hh⟩:=hp.odd_of_ne_two (by omega);exact ⟨h,hh⟩
 have a0:a5 a4^4+82944*a9 a4=0:=fh
 have bz:a5 a4≠0:=by
   intro h0
   apply cC a4
   rw [h0] at a0
   linear_combination a0/82944
 obtain ⟨c,h4,cN⟩:=fj hp a1 hh
 choose! C hC using fun k (hk:2≤k)=>fB hp a1 k hk
 set N:=2*p-1 with hN
 set L:=(p+1)*N with hL
 set F:ℤ:=((p-1).factorial:ℤ) with hF
 have ht:N≤L:=Nat.le_mul_of_pos_left N (by omega)
 let A:ℕ→ℤ:=fun k=>if k=0 then F*82944^L else if k=1 then
     F*∑j∈n3 (h+1),c j* ((-1)^j*82944^ (L-j))
   else (p:ℤ)^2*∑j∈n3 (k*N/4+1),C k j* ((-1)^j*82944^ (L-j))
 have hK:∀k≤p+1,(F:ℂ)*82944^L*ag p (aj p) k a4=
     (A k:ℂ)*a5 a4^ (k*N):=by
   intro k hk
   rcases Nat.lt_or_ge k 2 with ch | ch
   · interval_cases k
     · simp [A,dE]
     · simp only [A,one_ne_zero,if_false,if_true,one_mul]
       rw [h4 a4]
       push_cast
       rw [np,np,Finset.sum_mul]
       refine n8 rfl fun j hj=> ?_
       have c3:j≤h:=by simp only [nQ] at hj;omega
       rw [show (F:ℂ)*82944^L* ((c j:ℂ)*a9 a4^j*a5 a4^ (N-4*j))=
         (F:ℂ)*c j* ((82944:ℂ)^L* (a9 a4^j*a5 a4^ (N-4*j))) by ring,
         dN _ _ a0 (by omega) (by omega)]
       push_cast
       ring
   · have gK:=hC k ch a4
     simp only [A,if_neg (show k≠0 by omega),if_neg (show k≠1 by omega)]
     rw [show (F:ℂ)*82944^L*ag p (aj p) k a4=(82944:ℂ)^L*
       ((((p-1).factorial:ℤ):ℂ)*ag p (aj p) k a4) by rw [hF];ring,gK]
     push_cast
     rw [np,np,Finset.sum_mul]
     refine n8 rfl fun j hj=> ?_
     have hv:j≤k*N/4:=by simp only [nQ] at hj;omega
     have f3:4*j≤k*N:=by omega
     have hz:k*N≤ (p+1)*N:=Nat.mul_le_mul_right _ hk
     have a3:j≤L:=by omega
     rw [show (82944:ℂ)^L* ((p:ℂ)^2* (C k j:ℂ)*a9 a4^j*
         a5 a4^ (k*N-4*j))=(p:ℂ)^2*C k j*
         ((82944:ℂ)^L* (a9 a4^j*a5 a4^ (k*N-4*j))) by ring,
       dN _ _ a0 a3 f3]
     push_cast
     ring
 have h7:=fu hp a1 hh A F L a0 bz hK x y a2
 have h9:=fu hp a1 hh A F L a0 bz hK x (-y) (by rw [a2];ring)
 set b1:=(-1:ℂ)^h* ((x:ℂ)+ (y:ℂ)* (I* (nt 13:ℂ)))^2 with c0
 set b2:=(-1:ℂ)^h* ((x:ℂ)+ ((-y:ℤ):ℂ)* (I* (nt 13:ℂ)))^2 with c1
 set σ:ℤ:=(-1)^h* (4*x^2-2*p) with hσ
 have hu:=bI
 have al: (p:ℂ)=(x:ℂ)^2+13* (y:ℂ)^2:=by exact_mod_cast a2
 have f2: ((-1:ℂ)^h)* (-1)^h=1:=by rw [← pow_add,← two_mul,pow_mul];norm_num
 have hs:b1+b2=(σ:ℂ):=by
   rw [c0,c1,hσ]
   push_cast
   linear_combination (-1:ℂ)^h* (2* (y:ℂ)^2)*hu+ (-1:ℂ)^h*2*al
 have hq:b1*b2=(((p:ℤ)^2:ℤ):ℂ):=by
   rw [c0,c1]
   push_cast
   linear_combination ((x:ℂ)^2- (y:ℂ)^2* (I* (nt 13:ℂ))^2)^2*f2+
     (-(y:ℂ)^2* (2* (x:ℂ)^2- (y:ℂ)^2* (I* (nt 13:ℂ))^2+
       13* (y:ℂ)^2))*hu- ((x:ℂ)^2+13* (y:ℂ)^2+p)*al
 have hT:=gB σ ((p:ℤ)^2) b1 b2 hs hq
 have hZ:∑k∈n3 (p+1+1),(-1:ℤ)^k*A k*324^ (h*k)*
     aK σ ((p:ℤ)^2) (p+1-k)=0:=by
   have h1: ((∑k∈n3 (p+1+1),(-1:ℤ)^k*A k*324^ (h*k)*
       aK σ ((p:ℤ)^2) (p+1-k):ℤ):ℂ)=0:=by
     push_cast
     simp only [hT]
     rw [← add_zero (0:ℂ)]
     nth_rewrite 1 [← h7]
     rw [← h9,← Finset.sum_add_distrib]
     refine n8 rfl fun k _=> ?_
     ring
   exact_mod_cast h1
 let g:ℕ→ R2 p:=fun k=> (((-1:ℤ)^k*A k*324^ (h*k)*
   aK σ ((p:ℤ)^2) (p+1-k):ℤ):R2 p)
 have hR:∑k∈n3 (p+1+1),g k=0:=by
   have :=congrArg (Int.cast:ℤ→ R2 p) hZ
   rw [Int.cast_sum,Int.cast_zero] at this
   exact this
 rw [Finset.sum_range_succ',Finset.sum_range_succ'] at hR
 have d2:∑k∈n3 p,g (k+1+1)=0:=by
   refine Finset.sum_eq_zero fun k _=> ?_
   simp only [g,A,if_neg (show k+1+1≠0 by omega),if_neg (show k+1+1≠1 by omega)]
   push_cast
   rw [b6]
   ring
 rw [d2,zero_add] at hR
 have hl:=dQ p σ (p+1) (by omega)
 have hn:=dQ p σ p (by omega)
 set S1:R2 p:=∑j∈n3 (h+1),(c j:R2 p)* ((-1)^j*82944^ (L-j))
   with hS1
 have h5:g 0=(F:R2 p)*82944^L* (σ:R2 p)^ (p+1):=by
   simp only [g,A,Nat.sub_zero]
   push_cast
   rw [hl]
   ring
 have h6:g (0+1)=-((F:R2 p)*S1*324^h* (σ:R2 p)^p):=by
   simp only [g,A,zero_add,one_ne_zero,if_false,if_true,Nat.add_sub_cancel]
   push_cast
   rw [hn,hS1]
   ring
 rw [h5,h6] at hR
 have af:IsUnit (2:R2 p):=by
   have :=aZ hp (by norm_num :0<2) a1
   simpa using this
 have cy:IsUnit (3:R2 p):=by
   simpa using (aZ hp (by decide :0<3) cx)
 have d3:IsUnit (324:R2 p):=by
   rw [show (324:R2 p)=2^2*3^4 by norm_num]
   exact (af.pow 2).mul (cy.pow 4)
 have cL: (-324:R2 p)* (-324:R2 p)⁻¹=1:=ZMod.mul_inv_of_unit _ d3.neg
 have cF:IsUnit (82944:R2 p):=by
   rw [show (82944:R2 p)=2^10*3^4 by norm_num]
   exact (af.pow 10).mul (cy.pow 4)
 have ho:IsUnit (F:R2 p):=by
   apply bO hp
   rw [map_intCast,hF,Int.cast_natCast,Ne,ob,
     Nat.Prime.dvd_factorial hp]
   omega
 have hr:=jB hp f0 a2
 have b3: (2:ZMod p)≠0:=by
   have :=(af.map (red p)).ne_zero
   rwa [map_ofNat] at this
 have f1:IsUnit (σ:R2 p):=by
   apply bO hp
   rw [map_intCast,hσ]
   push_cast
   rw [o4,mul_zero,sub_zero]
   refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
   rw [show (4:ZMod p)=2*2 by norm_num]
   exact mul_ne_zero (mul_ne_zero b3 b3) (pow_ne_zero 2 hr)
 have d0: ((F:R2 p)* (σ:R2 p)^p)* ((82944:R2 p)^L*σ-324^h*S1)=0:=by
   linear_combination hR
 have ai:=(ho.mul (f1.pow p)).mul_right_eq_zero.mp d0
 have h3:S1=(82944:R2 p)^L*
     ∑j∈n3 (h+1),aw p h j* ((-324:R2 p)⁻¹)^j:=by
   rw [hS1,np]
   refine n8 rfl fun j hj=> ?_
   have c3:j≤h:=by simp only [nQ] at hj;omega
   have a3:j≤L:=by omega
   rw [cN j c3]
   have e1: (82944:R2 p)^L=82944^ (L-j)*82944^j:=by
     rw [← pow_add,Nat.sub_add_cancel a3]
   have eN: (82944:R2 p)* (-324)⁻¹=-256:=by linear_combination (-256:R2 p)*cL
   have e2: (82944:R2 p)^j* ((-324)⁻¹)^j=(-1)^j*256^j:=by
     rw [← mul_pow,eN,neg_pow]
   rw [e1]
   linear_combination (-(aw p h j)*82944^ (L-j))*e2
 have e4: (σ:R2 p)=324^h*∑j∈n3 (h+1),aw p h j*
     ((-324:R2 p)⁻¹)^j:=by
   apply (cF.pow L).mul_left_cancel
   rw [h3] at ai
   linear_combination ai
 have cI: (σ:R2 p)=(-1)^h* (4* (x:R2 p)^2-2*p):=by
   rw [hσ];push_cast;ring
 have e3: ((-1:R2 p)^h)* (-1)^h=1:=by
   rw [← pow_add,← two_mul,pow_mul];norm_num
 have d1: (-324:R2 p)^h=(-1)^h*324^h:=by
   rw [show (-324:R2 p)=(-1)*324 by ring,mul_pow]
 push_cast
 rw [eZ hp a1 cx hh]
 set S3:=∑j∈n3 (h+1),aw p h j* ((-324:R2 p)⁻¹)^j
 linear_combination S3*d1- (-1:R2 p)^h*e4+ (-1:R2 p)^h*cI+
   (4* (x:R2 p)^2-2*p)*e3
end Final
end OMA
theorem lJ:OMA.ej.H1:=by
 intro p hp ai a1 a0 x y af
 have a3:2<p:=by have :=hp.two_le;omega
 have al:p≠3:=by
   rintro rfl
   norm_num at a0
 have a2:p≠13:=by
   rintro rfl
   norm_num at a1
 have hm:=OMA.j8 hp a3 (by omega) a2 x y af
 have hcast: (p:ℤ)^2=((p^2:ℕ):ℤ):=by push_cast;rfl
 rw [hcast]
 exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hm
end
section
namespace OMA
section Combinatorics
open Finset Nat
end Combinatorics
section ModularGamma02
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup EisensteinSeries
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm ArithmeticFunction.sigma
end ModularGamma02
section RamanujanODEs
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup EisensteinSeries
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm ArithmeticFunction.sigma
end RamanujanODEs
section RamanujanODEs
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup EisensteinSeries
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm ArithmeticFunction.sigma
end RamanujanODEs
section HeckeCosets
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
end HeckeCosets
section BranchFamilies
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
variable {p n:ℕ} {Φ:Matrix (Fin 2) (Fin 2) ℤ→ℍ→ℂ}
end BranchFamilies
section QCalculus
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
namespace ac
variable {f g:ℍ→ℂ}
end ac
namespace ah
variable {f g:ℍ→ℂ} {F G:PowerSeries ℤ}
end ah
end QCalculus
section EtaQSeries
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
end EtaQSeries
section NuFamily
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
end NuFamily
section NuIntegrality
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
namespace an
variable {d e:ℤ} {f g:ℍ→ℂ}
end an
variable {p:ℕ}
end NuIntegrality
section NuStructure
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
variable {p:ℕ}
end NuStructure
section HeckeE2
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
variable {p:ℕ}
end HeckeE2
section B7Power
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open scoped ModularForm
end B7Power
section NewtonSeven
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
end NewtonSeven
section TauProjection
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
end TauProjection
section TauSpecial
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
end TauSpecial
section CMRoots
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
private lemma ez: (a4:ℂ)≠0:=by
 rw [bN]
 exact div_ne_zero eX (by norm_num)
private lemma ic {p:ℕ} (hp:p.Prime) (a2:2<p) {x y:ℤ}
   (al:2* (p:ℤ)=x^2+13*y^2):Odd x∧Odd y:=by
 have a1:Odd (p:ℤ):=eM hp a2
 obtain ⟨k,hk⟩:=a1
 have hx:Odd x:=by
   rw [Int.odd_iff]
   have h4: (x^2+13*y^2)%4=2:=by omega
   rcases Int.emod_two_eq_zero_or_one x with ai | a3
   · exfalso
     obtain ⟨a,ha⟩:∃a,x=2*a:=⟨x/2,by omega⟩
     rcases Int.emod_two_eq_zero_or_one y with af | a0
     · obtain ⟨b,hb⟩:∃b,y=2*b:=⟨y/2,by omega⟩
       have : (x^2+13*y^2)%4=0:=by
         rw [ha,hb]
         have : (2*a)^2+13* (2*b)^2=4* (a^2+13*b^2):=by ring
         omega
       omega
     · obtain ⟨b,hb⟩:∃b,y=2*b+1:=⟨y/2,by omega⟩
       have : (x^2+13*y^2)%4=1:=by
         rw [ha,hb]
         have : (2*a)^2+13* (2*b+1)^2=4* (a^2+13*b^2+13*b+3)+1:=by
           ring
         omega
       omega
   · exact a3
 have hy:Odd y:=by
   rw [Int.odd_iff]
   have h4: (x^2+13*y^2)%4=2:=by omega
   obtain ⟨a,ha⟩:=hx
   rcases Int.emod_two_eq_zero_or_one y with af | a0
   · exfalso
     obtain ⟨b,hb⟩:∃b,y=2*b:=⟨y/2,by omega⟩
     have : (x^2+13*y^2)%4=1:=by
       rw [ha,hb]
       have : (2*a+1)^2+13* (2*b)^2=4* (a^2+a+13*b^2)+1:=by ring
       omega
     omega
   · exact a0
 exact ⟨hx,hy⟩
private def aJ (x y:ℤ):Matrix (Fin 2) (Fin 2) ℤ:=
 !![y,(x-y)/2;-(x+y),7*y]
private lemma kY {x y:ℤ} (hx:Odd x) (hy:Odd y):
   2* (aJ x y).det=x^2+13*y^2:=by
 obtain ⟨a,rfl⟩:=hx
 obtain ⟨b,rfl⟩:=hy
 have hdiv: (2*a+1- (2*b+1))/2=a-b:=by omega
 simp only [aJ,og,Matrix.of_apply,Matrix.cons_val',o3,
   o9,Matrix.empty_val',nS,hdiv]
 ring
private lemma ls {x y:ℤ} (hx:Odd x) (hy:Odd y):
   (2:ℤ)∣aJ x y 1 0:=by
 obtain ⟨a,rfl⟩:=hx
 obtain ⟨b,rfl⟩:=hy
 refine ⟨-(a+b+1), ?_⟩
 simp only [aJ,Matrix.of_apply,Matrix.cons_val',o3,o9,
   Matrix.empty_val',nS]
 ring
private lemma jJ {x y:ℤ} (hx:Odd x) (hy:Odd y):
   am (aJ x y)=-1:=by
 obtain ⟨a,rfl⟩:=hx
 obtain ⟨b,rfl⟩:=hy
 have h:aJ (2*a+1) (2*b+1) 0 1+aJ (2*a+1) (2*b+1) 1 0/2=
     -(2*b+1):=by
   simp only [aJ,Matrix.of_apply,Matrix.cons_val',o3,o9,
     Matrix.empty_val',nS]
   omega
 unfold am
 rw [h,if_neg]
 intro a0
 obtain ⟨c,hc⟩:=a0
 omega
private lemma kd (x y:ℤ):
   (aJ x y 1 0:ℂ)*a4+aJ x y 1 1=
     -(a4:ℂ)* ((x:ℂ)+y* (I* (nt 13:ℂ))):=by
 have hu:=bI
 simp only [aJ,Matrix.of_apply,Matrix.cons_val',o3,o9,
   Matrix.empty_val',nS]
 rw [bN]
 push_cast
 linear_combination ((y:ℂ)/2)*hu
private lemma kZ {x y:ℤ} (hx:Odd x) (hy:Odd y) (a0:0< (aJ x y).det):
   ad (aJ x y)•a4=W2•a4:=by
 have a2: (aJ x y).det≠0:=a0.ne'
 have hd: (aJ x y 1 0:ℂ)*a4+aJ x y 1 1≠0:=by
   rw [← bM a2];exact denom_ne_zero _ _
 have a1: (2:ℂ)*a4≠0:=mul_ne_zero (by norm_num) ez
 obtain ⟨a,rfl⟩:=hx
 obtain ⟨b,rfl⟩:=hy
 have hdiv: (2*a+1- (2*b+1))/2=a-b:=by omega
 ext
 rw [dz a0,cJ,div_eq_iff hd]
 have hq:=gA
 simp only [aJ,Matrix.of_apply,Matrix.cons_val',o3,o9,
   Matrix.empty_val',nS,hdiv]
 push_cast
 apply mul_left_cancel₀ a1
 rw [show (2:ℂ)*a4*
       (-(2* (a4:ℂ))⁻¹* (-(2*a+1+ (2*b+1))*a4+7* (2*b+1)))=
     -(((2:ℂ)* (a4:ℂ)* (2* (a4:ℂ))⁻¹)*
       (-(2*a+1+ (2*b+1))*a4+7* (2*b+1))) by ring,
   mul_inv_cancel₀ a1,one_mul]
 linear_combination (2* (b:ℂ)+1)*hq
private lemma jQ {p:ℕ} (hp:p.Prime) {M:Matrix (Fin 2) (Fin 2) ℤ} (hM:M.det=p)
   (b1:ad M•a4=W2•a4) (hχ:am M=-1):
   aj p M a4=(Cn p:ℂ)*aa a4^ (p-1)*a5 a4*
     (((M 1 0:ℂ)*a4+M 1 1)^2/ (2* (a4:ℂ)^2)):=by
 have a0:=bK hp hM
 have a2:M.det≠0:=by rw [hM];exact_mod_cast hp.ne_zero
 have af: ((ad M).det.val:ℂ)=p:=by rw [bw a2,hM];push_cast;rfl
 have b3:denom (ad M) a4≠0:=denom_ne_zero _ _
 have c0: (p:ℂ)≠0:=by exact_mod_cast hp.ne_zero
 have bz:=cG a4
 have c1:=ez
 have al:=cc (k:=2) aT
   (show a5∣[(2:ℤ)] W2=(-1:ℂ)•a5 by rw [bV,neg_one_smul]) a4
 have b2:=cc (k:=4) aT
   (show aa∣[(4:ℤ)] W2=(1:ℂ)•aa by rw [one_smul];exact cf) a4
 have a1: (nt 2:ℂ)^2=2:=by
   rw [← ofReal_pow,Real.sq_sqrt (by norm_num)];norm_num
 have a3:a5 (W2•a4)=-2* (a4:ℂ)^2*a5 a4:=by
   rw [al,cV,show (2:ℤ)=((2:ℕ):ℤ) by norm_num,zpow_natCast,mul_pow,a1]
   ring
 have ai:aa (W2•a4)=4* (a4:ℂ)^4*aa a4:=by
   rw [b2,cV,show (4:ℤ)=((4:ℕ):ℤ) by norm_num,zpow_natCast,mul_pow,
     show (nt 2:ℂ)^4=((nt 2:ℂ)^2)^2 by ring,a1]
   ring
 simp only [aj]
 rw [aY a0,aY a0,b1,a3,ai,af,hχ,
   ← bM a2]
 have hpow:aa a4^p=aa a4^ (p-1)*aa a4:=by
   rw [← pow_succ,Nat.sub_add_cancel hp.pos]
 rw [show ((2:ℤ)-1)=1 by norm_num,show ((4:ℤ)-1)=3 by norm_num,zpow_one,
   show ((p:ℂ)^ (3:ℤ))=(p:ℂ)^ (3:ℕ) by norm_cast,
   show denom (ad M) a4^ (-(2:ℤ))=(denom (ad M) a4^ (2:ℕ))⁻¹ by
     rw [zpow_neg];norm_cast,
   show denom (ad M) a4^ (-(4:ℤ))=(denom (ad M) a4^ (4:ℕ))⁻¹ by
     rw [zpow_neg];norm_cast]
 rw [hpow]
 field_simp
 ring
private lemma kg {p:ℕ} [NeZero p] (hp:p.Prime) (a1:2<p) {x y:ℤ}
   (af:2* (p:ℤ)=x^2+13*y^2):
   ∃m:Option (ZMod p),aj p (a6 p m) a4=(Cn p:ℂ)*aa a4^ (p-1)*
     a5 a4* (((x:ℂ)+y* (I* (nt 13:ℂ)))^2/2):=by
 obtain ⟨hx,hy⟩:=ic hp a1 af
 have a0: (aJ x y).det=p:=by
   have h2:=kY hx hy
   omega
 have a2:0< (aJ x y).det:=by rw [a0];exact_mod_cast hp.pos
 obtain ⟨σ,hσ,a3⟩:=bX hp a1 a0 (ls hx hy)
 refine ⟨b0 p (aJ x y), ?_⟩
 have hl:=(cb hp a1).left σ hσ (a6 p (b0 p (aJ x y)))
   (ay p _) (ba p _)
 rw [a3] at hl
 rw [← hl,jQ hp a0 (kZ hx hy a2) (jJ hx hy),kd]
 have ai:=ez
 field_simp
end CMRoots
section Final
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm
private lemma jC {p:ℕ} (hp:p.Prime) (b1:2<p) (af:p≠13) {x y:ℤ}
   (a1:2* (p:ℤ)=x^2+13*y^2): (x:ZMod p)≠0:=by
 intro hx
 rw [nc] at hx
 have a0:Prime (p:ℤ):=Nat.prime_iff_prime_int.mp hp
 obtain ⟨a,rfl⟩:=hx
 have ai: (p:ℤ)∣13*y^2:=⟨2-p*a^2,by linear_combination-a1⟩
 rcases a0.dvd_or_dvd ai with h | h
 · have h':p∣13:=by exact_mod_cast h
   rcases ((by decide :Nat.Prime 13).eq_one_or_self_of_dvd p h') with h1 | h1
   · exact hp.one_lt.ne' h1
   · exact af h1
 · obtain ⟨b,rfl⟩:=a0.dvd_of_dvd_pow h
   have al: (p:ℤ)≠0:=by exact_mod_cast hp.ne_zero
   have h1: (p:ℤ)* (a^2+13*b^2)=2:=by
     apply mul_left_cancel₀ al
     linear_combination-a1
   have a3: (p:ℤ)∣2:=⟨a^2+13*b^2,h1.symm⟩
   have a2:p∣2:=by exact_mod_cast a3
   have :=o5 (by decide) a2
   omega
private lemma fv {p:ℕ} [NeZero p] (hp:p.Prime) (b3:2<p) {h:ℕ}
   (hh:p=2*h+1)
   (A:ℕ→ℤ) (F:ℤ) (L:ℕ) (ai:a5 a4^4+82944*a9 a4=0)
   (af:a5 a4≠0)
   (hK:∀k≤p+1,(F:ℂ)*82944^L*ag p (aj p) k a4=
     (A k:ℂ)*a5 a4^ (k* (2*p-1)))
   (x yy:ℤ) (bz:2* (p:ℤ)=x^2+13*yy^2):
   ∑k∈n3 (p+1+1),(-1:ℂ)^k* (A k:ℂ)*324^ (h*k)*
     ((-1)^h* (((x:ℂ)+yy* (I* (nt 13:ℂ)))^2/2))^ (p+1-k)=0:=by
 obtain ⟨m,hm⟩:=kg hp b3 bz
 have a1:=ed p (aj p) a4 (aj p (a6 p m) a4)
 rw [Finset.prod_eq_zero (Finset.mem_univ m) (sub_self _)] at a1
 set N:=2*p-1 with hN
 have b1:N=4*h+1:=by omega
 set Y:=aj p (a6 p m) a4 with c1
 set β:=(-1:ℂ)^h* (((x:ℂ)+yy* (I* (nt 13:ℂ)))^2/2) with c0
 have hY: (324:ℂ)^h*Y=a5 a4^N*β:=by
   rw [hm]
   have hη:aa a4^ (p-1)=a9 a4^h:=by
     rw [show p-1=2*h by omega,pow_mul];rfl
   have a3: (Cn p:ℂ)=256^h:=by
     simp only [Cn];push_cast;rw [show p-1=2*h by omega,pow_mul];norm_num
   have h4: (324:ℂ)^h* (256^h*a9 a4^h)=(-1)^h* (a5 a4^4)^h:=by
     rw [← mul_pow,← mul_pow,show (324:ℂ)* (256*a9 a4)=-(a5 a4^4) by
       linear_combination ai,neg_pow]
   rw [hη,a3,b1,c0]
   linear_combination (a5 a4* (((x:ℂ)+yy* (I* (nt 13:ℂ)))^2/2))*h4
 clear_value β Y
 have a0:a5 a4^ (N* (p+1))*∑k∈n3 (p+1+1),
     (-1:ℂ)^k* (A k:ℂ)*324^ (h*k)*β^ (p+1-k)=
     ((F:ℂ)*82944^L)*324^ (h* (p+1))*∑k∈n3 (p+1+1),
       (-1)^k*ag p (aj p) k a4*Y^ (p+1-k):=by
   rw [np,np]
   refine n8 rfl fun k hk=> ?_
   have b2:k≤p+1:=by simp only [nQ] at hk;omega
   obtain ⟨n,hn⟩:∃n,p+1=k+n:=⟨p+1-k,by omega⟩
   have a2:p+1-k=n:=by omega
   rw [a2]
   have e1:a5 a4^ (N* (p+1))=a5 a4^ (k*N)* (a5 a4^N)^n:=by
     rw [← pow_mul,← pow_add,hn];congr 1;ring1
   have e2: (324:ℂ)^ (h* (p+1))=324^ (h*k)* ((324:ℂ)^h)^n:=by
     rw [← pow_mul,← pow_add,hn];congr 1;ring1
   rw [e1,e2]
   have al:=hK k b2
   calc _=(-1)^k* ((A k:ℂ)*a5 a4^ (k*N))*324^ (h*k)*
         (a5 a4^N*β)^n:=by ring1
     _=(-1)^k* ((F:ℂ)*82944^L*ag p (aj p) k a4)*324^ (h*k)*
         ((324:ℂ)^h*Y)^n:=by rw [al,hY]
     _=_:=by ring1
 rw [← a1,mul_zero] at a0
 exact (mul_eq_zero.mp a0).resolve_left (pow_ne_zero _ af)
private theorem j9 {p:ℕ} (hp:p.Prime) (a0:2<p) (ch:3<p) (eN:p≠13) (x y:ℤ)
   (a2:2* (p:ℤ)=x^2+13*y^2):
   ((∑k∈n3 p,OMA.S_oeis_a179536.a k:ℤ):R2 p)=
     ((2*x^2-2* (p:ℤ):ℤ):R2 p):=by
 have :NeZero p:=⟨hp.ne_zero⟩
 have :Fact p.Prime:=⟨hp⟩
 obtain ⟨h,hh⟩:∃h,p=2*h+1:=by
   obtain ⟨h,hh⟩:=hp.odd_of_ne_two (by omega);exact ⟨h,hh⟩
 have a1:a5 a4^4+82944*a9 a4=0:=fh
 have b3:a5 a4≠0:=by
   intro h0
   apply cC a4
   rw [h0] at a1
   linear_combination a1/82944
 obtain ⟨c,h4,cL⟩:=fj hp a0 hh
 choose! C hC using fun k (hk:2≤k)=>fB hp a0 k hk
 set N:=2*p-1 with hN
 set L:=(p+1)*N with hL
 set F:ℤ:=((p-1).factorial:ℤ) with hF
 have ht:N≤L:=Nat.le_mul_of_pos_left N (by omega)
 let A:ℕ→ℤ:=fun k=>if k=0 then F*82944^L else if k=1 then
     F*∑j∈n3 (h+1),c j* ((-1)^j*82944^ (L-j))
   else (p:ℤ)^2*∑j∈n3 (k*N/4+1),C k j* ((-1)^j*82944^ (L-j))
 have hK:∀k≤p+1,(F:ℂ)*82944^L*ag p (aj p) k a4=
     (A k:ℂ)*a5 a4^ (k*N):=by
   intro k hk
   rcases Nat.lt_or_ge k 2 with c3 | c3
   · interval_cases k
     · simp [A,dE]
     · simp only [A,one_ne_zero,if_false,if_true,one_mul]
       rw [h4 a4]
       push_cast
       rw [np,np,Finset.sum_mul]
       refine n8 rfl fun j hj=> ?_
       have c1:j≤h:=by simp only [nQ] at hj;omega
       rw [show (F:ℂ)*82944^L* ((c j:ℂ)*a9 a4^j*a5 a4^ (N-4*j))=
         (F:ℂ)*c j* ((82944:ℂ)^L* (a9 a4^j*a5 a4^ (N-4*j))) by ring,
         dN _ _ a1 (by omega) (by omega)]
       push_cast
       ring
   · have gK:=hC k c3 a4
     simp only [A,if_neg (show k≠0 by omega),if_neg (show k≠1 by omega)]
     rw [show (F:ℂ)*82944^L*ag p (aj p) k a4=(82944:ℂ)^L*
       ((((p-1).factorial:ℤ):ℂ)*ag p (aj p) k a4) by rw [hF];ring,gK]
     push_cast
     rw [np,np,Finset.sum_mul]
     refine n8 rfl fun j hj=> ?_
     have hv:j≤k*N/4:=by simp only [nQ] at hj;omega
     have f3:4*j≤k*N:=by omega
     have hz:k*N≤ (p+1)*N:=Nat.mul_le_mul_right _ hk
     have a3:j≤L:=by omega
     rw [show (82944:ℂ)^L* ((p:ℂ)^2* (C k j:ℂ)*a9 a4^j*
         a5 a4^ (k*N-4*j))=(p:ℂ)^2*C k j*
         ((82944:ℂ)^L* (a9 a4^j*a5 a4^ (k*N-4*j))) by ring,
       dN _ _ a1 a3 f3]
     push_cast
     ring
 have h7:=fv hp a0 hh A F L a1 b3 hK x y a2
 have h9:=fv hp a0 hh A F L a1 b3 hK x (-y) (by rw [a2];ring)
 set b1:=(-1:ℂ)^h* (((x:ℂ)+ (y:ℂ)* (I* (nt 13:ℂ)))^2/2) with bz
 set b2:=(-1:ℂ)^h* (((x:ℂ)+ ((-y:ℤ):ℂ)* (I* (nt 13:ℂ)))^2/2) with c0
 set σ:ℤ:=(-1)^h* (2*x^2-2*p) with hσ
 have hu:=bI
 have al:2* (p:ℂ)=(x:ℂ)^2+13* (y:ℂ)^2:=by exact_mod_cast a2
 have f1: ((-1:ℂ)^h)* (-1)^h=1:=by rw [← pow_add,← two_mul,pow_mul];norm_num
 have hs:b1+b2=(σ:ℂ):=by
   rw [bz,c0,hσ]
   push_cast
   linear_combination (-1:ℂ)^h* (y:ℂ)^2*hu+ (-1:ℂ)^h*al
 have hq:b1*b2=(((p:ℤ)^2:ℤ):ℂ):=by
   rw [bz,c0]
   push_cast
   linear_combination (((x:ℂ)^2- (y:ℂ)^2* (I* (nt 13:ℂ))^2)^2/4)*f1+
     (-(y:ℂ)^2* (2* (x:ℂ)^2- (y:ℂ)^2* (I* (nt 13:ℂ))^2+
       13* (y:ℂ)^2)/4)*hu- (((x:ℂ)^2+13* (y:ℂ)^2+2*p)/4)*al
 have hT:=gB σ ((p:ℤ)^2) b1 b2 hs hq
 have hZ:∑k∈n3 (p+1+1),(-1:ℤ)^k*A k*324^ (h*k)*
     aK σ ((p:ℤ)^2) (p+1-k)=0:=by
   have h1: ((∑k∈n3 (p+1+1),(-1:ℤ)^k*A k*324^ (h*k)*
       aK σ ((p:ℤ)^2) (p+1-k):ℤ):ℂ)=0:=by
     push_cast
     simp only [hT]
     rw [← add_zero (0:ℂ)]
     nth_rewrite 1 [← h7]
     rw [← h9,← Finset.sum_add_distrib]
     refine n8 rfl fun k _=> ?_
     ring
   exact_mod_cast h1
 let g:ℕ→ R2 p:=fun k=> (((-1:ℤ)^k*A k*324^ (h*k)*
   aK σ ((p:ℤ)^2) (p+1-k):ℤ):R2 p)
 have hR:∑k∈n3 (p+1+1),g k=0:=by
   have :=congrArg (Int.cast:ℤ→ R2 p) hZ
   rw [Int.cast_sum,Int.cast_zero] at this
   exact this
 rw [Finset.sum_range_succ',Finset.sum_range_succ'] at hR
 have d1:∑k∈n3 p,g (k+1+1)=0:=by
   refine Finset.sum_eq_zero fun k _=> ?_
   simp only [g,A,if_neg (show k+1+1≠0 by omega),if_neg (show k+1+1≠1 by omega)]
   push_cast
   rw [b6]
   ring
 rw [d1,zero_add] at hR
 have hl:=dQ p σ (p+1) (by omega)
 have hn:=dQ p σ p (by omega)
 set S1:R2 p:=∑j∈n3 (h+1),(c j:R2 p)* ((-1)^j*82944^ (L-j))
   with hS1
 have h5:g 0=(F:R2 p)*82944^L* (σ:R2 p)^ (p+1):=by
   simp only [g,A,Nat.sub_zero]
   push_cast
   rw [hl]
   ring
 have h6:g (0+1)=-((F:R2 p)*S1*324^h* (σ:R2 p)^p):=by
   simp only [g,A,zero_add,one_ne_zero,if_false,if_true,Nat.add_sub_cancel]
   push_cast
   rw [hn,hS1]
   ring
 rw [h5,h6] at hR
 have af:IsUnit (2:R2 p):=by
   have :=aZ hp (by norm_num :0<2) a0
   simpa using this
 have cx:IsUnit (3:R2 p):=by
   simpa using (aZ hp (by decide :0<3) ch)
 have d2:IsUnit (324:R2 p):=by
   rw [show (324:R2 p)=2^2*3^4 by norm_num]
   exact (af.pow 2).mul (cx.pow 4)
 have cI: (-324:R2 p)* (-324:R2 p)⁻¹=1:=ZMod.mul_inv_of_unit _ d2.neg
 have cy:IsUnit (82944:R2 p):=by
   rw [show (82944:R2 p)=2^10*3^4 by norm_num]
   exact (af.pow 10).mul (cx.pow 4)
 have ho:IsUnit (F:R2 p):=by
   apply bO hp
   rw [map_intCast,hF,Int.cast_natCast,Ne,ob,
     Nat.Prime.dvd_factorial hp]
   omega
 have hr:=jC hp a0 eN a2
 have f2: (2:ZMod p)≠0:=by
   have :=(af.map (red p)).ne_zero
   rwa [map_ofNat] at this
 have f0:IsUnit (σ:R2 p):=by
   apply bO hp
   rw [map_intCast,hσ]
   push_cast
   rw [o4,mul_zero,sub_zero]
   refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
   exact mul_ne_zero f2 (pow_ne_zero 2 hr)
 have cN: ((F:R2 p)* (σ:R2 p)^p)* ((82944:R2 p)^L*σ-324^h*S1)=0:=by
   linear_combination hR
 have ai:=(ho.mul (f0.pow p)).mul_right_eq_zero.mp cN
 have h3:S1=(82944:R2 p)^L*
     ∑j∈n3 (h+1),aw p h j* ((-324:R2 p)⁻¹)^j:=by
   rw [hS1,np]
   refine n8 rfl fun j hj=> ?_
   have c1:j≤h:=by simp only [nQ] at hj;omega
   have a3:j≤L:=by omega
   rw [cL j c1]
   have e1: (82944:R2 p)^L=82944^ (L-j)*82944^j:=by
     rw [← pow_add,Nat.sub_add_cancel a3]
   have e4: (82944:R2 p)* (-324)⁻¹=-256:=by linear_combination (-256:R2 p)*cI
   have e2: (82944:R2 p)^j* ((-324)⁻¹)^j=(-1)^j*256^j:=by
     rw [← mul_pow,e4,neg_pow]
   rw [e1]
   linear_combination (-(aw p h j)*82944^ (L-j))*e2
 have e3: (σ:R2 p)=324^h*∑j∈n3 (h+1),aw p h j*
     ((-324:R2 p)⁻¹)^j:=by
   apply (cy.pow L).mul_left_cancel
   rw [h3] at ai
   linear_combination ai
 have cF: (σ:R2 p)=(-1)^h* (2* (x:R2 p)^2-2*p):=by
   rw [hσ];push_cast;ring
 have d3: ((-1:R2 p)^h)* (-1)^h=1:=by
   rw [← pow_add,← two_mul,pow_mul];norm_num
 have d0: (-324:R2 p)^h=(-1)^h*324^h:=by
   rw [show (-324:R2 p)=(-1)*324 by ring,mul_pow]
 push_cast
 rw [eZ hp a0 ch hh]
 set S3:=∑j∈n3 (h+1),aw p h j* ((-324:R2 p)⁻¹)^j
 linear_combination S3*d0- (-1:R2 p)^h*e3+ (-1:R2 p)^h*cF+
   (2* (x:R2 p)^2-2*p)*d3
end Final
end OMA
theorem lK:OMA.ej.H2:=by
 intro p hp af a0 _ x y a3
 have a2:2<p:=by have :=hp.two_le;omega
 have ai:p≠3:=by
   rintro rfl
   norm_num at a0
 have a1:p≠13:=by
   rintro rfl
   norm_num at a0
 have hm:=OMA.j9 hp a2 (by omega) a1 x y a3
 have hcast: (p:ℤ)^2=((p^2:ℕ):ℤ):=by push_cast;rfl
 rw [hcast]
 exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hm
end
theorem OMA.solution:type_of%@OMA.S_oeis_a179536.main:=
 OMA.ej.main lJ lK
