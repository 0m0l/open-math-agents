import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H1_R1
import Mathlib
/-
# Homomorphism classification with at most four negative adjacency eigenvalues

Every finite triangle- and pentagon-free graph with at most four strictly negative adjacency
eigenvalues either contains an induced 7-cycle and maps homomorphically to C7, or maps to C9.
The bipartite case maps to C9 as well. If the graph has odd girth 9, the first case cannot
occur, and if it has no odd cycle of length at most 9 it is bipartite. This is a class result
for Erdős #128, not a proof of the unrestricted question.

Take a shortest odd closed walk; it is a genuine induced cycle. Ten successive vertices of a
longer cycle would be an induced path admitting five independent negative directions. For a
7- or 9-cycle, encode each vertex's contacts. Shorter odd walks eliminate impossible single-
and two-site contacts. Each remaining edge that would fail the explicit cycle colouring has
one of five configurations up to rotation and swap. A displayed integral matrix supplies
five strictly negative directions in each case. The real spectral min-max and all of the
finite checks use the ordinary Lean kernel, without a numerical oracle.

Context: Javier Núñez Gallego-Albertos, Spectral inertia, linear balance, and structural
restrictions on minimal counterexamples, treats related low-inertia structure; this is a
direct verified odd-girth class argument. The parent supplies the separate odd-cycle
sparse-half/edit bounds; no claim of first publication of any unrestricted problem.
-/

namespace Erdos128OddIndexFour
namespace ErdosShortestOdd
open SimpleGraph SimpleGraph.Walk
variable {V:Type*}(G:SimpleGraph V)
def OddLength(n:ℕ):Prop:=Odd n ∧ ∃v:V,∃p:G.Walk v v,p.length=n
theorem existsMinimal (h:¬G.Colorable 2):∃v:V,∃p:G.Walk v v,Odd p.length ∧ ∀n,OddLength G n→ p.length≤ n:=by
 classical
 rw[SimpleGraph.two_colorable_iff_forall_loop_even]at h
 push Not at h
 obtain ⟨v,p,he⟩:=h
 have ex:∃n,OddLength G n:=⟨p.length,Nat.not_even_iff_odd.mp he,v,p,rfl⟩
 obtain ⟨odd,u,w,hw⟩:=Nat.find_spec ex
 refine ⟨u,w,hw ▸ odd,?_⟩
 intro n hn;rw[hw];exact Nat.find_min' ex hn
theorem noChord {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n){i j:ℕ}(gap:i+1<j)(inrange:j≤ p.length)(inside:j-i+1<p.length):
 ¬G.Adj (p.getVert i) (p.getVert j):=by
 intro e
 have off:i+(j-i)=j:=by omega
 have last:(p.drop i).getVert (j-i) = p.getVert j := by
   rw[drop_getVert,off]
 let a:=(((p.drop i).take (j-i)).copy rfl last).concat e.symm
 let b:=((p.take i).concat e).append (p.drop j)
 have la:a.length=j-i+1:=by simp[a,inf_eq_left.mpr (show j-i≤ p.length-i by omega)]
 have lb:b.length=i+1+(p.length-j):=by simp[b,inf_eq_left.mpr (show i≤ p.length by omega)]
 rcases ho with ⟨q,hq⟩
 by_cases ev:Even (j-i)
 · obtain ⟨d,hd⟩:=ev
   have oa:Odd a.length:=⟨d,by omega⟩
   have le:=hm _ ⟨oa,_,a,rfl⟩
   omega
 · have od:=Nat.not_even_iff_odd.mp ev
   obtain ⟨d,hd⟩:=od
   have ob:Odd b.length:=⟨q-d,by omega⟩
   have le:=hm _ ⟨ob,_,b,rfl⟩
   omega
theorem subpath {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n)(hh:11≤ p.length)(i j:Fin 10):
 G.Adj (p.getVert i.val) (p.getVert j.val) ↔ i.val+1=j.val ∨ j.val+1=i.val:=by
 constructor
 · intro h
   by_contra! no
   have ne:i.val≠j.val:=fun e=>G.irrefl (e ▸ h)
   rcases lt_or_gt_of_ne ne with a|a
   · exact noChord G p ho hm (by omega:i.val+1<j.val) (by omega) (by omega) h
   · exact noChord G p ho hm (by omega:j.val+1 < i.val) (by omega) (by omega) h.symm
 · rintro (eq|eq)
   · exact eq ▸ p.adj_getVert_succ (by omega:i.val<p.length)
   · exact eq ▸ (p.adj_getVert_succ (by omega:j.val<p.length)).symm
end ErdosShortestOdd

namespace ErdosShortestOdd
open SimpleGraph SimpleGraph.Walk
variable {V:Type*}(G:SimpleGraph V)
def Step(n i j:ℕ):Prop:=i+1=j ∨ (i+1=n ∧ j=0)
def CycleAdj(n i j:ℕ):Prop:=Step n i j ∨ Step n j i
theorem distinct {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n){i j:ℕ}(gap:i<j)(inside:j<p.length):
 p.getVert i≠p.getVert j:=by
 intro same
 have off:i+(j-i)=j:=by omega
 have last:(p.drop i).getVert (j-i)=p.getVert i:=by rw[drop_getVert,off,same]
 let a:=((p.drop i).take (j-i)).copy rfl last
 let b:=(p.take i).append ((p.drop j).copy same.symm rfl)
 have la:a.length=j-i:=by simp[a,inf_eq_left.mpr (show j-i≤ p.length-i by omega)]
 have lb:b.length=i+(p.length-j):=by simp[b,inf_eq_left.mpr (show i≤ p.length by omega)]
 rcases ho with ⟨q,hq⟩
 by_cases od:Odd (j-i)
 · have le:=hm _ ⟨la ▸ od,_,a,rfl⟩;omega
 · obtain ⟨k,hk⟩:=Nat.not_odd_iff_even.mp od
   have bOdd:Odd b.length:=⟨q-k,by omega⟩
   have le:=hm _ ⟨bOdd,_,b,rfl⟩;omega
theorem closedEmbedding {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n):
 ∃e:Fin p.length ↪ V,∀i j,G.Adj (e i) (e j) ↔ CycleAdj p.length i.val j.val:=by
 let e:Fin p.length ↪ V:=⟨fun i=>p.getVert i.val,by
   intro i j h;apply Fin.ext
   rcases lt_trichotomy i.val j.val with a|a|a
   · exact (distinct G p ho hm a j.isLt h).elim
   · exact a
   · exact (distinct G p ho hm a i.isLt h.symm).elim⟩
 refine ⟨e,fun i j=>?_⟩
 change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ _
 have forward(i j:Fin p.length)(a:Step p.length i.val j.val):G.Adj (p.getVert i.val) (p.getVert j.val):=by
   rcases a with a|⟨a,b⟩
   · exact a ▸ p.adj_getVert_succ i.isLt
   · have ed:=p.adj_getVert_succ i.isLt
     rw[a,p.getVert_length]at ed;simpa only[b,p.getVert_zero] using ed
 constructor
 · intro h
   by_contra no
   have short(i j:Fin p.length)(lt:i.val<j.val)(ea:G.Adj (p.getVert i.val) (p.getVert j.val))
    (notf:¬Step p.length i.val j.val)(notb:¬Step p.length j.val i.val):False:=by
     unfold Step at notf notb;push Not at notf notb
     exact noChord G p ho hm (by omega:i.val+1<j.val) j.isLt.le (by omega) ea
   rcases lt_trichotomy i.val j.val with a|a|a
   · exact short i j a h (fun f=>no (Or.inl f)) (fun b=>no (Or.inr b))
   · exact G.irrefl (a ▸ h)
   · exact short j i a h.symm (fun b=>no (Or.inr b)) (fun f=>no (Or.inl f))
 · rintro (f|b)
   · exact forward i j f
   · exact (forward j i b).symm
end ErdosShortestOdd

namespace ErdosSparseInertia
open Finset Matrix QuadraticMap
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem qeval (A:Matrix V V ℝ)(x:V→ℝ):A.toQuadraticForm' x=x ⬝ᵥ A *ᵥ x:=by
 rw[Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toLinearMap₂'_apply']
theorem negative_eigenvalue_count (A:Matrix V V ℝ)(h:A.IsHermitian):
 sigNeg A.toQuadraticForm'={i|h.eigenvalues i<0}.ncard:=by
 let U:Matrix V V ℝ:=h.eigenvectorUnitary
 have starU:star U=U.transpose:=Matrix.conjTranspose_eq_transpose_of_trivial U
 have inv1:Uᵀ*U=1:=by rw[←starU];exact Unitary.coe_star_mul_self h.eigenvectorUnitary
 have inv2:U*Uᵀ=1:=by rw[←starU];exact Unitary.coe_mul_star_self h.eigenvectorUnitary
 let isom:(V→ℝ)≃ₗ[ℝ](V→ℝ):=LinearEquiv.ofLinearMap U.mulVecLin Uᵀ.mulVecLin
   (by rw[←Matrix.mulVecLin_mul,inv2];simp) (by rw[←Matrix.mulVecLin_mul,inv1];simp)
 have diag:Uᵀ*A*U=diagonal h.eigenvalues:=by
   have e:=h.conjStarAlgAut_star_eigenvectorUnitary
   rw[Unitary.conjStarAlgAut_star_apply]at e
   simpa only[←starU,RCLike.ofReal_real_eq_id,Function.id_comp] using e
 let w:=weightedSumSquares ℝ h.eigenvalues
 have ident:w.IsometryEquiv A.toQuadraticForm':=
  {toLinearEquiv:=isom
   map_app':=by
    intro x
    change A.toQuadraticForm' (U*ᵥ x)=w x
    rw[qeval,dotProduct_comm,←dotProduct_transpose_mulVec U x (A*ᵥ (U*ᵥ x)),mulVec_mulVec,mulVec_mulVec,diag]
    unfold w;rw[weightedSumSquares_apply];unfold dotProduct
    apply sum_congr rfl;intro i _
    simp only[Matrix.mulVec_diagonal,smul_eq_mul];ring}
 exact QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨ident.symm⟩
end ErdosSparseInertia

namespace ErdosSparseInertia
open Finset Matrix QuadraticMap
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem countWitness {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)
 (L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))(hn:∀x:Fin k→ℝ,x≠0→ A.toQuadraticForm' (L x)<0):
 k≤{i|h.eigenvalues i<0}.ncard:=by
 rw[←negative_eigenvalue_count]
 have inj:Function.Injective L:=by
   intro x y he
   by_contra ne
   have n:=hn (x-y) (sub_ne_zero.mpr ne)
   rw[map_sub,he,sub_self,map_zero]at n
   exact lt_irrefl _ n
 let B:=LinearEquiv.ofInjective L inj
 have dim:Module.finrank ℝ (LinearMap.range L)=k:=by
   rw[←B.finrank_eq,Module.finrank_pi,Fintype.card_fin]
 have ok:((-A.toQuadraticForm').restrict (LinearMap.range L)).PosDef:=by
  intro x hx;obtain ⟨z,hz⟩:=x.2
  have nz:z≠0:=by
   intro e;rw[e,map_zero]at hz;exact hx (Subtype.ext hz.symm)
  change 0< -A.toQuadraticForm' x.val
  rw[←hz];exact neg_pos.mpr (hn z nz)
 rw[←dim];exact le_sigNeg_of_negDef A.toQuadraticForm' ok
theorem formCongr {k:Type*}[Fintype k][DecidableEq k](A:Matrix V V ℝ)(B:Matrix V k ℝ)(x:k→ℝ):
 A.toQuadraticForm' (B *ᵥ x)=x ⬝ᵥ (Bᵀ*A*B) *ᵥ x:=by
 rw[qeval,dotProduct_comm,←dotProduct_transpose_mulVec B x (A*ᵥ (B*ᵥ x)),mulVec_mulVec,mulVec_mulVec]
theorem countMatrix {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)(B:Matrix V (Fin k) ℝ)
 (hn:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Bᵀ*A*B) *ᵥ x<0):k≤{i|h.eigenvalues i<0}.ncard:=by
 apply countWitness A h B.mulVecLin
 intro x hx;simpa only[Matrix.mulVecLin_apply,formCongr] using hn x hx
end ErdosSparseInertia

namespace ErdosSparseInertia
open Finset Matrix
def pathZ(i j:Fin 10):ℤ:=if i.val+1=j.val ∨ j.val+1=i.val then 1 else 0
def witnessZ(i:Fin 10)(k:Fin 5):ℤ:=if i.val%2=0 then (if i.val/2=k.val then 1 else 0)
 else if k.val ≤ i.val/2 then (if (i.val/2-k.val)%2=0 then -1 else 1) else 0
def P:Matrix (Fin 10) (Fin 10) ℤ:=pathZ
def W:Matrix (Fin 10) (Fin 5) ℤ:=witnessZ
theorem finiteCertificate:W.transpose*P*W=diagonal (fun _:Fin 5=>(-2:ℤ)):=by decide +kernel
def realMat {n m:Type*}(A:Matrix n m ℤ):Matrix n m ℝ:=fun i j=>(A i j:ℝ)
theorem realMul {m n o:Type*}[Fintype n](X:Matrix m n ℤ)(Y:Matrix n o ℤ):realMat (X*Y)=realMat X*realMat Y:=by
 ext i j;simp [realMat,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]
theorem realCert:(realMat W).transpose*realMat P*realMat W=diagonal (fun _:Fin 5=>(-2:ℝ)):=by
 have h:=congrArg realMat finiteCertificate
 rw[realMul,realMul]at h
 change (realMat W).transpose*realMat P*realMat W=realMat (diagonal (fun _:Fin 5=>(-2:ℤ))) at h
 refine h.trans ?_
 ext i j;by_cases eq:i=j <;> simp [realMat,Matrix.diagonal,eq]
variable {V:Type*} [Fintype V] [DecidableEq V]
def columns{n:ℕ}(e:Fin n→ V):Matrix V (Fin n) ℝ:=fun v i=>if v=e i then 1 else 0
theorem principal{n:ℕ}(e:Fin n→ V)(A:Matrix V V ℝ):
 (columns e).transpose*A*columns e=A.submatrix e e:=by
 ext i j;simp [Matrix.mul_apply,columns,Matrix.transpose_apply,mul_ite,ite_mul]
theorem neg2(x:Fin 5→ℝ)(hx:x≠0):x ⬝ᵥ (diagonal (fun _:Fin 5=>(-2:ℝ))) *ᵥ x<0:=by
 have ne:∃i,x i≠0:=by by_contra! h;exact hx (funext h)
 obtain ⟨i,hi⟩:=ne
 have gt:0<∑j,x j^2:=sum_pos' (fun j _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
 have eq:x ⬝ᵥ diagonal (fun _:Fin 5=>(-2:ℝ)) *ᵥ x=(-2)*∑j,x j^2:=by
  unfold dotProduct;rw[mul_sum];apply sum_congr rfl;intro j _
  rw[mulVec_diagonal];ring
 rw[eq];linarith
theorem path10_count(A:Matrix V V ℝ)(h:A.IsHermitian)(e:Fin 10→ V)(ind:A.submatrix e e=realMat P):
 5≤{i|h.eigenvalues i<0}.ncard:=by
 let J:=columns e
 let B:=realMat W
 apply countMatrix A h (J*B)
 intro x hx
 have pc:Jᵀ*A*J=realMat P:=(principal e A).trans ind
 have cert:(J*B)ᵀ*A*(J*B)=diagonal (fun _:Fin 5=>(-2:ℝ)):=by
  have e:=congrArg (fun M=>Bᵀ*M*B) pc
  have t:(J*B)ᵀ*A*(J*B)=Bᵀ*realMat P*B:=by simpa only[Matrix.transpose_mul,Matrix.mul_assoc] using e
  exact t.trans realCert
 rw[cert];exact neg2 x hx
end ErdosSparseInertia



namespace ErdosSparseInertia
open SimpleGraph Matrix ErdosShortestOdd
variable {V:Type*}[Fintype V][DecidableEq V]
theorem boundMinimal(G:SimpleGraph V)[DecidableRel G.Adj]
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤4){v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n):p.length≤9:=by
 by_contra! h
 obtain ⟨k,hk⟩:=ho
 have large:11≤ p.length:=by omega
 let f:Fin 10→ V:=fun i=>p.getVert i.val
 have exactM:(G.adjMatrix ℝ).submatrix f f=realMat P:=by
   ext i j;rw[Matrix.submatrix_apply,SimpleGraph.adjMatrix_apply]
   change (if G.Adj (p.getVert i.val) (p.getVert j.val) then (1:ℝ) else 0)=((pathZ i j:ℤ):ℝ)
   have ee:=subpath G p ⟨k,hk⟩ hm large i j
   unfold pathZ
   by_cases a:i.val+1=j.val ∨ j.val+1=i.val
   · simp only[if_pos a,if_pos (ee.mpr a),Int.cast_one]
   · simp only[if_neg a,if_neg (mt ee.mp a),Int.cast_zero]
 have fifth:=path10_count _ (G.isHermitian_adjMatrix ℝ) f exactM
 omega

def NoFive(G:SimpleGraph V):Prop:=∀a:V,¬∃ b c d e:V,[a,b,c,d,e].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a
omit [Fintype V] in
theorem seven_or_nine(G:SimpleGraph V)(tri:G.CliqueFree 3)(no5:NoFive G){n:ℕ}(ho:Odd n)(hu:n≤9)
 (e:Fin n ↪ V)(edge:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val):n=7 ∨ n=9:=by
 have odd:=ho;obtain ⟨k,hk⟩:=odd
 have ways:n=1 ∨ n=3 ∨ n=5 ∨ n=7 ∨ n=9:=by omega
 rcases ways with rfl|rfl|rfl|b|b
 · exact (G.irrefl ((edge 0 0).mpr (by unfold CycleAdj Step;decide +kernel))).elim
 · exact (tri {e 0,e 1,e 2} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(edge 0 1).mpr (by unfold CycleAdj Step;decide +kernel),(edge 0 2).mpr (by unfold CycleAdj Step;decide +kernel),(edge 1 2).mpr (by unfold CycleAdj Step;decide +kernel)⟩)).elim
 · apply False.elim;apply no5 (e 0)
   refine ⟨e 1,e 2,e 3,e 4,?_,(edge 0 1).mpr (by unfold CycleAdj Step;decide +kernel),(edge 1 2).mpr (by unfold CycleAdj Step;decide +kernel),(edge 2 3).mpr (by unfold CycleAdj Step;decide +kernel),(edge 3 4).mpr (by unfold CycleAdj Step;decide +kernel),(edge 4 0).mpr (by unfold CycleAdj Step;decide +kernel)⟩
   exact List.Nodup.map e.injective (by decide +kernel : ([0,1,2,3,4]:List (Fin 5)).Nodup)
 · exact Or.inl b
 · exact Or.inr b
omit [Fintype V] [DecidableEq V] in
theorem fromBipartite{n:ℕ}(hn:2≤ n)(G:SimpleGraph V)(bip:G.Colorable 2):
 ∃f:V→ Fin n,∀u v,G.Adj u v→ CycleAdj n (f u).val (f v).val:=by
 obtain ⟨q⟩:=bip
 let f:=fun v:V=>(⟨(q v).val,by have b:=(q v).isLt;omega⟩:Fin n)
 refine ⟨f,fun u v ed=>?_⟩
 have h:(q u).val≠(q v).val:=fun he=>q.valid ed (Fin.ext he)
 have a:=(q u).isLt;have b:=(q v).isLt
 change CycleAdj n (q u).val (q v).val
 unfold CycleAdj Step;omega
end ErdosSparseInertia

namespace ErdosOddContacts
open SimpleGraph ErdosShortestOdd
def encode:{n:ℕ}→(Fin n→ Bool)→ℕ
|0,_=>0
|n+1,f=>Nat.bit (f 0) (encode (n:=n) fun i=>f i.succ)
theorem bound{n:ℕ}(f:Fin n→ Bool):encode f<2^n:=by
 induction n with
 | zero=>simp[encode]
 | succ n ih=>rw[encode,Nat.bit_lt_two_pow_succ_iff];exact ih _
theorem recover{n:ℕ}(f:Fin n→ Bool)(i:Fin n):(encode f).testBit i.val=f i:=by
 induction n with
 | zero=>exact i.elim0
 | succ n ih=>
    refine Fin.cases (by rw[encode];exact Nat.testBit_bit_zero _ _) (fun j=>?_) i
    rw[encode,Fin.val_succ,Nat.testBit_bit_succ];exact ih _ j
def Guard(n j c d:ℕ):Prop:=∀a k:Fin n,k.val+j<n→ Odd (k.val+j)→ c.testBit a.val=true→ d.testBit ((a.val+k.val)%n)=true→ False
instance(n j c d:ℕ):Decidable (Guard n j c d):=by unfold Guard;infer_instance
instance(n i j:ℕ):Decidable (CycleAdj n i j):=by unfold CycleAdj Step;infer_instance
variable {V:Type*}(G:SimpleGraph V)[DecidableRel G.Adj]
def number{n:ℕ}(e:Fin n→ V)(u:V):ℕ:=encode (fun t=>decide (G.Adj (e t) u))
theorem bit{n:ℕ}(e:Fin n→ V)(u:V)(t:Fin n):
 (number G e u).testBit t.val=true ↔ G.Adj (e t) u:=by rw[number,recover,decide_eq_true_eq]
def site{n:ℕ}(hn:0<n)(e:Fin n→ V)(i:ℕ):V:=e ⟨i%n,Nat.mod_lt _ hn⟩
theorem fwd{n:ℕ}(hn:0<n)(i:ℕ):Step n (i%n) ((i+1)%n):=by
 have l:=Nat.mod_lt i hn
 by_cases a:i%n+1<n
 · left;rw[←Nat.mod_add_mod i n 1,Nat.mod_eq_of_lt a]
 · right;have eq:i%n+1=n:=by omega
   exact ⟨eq,by rw[←Nat.mod_add_mod i n 1,eq,Nat.mod_self]⟩ 
omit [DecidableRel G.Adj] in
theorem siteAdj{n:ℕ}(hn:0<n)(e:Fin n→ V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)(i:ℕ):
 G.Adj (site hn e i) (site hn e (i+1)):=by
 apply (ed _ _).mpr;exact Or.inl (fwd hn i)
omit [DecidableRel G.Adj] in
def line(f:ℕ→ V)(ed:∀i,G.Adj (f i) (f (i+1)))(s:ℕ) : (k : ℕ) → G.Walk (f s) (f (s+k))
 | 0 => Walk.nil
 | k+1 =>(line f ed s k).concat (ed _)
omit [DecidableRel G.Adj] in
theorem len(f:ℕ→ V)(ed:∀i,G.Adj (f i) (f (i+1)))(s k:ℕ):(line G f ed s k).length=k:=by
 induction k with
 |zero=>rfl
 |succ k ih=>rw[line,SimpleGraph.Walk.length_concat,ih]
theorem siteBit{n:ℕ}(hn:0<n)(e:Fin n→ V)(u:V)(i:ℕ):
 (number G e u).testBit (i%n)=true ↔ G.Adj (site hn e i) u:=bit G e u ⟨_,Nat.mod_lt _ hn⟩
theorem guardOne{n:ℕ}(hn:0<n)(e:Fin n→ V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)
 (minimal:∀k,OddLength G k→ n≤ k)(u:V):Guard n 2 (number G e u) (number G e u):=by
 intro a k lt ho ac bc
 have qa:=((siteBit G hn e u a.val).mp (by rwa[Nat.mod_eq_of_lt a.isLt]))
 have qb:=(siteBit G hn e u (a.val+k.val)).mp bc
 let w:=((line G (site hn e) (siteAdj G hn e ed) a.val k.val).concat qb).concat qa.symm
 have ln:w.length=k.val+2:=by simp[w,len]
 exact (Nat.not_le_of_lt lt) (minimal _ ⟨ho,_,w,ln⟩)
theorem guardTwo{n:ℕ}(hn:0<n)(e:Fin n→ V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)
 (minimal:∀k,OddLength G k→ n≤ k)(u v:V)(uv:G.Adj u v):Guard n 3 (number G e u) (number G e v):=by
 intro a k lt ho ac bc
 have qa:=((siteBit G hn e u a.val).mp (by rwa[Nat.mod_eq_of_lt a.isLt]))
 have qb:=(siteBit G hn e v (a.val+k.val)).mp bc
 let w:=(((line G (site hn e) (siteAdj G hn e ed) a.val k.val).concat qb).concat uv.symm).concat qa.symm
 have ln:w.length=k.val+3:=by simp[w,len]
 exact (Nat.not_le_of_lt lt) (minimal _ ⟨ho,_,w,ln⟩)
end ErdosOddContacts

namespace ErdosSparseInertia
open Finset Matrix
variable {V:Type*}[Fintype V][DecidableEq V]
theorem negativePattern {s:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)(e:Fin s→ V)
 (M:Matrix (Fin s) (Fin s) ℤ)(W:Matrix (Fin s) (Fin 5) ℤ)(d:Fin 5→ℤ)
 (pos:∀i,0<d i)(cert:Wᵀ*M*W=diagonal (fun i=> -d i))(ind:A.submatrix e e=realMat M):
 5≤{i|h.eigenvalues i<0}.ncard:=by
 let J:=columns e
 let B:=realMat W
 have hm:=congrArg realMat cert
 rw[realMul,realMul]at hm
 have hr:Bᵀ*realMat M*B=diagonal (fun i=> -(d i:ℝ)):=by
  refine hm.trans ?_
  ext i j;by_cases eq:i=j <;> simp[realMat,diagonal,eq]
 have pc:Jᵀ*A*J=realMat M:=(principal e A).trans ind
 have eq:(J*B)ᵀ*A*(J*B)=diagonal (fun i=> -(d i:ℝ)):=by
  have t:=congrArg (fun N=>Bᵀ*N*B) pc
  have v:(J*B)ᵀ*A*(J*B)=Bᵀ*realMat M*B:=by simpa only[Matrix.transpose_mul,Matrix.mul_assoc] using t
  exact v.trans hr
 apply countMatrix A h (J*B)
 intro x xne;rw[eq]
 obtain ⟨i,hi⟩:(∃i,x i≠0):=by by_contra! h';exact xne (funext h')
 have p(j):0<(d j:ℝ):=by exact_mod_cast pos j
 have gt:0<∑j,(d j:ℝ)*x j^2:=sum_pos' (fun j _=>mul_nonneg (p j).le (sq_nonneg _)) ⟨i,mem_univ _,mul_pos (p i) (sq_pos_of_ne_zero hi)⟩
 have id:x ⬝ᵥ (diagonal (fun i=> -(d i:ℝ))) *ᵥ x= -(∑j,(d j:ℝ)*x j^2):=by
  unfold dotProduct;rw[←sum_neg_distrib];apply sum_congr rfl;intro j _;rw[mulVec_diagonal];ring
 rw[id];exact neg_neg_of_pos gt
end ErdosSparseInertia

namespace ErdosCyclePattern
open SimpleGraph ErdosSparseInertia ErdosOddContacts ErdosShortestOdd Matrix
def bitZ(m i:ℕ):ℤ:=if m.testBit i then 1 else 0
def pat(n c d:ℕ):Matrix (Fin (n+2)) (Fin (n+2)) ℤ:=fun i j=>
 if i.val<n then
  if j.val<n then (if CycleAdj n i.val j.val then 1 else 0)
  else bitZ (if j.val=n then c else d) i.val
 else if j.val<n then bitZ (if i.val=n then c else d) j.val
 else if i.val=j.val then 0 else 1
def fullMap {n:ℕ}{V:Type*}(e:Fin n→ V)(u v:V)(i:Fin (n+2)):V:=if h:i.val<n then e ⟨i.val,h⟩ else if i.val=n then u else v
def perm(n a:ℕ)(sw:Bool)(i:Fin (n+2)):Fin (n+2):=if h:i.val<n then ⟨(i.val+a)%n,by have:=Nat.mod_lt (i.val+a) (show 0<n by omega);omega⟩ else if sw then if i.val=n then ⟨n+1,by omega⟩ else ⟨n,by omega⟩ else i
variable {V:Type*}
theorem baseEdge(G:SimpleGraph V)[DecidableRel G.Adj]{n:ℕ}(e:Fin n→ V)(u:V)(i:Fin n):
 G.adjMatrix ℝ (e i) u=(bitZ (number G e u) i.val:ℝ):=by
 rw[adjMatrix_apply,bitZ,number,recover];by_cases h:G.Adj (e i) u <;> simp[h]
theorem actual(G:SimpleGraph V)[DecidableRel G.Adj]{n:ℕ}(e:Fin n→ V)
 (ec:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)(u v:V)(uv:G.Adj u v):
 (G.adjMatrix ℝ).submatrix (fullMap e u v) (fullMap e u v)=realMat (pat n (number G e u) (number G e v)):=by
 ext i j;rw[Matrix.submatrix_apply]
 by_cases hi:i.val<n
 · by_cases hj:j.val<n
   · simp only[fullMap,dif_pos hi,dif_pos hj,realMat,pat,if_pos hi,if_pos hj,adjMatrix_apply]
     by_cases yes:CycleAdj n i.val j.val
     · have ed:G.Adj (e ⟨i.val,hi⟩) (e ⟨j.val,hj⟩):=(ec _ _).mpr yes
       rw[if_pos ed,if_pos yes,Int.cast_one]
     · have ed:¬G.Adj (e ⟨i.val,hi⟩) (e ⟨j.val,hj⟩):=mt (ec _ _).mp yes
       rw[if_neg ed,if_neg yes,Int.cast_zero]
   · by_cases z:j.val=n
     · simpa only[fullMap,dif_pos hi,dif_neg hj,realMat,pat,if_pos hi,if_neg hj,if_pos z] using baseEdge G e u ⟨_,hi⟩
     · simpa only[fullMap,dif_pos hi,dif_neg hj,realMat,pat,if_pos hi,if_neg hj,if_neg z] using baseEdge G e v ⟨_,hi⟩
 · by_cases hj:j.val<n
   · by_cases z:i.val=n
     · simpa only[fullMap,dif_neg hi,dif_pos hj,realMat,pat,if_neg hi,if_pos hj,if_pos z,adjMatrix_apply,G.adj_comm u] using baseEdge G e u ⟨_,hj⟩
     · simpa only[fullMap,dif_neg hi,dif_pos hj,realMat,pat,if_neg hi,if_pos hj,if_neg z,adjMatrix_apply,G.adj_comm v] using baseEdge G e v ⟨_,hj⟩
   · by_cases a:i.val=n <;> by_cases b:j.val=n
     · have z:i.val=j.val:=by omega
       simp only[fullMap,dif_neg hi,dif_neg hj,realMat,pat,if_neg hi,if_neg hj,if_pos a,if_pos b,if_pos z,adjMatrix_apply,if_neg G.irrefl,Int.cast_zero]
     · have z:i.val≠j.val:=by omega
       simp only[fullMap,dif_neg hi,dif_neg hj,realMat,pat,if_neg hi,if_neg hj,if_pos a,if_neg b,if_neg z,adjMatrix_apply,if_pos uv,Int.cast_one]
     · have z:i.val≠j.val:=by omega
       simp only[fullMap,dif_neg hi,dif_neg hj,realMat,pat,if_neg hi,if_neg hj,if_neg a,if_pos b,if_neg z,adjMatrix_apply,if_pos uv.symm,Int.cast_one]
     · have z:i.val=j.val:=by omega
       simp only[fullMap,dif_neg hi,dif_neg hj,realMat,pat,if_neg hi,if_neg hj,if_neg a,if_neg b,if_pos z,adjMatrix_apply,if_neg G.irrefl,Int.cast_zero]
end ErdosCyclePattern

namespace ErdosCyclePattern
open Matrix SimpleGraph ErdosSparseInertia ErdosOddContacts ErdosShortestOdd
abbrev Pick:=ℕ→ℕ→ Fin 5×ℕ×Bool
def Fits(n:ℕ)(types:Fin 5→ℕ×ℕ)(pick:Pick)(color:ℕ→ Fin n)(c d:ℕ):Prop:=
 Guard n 3 c d→ Guard n 3 d c→ CycleAdj n (color c).val (color d).val ∨
 let q:=pick c d;let r:=perm n q.2.1 q.2.2
 (pat n c d).submatrix r r=pat n (types q.1).1 (types q.1).2
instance(n:ℕ)(t:Fin 5→ℕ×ℕ)(p:Pick)(h:ℕ→ Fin n)(a b:ℕ):Decidable (Fits n t p h a b):=by unfold Fits;infer_instance
structure Atlas(n:ℕ) where
 allowed:List ℕ
 color:ℕ→ Fin n
 types:Fin 5→ℕ×ℕ
 pick:Pick
 cover:∀c:Fin (2^n),Guard n 2 c.val c.val→ c.val∈allowed
 cells:allowed.all (fun c=>allowed.all (fun d=>decide (Fits n types pick color c d)))=true
 witnesses:∀i:Fin 5,∃W:Matrix (Fin (n+2)) (Fin 5) ℤ,∃d:Fin 5→ℤ,(∀j,0<d j) ∧ Wᵀ*pat n (types i).1 (types i).2*W=diagonal (fun j=> -d j)
variable {V:Type*}[Fintype V][DecidableEq V]
theorem colorGraph{n:ℕ}(hn:0<n)(a:Atlas n)(G:SimpleGraph V)[DecidableRel G.Adj]
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤4)(e:Fin n→ V)
 (ec:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)(mini:∀k,OddLength G k→ n≤ k):
 ∃f:V→ Fin n,∀u v,G.Adj u v→ CycleAdj n (f u).val (f v).val:=by
 let num:=number G e
 have mem(u:V):num u∈a.allowed:=a.cover ⟨num u,bound _⟩ (guardOne G hn e ec mini u)
 refine ⟨fun u=>a.color (num u),?_⟩
 intro u v uv
 have ok:=of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp a.cells) _ (mem u))) _ (mem v))
 obtain good|bad:=ok (guardTwo G hn e ec mini u v uv) (guardTwo G hn e ec mini v u uv.symm)
 · exact good
 · let q:=a.pick (num u) (num v);let r:=perm n q.2.1 q.2.2
   let b:=fullMap e u v
   have h:=actual G e ec u v
   have orig:(G.adjMatrix ℝ).submatrix (b ∘ r) (b ∘ r)=realMat (pat n (a.types q.1).1 (a.types q.1).2):=by
    calc
     _=((G.adjMatrix ℝ).submatrix b b).submatrix r r:=rfl
     _=(realMat (pat n (num u) (num v))).submatrix r r:=congrArg (fun M=>M.submatrix r r) (h uv)
     _=realMat ((pat n (num u) (num v)).submatrix r r):=rfl
     _=_:=congrArg realMat bad
   obtain ⟨W,d,pos,gram⟩:=a.witnesses q.1
   have count:=negativePattern (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ) (b ∘ r) _ W d pos gram orig
   omega
end ErdosCyclePattern

namespace ErdosCycle7Data
open Matrix ErdosOddContacts ErdosShortestOdd ErdosCyclePattern ErdosSparseInertia
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def allowed:List ℕ:=[0,1,2,4,5,8,10,16,20,32,33,40,64,66,80]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def color(m:ℕ):Fin 7:=(#[0,1,2,0,3,1,0,0,4,0,2,0,0,0,0,0,5,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,6,6,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 7))[m]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def types(i:Fin 5):ℕ×ℕ:=(#[(0,0),(0,1),(0,5),(1,8),(1,80)]:Array (ℕ×ℕ))[i.val]?.getD (0,0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def W0:Matrix (Fin 9) (Fin 5) ℤ:=fun i j=>((#[#[1,0,0,2,-1],#[-1,0,0,0,-1],#[0,0,0,-2,1],#[0,1,0,0,1],#[0,-1,0,1,-1],#[0,0,0,-1,-1],#[0,0,0,0,1],#[0,0,1,0,0],#[0,0,-1,0,0]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def d0(i:Fin 5):ℤ:=(#[2,2,2,2,2]:Array ℤ)[i.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem c0:W0ᵀ*pat 7 0 0*W0=diagonal (fun i=> -d0 i):=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem p0:∀i,0<d0 i:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def W1:Matrix (Fin 9) (Fin 5) ℤ:=fun i j=>((#[#[1,0,2,-1,-1],#[-1,0,0,-1,1],#[0,0,-2,1,1],#[0,1,0,1,-1],#[0,-1,1,-1,-1],#[0,0,-1,-1,1],#[0,0,0,1,1],#[0,0,0,0,2],#[0,0,0,0,-2]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def d1(i:Fin 5):ℤ:=(#[2,2,2,2,6]:Array ℤ)[i.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem c1:W1ᵀ*pat 7 0 1*W1=diagonal (fun i=> -d1 i):=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem p1:∀i,0<d1 i:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def W2:Matrix (Fin 9) (Fin 5) ℤ:=fun i j=>((#[#[1,0,2,-1,0],#[-1,0,0,-1,1],#[0,0,-2,1,0],#[0,1,0,1,0],#[0,-1,1,-1,0],#[0,0,-1,-1,0],#[0,0,0,1,0],#[0,0,0,0,1],#[0,0,0,0,-1]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def d2(i:Fin 5):ℤ:=(#[2,2,2,2,2]:Array ℤ)[i.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem c2:W2ᵀ*pat 7 0 5*W2=diagonal (fun i=> -d2 i):=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem p2:∀i,0<d2 i:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def W3:Matrix (Fin 9) (Fin 5) ℤ:=fun i j=>((#[#[1,0,0,-1,1],#[-1,0,0,1,0],#[0,0,1,2,-3],#[0,1,0,-1,0],#[0,-1,0,-2,3],#[0,0,0,1,0],#[0,0,0,0,-3],#[0,0,1,0,1],#[0,0,-1,0,0]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def d3(i:Fin 5):ℤ:=(#[2,2,2,2,4]:Array ℤ)[i.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem c3:W3ᵀ*pat 7 1 8*W3=diagonal (fun i=> -d3 i):=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem p3:∀i,0<d3 i:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def W4:Matrix (Fin 9) (Fin 5) ℤ:=fun i j=>((#[#[1,0,2,-1,2],#[-1,0,0,-1,0],#[0,0,-2,1,-1],#[0,1,0,1,1],#[0,-1,1,-1,0],#[0,0,-1,-1,0],#[0,0,0,1,-1],#[0,0,0,0,2],#[0,0,0,0,-2]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def d4(i:Fin 5):ℤ:=(#[2,2,2,2,2]:Array ℤ)[i.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem c4:W4ᵀ*pat 7 1 80*W4=diagonal (fun i=> -d4 i):=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem p4:∀i,0<d4 i:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def table:Array (ℕ×ℕ×Fin 5×ℕ×Bool):=#[(0,0,0,0,false),(0,2,1,1,false),(0,4,1,2,false),(0,8,1,3,false),(0,10,2,1,false),(0,16,1,4,false),(0,20,2,2,false),(0,40,2,3,false),(0,64,1,6,false),(0,66,2,6,false),(0,80,2,4,false),(1,8,3,0,false),(1,16,3,4,true),(1,80,4,0,false),(2,0,1,1,true),(2,16,3,1,false),(2,32,3,5,true),(2,33,4,1,false),(4,0,1,2,true),(4,32,3,2,false),(4,64,3,6,true),(4,66,4,2,false),(5,8,4,3,true),(8,0,1,3,true),(8,1,3,0,true),(8,5,4,3,false),(8,64,3,3,false),(10,0,2,1,true),(10,16,4,4,true),(16,0,1,4,true),(16,1,3,4,false),(16,2,3,1,true),(16,10,4,4,false),(20,0,2,2,true),(20,32,4,5,true),(32,2,3,5,false),(32,4,3,2,true),(32,20,4,5,false),(33,2,4,1,true),(40,0,2,3,true),(40,64,4,6,true),(64,0,1,6,true),(64,4,3,6,false),(64,8,3,3,true),(64,40,4,6,false),(66,0,2,6,true),(66,4,4,2,true),(80,0,2,4,true),(80,1,4,0,true)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def pick(c d:ℕ):Fin 5×ℕ×Bool:=((table.find? fun t=>t.1==c && t.2.1==d).map fun t=>t.2.2).getD (0,0,false)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem cover:∀c:Fin (2^7),Guard 7 2 c.val c.val→ c.val∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem cells:allowed.all (fun c=>allowed.all (fun d=>decide (Fits 7 types pick color c d)))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem witnesses:∀i:Fin 5,∃W:Matrix (Fin (7+2)) (Fin 5) ℤ,∃d:Fin 5→ℤ,(∀j,0<d j) ∧ Wᵀ*pat 7 (types i).1 (types i).2*W=diagonal (fun j=> -d j):=by
 intro i;fin_cases i
 · exact ⟨W0,d0,p0,c0⟩
 · exact ⟨W1,d1,p1,c1⟩
 · exact ⟨W2,d2,p2,c2⟩
 · exact ⟨W3,d3,p3,c3⟩
 · exact ⟨W4,d4,p4,c4⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def atlas:Atlas 7:=⟨allowed,color,types,pick,cover,cells,witnesses⟩
end ErdosCycle7Data

namespace ErdosCycle9Data
open Matrix ErdosOddContacts ErdosShortestOdd ErdosCyclePattern ErdosSparseInertia
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def allowed:List ℕ:=[0,1,2,4,5,8,10,16,20,32,40,64,80,128,129,160,256,258,320]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def color(m:ℕ):Fin 9:=(#[0,1,2,0,3,1,0,0,4,0,2,0,0,0,0,0,5,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 9))[m]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def types(i:Fin 5):ℕ×ℕ:=(#[(0,0),(0,1),(0,5),(1,8),(1,320)]:Array (ℕ×ℕ))[i.val]?.getD (0,0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def table:Array (ℕ×ℕ×Fin 5×ℕ×Bool):=#[(0,0,0,0,false),(0,2,1,1,false),(0,4,1,2,false),(0,8,1,3,false),(0,10,2,1,false),(0,16,1,4,false),(0,20,2,2,false),(0,32,1,5,false),(0,40,2,3,false),(0,64,1,6,false),(0,80,2,4,false),(0,160,2,5,false),(0,256,1,8,false),(0,258,2,8,false),(0,320,2,6,false),(1,8,3,0,false),(1,64,3,6,true),(1,320,4,0,false),(2,0,1,1,true),(2,16,3,1,false),(2,128,3,7,true),(2,129,4,1,false),(4,0,1,2,true),(4,32,3,2,false),(4,256,3,8,true),(4,258,4,2,false),(5,8,4,3,true),(8,0,1,3,true),(8,1,3,0,true),(8,5,4,3,false),(8,64,3,3,false),(10,0,2,1,true),(10,16,4,4,true),(16,0,1,4,true),(16,2,3,1,true),(16,10,4,4,false),(16,128,3,4,false),(20,0,2,2,true),(20,32,4,5,true),(32,0,1,5,true),(32,4,3,2,true),(32,20,4,5,false),(32,256,3,5,false),(40,0,2,3,true),(40,64,4,6,true),(64,0,1,6,true),(64,1,3,6,false),(64,8,3,3,true),(64,40,4,6,false),(80,0,2,4,true),(80,128,4,7,true),(128,2,3,7,false),(128,16,3,4,true),(128,80,4,7,false),(129,2,4,1,true),(160,0,2,5,true),(160,256,4,8,true),(256,0,1,8,true),(256,4,3,8,false),(256,32,3,5,true),(256,160,4,8,false),(258,0,2,8,true),(258,4,4,2,true),(320,0,2,6,true),(320,1,4,0,true)]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def pick(c d:ℕ):Fin 5×ℕ×Bool:=((table.find? fun t=>t.1==c && t.2.1==d).map fun t=>t.2.2).getD (0,0,false)
end ErdosCycle9Data

namespace ErdosCycle9Data
open Matrix ErdosOddContacts ErdosShortestOdd ErdosCyclePattern ErdosSparseInertia
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block0:∀k:Fin 16,Guard 9 2 (0+k.val) (0+k.val)→(0+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block1:∀k:Fin 16,Guard 9 2 (16+k.val) (16+k.val)→(16+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block2:∀k:Fin 16,Guard 9 2 (32+k.val) (32+k.val)→(32+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block3:∀k:Fin 16,Guard 9 2 (48+k.val) (48+k.val)→(48+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block4:∀k:Fin 16,Guard 9 2 (64+k.val) (64+k.val)→(64+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block5:∀k:Fin 16,Guard 9 2 (80+k.val) (80+k.val)→(80+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block6:∀k:Fin 16,Guard 9 2 (96+k.val) (96+k.val)→(96+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block7:∀k:Fin 16,Guard 9 2 (112+k.val) (112+k.val)→(112+k.val)∈allowed:=by decide +kernel
end ErdosCycle9Data

namespace ErdosCycle9Data
open Matrix ErdosOddContacts ErdosShortestOdd ErdosCyclePattern ErdosSparseInertia
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block8:∀k:Fin 16,Guard 9 2 (128+k.val) (128+k.val)→(128+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block9:∀k:Fin 16,Guard 9 2 (144+k.val) (144+k.val)→(144+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block10:∀k:Fin 16,Guard 9 2 (160+k.val) (160+k.val)→(160+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block11:∀k:Fin 16,Guard 9 2 (176+k.val) (176+k.val)→(176+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block12:∀k:Fin 16,Guard 9 2 (192+k.val) (192+k.val)→(192+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block13:∀k:Fin 16,Guard 9 2 (208+k.val) (208+k.val)→(208+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block14:∀k:Fin 16,Guard 9 2 (224+k.val) (224+k.val)→(224+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block15:∀k:Fin 16,Guard 9 2 (240+k.val) (240+k.val)→(240+k.val)∈allowed:=by decide +kernel
end ErdosCycle9Data

namespace ErdosCycle9Data
open Matrix ErdosOddContacts ErdosShortestOdd ErdosCyclePattern ErdosSparseInertia
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block16:∀k:Fin 16,Guard 9 2 (256+k.val) (256+k.val)→(256+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block17:∀k:Fin 16,Guard 9 2 (272+k.val) (272+k.val)→(272+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block18:∀k:Fin 16,Guard 9 2 (288+k.val) (288+k.val)→(288+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block19:∀k:Fin 16,Guard 9 2 (304+k.val) (304+k.val)→(304+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block20:∀k:Fin 16,Guard 9 2 (320+k.val) (320+k.val)→(320+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block21:∀k:Fin 16,Guard 9 2 (336+k.val) (336+k.val)→(336+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block22:∀k:Fin 16,Guard 9 2 (352+k.val) (352+k.val)→(352+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block23:∀k:Fin 16,Guard 9 2 (368+k.val) (368+k.val)→(368+k.val)∈allowed:=by decide +kernel
end ErdosCycle9Data

namespace ErdosCycle9Data
open Matrix ErdosOddContacts ErdosShortestOdd ErdosCyclePattern ErdosSparseInertia
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block24:∀k:Fin 16,Guard 9 2 (384+k.val) (384+k.val)→(384+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block25:∀k:Fin 16,Guard 9 2 (400+k.val) (400+k.val)→(400+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block26:∀k:Fin 16,Guard 9 2 (416+k.val) (416+k.val)→(416+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block27:∀k:Fin 16,Guard 9 2 (432+k.val) (432+k.val)→(432+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block28:∀k:Fin 16,Guard 9 2 (448+k.val) (448+k.val)→(448+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block29:∀k:Fin 16,Guard 9 2 (464+k.val) (464+k.val)→(464+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block30:∀k:Fin 16,Guard 9 2 (480+k.val) (480+k.val)→(480+k.val)∈allowed:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem block31:∀k:Fin 16,Guard 9 2 (496+k.val) (496+k.val)→(496+k.val)∈allowed:=by decide +kernel
end ErdosCycle9Data

namespace ErdosCycle9Data
open Matrix ErdosOddContacts ErdosShortestOdd ErdosCyclePattern ErdosSparseInertia
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem cover:∀c:Fin (2^9),Guard 9 2 c.val c.val→ c.val∈allowed:=by
 intro c
 let k:Fin 16:=⟨c.val%16,Nat.mod_lt _ (by decide)⟩
 let j:Fin 32:=⟨c.val/16,by have b:c.val<512:=c.isLt;omega⟩
 have eq:16*j.val+k.val=c.val:=Nat.div_add_mod _ _
 rw[←eq]
 clear eq
 generalize j=t
 fin_cases t
 · exact block0 k
 · exact block1 k
 · exact block2 k
 · exact block3 k
 · exact block4 k
 · exact block5 k
 · exact block6 k
 · exact block7 k
 · exact block8 k
 · exact block9 k
 · exact block10 k
 · exact block11 k
 · exact block12 k
 · exact block13 k
 · exact block14 k
 · exact block15 k
 · exact block16 k
 · exact block17 k
 · exact block18 k
 · exact block19 k
 · exact block20 k
 · exact block21 k
 · exact block22 k
 · exact block23 k
 · exact block24 k
 · exact block25 k
 · exact block26 k
 · exact block27 k
 · exact block28 k
 · exact block29 k
 · exact block30 k
 · exact block31 k
end ErdosCycle9Data

namespace ErdosCycle9Data
open Matrix ErdosOddContacts ErdosShortestOdd ErdosCyclePattern ErdosSparseInertia
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row0:allowed.all (fun d=>decide (Fits 9 types pick color 0 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row1:allowed.all (fun d=>decide (Fits 9 types pick color 1 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row2:allowed.all (fun d=>decide (Fits 9 types pick color 2 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row3:allowed.all (fun d=>decide (Fits 9 types pick color 4 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row4:allowed.all (fun d=>decide (Fits 9 types pick color 5 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row5:allowed.all (fun d=>decide (Fits 9 types pick color 8 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row6:allowed.all (fun d=>decide (Fits 9 types pick color 10 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row7:allowed.all (fun d=>decide (Fits 9 types pick color 16 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row8:allowed.all (fun d=>decide (Fits 9 types pick color 20 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row9:allowed.all (fun d=>decide (Fits 9 types pick color 32 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row10:allowed.all (fun d=>decide (Fits 9 types pick color 40 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row11:allowed.all (fun d=>decide (Fits 9 types pick color 64 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row12:allowed.all (fun d=>decide (Fits 9 types pick color 80 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row13:allowed.all (fun d=>decide (Fits 9 types pick color 128 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row14:allowed.all (fun d=>decide (Fits 9 types pick color 129 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row15:allowed.all (fun d=>decide (Fits 9 types pick color 160 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row16:allowed.all (fun d=>decide (Fits 9 types pick color 256 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row17:allowed.all (fun d=>decide (Fits 9 types pick color 258 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row18:allowed.all (fun d=>decide (Fits 9 types pick color 320 d))=true:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem cells:allowed.all (fun c=>allowed.all (fun d=>decide (Fits 9 types pick color c d)))=true:=by
 change ([0,1,2,4,5,8,10,16,20,32,40,64,80,128,129,160,256,258,320]:List ℕ).all (fun c=>allowed.all (fun d=>decide (Fits 9 types pick color c d)))=true
 simp only[List.all_cons,List.all_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,Bool.and_self]
end ErdosCycle9Data

namespace ErdosCycle9Data
open Matrix ErdosOddContacts ErdosShortestOdd ErdosCyclePattern ErdosSparseInertia
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def W0:Matrix (Fin 11) (Fin 5) ℤ:=fun i j=>((#[#[1,0,0,0,1],#[-1,0,0,0,1],#[0,0,0,0,-1],#[0,1,0,0,0],#[0,-1,0,0,0],#[0,0,0,0,-1],#[0,0,1,0,0],#[0,0,-1,0,0],#[0,0,0,0,-1],#[0,0,0,1,0],#[0,0,0,-1,0]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def d0(i:Fin 5):ℤ:=(#[2,2,2,2,2]:Array ℤ)[i.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem c0:W0ᵀ*pat 9 0 0*W0=diagonal (fun i=> -d0 i):=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem p0:∀i,0<d0 i:=by decide +kernel
end ErdosCycle9Data

namespace ErdosCycle9Data
open Matrix ErdosOddContacts ErdosShortestOdd ErdosCyclePattern ErdosSparseInertia
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def W1:Matrix (Fin 11) (Fin 5) ℤ:=fun i j=>((#[#[1,0,0,1,1],#[-1,0,0,1,1],#[0,0,0,-1,-1],#[0,1,0,0,-1],#[0,-1,0,0,1],#[0,0,0,-1,1],#[0,0,1,0,-1],#[0,0,-1,0,-1],#[0,0,0,-1,1],#[0,0,0,0,2],#[0,0,0,0,-2]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def d1(i:Fin 5):ℤ:=(#[2,2,2,2,10]:Array ℤ)[i.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem c1:W1ᵀ*pat 9 0 1*W1=diagonal (fun i=> -d1 i):=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem p1:∀i,0<d1 i:=by decide +kernel
end ErdosCycle9Data

namespace ErdosCycle9Data
open Matrix ErdosOddContacts ErdosShortestOdd ErdosCyclePattern ErdosSparseInertia
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def W2:Matrix (Fin 11) (Fin 5) ℤ:=fun i j=>((#[#[1,0,0,1,0],#[-1,0,0,1,1],#[0,0,0,-1,0],#[0,1,0,0,0],#[0,-1,0,0,0],#[0,0,0,-1,0],#[0,0,1,0,0],#[0,0,-1,0,0],#[0,0,0,-1,0],#[0,0,0,0,1],#[0,0,0,0,-1]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def d2(i:Fin 5):ℤ:=(#[2,2,2,2,2]:Array ℤ)[i.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem c2:W2ᵀ*pat 9 0 5*W2=diagonal (fun i=> -d2 i):=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem p2:∀i,0<d2 i:=by decide +kernel
end ErdosCycle9Data

namespace ErdosCycle9Data
open Matrix ErdosOddContacts ErdosShortestOdd ErdosCyclePattern ErdosSparseInertia
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def W3:Matrix (Fin 11) (Fin 5) ℤ:=fun i j=>((#[#[1,0,0,0,1],#[-1,0,0,0,-1],#[0,0,0,1,-4],#[0,1,0,0,0],#[0,-1,0,0,2],#[0,0,0,0,-2],#[0,0,1,0,0],#[0,0,-1,0,0],#[0,0,0,0,-2],#[0,0,0,1,0],#[0,0,0,-1,0]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def d3(i:Fin 5):ℤ:=(#[2,2,2,2,6]:Array ℤ)[i.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem c3:W3ᵀ*pat 9 1 8*W3=diagonal (fun i=> -d3 i):=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem p3:∀i,0<d3 i:=by decide +kernel
end ErdosCycle9Data

namespace ErdosCycle9Data
open Matrix ErdosOddContacts ErdosShortestOdd ErdosCyclePattern ErdosSparseInertia
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def W4:Matrix (Fin 11) (Fin 5) ℤ:=fun i j=>((#[#[1,0,0,0,-4],#[-1,0,0,0,-1],#[0,0,0,1,-5],#[0,1,0,0,1],#[0,-1,0,0,-4],#[0,0,0,1,-10],#[0,0,1,0,6],#[0,0,-1,0,8],#[0,0,0,0,-8],#[0,0,0,1,0],#[0,0,0,-1,0]]:Array (Array ℤ))[i.val]?.getD #[])[j.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def d4(i:Fin 5):ℤ:=(#[2,2,2,2,8]:Array ℤ)[i.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem c4:W4ᵀ*pat 9 1 320*W4=diagonal (fun i=> -d4 i):=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem p4:∀i,0<d4 i:=by decide +kernel
end ErdosCycle9Data

namespace ErdosCycle9Data
open Matrix ErdosOddContacts ErdosShortestOdd ErdosCyclePattern ErdosSparseInertia
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem witnesses:∀i:Fin 5,∃W:Matrix (Fin (9+2)) (Fin 5) ℤ,∃d:Fin 5→ℤ,(∀j,0<d j) ∧ Wᵀ*pat 9 (types i).1 (types i).2*W=diagonal (fun j=> -d j):=by
 intro i;fin_cases i
 · exact ⟨W0,d0,p0,c0⟩
 · exact ⟨W1,d1,p1,c1⟩
 · exact ⟨W2,d2,p2,c2⟩
 · exact ⟨W3,d3,p3,c3⟩
 · exact ⟨W4,d4,p4,c4⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def atlas:Atlas 9:=⟨allowed,color,types,pick,cover,cells,witnesses⟩
end ErdosCycle9Data

namespace ErdosSparseInertia
open SimpleGraph ErdosShortestOdd ErdosCyclePattern
variable {V:Type}[Fintype V][DecidableEq V]
def IntoCycle(G:SimpleGraph V)(n:ℕ):Prop:=∃f:V→ Fin n,∀u v,G.Adj u v→ CycleAdj n (f u).val (f v).val
def HasCycle(G:SimpleGraph V)(n:ℕ):Prop:=∃e:Fin n ↪ V,∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val
theorem classifyCycles(G:SimpleGraph V)[DecidableRel G.Adj](cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤4)
 (tri:G.CliqueFree 3)(no5:NoFive G):(HasCycle G 7 ∧ IntoCycle G 7) ∨ IntoCycle G 9:=by
 by_cases bi:G.Colorable 2
 · exact Or.inr (fromBipartite (by decide:2≤9) G bi)
 obtain ⟨v,p,ho,hm⟩:=existsMinimal G bi
 have hu:=boundMinimal G cap p ho hm
 obtain ⟨e,ec⟩:=closedEmbedding G p ho hm
 have cases{n:ℕ}(e:Fin n ↪ V)(edge:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)
  (mini:∀k,OddLength G k→ n≤ k)(ways:n=7 ∨ n=9):(HasCycle G 7 ∧ IntoCycle G 7) ∨ IntoCycle G 9:=by
  rcases ways with rfl|rfl
  · exact Or.inl ⟨⟨e,edge⟩,colorGraph (by decide) ErdosCycle7Data.atlas G cap e edge mini⟩
  · exact Or.inr (colorGraph (by decide) ErdosCycle9Data.atlas G cap e edge mini)
 exact cases e ec hm (seven_or_nine G tri no5 ho hu e ec)
end ErdosSparseInertia

namespace ErdosSparseInertia
open ErdosShortestOdd SimpleGraph
theorem rel7:∀i j:Fin 7,CycleAdj 7 i.val j.val ↔ (cycleGraph 7).Adj i j:=by
 unfold CycleAdj Step;decide +kernel
theorem rel9:∀i j:Fin 9,CycleAdj 9 i.val j.val ↔ (cycleGraph 9).Adj i j:=by
 unfold CycleAdj Step;decide +kernel
theorem nativeClassification{V:Type}[Fintype V][DecidableEq V](H:SimpleGraph V)[DecidableRel H.Adj]
 (tri:H.CliqueFree 3)(no5:NoFive H)(cap:{i|(H.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤4):
 (Nonempty (cycleGraph 7 ↪g H) ∧ Nonempty (H →g cycleGraph 7)) ∨ Nonempty (H →g cycleGraph 9):=by
 obtain ⟨⟨e,ec⟩,f,fm⟩|⟨f,fm⟩:=classifyCycles H cap tri no5
 · exact Or.inl ⟨⟨⟨e,fun {i j}=>(ec i j).trans (rel7 i j)⟩⟩,⟨⟨f,fun {u v} uv=>(rel7 _ _).mp (fm u v uv)⟩⟩⟩
 · exact Or.inr ⟨⟨f,fun {u v} uv=>(rel9 _ _).mp (fm u v uv)⟩⟩
end ErdosSparseInertia
end Erdos128OddIndexFour

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H1_R1.H1 :=by
 intro V _ _ H _ tri no5 cap
 exact Erdos128OddIndexFour.ErdosSparseInertia.nativeClassification H tri no5 cap
