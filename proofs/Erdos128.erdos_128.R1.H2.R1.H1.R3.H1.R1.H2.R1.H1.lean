import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1
import Mathlib
/-
# An inertia-saturated shortest odd cycle is a retract
Let C be any shortest odd cycle in a finite triangle-free graph G. If the adjacency matrix
of G has no more negative eigenvalues (with multiplicity) than that of C, there is a graph
homomorphism G→ C fixing every vertex of this particular cycle. This holds for every odd
length g≥5, without connectivity, regularity, or any upper bound on the negative inertia.
For C_(2m+1), the doubled inverse of its adjacency matrix is an explicit integral cyclic
array. Shorter odd walks classify cycle contacts as empty, a singleton, or the two neighbours
of a cycle vertex. Spectral saturation makes the Schur remainder positive semidefinite,
hence empty contacts are isolated and equal double contacts are cyclic twins. The inverse
entry at distance three is −1/2: an edge joining singleton contacts at that separation
would yield a remainder entry 3/2, but the diagonal entries have magnitude 1/2. This
excludes the only obstruction to the uniform map assigning singleton i to its successor.
Related context: Fang Duan, Discrete Mathematics 347:113997 (ordinary girth, not odd girth);
Bedenknecht–Mota–Reiher–Schacht, arXiv:1609.05712 (numerical bounds for generalized
Andrásfai models). No first-solve claim; not the unrestricted sparse-half conjecture.
-/

namespace Erdos128Relative
namespace ErdosShortestOdd
open SimpleGraph SimpleGraph.Walk
variable {V:Type*}(G:SimpleGraph V)
def OddLength(n:ℕ):Prop:=Odd n ∧ ∃v:V,∃p:G.Walk v v,p.length=n
end ErdosShortestOdd

namespace ErdosShortestOdd
open SimpleGraph SimpleGraph.Walk
variable {V:Type*}(G:SimpleGraph V)
def Step(n i j:ℕ):Prop:=i+1=j ∨ (i+1=n ∧ j=0)
def CycleAdj(n i j:ℕ):Prop:=Step n i j ∨ Step n j i
end ErdosShortestOdd

namespace ErdosEveryOddCycle
def S{n:ℕ}(hn:0<n)(i:Fin n):Fin n:=if h:i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,hn⟩
def P{n:ℕ}(hn:0<n)(i:Fin n):Fin n:=if h:i.val=0 then ⟨n-1,by omega⟩ else ⟨i.val-1,by have :=i.isLt;omega⟩
theorem sv{n:ℕ}(hn:0<n)(i:Fin n):(S hn i).val=if i.val+1<n then i.val+1 else 0:=by
 unfold S;split <;> simp_all
theorem pv{n:ℕ}(hn:0<n)(i:Fin n):(P hn i).val=if i.val=0 then n-1 else i.val-1:=by
 unfold P;split <;> simp_all
def dist(n i j:ℕ):ℕ:=if i≤ j then j-i else n+j-i
end ErdosEveryOddCycle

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

namespace ErdosCycleContactsGeneral
open ErdosEveryOddCycle ErdosShortestOdd ErdosOddContacts
theorem dlt{n i j:ℕ}(hi:i<n)(hj:j<n):ErdosEveryOddCycle.dist n i j<n:=by unfold ErdosEveryOddCycle.dist;split_ifs <;> omega
theorem travel{n i j:ℕ}(hi:i<n)(hj:j<n):(i+ErdosEveryOddCycle.dist n i j)%n=j:=by
 unfold ErdosEveryOddCycle.dist;split_ifs with h
 · rw[show i+(j-i)=j by omega,Nat.mod_eq_of_lt hj]
 · rw[show i+(n+j-i)=n+j by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hj]
theorem bound{n d a b i j:ℕ}(hi:i<n)(hj:j<n)(g:Guard n d a b)(x:a.testBit i=true)(y:b.testBit j=true)
 (o:(ErdosEveryOddCycle.dist n i j+d)%2=1):n≤ ErdosEveryOddCycle.dist n i j+d:=by
 by_contra! h
 apply g ⟨i,hi⟩ ⟨ErdosEveryOddCycle.dist n i j,dlt hi hj⟩ h (Nat.odd_iff.mpr o) x
 simpa only[travel hi hj] using y
def R(n q i j:ℕ):Prop:=i+q=j ∨ j+q=i ∨ i+q=n+j ∨ j+q=n+i
theorem two{m a i j:ℕ}(hi:i<2*m+1)(hj:j<2*m+1)(ne:i≠j)(g:Guard (2*m+1) 2 a a)
 (x:a.testBit i=true)(y:a.testBit j=true):R (2*m+1) 2 i j:=by
 have p:=bound hi hj g x y;have q:=bound hj hi g y x
 unfold R ErdosEveryOddCycle.dist at *;split_ifs at * <;> omega
theorem oneOrThree{m a b i j:ℕ}(hi:i<2*m+1)(hj:j<2*m+1)(g:Guard (2*m+1) 3 a b)(g':Guard (2*m+1) 3 b a)
 (x:a.testBit i=true)(y:b.testBit j=true):R (2*m+1) 1 i j ∨ R (2*m+1) 3 i j:=by
 have p:=bound hi hj g x y;have q:=bound hj hi g' y x
 unfold R ErdosEveryOddCycle.dist at *;split_ifs at * <;> omega
theorem noneThree{m a b c:ℕ}(hm:2≤ m)(ha:a<2*m+1)(hb:b<2*m+1)(hc:c<2*m+1)
 (ab:R (2*m+1) 2 a b)(bc:R (2*m+1) 2 b c)(ca:R (2*m+1) 2 c a):False:=by
 unfold R at *;omega
theorem symm(n q i j:ℕ):R n q i j → R n q j i:=by unfold R;tauto
theorem r1{n i j:ℕ}(hi:i<n)(hj:j<n):R n 1 i j ↔ CycleAdj n i j:=by unfold R CycleAdj Step;omega
theorem centre{m i j:ℕ}(h:2≤ m)(hi:i<2*m+1)(hj:j<2*m+1)(e:R (2*m+1) 2 i j):
 ∃k:Fin (2*m+1),∀z:Fin (2*m+1),CycleAdj (2*m+1) z.val k.val ↔ z.val=i ∨ z.val=j:=by
 have step{a b:ℕ}(ha:a<2*m+1)(hb:b<2*m+1)(off:a+2=b ∨ a+2=2*m+1+b):
  ∃k:Fin (2*m+1),∀z:Fin (2*m+1),CycleAdj (2*m+1) z.val k.val ↔ z.val=a ∨ z.val=b:=by
  let k:=if a+1<2*m+1 then a+1 else 0
  have hk:k<2*m+1:=by dsimp only[k];split_ifs <;> omega
  refine ⟨⟨k,hk⟩,fun z=>?_⟩
  change CycleAdj (2*m+1) z.val k ↔ z.val=a ∨ z.val=b
  have hz:=z.isLt
  unfold CycleAdj Step
  by_cases u:a+1<2*m+1
  · have kw:k=a+1:=if_pos u;rw[kw];omega
  · have kw:k=0:=if_neg u;rw[kw];omega
 unfold R at e;rcases e with q|q|q|q
 · exact step hi hj (Or.inl q)
 · simpa only[or_comm] using step hj hi (Or.inl q)
 · exact step hi hj (Or.inr q)
 · simpa only[or_comm] using step hj hi (Or.inr q)
theorem shapes{m a:ℕ}(hm:2≤ m)(g:Guard (2*m+1) 2 a a):
 (∀i:Fin (2*m+1),a.testBit i.val=false) ∨ (∃i:Fin (2*m+1),∀j:Fin (2*m+1),a.testBit j.val=true ↔ j=i) ∨
 (∃k:Fin (2*m+1),∀j:Fin (2*m+1),a.testBit j.val=true ↔ CycleAdj (2*m+1) j.val k.val):=by
 classical
 by_cases has:∃i:Fin (2*m+1),a.testBit i.val=true
 · obtain ⟨i,hi⟩:=has
   by_cases another:∃j:Fin (2*m+1),j≠i ∧ a.testBit j.val=true
   · obtain ⟨j,ne,hj⟩:=another
     have ij:=two i.isLt j.isLt (fun h=>ne (Fin.ext h.symm)) g hi hj
     obtain ⟨k,cen⟩:=centre hm i.isLt j.isLt ij
     refine Or.inr (Or.inr ⟨k,fun t=>?_⟩);rw[cen]
     constructor
     · intro hit;by_contra! out
       have jt:=two j.isLt t.isLt (Ne.symm out.2) g hj hit
       have ti:=two t.isLt i.isLt out.1 g hit hi
       exact noneThree hm i.isLt j.isLt t.isLt ij jt ti
     · rintro (eq|eq)
       · exact Fin.ext eq ▸ hi
       · exact Fin.ext eq ▸ hj
   · refine Or.inr (Or.inl ⟨i,fun j=>⟨fun h=>?_,fun e=>e ▸ hi⟩⟩);by_contra ne;exact another ⟨j,ne,h⟩
 · refine Or.inl (fun i=>?_);cases h:a.testBit i.val <;> simp_all
end ErdosCycleContactsGeneral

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
variable {V:Type*}[Fintype V][DecidableEq V]
omit [DecidableEq V] in
theorem symmForm(A:Matrix V V ℝ)(h:A.IsHermitian)(x y:V→ℝ):
 x ⬝ᵥ A *ᵥ y=y ⬝ᵥ A *ᵥ x:=by
 simpa only[←Matrix.conjTranspose_eq_transpose_of_trivial,h.eq] using dotProduct_transpose_mulVec A x y
def extend {k:ℕ}(L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))(y:V→ℝ):
 (Fin (k+1)→ℝ)→ₗ[ℝ](V→ℝ) where
 toFun u:=u 0 • y+L (fun i=>u i.succ)
 map_add' u v:=by
  change (u 0+v 0) • y+L ((fun i=>u i.succ)+(fun i=>v i.succ))=_
  rw[add_smul,map_add];abel
 map_smul' r u:=by
  change (r*u 0) • y+L (r • (fun i=>u i.succ))=r • (u 0 • y+L (fun i=>u i.succ))
  rw[mul_smul,map_smul,smul_add]
theorem saturated {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)
 (cap:{i|h.eigenvalues i<0}.ncard≤ k)(L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))
 (neg:∀x:Fin k→ℝ,x≠0→ A.toQuadraticForm' (L x)<0)(y:V→ℝ)(orth:∀x,(L x) ⬝ᵥ A *ᵥ y=0):0≤ y ⬝ᵥ A *ᵥ y:=by
 by_contra! ny
 suffices lower:k+1≤{i|h.eigenvalues i<0}.ncard by omega
 apply countWitness A h (extend L y)
 intro u nz
 let v:Fin k→ℝ:=fun i=>u i.succ
 change A.toQuadraticForm' (u 0 • y+L v)<0
 rw[qeval,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,dotProduct_smul,
    dotProduct_smul,smul_dotProduct,orth,symmForm A h y (L v),orth]
 simp only[smul_eq_mul,mul_zero,zero_add,add_zero]
 by_cases zv:v=0
 · have nu:u 0≠0:=by
    intro e;apply nz;funext i;refine Fin.cases (by simpa using e) (fun j=>?_) i
    exact congrFun zv j
   rw[zv,map_zero,zero_dotProduct,add_zero]
   nlinarith only[mul_neg_of_pos_of_neg (sq_pos_of_ne_zero nu) ny]
 · have ng:=neg v zv;rw[qeval]at ng
   nlinarith only[ng,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u 0)) ny.le]
variable {m:Type*}[Fintype m][DecidableEq m]
theorem schurPSD {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)(T:Matrix V m ℝ)
 (K:Matrix m m ℝ)(inv:(Tᵀ*A*T)*K=1)(W:Matrix m (Fin k) ℝ)
 (neg:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0)
 (cap:{i|h.eigenvalues i<0}.ncard≤ k)(x:V→ℝ):
 0≤ x ⬝ᵥ (A-A*T*K*Tᵀ*A) *ᵥ x:=by
 let P:Matrix V V ℝ:=1-T*K*Tᵀ*A
 have ort:Tᵀ*A*P=0:=by
  unfold P;rw[Matrix.mul_sub,Matrix.mul_one]
  have v:(Tᵀ*A)*(T*K*Tᵀ*A)=((Tᵀ*A*T)*K)*(Tᵀ*A):=by simp only[Matrix.mul_assoc]
  rw[v,inv,Matrix.one_mul,sub_self]
 have full:A*P=A-A*T*K*Tᵀ*A:=by unfold P;rw[Matrix.mul_sub,Matrix.mul_one];simp only[Matrix.mul_assoc]
 have pt:Pᵀ*A*P=A*P:=by
  change (1-T*K*Tᵀ*A)ᵀ*A*P=A*P
  rw[Matrix.transpose_sub,Matrix.transpose_one,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul]
  have z:(T*K*Tᵀ*A)ᵀ*A*P=0:=by
    simp only[Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
     _=(Aᵀ*T*Kᵀ)*(Tᵀ*A*P):=by simp only[Matrix.mul_assoc]
     _=0:=by rw[ort,Matrix.mul_zero]
  rw[z,sub_zero]
 have nw:∀u:Fin k→ℝ,u≠0→ A.toQuadraticForm' ((T*W).mulVecLin u)<0:=by
  intro u un;rw[Matrix.mulVecLin_apply,formCongr]
  simpa only[Matrix.transpose_mul,Matrix.mul_assoc] using neg u un
 have ow:∀u,(T*W).mulVecLin u ⬝ᵥ A *ᵥ (P *ᵥ x)=0:=by
  intro u
  rw[Matrix.mulVecLin_apply,dotProduct_comm,←dotProduct_transpose_mulVec (T*W) u,
     mulVec_mulVec,mulVec_mulVec,Matrix.transpose_mul]
  have z:Wᵀ*Tᵀ*A*P=0:=by rw[show Wᵀ*Tᵀ*A*P=Wᵀ*(Tᵀ*A*P) by simp only[Matrix.mul_assoc],ort,Matrix.mul_zero]
  rw[z,Matrix.zero_mulVec,dotProduct_zero]
 have ok:=saturated A h cap _ nw _ ow
 rw[←qeval,formCongr,pt,full]at ok
 exact ok
end ErdosSparseInertia

namespace SchurTwins
open Finset
variable {V : Type*} [Fintype V]
noncomputable def form (K:V→ V→ℝ) (x y:V→ℝ) := ∑i,∑j,x i*K i j*y j
private lemma left (K:V→ V→ℝ) (x y z:V→ℝ) (r:ℝ) :
  form K (fun i=>x i+r*y i) z=form K x z+r*form K y z:=by
  unfold form
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro j _;ring
private lemma symmetric (K:V→ V→ℝ) (h:∀i j,K i j=K j i) (x y:V→ℝ):
  form K x y=form K y x:=by
  unfold form;rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;rw [h j i];ring
private lemma right (K:V→ V→ℝ) (h:∀i j,K i j=K j i) (x y z:V→ℝ) (r:ℝ):
  form K z (fun i=>x i+r*y i)=form K z x+r*form K z y:=by
  rw [symmetric K h z _,left,symmetric K h x z,symmetric K h y z]
theorem null_orthogonal (K:V→ V→ℝ) (hs:∀i j,K i j=K j i)
  (pos:∀x,0≤ form K x x) (x y:V→ℝ) (hn:form K x x=0):form K x y=0:=by
  by_contra hnz
  let r:= -(form K y y+1)/(2*form K x y)
  have he:0≤ form K (fun i=>y i+r*x i) (fun i=>y i+r*x i):=pos _
  rw [left,right _ hs,right _ hs,hn,symmetric K hs y x] at he
  have no:2*form K x y≠0:=mul_ne_zero (by norm_num) hnz
  have hr:r*(2*form K x y)= -(form K y y+1):=div_mul_cancel₀ _ no
  nlinarith only [he,hr]
noncomputable def point [DecidableEq V] (i j:V):ℝ:=if i=j then 1 else 0
private lemma on_points [DecidableEq V] (K:V→ V→ℝ) (i j:V):form K (point i) (point j)=K i j:=by
  unfold form point
  simp [ite_mul,mul_ite]
theorem duplicate (K:V→ V→ℝ) (hs:∀i j,K i j=K j i) (pos:∀x,0≤ form K x x)
    (u v:V) (h1:K u u=K u v) (h2:K u v=K v v):∀w,K u w=K v w:=by
  classical
  let z:= fun i=>point u i+(-1:ℝ)*point v i
  have hz:form K z z=0:=by
    dsimp [z];rw [left,right _ hs,right _ hs]
    simp only [on_points];rw [hs v u,h1,h2];ring
  intro w
  have e:=null_orthogonal K hs pos z (point w) hz
  dsimp [z] at e;rw [left,on_points,on_points] at e;linarith
/-- `P (c i) (c j)` can be the contact block `cᵢᵀ B⁻¹ cⱼ`. No rank hypothesis is
needed beyond semidefiniteness of its remainder. -/
theorem contact_twins {T:Type*} (A:V→ V→ℝ) (c:V→ T) (P:T→ T→ℝ)
    (s:∀i j,A i j-P (c i) (c j)=A j i-P (c j) (c i))
    (positive:∀x,0≤ form (fun i j=>A i j-P (c i) (c j)) x x)
    (u v:V) (h:c u=c v) (a:A u u=0) (b:A u v=0) (d:A v v=0):∀w,A u w=A v w:=by
  let K:=fun i j=>A i j-P (c i) (c j)
  have one:K u u=K u v:=by simp [K,h,a,b]
  have two:K u v=K v v:=by simp [K,h,b,d]
  intro w
  have eq:=duplicate K s positive u v one two w
  dsimp [K] at eq;rw [h] at eq;linarith
end SchurTwins

namespace ErdosSparseInertia
open Matrix Finset
def realMat {n m:Type*}(A:Matrix n m ℤ):Matrix n m ℝ:=fun i j=>(A i j:ℝ)
theorem realMul {m n o:Type*}[Fintype n](X:Matrix m n ℤ)(Y:Matrix n o ℤ):realMat (X*Y)=realMat X*realMat Y:=by
 ext i j;simp [realMat,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]
variable {V:Type*} [Fintype V] [DecidableEq V]
def columns{n:ℕ}(e:Fin n→ V):Matrix V (Fin n) ℝ:=fun v i=>if v=e i then 1 else 0
theorem principal{n:ℕ}(e:Fin n→ V)(A:Matrix V V ℝ):
 (columns e).transpose*A*columns e=A.submatrix e e:=by
 ext i j;simp [Matrix.mul_apply,columns,Matrix.transpose_apply,mul_ite,ite_mul]
end ErdosSparseInertia

namespace ErdosSparseInertia
open Matrix Finset SimpleGraph
theorem rowsMul{a b d:Type*}[Fintype b](M:Matrix a b ℝ)(N:Matrix b d ℝ){u v:a}
 (same:M u=M v):(M*N) u=(M*N) v:=by
 funext w
 exact congrArg (fun x:b→ℝ=>x ⬝ᵥ fun j=>N j w) same
theorem dotted{a:Type*}[Fintype a](M:Matrix a a ℝ)(x y:a→ℝ):
 SchurTwins.form M x y=x ⬝ᵥ M *ᵥ y:=by
 unfold SchurTwins.form dotProduct mulVec
 apply sum_congr rfl;intro i _
 change ∑j,x i*M i j*y j=x i*(∑j,M i j*y j)
 rw[mul_sum];simp only[mul_assoc]
variable {a b:Type*}[Fintype a][DecidableEq a][Fintype b][DecidableEq b]
theorem spectralTwins{k:ℕ}(A:Matrix a a ℝ)(h:A.IsHermitian)(T:Matrix a b ℝ)
 (K:Matrix b b ℝ)(ks:Kᵀ=K)(inv:(Tᵀ*A*T)*K=1)(W:Matrix b (Fin k) ℝ)
 (neg:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0)
 (cap:{i|h.eigenvalues i<0}.ncard≤ k)(u v:a)(same:(A*T) u=(A*T) v)
 (zu:A u u=0)(zuv:A u v=0)(zv:A v v=0):A u=A v:=by
 let Q:=A*T*K*Tᵀ*A
 have atp:Aᵀ=A:=by rw[←Matrix.conjTranspose_eq_transpose_of_trivial,h.eq]
 have qtp:Qᵀ=Q:=by dsimp[Q];simp only[Matrix.transpose_mul,Matrix.transpose_transpose,ks,atp,Matrix.mul_assoc]
 have qs(i j:a):Q i j=Q j i:=congrFun (congrFun qtp j) i
 have asy(i j:a):A i j=A j i:=congrFun (congrFun atp j) i
 have qr:Q u=Q v:=rowsMul _ _ (rowsMul _ _ (rowsMul _ _ same))
 have ps(x:a→ℝ):0≤ SchurTwins.form (A-Q) x x:=by
  rw[dotted];exact schurPSD A h T K inv W neg cap x
 have ss(i j:a):(A-Q) i j=(A-Q) j i:=by change A i j-Q i j=A j i-Q j i;rw[asy i j,qs i j]
 have a0:(A-Q) u u=(A-Q) u v:=by change A u u-Q u u=A u v-Q u v;rw[zu,zuv,congrFun qr u,qs v u]
 have a1:(A-Q) u v=(A-Q) v v:=by change A u v-Q u v=A v v-Q v v;rw[zuv,zv,congrFun qr v]
 have fold:=SchurTwins.duplicate (A-Q) ss ps u v a0 a1
 funext w
 have e:=fold w;change A u w-Q u w=A v w-Q v w at e
 rw[congrFun qr w] at e;linarith

theorem gateContacts{n:ℕ}(G:SimpleGraph a)[DecidableRel G.Adj](e:Fin n→ a)(u v:a)
 (ct:∀j,G.Adj u (e j) ↔ G.Adj v (e j)):
 ((G.adjMatrix ℝ)*columns e) u=((G.adjMatrix ℝ)*columns e) v:=by
 funext j
 simp only[Matrix.mul_apply,columns,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,SimpleGraph.adjMatrix_apply]
 by_cases h:G.Adj u (e j)
 · simp only[if_pos h,if_pos ((ct j).mp h)]
 · simp only[if_neg h,if_neg (mt (ct j).mpr h)]

theorem graphContactTwins{n k:ℕ}(G:SimpleGraph a)[DecidableRel G.Adj](e:Fin n→ a)(K:Matrix (Fin n) (Fin n) ℝ)
 (ks:Kᵀ=K)(inv:((columns e)ᵀ*(G.adjMatrix ℝ)*columns e)*K=1)(W:Matrix (Fin n) (Fin k) ℝ)
 (negative:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*((columns e)ᵀ*(G.adjMatrix ℝ)*columns e)*W) *ᵥ x<0)
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ k)(u v:a)
 (ct:∀j,G.Adj u (e j) ↔ G.Adj v (e j))(uv:¬G.Adj u v):∀w,G.Adj u w ↔ G.Adj v w:=by
 have h:=spectralTwins (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ) (columns e) K ks inv W negative cap u v (gateContacts G e u v ct) (by simp) (by simp[SimpleGraph.adjMatrix_apply,uv]) (by simp)
 intro w;have eq:=congrFun h w
 by_cases a:G.Adj u w <;> by_cases b:G.Adj v w <;> simp_all [SimpleGraph.adjMatrix_apply]
end ErdosSparseInertia

namespace ErdosSparseInertia
open Finset Matrix SimpleGraph ErdosOddContacts
variable {a b d:Type*}[Fintype a][DecidableEq a][Fintype b][DecidableEq b]
omit [Fintype a] [DecidableEq a] [DecidableEq b] in
theorem zeroRowMul(M:Matrix a b ℝ)(N:Matrix b d ℝ)(u:a)(zero:∀j,M u j=0):∀q,(M*N) u q=0:=by
 intro q;simp [Matrix.mul_apply,zero]
theorem pointEval(K:Matrix a a ℝ)(u v:a):SchurTwins.form K (SchurTwins.point u) (SchurTwins.point v)=K u v:=by
 unfold SchurTwins.form SchurTwins.point;simp [ite_mul,mul_ite]
theorem spectralEmpty{k:ℕ}(A:Matrix a a ℝ)(h:A.IsHermitian)(T:Matrix a b ℝ)
 (K:Matrix b b ℝ)(ks:Kᵀ=K)(inv:(Tᵀ*A*T)*K=1)(W:Matrix b (Fin k) ℝ)
 (neg:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0)
 (cap:{i|h.eigenvalues i<0}.ncard≤ k)(u:a)(zero:∀j,(A*T) u j=0)(zu:A u u=0):∀w,A u w=0:=by
 let Q:=A*T*K*Tᵀ*A
 have qr:∀w,Q u w=0:=zeroRowMul _ _ _ (zeroRowMul _ _ _ (zeroRowMul _ _ _ zero))
 have atp:Aᵀ=A:=by rw[←Matrix.conjTranspose_eq_transpose_of_trivial,h.eq]
 have qtp:Qᵀ=Q:=by dsimp[Q];simp only[Matrix.transpose_mul,Matrix.transpose_transpose,ks,atp,Matrix.mul_assoc]
 have st:(A-Q)ᵀ=A-Q:=by rw[Matrix.transpose_sub,atp,qtp]
 have sy(i j:a):(A-Q) i j=(A-Q) j i:=congrFun (congrFun st j) i
 have pos(x:a→ℝ):0≤ SchurTwins.form (A-Q) x x:=by rw[dotted];exact schurPSD A h T K inv W neg cap x
 have z0:(A-Q) u u=0:=by change A u u-Q u u=0;rw[zu,qr,sub_zero]
 have hn:=(pointEval (A-Q) u u).trans z0
 intro w
 have z:=SchurTwins.null_orthogonal (A-Q) sy pos (SchurTwins.point u) (SchurTwins.point w) hn
 have z2:=(pointEval (A-Q) u w).symm.trans z
 change A u w-Q u w=0 at z2;rwa[qr,sub_zero]at z2
variable {n k:ℕ} (G:SimpleGraph a)[DecidableRel G.Adj](e:Fin n→ a)
def baseMatrix:Matrix (Fin n) (Fin n) ℝ:=(columns e)ᵀ*(G.adjMatrix ℝ)*columns e
structure Saturated (k:ℕ):Prop where
 witness:∃(K:Matrix (Fin n) (Fin n) ℝ)(W:Matrix (Fin n) (Fin k) ℝ), Kᵀ=K ∧ baseMatrix G e*K=1 ∧
  ∀x:Fin k→ℝ,x≠0 → x ⬝ᵥ (Wᵀ*baseMatrix G e*W) *ᵥ x<0
theorem graphEmptyContact(st:Saturated G e k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ k)
 (u:a)(empty:∀i,¬G.Adj u (e i)):∀w,¬G.Adj u w:=by
 obtain ⟨K,W,ks,inv,neg⟩:=st.witness
 have no(j:Fin n):((G.adjMatrix ℝ)*columns e) u j=0:=by
  simp only[Matrix.mul_apply,columns,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,adjMatrix_apply,if_neg (empty j)]
 have z:=spectralEmpty (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ) (columns e) K ks inv W neg cap u no (by simp)
 intro w edge;have h:=z w;simp [SimpleGraph.adjMatrix_apply,edge]at h
theorem contactFibres(st:Saturated G e k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ k)(tri:G.CliqueFree 3)
 (u v:a)(same:number G e u=number G e v):∀w,G.Adj u w ↔ G.Adj v w:=by
 classical
 have ct(i):G.Adj u (e i) ↔ G.Adj v (e i):=by
  rw[G.adj_comm u,G.adj_comm v,←bit G e u i,←bit G e v i,same]
 by_cases hit:∃i,G.Adj u (e i)
 · obtain ⟨i,ui⟩:=hit
   have uv:¬G.Adj u v:=fun edge=>tri {u,v,e i} (SimpleGraph.is3Clique_triple_iff.mpr ⟨edge,ui,(ct i).mp ui⟩)
   obtain ⟨K,W,ks,inv,neg⟩:=st.witness
   exact graphContactTwins G e K ks inv W neg cap u v ct uv
 · have nu:∀i,¬G.Adj u (e i):=fun i h=>hit ⟨i,h⟩
   have nv:∀i,¬G.Adj v (e i):=fun i h=>nu i ((ct i).mpr h)
   intro w;exact iff_of_false (graphEmptyContact G e st cap u nu w) (graphEmptyContact G e st cap v nv w)
end ErdosSparseInertia

namespace ErdosRelativeInertia
open Finset Matrix QuadraticMap ErdosSparseInertia
variable {n:ℕ}
theorem negativeBasis(A:Matrix (Fin n) (Fin n) ℝ):
 ∃W:Matrix (Fin n) (Fin (sigNeg A.toQuadraticForm')) ℝ,∀x:Fin (sigNeg A.toQuadraticForm')→ℝ,x≠0 →
 x ⬝ᵥ (Wᵀ*A*W) *ᵥ x<0:=by
 classical
 obtain ⟨U,dim,neg⟩:=exists_finrank_eq_sigNeg_and_negDef A.toQuadraticForm'
 let T:=(Fin (sigNeg A.toQuadraticForm')→ℝ)
 let E:T≃ₗ[ℝ]U:=LinearEquiv.ofFinrankEq _ _ (by dsimp only[T];rw[Module.finrank_pi,Fintype.card_fin];exact dim.symm)
 let L:T→ₗ[ℝ](Fin n→ℝ):=U.subtype.comp E.toLinearMap
 refine ⟨LinearMap.toMatrix' L,fun x nz=>?_⟩
 rw[←formCongr,LinearMap.toMatrix'_mulVec]
 have pos:=neg (E x) (by exact fun eq=>nz (E.injective (eq.trans E.map_zero.symm)))
 change 0< -A.toQuadraticForm' (E x).val at pos
 exact neg_pos.mp pos
theorem saturated{V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (e:Fin n→ V)(K:Matrix (Fin n) (Fin n) ℝ)(ks:Kᵀ=K)(inv:baseMatrix G e*K=1):
 Saturated G e (sigNeg (baseMatrix G e).toQuadraticForm'):=by
 obtain ⟨W,ng⟩:=negativeBasis (baseMatrix G e);exact ⟨K,W,ks,inv,ng⟩
end ErdosRelativeInertia

namespace ErdosOddCycleInverse
open Finset Matrix ErdosShortestOdd ErdosEveryOddCycle ErdosCycleContactsGeneral ErdosSparseInertia
abbrev Z(m:ℕ):=Fin (2*m+1)
def diagv(m:ℕ):ℤ:=if m%2=0 then 1 else -1
def v(m t:ℕ):ℤ:=if t%4=0 then diagv m else if t%4=1 then 1 else if t%4=2 then -diagv m else -1
def Y(m:ℕ):Matrix (Z m) (Z m) ℤ:=fun i j=>v m (ErdosEveryOddCycle.dist (2*m+1) i.val j.val)
def A(m:ℕ):Matrix (Z m) (Z m) ℤ:=fun i j=>if CycleAdj (2*m+1) i.val j.val then 1 else 0
theorem neighbours{m:ℕ}(i j:Z m):CycleAdj (2*m+1) i.val j.val ↔ j=P (by omega) i ∨ j=S (by omega) i:=by
 simp only[Fin.ext_iff,pv,sv];have hi:=i.isLt;have hj:=j.isLt
 unfold CycleAdj Step;split_ifs <;> omega
theorem differ{m:ℕ}(h:1≤ m)(i:Z m):P (by omega) i≠S (by omega) i:=by
 intro e;have eq:=congrArg Fin.val e;rw[pv,sv]at eq;have hi:=i.isLt;split_ifs at eq <;> omega
theorem dS{m:ℕ}(i j:Z m):ErdosEveryOddCycle.dist (2*m+1) (S (by omega) i).val j.val=
 if ErdosEveryOddCycle.dist (2*m+1) i.val j.val=0 then 2*m else ErdosEveryOddCycle.dist (2*m+1) i.val j.val-1:=by
 rw[sv];have hi:=i.isLt;have hj:=j.isLt;unfold ErdosEveryOddCycle.dist;split_ifs at * <;> omega
theorem dP{m:ℕ}(i j:Z m):ErdosEveryOddCycle.dist (2*m+1) (P (by omega) i).val j.val=
 if ErdosEveryOddCycle.dist (2*m+1) i.val j.val+1<2*m+1 then ErdosEveryOddCycle.dist (2*m+1) i.val j.val+1 else 0:=by
 rw[pv];have hi:=i.isLt;have hj:=j.isLt;unfold ErdosEveryOddCycle.dist;split_ifs at * <;> omega
theorem zero{m:ℕ}(i j:Z m):ErdosEveryOddCycle.dist (2*m+1) i.val j.val=0 ↔ i=j:=by
 simp only[Fin.ext_iff];have hi:=i.isLt;have hj:=j.isLt;unfold ErdosEveryOddCycle.dist;split_ifs <;> omega
theorem symmY(m:ℕ):(Y m)ᵀ=Y m:=by
 ext i j;change v m (ErdosEveryOddCycle.dist (2*m+1) j.val i.val)=v m (ErdosEveryOddCycle.dist (2*m+1) i.val j.val)
 have hi:=i.isLt;have hj:=j.isLt
 unfold v diagv ErdosEveryOddCycle.dist;split_ifs at * <;> omega
theorem inverseValue{m t:ℕ}(hm:1≤ m)(ht:t<2*m+1):
 v m (if t+1<2*m+1 then t+1 else 0)+v m (if t=0 then 2*m else t-1)=if t=0 then 2 else 0:=by
 unfold v diagv;split_ifs at * <;> omega
theorem mulRow{m:ℕ}(h:1≤ m)(i j:Z m):(A m*Y m) i j=Y m (P (by omega) i) j+Y m (S (by omega) i) j:=by
 have form(k:Z m):A m i k=(if k=P (by omega) i then 1 else 0)+(if k=S (by omega) i then 1 else 0):=by
  unfold A;simp only[neighbours];have ne:=differ h i
  by_cases a:k=P (by omega) i <;> by_cases b:k=S (by omega) i <;> simp_all
 rw[Matrix.mul_apply];simp_rw[form,add_mul];simp[sum_add_distrib,ite_mul]
theorem inv(m:ℕ)(hm:1≤ m):A m*Y m=(2:ℤ) • (1:Matrix (Z m) (Z m) ℤ):=by
 ext i j;rw[mulRow hm];change v m (ErdosEveryOddCycle.dist _ _ _)+v m (ErdosEveryOddCycle.dist _ _ _)=_
 rw[dP,dS,inverseValue hm (dlt i.isLt j.isLt)];simp only[zero];by_cases eq:i=j <;> simp[eq]
theorem diag(m:ℕ)(i:Z m):Y m i i=diagv m:=by simp[Y,v,ErdosEveryOddCycle.dist]
theorem three{m:ℕ}(_hm:2≤ m)(i j:Z m)(rel:R (2*m+1) 3 i.val j.val):Y m i j= -1:=by
 have hi:=i.isLt;have hj:=j.isLt
 unfold Y v diagv ErdosEveryOddCycle.dist;unfold R at rel;split_ifs at * <;> omega
end ErdosOddCycleInverse

namespace ErdosSaturatedGram
open Matrix
theorem minor2{b:Type*}[Fintype b](R:Matrix b b ℝ)(ps:R.PosSemidef)(u v:b):
 (R u v)^2≤ R u u*R v v:=by
 let f:Fin 2→ b:=![u,v]
 have h:=((ps.submatrix f).det_nonneg)
 rw[Matrix.det_fin_two]at h
 have sy:R v u=R u v:=by
  have sm:Rᵀ=R:=by rw[←conjTranspose_eq_transpose_of_trivial,ps.isHermitian.eq]
  exact congrFun (congrFun sm u) v
 change 0≤ R u u*R v v-R u v*R v u at h
 rw[sy]at h;linarith only[h,show R u v ^ 2=R u v*R u v by ring]
end ErdosSaturatedGram

namespace ErdosOddSingletonMinor
open Finset Matrix SimpleGraph QuadraticMap ErdosShortestOdd ErdosCycleContactsGeneral ErdosSparseInertia ErdosOddCycleInverse
variable {m:ℕ}
noncomputable def K(m:ℕ):Matrix (Z m) (Z m) ℝ:=(2:ℝ)⁻¹ • realMat (Y m)
theorem kinv(m:ℕ)(hm:1≤ m):(K m)ᵀ=K m ∧ realMat (A m)*K m=1:=by
 have dsc:realMat ((2:ℤ) • (1:Matrix (Z m) (Z m) ℤ))=(2:ℝ) • (1:Matrix (Z m) (Z m) ℝ):=by
  ext i j;by_cases eq:i=j <;> simp [realMat,eq]
 have ce:=congrArg realMat (inv m hm)
 rw[realMul,dsc]at ce
 constructor
 · have dt:(realMat (Y m))ᵀ=realMat (Y m):=congrArg realMat (symmY m)
   rw[K,Matrix.transpose_smul,dt]
 · rw[K,Matrix.mul_smul,ce,smul_smul];norm_num
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
abbrev Labels(e:Z m→ V):Prop:=∀i j,G.Adj (e i) (e j) ↔ CycleAdj (2*m+1) i.val j.val
theorem matrixEq(e:Z m→ V)(ed:Labels G e):baseMatrix G e=realMat (A m):=by
 unfold baseMatrix;rw[principal];ext i j
 simp only[submatrix_apply,adjMatrix_apply,ed i j,realMat,A]
 split_ifs <;> norm_num
abbrev Cap(e:Z m→ V):Prop:={i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ sigNeg (baseMatrix G e).toQuadraticForm'
theorem sat(hm:1≤ m)(e:Z m→ V)(ed:Labels G e):Saturated G e (sigNeg (baseMatrix G e).toQuadraticForm'):=by
 apply ErdosRelativeInertia.saturated G e (K m) (kinv m hm).1
 rw[matrixEq G e ed];exact (kinv m hm).2
noncomputable def remn(e:Z m→ V):Matrix V V ℝ:=
 let X:=G.adjMatrix ℝ;let T:=columns e;X-(X*T)*K m*(X*T)ᵀ
theorem remPS(hm:1≤ m)(e:Z m→ V)(ed:Labels G e)(cap:Cap G e):(remn G e).PosSemidef:=by
 let X:=G.adjMatrix ℝ;let T:=columns e;let Q:=X*T*K m*(X*T)ᵀ
 have atp:Xᵀ=X:=by rw[←conjTranspose_eq_transpose_of_trivial,(G.isHermitian_adjMatrix ℝ).eq]
 have qt:Qᵀ=Q:=by dsimp only[Q];simp only[Matrix.transpose_mul,Matrix.transpose_transpose,(kinv m hm).1,Matrix.mul_assoc]
 apply posSemidef_iff_dotProduct_mulVec.mpr
 constructor
 · change (X-Q)ᴴ=X-Q;rw[conjTranspose_eq_transpose_of_trivial,Matrix.transpose_sub,atp,qt]
 · intro x
   obtain ⟨W,ng⟩:=ErdosRelativeInertia.negativeBasis (baseMatrix G e)
   have iv:(Tᵀ*X*T)*K m=1:=by change baseMatrix G e*K m=1;rw[matrixEq G e ed];exact (kinv m hm).2
   have h:=schurPSD X (G.isHermitian_adjMatrix ℝ) T (K m) iv W ng cap x
   change 0≤(star x) ⬝ᵥ (X-Q) *ᵥ x
   simpa only[Q,←Matrix.mul_assoc,Matrix.transpose_mul,atp,star_trivial] using h
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
def Single(e:Z m→ V)(u:V)(i:Z m):Prop:=∀j,G.Adj (e j) u ↔ j=i
theorem row(e:Z m→ V){u:V}{i:Z m}(s:Single G e u i)(j:Z m):
 ((G.adjMatrix ℝ)*columns e) u j=if j=i then 1 else 0:=by
 simp only[Matrix.mul_apply,columns,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,adjMatrix_apply,G.adj_comm u (e j),s j]
theorem entry(e:Z m→ V){u v:V}{i j:Z m}(su:Single G e u i)(sv:Single G e v j):
 remn G e u v=(G.adjMatrix ℝ) u v-(2:ℝ)⁻¹*(Y m i j:ℤ):=by
 let X:=(G.adjMatrix ℝ)*columns e
 change (G.adjMatrix ℝ) u v-(X*K m*Xᵀ) u v=_
 have ru(q):X u q=(if q=i then 1 else 0):=row G e su q
 have rv(q):X v q=(if q=j then 1 else 0):=row G e sv q
 simp only[Matrix.mul_apply,Matrix.transpose_apply,ru,rv]
 simp[ite_mul,mul_ite,K,realMat]
theorem noThree(hm:2≤ m)(e:Z m→ V)(ed:Labels G e)(cap:Cap G e){u v:V}{i j:Z m}
 (su:Single G e u i)(sv:Single G e v j)(uv:G.Adj u v):¬R (2*m+1) 3 i.val j.val:=by
 intro rel
 have h:=ErdosSaturatedGram.minor2 (remn G e) (remPS G (by omega) e ed cap) u v
 rw[entry G e su sv,entry G e su su,entry G e sv sv,ErdosOddCycleInverse.diag,ErdosOddCycleInverse.diag,three hm i j rel]at h
 simp only[SimpleGraph.adjMatrix_apply,uv,if_true,G.loopless.irrefl,if_false]at h
 unfold diagv at h;split_ifs at h <;> norm_num at h
end ErdosOddSingletonMinor

namespace ErdosOddGirthRetraction
open ErdosShortestOdd ErdosCycleContactsGeneral ErdosSparseInertia ErdosOddCycleInverse ErdosOddSingletonMinor ErdosOddContacts ErdosEveryOddCycle SimpleGraph Matrix
variable {m:ℕ}
abbrev next(i:Z m):Z m:=S (by omega) i
theorem nextAdj(i:Z m):CycleAdj (2*m+1) i.val (next i).val:=by
 rw[show (next i).val=_ from sv (by omega) i];have hi:=i.isLt
 unfold CycleAdj Step;split_ifs <;> omega
theorem nextMap(i j:Z m)(h:CycleAdj (2*m+1) i.val j.val):CycleAdj (2*m+1) (next i).val (next j).val:=by
 change CycleAdj _ (S _ i).val (S _ j).val;rw[sv,sv]
 have hi:=i.isLt;have hj:=j.isLt;unfold CycleAdj Step at *;split_ifs <;> omega
theorem relSymm{n a b:ℕ}:CycleAdj n a b → CycleAdj n b a:=Or.symm
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
def Good(e:Z m→ V)(u:V)(c:Z m):Prop:=
 (∀j,¬G.Adj (e j) u) ∨ (∃i,c=next i ∧ Single G e u i) ∨ (∀j,G.Adj (e j) u ↔ CycleAdj (2*m+1) j.val c.val)
omit [Fintype V] [DecidableEq V] in
theorem existsGood(hm:2≤ m)(e:Z m→ V)(ed:Labels G e)(minimal:∀k,OddLength G k→2*m+1≤ k)(u:V):
 ∃c,Good G e u c:=by
 rcases shapes hm (guardOne G (by omega) e ed minimal u) with no|⟨i,one⟩|⟨i,two⟩
 · refine ⟨0,Or.inl (fun j h=>?_)⟩
   have y:=(bit G e u j).mpr h;rw[no j]at y;contradiction
 · exact ⟨next i,Or.inr (Or.inl ⟨i,rfl,fun j=>(bit G e u j).symm.trans (one j)⟩)⟩
 · exact ⟨i,Or.inr (Or.inr (fun j=>(bit G e u j).symm.trans (two j)))⟩
omit [Fintype V] [DecidableEq V] in
theorem sameNumber(e:Z m→ V)(ed:Labels G e)(u:V)(c:Z m)(dc:∀j,G.Adj (e j) u ↔ CycleAdj (2*m+1) j.val c.val):
 number G e u=number G e (e c):=by
 unfold number;congr 1;funext j
 simp only [dc j,ed j c]
theorem edgeGood(hm:2≤ m)(e:Z m→ V)(ed:Labels G e)(minimal:∀k,OddLength G k→2*m+1≤ k)
 (tri:G.CliqueFree 3)(cap:Cap G e){u v:V}(uv:G.Adj u v){a b:Z m}(ha:Good G e u a)(hb:Good G e v b):
 CycleAdj (2*m+1) a.val b.val:=by
 have st:=sat G (by omega) e ed
 have nonzero(x y:V)(xy:G.Adj x y)(em:∀j,¬G.Adj (e j) x):False:=
  graphEmptyContact G e st cap x (fun j h=>em j h.symm) y xy
 have tw(x:V)(p:Z m)(h:∀j,G.Adj (e j) x ↔ CycleAdj (2*m+1) j.val p.val):
  ∀w,G.Adj x w ↔ G.Adj (e p) w:=contactFibres G e st cap tri x (e p) (sameNumber G e ed x p h)
 rcases ha with em|⟨i,rfl,su⟩|du
 · exact False.elim (nonzero u v uv em)
 · rcases hb with em|⟨j,rfl,sv⟩|dv
   · exact False.elim (nonzero v u uv.symm em)
   · have o:=oneOrThree i.isLt j.isLt (guardTwo G (by omega) e ed minimal u v uv) (guardTwo G (by omega) e ed minimal v u uv.symm)
      ((bit G e u i).mpr ((su i).mpr rfl)) ((bit G e v j).mpr ((sv j).mpr rfl))
     exact nextMap i j ((r1 i.isLt j.isLt).mp (o.resolve_right (noThree G hm e ed cap su sv uv)))
   · have eq:b=i:=(su b).mp (((tw v b dv) u).mp uv.symm)
     rw[eq];exact relSymm (nextAdj i)
 · rcases hb with em|⟨j,rfl,sv⟩|dv
   · exact False.elim (nonzero v u uv.symm em)
   · have eq:a=j:=(sv a).mp (((tw u a du) v).mp uv)
     rw[eq];exact nextAdj j
   · have h:=((tw u a du) v).mp uv
     exact (ed a b).mp ((((tw v b dv) (e a)).mp h.symm).symm)
theorem retract(hm:2≤ m)(e:Z m ↪ V)(ed:Labels G e)(minimal:∀k,OddLength G k→2*m+1≤ k)
 (tri:G.CliqueFree 3)(cap:Cap G e):
 ∃f:V→ Z m,(∀i,f (e i)=i) ∧ ∀u v,G.Adj u v → CycleAdj (2*m+1) (f u).val (f v).val:=by
 classical
 have pick(u:V):∃c,Good G e u c ∧ ∀i,u=e i → c=i:=by
  by_cases inCycle:∃i,u=e i
  · obtain ⟨i,rfl⟩:=inCycle
    exact ⟨i,Or.inr (Or.inr (fun j=>ed j i)),fun _ eq=>e.injective eq⟩
  · obtain ⟨c,h⟩:=existsGood G hm e ed minimal u
    exact ⟨c,h,fun i eq=>False.elim (inCycle ⟨i,eq⟩)⟩
 let f(u:V):=Classical.choose (pick u)
 have hf(u:V):Good G e u (f u) ∧ ∀i,u=e i → f u=i:=Classical.choose_spec (pick u)
 exact ⟨f,fun i=>(hf _).2 i rfl,fun u v uv=>edgeGood G hm e ed minimal tri cap uv (hf u).1 (hf v).1⟩
theorem stdlabels{n:ℕ}(hn:2≤ n)(i j:Fin n):CycleAdj n i.val j.val ↔ (cycleGraph n).Adj i j:=by
 rw[cycleGraph_adj'];unfold CycleAdj Step;have hi:=i.isLt;have hj:=j.isLt
 by_cases a:i≤ j
 · rw[Fin.sub_val_of_le a]
   by_cases b:j≤ i
   · rw[Fin.sub_val_of_le b];change i.val≤ j.val at a;change j.val≤ i.val at b;omega
   · rw[Fin.coe_sub_iff_lt.mpr (lt_of_not_ge b)];change i.val≤ j.val at a;change ¬j.val≤ i.val at b;omega
 · have b:j≤ i:=le_of_not_ge a
   rw[Fin.sub_val_of_le b,Fin.coe_sub_iff_lt.mpr (lt_of_not_ge a)]
   change ¬i.val≤ j.val at a;omega
theorem matrixCycle(hm:1≤ m)(e:Z m→ V)(ed:Labels G e):baseMatrix G e=(cycleGraph (2*m+1)).adjMatrix ℝ:=by
 unfold baseMatrix;rw[principal];ext i j;simp only[submatrix_apply,adjMatrix_apply,ed i j,stdlabels (by omega:2≤2*m+1)]
end ErdosOddGirthRetraction
end Erdos128Relative

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1.H1 :=by
 intro V _ _ G _ m hm tri e minimal cap
 have ed:Erdos128Relative.ErdosOddSingletonMinor.Labels G e.toEmbedding:=fun i j=>e.map_rel_iff.trans (Erdos128Relative.ErdosOddGirthRetraction.stdlabels (by omega) i j).symm
 have bound:Erdos128Relative.ErdosOddSingletonMinor.Cap G e.toEmbedding:=by
  change _≤ sigNeg (Erdos128Relative.ErdosSparseInertia.baseMatrix G e.toEmbedding).toQuadraticForm'
  rw[Erdos128Relative.ErdosOddGirthRetraction.matrixCycle G (by omega) e.toEmbedding ed,Erdos128Relative.ErdosSparseInertia.negative_eigenvalue_count];exact cap
 have minOdd:∀k,Erdos128Relative.ErdosShortestOdd.OddLength G k→2*m+1≤ k:=by
  rintro k ⟨parity,v,w,rfl⟩;exact minimal v w parity
 obtain ⟨f,fix,act⟩:=Erdos128Relative.ErdosOddGirthRetraction.retract G hm e.toEmbedding ed minOdd tri bound
 exact ⟨⟨f,fun {i j} ij=>(Erdos128Relative.ErdosOddGirthRetraction.stdlabels (by omega) (f i) (f j)).mp (act i j ij)⟩,fix⟩
