import OMAReductions.R_Erdos128_erdos_128_R2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
/-
# Negative-inertia host reduction for the sparse-half problem

The finite sparse-half inequality for all triangle-free graphs of negative
adjacency inertia at most four implies it for every graph that merely maps
homomorphically to one of them, in any finite order. Missing and repeated
fibres, disconnected hosts, missing graph edges, odd orders and unbounded
blow-up multiplicities are all allowed. The homomorphic preimage itself may
have arbitrarily many negative eigenvalues (already true for disjoint edges).

The key is to apply spectral compression to the full adjacency pullback along
an arbitrary vertex map, which need not be injective. Once the source has
been completed to that pullback, the negative eigencount cannot exceed its
host's; deleting any of its edges can only lower the induced cost of the same
integer half. Thus H3 rules out *all* finite low-inertia triangle-free targets,
not just a bound on the counterexample's own eigenvalues. H1 isolates inertia
at most three and H2 isolates exactly four.

Context: J. Núñez Gallego-Albertos, 'Spectral inertia, linear balance, and
structural restrictions on minimal counterexamples', for related small-inertia
results. Parent low-degree core and finite counting inequalities: @iskamag.
No claim of a solution of unrestricted Erdős #128 or of mathematical priority.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H3_R5
open SimpleGraph Finset
section Transfer
variable {V : Type*} [Fintype V] [DecidableEq V]

open Finset Matrix QuadraticMap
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


open Finset Matrix QuadraticMap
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


open Finset Matrix QuadraticMap SimpleGraph
variable {U:Type*}[Fintype U][DecidableEq U]
theorem basisFor(A:Matrix U U ℝ):
 ∃W:Matrix U (Fin (sigNeg A.toQuadraticForm')) ℝ,∀x:Fin (sigNeg A.toQuadraticForm')→ℝ,x≠0 →
 x ⬝ᵥ (Wᵀ*A*W) *ᵥ x<0:=by
 classical
 obtain ⟨S,dim,neg⟩:=exists_finrank_eq_sigNeg_and_negDef A.toQuadraticForm'
 let T:=(Fin (sigNeg A.toQuadraticForm')→ℝ)
 let E:T≃ₗ[ℝ]S:=LinearEquiv.ofFinrankEq _ _ (by dsimp only[T];rw[Module.finrank_pi,Fintype.card_fin];exact dim.symm)
 let L:T→ₗ[ℝ](U→ℝ):=S.subtype.comp E.toLinearMap
 refine ⟨LinearMap.toMatrix' L,fun x nz=>?_⟩
 rw[←formCongr,LinearMap.toMatrix'_mulVec]
 have pos:=neg (E x) (by exact fun eq=>nz (E.injective (eq.trans E.map_zero.symm)))
 change 0< -A.toQuadraticForm' (E x).val at pos
 exact neg_pos.mp pos
theorem compression(A:Matrix V V ℝ)(h:A.IsHermitian)(e:U→ V):
 sigNeg (A.submatrix e e).toQuadraticForm'≤{i|h.eigenvalues i<0}.ncard:=by
 classical
 let T:Matrix V U ℝ:=fun v j=>if v=e j then 1 else 0
 have cp:Tᵀ*A*T=A.submatrix e e:=by
  ext i j
  change (∑k:V,(∑l:V,(if l=e i then (1:ℝ) else 0)*A l k)*(if k=e j then 1 else 0))=A (e i) (e j)
  simp [mul_ite,ite_mul]
 obtain ⟨W,ng⟩:=basisFor (A.submatrix e e)
 apply countMatrix A h (T*W)
 intro x nz
 have eq:(T*W)ᵀ*A*(T*W)=Wᵀ*(A.submatrix e e)*W:=by
  calc
   _=Wᵀ*(Tᵀ*A*T)*W:=by simp only[Matrix.transpose_mul,Matrix.mul_assoc]
   _=Wᵀ*(A.submatrix e e)*W:=congrArg (fun M:Matrix U U ℝ=>Wᵀ*M*W) cp
 rw[eq];exact ng x nz

theorem pullback_count {U:Type*}[Fintype U][DecidableEq U](J:SimpleGraph V)[DecidableRel J.Adj]
 (f:U→ V)[DecidableRel (J.comap f).Adj]:
 {i|((J.comap f).isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard ≤
 {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard:=by
 rw[←negative_eigenvalue_count]
 have eq:(J.comap f).adjMatrix ℝ=(J.adjMatrix ℝ).submatrix f f:=by
  ext i j;rw[Matrix.submatrix_apply];simp only[adjMatrix_apply]
  by_cases a:J.Adj (f i) (f j)
  · rw[if_pos a,if_pos (show (J.comap f).Adj i j from a)]
  · rw[if_neg a,if_neg (show ¬(J.comap f).Adj i j from a)]
 rw[eq];exact compression _ (J.isHermitian_adjMatrix ℝ) f

theorem host_transfer {U W:Type}[Fintype U][Fintype W][DecidableEq U][DecidableEq W]
 (G:SimpleGraph U)(J:SimpleGraph W)[DecidableRel J.Adj](f:G →g J)(tj:J.CliqueFree 3)
 (k:ℕ)(bound:{i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ k)
 (rule:∀(L:SimpleGraph U)[DecidableRel L.Adj],L.CliqueFree 3 →
    {i|(L.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ k →
    ∃T:Finset U,T.card=Fintype.card U/2 ∧ 50*(L.induce (T:Set U)).edgeSet.ncard≤(Fintype.card U)^2):
 ∃T:Finset U,T.card=Fintype.card U/2 ∧ 50*(G.induce (T:Set U)).edgeSet.ncard≤(Fintype.card U)^2:=by
 classical
 let L:=J.comap (f:U→ W)
 have tr:L.CliqueFree 3:=by
  intro t ht;obtain ⟨i,j,k,a,b,d,_⟩:=is3Clique_iff.mp ht
  exact tj {f i,f j,f k} (is3Clique_triple_iff.mpr ⟨a,b,d⟩)
 have small:{i|(L.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ k:=
  (pullback_count J (f:U→ W)).trans bound
 obtain ⟨T,sz,pay⟩:=rule L tr small
 have inc:G.induce (T:Set U)≤ L.induce (T:Set U):=fun _ _ ed=>f.map_rel ed
 have le:=Set.ncard_le_ncard (edgeSet_mono inc)
 exact ⟨T,sz,by omega⟩

end Transfer
def H1 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
 G.CliqueFree 3 → {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 3 →
 ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
 50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
 G.CliqueFree 3 → {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard = 4 →
 ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
 50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    12 ≤ Fintype.card V →
    73 * Fintype.card V ^ 2 < 800 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →

    (∀ (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
      J.CliqueFree 3 → {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 4 →
      IsEmpty (G →g J)) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2.H3 := by
 intro small four residual V _ G order lo hi indep square pent pair degree bad tri
 classical
 have allhost (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj]
  (tj:J.CliqueFree 3)(cap:{i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤4):IsEmpty (G →g J):=by
   constructor;intro f
   obtain ⟨T,sz,pay⟩:=host_transfer G J f tj 4 cap (by
    intro L _ tr b
    by_cases smallL:{i|(L.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤3
    · exact small V L tr smallL
    · exact four V L tr (by omega))
   have above:=bad (T:Set V) (by rw[Set.ncard_coe_finset,sz];omega)
   omega
 exact residual V G order lo hi indep square pent pair degree allhost bad tri

end OMA.R_Erdos128_erdos_128_R2_H3_R5
