import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Shift weight from the anchor vertex to the same-color vertex with no neighbors in the anchor neighborhood. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
 (B : Set V) (v z : V) (k : ℚ),
 let P := G.neighborSet v
 let Q := G.neighborSet z
 let D : Fin 4 → Set V := ![B,P,Q,(P∪Q∪B)ᶜ]
 let b : ℚ := (D 0).ncard
 let p : ℚ := P.ncard
 let m : ℚ := (∑ x∈(D 0).toFinset,#((D 1).toFinset.filter (G.Adj x)) : ℕ)
 G.IsIndepSet B → G.IsIndepSet P → Disjoint B P →
 v ∈ B → z ∈ B → z ≠ v → Disjoint P (G.neighborSet z) →
 0 ≤ k/2-p → k/2-p ≤ b →
 (∀ w:V→ℚ,(∀ a,0≤w a∧w a≤1) → (↑(Fintype.card V/2):ℚ)≤∑ a,w a →
 k^2<25*∑ a,∑ y,if G.Adj a y then w a*w y else 0) →
 (↑(Fintype.card V/2):ℚ) ≤ k/2 →
 k^2*b<50*((k/2-p)*m-min (k/2-p) (b+p-k/2)*p)

def H2 : Prop :=
 ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj]
 (c:G.Coloring (Fin 3)) (u v:V),
 let n:=Fintype.card V;let e:=G.edgeSet.ncard;let N:=G.neighborSet
 let d x:=(N x).ncard;let E X:=(G.induce X).edgeSet.ncard
 let R:=Set.univ \ (N u∪N v)
 ∀ g:Fin 5→R,let x i:=(g i).1;let z:=x 0
 let B i:={a | c a=i};let A:=N v∪N z
 let D:Fin 4→Set V:=![B (c v),N v,N z,(A∪B (c v))ᶜ]
 let M i j:ℚ:=((∑ a∈(D i).toFinset,#((D j).toFinset.filter (G.Adj a)) : ℕ) : ℚ)
 let k:ℚ:=n;let b:ℚ:=(D 0).ncard;let p:ℚ:=d v;let q:ℚ:=d z;let r:ℚ:=(D 3).ncard
 let l:=b+p-k/2;let t:=M 3 3/2+M 2 3
 G.CliqueFree 3 → G.Adj u v → d u≤d v → 3*n^2<25*e → 8*e≤n^2 → 4*e≤n*(d u+d v) →
 (∀ a y,G.Adj a y → d a+d y≤d u+d v) → d u+d v+R.ncard=n → n≤2*R.ncard →
 n^2<50*E R → 200*E R<9*n^2 → (∀ a,10*d a<3*n) → (∀ i,4*n<13*(B i).ncard) →
 (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
 (∀ a y,¬G.Adj a y → 2*(N a∪N y).ncard<n) →
 (∀ i,G.Adj (x i) (x (i+1))) → Function.Injective g → (∀ a,#(univ.filter fun i=>G.Adj a (x i))≤2) →
 (∀ (a:R) i,G.Adj (x (i-1)) a.1 → G.Adj (x (i+1)) a.1 → d a.1≤d (x i)) →
 (∀ i,4*d (x i)≤n) → c z=c v → c (x 1)=c u → c (x 3)=c u →
 c (x 2)=c (x 4) → c (x 2)≠c u → c (x 2)≠c v →
 (∀ w:V→ℚ,(∀ a,0≤w a∧w a≤1) → (↑(n/2):ℚ)≤∑ a,w a →
 k^2<25*∑ a,∑ y,if G.Adj a y then w a*w y else 0) →
 (∀ i,n<2*(d u+(B i).ncard)) → Disjoint (N v) (N z) →
 2*(p+q)<k → 178*k<325*(b+p) → 2*(b+q)<k → 26*q<5*k →
 b+p+q+r=k → (∀ i j,M i j=M j i) → (∀ i:Fin 3,M i.castSucc i.castSucc=0) →
 2*M 3 3≤r^2 → M 3 3=2*(E (D 3):ℚ) →
 (∑ i,∑ j,M i j)=2*(e:ℚ) → (∑ j,M 1 j)≤(d u:ℚ)*p →
 (∀ i,10*(∑ j,M i j)≤3*k*(D i).ncard) →
 k^2*b<50*(M 1 2*b+(k/2-p-q)*(M 0 1+M 0 2)) →
 k^2<50*(t+l*(k/2-p)) →
 k^2*p<50*(t*p+l*((d u:ℚ)*p-M 0 1)) →
 k^2*(b+p)<50*(t*(b+p)+l*((e:ℚ)-t-M 0 1)) →
 (∀ w:Fin 4→ℚ,(∀ i,0≤w i∧w i≤1) → k/2≤∑ i,w i*(D i).ncard →
 k^2<25*∑ i,∑ j,M i j*w i*w j) →
 k^2*b<50*((k/2-p)*M 0 1-min (k/2-p) l*p) →
 ∃ T:Set V,n≤2*T.ncard+1∧50*E T≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro shift residual V _ G _ c u v n e N d E R g x z B A D M
    k b p q r l t htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c h2u h2v
    hcut hroom hdisj hsmall hcover hshort hq hmass hsym hzero hcap hcore htotal
    hp hrows hanchor hcomp hcoupled hbudget hcuts
  classical
  have hB : G.IsIndepSet (B (c v)) :=
    fun _ ha _ hy _ hadj => c.valid hadj (ha.trans hy.symm)
  have hBP : Disjoint (B (c v)) (N v) :=
    Set.disjoint_left.mpr fun _ ha hadj => c.valid hadj ha.symm
  have hzv : z ≠ v := by
    intro eq
    have hz : z ∈ R := (g 0).2
    exact hz.2 (Or.inl (eq ▸ huv))
  have pad (K Bc Pv Qz : ℚ) (hK : 0 ≤ K) (hQz : 0 ≤ Qz)
      (hS : 2*(Pv+Qz)<K) (hC : 178*K<325*(Bc+Pv)) :
      0 ≤ K/2-Pv ∧ K/2-Pv ≤ Bc := by
    constructor <;> linarith only [hK, hQz, hS, hC]
  obtain ⟨hpad,hpad'⟩ := pad k b p q (Nat.cast_nonneg _) (Nat.cast_nonneg _) hsmall hcover
  have floorHalf (N : ℕ) : (↑(N/2):ℚ) ≤ (N:ℚ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℚ)<2)).2
    exact_mod_cast Nat.div_mul_le_self N 2
  refine residual V G c u v g htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c h2u h2v
    hcut hroom hdisj hsmall hcover hshort hq hmass hsym hzero hcap hcore htotal
    hp hrows hanchor hcomp hcoupled hbudget hcuts ?_
  exact shift V G (B (c v)) v z k hB
    (G.isIndepSet_neighborSet_of_triangleFree htri v) hBP rfl h0 hzv hdisj
    hpad hpad' hcut (floorHalf n)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
