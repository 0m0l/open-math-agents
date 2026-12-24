import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Combine the two neighborhood row budgets with the anchor cut. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
 ∀ a b j L C Q F m x y u v : ℚ,
 0<a → 0≤j → 0≤x → m+x+u≤C → y+x+v≤Q →
 L+a*(x+u)<a*C → F<b*x+j*(m+y) →
 let s:=max 0 (b-2*j)
 a*F+s*L<a*(s+j)*(C-u)+a*j*(Q-v)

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
 let a:=k/2-p;let l:=b-a;let L:=k^2*b/50+l*p;let t:=M 3 3/2+M 2 3
 let j:=a-q;let s:=max 0 (b-2*j)
 G.CliqueFree 3→G.Adj u v→d u≤d v→ 3*n^2<25*e → 8*e≤n^2 → 4*e≤n*(d u+d v) →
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
 b+p+q+r=k→(∀ i j,M i j=M j i)→ (∀ i:Fin 3,M i.castSucc i.castSucc=0) →
 2*M 3 3≤r^2 → M 3 3=2*(E (D 3):ℚ) →
 (∑ i,∑ j,M i j)=2*(e:ℚ) → (∑ j,M 1 j)≤(d u:ℚ)*p →
 (∀ i,10*(∑ j,M i j)≤3*k*(D i).ncard) →
 a*(k^2*b/50)+s*L<a*(s+j)*((d u:ℚ)*p-M 1 3)+a*j*(3*k*q/10-M 2 3) →
 k^2<50*(t+l*(k/2-p)) →
 L+a*(M 1 2+M 1 3)<a*((d u:ℚ)*p) →
 a*(k^2*p/50)+l*L<a*(t*p+l*((d u:ℚ)*p)) →
 a*(k^2*(b+p)/50)+l*L<a*(t*(b+p)+l*((e:ℚ)-t)) →
 (∀ w:Fin 4→ℚ,(∀ i,0≤w i∧w i≤1) → k/2≤∑ i,w i*(D i).ncard →
 k^2<25*∑ i,∑ j,M i j*w i*w j) →
 ∃ T:Set V,n≤2*T.ncard+1∧50*E T≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro project residual V _ G _ c u v n e N d E R g x z B A D M
    k b p q r a l L t htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c h2u h2v
    hcut hroom hdisj hsmall hcover hshort hq hmass hsym hzero hcap hcore htotal
    hp hrows hanchor hcomp hrowProjected hpCut hbCut hcuts
  classical
  let j : ℚ := a-q
  have hj : 0 ≤ j := by
    change 0 ≤ k/2-p-q
    linarith only [hsmall]
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have ha : 0 < a := by
    change 0 < k/2-p
    linarith only [hsmall, hq0]
  have hx : 0 ≤ M 1 2 := Nat.cast_nonneg _
  have hz1 : M 1 1 = 0 := hzero 1
  have hz2 : M 2 2 = 0 := hzero 2
  have row1 : M 0 1 + M 1 2 + M 1 3 ≤ (d u : ℚ)*p := by
    simpa only [Fin.sum_univ_four, hsym 1 0, hz1, add_zero] using hp
  have row2 : M 0 2 + M 1 2 + M 2 3 ≤ 3*k*q/10 := by
    have h := hrows 2
    rw [Fin.sum_univ_four, hsym 2 0, hsym 2 1, hz2, add_zero] at h
    change 10*(M 0 2 + M 1 2 + M 2 3) ≤ 3*k*q at h
    linarith only [h]
  have cut : k^2*b/50 < b*M 1 2 + j*(M 0 1 + M 0 2) := by
    unfold j a
    linarith only [hanchor]
  have bound := project a b j L ((d u:ℚ)*p) (3*k*q/10) (k^2*b/50)
    (M 0 1) (M 1 2) (M 0 2) (M 1 3) (M 2 3) ha hj hx row1 row2 hrowProjected cut
  exact residual V G c u v g htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c h2u h2v
    hcut hroom hdisj hsmall hcover hshort hq hmass hsym hzero hcap hcore htotal
    hp hrows bound hcomp hrowProjected hpCut hbCut hcuts

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
