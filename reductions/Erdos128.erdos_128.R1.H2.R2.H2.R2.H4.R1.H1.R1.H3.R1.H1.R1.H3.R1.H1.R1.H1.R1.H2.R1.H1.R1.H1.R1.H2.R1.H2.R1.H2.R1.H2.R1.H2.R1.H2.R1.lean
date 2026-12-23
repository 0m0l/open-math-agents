import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Project the anchor edge lower bound through the row and cut budgets. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
 ∀ a l L m s C x y X Y : ℚ,
 0<a → 0≤l → L<a*m → m+s≤C →
 x<X-l*m → y<Y-l*m →
 L+a*s<a*C ∧ a*x+l*L<a*X ∧ a*y+l*L<a*Y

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
 L+a*(M 1 2+M 1 3)<a*((d u:ℚ)*p) →
 a*(k^2*p/50)+l*L<a*(t*p+l*((d u:ℚ)*p)) →
 a*(k^2*(b+p)/50)+l*L<a*(t*(b+p)+l*((e:ℚ)-t)) →
 (∀ w:Fin 4→ℚ,(∀ i,0≤w i∧w i≤1) → k/2≤∑ i,w i*(D i).ncard →
 k^2<25*∑ i,∑ j,M i j*w i*w j) →
 ∃ T:Set V,n≤2*T.ncard+1∧50*E T≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro project residual V _ G _ c u v n e N d E R g x z B A D M
    k b p q r l t htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c h2u h2v
    hcut hroom hdisj hsmall hcover hshort hq hmass hsym hzero hcap hcore htotal
    hp hrows hanchor hcomp hcoupled hbudget hcuts hshift
  classical
  let a : ℚ := k/2-p
  let L : ℚ := k^2*b/50+l*p
  have hQ : 0 ≤ q := Nat.cast_nonneg _
  have hK : 0 ≤ k := Nat.cast_nonneg _
  have ha : 0 < a := by
    dsimp only [a]
    linarith only [hsmall, hQ]
  have hl : 0 ≤ l := by
    change 0 ≤ b+p-k/2
    linarith only [hcover, hK]
  have hB : G.IsIndepSet (B (c v)) :=
    fun _ hx _ hy _ hadj => c.valid hadj (hx.trans hy.symm)
  have hb : 8*b < 3*k := by
    change 8*((B (c v)).ncard : ℚ) < 3*(n : ℚ)
    exact_mod_cast hind (B (c v)) hB
  have hd : 10*p < 3*k := by
    change 10*(d v : ℚ) < 3*(n : ℚ)
    exact_mod_cast hdeg v
  have hmin : min a l = l := by
    apply min_eq_right
    change b+p-k/2 ≤ k/2-p
    linarith only [hb, hd, hK]
  have hL : L < a * M 0 1 := by
    change k^2*b < 50*(a*M 0 1-min a l*p) at hshift
    rw [hmin] at hshift
    dsimp only [L]
    linarith only [hshift]
  have hz : M 1 1 = 0 := hzero 1
  have hrow : M 0 1 + (M 1 2 + M 1 3) ≤ (d u : ℚ)*p := by
    rw [Fin.sum_univ_four, hz, add_zero, hsym 1 0] at hp
    simpa only [add_assoc] using hp
  have hc : k^2*p/50 < (t*p+l*((d u:ℚ)*p))-l*M 0 1 := by
    linarith only [hcoupled]
  have ht : k^2*(b+p)/50 < (t*(b+p)+l*((e:ℚ)-t))-l*M 0 1 := by
    linarith only [hbudget]
  obtain ⟨hrow', hc', ht'⟩ := project a l L (M 0 1) _ _ _ _ _ _ ha hl hL hrow hc ht
  have hl' : b-a = l := by
    change b-(k/2-p) = b+p-k/2
    ring
  refine residual V G c u v g htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c h2u h2v
    hcut hroom hdisj hsmall hcover hshort hq hmass hsym hzero hcap hcore htotal
    hp hrows hanchor ?_ ?_ ?_ ?_ ?_
  · change k^2 < 50*(t+(b-a)*a)
    rw [hl']
    exact hcomp
  · change k^2*b/50+(b-a)*p+a*(M 1 2+M 1 3)<a*((d u:ℚ)*p)
    rw [hl']
    exact hrow'
  · change a*(k^2*p/50)+(b-a)*(k^2*b/50+(b-a)*p)<a*(t*p+(b-a)*((d u:ℚ)*p))
    rw [hl']
    exact hc'
  · change a*(k^2*(b+p)/50)+(b-a)*(k^2*b/50+(b-a)*p)<a*(t*(b+p)+(b-a)*((e:ℚ)-t))
    rw [hl']
    exact ht'
  · exact hcuts

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
