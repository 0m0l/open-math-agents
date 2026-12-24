import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Keep the smaller of the two endpoint-averaged pinned cuts. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (P Q B J : Set V),
  let n := Fintype.card V
  let E (S : Set V) := ((G.induce S).edgeSet.ncard : ℚ)
  let p := (P.ncard:ℚ); let q := (Q.ncard:ℚ); let b := (B.ncard:ℚ)
  let t := ((n:ℚ)/2-b)/(n-(p+q+b))
  let U := Set.univ \ (P ∪ Q ∪ B)
  let a:ℚ := (U ∩ J).ncard; let f:ℚ := (U \ J).ncard
  let A:=max 1 a;let F:=max 1 f
  let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B)
  G.IsIndepSet P → G.IsIndepSet Q → G.IsIndepSet B →
  G.IsIndepSet (U ∩ J) → G.IsIndepSet (U \ J) →
  Disjoint P Q → Disjoint P B → Disjoint Q B →
  b < (n:ℚ)/2 → p+q < (n:ℚ)/2 →
  (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2:ℕ):ℚ) ≤ ∑ z, w z →
    (n:ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
  let r := 1-t
  let u := E U
  let w := E (B ∪ U)
  (n:ℚ)^2 < 50*(min (t*(w-r*u)) (m+r*((G.edgeSet.ncard:ℚ)-m-x-y-w+r*u))-
    u*a*f*(min (r/F) (t/A)*min (t/F) (r/A)))

def H2 : Prop :=
∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj]
(c:G.Coloring (Fin 3)) (u v:V),
let N:=G.neighborSet;let R:=Set.univ\(N u∪N v)
∀ (g:Fin 5→R),
let ζ i:V:=g i
let o:=c (ζ 2)
let n:=Fintype.card V;let L:ℚ:=n;let e:=G.edgeSet.ncard;let d z:=(N z).ncard
let E (S:Set V):=(G.induce S).edgeSet.ncard;let C i:={z | c z=i}
let P:=N u;let Q:=N (ζ 0);let B:=C (c u)
let p:=P.ncard;let q:=Q.ncard;let b:=B.ncard
let m:=E (P∪Q);let x:=E (P∪B);let y:=E (Q∪B)
G.CliqueFree 3→G.Adj u v→d u≤d v→
3*n^2<25*e→8*e≤n^2→4*e≤n*(p+d v)→2*(p+d v)≤n→
(∀ a z,G.Adj a z→d a+d z≤p+d v)→(∀ z,10*d z<3*n)→
(∀ I,G.IsIndepSet I→8*I.ncard<3*n)→
(∀ i,n<2*(p+(C i).ncard))→
(∀ i,4*n<13*(C i).ncard)→
(∀ a z,¬G.Adj a z→2*(N a∪N z).ncard<n)→
n^2<50*E R→200*E R<9*n^2→
(∀ i,G.Adj (ζ i) (ζ (i+1)))→Function.Injective g→
(∀ z:V,#(univ.filter fun i:Fin 5=>G.Adj z (ζ i))≤2)→
(∀ (z:R) i,G.Adj (ζ (i-1)) z.1→G.Adj (ζ (i+1)) z.1→d z.1≤d (ζ i))→
c (ζ 0)=c u → c (ζ 1)=c v → o ≠ c u → o ≠ c v→
c (ζ 3)=c v→c (ζ 4)=o→
(∀ w:V→ℚ,(∀ z,0≤w z ∧ w z≤1)→((n/2:ℕ):ℚ)≤∑ z,w z→
L^2<25*∑ a,∑ z,if G.Adj a z then w a*w z else 0)→
(∀ i,4*d (ζ i)≤n)→Disjoint P Q→
L^2*p<50*(x:ℚ)*(L/2-b)→
m+x≤p*d v→m+y≤q*(p+d v-q)→
L^2*b<50*((m:ℚ)*b+(L/2-(p+q))*(x+y))→
2*(q+b)<n→26*q<5*n→
L^2*p<50*((y:ℚ)*p+(L/2-(q+b))*(m+x))→
221*n<400*(p+b)→2*n^2<79*x→
(∀ i j k,i ≠ j→i ≠ k→j ≠ k→
let a:=((C i).ncard:ℚ);let s r:=L/2-(C r).ncard
L^2*(a^3+(n-a)*s j*s k)<50*(e:ℚ)*a*s j*s k)→
let U:=Set.univ\(P∪Q∪B)
let t:=(L/2-b)/(L-(p+q+b))
let j:ℚ:=(C (c v)).ncard;let k:ℚ:=(C o).ncard
let D:=(e:ℚ)-L^2/50*max (k/(n/2-j)) (j/(n/2-k))
let K:=3*L/10
let M i:=N (ζ i)
let W:=K*b-(K-p)*(B∩N v).ncard-(K-q)*((B∩(M 1∩M 4))\N v).ncard
let Y:=(B∩(M 1∩M 3))\N v
let Z:=(B∩(M 2∩M 4))\N v
L^2<50*(t^2*((e:ℚ)-m-x-y)+t*(1-t)*(min D (W-(K-d (ζ 2))*Y.ncard-(K-d (ζ 3))*Z.ncard)-x-y))→
let a:ℚ:=(U∩C (c v)).ncard;let f:ℚ:=(U\C (c v)).ncard
let r:=1-t;let s l k:=min (l/max 1 f) (k/max 1 a)
let u:ℚ:=E U;let w:ℚ:=E (B∪U)
L^2<50*(min (t*(w-r*u)) (m+r*(e-m-x-y-w+r*u))-u*a*f*(s r t*s t r))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro paired residual V _ G _ c u v N R g z₀ o n L e d E C P Q B p q b m x y
    ht huv hdu hlo hhi h4 hsmall hmax hdeg hind hroom hc13 hpair hERlo hERhi
    hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis
    hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hBigU hx79 hgap U t j k D K M W Y Z hproj _oldA _oldF _oldMaxA _oldMaxF _oldS _hpairCut
  classical
  have ip : G.IsIndepSet P := fun a ha z hz _ haz =>
    not_adj_of_cliqueFree_three ht ((show G.Adj u a from ha).symm) hz haz
  have iq : G.IsIndepSet Q := fun a ha z hz _ haz =>
    not_adj_of_cliqueFree_three ht ((show G.Adj (g 0).1 a from ha).symm) hz haz
  have ib : G.IsIndepSet B := fun _ ha _ hz _ haz => c.valid haz (ha.trans hz.symm)
  have dpb : Disjoint P B := Set.disjoint_left.mpr fun _ ha hb => c.valid ha hb.symm
  have dqb : Disjoint Q B := Set.disjoint_left.mpr fun _ ha hb => c.valid ha (hc0.trans hb.symm)
  have hb : (b:ℚ) < (n:ℚ)/2 := by
    have h : (8:ℚ)*b < 3*n := by exact_mod_cast hind B ib
    linarith
  have hpq : (p:ℚ)+q < (n:ℚ)/2 := by
    have h1 : (2:ℚ)*((p:ℚ)+d v) ≤ n := by exact_mod_cast hsmall
    have h2 : (p:ℚ) ≤ d v := by exact_mod_cast hdu
    have h3 : (26:ℚ)*q < 5*n := by exact_mod_cast hq26
    linarith only [h1,h2,h3]
  have i0 : G.IsIndepSet (U ∩ C (c v)) :=
    fun _ ha _ hz _ haz => c.valid haz (ha.2.trans hz.2.symm)
  have ho (z : V) (hz : z ∈ U \ C (c v)) : c z = o := by
    have hzu : c z ≠ c u := fun he => hz.1.2 (Or.inr he)
    have hzv : c z ≠ c v := hz.2
    have huv' : c u ≠ c v := c.valid huv
    by_contra hzo
    have valne {i j : Fin 3} (h : i ≠ j) : i.val ≠ j.val :=
      fun he => h (Fin.ext he)
    have ha := valne hzu
    have hb := valne hzv
    have hc := valne hzo
    have hd := valne huv'
    have he := valne hc2u
    have hf := valne hc2v
    omega
  have i1 : G.IsIndepSet (U \ C (c v)) :=
    fun a ha z hz _ haz => c.valid haz ((ho a ha).trans (ho z hz).symm)
  have hnew := paired V G P Q B (C (c v)) ip iq ib i0 i1 hdis dpb dqb hb hpq hcut
  exact residual V G c u v g ht huv hdu hlo hhi h4 hsmall hmax hdeg hind hroom hc13 hpair
    hERlo hERhi hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis
    hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hBigU hx79 hgap hproj hnew

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
