import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Project the pinned cuts using the degree sum of the shared color class. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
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
G.Adj u v→c (ζ 0)=c u→ o≠c u→ o≠c v→
G.IsIndepSet P→G.IsIndepSet Q→Disjoint P Q→
(∀ a z,G.Adj a z→d a+d z≤p+d v)→(∀ z,10*d z<3*n)→
(∀ I,G.IsIndepSet I→8*I.ncard<3*n)→
(∀ z:V,#(univ.filter fun i:Fin 5=>G.Adj z (ζ i))≤2)→
(∀ (z:R) i,G.Adj (ζ (i-1)) z.1→G.Adj (ζ (i+1)) z.1→d z.1≤d (ζ i))→
(∀ w:V→ℚ,(∀ z,0≤w z ∧ w z≤1)→((n/2:ℕ):ℚ)≤∑ z,w z→
L^2<25*∑ a,∑ z,if G.Adj a z then w a*w z else 0)→
let U:=Set.univ\(P∪Q∪B)
let s:ℚ:=E (B∪U)
let h:=s-E U
let j:ℚ:=(C (c v)).ncard;let k:ℚ:=(C o).ncard
let D:=(e:ℚ)-L^2/50*max (k/(n/2-j)) (j/(n/2-k))
let K:=3*L/10
let M i:=N (ζ i)
let W:=K*b-(K-p)*(B∩N v).ncard-(K-q)*((B∩(M 1∩M 4))\N v).ncard
let Y:=(B∩(M 1∩M 3))\N v
let Z:=(B∩(M 2∩M 4))\N v
0≤h ∧ h ≤ min D (W-(K-d (ζ 2))*Y.ncard-(K-d (ζ 3))*Z.ncard)-x-y ∧ s≤(e:ℚ)-m-x-y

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
c (ζ 0)=c u→c (ζ 1)=c v→ o≠c u→ o≠c v→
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
(∀ i j k,i ≠ j→i ≠ k→j ≠ k→let a:ℚ:=(C i).ncard;let s r:=L/2-(C r).ncard
L^2*(a^3+(n-a)*s j*s k)<50*(e:ℚ)*a*s j*s k)→let U:=Set.univ\(P∪Q∪B)
let t:=(L/2-b)/(L-(p+q+b))
let j:ℚ:=(C (c v)).ncard;let k:ℚ:=(C o).ncard
let D:=(e:ℚ)-L^2/50*max (k/(n/2-j)) (j/(n/2-k))
let K:=3*L/10
let M i:=N (ζ i)
let W:=K*b-(K-p)*(B∩N v).ncard-(K-q)*((B∩(M 1∩M 4))\N v).ncard
let Y:=(B∩(M 1∩M 3))\N v
let Z:=(B∩(M 2∩M 4))\N v
let T:ℚ:=e-m-x-y;let r:=1-t
let H:=min D (W-(K-d (ζ 2))*Y.ncard-(K-d (ζ 3))*Z.ncard)-x-y
L^2<50*(t^2*T+t*r*H)→let a:ℚ:=(U∩C (c v)).ncard;let f:ℚ:=(U\C (c v)).ncard
let s l k:=min (l/max 1 f) (k/max 1 a)
let w:ℚ:=E U
L^2<50*(min (t*min (H+t*w) (T-r*w)) (min (m+r*(T-t*w)) (t*(m+r*T)))-w*a*f*(s r t*s t r))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro bound residual V _ G _ c u v N R g ζ o n L e d E C P Q B p q b m x y
    ht huv hdu hlo hhi h4 hsmall hmax hdeg hind hroom hc13 hpair hERlo hERhi
    hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis
    hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hBigU hx79 hgap U t j k D K M W Y Z
    hproj a f r s w z hpinned
  classical
  have ip : G.IsIndepSet P := fun _ ha _ hz _ haz =>
    not_adj_of_cliqueFree_three ht ((show G.Adj u _ from ha).symm) hz haz
  have iq : G.IsIndepSet Q := fun _ ha _ hz _ haz =>
    not_adj_of_cliqueFree_three ht ((show G.Adj (ζ 0) _ from ha).symm) hz haz
  have ib : G.IsIndepSet B := fun _ ha _ hz _ haz => c.valid haz (ha.trans hz.symm)
  have hb : (b:ℚ) < L/2 := by
    have h : (8:ℚ)*b < 3*L := by dsimp only [L]; exact_mod_cast hind B ib
    have hn : 0 ≤ L := Nat.cast_nonneg n
    linarith only [h, hn]
  have hpq : (p:ℚ)+q < L/2 := by
    have h1 : (2:ℚ)*((p:ℚ)+d v) ≤ L := by dsimp only [L]; exact_mod_cast hsmall
    have h2 : (p:ℚ) ≤ d v := by exact_mod_cast hdu
    have h3 : (26:ℚ)*q < 5*L := by dsimp only [L]; exact_mod_cast hq26
    linarith only [h1,h2,h3]
  have hden : 0 < L-((p:ℚ)+q+b) := by linarith only [hb,hpq]
  have ht0 : 0 < t := div_pos (sub_pos.mpr hb) hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith only [hpq])
  let H := min D (W-(K-d (ζ 2))*Y.ncard-(K-d (ζ 3))*Z.ncard)-x-y
  let T : ℚ := e-m-x-y
  obtain ⟨hnonneg, hcap, htotal⟩ :=
    bound V G c u v g huv hc0 hc2u hc2v ip iq hdis hmax hdeg hind hfilter hreplace hcut
  change 0 ≤ z-w at hnonneg
  change z-w ≤ H at hcap
  change z ≤ T at htotal
  have project (t w z m T H k L : ℚ) (ht0 : 0 < t) (ht1 : t < 1)
      (hnonneg : 0 ≤ z-w) (hcap : z-w ≤ H) (htotal : z ≤ T)
      (hpinned : L^2 < 50*(min (t*(z-(1-t)*w)) (m+(1-t)*(T-z+(1-t)*w))-k)) :
      L^2 < 50*(min (t*min (H+t*w) (T-(1-t)*w))
        (min (m+(1-t)*(T-t*w)) (t*(m+(1-t)*T)))-k) := by
    let r := 1-t
    have hr0 : 0 < r := sub_pos.mpr ht1
    let X := z-r*w
    let A := t*X
    let B := m+r*(T-X)
    have hpin : L^2 < 50*(min A B-k) := by
      convert hpinned using 1
      dsimp only [A, B, X, r]
      rw [show T-(z-(1-t)*w)=T-z+(1-t)*w by ring]
    have hA : L^2 < 50*(A-k) := by
      have h := min_le_left A B
      linarith only [hpin, h]
    have hB : L^2 < 50*(B-k) := by
      have h := min_le_right A B
      linarith only [hpin, h]
    have hX1 : X ≤ H+t*w := by dsimp only [X, r]; linarith only [hcap]
    have hX2 : X ≤ T-r*w := sub_le_sub_right htotal _
    have hX3 : t*w ≤ X := by dsimp only [X, r]; linarith only [hnonneg]
    have hleft := mul_le_mul_of_nonneg_left (le_min hX1 hX2) ht0.le
    have hright := mul_le_mul_of_nonneg_left (sub_le_sub_left hX3 T) hr0.le
    have hmean : L^2 < 50*(t*(m+r*T)-k) := by
      have h := add_lt_add (mul_lt_mul_of_pos_left hA hr0) (mul_lt_mul_of_pos_left hB ht0)
      dsimp only [r, A, B, X] at h ⊢
      linarith only [h]
    have hleft' : L^2 < 50*(t*min (H+t*w) (T-r*w)-k) := by
      change A ≤ _ at hleft
      linarith only [hA, hleft]
    have hright' : L^2 < 50*(m+r*(T-t*w)-k) := by
      dsimp only [B] at hB
      linarith only [hB, hright]
    change _ < 50*(min (t*min (H+t*w) (T-r*w)) (min (m+r*(T-t*w)) (t*(m+r*T)))-k)
    rcases le_total (m+r*(T-t*w)) (t*(m+r*T)) with hh | hh
    · rw [min_eq_left hh]
      rcases le_total (t*min (H+t*w) (T-r*w)) (m+r*(T-t*w)) with h | h
      · simpa only [min_eq_left h] using hleft'
      · simpa only [min_eq_right h] using hright'
    · rw [min_eq_right hh]
      rcases le_total (t*min (H+t*w) (T-r*w)) (t*(m+r*T)) with h | h
      · simpa only [min_eq_left h] using hleft'
      · simpa only [min_eq_right h] using hmean
  have hnew := project t w z m T H (w*a*f*(s r t*s t r)) L ht0 ht1 hnonneg hcap htotal hpinned
  exact residual V G c u v g ht huv hdu hlo hhi h4 hsmall hmax hdeg hind hroom hc13 hpair
    hERlo hERhi hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis
    hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hBigU hx79 hgap hproj hnew

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
