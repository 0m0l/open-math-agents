import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use the cycle replacement bound on part of the second neighborhood. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj]
(c:G.Coloring (Fin 3)) (i j k:Fin 3) (P Q:Set V) (A:Set V) (dP dQ dA:ℚ),
let n:=Fintype.card V;let L:ℚ:=n
let B:={z | c z=i};let Cj:={z | c z=j}
let U:=Set.univ\(P∪Q∪B)
let E (S:Set V):ℚ:=(G.induce S).edgeSet.ncard
let p:ℚ:=P.ncard;let q:ℚ:=Q.ncard;let b:ℚ:=B.ncard
let t:=(L/2-b)/(L-(p+q+b));let r:=1-t
let a:ℚ:=(U∩Cj).ncard;let f:ℚ:=(U\Cj).ncard
let s l k:=min (l/max 1 f) (k/max 1 a)
i≠j→i≠k→j≠k→G.IsIndepSet P→G.IsIndepSet Q→
Disjoint P Q→Disjoint P B→Disjoint Q B→b<L/2→p+q<L/2→
(∀ z∈P,((G.neighborSet z).ncard:ℚ)≤dP)→
(∀ z∈Q,((G.neighborSet z).ncard:ℚ)≤dQ)→A⊆Q→
(∀ z∈A,((G.neighborSet z).ncard:ℚ)≤dA)→
(∀ w:V→ℚ,(∀ z,0≤w z ∧ w z≤1)→((n/2:ℕ):ℚ)≤∑ z,w z→
L^2<25*∑ a,∑ z,if G.Adj a z then w a*w z else 0)→
let m:=E (P∪Q);let w:=E U
L^2<50*(m+r*(p*dP+q*dQ-max 0 (dQ-dA)*A.ncard-2*m-E (P∪B)-E (Q∪B)+r*w)-w*a*f*(s r t*s t r))

def H2 : Prop :=
∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj]
(c:G.Coloring (Fin 3)) (u v:V),
let N:=G.neighborSet
let R:=Set.univ\(N u∪N v)
∀ g:Fin 5→R,
let ζ i:V:=g i
let o:=c (ζ 2)
let n:=Fintype.card V
let L:ℚ:=n
let e:=G.edgeSet.ncard
let d z:=(N z).ncard
let E (S:Set V):=(G.induce S).edgeSet.ncard
let C i:={z | c z=i}
let P:=N u
let Q:=N (ζ 0)
let B:=C (c u)
let p:=P.ncard
let q:=Q.ncard
let b:=B.ncard
let m:=E (P∪Q)
let x:=E (P∪B)
let y:=E (Q∪B)
G.CliqueFree 3→G.Adj u v→d u≤d v→
3*n^2<25*e→8*e≤n^2→4*e≤n*(p+d v)→2*(p+d v)≤n→
(∀ a z,G.Adj a z→d a+d z≤p+d v)→(∀ z,10*d z<3*n)→
(∀ I,G.IsIndepSet I→8*I.ncard<3*n)→
(∀ i,n<2*(p+(C i).ncard)∧4*n<13*(C i).ncard)→
(∀ a z,¬G.Adj a z→2*(N a∪N z).ncard<n)→
n^2<50*E R→200*E R<9*n^2→
(∀ i,G.Adj (ζ i) (ζ (i+1)))→Function.Injective g→
(∀ (z:R) i,G.Adj (ζ (i-1)) z.1→G.Adj (ζ (i+1)) z.1→d z.1≤d (ζ i))→
c (ζ 0)=c u→c (ζ 1)=c v→ o≠c u→ o≠c v→
c (ζ 3)=c v→c (ζ 4)=o→
(∀ w:V→ℚ,(∀ z,0≤w z ∧ w z≤1)→↑(n/2)≤∑ z,w z→
L^2<25*∑ a,∑ z,if G.Adj a z then w a*w z else 0)→
(∀ i,4*d (ζ i)≤n)→Disjoint P Q→
L^2*p<50*(x:ℚ)*(L/2-b)→
m+x≤p*d v→m+y≤q*(p+d v-q)→
L^2*b<50*((m:ℚ)*b+(L/2-(p+q))*(x+y))→
2*(q+b)<n→26*q<5*n→
L^2*p<50*((y:ℚ)*p+(L/2-(q+b))*(m+x))→
221*n<400*(p+b)→2*n^2<79*x→
(∀ i j k,i≠j→i≠k→j≠k→let a:ℚ:=(C i).ncard
let s r:=L/2-(C r).ncard
L^2*(a^3+(n-a)*s j*s k)<50*(e:ℚ)*a*s j*s k)→
let U:=Set.univ\(P∪Q∪B)
let t:=(L/2-b)/(L-(p+q+b))
let j:ℚ:=(C (c v)).ncard
let k:ℚ:=(C o).ncard
let D:=(e:ℚ)-L^2/50*max (k/(n/2-j)) (j/(n/2-k))
let K:=3*L/10
let M i:=N (ζ i)
let A i j:=(B∩(M i∩M j))\N v
let T:ℚ:=e-m-x-y
let r:=1-t
let H:=min D (K*b-(K-p)*(B∩N v).ncard-(K-q)*(A 1 4).ncard-(K-d (ζ 2))*(A 1 3).ncard-(K-d (ζ 3))*(A 2 4).ncard)-x-y
let a:ℚ:=(U∩C (c v)).ncard
let f:ℚ:=(U\C (c v)).ncard
let s l k:=min (l/max 1 f) (k/max 1 a)
let w:ℚ:=E U
let h:=min K (p+d v-q)
w≤a*f→L^2<50*(min (t*min (H+t*w) (T-r*w))
(min (m+r*min (T-t*w) (min ((j-a)*f+(k-f)*a) (p*d v+q*h-max 0 (h-L/4)*(Q∩(M 2∪M 3)∩R).ncard-2*m-x-y)+r*w)) (t*(m+r*T)))-w*a*f*(s r t*s t r))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro bound residual V _ G _ c u v N R g ζ o n L e d E C P Q B p q b m x y
    ht huv hdu hlo hhi h4 hsmall hmax hdeg hind hroom hc13 hpair hERlo hERhi
    hcycle hinj hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis
    hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hBigU hx79 hgap U t j k D K M W Y Z
    T r H a f s w hUcap hpinned
  have ip : G.IsIndepSet P := fun _ ha _ hz _ haz =>
    not_adj_of_cliqueFree_three ht ((show G.Adj u _ from ha).symm) hz haz
  have iq : G.IsIndepSet Q := fun _ ha _ hz _ haz =>
    not_adj_of_cliqueFree_three ht ((show G.Adj (ζ 0) _ from ha).symm) hz haz
  have ib : G.IsIndepSet B := fun _ ha _ hz _ haz => c.valid haz (ha.trans hz.symm)
  have dpb : Disjoint P B := Set.disjoint_left.mpr fun _ ha hb => c.valid ha hb.symm
  have dqb : Disjoint Q B := Set.disjoint_left.mpr fun _ ha hb => c.valid ha (hc0.trans hb.symm)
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
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_lt_one hden).mpr (by linarith only [hpq])).le
  have dP (z : V) (hz : z ∈ P) : (d z:ℚ) ≤ d v := by
    have h : d u+d z ≤ p+d v := hmax u z hz
    exact_mod_cast (show d z ≤ d v from by change p+d z ≤ p+d v at h; omega)
  have dQ (z : V) (hz : z ∈ Q) : (d z:ℚ) ≤ min K ((p:ℚ)+d v-q) := by
    apply le_min
    · have h : (10:ℚ)*d z < 3*L := by dsimp only [L]; exact_mod_cast hdeg z
      dsimp only [K]
      linarith only [h]
    · have h : q+d z ≤ p+d v := hmax (ζ 0) z hz
      have h' : (q:ℚ)+d z ≤ (p:ℚ)+d v := by exact_mod_cast h
      linarith only [h']
  let Q₀ := Q ∩ (M 2 ∪ M 3) ∩ R
  have hQ₀ : Q₀ ⊆ Q := fun _ hz => hz.1.1
  have dQ₀ (z : V) (hz : z ∈ Q₀) : (d z:ℚ) ≤ L/4 := by
    let zR : R := ⟨z, hz.2⟩
    have h : ∃ i, d z ≤ d (ζ i) := by
      rcases hz.1.2 with h₂ | h₃
      · exact ⟨1, hreplace zR 1 hz.1.1 h₂⟩
      · exact ⟨4, hreplace zR 4 h₃ hz.1.1⟩
    obtain ⟨i, hi⟩ := h
    have hi' : 4*d z ≤ n := (Nat.mul_le_mul_left 4 hi).trans (hlow i)
    have hrat : (4:ℚ)*d z ≤ L := by dsimp only [L]; exact_mod_cast hi'
    linarith only [hrat]
  have hdegree := bound V G c (c u) (c v) o P Q Q₀ (d v) (min K ((p:ℚ)+d v-q)) (L/4)
    (c.valid huv) hc2u.symm hc2v.symm ip iq hdis dpb dqb hb hpq dP dQ hQ₀ dQ₀ hcut
  let A := t*min (H+t*w) (T-r*w)
  let J := t*(m+r*T)
  let C := (j-a)*f+(k-f)*a
  let cap : ℚ := min K ((p:ℚ)+d v-q)
  let X₀ : ℚ := p*d v+q*cap-2*m-x-y
  let X : ℚ := p*d v+q*cap-max 0 (cap-L/4)*Q₀.ncard-2*m-x-y
  let F := m+r*min (T-t*w) (C+r*w)
  let F' := m+r*(X+r*w)
  let loss := w*a*f*(s r t*s t r)
  let g0 := L^2/50+loss
  let F₀ := m+r*min (T-t*w) (min C X₀+r*w)
  change L^2 < 50*(min A (min F₀ J)-loss) at hpinned
  have hfmono : F₀ ≤ F := by
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hr
    exact min_le_min le_rfl (add_le_add_left (min_le_left _ _) _)
  have room : g0 < min A (min F₀ J) := by dsimp only [g0]; linarith only [hpinned]
  obtain ⟨hA, hFJ⟩ := lt_min_iff.mp room
  obtain ⟨hF₀, hJ⟩ := lt_min_iff.mp hFJ
  have hF := hF₀.trans_le hfmono
  have hF' : g0 < F' := by
    change L^2 < 50*(F'-loss) at hdegree
    dsimp only [g0]
    linarith only [hdegree]
  let lift (z : ℚ) := m+r*z
  have mono : Monotone lift := fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h hr) _
  have min_shift (a b c : ℚ) : min a b+c = min (a+c) (b+c) :=
    (show Monotone (fun z : ℚ => z+c) from fun _ _ h => add_le_add_left h c).map_min
  have hmin : m+r*min (T-t*w) (min C X+r*w) = min F F' := by
    change lift (min (T-t*w) (min C X+r*w)) =
      min (lift (min (T-t*w) (C+r*w))) (lift (X+r*w))
    rw [min_shift, ← min_assoc, mono.map_min]
  have hstrong : g0 < min A (min (m+r*min (T-t*w) (min C X+r*w)) J) := by
    rw [hmin]
    exact lt_min hA (lt_min (lt_min hF hF') hJ)
  have hnew : L^2 < 50*(min A (min (m+r*min (T-t*w) (min C X+r*w)) J)-loss) := by
    dsimp only [g0] at hstrong
    linarith only [hstrong]
  exact residual V G c u v g ht huv hdu hlo hhi h4 hsmall hmax hdeg hind (fun i => ⟨hroom i, hc13 i⟩) hpair
    hERlo hERhi hcycle hinj hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis
    hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hBigU hx79 hgap hUcap hnew

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
