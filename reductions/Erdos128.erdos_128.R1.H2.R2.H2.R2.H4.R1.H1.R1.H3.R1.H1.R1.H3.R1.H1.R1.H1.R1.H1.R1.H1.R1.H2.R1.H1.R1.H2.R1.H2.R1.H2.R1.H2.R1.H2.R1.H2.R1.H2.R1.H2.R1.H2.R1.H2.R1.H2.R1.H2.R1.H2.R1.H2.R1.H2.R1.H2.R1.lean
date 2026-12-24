import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Refine the second neighborhood budget with two disjoint degree caps. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj]
(c:G.Coloring (Fin 3)) (i j k:Fin 3) (P Q:Set V) (dP DQ:ℚ),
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
(∑ z ∈ Q.toFinite.toFinset, ((G.neighborSet z).ncard:ℚ))≤DQ→
(∀ w:V→ℚ,(∀ z,0≤w z ∧ w z≤1)→((n/2:ℕ):ℚ)≤∑ z,w z→
L^2<25*∑ a,∑ z,if G.Adj a z then w a*w z else 0)→
let m:=E (P∪Q);let w:=E U
m+E (Q∪B)≤DQ ∧
L^2<50*(m+r*(p*dP+DQ-2*m-E (P∪B)-E (Q∪B)+r*w)-w*a*f*(s r t*s t r))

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
let E S:=(G.induce S).edgeSet.ncard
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
G.CliqueFree 3→G.Adj u v→p≤d v→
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
m+x≤p*d v→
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
let A i j:=((B∩(M i∩M j))\N v).ncard
let T:ℚ:=e-m-x-y
let r:=1-t
let H:=min D (K*b-(K-p)*(B∩N v).ncard-(K-q)*A 1 4-(K-d (ζ 2))*A 1 3-(K-d (ζ 3))*A 2 4)-x-y
let a:ℚ:=(U∩C (c v)).ncard
let f:ℚ:=(U\C (c v)).ncard
let s l k:=min (l/max 1 f) (k/max 1 a)
let w:ℚ:=E U
let h:=min K (p+d v-q)
let Z:=q*h-max 0 (h-L/4)*(Q∩(M 2∪M 3)∩R).ncard-max 0 (h-p)*(Q∩N v).ncard
w≤a*f→(m:ℚ)+y≤Z→L^2<50*(min (t*min (H+t*w) (T-r*w))
(min (m+r*min (T-t*w) (min ((j-a)*f+(k-f)*a) (p*d v+Z-2*m-x-y)+r*w)) (t*(m+r*T)))-w*a*f*(s r t*s t r))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro bound residual V _ G _ c u v N R g ζ o n L e d E C P Q B p q b m x y
    ht huv hdu hlo hhi h4 hsmall hmax hdeg hind hroom hpair hERlo hERhi
    hcycle hinj hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis
    hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hBigU hx79 hgap U t j k D K M A₀
    T r H a f s w cap hUcap hpinned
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
  let S := Q ∩ (M 2 ∪ M 3) ∩ R
  let Sᵥ := Q ∩ N v
  let Aₛ := max 0 (cap-L/4)
  let Aᵥ := max 0 (cap-(p:ℚ))
  let newCap : ℚ := q*cap-Aₛ*S.ncard-Aᵥ*Sᵥ.ncard
  have hsub : S ⊆ Q := fun _ hz => hz.1.1
  have hsubᵥ : Sᵥ ⊆ Q := fun _ hz => hz.1
  have hdisS : Disjoint S Sᵥ := Set.disjoint_left.mpr fun _ hz hᵥ =>
    hz.2.2 (Or.inr hᵥ.2)
  have hfour (i : Fin 5) : (d (ζ i):ℚ) ≤ L/4 := by
    have h : (4:ℚ)*d (ζ i) ≤ L := by dsimp only [L]; exact_mod_cast hlow i
    linarith only [h]
  have capS (z : V) (hz : z ∈ S) : (d z:ℚ) ≤ L/4 := by
    let zR : R := ⟨z, hz.2⟩
    have h : ∃ i, d z ≤ d (ζ i) := by
      rcases hz.1.2 with h₂ | h₃
      · exact ⟨1, hreplace zR 1 hz.1.1 h₂⟩
      · exact ⟨4, hreplace zR 4 h₃ hz.1.1⟩
    obtain ⟨i, hi⟩ := h
    have hi' : (d z:ℚ) ≤ d (ζ i) := by exact_mod_cast hi
    exact hi'.trans (hfour i)
  have capᵥ (z : V) (hz : z ∈ Sᵥ) : (d z:ℚ) ≤ p := by
    have h := hmax v z hz.2
    exact_mod_cast (show d z ≤ p from by omega)
  classical
  have saving (d₀ c₀ : ℚ) (h : d₀ ≤ cap) (h' : d₀ ≤ c₀) :
      d₀ ≤ cap-max 0 (cap-c₀) := by
    rcases le_total 0 (cap-c₀) with h₀ | h₀
    · rw [max_eq_right h₀]; linarith only [h']
    · rwa [max_eq_left h₀, sub_zero]
  let penalty (T : Set V) (a : ℚ) (z : V) := if z ∈ T then a else 0
  have hpoint (z : V) (hz : z ∈ Q.toFinite.toFinset) :
      (d z:ℚ) ≤ cap-penalty S Aₛ z-penalty Sᵥ Aᵥ z := by
    have hzQ : z ∈ Q := by simpa only [Set.Finite.mem_toFinset] using hz
    have h := dQ z hzQ
    by_cases hzS : z ∈ S
    · have nhᵥ := Set.disjoint_left.mp hdisS hzS
      simpa only [penalty, if_pos hzS, if_neg nhᵥ, sub_zero, Aₛ] using
        saving _ _ h (capS z hzS)
    by_cases hᵥ : z ∈ Sᵥ
    · simpa only [penalty, if_neg hzS, if_pos hᵥ, sub_zero, Aᵥ] using
        saving _ _ h (capᵥ z hᵥ)
    · simpa only [penalty, if_neg hzS, if_neg hᵥ, sub_zero] using h
  have sum_penalty (T : Set V) (a : ℚ) (hT : T ⊆ Q) :
      ∑ z ∈ Q.toFinite.toFinset, penalty T a z = (T.ncard:ℚ)*a := by
    have hf : Q.toFinite.toFinset.filter (fun z => z ∈ T) = T.toFinite.toFinset := by
      ext z
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨And.right, fun hz => ⟨hT hz, hz⟩⟩
    dsimp only [penalty]
    rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card]
  have hdegreeQ : (∑ z ∈ Q.toFinite.toFinset, (d z:ℚ)) ≤ newCap := by
    calc
      _ ≤ ∑ z ∈ Q.toFinite.toFinset, (cap-penalty S Aₛ z-penalty Sᵥ Aᵥ z) :=
        Finset.sum_le_sum hpoint
      _ = _ := by
        simp only [Finset.sum_sub_distrib, sum_penalty S Aₛ hsub, sum_penalty Sᵥ Aᵥ hsubᵥ,
          Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card]
        change q*cap-S.ncard*Aₛ-Sᵥ.ncard*Aᵥ = q*cap-Aₛ*S.ncard-Aᵥ*Sᵥ.ncard
        ring
  obtain ⟨hmy, hdegree⟩ := bound V G c (c u) (c v) o P Q (d v) newCap
    (c.valid huv) hc2u.symm hc2v.symm ip iq hdis dpb dqb hb hpq dP hdegreeQ hcut
  let A := t*min (H+t*w) (T-r*w)
  let J := t*(m+r*T)
  let C := (j-a)*f+(k-f)*a
  let X₀ : ℚ := p*d v+q*cap-max 0 (cap-L/4)*(Q∩(M 2∪M 3)∩R).ncard-2*m-x-y
  let X : ℚ := p*d v+newCap-2*m-x-y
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
  exact residual V G c u v g ht huv hdu hlo hhi h4 hsmall hmax hdeg hind hroom hpair
    hERlo hERhi hcycle hinj hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis
    hcutBP hbudgetP hanchor hqb hq26 hcutQBP hBigU hx79 hgap hUcap hmy hnew

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
