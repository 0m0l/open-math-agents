import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Count both anchor complements against the same edge budget and bound their overlap. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B U W : Set V),
  let A := U∪W; let D := (A∪B)ᶜ
  let E (X : Set V) := (G.induce X).edgeSet.ncard
  let F (X Y : Set V) := ∑ x ∈ X.toFinset, #(Y.toFinset.filter (G.Adj x))
  G.CliqueFree 3 → G.IsIndepSet B → G.IsIndepSet U → G.IsIndepSet W → Disjoint B U → Disjoint B W → Disjoint U W →
  E (B∪U)ᶜ+E (B∪W)ᶜ+E A+F A B+F D B=G.edgeSet.ncard+E D ∧
  F A B=F B U+F B W ∧ 4*E D≤D.ncard^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
 (c:G.Coloring (Fin 3))(u v:V),
 let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
 let d x := (N x).ncard; let E (S:Set V) := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 ∀ (g:Fin 5 → R),
 let p i := (g i).1; let z := p 0; let A := N v∪N z; let B := {x | c x=c v}; let b := B.ncard
 let S a := (B∪N a)ᶜ; let D := (A∪B)ᶜ
 let F (X Y:Set V) := ∑ x∈X.toFinset,#(Y.toFinset.filter (G.Adj x))
 let k:ℚ := n; let j := k^2
 G.CliqueFree 3 → G.Adj u v → d u≤d v → 3*n^2<25*e → 8*e≤n^2 → 4*e≤n*(d u+d v) →
 (∀ x y,G.Adj x y → d x+d y≤d u+d v) → d u+d v+R.ncard=n → n≤2*R.ncard →
 n^2<50*E R → 200*E R<9*n^2 → (∀ x,10*d x<3*n) →
 (∀ i,4*n<13*{x|c x=i}.ncard) → (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
 (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) → (∀ i,G.Adj (p i) (g (i+1)).1) →
 Function.Injective g → (∀ x,#(univ.filter fun i=>G.Adj x (p i))≤2) →
 (∀ (x:R) i,G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 → d x.1≤d (p i)) →
 (∀ i,4*d (p i)≤n) → c z=c v → c (p 1)=c u → c (p 3)=c u →
 c (p 2)=c (p 4) → c (p 2)≠c u → c (p 2)≠c v →
 (∀ w:V → ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
 j<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 (∀ i,n<2*(d u+{x|c x=i}.ncard)) → Disjoint (N v) (N z) →
 2*A.ncard<n → 178*n<325*(b+d v) → j*b<50*(E A*b+(k/2-A.ncard)*∑ x∈A.toFinset,#(B.toFinset.filter (G.Adj x))) → n≤2*(b+d z) →
 (∀ a (X Y : Set V),a=v∨a=z → (X⊆B∧Y⊆N a∨Y⊆B∧X⊆N a) →
 n≤2*(X.ncard+Y.ncard) → j*Y.ncard<50*F X Y*(k/2-X.ncard)) →
 (∀ a,a=v∨a=z → let s := S a
 ∀ T,T=B∨T=N a → 2*s.ncard≤n → n≤2*(s.ncard+T.ncard) →
 j*T.ncard<50*(E s*T.ncard+(k/2-s.ncard)*F s T)) →
 (∀ a,a=v∨a=z → let s := S a; let m:ℚ := (b:ℚ)+d a
 (E s:ℚ)+F s B+F s (N a)+F B (N a)=e ∧
 j*m<50*(k/2*E s+(m-k/2)*((e:ℚ)-F B (N a))) ∧
 j*(m*(k/2-b)+(m-k/2)*d a)<50*(k/2-b)*(k/2*E s+(m-k/2)*e)) →
 E (S v)+E (S z)+E A+F A B+F D B=e+E D →
 F A B=F B (N v)+F B (N z) → 4*E D≤D.ncard^2 →
 ∃ S:Set V,n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro budget residual V _ G _ c u v n e N d E R g z A B b F k j
    ht huv hdu he hhi h4 hmax hR hhalf hERlo hERhi hdeg hclasses hind hpair
    hcycle hinj hfilter hreplace hlow hz hc1 hc3 hc24 hc2u hc2v hcut hroom
    hdisj hsize hsmall hcoverage hanchor hcase hfloors hpads hjoint
  have hB : G.IsIndepSet B :=
    fun _ hx _ hy _ hxy => c.valid hxy (hx.trans hy.symm)
  have hBV : Disjoint B (N v) :=
    Set.disjoint_left.mpr fun _ hx hy => c.valid hy hx.symm
  have hBZ : Disjoint B (N z) :=
    Set.disjoint_left.mpr fun _ hx hy => c.valid hy (hz.trans hx.symm)
  obtain ⟨hcount, hcross, hcap⟩ := budget V G B (N v) (N z) ht hB
    (G.isIndepSet_neighborSet_of_triangleFree ht v)
    (G.isIndepSet_neighborSet_of_triangleFree ht z) hBV hBZ hdisj
  exact residual V G c u v g ht huv hdu he hhi h4 hmax hR hhalf hERlo hERhi
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow hz hc1 hc3 hc24 hc2u hc2v
    hcut hroom hdisj hsmall hcoverage hanchor
    hcase hfloors hpads hjoint hcount hcross hcap

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
