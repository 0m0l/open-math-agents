import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-! Combine the two complement cuts at each anchor and eliminate their cross-edge counts. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B T : Set V),
  let S := (B ∪ T)ᶜ
  let k : ℚ := Fintype.card V
  let b : ℚ := B.ncard; let t : ℚ := T.ncard; let m := b + t
  let e : ℚ := G.edgeSet.ncard; let s : ℚ := (G.induce S).edgeSet.ncard
  let F (X Y : Set V) : ℚ := (∑ x ∈ X.toFinset, #(Y.toFinset.filter (G.Adj x)) : ℕ)
  Disjoint B T → G.IsIndepSet B → G.IsIndepSet T → k/2 ≤ m →
  k^2*b < 50*(s*b + (k/2-S.ncard)*F S B) →
  k^2*t < 50*(s*t + (k/2-S.ncard)*F S T) →
  k^2*t < 50*F B T*(k/2-b) →
  s + F S B + F S T + F B T = e ∧
  k^2*m < 50*(k/2*s + (m-k/2)*(e-F B T)) ∧
  k^2*(m*(k/2-b)+(m-k/2)*t) < 50*(k/2-b)*(k/2*s+(m-k/2)*e)

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
 (c : G.Coloring (Fin 3)) (u v : V),
 let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
 let d x := (N x).ncard; let E (S:Set V) := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 ∀ (g:Fin 5 → R),
 let z := (g 0).1; let A := N v∪N z; let B := {x | c x=c v}; let b := B.ncard
 let F (X Y:Set V) := ∑ x∈X.toFinset,#(Y.toFinset.filter (G.Adj x))
 let k:ℚ := n; let j := k^2
 G.CliqueFree 3 → G.Adj u v → d u≤d v → 3*n^2<25*e → 8*e≤n^2 → 4*e≤n*(d u+d v) →
 (∀ x y,G.Adj x y → d x+d y≤d u+d v) → d u+d v+R.ncard=n → n≤2*R.ncard →
 n^2<50*E R → 200*E R<9*n^2 → (∀ x,10*d x<3*n) →
 (∀ i,4*n<13*{x|c x=i}.ncard) → (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
 (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) → (∀ i,G.Adj (g i).1 (g (i+1)).1) →
 Function.Injective g → (∀ x,#(univ.filter fun i=>G.Adj x (g i).1)≤2) →
 (∀ (x:R) i,G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 → d x.1≤d (g i).1) →
 (∀ i,4*d (g i).1≤n) → c z=c v → c (g 1).1=c u → c (g 3).1=c u →
 c (g 2).1=c (g 4).1 → c (g 2).1≠c u → c (g 2).1≠c v →
 (∀ w:V → ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
 j<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 (∀ i,n<2*(d u+{x|c x=i}.ncard)) → Disjoint (N v) (N z) →
 A.ncard=d v+d z → 2*A.ncard<n → 178*n<325*(b+d v) → j*b<50*(E A*b+(k/2-A.ncard)*∑ x∈A.toFinset,#(B.toFinset.filter (G.Adj x))) → n≤2*(b+d z) →
 (∀ a (X Y : Set V),a=v∨a=z → (X⊆B∧Y⊆N a∨Y⊆B∧X⊆N a) →
 n≤2*(X.ncard+Y.ncard) → j*Y.ncard<50*F X Y*(k/2-X.ncard)) →
 (∀ a,a=v∨a=z → let S := (B∪N a)ᶜ
 ∀ T,T=B∨T=N a → 2*S.ncard≤n → n≤2*(S.ncard+T.ncard) →
 j*T.ncard<50*(E S*T.ncard+(k/2-S.ncard)*F S T)) →
 (∀ a,a=v∨a=z → let S := (B∪N a)ᶜ; let m:ℚ := (b:ℚ)+d a
 (E S:ℚ)+F S B+F S (N a)+F B (N a)=e ∧
 j*m<50*(k/2*E S+(m-k/2)*((e:ℚ)-F B (N a))) ∧
 j*(m*(k/2-b)+(m-k/2)*d a)<50*(k/2-b)*(k/2*E S+(m-k/2)*e)) →
 ∃ S:Set V,n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro count residual V _ G _ c u v g n e N d E R z A B F k
    ht huv hdu he hhi h4 hmax hR hhalf hERlo hERhi hdeg hclasses hind hpair
    hcycle hinj hfilter hreplace hlow hz hc1 hc3 hc24 hc2u hc2v hcut hroom
    hdisj hsize hsmall hcoverage hanchor hcase hfloors hpads
  classical
  have hB : G.IsIndepSet B :=
    fun _ hx _ hy _ hxy => c.valid hxy (hx.trans hy.symm)
  have hB8 := hind B hB
  have hjoint (a : V) (ha : a = v ∨ a = z) :
      let S := (B ∪ N a)ᶜ
      let m : ℚ := (B.ncard : ℚ) + d a
      let b : ℚ := B.ncard
      (E S : ℚ) + F S B + F S (N a) + F B (N a) = e ∧
      k^2*m < 50*(k/2*E S + (m-k/2)*((e:ℚ)-F B (N a))) ∧
      k^2*(m*(k/2-b)+(m-k/2)*d a) < 50*(k/2-b)*(k/2*E S+(m-k/2)*e) := by
    intro S m b
    have hac : c a = c v := by
      rcases ha with rfl | rfl
      · rfl
      · exact hz
    have hd : Disjoint B (N a) := Set.disjoint_left.mpr fun x hx hy =>
      c.valid hy (hac.trans hx.symm)
    have ha10 := hdeg a
    have ham : n ≤ 2*(B.ncard+d a) := by
      rcases ha with rfl | rfl
      · omega
      · exact hcase
    have hcard : B.ncard + d a + S.ncard = n := by
      change (B.ncard + (N a).ncard) + ((B ∪ N a)ᶜ : Set V).ncard = n
      rw [← Set.ncard_union_eq hd, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
    have hsmallS : 2*S.ncard ≤ n := by omega
    have hlargeB : n ≤ 2*(S.ncard+B.ncard) := by omega
    have hlargeN : n ≤ 2*(S.ncard+d a) := by omega
    have hBpad := hpads a ha B (Or.inl rfl) hsmallS hlargeB
    have hNpad := hpads a ha (N a) (Or.inr rfl) hsmallS hlargeN
    have hfloor := hfloors a ha B (N a) (Or.inl ⟨fun _ hx => hx, fun _ hx => hx⟩) ham
    have hmq : (k/2 : ℚ) ≤ m := by
      have hh : (n : ℚ) ≤ 2*((B.ncard:ℚ) + d a) := by exact_mod_cast ham
      change (n : ℚ)/2 ≤ (B.ncard:ℚ) + d a
      linarith only [hh]
    exact count V G B (N a) hd hB (G.isIndepSet_neighborSet_of_triangleFree ht a)
      hmq hBpad hNpad hfloor
  exact residual V G c u v g ht huv hdu he hhi h4 hmax hR hhalf hERlo hERhi hdeg
    hclasses hind hpair hcycle hinj hfilter hreplace hlow hz hc1 hc3 hc24 hc2u hc2v
    hcut hroom hdisj hsize hsmall hcoverage hanchor hcase
    (fun a X Y ha => hfloors a ha X Y) hpads hjoint

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
