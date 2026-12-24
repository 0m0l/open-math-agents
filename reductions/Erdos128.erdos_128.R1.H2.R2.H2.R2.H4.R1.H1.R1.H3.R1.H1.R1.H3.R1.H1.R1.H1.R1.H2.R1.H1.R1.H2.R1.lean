import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-! For each anchor, pad the complement of its neighborhood and color class to half size
with either of those independent sets. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Set V),
  let n := Fintype.card V
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
  Disjoint S T → G.IsIndepSet T → 0 < T.ncard → 2*S.ncard ≤ n →
  n ≤ 2*(S.ncard+T.ncard) →
  (n : ℚ)^2*T.ncard < 50*((G.induce S).edgeSet.ncard*T.ncard +
    ((n : ℚ)/2-S.ncard)*(∑ x ∈ S.toFinset, #(T.toFinset.filter (G.Adj x)) : ℕ))

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let z := (g 0).1
  let A := N v ∪ N z; let B := {x | c x = c v}
  let F (X Y : Set V) := ∑ x ∈ X.toFinset, #(Y.toFinset.filter (G.Adj x))
  let k : ℚ := n
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(d u+d v) →
  (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
  d u+d v+R.ncard = n → n ≤ 2*R.ncard → n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ x, 10*d x < 3*n) → (∀ i, 4*n < 13*{x | c x = i}.ncard) →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  (∀ x, #(univ.filter fun i => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ i, 4*d (g i).1 ≤ n) →
  c z = c v → c (g 1).1 = c u → c (g 3).1 = c u →
  c (g 2).1 = c (g 4).1 → c (g 2).1 ≠ c u → c (g 2).1 ≠ c v →
  (∀ w : V → ℚ, (∀ x, 0≤w x ∧ w x≤1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
   k^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
  (∀ i, n < 2*(d u+{x | c x = i}.ncard)) →
  Disjoint (N v) (N z) → A.ncard = d v+d z → 2*A.ncard < n → 178*n < 325*(B.ncard+d v) →
  k^2 * B.ncard < 50 * ((E A : ℚ) * B.ncard + (k / 2 - A.ncard) *
   ∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x))) →
  n ≤ 2*(B.ncard+d z) →
  (∀ a, a = v ∨ a = z → ∀ X Y, (X ⊆ B ∧ Y ⊆ N a ∨ Y ⊆ B ∧ X ⊆ N a) →
   n ≤ 2*(X.ncard+Y.ncard) → k^2*Y.ncard < 50*(F X Y : ℚ)*(k/2-X.ncard)) →
  (∀ a, a = v ∨ a = z → let S := (B ∪ N a)ᶜ
    ∀ T, T = B ∨ T = N a → 2*S.ncard ≤ n → n ≤ 2*(S.ncard+T.ncard) →
      k^2*T.ncard < 50*(E S*T.ncard + (k/2-S.ncard)*F S T)) →
  ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro padding residual V _ G _ c u v g n e N d E R z A B F
    ht huv hdu he hhi h4 hmax hR hhalf hERlo hERhi hdeg hclasses hind hpair
    hcycle hinj hfilter hreplace hlow hz hc1 hc3 hc24 hc2u hc2v hcut hroom
    hdisj hsize hsmall hcoverage hanchor hcase hfloors
  classical
  have hPads (padding : H1) (a : V) (ha : a = v ∨ a = z) :
      let S := (B ∪ N a)ᶜ
      ∀ T, T = B ∨ T = N a → 2*S.ncard ≤ n → n ≤ 2*(S.ncard+T.ncard) →
        (n : ℚ)^2*T.ncard < 50*(E S*T.ncard+((n : ℚ)/2-S.ncard)*F S T) := by
    intro S T hT hS hST
    have hb : 0 < B.ncard := by have := hclasses (c v); omega
    have hna : 0 < (N a).ncard := by
      rcases ha with hv | hg
      · subst a
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, huv.symm⟩
      · subst a
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨(g 1).1, hcycle 0⟩
    rcases hT with rfl | rfl
    · exact padding V G S B hcut
        (Set.disjoint_left.mpr fun _ hS' hB => hS' (Or.inl hB))
        (fun _ hx _ hy _ hxy => c.valid hxy (hx.trans hy.symm)) hb hS hST
    · exact padding V G S (N a) hcut
        (Set.disjoint_left.mpr fun _ hS' hN => hS' (Or.inr hN))
        (G.isIndepSet_neighborSet_of_triangleFree ht a) hna hS hST
  exact residual V G c u v g ht huv hdu he hhi h4 hmax hR hhalf hERlo hERhi hdeg
    hclasses hind hpair hcycle hinj hfilter hreplace hlow hz hc1 hc3 hc24 hc2u hc2v
    hcut hroom hdisj hsize hsmall hcoverage hanchor hcase hfloors (hPads padding)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
