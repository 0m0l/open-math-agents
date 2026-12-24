import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-! Give simultaneous weight to the two independent sets outside the core. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
 let n := Fintype.card V
 let E (S : Set V) := (G.induce S).edgeSet.ncard
 let F (X Y : Set V) := ∑ x ∈ X.toFinset, #(Y.toFinset.filter (G.Adj x))
 (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
   (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
 ∀ S B P : Set V, Disjoint S B → Disjoint S P → Disjoint B P →
 G.IsIndepSet B → G.IsIndepSet P →
 ∀ a b : ℚ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
 (n : ℚ)/2 ≤ S.ncard+a*B.ncard+b*P.ncard →
 (n : ℚ)^2 < 50*(E S+a*F S B+b*F S P+a*b*F B P)

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E S := (G.induce S).edgeSet.ncard
  let R : Set V := Set.univ \ (N u ∪ N v)
  ∀ g : Fin 5 → R, let z := (g 0).1
  let A := N v ∪ N z; let C i := {x | c x = i}; let B := C (c v); let P := N v; let S := (P ∪ B)ᶜ
  let F (X Y : Set V) := ∑ x ∈ X.toFinset, #(Y.toFinset.filter (G.Adj x))
  let k : ℚ := n
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(d u+d v) →
  (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
  d u+d v+R.ncard = n → n ≤ 2*R.ncard → n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ x, 10*d x < 3*n) → (∀ i, 4*n < 13*(C i).ncard) →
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
  (∀ i, n < 2*(d u+(C i).ncard)) →
  Disjoint (N v) (N z) → A.ncard = d v+d z → 2*A.ncard < n → 178*n < 325*(B.ncard+d v) →
  k^2 * B.ncard < 50*(E A*B.ncard+(k/2-A.ncard)*F A B) →
  2*(B.ncard+d z) < n → 26*d z < 5*n →
  (∀ X Y, (X ⊆ B ∧ Y ⊆ P ∨ Y ⊆ B ∧ X ⊆ P) → n ≤ 2*(X.ncard+Y.ncard) →
   k^2*Y.ncard < 50*F X Y*(k/2-X.ncard)) →
  k^2 < 50*(E S+(k/2-S.ncard)*(k/2-d v)) →
  k^2*d v < 50*(E S*d v+(k/2-S.ncard)*F P S) →
  (∀ W, (W = S ∨ W = (A ∪ B)ᶜ) → ∀ a b : ℚ, 0≤a → a≤1 → 0≤b → b≤1 →
   k/2 ≤ W.ncard+a*B.ncard+b*d v → k^2 < 50*(E W+a*F W B+b*F W P+a*b*F B P)) →
  ∃ T : Set V, n ≤ 2*T.ncard+1 ∧ 50*E T ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro mixed residual V _ G _ c u v g n e N d E R z A B S F
    htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow
    h0 h1 h3 h4c h2u h2v hcut hroom hdisj hAsize hAsmall
    hcoverage hanchor hshort hz hfloors hComplement hPcut
  classical
  let P := N v
  have hPB : Disjoint B P :=
    Set.disjoint_left.mpr fun _ hb hp => c.valid hp hb.symm
  have hB : G.IsIndepSet B :=
    fun _ hx _ hy _ hxy => c.valid hxy (hx.trans hy.symm)
  have hP : G.IsIndepSet P := G.isIndepSet_neighborSet_of_triangleFree htri v
  have hMix (W : Set V) (hW : W = S ∨ W = (A ∪ B)ᶜ) :
      ∀ a b : ℚ, 0≤a → a≤1 → 0≤b → b≤1 →
      (n : ℚ)/2 ≤ W.ncard+a*B.ncard+b*d v →
      (n : ℚ)^2 < 50*(E W+a*F W B+b*F W P+a*b*F B P) := by
    have hWB : Disjoint W B := by
      rcases hW with rfl | rfl <;>
        exact Set.disjoint_left.mpr fun _ hx hy => hx (Or.inr hy)
    have hWP : Disjoint W P := by
      rcases hW with rfl | rfl
      · exact Set.disjoint_left.mpr fun _ hx hy => hx (Or.inl hy)
      · exact Set.disjoint_left.mpr fun _ hx hy => hx (Or.inl (Or.inl hy))
    exact mixed V G hcut W B P hWB hWP hPB hB hP
  have hCross : F A B = ∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x)) := by
    unfold F
    refine Finset.sum_congr ?_ ?_
    · ext x
      simp only [Set.mem_toFinset]
    · intro x _
      congr 1
      ext y
      simp only [Finset.mem_filter, Set.mem_toFinset]
  rw [← hCross] at hanchor
  exact residual V G c u v g htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c h2u h2v
    hcut hroom hdisj hAsize hAsmall hcoverage hanchor hshort hz hfloors hComplement hPcut hMix

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
