import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-! Minimize the mixed cuts at fixed total mass. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
 ∀ b p t f c d e k : ℚ,
  0 < b → 0 < p → 0 ≤ t → t ≤ b → t ≤ p → 0 ≤ f → 0 ≤ c → 0 ≤ d →
  ((∀ a q : ℚ, 0 ≤ a → a ≤ 1 → 0 ≤ q → q ≤ 1 → t ≤ a*b+q*p →
    k < e+a*c+q*d+a*q*f) ↔
  k < e+t*min (c/b) (d/p))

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
  (∀ W, (W = S ∨ W = (A ∪ B)ᶜ) →
   k^2 < 50*(E W+(k/2-W.ncard)*min ((F W B : ℚ)/B.ncard) ((F W P : ℚ)/d v))) →
  ∃ T : Set V, n ≤ 2*T.ncard+1 ∧ 50*E T ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro opt residual V _ G _ c u v n e N d E R g z A C B P S F k
    htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper hdeg hclasses hind
    hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c h2u h2v hcut hroom
    hdisj hAsize hAsmall hcoverage hanchor hshort hz hfloors hComplement hPcut hMix
  classical
  have hPB : Disjoint P B :=
    Set.disjoint_left.mpr fun _ hx hy => c.valid hx hy.symm
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hx' : x ∈ N v ∨ x ∈ N z := hx
    have hy' : c x = c v := hy
    exact hx'.elim (fun h => c.valid h hy'.symm)
      (fun h => c.valid h (h0.trans hy'.symm))
  have hsum : d v + B.ncard + S.ncard = n := by
    have h := Set.ncard_add_ncard_compl (P ∪ B)
    rw [Set.ncard_union_eq hPB, Nat.card_eq_fintype_card] at h
    exact h
  have hsumA : d v + d z + B.ncard + ((A ∪ B)ᶜ : Set V).ncard = n := by
    have h := Set.ncard_add_ncard_compl (A ∪ B)
    rw [Set.ncard_union_eq hAB, hAsize, Nat.card_eq_fintype_card] at h
    exact h
  have hb : (0 : ℚ) < B.ncard := by
    have h := hclasses (c v)
    change 4*n < 13*B.ncard at h
    exact_mod_cast (show 0 < B.ncard by omega)
  have hp : (0 : ℚ) < d v := by
    have hv : u ∈ N v := huv.symm
    exact_mod_cast (Set.ncard_pos (s := N v)).2 ⟨u, hv⟩
  have hOpt (W : Set V) (hW : W = S ∨ W = (A ∪ B)ᶜ) :
      k^2 < 50*(E W+(k/2-W.ncard)*min ((F W B : ℚ)/B.ncard) ((F W P : ℚ)/d v)) := by
    have ht : 2*W.ncard ≤ n := by rcases hW with rfl | rfl <;> omega
    have htb : n ≤ 2*(W.ncard+B.ncard) := by rcases hW with rfl | rfl <;> omega
    have htp : n ≤ 2*(W.ncard+d v) := by rcases hW with rfl | rfl <;> omega
    have htQ : (2 : ℚ)*W.ncard ≤ k := by dsimp only [k]; exact_mod_cast ht
    have htbQ : k ≤ (2 : ℚ)*(W.ncard+B.ncard) := by dsimp only [k]; exact_mod_cast htb
    have htpQ : k ≤ (2 : ℚ)*(W.ncard+d v) := by dsimp only [k]; exact_mod_cast htp
    have h := (opt B.ncard (d v) (k/2-W.ncard) (F B P) (F W B) (F W P) (E W) (k^2/50)
      hb hp (by linarith only [htQ]) (by linarith only [htbQ]) (by linarith only [htpQ])
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp
    have hmin := h fun a q ha ha' hq hq' hmass => by
      have hcut := hMix W hW a q ha ha' hq hq' (by linarith only [hmass])
      linarith only [hcut]
    linarith only [hmin]
  exact residual V G c u v g htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c h2u h2v
    hcut hroom hdisj hAsize hAsmall hcoverage hanchor hshort hz hfloors hComplement hPcut hOpt

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
