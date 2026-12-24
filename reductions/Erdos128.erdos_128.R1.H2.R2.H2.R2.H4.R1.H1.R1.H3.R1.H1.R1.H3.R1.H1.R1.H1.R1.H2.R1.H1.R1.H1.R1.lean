import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
Apply half-set cuts to the complement of the color class and the neighborhood of v.
Use the neighborhood union bound to cap its edges into the color class.
-/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
  let n := Fintype.card V
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ z, w z →
    (n : ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
  ∀ S T : Set V, Disjoint S T → G.IsIndepSet T →
  2*S.ncard < n → n ≤ 2*(S.ncard+T.ncard) →
  (n : ℚ)^2*T.ncard < 50*((E S : ℚ)*T.ncard +
    (n/2-(S.ncard : ℚ))*(↑(∑ x ∈ T.toFinset, #(S.toFinset.filter (G.Adj x))) : ℚ))

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let z := (g 0).1
  let A := N v ∪ N z; let B := {x | c x = c v}; let S := (N v ∪ B)ᶜ
  let F (X Y : Set V) := ∑ x ∈ X.toFinset, #(Y.toFinset.filter (G.Adj x))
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
   (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
  (∀ i, n < 2*(d u+{x | c x = i}.ncard)) →
  Disjoint (N v) (N z) → A.ncard = d v+d z → 2*A.ncard < n → 178*n < 325*(B.ncard+d v) →
  (n : ℚ)^2 * B.ncard < 50 * ((E A : ℚ) * B.ncard + ((n : ℚ) / 2 - A.ncard) *
   ∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x))) →
  2*(B.ncard+d z) < n → 26*d z < 5*n →
  (∀ X Y, (X ⊆ B ∧ Y ⊆ N v ∨ Y ⊆ B ∧ X ⊆ N v) → n ≤ 2*(X.ncard+Y.ncard) →
   (n : ℚ)^2*Y.ncard < 50*(F X Y : ℚ)*((n : ℚ)/2-X.ncard)) →
  (n : ℚ)^2 < 50*(E S+(n/2-(S.ncard : ℚ))*(n/2-(d v : ℚ))) →
  (n : ℚ)^2*d v < 50*((E S : ℚ)*d v+(n/2-(S.ncard : ℚ))*(F (N v) S : ℚ)) →
  ∃ T : Set V, n ≤ 2*T.ncard+1 ∧ 50*E T ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro padding residual V _ G _ c u v g n e N d E R z A B F htri huv hdu he hupper h4 hmax
    hR hhalf hRE hREupper hdeg hclasses hind hpair hcycle hinj hfilter hreplace
    hlow h0 h1 h3 h4c h2u h2v hcut hroom hdisj hAsize hAsmall hcoverage
    hanchor hshort hz hfloors
  classical
  let P := N v
  let S := (P ∪ B)ᶜ
  have hPB : Disjoint P B :=
    Set.disjoint_left.mpr fun _ hp hb => c.valid hp hb.symm
  have hPi : G.IsIndepSet P := G.isIndepSet_neighborSet_of_triangleFree htri v
  have hBi : G.IsIndepSet B :=
    fun _ ha _ hb _ hab => c.valid hab (ha.trans hb.symm)
  have hsum : d v + B.ncard + S.ncard = n := by
    have h := Set.ncard_add_ncard_compl (P ∪ B)
    rw [Set.ncard_union_eq hPB, Nat.card_eq_fintype_card] at h
    exact h
  have hS : 2*S.ncard < n := by omega
  have hBsize : 8*B.ncard < 3*n := hind B hBi
  have hPsize : 10*d v < 3*n := hdeg v
  have hb : 4*n < 13*B.ncard := hclasses (c v)
  have hSP : n ≤ 2*(S.ncard+d v) := by omega
  have hSB : n ≤ 2*(S.ncard+B.ncard) := by omega
  have hBcut := padding V G hcut S B
    (Set.disjoint_left.mpr fun _ hs hb => hs (Or.inr hb)) hBi hS hSB
  have hPcut := padding V G hcut S P
    (Set.disjoint_left.mpr fun _ hs hp => hs (Or.inl hp)) hPi hS hSP
  have hRow (x : V) (hx : x ∈ B.toFinset) :
      2 * #(S.toFinset.filter (G.Adj x)) + 2*d v ≤ n := by
    have hxmem : x ∈ B := Set.mem_toFinset.mp hx
    have hx' : c x = c v := hxmem
    have hn := hpair v x (fun h => c.valid h hx'.symm)
    have hEq : S.toFinset.filter (G.Adj x) = (S ∩ N x).toFinset := by
      ext y
      simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff]
      rfl
    have hD : Disjoint P (S ∩ N x) :=
      Set.disjoint_left.mpr fun _ hp hy => hy.1 (Or.inl hp)
    have hU : P ∪ (S ∩ N x) ⊆ N v ∪ N x := by
      rintro y (hy | hy)
      · exact Or.inl hy
      · exact Or.inr hy.2
    have hC := Set.ncard_le_ncard hU (Set.toFinite _)
    rw [Set.ncard_union_eq hD, Set.ncard_eq_toFinset_card' (S ∩ N x), ← hEq] at hC
    change d v + _ ≤ _ at hC
    omega
  have hBound : 2*F B S + 2*d v*B.ncard ≤ n*B.ncard := by
    have hs := Finset.sum_le_sum (s := B.toFinset) hRow
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, ← Set.ncard_eq_toFinset_card'] at hs
    have hF : F B S = ∑ x ∈ B.toFinset, #(S.toFinset.filter (G.Adj x)) := by
      unfold F
      refine Finset.sum_congr ?_ ?_
      · ext x
        simp only [Set.mem_toFinset]
      · intro x _
        congr 1
        ext y
        simp only [Finset.mem_filter, Set.mem_toFinset]
    rw [hF, mul_comm (2*d v) B.ncard, mul_comm n B.ncard]
    exact hs
  have hBoundQ : (F B S : ℚ) ≤ (n/2-(d v : ℚ))*B.ncard := by
    have h : (2 : ℚ)*F B S+2*d v*B.ncard ≤ (n : ℚ)*B.ncard := by exact_mod_cast hBound
    nlinarith only [h]
  have hSlack : 0 ≤ (n : ℚ)/2-S.ncard := by
    have h : (2 : ℚ)*S.ncard < n := by exact_mod_cast hS
    linarith
  have hbpos : (0 : ℚ) < B.ncard := by
    have h : 0 < B.ncard := by omega
    exact_mod_cast h
  have hComplement : (n : ℚ)^2 < 50*(E S+(n/2-(S.ncard : ℚ))*(n/2-(d v : ℚ))) := by
    change (n : ℚ)^2*B.ncard < 50*((E S : ℚ)*B.ncard +
      (n/2-(S.ncard : ℚ))*(F B S : ℚ)) at hBcut
    have hm := mul_le_mul_of_nonneg_left hBoundQ hSlack
    refine lt_of_mul_lt_mul_right (a := (B.ncard : ℚ)) ?_ hbpos.le
    nlinarith only [hm, hBcut]
  exact residual V G c u v g htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c h2u h2v hcut
    hroom hdisj hAsize hAsmall hcoverage hanchor hshort hz hfloors hComplement hPcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
