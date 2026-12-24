import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-! Apply the half-set cut to the complement of the large union, padding separately with each independent side. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
  let n := Fintype.card V
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ z, w z →
    (n : ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
  ∀ S T : Set V, Disjoint S T → G.IsIndepSet T →
  2*S.ncard < n → n ≤ 2*(S.ncard+T.ncard) →
  (n : ℚ)^2*T.ncard < 50*((E S : ℚ)*T.ncard +
    (n/2-(S.ncard : ℚ))*(E (S ∪ T)-(E S : ℚ)))

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V),
  let N := G.neighborSet; let R := Set.univ \ (N u ∪ N v)
  ∀ (g : Fin 5 → R),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let d w := (N w).ncard
  let E S := (G.induce S).edgeSet.ncard; let C i := {w | c w = i}
  let P := N u; let Q := N (g 0).1; let I := P ∩ Q; let B := C (c u)
  let p := P.ncard; let q := Q.ncard; let o := I.ncard; let b := B.ncard
  let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B); let z := E (I ∪ B)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(p+d v) → 2*(p+d v) ≤ n →
  (∀ a w, G.Adj a w → d a+d w ≤ p+d v) → (∀ w, 10*d w < 3*n) →
  (∀ J, G.IsIndepSet J → 8*J.ncard < 3*n) → (∀ i, n < 2*(p+(C i).ncard)) →
  25*R.ncard < 13*n → (∀ i, 4*n < 13*(C i).ncard) →
  (∀ a w, ¬ G.Adj a w → 2*(N a ∪ N w).ncard < n) → n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  (∀ w, #(univ.filter fun i : Fin 5 => G.Adj w (g i).1) ≤ 2) →
  (∀ (w : R) i, G.Adj (g (i-1)).1 w.1 → G.Adj (g (i+1)).1 w.1 → d w.1 ≤ d (g i).1) →
  c (g 0).1 = c u → c (g 1).1 = c v → c (g 2).1 ≠ c u → c (g 2).1 ≠ c v →
  c (g 3).1 = c v → c (g 4).1 = c (g 2).1 →
  (∀ w : V → ℚ, (∀ a, 0 ≤ w a ∧ w a ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ a, w a →
    (n : ℚ)^2 < 25*∑ a, ∑ a2, if G.Adj a a2 then w a*w a2 else 0) →
  (∀ i, 4*d (g i).1 ≤ n) → 1 ≤ o → 2*(p+q-o) < n →
  (n : ℚ)^2*p < 50*(x : ℚ)*((n : ℚ)/2-b) →
  2*o ≤ z → m+x ≤ (p-o)*d v+z → z ≤ o*d v → m+y ≤ (q-o)*(p+d v-q)+z → z ≤ o*(p+d v-q) →
  (n : ℚ)^2*b < 50*((m : ℚ)*b+((n : ℚ)/2-((p : ℚ)+q-o))*((x : ℚ)+y-z)) →
  n ≤ 2*(q+b) → n^2 < 50*y →
  (n : ℚ)^2*b < 50*(y : ℚ)*((n : ℚ)/2-q) → (n : ℚ)^2*q < 50*(y : ℚ)*((n : ℚ)/2-b) →
  let S := (P ∪ B)ᶜ
  221*n < 400*(p+b) → 2*n^2 < 79*x →
  (∀ T, T = P ∨ T = B → (n : ℚ)^2*T.ncard < 50*((E S : ℚ)*T.ncard +
    (n/2-(S.ncard : ℚ))*(E (S ∪ T)-(E S : ℚ)))) → ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro padding residual V _ G _ c u v N R g n e d E C P Q I B p q o b m x y z
    ht huv hdu h41 hlo hhi h4 hsmall h12 hmax hdeg hind hroom hRsize hc13 hpair hERlo hERhi
    hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow ho hop hoq hsize
    hx50 hcutBP hzlo hbudgetP hzP hbudgetQ hzQ hanchor hqb hq8 hy50 hcutQB hcutBQ hBigU hx79
  classical
  let S := (P ∪ B)ᶜ
  have hPB : Disjoint P B :=
    Set.disjoint_left.mpr fun _ hp hb => c.valid hp hb.symm
  have hPi : G.IsIndepSet P := by
    intro a ha w hw _ haw
    exact ht {u, a, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hw, haw⟩)
  have hBi : G.IsIndepSet B :=
    fun _ ha _ hb _ hab => c.valid hab (ha.trans hb.symm)
  have hsum : p + b + S.ncard = n := by
    have h := Set.ncard_add_ncard_compl (P ∪ B)
    rw [Set.ncard_union_eq hPB, Nat.card_eq_fintype_card] at h
    exact h
  have hshort : 2*S.ncard < n := by omega
  have hB8 : 8*b < 3*n := hind B hBi
  have hP4 : 4*p ≤ n := by
    have hpd : p ≤ d v := hdu
    omega
  have hPad (T : Set V) (hT : T = P ∨ T = B) :
      (n : ℚ)^2*T.ncard < 50*((E S : ℚ)*T.ncard +
        (n/2-(S.ncard : ℚ))*(E (S ∪ T)-(E S : ℚ))) := by
    rcases hT with rfl | rfl
    · exact padding V G hcut S P (Set.disjoint_left.mpr fun _ hs hp => hs (Or.inl hp))
        hPi hshort (by change n ≤ 2*(S.ncard+p); omega)
    · exact padding V G hcut S B (Set.disjoint_left.mpr fun _ hs hb => hs (Or.inr hb))
        hBi hshort (by change n ≤ 2*(S.ncard+b); omega)
  exact residual V G c u v g ht huv hdu hlo hhi h4 hsmall hmax hdeg hind hroom hRsize
    hc13 hpair hERlo hERhi hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow ho
    hsize hcutBP hzlo hbudgetP hzP hbudgetQ hzQ hanchor hqb hy50 hcutQB hcutBQ hBigU hx79 hPad

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
