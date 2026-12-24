import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-! Apply the weighted cut to the complement of the large union, padding separately with either independent side. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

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
  let n := Fintype.card V; let e := G.edgeSet.ncard; let d z := (N z).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard; let C i := {z | c z = i}
  let P := N u; let Q := N (g 0).1; let B := C (c u)
  let p := P.ncard; let q := Q.ncard; let b := B.ncard
  let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*p →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(p+d v) → 2*(p+d v) ≤ n →
  (∀ a z, G.Adj a z → d a+d z ≤ p+d v) → (∀ z, 10*d z < 3*n) →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ i, n < 2*(p+(C i).ncard)) → 25*R.ncard < 13*n →
  (∀ i, 4*n < 13*(C i).ncard) →
  (∀ a z, ¬ G.Adj a z → 2*(N a ∪ N z).ncard < n) →
  n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  (∀ z : V, #(univ.filter fun i : Fin 5 => G.Adj z (g i).1) ≤ 2) →
  (∀ (z : R) i, G.Adj (g (i-1)).1 z.1 → G.Adj (g (i+1)).1 z.1 → d z.1 ≤ d (g i).1) →
  c (g 0).1 = c u → c (g 1).1 = c v → c (g 2).1 ≠ c u → c (g 2).1 ≠ c v →
  c (g 3).1 = c v → c (g 4).1 = c (g 2).1 →
  (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ z, w z →
    (n : ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
  (∀ i, 4*d (g i).1 ≤ n) → Disjoint P Q → 2*(p+q) < n →
  n^2 < 50*x → (n^2/50+1)*b ≤ (n/2-p)*x → (n : ℚ)^2*p < 50*(x : ℚ)*((n : ℚ)/2-b) →
  m+x ≤ p*d v → m+y ≤ q*(p+d v-q) →
  (n : ℚ)^2*b < 50*((m : ℚ)*b+(n/2-((p : ℚ)+q))*(x+y)) →
  2*(q+b) < n → 26*q < 5*n →
  (n : ℚ)^2*p < 50*((y : ℚ)*p+(n/2-((q : ℚ)+b))*(m+x)) →
  400*(p+b) ≤ 221*n → 5200*p < 1273*n →
  let A := C (c v); let D := N v; let S := (A ∪ D)ᶜ
  221*n < 400*(A ∪ D).ncard → 4*n^2 < 165*E (A ∪ D) →
  (∀ T, T = A ∨ T = D → (n : ℚ)^2*T.ncard < 50*((E S : ℚ)*T.ncard +
    (n/2-(S.ncard : ℚ))*(E (S ∪ T)-(E S : ℚ)))) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro padding residual V _ G _ c u v N R g n e d E C P Q B p q b m x y
    ht huv hdu h41 hlo hhi h4 hsmall hmax hdeg hind hroom hRsize hc13 hpair hERlo hERhi
    hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis hsize
    hx50 hmixP hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hSmallU hpCap hBigV hBv165
  classical
  let A := C (c v)
  let D := N v
  let S := (A ∪ D)ᶜ
  have hAD : Disjoint A D :=
    Set.disjoint_left.mpr fun _ ha hd => c.valid hd ha.symm
  have hAi : G.IsIndepSet A :=
    fun _ ha _ hb _ hab => c.valid hab (ha.trans hb.symm)
  have hDi : G.IsIndepSet D := by
    intro a ha z hz _ haz
    exact ht {v, a, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hz, haz⟩)
  have hsum : (A ∪ D).ncard + S.ncard = n := by
    simpa only [S, Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl (A ∪ D)
  rw [Set.ncard_union_eq hAD] at hsum
  have hshort : 2*S.ncard < n := by
    change 221*n < 400*(A ∪ D).ncard at hBigV
    rw [Set.ncard_union_eq hAD] at hBigV
    omega
  have hA8 := hind A hAi
  have hD10 : 10*D.ncard < 3*n := hdeg v
  have hPad (T : Set V) (hT : T = A ∨ T = D) :
      (n : ℚ)^2*T.ncard < 50*((E S : ℚ)*T.ncard +
        (n/2-(S.ncard : ℚ))*(E (S ∪ T)-(E S : ℚ))) := by
    rcases hT with rfl | rfl
    · exact padding V G hcut S A (Set.disjoint_left.mpr fun _ hs ha => hs (Or.inl ha))
        hAi hshort (by omega)
    · exact padding V G hcut S D (Set.disjoint_left.mpr fun _ hs hd => hs (Or.inr hd))
        hDi hshort (by omega)
  exact residual V G c u v g ht huv hdu h41 hlo hhi h4 hsmall hmax hdeg hind hroom hRsize
    hc13 hpair hERlo hERhi hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis
    hsize hx50 hmixP hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hSmallU hpCap hBigV hBv165 hPad

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
