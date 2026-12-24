import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-! Account for the edges across the large union and its complement. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A D : Set V) (M : ℕ), Disjoint A D → G.IsIndepSet A → G.IsIndepSet D →
  (∀ z ∈ D, (G.neighborSet z).ncard ≤ M) →
  let E (T : Set V) := (G.induce T).edgeSet.ncard
  let S := (A ∪ D)ᶜ
  E (S ∪ A) + E (S ∪ D) + E (A ∪ D) = G.edgeSet.ncard + E S ∧
  E (S ∪ D) + E (A ∪ D) ≤ E S + D.ncard*M

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V),
  let N := G.neighborSet; let R := Set.univ \ (N u∪N v)
  ∀ (g : Fin 5 → R),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let d z := (N z).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard; let C i := {z | c z=i}
  let P := N u; let Q := N (g 0).1; let B := C (c u)
  let p := P.ncard; let q := Q.ncard; let b := B.ncard
  let m := E (P∪Q); let x := E (P∪B); let y := E (Q∪B)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 9*n < 50*p →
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
  (∀ i : Fin 5, c (g i).1 = ![c u,c v,c (g 2).1,c v,c (g 2).1] i) →
  c (g 2).1 ≠ c u → c (g 2).1 ≠ c v →
  (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ z, w z →
    (n : ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
  (∀ i, 4*d (g i).1 ≤ n) → Disjoint P Q → 2*(p+q) < n →
  n^2 < 50*x → (n^2/50+1)*b ≤ (n/2-p)*x → (n : ℚ)^2*p < 50*(x : ℚ)*(n/2-b) →
  m+x≤p*d v → m+y≤q*(p+d v-q) →
  (n : ℚ)^2*b < 50*((m : ℚ)*b+(n/2-(p+q))*(x+y)) →
  2*(q+b) < n → 26*q < 5*n →
  (n : ℚ)^2*p < 50*((y : ℚ)*p+(n/2-(q+b))*(m+x)) →
  400*(p+b) ≤ 221*n → 5200*p < 1273*n →
  let A := C (c v); let D := N v; let S := (A∪D)ᶜ
  let s := E S; let f := E (S∪D); let j := E (A∪D)
  221*n < 400*(A∪D).ncard → 4*n^2 < 165*j →
  (∀ T, T = A ∨ T = D → (n : ℚ)^2*T.ncard < 50*((s : ℚ)*T.ncard +
    (n/2-S.ncard)*(E (S∪T)-(s : ℚ)))) →
  E (S∪A)+f+j = e+s → f+j ≤ s+d v*p → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro accounting residual V _ G _ c u v N R g n e d E C P Q B p q b m x y
    ht huv hdu h41 hlo hhi h4 hsmall hmax hdeg hind hroom hRsize hc13 hpair hERlo hERhi
    hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis hsize
    hx50 hmixP hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hSmallU hpCap
    A D S hBigV hBv165 hPad
  classical
  have hAD : Disjoint A D :=
    Set.disjoint_left.mpr fun _ ha hd => c.valid hd ha.symm
  have hAi : G.IsIndepSet A :=
    fun _ ha _ hb _ hab => c.valid hab (ha.trans hb.symm)
  have hDi : G.IsIndepSet D := G.isIndepSet_neighborSet_of_triangleFree ht v
  have hdegD (z : V) (hz : z ∈ D) : d z ≤ p := by
    have h := hmax v z hz
    change d v + d z ≤ p + d v at h
    omega
  obtain ⟨hSum, hBudget⟩ := accounting V G A D p hAD hAi hDi hdegD
  have hp18 : 9*n < 50*p := by
    have he : 12*n^2 < 25*(n*(p+d v)) := by nlinarith only [hlo, h4]
    have hs : 12*n < 25*(p+d v) := Nat.lt_of_mul_lt_mul_left (by
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, pow_two] using he)
    have hv := hdeg v
    omega
  have hc (i : Fin 5) : c (g i).1 = ![c u,c v,c (g 2).1,c v,c (g 2).1] i := by
    fin_cases i <;> first | exact hc0 | exact hc1 | rfl | exact hc3 | exact hc4
  exact residual V G c u v g ht huv hdu hp18 hlo hhi h4 hsmall hmax hdeg hind hroom hRsize
    hc13 hpair hERlo hERhi hcycle hinj hfilter hreplace hc hc2u hc2v hcut hlow hdis
    hsize hx50 hmixP hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hSmallU hpCap
    hBigV hBv165 hPad hSum hBudget

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
