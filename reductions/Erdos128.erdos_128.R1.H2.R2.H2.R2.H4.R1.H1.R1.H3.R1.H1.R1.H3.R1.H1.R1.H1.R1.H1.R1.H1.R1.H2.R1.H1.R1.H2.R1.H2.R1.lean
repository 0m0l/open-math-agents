import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-! Fill half the vertices while assigning zero weight to both anchor neighborhoods. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (P Q B : Set V),
    let n := Fintype.card V
    let E (S : Set V) := ((G.induce S).edgeSet.ncard : ℚ)
    let p := (P.ncard:ℚ); let q := (Q.ncard:ℚ); let b := (B.ncard:ℚ)
    let t := ((n:ℚ)/2-b)/(n-(p+q+b))
    let D := ∑ z ∈ B.toFinite.toFinset, ((G.neighborSet z).ncard:ℚ)
    let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B)
    G.IsIndepSet P → G.IsIndepSet Q → G.IsIndepSet B →
    Disjoint P Q → Disjoint P B → Disjoint Q B →
    b < (n:ℚ)/2 → p+q < (n:ℚ)/2 →
    (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2:ℕ):ℚ) ≤ ∑ z, w z →
      (n:ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
    (n:ℚ)^2 < 50*(t^2*((G.edgeSet.ncard:ℚ)-m-x-y)+t*(1-t)*(D-x-y))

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
  (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2:ℕ):ℚ) ≤ ∑ z, w z →
    (n:ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
  (∀ i, 4*d (g i).1 ≤ n) → Disjoint P Q → 2*(p+q) < n →
  (n:ℚ)^2*p < 50*(x:ℚ)*((n:ℚ)/2-b) →
  m+x ≤ p*d v → m+y ≤ q*(p+d v-q) →
  (n:ℚ)^2*b < 50*((m:ℚ)*b+(n/2-((p:ℚ)+q))*(x+y)) →
  2*(q+b) < n → 26*q < 5*n →
  (n:ℚ)^2*p < 50*((y:ℚ)*p+(n/2-((q:ℚ)+b))*(m+x)) →
  221*n < 400*(p+b) → 2*n^2 < 79*x →
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    let a := ((C i).ncard:ℚ); let s r := (n:ℚ)/2 - (C r).ncard
    (n:ℚ)^2*(a^3+((n:ℚ)-a)*s j*s k) < 50*(e:ℚ)*a*s j*s k) →
  let t := ((n:ℚ)/2-b)/(n-((p:ℚ)+q+b))
  let D := ∑ z ∈ B.toFinite.toFinset, (d z:ℚ)
  (n:ℚ)^2 < 50*(t^2*((e:ℚ)-m-x-y)+t*(1-t)*(D-x-y)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro omitAnchors residual V _ G _ c u v N R g n e d E C P Q B p q b m x y
    ht huv hdu h41 hlo hhi h4 hsmall hmax hdeg hind hroom hRsize hc13 hpair hERlo hERhi
    hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis hsize
    hx50 hmixP hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hBigU hx79 hfloor hgap
  classical
  have ip : G.IsIndepSet P := fun a ha z hz _ haz =>
    not_adj_of_cliqueFree_three ht ((show G.Adj u a from ha).symm) hz haz
  have iq : G.IsIndepSet Q := fun a ha z hz _ haz =>
    not_adj_of_cliqueFree_three ht ((show G.Adj (g 0).1 a from ha).symm) hz haz
  have ib : G.IsIndepSet B := fun _ ha _ hz _ haz => c.valid haz (ha.trans hz.symm)
  have dpb : Disjoint P B := Set.disjoint_left.mpr fun _ ha hb => c.valid ha hb.symm
  have dqb : Disjoint Q B := Set.disjoint_left.mpr fun _ ha hb => c.valid ha (hc0.trans hb.symm)
  have hb : (b:ℚ) < (n:ℚ)/2 := by
    have h : (8:ℚ)*b < 3*n := by exact_mod_cast hind B ib
    linarith
  have hpq : (p:ℚ)+q < (n:ℚ)/2 := by
    have h : (2:ℚ)*((p:ℚ)+q) < n := by exact_mod_cast hsize
    linarith
  exact residual V G c u v g ht huv hdu h41 hlo hhi h4 hsmall hmax hdeg hind hroom hRsize
    hc13 hpair hERlo hERhi hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis
    hsize hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hBigU hx79 hgap
    (omitAnchors V G P Q B ip iq ib hdis dpb dqb hb hpq hcut)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
