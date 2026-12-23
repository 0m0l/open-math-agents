import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! The cut between the two other colors bounds the shared class's degree sum. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (i j k : Fin 3),
  let n := Fintype.card V
  let C r : Set V := {z | c z = r}
  let D := ∑ z ∈ (C i).toFinite.toFinset, ((G.neighborSet z).ncard:ℚ)
  i ≠ j → i ≠ k → j ≠ k →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2:ℕ):ℚ) ≤ ∑ z, w z →
    (n:ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
  (n:ℚ)^2/50*((C k).ncard/((n:ℚ)/2-(C j).ncard)) < (G.edgeSet.ncard:ℚ)-D

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V),
  let N := G.neighborSet; let R := Set.univ \ (N u ∪ N v)
  ∀ (g : Fin 5 → R),
  let o := c (g 2).1
  let n := Fintype.card V; let e := G.edgeSet.ncard; let d z := (N z).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard; let C i := {z | c z = i}
  let P := N u; let Q := N (g 0).1; let B := C (c u)
  let p := P.ncard; let q := Q.ncard; let b := B.ncard
  let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v  →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(p+d v) → 2*(p+d v) ≤ n →
  (∀ a z, G.Adj a z → d a+d z ≤ p+d v) → (∀ z, 10*d z < 3*n) →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ i, n < 2*(p+(C i).ncard)) →
  (∀ i, 4*n < 13*(C i).ncard) →
  (∀ a z, ¬ G.Adj a z → 2*(N a ∪ N z).ncard < n) →
  n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  (∀ z : V, #(univ.filter fun i : Fin 5 => G.Adj z (g i).1) ≤ 2) →
  (∀ (z : R) i, G.Adj (g (i-1)).1 z.1 → G.Adj (g (i+1)).1 z.1 → d z.1 ≤ d (g i).1) →
  c (g 0).1 = c u → c (g 1).1 = c v → o ≠ c u → o ≠ c v →
  c (g 3).1 = c v → c (g 4).1 = o →
  (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2:ℕ):ℚ) ≤ ∑ z, w z →
    (n:ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
  (∀ i, 4*d (g i).1 ≤ n) → Disjoint P Q →
  (n:ℚ)^2*p < 50*(x:ℚ)*((n:ℚ)/2-b) →
  m+x ≤ p*d v → m+y ≤ q*(p+d v-q) →
  (n:ℚ)^2*b < 50*((m:ℚ)*b+(n/2-((p:ℚ)+q))*(x+y)) →
  2*(q+b) < n → 26*q < 5*n →
  (n:ℚ)^2*p < 50*((y:ℚ)*p+(n/2-((q:ℚ)+b))*(m+x)) →
  221*n < 400*(p+b) → 2*n^2 < 79*x →
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    let a := ((C i).ncard:ℚ); let s r := (n:ℚ)/2 - (C r).ncard
    (n:ℚ)^2*(a^3+(n-a)*s j*s k) < 50*(e:ℚ)*a*s j*s k) →
  let t := ((n:ℚ)/2-b)/(n-((p:ℚ)+q+b))
  let j : ℚ := (C (c v)).ncard; let k : ℚ := (C o).ncard
  let D := (e:ℚ)-(n:ℚ)^2/50*max (k/(n/2-j)) (j/(n/2-k))
  (n:ℚ)^2 < 50*(t^2*((e:ℚ)-m-x-y)+t*(1-t)*(D-x-y)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro classBound residual V _ G _ c u v N R g n e d E C P Q B p q b m x y
    ht huv hdu h41 hlo hhi h4 hsmall hmax hdeg hind hroom hRsize hc13 hpair hERlo hERhi
    hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis hsize
    hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hBigU hx79 hgap t D homit
  classical
  let j := ((C (c v)).ncard:ℚ)
  let k := ((C (c (g 2).1)).ncard:ℚ)
  let U := (e:ℚ)-(n:ℚ)^2/50*max (k/(n/2-j)) (j/(n/2-k))
  have hu : c u ≠ c v := c.valid huv
  have hleft : (n:ℚ)^2/50*(k/(n/2-j)) < (e:ℚ)-D :=
    classBound V G c (c u) (c v) (c (g 2).1) hu hc2u.symm hc2v.symm hind hcut
  have hright : (n:ℚ)^2/50*(j/(n/2-k)) < (e:ℚ)-D :=
    classBound V G c (c u) (c (g 2).1) (c v) hc2u.symm hu hc2v hind hcut
  have hD : D < U := by
    change D < (e:ℚ)-(n:ℚ)^2/50*max (k/(n/2-j)) (j/(n/2-k))
    rcases le_total (k/(n/2-j)) (j/(n/2-k)) with h | h
    · rw [max_eq_right h]
      linarith only [hright]
    · rw [max_eq_left h]
      linarith only [hleft]
  have hb : (b:ℚ) < (n:ℚ)/2 := by
    have ib : G.IsIndepSet B := fun _ ha _ hz _ haz => c.valid haz (ha.trans hz.symm)
    have h : (8:ℚ)*b < 3*n := by exact_mod_cast hind B ib
    have h' : (0:ℚ) ≤ n := by positivity
    linarith only [h,h']
  have hpq : (p:ℚ)+q < (n:ℚ)/2 := by
    have h : (2:ℚ)*((p:ℚ)+q) < n := by exact_mod_cast hsize
    linarith only [h]
  have hd : (0:ℚ) < n-((p:ℚ)+q+b) := by linarith only [hb,hpq]
  have htbox : 0 < t ∧ t < 1 :=
    ⟨div_pos (sub_pos.mpr hb) hd, (div_lt_one hd).mpr (by linarith only [hpq])⟩
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right (sub_le_sub_right hD.le x) y)
    (mul_nonneg htbox.1.le (sub_nonneg.mpr htbox.2.le))
  have hnew : (n:ℚ)^2 < 50*(t^2*((e:ℚ)-m-x-y)+t*(1-t)*(U-x-y)) := by
    change (n:ℚ)^2 < 50*(t^2*((e:ℚ)-m-x-y)+t*(1-t)*(D-x-y)) at homit
    linarith only [homit, hmul]
  exact residual V G c u v g ht huv hdu hlo hhi h4 hsmall hmax hdeg hind hroom hc13 hpair
    hERlo hERhi hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis
    hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hBigU hx79 hgap hnew


end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
