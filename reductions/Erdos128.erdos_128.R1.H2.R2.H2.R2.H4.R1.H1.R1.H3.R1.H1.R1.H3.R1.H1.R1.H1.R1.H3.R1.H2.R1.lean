import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1

/-!
Use the color of v and the neighborhoods of v and one of the two cycle
vertices of that color. One of these sets contains more than 221/400 of
the vertices, since the two sets cover W and both contain the base set.
-/

open scoped Classical
open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let N := G.neighborSet; let d x := (N x).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let p x := (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  let B := {x | c x = c v} ∪ N v
  let X := B ∪ N (g 2).1; let Y := B ∪ N (g 4).1
  let U := {x | c x = c u} ∪ N u ∪ N (g 1).1 ∪ N (g 3).1
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*d u →
  let e := G.edgeSet.ncard
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(d u+d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u+d v+R.ncard = n → n ≤ 2*R.ncard → 25*R.ncard < 13*n → n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ x, 10*d x < 3*n) → (∀ i, n < 4*({x | c x = i} : Set V).ncard) →
  (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  c (g 0).1 ≠ c u ∧ c (g 0).1 ≠ c v ∧ c (g 1).1 = c u ∧ c (g 2).1 = c v ∧
   c (g 3).1 = c u ∧ c (g 4).1 = c v →
  (∀ i, 4*d (g i).1 ≤ n) →
  (∀ x : V, #(univ.filter fun i : Fin 5 => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
   (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
   (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
   ∀ T : Set V, Disjoint S T → G.IsIndepSet T → S.ncard ≤ n/2 → n/2 ≤ S.ncard+T.ncard →
   (n^2/50+1)*T.ncard ≤ T.ncard*E S + (n/2-S.ncard)*(E (S∪T)-E S)) →
  U.ncard < (X ∪ Y).ncard → Y.ncard ≤ X.ncard → 221*n < 400*X.ncard → n^2 < 50*E X →
  ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let N := G.neighborSet; let d x := (N x).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let p x := (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  let B := {x | c x = c v} ∪ N v
  let X := B ∪ N (g 4).1; let Y := B ∪ N (g 2).1
  let U := {x | c x = c u} ∪ N u ∪ N (g 1).1 ∪ N (g 3).1
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*d u →
  let e := G.edgeSet.ncard
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(d u+d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u+d v+R.ncard = n → n ≤ 2*R.ncard → 25*R.ncard < 13*n → n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ x, 10*d x < 3*n) → (∀ i, n < 4*({x | c x = i} : Set V).ncard) →
  (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  c (g 0).1 ≠ c u ∧ c (g 0).1 ≠ c v ∧ c (g 1).1 = c u ∧ c (g 2).1 = c v ∧
   c (g 3).1 = c u ∧ c (g 4).1 = c v →
  (∀ i, 4*d (g i).1 ≤ n) →
  (∀ x : V, #(univ.filter fun i : Fin 5 => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
   (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
   (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
   ∀ T : Set V, Disjoint S T → G.IsIndepSet T → S.ncard ≤ n/2 → n/2 ≤ S.ncard+T.ncard →
   (n^2/50+1)*T.ncard ≤ T.ncard*E S + (n/2-S.ncard)*(E (S∪T)-E S)) →
  U.ncard < (X ∪ Y).ncard → Y.ncard ≤ X.ncard → 221*n < 400*X.ncard → n^2 < 50*E X →
  ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h2 h4 V instV G instG c u v g n e N d E R q p cov U W ht huv hdu h41 hlo hhi h4e
    hmax hcard hhalf hsize hrlo hrhi hdeg hc hind hnonadj hcycle hinj hcolors hlow hfilter hrep hp hq hUW _ _
  let A : Set V := {x | c x = c u}
  let C : Set V := {x | c x = c v}
  let D : Set V := {x | c x = c (g 0).1}
  let B := C ∪ N v
  let X := B ∪ N (g 2).1
  let Y := B ∪ N (g 4).1
  have hac : Disjoint A C :=
    Set.disjoint_left.mpr fun _ ha hc' => c.valid huv (ha.symm.trans hc')
  have hdac : Disjoint (A ∪ C) D := by
    apply Set.disjoint_left.mpr
    rintro x (ha | hc') hd
    · exact hcolors.1 (hd.symm.trans ha)
    · exact hcolors.2.1 (hd.symm.trans hc')
  have hcover : (A ∪ C) ∪ D = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact (by decide : ∀ a b s x : Fin 3, a ≠ b → s ≠ a → s ≠ b →
      (x = a ∨ x = b) ∨ x = s) (c u) (c v) (c (g 0).1) (c x)
      (c.valid huv) hcolors.1 hcolors.2.1
  have hcolorsCard : A.ncard + C.ncard + D.ncard = n := by
    rw [← Set.ncard_union_eq hac, ← Set.ncard_union_eq hdac, hcover, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have hD : 8 * D.ncard < 3 * n := by
    apply hind
    intro x hx y hy _ hxy
    exact c.valid hxy (hx.trans hy.symm)
  have hAV : A.ncard + d u ≤ U.ncard := by
    have dis : Disjoint A (N u) :=
      Set.disjoint_left.mpr fun _ ha hn => c.valid hn ha.symm
    change A.ncard + (N u).ncard ≤ U.ncard
    rw [← Set.ncard_union_eq dis]
    exact Set.ncard_le_ncard (fun _ hx => Or.inl (Or.inl hx))
  have hB : C.ncard + d v = B.ncard := by
    have dis : Disjoint C (N v) :=
      Set.disjoint_left.mpr fun _ hc' hn => c.valid hn hc'.symm
    exact (Set.ncard_union_eq dis).symm
  have hsum : 221 * n < 200 * (W.ncard + B.ncard) := by omega
  have hUnion : X ∪ Y = W := by
    ext x
    change ((x ∈ B ∨ x ∈ N (g 2).1) ∨ (x ∈ B ∨ x ∈ N (g 4).1)) ↔
      ((x ∈ B ∨ x ∈ N (g 2).1) ∨ x ∈ N (g 4).1)
    tauto
  have hInter : B.ncard ≤ (X ∩ Y).ncard :=
    Set.ncard_le_ncard (fun _ hx => ⟨Or.inl hx, Or.inl hx⟩)
  have hpair : W.ncard + (X ∩ Y).ncard = X.ncard + Y.ncard := by
    rw [← hUnion]
    exact Set.ncard_union_add_ncard_inter X Y
  by_contra hno
  have dense (S : Set V) (hs : 221 * n < 400 * S.ncard) : n ^ 2 < 50 * E S := by
    by_contra! hE
    exact hno ⟨S, by omega, hE⟩
  by_cases hYX : Y.ncard ≤ X.ncard
  · have hx : 221 * n < 400 * X.ncard := by omega
    exact hno (h2 V G c u v g ht huv hdu h41 hlo hhi h4e hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hnonadj hcycle hinj hcolors hlow hfilter hrep hp hq
      (hUnion.symm ▸ hUW) hYX hx (dense X hx))
  · have hy : 221 * n < 400 * Y.ncard := by omega
    have hRev : Y ∪ X = W := (Set.union_comm _ _).trans hUnion
    have hXY : X.ncard ≤ Y.ncard := le_of_lt (lt_of_not_ge hYX)
    exact hno (h4 V G c u v g ht huv hdu h41 hlo hhi h4e hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hnonadj hcycle hinj hcolors hlow hfilter hrep hp hq
      (hRev.symm ▸ hUW) hXY hy (dense Y hy))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
