import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-!
The colors of the endpoints and their respective neighborhoods form two
bipartite cores. Their sizes sum to more than 221n/200. Fill a half from the
core above the threshold by taking its color class and part of its neighborhood.
The mixed cut inequality forces a stronger edge bound for that core.
-/

open scoped Classical
open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let p x := (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  let A i := {x | c x = i}; let B z := A (c z) ∪ N z
  let U := B u ∪ N (g 1).1 ∪ N (g 3).1
  let W := B v ∪ N (g 2).1 ∪ N (g 4).1
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41 * n < 250*d u →
  3 * n^2 < 25 * e → 8 * e ≤ n^2 → 4*e ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2*R.ncard → 25 * R.ncard < 13 * n →
  n^2 < 50*E R → 200 * E R < 9 * n^2 → (∀ x, 10 * d x < 3 * n) →
  (∀ i, n < 4*(A i).ncard) →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i + 1)).1) → Function.Injective g →
  c (g 0).1 ≠ c u ∧ c (g 0).1 ≠ c v ∧ c (g 1).1 = c u ∧ c (g 2).1 = c v ∧
   c (g 3).1 = c u ∧ c (g 4).1 = c v →
  (∀ i, 4*d (g i).1 ≤ n) →
  (∀ x, #(univ.filter fun i => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i - 1)).1 x.1 → G.Adj (g (i + 1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
   (∀ i, 0≤w i ∧ w i≤1) → (↑(n/2) : ℚ) ≤ ∑ x, w (p x) →
   (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) →
  (∀ (I : Set (Fin 3 × Fin 3)) T, let S := {x | q x ∈ I}; Disjoint S T → G.IsIndepSet T → S.ncard ≤ n/2 → n/2 ≤ S.ncard + T.ncard →
   (n^2/50+1) * T.ncard ≤ T.ncard * E S + (n/2 - S.ncard) * (E (S ∪ T) - E S)) →
  W.ncard ≤ U.ncard → n^2 < 50*E U →
  221*n < 400*(B u).ncard → 2*n^2 < 79*E (B u) →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let p x := (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  let A i := {x | c x = i}; let B z := A (c z) ∪ N z
  let U := B u ∪ N (g 1).1 ∪ N (g 3).1
  let W := B v ∪ N (g 2).1 ∪ N (g 4).1
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41 * n < 250*d u →
  3 * n^2 < 25 * e → 8 * e ≤ n^2 → 4*e ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2*R.ncard → 25 * R.ncard < 13 * n →
  n^2 < 50*E R → 200 * E R < 9 * n^2 → (∀ x, 10 * d x < 3 * n) →
  (∀ i, n < 4*(A i).ncard) →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i + 1)).1) → Function.Injective g →
  c (g 0).1 ≠ c u ∧ c (g 0).1 ≠ c v ∧ c (g 1).1 = c u ∧ c (g 2).1 = c v ∧
   c (g 3).1 = c u ∧ c (g 4).1 = c v →
  (∀ i, 4*d (g i).1 ≤ n) →
  (∀ x, #(univ.filter fun i => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i - 1)).1 x.1 → G.Adj (g (i + 1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
   (∀ i, 0≤w i ∧ w i≤1) → (↑(n/2) : ℚ) ≤ ∑ x, w (p x) →
   (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) →
  (∀ (I : Set (Fin 3 × Fin 3)) T, let S := {x | q x ∈ I}; Disjoint S T → G.IsIndepSet T → S.ncard ≤ n/2 → n/2 ≤ S.ncard + T.ncard →
   (n^2/50+1) * T.ncard ≤ T.ncard * E S + (n/2 - S.ncard) * (E (S ∪ T) - E S)) →
  W.ncard ≤ U.ncard → n^2 < 50*E U →
  n/2 ≤ (B u).ncard → n^2 < 50*E (B u) → 400*(B u).ncard ≤ 221*n →
  221*n < 400*(B v).ncard → 4*n^2 < 165*E (B v) →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro hBigU hBigV V instV G instG c u v g n e N d E R q p cov U W K
    ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi hdeg hc hind hpair
    hcycle hinj hcolors hlow hfilter hrep hcuts hmixed horder hU hEU hK hEK
  let A (i : Fin 3) : Set V := {x | c x = i}
  let B (z : V) : Set V := A (c z) ∪ N z
  have hab : c u ≠ c v := c.valid huv
  let s := c (g 0).1
  have hsa : s ≠ c u := hcolors.1
  have hsb : s ≠ c v := hcolors.2.1
  have hPalette (x : V) : (c x = c u ∨ c x = c v) ∨ c x = s :=
    (by decide : ∀ a b s i : Fin 3, a ≠ b → s ≠ a → s ≠ b →
      (i = a ∨ i = b) ∨ i = s) (c u) (c v) s (c x) hab hsa hsb
  have hAB : Disjoint (A (c u)) (A (c v)) :=
    Set.disjoint_left.mpr fun _ hu hv => hab (hu.symm.trans hv)
  have hAS : Disjoint (A (c u) ∪ A (c v)) (A s) := by
    apply Set.disjoint_left.mpr
    rintro x (hu | hv) hs
    · exact hsa (hs.symm.trans hu)
    · exact hsb (hs.symm.trans hv)
  have hAll : (A (c u) ∪ A (c v)) ∪ A s = Set.univ :=
    Set.eq_univ_of_forall hPalette
  have hSum : (A (c u)).ncard + (A (c v)).ncard + (A s).ncard = n := by
    rw [← Set.ncard_union_eq hAB, ← Set.ncard_union_eq hAS, hAll, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have hColorInd (i : Fin 3) : G.IsIndepSet (A i) :=
    fun _ hx _ hy _ hxy => c.valid hxy (hx.trans hy.symm)
  have hColorDis (z : V) : Disjoint (A (c z)) (N z) :=
    Set.disjoint_left.mpr fun _ hz hn => c.valid hn hz.symm
  have hBCard (z : V) : (B z).ncard = (A (c z)).ncard + d z :=
    Set.ncard_union_eq (hColorDis z)
  have hCoverage : 221*n < 200*((B u).ncard + (B v).ncard) := by
    have hs := hind _ (hColorInd s)
    have hu := hBCard u
    have hv := hBCard v
    omega
  have hAZero (i : Fin 3) : E (A i) = 0 := by
    have h : (G.induce (A i)).edgeSet = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem, Sym2.forall]
      intro x y hxy
      exact c.valid ((G.induce (A i)).mem_edgeSet.mp hxy) (x.property.trans y.property.symm)
    change (G.induce (A i)).edgeSet.ncard = 0
    rw [h, Set.ncard_empty]
  have hPadding (z : V) (hz : 221*n < 400*(B z).ncard) :
      (n^2/50+1)*d z ≤ (n/2-(A (c z)).ncard)*E (B z) := by
    let I : Set (Fin 3 × Fin 3) := {i | i.1 = c z}
    have hI : {x | q x ∈ I} = A (c z) := rfl
    have hA := hind _ (hColorInd (c z))
    have hB := hBCard z
    change (B z).ncard = (A (c z)).ncard + (N z).ncard at hB
    have hCut := hmixed I
    dsimp only at hCut
    rw [hI] at hCut
    have h := hCut (N z) (hColorDis z) (G.isIndepSet_neighborSet_of_triangleFree ht z)
      (by omega) (by omega)
    simpa only [hAZero, Nat.mul_zero, Nat.zero_add, Nat.sub_zero] using h
  have density (z : V) (k j : ℕ) (hp : (n^2/50+1)*d z ≤ (n/2-(A (c z)).ncard)*E (B z))
      (hd : 0 < d z) (hk : 0 < k) (hj : k*(n/2-(A (c z)).ncard) ≤ j*d z) :
      k*n^2 < (50*j)*E (B z) := by
    have hq : n^2 < 50*(n^2/50+1) := by omega
    have h := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hq hd)
      hk
    apply Nat.lt_of_mul_lt_mul_right (a := d z)
    calc
      (k*n^2)*d z = (n^2*d z)*k := by ac_rfl
      _ < (50*(n^2/50+1)*d z)*k := h
      _ = (50*k)*((n^2/50+1)*d z) := by ac_rfl
      _ ≤ (50*k)*((n/2-(A (c z)).ncard)*E (B z)) := Nat.mul_le_mul_left _ hp
      _ = (50*(k*(n/2-(A (c z)).ncard)))*E (B z) := by ac_rfl
      _ ≤ (50*(j*d z))*E (B z) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj)
      _ = ((50*j)*E (B z))*d z := by ac_rfl
  by_cases hu : 221*n < 400*(B u).ncard
  · have hduCap : 4*d u ≤ n := by omega
    have hB := hBCard u
    have h := density u 100 79 (hPadding u hu) (by omega) (by decide) (by omega)
    exact hBigU V G c u v g ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hpair hcycle hinj hcolors hlow hfilter hrep hcuts hmixed horder hEU hu (by change 2*n^2 < 79*E (B u); omega)
  · have hv : 221*n < 400*(B v).ncard := by omega
    have hdvCap := hdeg v
    have hB := hBCard v
    have h := density v 40 33 (hPadding v hv) (by omega) (by decide) (by omega)
    exact hBigV V G c u v g ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hpair hcycle hinj hcolors hlow hfilter hrep hcuts hmixed horder hEU hK hEK
      (by change 400*(B u).ncard ≤ 221*n; omega) hv
      (by change 4*n^2 < 165*E (B v); omega)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

