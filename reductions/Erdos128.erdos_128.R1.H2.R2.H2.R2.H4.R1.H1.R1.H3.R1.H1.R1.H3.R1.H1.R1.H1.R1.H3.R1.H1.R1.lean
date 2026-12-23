import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1

/-!
Split the coverage of the color of u into a core and its two color spills.
The core is a union of coarse profiles. A single-color spill is independent,
so the mixed cut floor applies when that spill can fill the core to half.
The two core sizes and the coverage comparison ensure one spill is sufficient.
-/

open scoped Classical
open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let p x := (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  let cov z a b := {x | c x = c z} ∪ N z ∪ N a ∪ N b
  let U := cov u (g 1).1 (g 3).1; let W := cov v (g 2).1 (g 4).1
  let K := {x | c x = c u} ∪ N u
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41 * n < 250*d u →
  3 * n^2 < 25 * e → 8 * e ≤ n^2 → 4*e ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2*R.ncard → 25 * R.ncard < 13 * n →
  n^2 < 50*E R → 200 * E R < 9 * n^2 → (∀ x, 10 * d x < 3 * n) →
  (∀ i, n < 4*{x | c x = i}.ncard) →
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
   (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}; ∀ T, Disjoint S T → G.IsIndepSet T → S.ncard ≤ n/2 → n/2 ≤ S.ncard + T.ncard →
   (n^2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n/2 - S.ncard) * (E (S ∪ T) - E S)) →
  W.ncard ≤ U.ncard → n ≤ 2 * U.ncard → n^2 < 50*E U →
  n/2 ≤ K.ncard → n^2 < 50*E K →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)) (i : Fin 3),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let p x := (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  let cov z a b := {x | c x = c z} ∪ N z ∪ N a ∪ N b
  let U := cov u (g 1).1 (g 3).1; let W := cov v (g 2).1 (g 4).1
  let K := {x | c x = c u} ∪ N u
  let T i := {x ∈ U \ K | c x = i}
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41 * n < 250*d u →
  3 * n^2 < 25 * e → 8 * e ≤ n^2 → 4*e ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2*R.ncard → 25 * R.ncard < 13 * n →
  n^2 < 50*E R → 200 * E R < 9 * n^2 → (∀ x, 10 * d x < 3 * n) →
  (∀ i, n < 4*{x | c x = i}.ncard) →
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
   (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
  W.ncard ≤ U.ncard → n ≤ 2 * U.ncard → n^2 < 50*E U →
  K.ncard < n/2 → 221*n < 400*(K.ncard + (T i).ncard) →
  (n^2/50+1) * (T i).ncard ≤ (T i).ncard * E K +
    (n/2-K.ncard) * (E (K ∪ T i) - E K) →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro hCore hOne V instV G instG c u v g n e N d E R q p cov U W
    ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi hdeg hc hind hpair
    hcycle hinj hcolors hlow hfilter hrep hcuts hmixed horder hU hEU
  let A (i : Fin 3) : Set V := {x | c x = i}
  let K : Set V := A (c u) ∪ N u
  let L : Set V := A (c v) ∪ N v
  let T (i : Fin 3) : Set V := {x ∈ U \ K | c x = i}
  by_contra hNo
  by_cases hK : n / 2 ≤ K.ncard
  · have hEK : n ^ 2 < 50 * E K := by
      by_contra! h
      exact hNo ⟨K, by omega, h⟩
    exact hNo (hCore V G c u v g ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi hdeg hc hind hpair hcycle hinj hcolors hlow hfilter hrep hcuts hmixed horder hU hEU hK hEK)
  let s := c (g 0).1
  have hab : c u ≠ c v := c.valid huv
  have hsa : s ≠ c u := hcolors.1
  have hsb : s ≠ c v := hcolors.2.1
  have palette (x : V) : (c x = c u ∨ c x = c v) ∨ c x = s :=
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
    Set.eq_univ_of_forall palette
  have hSum : (A (c u)).ncard + (A (c v)).ncard + (A s).ncard = n := by
    rw [← Set.ncard_union_eq hAB, ← Set.ncard_union_eq hAS, hAll, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have hColorDis (z : V) : Disjoint (A (c z)) (N z) :=
    Set.disjoint_left.mpr fun _ hz hn => c.valid hn hz.symm
  have hKCard : K.ncard = (A (c u)).ncard + d u := Set.ncard_union_eq (hColorDis u)
  have hLCard : L.ncard = (A (c v)).ncard + d v := Set.ncard_union_eq (hColorDis v)
  have hSSmall : 8 * (A s).ncard < 3 * n :=
    hind _ (fun _ hx _ hy _ hxy => c.valid hxy (hx.trans hy.symm))
  have hLle : L.ncard ≤ W.ncard :=
    Set.ncard_le_ncard (fun _ hx => Or.inl (Or.inl hx)) (Set.toFinite _)
  have hCoverage : 221 * n < 200 * (K.ncard + U.ncard) := by omega
  have hKU : K ⊆ U := fun _ hx => Or.inl (Or.inl hx)
  have hTUnion : T (c v) ∪ T s = U \ K := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hx.1
    · intro hx
      rcases palette x with (ha | hb) | hs
      · exact (hx.2 (Or.inl ha)).elim
      · exact Or.inl ⟨hx, hb⟩
      · exact Or.inr ⟨hx, hs⟩
  have hTDis : Disjoint (T (c v)) (T s) :=
    Set.disjoint_left.mpr fun _ hx hy => hsb (hy.2.symm.trans hx.2)
  have hParts : K.ncard + ((T (c v)).ncard + (T s).ncard) = U.ncard := by
    rw [← Set.ncard_union_eq hTDis, hTUnion, Set.ncard_sdiff hKU]
    have hLe := Set.ncard_le_ncard hKU (Set.toFinite _)
    omega
  obtain ⟨i, hi⟩ : ∃ i, 221 * n < 400 * (K.ncard + (T i).ncard) := by
    by_cases h : 221 * n < 400 * (K.ncard + (T (c v)).ncard)
    · exact ⟨c v, h⟩
    · exact ⟨s, by omega⟩
  have hFill : n / 2 ≤ K.ncard + (T i).ncard := by omega
  let I : Set (Fin 3 × Fin 3) := {z | z.1 = c u ∨ z.2 = 0}
  have hI : {x | q x ∈ I} = K := by
    ext x
    change (c x = c u ∨ (if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2) = 0) ↔
      (c x = c u ∨ x ∈ N u)
    by_cases hu : x ∈ N u <;> by_cases hv : x ∈ N v <;> simp [hu, hv]
  have hdis : Disjoint K (T i) :=
    Set.disjoint_left.mpr fun _ hk hx => hx.1.2 hk
  have hindT : G.IsIndepSet (T i) :=
    fun _ hx _ hy _ hxy => c.valid hxy (hx.2.trans hy.2.symm)
  have hCut := hmixed I
  dsimp only at hCut
  rw [hI] at hCut
  have hMix := hCut (T i) hdis hindT (Nat.le_of_lt (Nat.lt_of_not_ge hK)) hFill
  exact hNo (hOne V G c u v g i ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi hdeg hc hind hpair hcycle hinj hcolors hlow hfilter hrep hcuts horder hU hEU (Nat.lt_of_not_ge hK) hi hMix)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
