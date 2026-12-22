import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H2_R1

/-!
When each color class contains at least `493 / 2000` of the vertices, the six
two-class cuts, completed to a half when necessary, force too many edges.
The remaining cases distinguish whether classes zero and three reach a half.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H2_R1_H1_R1

private def crossEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  simp only [crossEdges, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma color_class_edge_total {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin k)) :
    (∑ i : Fin k, ∑ j : Fin k,
      (∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
        #(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u)))) =
      2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard]
  have hpart : ∀ (f : V → ℕ), ∑ u : V, f u =
      ∑ i : Fin k, ∑ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i), f u := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => c u) (t := (Finset.univ : Finset (Fin k)))
      (fun _ _ => Finset.mem_univ _)]
  symm; rw [hpart]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [ncard_neighborSet_eq_card_filter, Finset.card_filter, hpart]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.card_filter]

private def colorClass {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 4)) (i : Fin 4) : Finset V :=
  Finset.univ.filter (fun v => c v = i)

private def colorSize {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 4)) (i : Fin 4) : ℕ :=
  #(colorClass c i)

private lemma colorSize_sum {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 4)) :
    ∑ i, colorSize c i = Fintype.card V := by
  have h (f : V → ℕ) : ∑ v : V, f v = ∑ i : Fin 4, ∑ v ∈ colorClass c i, f v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => c v)
      (t := (Finset.univ : Finset (Fin 4))) (fun _ _ => Finset.mem_univ _)]; rfl
  simpa [colorSize] using (h (fun _ => 1)).symm

private lemma crossEdges_sum_color {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 4)) (i : Fin 4) :
    ∑ j, crossEdges G (colorClass c i) (colorClass c j) =
      ∑ v ∈ colorClass c i, (G.neighborSet v).ncard := by
  unfold crossEdges
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [ncard_neighborSet_eq_card_filter]
  let f := fun u : V => if G.Adj v u then (1 : ℕ) else 0
  have h := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin 4)))
    (g := fun u => c u) (fun _ _ => Finset.mem_univ _) f
  simpa only [f, colorClass, Finset.card_filter] using h

private lemma crossEdges_indep_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hI : G.IsIndepSet ((A ∪ B : Finset V) : Set V)) : crossEdges G A B = 0 := by
  dsimp only [crossEdges]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hadj
  exact hI (by simp [ha]) (by simp [hb]) (G.ne_of_adj hadj) hadj

private lemma colorClass_indep {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 4)) (i : Fin 4) :
    G.IsIndepSet (colorClass c i : Set V) := by
  intro u hu v hv _ hadj
  exact c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)

private lemma colorEdgeData {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 4)) (D : ℕ)
    (hD : ∀ v, (G.neighborSet v).ncard ≤ D) :
    let a := colorSize c
    let E := fun i j => crossEdges G (colorClass c i) (colorClass c j)
    (∀ i j, E i j = E j i) ∧
    (∀ i, E i i = 0) ∧
    (∑ i, ∑ j, E i j) = 2 * G.edgeSet.ncard ∧
    ∀ i, (∑ j, E i j) ≤ D * a i := by
  intro a E
  refine ⟨fun i j => crossEdges_comm G _ _, fun i => ?_, ?_, fun i => ?_⟩
  · exact crossEdges_indep_eq_zero G _ _ (by simpa using colorClass_indep c i)
  · exact color_class_edge_total G c
  · rw [show (∑ j, E i j) = ∑ v ∈ colorClass c i, (G.neighborSet v).ncard
      from crossEdges_sum_color G c i]
    calc
      _ ≤ ∑ _v ∈ colorClass c i, D := Finset.sum_le_sum fun v _ => hD v
      _ = D * a i := by simp [a, colorSize, mul_comm]

private lemma pair_lower (n D : ℕ) (a : Fin 4 → ℕ) (E : Fin 4 → Fin 4 → ℕ)
    (hcap : ∀ i j k, i ≠ j → E i k + E j k ≤ D * a k)
    (hp : ∀ i j, i ≠ j → a i ≤ n / 2 → n / 2 ≤ a i + a j →
      (n ^ 2 / 50 + 1) * a j ≤ (n / 2 - a i) * E i j)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → a i + a j ≤ n / 2 →
      n / 2 ≤ a i + a j + a k → (n ^ 2 / 50 + 1) * a k ≤
      E i j * a k + (n / 2 - (a i + a j)) * (E i k + E j k))
    (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : a i ≤ n / 2) (hj : 0 < a j) (hk : 0 < a k)
    (hcover : n / 2 ≤ a i + a j + a k) :
    n ^ 2 / 50 + 1 ≤ E i j + (n / 2 - (a i + a j)) * D := by
  by_cases h : n / 2 ≤ a i + a j
  · have hmul := Nat.mul_le_mul_right (E i j) (show n / 2 - a i ≤ a j by omega)
    rw [mul_comm (a j)] at hmul
    have hb := Nat.le_of_mul_le_mul_right ((hp i j hij hi h).trans hmul) hj
    simpa [Nat.sub_eq_zero_of_le h] using hb
  · have hmul := Nat.mul_le_mul_left (n / 2 - (a i + a j)) (hcap i j k hij)
    have hb := (ht i j k hij hik hjk (by omega) hcover).trans (Nat.add_le_add_left hmul _)
    rw [← mul_assoc, ← add_mul] at hb
    exact Nat.le_of_mul_le_mul_right hb hk

private lemma paired_deficit (n x y b : ℕ) (hs : x + y = n)
    (hx : 1000 * x ≥ 493 * n) (hy : 1000 * y ≥ 493 * n) (hb : 1000 * b ≤ 257 * n) :
    1000000 * ((n / 2 - x) * b + (n / 2 - y) * b) ≤ 1799 * n ^ 2 := by
  have hd : 1000 * (n / 2 - x + (n / 2 - y)) ≤ 7 * n := by omega
  have hm := Nat.mul_le_mul hd hb
  nlinarith only [hm]

private lemma balanced_impossible (n e : ℕ) (a : Fin 4 → ℕ) (E : Fin 4 → Fin 4 → ℕ)
    (hn : 21 ≤ n) (hbal : ∀ i, 493 * n ≤ 2000 * a i)
    (hs : a 0 + a 1 + a 2 + a 3 = n)
    (hE : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = e)
    (he : 10000 * e < 1145 * n ^ 2)
    (hbound : ∀ i j k, i ≠ j → E i k + E j k ≤ (257 * n / 1000) * a k)
    (hp : ∀ i j, i ≠ j → a i ≤ n / 2 → n / 2 ≤ a i + a j →
      (n ^ 2 / 50 + 1) * a j ≤ (n / 2 - a i) * E i j)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → a i + a j ≤ n / 2 →
      n / 2 ≤ a i + a j + a k → (n ^ 2 / 50 + 1) * a k ≤
      E i j * a k + (n / 2 - (a i + a j)) * (E i k + E j k)) : False := by
  have h0 := hbal 0
  have h1 := hbal 1
  have h2 := hbal 2
  have h3 := hbal 3
  have h01 := pair_lower n (257 * n / 1000) a E hbound hp ht 0 1 2 (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega)
  have h02 := pair_lower n (257 * n / 1000) a E hbound hp ht 0 2 1 (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega)
  have h03 := pair_lower n (257 * n / 1000) a E hbound hp ht 0 3 1 (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega)
  have h12 := pair_lower n (257 * n / 1000) a E hbound hp ht 1 2 0 (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega)
  have h13 := pair_lower n (257 * n / 1000) a E hbound hp ht 1 3 0 (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega)
  have h23 := pair_lower n (257 * n / 1000) a E hbound hp ht 2 3 0 (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega)
  have hA := paired_deficit n (a 0 + a 1) (a 2 + a 3) (257 * n / 1000)
    (by omega) (by omega) (by omega) (by omega)
  have hB := paired_deficit n (a 0 + a 2) (a 1 + a 3) (257 * n / 1000)
    (by omega) (by omega) (by omega) (by omega)
  have hC := paired_deficit n (a 0 + a 3) (a 1 + a 2) (257 * n / 1000)
    (by omega) (by omega) (by omega) (by omega)
  have hfloor : n ^ 2 < 50 * (n ^ 2 / 50 + 1) := by omega
  omega

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 4)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d : V → ℕ := fun v => (G.neighborSet v).ncard
    let C : Fin 4 → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
    let a : Fin 4 → ℕ := fun i => #(C i)
    let E : Fin 4 → Fin 4 → ℕ := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
    G.CliqueFree 3 → 21 ≤ n → ¬ G.Colorable 3 →
    n ^ 2 < 9 * e → 10000 * e < 1145 * n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 356 * n) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 1000 * d v < 257 * n) → (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∃ u v : V, G.Adj u v ∧ d u ≤ d v ∧ 33 * n < 200 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 43 * n ^ 2) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    Monotone a → n ≤ 2 * (a 1 + a 2) → 2000 * a 0 < 493 * n →
    a 0 + a 3 < n / 2 →
    (∀ i j, i ≠ j → a i ≤ n / 2 → n / 2 ≤ a i + a j → (n ^ 2 / 50 + 1) * a j ≤ (n / 2 - a i) * E i j) →
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → a i + a j ≤ n / 2 → n / 2 ≤ a i + a j + a k →
      (n ^ 2 / 50 + 1) * a k ≤ E i j * a k + (n / 2 - (a i + a j)) * (E i k + E j k)) →
    ∃ U : Set V, n ≤ 2 * U.ncard + 1 ∧ 50 * (G.induce U).edgeSet.ncard ≤ n ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 4)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d : V → ℕ := fun v => (G.neighborSet v).ncard
    let C : Fin 4 → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
    let a : Fin 4 → ℕ := fun i => #(C i)
    let E : Fin 4 → Fin 4 → ℕ := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
    G.CliqueFree 3 → 21 ≤ n → ¬ G.Colorable 3 →
    n ^ 2 < 9 * e → 10000 * e < 1145 * n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 356 * n) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 1000 * d v < 257 * n) → (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∃ u v : V, G.Adj u v ∧ d u ≤ d v ∧ 33 * n < 200 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 43 * n ^ 2) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    Monotone a → n ≤ 2 * (a 1 + a 2) → 2000 * a 0 < 493 * n →
    n / 2 ≤ a 0 + a 3 →
    (∀ i j, i ≠ j → a i ≤ n / 2 → n / 2 ≤ a i + a j → (n ^ 2 / 50 + 1) * a j ≤ (n / 2 - a i) * E i j) →
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → a i + a j ≤ n / 2 → n / 2 ≤ a i + a j + a k →
      (n ^ 2 / 50 + 1) * a k ≤ E i j * a k + (n / 2 - (a i + a j)) * (E i k + E j k)) →
    ∃ U : Set V, n ≤ 2 * U.ncard + 1 ∧ 50 * (G.induce U).edgeSet.ncard ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ V _ _ G _ c n e d C a E hTF hn h3 heLo heHi hm₂ hm₂' hα hB hB₃
    hquad hcubic hΔ hδ hB₁ hM hC₄ hmono hmiddle hp ht
  by_cases hsmall : 2000 * a 0 < 493 * n
  · by_cases h03 : a 0 + a 3 < n / 2
    · exact h₁ V G c hTF hn h3 heLo heHi hm₂ hm₂' hα hB hB₃ hquad hcubic hΔ hδ hB₁
        hM hC₄ hmono hmiddle hsmall h03 hp ht
    · exact h₂ V G c hTF hn h3 heLo heHi hm₂ hm₂' hα hB hB₃ hquad hcubic hΔ hδ hB₁
        hM hC₄ hmono hmiddle hsmall (Nat.le_of_not_gt h03) hp ht
  exfalso
  have hcap (v : V) : d v ≤ 257 * n / 1000 := by
    have := hΔ v
    omega
  obtain ⟨hsym, hdiag, htotal, hrow⟩ := colorEdgeData G c (257 * n / 1000) hcap
  change ∀ i j, E i j = E j i at hsym
  change ∀ i, E i i = 0 at hdiag
  change (∑ i, ∑ j, E i j) = 2 * e at htotal
  change ∀ i, (∑ j, E i j) ≤ (257 * n / 1000) * a i at hrow
  have hs : a 0 + a 1 + a 2 + a 3 = n := by
    simpa only [Fin.sum_univ_four] using (show (∑ i, a i) = n from colorSize_sum c)
  have hEt : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = e := by
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero] at htotal
    rw [hsym 1 0, hsym 2 0, hsym 2 1, hsym 3 0, hsym 3 1, hsym 3 2] at htotal
    omega
  have hbound (i j k : Fin 4) (hij : i ≠ j) : E i k + E j k ≤ (257 * n / 1000) * a k := by
    rw [hsym i k, hsym j k]
    calc
      _ = ∑ l ∈ ({i, j} : Finset (Fin 4)), E k l := by simp [hij]
      _ ≤ ∑ l, E k l := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ _ := hrow k
  have hbal (i : Fin 4) : 493 * n ≤ 2000 * a i :=
    (Nat.le_of_not_gt hsmall).trans (Nat.mul_le_mul_left 2000 (hmono (Fin.zero_le i)))
  exact balanced_impossible n e a E hn hbal hs hEt heHi hbound hp ht

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H2_R1_H1_R1
