import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
Write P and Q for the two disjoint anchor neighborhoods and B for their
shared color class. Put m = e(P,Q), x = e(P,B) and y = e(Q,B).
The mixed cut on P and B forces a lower bound on x. The degree budget
m + x ≤ d(u)d(v) turns this into an upper bound on m. The other anchor
gives a bound on m + y. If Q and B reach half, fill Q from B. Otherwise
fill Q ∪ B from P, where the additional edge count is m + x.
-/

open scoped Classical
open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

private def PaletteCut {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
    ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y,
      if G.Adj x y then w x * w y else 0

private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (B.filter (G.Adj x)).card

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  simp only [crossEdges, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [G.adj_comm]

private lemma crossEdges_zero {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (hA : G.IsIndepSet (A : Set V)) :
    crossEdges G A A = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun y hy hxy => hA hx hy hxy.ne hxy

private lemma weight_term {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
      (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
        (crossEdges G A B : ℚ) * s * t := by
  have step (x y : V) :
      (if G.Adj x y then (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
      (if x ∈ A then if y ∈ B then if G.Adj x y then s * t else 0 else 0 else 0) := by
    split_ifs <;> simp_all
  calc
    _ = ∑ x : V, if x ∈ A then ∑ y ∈ B, if G.Adj x y then s * t else 0 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [step]
      by_cases hx : x ∈ A
      · simp only [hx, if_true]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · simp [hx]
    _ = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then s * t else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = _ := by
      simp only [crossEdges, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma weighted_pair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
    let w := fun x => (if x ∈ A then s else 0) + (if x ∈ B then t else 0)
    (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
      (crossEdges G A A : ℚ) * s ^ 2 + 2 * crossEdges G A B * s * t +
        crossEdges G B B * t ^ 2 := by
  intro w
  dsimp only [w]
  simp_rw [add_mul, mul_add, ite_add_zero, Finset.sum_add_distrib, weight_term,
    crossEdges_comm G B A]
  ring

private lemma mixed_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cut : PaletteCut G)
    (A B : Finset V) (hAB : Disjoint A B)
    (hB : G.IsIndepSet (B : Set V))
    (hsmall : (A.card : ℚ) < (Fintype.card V : ℚ) / 2)
    (hlarge : (Fintype.card V : ℚ) / 2 ≤ (A.card : ℚ) + B.card) :
    (Fintype.card V : ℚ)^2 * B.card <
      25 * crossEdges G A A * B.card +
      50 * crossEdges G A B * ((Fintype.card V : ℚ) / 2 - A.card) := by
  let t : ℚ := ((Fintype.card V : ℚ) / 2 - A.card) / B.card
  have hBpos : (0 : ℚ) < B.card := by linarith
  have ht : 0 ≤ t ∧ t ≤ 1 :=
    ⟨div_nonneg (by linarith) hBpos.le, (div_le_one hBpos).mpr (by linarith)⟩
  let w : V → ℚ := fun x => (if x ∈ A then 1 else 0) + (if x ∈ B then t else 0)
  have hbox (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    dsimp [w]
    by_cases ha : x ∈ A
    · have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hAB ha hb
      simp [ha, hb]
    · by_cases hb : x ∈ B <;> simp [ha, hb, ht.1, ht.2]
  have hmass : (∑ x, w x) = (Fintype.card V : ℚ) / 2 := by
    simp [w, Finset.sum_add_distrib, t, mul_div_cancel₀ _ hBpos.ne']
  have hfloor : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) / 2 := by
    have hn : 2 * (Fintype.card V / 2) ≤ Fintype.card V := by omega
    have hn' : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) := by
      exact_mod_cast hn
    linarith
  have h := cut w hbox (hmass ▸ hfloor)
  change _ < 25 * (∑ x, ∑ y, if G.Adj x y then w x * w y else 0) at h
  rw [show (∑ x, ∑ y, if G.Adj x y then w x * w y else 0) = _ from
    weighted_pair G A B 1 t, crossEdges_zero G B hB] at h
  have hh := mul_lt_mul_of_pos_right h hBpos
  dsimp [t] at hh
  field_simp [hBpos.ne'] at hh
  nlinarith only [hh]

private lemma crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint A B) :
    crossEdges G (A ∪ B) C = crossEdges G A C + crossEdges G B C := by
  simp only [crossEdges, Finset.sum_union h]

private lemma crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint B C) :
    crossEdges G A (B ∪ C) = crossEdges G A B + crossEdges G A C := by
  rw [crossEdges_comm G A, crossEdges_union_left G B C A h,
    crossEdges_comm G B A, crossEdges_comm G C A]

private lemma crossEdges_univ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    crossEdges G univ univ = 2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard G]
  simp only [crossEdges, ncard_neighborSet_eq_card_filter G]

private lemma crossEdges_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P T : Finset V) (d : ℕ)
    (h : ∀ x ∈ P, (G.neighborSet x).ncard ≤ d) : crossEdges G P T ≤ P.card * d := by
  rw [crossEdges]
  calc
    _ ≤ ∑ _x ∈ P, d := by
      apply Finset.sum_le_sum
      intro x hx
      have hdeg := h x hx
      rw [ncard_neighborSet_eq_card_filter G x] at hdeg
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans hdeg
    _ = _ := by simp

private lemma diagonal_union {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (hd : Disjoint S T) :
    crossEdges G (S ∪ T) (S ∪ T) =
      crossEdges G S S + 2 * crossEdges G S T + crossEdges G T T := by
  rw [crossEdges_union_left G S T _ hd,
    crossEdges_union_right G S S T hd, crossEdges_union_right G T S T hd,
    crossEdges_comm G T S]
  omega

private lemma inside_edges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) :
    2 * (G.induce S).edgeSet.ncard = crossEdges G S.toFinite.toFinset S.toFinite.toFinset := by
  have h := two_mul_induce_edgeSet_ncard G S.toFinite.toFinset
  rw [Set.Finite.coe_toFinset] at h
  exact h

private lemma inside_indep {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) (hS : G.IsIndepSet S) :
    (G.induce S).edgeSet.ncard = 0 := by
  classical
  have hz := crossEdges_zero G S.toFinite.toFinset (by simpa only [Set.Finite.coe_toFinset] using hS)
  have hi := inside_edges G S
  omega

private lemma union_edges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Set V) (hd : Disjoint S T) :
    (G.induce (S ∪ T)).edgeSet.ncard =
      (G.induce S).edgeSet.ncard + (G.induce T).edgeSet.ncard +
        crossEdges G S.toFinite.toFinset T.toFinite.toFinset := by
  have hf : Disjoint S.toFinite.toFinset T.toFinite.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.Finite.coe_toFinset] using hd
  have h := inside_edges G (S ∪ T)
  rw [Set.Finite.toFinset_union S.toFinite T.toFinite, diagonal_union G _ _ hf, ← inside_edges, ← inside_edges] at h
  omega

private lemma cut_edges {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cut : PaletteCut G) (S T : Set V) (hd : Disjoint S T) (hi : G.IsIndepSet T)
    (hs : 2 * S.ncard < Fintype.card V)
    (hl : Fintype.card V ≤ 2 * (S.ncard + T.ncard)) :
    (Fintype.card V : ℚ)^2 * T.ncard <
      50 * (((G.induce S).edgeSet.ncard : ℚ) * T.ncard +
        ((Fintype.card V : ℚ)/2 - S.ncard) * crossEdges G S.toFinite.toFinset T.toFinite.toFinset) := by
  classical
  have hsq : 2 * (S.ncard : ℚ) < Fintype.card V := by exact_mod_cast hs
  have hlq : (Fintype.card V : ℚ) ≤ 2 * (S.ncard + T.ncard) := by exact_mod_cast hl
  have hf : Disjoint S.toFinite.toFinset T.toFinite.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.Finite.coe_toFinset] using hd
  have h := mixed_floor G cut S.toFinite.toFinset T.toFinite.toFinset hf
    (by simpa only [Set.Finite.coe_toFinset] using hi)
    (by rw [← Set.ncard_eq_toFinset_card]; linarith)
    (by rw [← Set.ncard_eq_toFinset_card, ← Set.ncard_eq_toFinset_card]; linarith)
  rw [← Set.ncard_eq_toFinset_card S S.toFinite, ← Set.ncard_eq_toFinset_card T T.toFinite,
    ← inside_edges] at h
  push_cast at h
  linarith only [h]

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V),
  let N := G.neighborSet; let R := Set.univ \ (N u ∪ N v)
  ∀ (g : Fin 5 → R) (k : Fin 5),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let d x := (N x).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let P := N u; let Q := N (g k).1; let B := {x | c x = c u}
  let p := P.ncard; let q := Q.ncard; let b := B.ncard
  let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*p →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(p+d v) → 2*(p+d v) ≤ n →
  (∀ a z, G.Adj a z → d a+d z ≤ p+d v) → (∀ z, 10*d z < 3*n) →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ i, n < 2*(p+({z | c z = i} : Set V).ncard)) →
  25*R.ncard < 13*n → (∀ i, n < 4*({z | c z = i} : Set V).ncard) →
  (∀ a z, ¬ G.Adj a z → 2*(N a ∪ N z).ncard < n) →
  n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  (∀ z : V, #(univ.filter fun i : Fin 5 => G.Adj z (g i).1) ≤ 2) →
  (∀ (z : R) i, G.Adj (g (i-1)).1 z.1 → G.Adj (g (i+1)).1 z.1 → d z.1 ≤ d (g i).1) →
  c (g (k+1)).1 = c (g (k+3)).1 → c (g (k+2)).1 = c (g (k+4)).1 →
  (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ z, w z →
    (n : ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
  (∀ i, 4*d (g i).1 ≤ n) → (∀ i, i ≠ k → c (g i).1 ≠ c u) →
  c (g k).1 = c u → Disjoint P Q → 2*(p+q) < n →
  (n^2/50+1)*b ≤ (n/2-p)*x →
  m+x ≤ p*d v → m+y ≤ q*(p+d v-q) →
  (n : ℚ)^2*b < 50*((m : ℚ)*b+(n/2-((p : ℚ)+q))*(x+y)) →
  n ≤ 2*(q+b) →
  (n : ℚ)^2*b < 50*(y : ℚ)*(n/2-q) →
  ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V),
  let N := G.neighborSet; let R := Set.univ \ (N u ∪ N v)
  ∀ (g : Fin 5 → R) (k : Fin 5),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let d x := (N x).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let P := N u; let Q := N (g k).1; let B := {x | c x = c u}
  let p := P.ncard; let q := Q.ncard; let b := B.ncard
  let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*p →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(p+d v) → 2*(p+d v) ≤ n →
  (∀ a z, G.Adj a z → d a+d z ≤ p+d v) → (∀ z, 10*d z < 3*n) →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ i, n < 2*(p+({z | c z = i} : Set V).ncard)) →
  25*R.ncard < 13*n → (∀ i, n < 4*({z | c z = i} : Set V).ncard) →
  (∀ a z, ¬ G.Adj a z → 2*(N a ∪ N z).ncard < n) →
  n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  (∀ z : V, #(univ.filter fun i : Fin 5 => G.Adj z (g i).1) ≤ 2) →
  (∀ (z : R) i, G.Adj (g (i-1)).1 z.1 → G.Adj (g (i+1)).1 z.1 → d z.1 ≤ d (g i).1) →
  c (g (k+1)).1 = c (g (k+3)).1 → c (g (k+2)).1 = c (g (k+4)).1 →
  (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ z, w z →
    (n : ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
  (∀ i, 4*d (g i).1 ≤ n) → (∀ i, i ≠ k → c (g i).1 ≠ c u) →
  c (g k).1 = c u → Disjoint P Q → 2*(p+q) < n →
  (n^2/50+1)*b ≤ (n/2-p)*x →
  m+x ≤ p*d v → m+y ≤ q*(p+d v-q) →
  (n : ℚ)^2*b < 50*((m : ℚ)*b+(n/2-((p : ℚ)+q))*(x+y)) →
  2*(q+b) < n →
  (n : ℚ)^2*p < 50*((y : ℚ)*p+(n/2-((q : ℚ)+b))*(m+x)) →
  ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro high low V instV G instG c u v g k n e N d E R A B label
    ht huv hdu hu hlo hhi h4 hmax hcard hhalf hRsize hrlo hrhi
    hdeg hc hind hpair hcycle hinj hcount hreplace hcycledeg h13 h24 hsingle hcol
    hmixed hcut hroom hanchor hdis
  classical
  let z := (g k).1
  let P := N u
  let Q := N z
  have hz : ¬ G.Adj u z := fun h => (g k).2.2 (Or.inl h)
  have ha : 2 * A.ncard < n := hpair u z hz
  have hPQ : Disjoint P Q := hdis
  have hPB : Disjoint P B := Set.disjoint_left.mpr fun x hx hb => c.valid hx hb.symm
  have hQB : Disjoint Q B := Set.disjoint_left.mpr fun x hx hb => c.valid hx (hcol.trans hb.symm)
  have hQP : Disjoint Q P := hPQ.symm
  have hBP : Disjoint B P := hPB.symm
  have hQBP : Disjoint (Q ∪ B) P := hQP.sup_left hBP
  have hacard : A.ncard = P.ncard + Q.ncard := Set.ncard_union_eq hPQ
  have hqbcard : (Q ∪ B).ncard = Q.ncard + B.ncard := Set.ncard_union_eq hQB
  have hP : G.IsIndepSet P := by
    intro x hx y hy _ hxy
    exact ht {u,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx,hy,hxy⟩)
  have hQ : G.IsIndepSet Q := by
    intro x hx y hy _ hxy
    exact ht {z,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx,hy,hxy⟩)
  have hB : G.IsIndepSet B := fun x hx y hy _ hxy => c.valid hxy (hx.trans hy.symm)
  have hPE : E P = 0 := inside_indep G P hP
  have hQE : E Q = 0 := inside_indep G Q hQ
  have hBE : E B = 0 := inside_indep G B hB
  have hm : E A = crossEdges G P.toFinite.toFinset Q.toFinite.toFinset := by
    have h := union_edges G P Q hPQ
    change E A = E P + E Q + _ at h
    simpa only [hPE,hQE,zero_add] using h
  have hx : E (P ∪ B) = crossEdges G P.toFinite.toFinset B.toFinite.toFinset := by
    have h := union_edges G P B hPB
    change E (P ∪ B) = E P + E B + _ at h
    simpa only [hPE,hBE,zero_add] using h
  have hy : E (Q ∪ B) = crossEdges G Q.toFinite.toFinset B.toFinite.toFinset := by
    have h := union_edges G Q B hQB
    change E (Q ∪ B) = E Q + E B + _ at h
    simpa only [hQE,hBE,zero_add] using h
  have hcross : crossEdges G A.toFinite.toFinset B.toFinite.toFinset = E (P ∪ B) + E (Q ∪ B) := by
    have hf : Disjoint P.toFinite.toFinset Q.toFinite.toFinset := by
      simpa only [← Finset.disjoint_coe, Set.Finite.coe_toFinset] using hPQ
    change crossEdges G (P ∪ Q).toFinite.toFinset B.toFinite.toFinset = _
    rw [Set.Finite.toFinset_union P.toFinite Q.toFinite, crossEdges_union_left G _ _ _ hf, hx, hy]
  have hbudgetP : E A + E (P ∪ B) ≤ P.ncard * d v := by
    have hf : Disjoint Q.toFinite.toFinset B.toFinite.toFinset := by
      simpa only [← Finset.disjoint_coe, Set.Finite.coe_toFinset] using hQB
    rw [hm, hx, ← crossEdges_union_right G _ _ _ hf, Set.ncard_eq_toFinset_card P P.toFinite]
    apply crossEdges_bound
    intro x hxP
    have hh := hmax u x (show G.Adj u x from (Set.Finite.mem_toFinset _).mp hxP)
    change d x ≤ d v
    omega
  have hbudgetQ : E A + E (Q ∪ B) ≤ Q.ncard * (d u + d v - Q.ncard) := by
    have hf : Disjoint P.toFinite.toFinset B.toFinite.toFinset := by
      simpa only [← Finset.disjoint_coe, Set.Finite.coe_toFinset] using hPB
    rw [hm, hy, crossEdges_comm G P.toFinite.toFinset Q.toFinite.toFinset,
      ← crossEdges_union_right G _ _ _ hf]
    nth_rw 1 [Set.ncard_eq_toFinset_card Q Q.toFinite]
    apply crossEdges_bound
    intro x hxQ
    have hh := hmax z x (show G.Adj z x from (Set.Finite.mem_toFinset _).mp hxQ)
    change Q.ncard + d x ≤ d u + d v at hh
    change d x ≤ d u + d v - Q.ncard
    omega
  have hlabel : {x | label x ∈ {j : Fin 3 × Fin 3 | j.2 = 0}} = P := by
    ext x
    by_cases h : x ∈ P <;> by_cases hv : x ∈ N v <;> simp [label, P, h, hv]
  have hPlt : P.ncard ≤ n/2 := by rw [hacard] at ha; omega
  have hPbig : n < 2 * (P.ncard + B.ncard) := hroom (c u)
  have hProom : n/2 ≤ P.ncard + B.ncard := by omega
  have hmixedP := hmixed {j : Fin 3 × Fin 3 | j.2 = 0}
  dsimp only at hmixedP
  rw [hlabel] at hmixedP
  have hmixP := hmixedP B hPB hB hPlt hProom
  rw [hPE] at hmixP
  simp only [mul_zero, zero_add, Nat.sub_zero] at hmixP
  have hanchor' : (n : ℚ)^2 * B.ncard <
      50 * ((E A : ℚ) * B.ncard + (n/2-((P.ncard : ℚ)+Q.ncard)) *
        ((E (P ∪ B) : ℚ) + E (Q ∪ B))) := by
    simp only [← Set.toFinite_toFinset] at hanchor
    change (n : ℚ)^2 * B.ncard < 50 * ((E A : ℚ) * B.ncard +
      (n/2-A.ncard) * (crossEdges G A.toFinite.toFinset B.toFinite.toFinset : ℚ)) at hanchor
    simpa only [hacard, hcross, Nat.cast_add] using hanchor
  have hsmall : 2 * (d u + d v) ≤ n := by omega
  have hnost : ∀ i, i ≠ k → c (g i).1 ≠ c u := fun i hi he => hsingle i hi (he.trans hcol.symm)
  have hsize : 2 * (P.ncard + Q.ncard) < n := hacard ▸ ha
  by_cases large : n ≤ 2 * (Q.ncard + B.ncard)
  · have hQsmall : 2 * Q.ncard < n := by omega
    have qcut := cut_edges G hcut Q B hQB hB hQsmall large
    change (n : ℚ)^2 * B.ncard < 50 * ((E Q : ℚ) * B.ncard +
      (n/2-Q.ncard) * crossEdges G Q.toFinite.toFinset B.toFinite.toFinset) at qcut
    rw [← hy, hQE] at qcut
    simp only [Nat.cast_zero, zero_mul, zero_add, mul_comm (n / 2 - (Q.ncard : ℚ))] at qcut
    exact high V G c u v g k ht huv hdu hu hlo hhi h4 hsmall hmax hdeg hind hroom
      hRsize hc hpair hrlo hrhi hcycle hinj hcount hreplace h13 h24 hcut hcycledeg hnost hcol hdis hsize hmixP hbudgetP hbudgetQ
      hanchor' large (by nlinarith only [qcut])
  · have hQsmall : 2 * (Q ∪ B).ncard < n := by rw [hqbcard]; omega
    have hQlarge : n ≤ 2 * ((Q ∪ B).ncard + P.ncard) := by rw [hqbcard]; omega
    have qcut := cut_edges G hcut (Q ∪ B) P hQBP hP hQsmall hQlarge
    have hf : Disjoint Q.toFinite.toFinset B.toFinite.toFinset := by
      simpa only [← Finset.disjoint_coe, Set.Finite.coe_toFinset] using hQB
    have hcrossP : crossEdges G (Q ∪ B).toFinite.toFinset P.toFinite.toFinset = E A + E (P ∪ B) := by
      rw [crossEdges_comm G _ P.toFinite.toFinset, Set.Finite.toFinset_union Q.toFinite B.toFinite,
        crossEdges_union_right G _ _ _ hf, hm, hx]
    rw [hqbcard, hcrossP] at qcut
    push_cast at qcut
    exact low V G c u v g k ht huv hdu hu hlo hhi h4 hsmall hmax hdeg hind hroom
      hRsize hc hpair hrlo hrhi hcycle hinj hcount hreplace h13 h24 hcut hcycledeg hnost hcol hdis hsize hmixP hbudgetP hbudgetQ
      hanchor' (lt_of_not_ge large) qcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
