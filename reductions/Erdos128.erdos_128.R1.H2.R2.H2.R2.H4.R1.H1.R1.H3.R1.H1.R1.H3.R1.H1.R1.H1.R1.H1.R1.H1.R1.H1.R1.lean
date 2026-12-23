import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Fill the color class B first, then give constant weight to either anchor
neighborhood. These cuts give lower bounds with n/2 − |B| as the common
factor. Split at |B| = n/3. In the larger-class branch this factor is
less than n/6, so both cross-edge counts also have a simple linear
lower bound in the corresponding neighborhood size.
-/

open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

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

private lemma cut_edges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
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
  (n : ℚ)^2*p < 50*(x : ℚ)*(n/2-b) →
  (n : ℚ)^2*q < 50*(y : ℚ)*(n/2-b) →
  3*b ≤ n → False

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
  n ≤ 2*(q+b) →
  (n : ℚ)^2*b < 50*(y : ℚ)*(n/2-q) →
  (n : ℚ)^2*p < 50*(x : ℚ)*(n/2-b) →
  (n : ℚ)^2*q < 50*(y : ℚ)*(n/2-b) →
  n < 3*b → 3*n*p < 25*x → 3*n*q < 25*y → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro low high
  dsimp only [OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1]
  intro V _ G _ c u v g k ht huv hdu hu hlo hhi h4 hsmall hmax hdeg hind
    hroom hRsize hc hpair hrlo hrhi hcycle hinj hcount hreplace h13 h24 hcut hcycledeg
    hnost hcol hPQ hsize hmixP hbudgetP hbudgetQ hanchor hQbig hqcut
  classical
  let n := Fintype.card V
  let P := G.neighborSet u
  let z := (g k).1
  let Q := G.neighborSet z
  let B : Set V := {a | c a = c u}
  let p := P.ncard
  let q := Q.ncard
  let b := B.ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let x := E (P ∪ B)
  let y := E (Q ∪ B)
  change 2 * (p + q) < n at hsize
  change n ≤ 2 * (q + b) at hQbig
  have hPbig : n ≤ 2 * (b + p) := by
    have h := hroom (c u)
    change n < 2 * (p + b) at h
    omega
  have hbsmall : 2 * b < n := by
    have hB : G.IsIndepSet B := fun _ ha _ hd _ had => c.valid had (ha.trans hd.symm)
    have h := hind B hB
    change 8 * b < 3 * n at h
    omega
  have hPB : Disjoint P B := Set.disjoint_left.mpr fun _ ha hb => c.valid ha hb.symm
  have hQB : Disjoint Q B := Set.disjoint_left.mpr fun _ ha hb => c.valid ha (hcol.trans hb.symm)
  have hP : G.IsIndepSet P := by
    intro a ha d hd _ had
    exact ht {u,a,d} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha,hd,had⟩)
  have hQ : G.IsIndepSet Q := by
    intro a ha d hd _ had
    exact ht {z,a,d} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha,hd,had⟩)
  have hB : G.IsIndepSet B := fun _ ha _ hd _ had => c.valid had (ha.trans hd.symm)
  have revCut (S : Set V) (hBS : Disjoint B S) (hS : G.IsIndepSet S)
      (hlarge : n ≤ 2 * (b + S.ncard)) :
      (n : ℚ)^2 * S.ncard < 50 * (E (S ∪ B) : ℚ) * (n/2-b) := by
    have h := cut_edges G hcut B S hBS hS hbsmall hlarge
    have hcross : E (S ∪ B) = crossEdges G B.toFinite.toFinset S.toFinite.toFinset := by
      calc
        E (S ∪ B) = E (B ∪ S) := congrArg E (Set.union_comm S B)
        _ = _ := by
          simpa only [inside_indep G B hB, inside_indep G S hS, zero_add] using
            union_edges G B S hBS
    rw [← hcross, inside_indep G B hB] at h
    push_cast at h
    nlinarith only [h]
  have hxp := revCut P hPB.symm hP hPbig
  have hyq := revCut Q hQB.symm hQ (by omega)
  by_cases hbal : 3*b ≤ n
  · exact (low V G c u v g k ht huv hdu hu hlo hhi h4 hsmall hmax hdeg hind
      hroom hRsize hc hpair hrlo hrhi hcycle hinj hcount hreplace h13 h24 hcut hcycledeg
      hnost hcol hPQ hsize hmixP hbudgetP hbudgetQ hanchor hQbig hqcut hxp hyq hbal).elim
  · have hlarge : n < 3*b := lt_of_not_ge hbal
    have hnr : (n : ℚ) < 3*b := by exact_mod_cast hlarge
    have hnp : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    have improve (s t : ℕ) (h : (n : ℚ)^2*s < 50*(t : ℚ)*(n/2-b)) :
        3*n*s < 25*t := by
      have ht : (0 : ℚ) ≤ t := by positivity
      have hmul := mul_nonneg ht (show 0 ≤ (b : ℚ) - n/3 by linarith)
      have h' : (n : ℚ) * (3*n*s) < n * (25*t) := by nlinarith only [h, hmul]
      have h'' := lt_of_mul_lt_mul_left h' hnp.le
      exact_mod_cast h''
    exact (high V G c u v g k ht huv hdu hu hlo hhi h4 hsmall hmax hdeg hind
      hroom hRsize hc hpair hrlo hrhi hcycle hinj hcount hreplace h13 h24 hcut hcycledeg
      hnost hcol hPQ hsize hmixP hbudgetP hbudgetQ hanchor hQbig hqcut hxp hyq hlarge
      (improve p x hxp) (improve q y hyq)).elim

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
