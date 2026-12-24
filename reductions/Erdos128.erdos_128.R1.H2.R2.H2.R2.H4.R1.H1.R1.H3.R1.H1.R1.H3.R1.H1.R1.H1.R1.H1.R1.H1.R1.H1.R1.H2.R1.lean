import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Fill either color class outside the anchor color, then use the other class
to reach the integer half-size. The two cuts bound edges unavailable to
the two anchor neighborhoods.
-/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

lemma cross_comm {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    ∑ x ∈ A, #(B.filter (G.Adj x)) = ∑ x ∈ B, #(A.filter (G.Adj x)) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [G.adj_comm]

lemma cross_zero {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (hA : G.IsIndepSet (A : Set V)) :
    ∑ x ∈ A, #(A.filter (G.Adj x)) = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun y hy hxy => hA hx hy hxy.ne hxy

private lemma weight_term {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
      (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
        ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * s * t := by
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
      simp only [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma weighted_pair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
    let w := fun x => (if x ∈ A then s else 0) + (if x ∈ B then t else 0)
    (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
      ((∑ x ∈ A, #(A.filter (G.Adj x)) : ℕ) : ℚ) * s ^ 2 +
        2 * ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * s * t +
        ((∑ x ∈ B, #(B.filter (G.Adj x)) : ℕ) : ℚ) * t ^ 2 := by
  intro w
  dsimp only [w]
  simp_rw [add_mul, mul_add, ite_add_zero, Finset.sum_add_distrib, weight_term, cross_comm G B A]
  ring

lemma mixed_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0)
    (A B : Finset V) (hpos : 0 < B.card) (hAB : Disjoint A B) (hB : G.IsIndepSet (B : Set V))
    (hsmall : (A.card : ℚ) ≤ ((Fintype.card V / 2 : ℕ) : ℚ))
    (hlarge : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (A.card : ℚ) + B.card) :
    (Fintype.card V : ℚ) ^ 2 * B.card <
      25 * ((∑ x ∈ A, #(A.filter (G.Adj x)) : ℕ) : ℚ) * B.card +
      50 * ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * (((Fintype.card V / 2 : ℕ) : ℚ) - A.card) := by
  let t : ℚ := (((Fintype.card V / 2 : ℕ) : ℚ) - A.card) / B.card
  have hBpos : (0 : ℚ) < B.card := by exact_mod_cast hpos
  have ht : 0 ≤ t ∧ t ≤ 1 :=
    ⟨div_nonneg (by linarith) hBpos.le, (div_le_one hBpos).mpr (by linarith)⟩
  let w : V → ℚ := fun x => (if x ∈ A then 1 else 0) + (if x ∈ B then t else 0)
  have hbox (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    dsimp [w]
    by_cases ha : x ∈ A
    · have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hAB ha hb
      simp [ha, hb]
    · by_cases hb : x ∈ B <;> simp [ha, hb, ht.1, ht.2]
  have hmass : (∑ x, w x) = ((Fintype.card V / 2 : ℕ) : ℚ) := by
    simp [w, Finset.sum_add_distrib, t, mul_div_cancel₀ _ hBpos.ne']
  have h := cut w hbox hmass.ge
  rw [weighted_pair G A B 1 t, cross_zero G B hB] at h
  have hh := mul_lt_mul_of_pos_right h hBpos
  dsimp [t] at hh
  field_simp [hBpos.ne'] at hh
  nlinarith only [hh]

private lemma cross_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint A B) :
    ∑ x ∈ A ∪ B, #(C.filter (G.Adj x)) =
      ∑ x ∈ A, #(C.filter (G.Adj x)) + ∑ x ∈ B, #(C.filter (G.Adj x)) :=
  Finset.sum_union h

private lemma cross_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint B C) :
    ∑ x ∈ A, #((B ∪ C).filter (G.Adj x)) =
      ∑ x ∈ A, #(B.filter (G.Adj x)) + ∑ x ∈ A, #(C.filter (G.Adj x)) := by
  rw [cross_comm G A, cross_union_left G B C A h, cross_comm G B A, cross_comm G C A]

private lemma partition_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hC : G.IsIndepSet (C : Set V)) (hu : (A ∪ B) ∪ C = univ) :
    G.edgeSet.ncard = ∑ x ∈ A, #(B.filter (G.Adj x)) +
      ∑ x ∈ A, #(C.filter (G.Adj x)) + ∑ x ∈ B, #(C.filter (G.Adj x)) := by
  have hd : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have h : ∑ x ∈ (univ : Finset V), #((univ : Finset V).filter (G.Adj x)) = 2 * G.edgeSet.ncard := by
    rw [two_mul_edgeSet_ncard G]
    exact Finset.sum_congr rfl fun v _ => (ncard_neighborSet_eq_card_filter G v).symm
  rw [← hu, cross_union_left G _ _ _ hd, cross_union_left G A B _ hAB,
    cross_union_right G A _ _ hd, cross_union_right G B _ _ hd,
    cross_union_right G C _ _ hd, cross_union_right G A A B hAB,
    cross_union_right G B A B hAB, cross_union_right G C A B hAB,
    cross_zero G A hA, cross_zero G B hB, cross_zero G C hC,
    cross_comm G B A, cross_comm G C A, cross_comm G C B] at h
  omega

private lemma induce_union_indep_edge_ncard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Set V)
    (hAB : Disjoint A B) (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) :
    (G.induce (A ∪ B)).edgeSet.ncard = ∑ x ∈ A.toFinite.toFinset, #(B.toFinite.toFinset.filter (G.Adj x)) := by
  have h1 := two_mul_induce_edgeSet_ncard G (A ∪ B).toFinite.toFinset
  have hd : Disjoint A.toFinite.toFinset B.toFinite.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.Finite.coe_toFinset] using hAB
  have hAA : ∑ x ∈ A.toFinite.toFinset, #(A.toFinite.toFinset.filter (G.Adj x)) = 0 :=
    cross_zero G A.toFinite.toFinset (by simpa only [Set.Finite.coe_toFinset] using hA)
  have hBB : ∑ x ∈ B.toFinite.toFinset, #(B.toFinite.toFinset.filter (G.Adj x)) = 0 :=
    cross_zero G B.toFinite.toFinset (by simpa only [Set.Finite.coe_toFinset] using hB)
  rw [Set.Finite.coe_toFinset] at h1
  rw [Set.Finite.toFinset_union A.toFinite B.toFinite, cross_union_left G _ _ _ hd,
    cross_union_right G A.toFinite.toFinset A.toFinite.toFinset B.toFinite.toFinset hd,
    cross_union_right G B.toFinite.toFinset A.toFinite.toFinset B.toFinite.toFinset hd,
    hAA, hBB, cross_comm G B.toFinite.toFinset A.toFinite.toFinset] at h1
  omega

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A C : Finset V),
  let n := Fintype.card V
  let a := A.card; let c := C.card; let f := ((n/2 : ℕ) : ℚ)
  Disjoint A C → G.IsIndepSet (A : Set V) → G.IsIndepSet (C : Set V) →
  0 < a → 0 < c → a ≤ n/2 → c ≤ n/2 → n/2 ≤ a+c →
  (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ z, w z →
    (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
  let z := ((∑ x ∈ A, #(C.filter (G.Adj x)) : ℕ) : ℚ)
  (n : ℚ)^2*c < 50*z*(f-a) ∧ (n : ℚ)^2*a < 50*z*(f-c)

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V),
  let N := G.neighborSet; let R := Set.univ \ (N u ∪ N v)
  ∀ (g : Fin 5 → R) (k : Fin 5) (i j : Fin 3),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let d x := (N x).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let P := N u; let Q := N (g k).1; let C t := {x | c x = t}; let B := C (c u)
  let p := P.ncard; let q := Q.ncard; let b := B.ncard
  let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*p →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(p+d v) → 2*(p+d v) ≤ n →
  (∀ a z, G.Adj a z → d a+d z ≤ p+d v) → (∀ z, 10*d z < 3*n) →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ i, n < 2*(p+(C i).ncard)) →
  25*R.ncard < 13*n → (∀ i, n < 4*(C i).ncard) →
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
  n < 3*b → 3*n*p < 25*x → 3*n*q < 25*y →
  i ≠ j → i ≠ c u → j ≠ c u →
  let a := (C i).ncard; let t := (C j).ncard; let f := ((n/2 : ℕ) : ℚ)
  let z := (e : ℚ)-x-y
  (n : ℚ)^2*t < 50*z*(f-a) → (n : ℚ)^2*a < 50*z*(f-t) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro pairBound residual
  unfold OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2
  dsimp only
  intro V _ G _ c u v g k ht huv hdu hu hlo hhi h4 hsmall hmax hdeg hind
    hroom hRsize hc hpair hrlo hrhi hcycle hinj hcount hreplace h13 h24 hcut hcycledeg
    hnost hcol hPQ hsize hmixP hbudgetP hbudgetQ hanchor hQbig hqcut hxp hyq hbal hxlin hylin
  classical
  let n := Fintype.card V
  let P := G.neighborSet u
  let Q := G.neighborSet (g k).1
  let B : Set V := {x | c x = c u}
  let b := B.ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let x := E (P ∪ B)
  let y := E (Q ∪ B)
  let e := G.edgeSet.ncard
  have cases3 : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ t, t = i ∨ t = j ∨ t = k := by
    decide
  obtain ⟨j, l, hij, hil, hjl, hall⟩ := cases3 (c u)
  let F (i : Fin 3) := univ.filter (fun z : V => c z = i)
  let A := F j
  let C := F l
  let T := F (c u)
  have hF (i : Fin 3) : (F i : Set V) = {z | c z = i} := by ext z; simp [F]
  have hT : (T : Set V) = B := hF (c u)
  have hTcard : T.card = b := by rw [← Set.ncard_coe_finset, hT]
  have hBfin : B.toFinite.toFinset = T := by
    rw [← Finset.coe_inj, Set.Finite.coe_toFinset, hT]
  have hi (i : Fin 3) : G.IsIndepSet (F i : Set V) := by
    rw [hF]
    exact fun _ ha _ hb _ hab => c.valid hab (ha.trans hb.symm)
  have hd {i j : Fin 3} (hne : i ≠ j) : Disjoint (F i) (F j) :=
    Finset.disjoint_left.mpr fun _ ha hb =>
      hne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hcover : (T ∪ A) ∪ C = univ := by
    ext z
    simpa [T, A, C, F, or_assoc] using hall (c z)
  have hn : b + A.card + C.card = n := by
    rw [← hTcard, ← Finset.card_union_of_disjoint (hd hij),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd hil, hd hjl⟩),
      hcover, Finset.card_univ]
  have hdegrees (i : Fin 3) : (F i).card ≤ n/2 := by
    have h := hind (F i) (hi i)
    rw [Set.ncard_coe_finset] at h
    omega
  have hpos (i : Fin 3) : 0 < (F i).card := by
    have h := hc i
    rw [← hF i, Set.ncard_coe_finset] at h
    omega
  have hbsize : 8*b < 3*n := by
    have h := hind (F (c u)) (hi (c u))
    rw [Set.ncard_coe_finset, hTcard] at h
    exact h
  have hother : n/2 ≤ A.card+C.card := by omega
  obtain ⟨hcutA, hcutC⟩ := pairBound V G A C (hd hjl) (hi j) (hi l)
    (hpos j) (hpos l) (hdegrees j) (hdegrees l) hother hcut
  have hPB : Disjoint P B := Set.disjoint_left.mpr fun _ ha hb => c.valid ha hb.symm
  have hQB : Disjoint Q B := Set.disjoint_left.mpr fun _ ha hb => c.valid ha (hcol.trans hb.symm)
  have hP : G.IsIndepSet P := by
    intro a ha d hd _ had
    exact ht {u,a,d} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha,hd,had⟩)
  have hQ : G.IsIndepSet Q := by
    intro a ha d hd _ had
    exact ht {(g k).1,a,d} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha,hd,had⟩)
  have hB : G.IsIndepSet B := hT ▸ hi (c u)
  have hx := induce_union_indep_edge_ncard G P B hPB hP hB
  have hy := induce_union_indep_edge_ncard G Q B hQB hQ hB
  rw [hBfin, cross_comm] at hx hy
  have hdPQ : Disjoint P.toFinite.toFinset Q.toFinite.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.Finite.coe_toFinset] using hPQ
  have hsub : P.toFinite.toFinset ∪ Q.toFinite.toFinset ⊆ A ∪ C := by
    intro z hz
    have hnot : c z ≠ c u := by
      intro h
      rcases Finset.mem_union.mp hz with hz | hz
      · apply Set.disjoint_left.mp hPB _ h
        change z ∈ (↑P.toFinite.toFinset : Set V) at hz
        rwa [Set.Finite.coe_toFinset] at hz
      · apply Set.disjoint_left.mp hQB _ h
        change z ∈ (↑Q.toFinite.toFinset : Set V) at hz
        rwa [Set.Finite.coe_toFinset] at hz
    rcases hall (c z) with h | h | h
    · exact (hnot h).elim
    · simp [A, F, h]
    · simp [C, F, h]
  have hle : x + y ≤ ∑ z ∈ T, #((A ∪ C).filter (G.Adj z)) := by
    change x = _ at hx
    change y = _ at hy
    rw [hx, hy, ← cross_union_right G _ _ _ hdPQ]
    exact Finset.sum_le_sum fun z _ => Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  rw [cross_union_right G _ _ _ (hd hjl)] at hle
  have hE := partition_edges G T A C (hd hij) (hd hil) (hd hjl) (hi (c u)) (hi j) (hi l) hcover
  let z := ∑ a ∈ A, #(C.filter (G.Adj a))
  have hzle : x+y+z ≤ e := (Nat.add_le_add_right hle z).trans_eq hE.symm
  have hxyq : (x : ℚ)+y+z ≤ e := by exact_mod_cast hzle
  have hAf : (A.card : ℚ) ≤ ((n/2 : ℕ) : ℚ) := by exact_mod_cast hdegrees j
  have hCf : (C.card : ℚ) ≤ ((n/2 : ℕ) : ℚ) := by exact_mod_cast hdegrees l
  have improve (s t : ℕ) (hf : (s : ℚ) ≤ ((n/2 : ℕ) : ℚ))
      (hh : (n : ℚ)^2*t < 50*(z : ℚ)*(((n/2 : ℕ) : ℚ)-s)) :
      (n : ℚ)^2*t < 50*((e : ℚ)-x-y)*(((n/2 : ℕ) : ℚ)-s) := by
    apply hh.trans_le
    exact mul_le_mul_of_nonneg_right (by linarith only [hxyq]) (sub_nonneg.mpr hf)
  have hA := improve A.card C.card hAf hcutA
  have hC := improve C.card A.card hCf hcutC
  have hAc : A.card = ({z | c z = j} : Set V).ncard := by
    rw [← Set.ncard_coe_finset, hF j]
  have hCc : C.card = ({z | c z = l} : Set V).ncard := by
    rw [← Set.ncard_coe_finset, hF l]
  rw [hAc, hCc] at hA hC
  exact residual V G c u v g k j l ht huv hdu hu hlo hhi h4 hsmall hmax hdeg hind
    hroom hRsize hc hpair hrlo hrhi hcycle hinj hcount hreplace h13 h24 hcut hcycledeg
    hnost hcol hPQ hsize hmixP hbudgetP hbudgetQ hanchor hQbig hqcut hxp hyq
    hbal hxlin hylin hjl hij.symm hil.symm hA hC

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
