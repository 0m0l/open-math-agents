import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H1_R1

/-!
Split the dense-01 3-colorable branch by whether the remainder `R` outside the
neighborhoods of the maximum-degree-sum edge is independent. Using the 3-color
pair cuts and `e < 3 * E(A 0 ∪ A 1)`, we derive `25 * E(A 0 ∪ A 1) + 2 * n^2 < 25 * e`,
the exact remainder degree and edge-budget bounds, and (when `R` is independent)
the fractional-cut product bounds forcing `707 * n < 2500 * d u`, `2500 * d v`,
and `2500 * R.ncard`.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1

private lemma cross_sum_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (∑ x ∈ A, #(B.filter (G.Adj x))) = ∑ y ∈ B, #(A.filter (G.Adj y)) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma induce_pair_edges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard = ∑ x ∈ A, #(B.filter (G.Adj x)) := by
  have h2 := two_mul_induce_edgeSet_ncard G (A ∪ B)
  rw [Finset.sum_union hAB] at h2
  have hU1 : (∑ x ∈ A, #((A ∪ B).filter (G.Adj x))) = ∑ x ∈ A, #(B.filter (G.Adj x)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB)]
    have hzx : #(A.filter (G.Adj x)) = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y hy hadj =>
        hA (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (G.ne_of_adj hadj) hadj)
    rw [hzx, zero_add]
  have hU2 : (∑ x ∈ B, #((A ∪ B).filter (G.Adj x))) = ∑ x ∈ B, #(A.filter (G.Adj x)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB)]
    have hzx : #(B.filter (G.Adj x)) = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y hy hadj =>
        hB (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (G.ne_of_adj hadj) hadj)
    rw [hzx, add_zero]
  rw [hU1, hU2, ← cross_sum_comm G A B] at h2
  omega

private lemma three_color_edges_sum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 3)) :
    let A := fun i : Fin 3 => {x | c x = i}
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    E (A 0 ∪ A 1) + E (A 0 ∪ A 2) + E (A 1 ∪ A 2) = G.edgeSet.ncard := by
  classical
  intro A E
  let F := fun i : Fin 3 => (Finset.univ : Finset V).filter (fun x => c x = i)
  have hFA (i : Fin 3) : (F i : Set V) = A i := by ext x; simp [F, A]
  have hind (i : Fin 3) : G.IsIndepSet (F i : Set V) := by
    intro x hx y hy _ hadj
    rw [hFA] at hx hy
    exact c.valid hadj (hx.trans hy.symm)
  have hdisj (i j : Fin 3) (hij : i ≠ j) : Disjoint (F i) (F j) :=
    Finset.disjoint_left.mpr fun x hxi hxj =>
      hij ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2)
  have heij (i j : Fin 3) (hij : i ≠ j) :
      E (A i ∪ A j) = ∑ x ∈ F i, #((F j).filter (G.Adj x)) := by
    dsimp only [E]
    rw [← hFA i, ← hFA j, ← Finset.coe_union]
    exact induce_pair_edges G (hdisj i j hij) (hind i) (hind j)
  have h2e : 2 * G.edgeSet.ncard = ∑ x : V, (G.neighborSet x).ncard := two_mul_edgeSet_ncard G
  have hfib : (∑ x : V, (G.neighborSet x).ncard) =
      ∑ i : Fin 3, ∑ x ∈ F i, ∑ j : Fin 3, #((F j).filter (G.Adj x)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => c x)
      (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    rw [ncard_neighborSet_eq_card_filter, Finset.card_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun y => c y)
      (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter]
  have hdiag (i : Fin 3) : (∑ x ∈ F i, #((F i).filter (G.Adj x))) = 0 := by
    refine Finset.sum_eq_zero fun x hx => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    intro y hy hadj
    exact hind i (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (G.ne_of_adj hadj) hadj
  rw [hfib, Fin.sum_univ_three] at h2e
  simp_rw [Fin.sum_univ_three, Finset.sum_add_distrib] at h2e
  rw [hdiag 0, hdiag 1, hdiag 2] at h2e
  rw [heij 0 1 (by decide), heij 0 2 (by decide), heij 1 2 (by decide)]
  have h10 := cross_sum_comm G (F 0) (F 1)
  have h20 := cross_sum_comm G (F 0) (F 2)
  have h21 := cross_sum_comm G (F 1) (F 2)
  omega

private lemma color_sum_eq {V : Type} [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) :
    ({x | c x = 0} : Set V).ncard + ({x | c x = 1} : Set V).ncard +
      ({x | c x = 2} : Set V).ncard = Fintype.card V := by
  classical
  have hC (i : Fin 3) : ({x | c x = i} : Set V).ncard =
      ((Finset.univ : Finset V).filter (fun x => c x = i)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; simp
  have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset (Fin 3))) (g := fun x => c x)
    (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
  simpa [← hC, Fin.sum_univ_three] using h

private lemma color_two_lower_bound {n c0 c1 c2 e02 e12 : ℕ}
    (hsum : c0 + c1 + c2 = n) (hc0 : 2 * c0 < n) (hc1 : 2 * c1 < n) (hc2 : 0 < c2)
    (h02 : n ^ 2 * c2 < 25 * e02 * (n - 2 * c0))
    (h12 : n ^ 2 * c2 < 25 * e12 * (n - 2 * c1)) :
    2 * n ^ 2 < 25 * (e02 + e12) := by
  have hx : (0 : ℤ) < (n : ℤ) - 2 * c0 := by omega
  have hy : (0 : ℤ) < (n : ℤ) - 2 * c1 := by omega
  have hc2Z : (0 : ℤ) < c2 := by exact_mod_cast hc2
  have h02Z : (n : ℤ) ^ 2 * c2 < 25 * e02 * ((n : ℤ) - 2 * c0) := by
    have h' : ((n ^ 2 * c2 : ℕ) : ℤ) < ((25 * e02 * (n - 2 * c0) : ℕ) : ℤ) := by
      exact_mod_cast h02
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h'
    push_cast at h' ⊢
    exact h'
  have h12Z : (n : ℤ) ^ 2 * c2 < 25 * e12 * ((n : ℤ) - 2 * c1) := by
    have h' : ((n ^ 2 * c2 : ℕ) : ℤ) < ((25 * e12 * (n - 2 * c1) : ℕ) : ℤ) := by
      exact_mod_cast h12
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h'
    push_cast at h' ⊢
    exact h'
  have hxy : ((n : ℤ) - 2 * c0) + ((n : ℤ) - 2 * c1) = 2 * c2 := by omega
  have hmul1 := mul_lt_mul_of_pos_right h02Z hy
  have hmul2 := mul_lt_mul_of_pos_right h12Z hx
  have ham : ((n : ℤ) - 2 * c0) * ((n : ℤ) - 2 * c1) ≤ (c2 : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (((n : ℤ) - 2 * c0) - ((n : ℤ) - 2 * c1))]
  have hcomb : 2 * (n : ℤ) ^ 2 * (c2 : ℤ) ^ 2 <
      25 * ((e02 : ℤ) + e12) * (((n : ℤ) - 2 * c0) * ((n : ℤ) - 2 * c1)) := by
    calc
      2 * (n : ℤ) ^ 2 * (c2 : ℤ) ^ 2
          = (n : ℤ) ^ 2 * c2 * (((n : ℤ) - 2 * c1) + ((n : ℤ) - 2 * c0)) := by
        rw [add_comm, hxy]; ring
      _ = (n : ℤ) ^ 2 * c2 * ((n : ℤ) - 2 * c1) + (n : ℤ) ^ 2 * c2 * ((n : ℤ) - 2 * c0) := by
        ring
      _ < 25 * e02 * ((n : ℤ) - 2 * c0) * ((n : ℤ) - 2 * c1) +
            25 * e12 * ((n : ℤ) - 2 * c1) * ((n : ℤ) - 2 * c0) := add_lt_add hmul1 hmul2
      _ = _ := by ring
  have hrhs : 25 * ((e02 : ℤ) + e12) * (((n : ℤ) - 2 * c0) * ((n : ℤ) - 2 * c1)) ≤
      25 * ((e02 : ℤ) + e12) * (c2 : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_left ham (by positivity)
  have hfin : 2 * (n : ℤ) ^ 2 * (c2 : ℤ) ^ 2 < 25 * ((e02 : ℤ) + e12) * (c2 : ℤ) ^ 2 :=
    lt_of_lt_of_le hcomb hrhs
  have hfin2 := lt_of_mul_lt_mul_right hfin (sq_nonneg (c2 : ℤ))
  exact_mod_cast hfin2

private lemma remainder_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (u v : V) (ht : G.CliqueFree 3) (huv : G.Adj u v)
    (hp : ∀ x y, ¬ G.Adj x y → 2 * ((G.neighborSet x).ncard +
      (G.neighborSet y \ G.neighborSet x).ncard) < Fintype.card V) :
    let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
    ∀ x ∈ R, (G.neighborSet x).ncard + (G.neighborSet x ∩ R).ncard < R.ncard := by
  classical
  let A := G.neighborSet u
  let B := G.neighborSet v
  let R := Set.univ \ (A ∪ B)
  intro _ x hx
  change x ∈ R at hx
  have hd : Disjoint A B := Set.disjoint_left.mpr fun z hzA hzB =>
    ht {u, v, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hzA, hzB⟩)
  have hsize : R.ncard + (A.ncard + B.ncard) = Fintype.card V := by
    have h := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ (A ∪ B))
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_union_eq hd] at h
  let X := G.neighborSet x
  have hxu : ¬ G.Adj x u := fun h => hx.2 (Or.inl h.symm)
  have hxv : ¬ G.Adj x v := fun h => hx.2 (Or.inr h.symm)
  have ha : 2 * (A.ncard + (X \ A).ncard) < Fintype.card V := hp u x (fun h => hxu h.symm)
  have hb : 2 * (B.ncard + (X \ B).ncard) < Fintype.card V := hp v x (fun h => hxv h.symm)
  have hUnion : (X \ A) ∪ (X \ B) = X := by
    ext z
    constructor
    · rintro (hz | hz) <;> exact hz.1
    · intro hz
      by_cases hzA : z ∈ A
      · exact Or.inr ⟨hz, fun hzB => Set.disjoint_left.mp hd hzA hzB⟩
      · exact Or.inl ⟨hz, hzA⟩
  have hInter : (X \ A) ∩ (X \ B) = X ∩ R := by
    ext z
    simp only [R, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_union, true_and]
    tauto
  have hadd := Set.ncard_union_add_ncard_inter (X \ A) (X \ B)
  rw [hUnion, hInter] at hadd
  change X.ncard + (X ∩ R).ncard < R.ncard
  omega

private lemma cross_cap {V : Type} [Fintype V] (G : SimpleGraph V)
    (z x : V) (S : Set V) (hS : Disjoint S (G.neighborSet z))
    (hpair : ∀ x y, ¬ G.Adj x y → 2 * ((G.neighborSet x).ncard +
      (G.neighborSet y \ G.neighborSet x).ncard) < Fintype.card V)
    (hx : ¬ G.Adj x z) :
    2 * (G.neighborSet x ∩ S).ncard + 2 * (G.neighborSet z).ncard < Fintype.card V := by
  have hc := hpair z x (fun h => hx h.symm)
  have hm : (G.neighborSet x ∩ S).ncard ≤ (G.neighborSet x \ G.neighborSet z).ncard :=
    Set.ncard_le_ncard (fun y hy => ⟨hy.1, fun hz => Set.disjoint_left.mp hS hy.2 hz⟩)
  omega

private lemma gap_product {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Set V) (hS : G.IsIndepSet S) (hT : G.IsIndepSet T) (hST : Disjoint S T)
    (hcover : Fintype.card V ≤ 2 * (S.ncard + T.ncard))
    (hs : 2 * S.ncard < Fintype.card V)
    (m : ℕ) (hm : 2 * m < Fintype.card V)
    (hcap : ∀ x ∈ T, 2 * (G.neighborSet x ∩ S).ncard + 2 * m ≤ Fintype.card V)
    (hcut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ) ^ 2 < 25 * (∑ x, ∑ y, if G.Adj x y then w x * w y else 0)) :
    2 * (Fintype.card V : ℚ) ^ 2 <
      25 * ((Fintype.card V : ℚ) - 2 * S.ncard) * ((Fintype.card V : ℚ) - 2 * m) := by
  classical
  let A := S.toFinset
  let B := T.toFinset
  have hA : (#A : ℚ) = S.ncard := by simp [A, Set.ncard_eq_toFinset_card']
  have hB : (#B : ℚ) = T.ncard := by simp [B, Set.ncard_eq_toFinset_card']
  have hdis : Disjoint A B := by simpa [A, B] using hST
  let n : ℚ := Fintype.card V
  have hsQ : 2 * (S.ncard : ℚ) < n := by dsimp only [n]; exact_mod_cast hs
  have hmQ : 2 * (m : ℚ) < n := by dsimp only [n]; exact_mod_cast hm
  have hcovQ : n ≤ 2 * ((S.ncard : ℚ) + T.ncard) := by dsimp only [n]; exact_mod_cast hcover
  have hbQ : 0 < (#B : ℚ) := by linarith
  let t : ℚ := (n - 2 * (#A : ℚ)) / (2 * (#B : ℚ))
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have ht_eq : 2 * (#B : ℚ) * t = n - 2 * (#A : ℚ) := by
    dsimp only [t]; field_simp [ne_of_gt hbQ]
  let w : V → ℚ := fun x => if x ∈ A then 1 else if x ∈ B then t else 0
  have hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := by
    intro x; dsimp only [w]; split_ifs <;> constructor <;> linarith
  have hwa (x : V) (hx : x ∈ A) : w x = 1 := by simp [w, hx]
  have hwb (x : V) (hx : x ∈ B) : w x = t := by
    simp [w, hx, Finset.disjoint_left.mp hdis.symm hx]
  have hw_out (x : V) (hx : x ∉ A ∪ B) : w x = 0 := by
    simp only [Finset.mem_union, not_or] at hx; simp [w, hx.1, hx.2]
  have hmass : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x := by
    have hhalf : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ n / 2 := by
      have : 2 * (Fintype.card V / 2) ≤ Fintype.card V := by omega
      have : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ n := by dsimp only [n]; exact_mod_cast this
      linarith
    have hsum : n / 2 ≤ ∑ x, w x := by
      rw [← Finset.sum_subset (Finset.subset_univ (A ∪ B)) (fun x _ hx => hw_out x hx),
        Finset.sum_union hdis, Finset.sum_congr rfl hwa, Finset.sum_congr rfl hwb]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
    exact hhalf.trans hsum
  let f : V → V → ℚ := fun x y => if G.Adj x y then w x * w y else 0
  have hf_sym (x y : V) : f x y = f y x := by simp [f, G.adj_comm, mul_comm]
  have hf_out_l (x y : V) (hx : x ∉ A ∪ B) : f x y = 0 := by simp [f, hw_out x hx]
  have hf_out_r (x y : V) (hy : y ∉ A ∪ B) : f x y = 0 := by rw [hf_sym]; exact hf_out_l y x hy
  have hfA : ∑ x ∈ A, ∑ y ∈ A, f x y = 0 := by
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    have hna : ¬ G.Adj x y := fun hadj =>
      hS (by simpa [A] using hx) (by simpa [A] using hy) (G.ne_of_adj hadj) hadj
    simp [f, hna]
  have hfB : ∑ x ∈ B, ∑ y ∈ B, f x y = 0 := by
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    have hna : ¬ G.Adj x y := fun hadj =>
      hT (by simpa [B] using hx) (by simpa [B] using hy) (G.ne_of_adj hadj) hadj
    simp [f, hna]
  have hfAB : (∑ x ∈ A, ∑ y ∈ B, f x y) = ∑ y ∈ B, ∑ x ∈ A, f y x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hf_sym x y
  have hcost : (∑ x, ∑ y, f x y) = 2 * (∑ x ∈ B, ∑ y ∈ A, f x y) := by
    have hrestrict : (∑ x, ∑ y, f x y) = ∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, f x y := by
      rw [← Finset.sum_subset (Finset.subset_univ (A ∪ B))]
      · exact Finset.sum_congr rfl fun x _ =>
          (Finset.sum_subset (Finset.subset_univ (A ∪ B)) (fun y _ hy => hf_out_r x y hy)).symm
      · exact fun x _ hx => Finset.sum_eq_zero fun y _ => hf_out_l x y hx
    rw [hrestrict, Finset.sum_union hdis]
    simp_rw [Finset.sum_union hdis, Finset.sum_add_distrib]
    rw [hfA, hfB, hfAB]; ring
  have hrow (x : V) (hx : x ∈ B) : (∑ y ∈ A, f x y) ≤ t * ((n - 2 * m) / 2) := by
    have hexact : (∑ y ∈ A, f x y) = t * (G.neighborSet x ∩ S).ncard := by
      have hfilter : A.filter (G.Adj x) = (G.neighborSet x ∩ S).toFinset := by
        ext y; simp [A, SimpleGraph.mem_neighborSet, and_comm]
      calc
        (∑ y ∈ A, f x y) = ∑ y ∈ A, if G.Adj x y then t else 0 :=
          Finset.sum_congr rfl fun y hy => by simp [f, hwb x hx, hwa y hy]
        _ = ∑ _y ∈ A.filter (G.Adj x), t := by rw [Finset.sum_filter]
        _ = _ := by rw [hfilter]; simp [Set.ncard_eq_toFinset_card', mul_comm]
    have hdegQ : 2 * ((G.neighborSet x ∩ S).ncard : ℚ) + 2 * m ≤ n := by
      dsimp only [n]; exact_mod_cast hcap x (by simpa [B] using hx)
    rw [hexact]
    exact mul_le_mul_of_nonneg_left (by linarith) ht0
  have htotal : (∑ x ∈ B, ∑ y ∈ A, f x y) ≤ (#B : ℚ) * (t * ((n - 2 * m) / 2)) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using (Finset.sum_le_sum hrow)
  have hl := hcut w hw hmass
  change n ^ 2 < 25 * (∑ x, ∑ y, f x y) at hl
  rw [hcost] at hl
  calc
    2 * n ^ 2 < 100 * (∑ x ∈ B, ∑ y ∈ A, f x y) := by linarith
    _ ≤ 100 * ((#B : ℚ) * (t * ((n - 2 * m) / 2))) := by gcongr
    _ = _ := by
      rw [← hA]
      calc
        _ = 25 * (2 * (#B : ℚ) * t) * (n - 2 * m) := by ring
        _ = _ := by rw [ht_eq]

private lemma large_part {n a b c : ℕ} (hn : 0 < n) (hsum : a + b + c = n)
    (hp : 2 * (n : ℚ) ^ 2 < 25 * ((n : ℚ) - 2 * b) * ((n : ℚ) - 2 * c)) :
    707 * n < 2500 * a := by
  by_contra! h
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hsQ : (a : ℚ) + b + c = n := by exact_mod_cast hsum
  have hQ : 2500 * (a : ℚ) ≤ 707 * n := by exact_mod_cast h
  have hm := mul_nonneg (show 0 ≤ 707 * (n : ℚ) - 2500 * a by linarith)
    (show 0 ≤ 707 * (n : ℚ) + 2500 * a by positivity)
  nlinarith [sq_nonneg ((b : ℚ) - c), sq_nonneg (n : ℚ)]

private lemma edge_budget_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (hTF : G.CliqueFree 3) (huv : G.Adj u v)
    (hmax : ∀ x y, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
      (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (hlocal : ∀ x ∈ Set.univ \ (G.neighborSet u ∪ G.neighborSet v),
      (G.neighborSet x).ncard + (G.neighborSet x ∩
        (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).ncard <
        (Set.univ \ (G.neighborSet u ∪ G.neighborSet v)).ncard) :
    let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
    (G.neighborSet u).ncard + (G.neighborSet v).ncard + R.ncard = Fintype.card V ∧
    2 * G.edgeSet.ncard + 2 * (G.induce R).edgeSet.ncard + R.ncard ≤
      2 * (G.neighborSet u).ncard * (G.neighborSet v).ncard + R.ncard ^ 2 := by
  classical
  intro R
  let d := fun x => (G.neighborSet x).ncard
  let U := (Finset.univ : Finset V).filter (G.Adj u)
  let W := (Finset.univ : Finset V).filter (G.Adj v)
  let T := (Finset.univ : Finset V) \ (U ∪ W)
  have hU (x : V) : x ∈ U ↔ G.Adj u x := by simp [U]
  have hW (x : V) : x ∈ W ↔ G.Adj v x := by simp [W]
  have hTR (x : V) : x ∈ T ↔ x ∈ R := by
    simp [T, U, W, R, SimpleGraph.mem_neighborSet]
  have hTc : (T : Set V) = R := Set.ext hTR
  have hcT : T.card = R.ncard := by rw [← hTc, Set.ncard_coe_finset]
  have hcU : U.card = d u := (ncard_neighborSet_eq_card_filter G u).symm
  have hcW : W.card = d v := (ncard_neighborSet_eq_card_filter G v).symm
  have hUW : Disjoint U W := Finset.disjoint_left.mpr fun x hx hy =>
    not_adj_of_cliqueFree_three hTF huv ((hW x).mp hy) ((hU x).mp hx)
  have hcount : (G.neighborSet u).ncard + (G.neighborSet v).ncard + R.ncard = Fintype.card V := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (U ∪ W))
    change T.card + (U ∪ W).card = Fintype.card V at h
    rw [Finset.card_union_of_disjoint hUW, hcT, hcU, hcW] at h
    dsimp only [d] at h
    omega
  refine ⟨hcount, ?_⟩
  have hSumU : (∑ x ∈ U, d x) ≤ d u * d v := by
    calc
      (∑ x ∈ U, d x) ≤ ∑ _x ∈ U, d v := Finset.sum_le_sum fun x hx => by
        have h := hmax u x ((hU x).mp hx)
        dsimp only [d] at h ⊢; omega
      _ = d u * d v := by simp [hcU]
  have hSumW : (∑ x ∈ W, d x) ≤ d u * d v := by
    calc
      (∑ x ∈ W, d x) ≤ ∑ _x ∈ W, d u := Finset.sum_le_sum fun x hx => by
        have h := hmax v x ((hW x).mp hx)
        dsimp only [d] at h ⊢; omega
      _ = d u * d v := by simp [hcW, Nat.mul_comm]
  have hTRcard (x : V) : (G.neighborSet x ∩ R).ncard = #(T.filter (G.Adj x)) := by
    have hs : G.neighborSet x ∩ R = ((T.filter (G.Adj x) : Finset V) : Set V) := by
      ext y; simp [hTR, SimpleGraph.mem_neighborSet, and_comm]
    rw [hs, Set.ncard_coe_finset]
  have hSumT : (∑ x ∈ T, d x) + 2 * (G.induce R).edgeSet.ncard + R.ncard ≤ R.ncard ^ 2 := by
    have h2R : 2 * (G.induce R).edgeSet.ncard = ∑ x ∈ T, #(T.filter (G.Adj x)) := by
      have h := two_mul_induce_edgeSet_ncard G T
      rwa [hTc] at h
    have hle : (∑ x ∈ T, (d x + #(T.filter (G.Adj x)))) ≤ ∑ _x ∈ T, (R.ncard - 1) := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hloc := hlocal x ((hTR x).mp hx)
      rw [hTRcard x] at hloc
      change d x + #(T.filter (G.Adj x)) < R.ncard at hloc
      omega
    rw [Finset.sum_add_distrib, ← h2R, Finset.sum_const, nsmul_eq_mul, hcT] at hle
    by_cases hR0 : R.ncard = 0
    · have hT0 : T = ∅ := Finset.card_eq_zero.mp (hcT.trans hR0)
      rw [hT0] at h2R ⊢
      simp at h2R ⊢
      simp [h2R, hR0]
    · have hsq : R.ncard * (R.ncard - 1) + R.ncard = R.ncard ^ 2 := by
        zify [show 1 ≤ R.ncard by omega]; ring
      linarith only [hle, hsq]
  have hcover : (U ∪ W) ∪ T = Finset.univ := by ext x; simp [T]
  have hsum : 2 * G.edgeSet.ncard =
      (∑ x ∈ U, d x) + (∑ x ∈ W, d x) + ∑ x ∈ T, d x := by
    calc
      2 * G.edgeSet.ncard = ∑ x : V, d x := two_mul_edgeSet_ncard G
      _ = _ := by rw [← hcover, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union hUW]
  have h2mul : (∑ x ∈ U, d x) + (∑ x ∈ W, d x) ≤ 2 * (G.neighborSet u).ncard * (G.neighborSet v).ncard := by
    dsimp only [d] at hSumU hSumW
    linarith only [hSumU, hSumW, show 2 * (G.neighborSet u).ncard * (G.neighborSet v).ncard =
      (G.neighborSet u).ncard * (G.neighborSet v).ncard +
      (G.neighborSet u).ncard * (G.neighborSet v).ncard by ring]
  linarith only [hsum, h2mul, hSumT]

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let A := fun i => {x | c x = i}
  let C := fun i => (A i).ncard
  let M := ∑ x, d x ^ 2
  let R := Set.univ \ (N u ∪ N v)
  G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 25 * e < 4 * n ^ 2 →
  C 2 ≤ C 1 → C 1 ≤ C 0 → n < 5 * C 2 → 3 * n < 10 * C 1 →
  (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
  (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
  (∀ x y, ¬ G.Adj x y → 2 * (d x + (N y \ N x).ncard) < n) →
  (∀ x, 23 * n < 200 * d x) → (∃ x, 1000 * d x < 313 * n) →
  (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 500 * (d x + d y) < 361 * n) →
  n * e ≤ 2 * M → 10 * n * e < 6 * M + n ^ 3 →
  3 * n * M + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
  11240 * M + 931 * n ^ 3 < 14163 * n * e →
  (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
  G.Adj u v → c u = 0 → c v = 1 →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  (∃ a b c, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
  (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
  (∀ i j, i ≠ j → n ^ 2 * C j < 25 * E (A i ∪ A j) * (n - 2 * C i)) →
  (∀ x y, G.Adj x y → n ^ 2 * d y < 25 * E (N x ∪ N y) * (n - 2 * d x)) →
  e < 3 * E (A 0 ∪ A 1) → 25 * E (A 0 ∪ A 1) + 2 * n ^ 2 < 25 * e →
  G.IsIndepSet R → d u + d v + R.ncard = n → (∀ x ∈ R, d x < R.ncard) →
  707 * n < 2500 * d u → 707 * n < 2500 * d v → 707 * n < 2500 * R.ncard →
  2 * e + R.ncard ≤ 2 * d u * d v + R.ncard ^ 2 →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let A := fun i => {x | c x = i}
  let C := fun i => (A i).ncard
  let M := ∑ x, d x ^ 2
  let R := Set.univ \ (N u ∪ N v)
  G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 25 * e < 4 * n ^ 2 →
  C 2 ≤ C 1 → C 1 ≤ C 0 → n < 5 * C 2 → 3 * n < 10 * C 1 →
  (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
  (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
  (∀ x y, ¬ G.Adj x y → 2 * (d x + (N y \ N x).ncard) < n) →
  (∀ x, 23 * n < 200 * d x) → (∃ x, 1000 * d x < 313 * n) →
  (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 500 * (d x + d y) < 361 * n) →
  n * e ≤ 2 * M → 10 * n * e < 6 * M + n ^ 3 →
  3 * n * M + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
  11240 * M + 931 * n ^ 3 < 14163 * n * e →
  (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
  G.Adj u v → c u = 0 → c v = 1 →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) → 1000 * E R < 43 * n ^ 2 →
  (∃ a b c, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
  (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
  (∀ i j, i ≠ j → n ^ 2 * C j < 25 * E (A i ∪ A j) * (n - 2 * C i)) →
  (∀ x y, G.Adj x y → n ^ 2 * d y < 25 * E (N x ∪ N y) * (n - 2 * d x)) →
  e < 3 * E (A 0 ∪ A 1) → 25 * E (A 0 ∪ A 1) + 2 * n ^ 2 < 25 * e →
  (∃ x ∈ R, ∃ y ∈ R, G.Adj x y) → d u + d v + R.ncard = n →
  (∀ x ∈ R, d x + (N x ∩ R).ncard < R.ncard) →
  (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → n + 2 * ((N x ∩ R).ncard + (N y ∩ R).ncard) < 4 * R.ncard) →
  2 * e + 2 * E R + R.ncard ≤ 2 * d u * d v + R.ncard ^ 2 →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) → False

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 V _ _ G _ c u v n e N d E A C M hTF hn heLo heHi h21 h10 h2small
    h1mid hα hC5 hpair hdeg hmin hsum hD hquad hcub hmom hcomp huv hu hv hmax hR
    htriple hC4 hpairFloor hNcut _ he01 hfrac
  classical
  let R := Set.univ \ (N u ∪ N v)
  have hind (i : Fin 3) : G.IsIndepSet (A i) := fun x hx y hy _ hadj =>
    c.valid hadj (hx.trans hy.symm)
  have hcolsum : C 0 + C 1 + C 2 = n := color_sum_eq G c
  have hc0 : 2 * C 0 < n := by have h := hα (A 0) (hind 0); change 5 * C 0 < 2 * n at h; omega
  have hc1 : 2 * C 1 < n := by have h := hα (A 1) (hind 1); change 5 * C 1 < 2 * n at h; omega
  have hc2pos : 0 < C 2 := by change 12 ≤ n at hn; change n < 5 * C 2 at h2small; omega
  have htwo : 2 * n ^ 2 < 25 * (E (A 0 ∪ A 2) + E (A 1 ∪ A 2)) :=
    color_two_lower_bound hcolsum hc0 hc1 hc2pos
      (hpairFloor 0 2 (by decide)) (hpairFloor 1 2 (by decide))
  have hsplit : E (A 0 ∪ A 1) + E (A 0 ∪ A 2) + E (A 1 ∪ A 2) = e :=
    three_color_edges_sum G c
  have he01up : 25 * E (A 0 ∪ A 1) + 2 * n ^ 2 < 25 * e := by omega
  have hlocal : ∀ x ∈ R, d x + (N x ∩ R).ncard < R.ncard :=
    remainder_bound G u v hTF huv hpair
  obtain ⟨hcount, hbudget⟩ := edge_budget_bound G u v hTF huv hmax hlocal
  change d u + d v + R.ncard = n at hcount
  change 2 * e + 2 * E R + R.ncard ≤ 2 * d u * d v + R.ncard ^ 2 at hbudget
  by_cases hi : G.IsIndepSet R
  · have hiA := G.isIndepSet_neighborSet_of_triangleFree hTF u
    have hiB := G.isIndepSet_neighborSet_of_triangleFree hTF v
    have hdAB : Disjoint (N u) (N v) := Set.disjoint_left.mpr fun x hxA hxB =>
      hTF {u, v, x} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hxA, hxB⟩)
    have hdRA : Disjoint R (N u) := Set.disjoint_left.mpr fun _ hx hy => hx.2 (Or.inl hy)
    have hdRB : Disjoint R (N v) := Set.disjoint_left.mpr fun _ hx hy => hx.2 (Or.inr hy)
    have ha5 : 5 * d u < 2 * n := hα (N u) hiA
    have hb5 : 5 * d v < 2 * n := hα (N v) hiB
    have hr5 : 5 * R.ncard < 2 * n := hα R hi
    have hRaCap (x : V) (hx : x ∈ N u) : 2 * (N x ∩ R).ncard + 2 * d v < n :=
      cross_cap G v x R hdRB hpair (fun h => Set.disjoint_left.mp hdAB hx h.symm)
    have hRbCap (x : V) (hx : x ∈ N v) : 2 * (N x ∩ R).ncard + 2 * d u < n :=
      cross_cap G u x R hdRA hpair (fun h => Set.disjoint_left.mp hdAB h.symm hx)
    have haCap (x : V) (hx : x ∈ R) : 2 * (N x ∩ N u).ncard + 2 * d v < n :=
      cross_cap G v x (N u) hdAB hpair (fun h => hx.2 (Or.inr h.symm))
    have hnc : n ≤ 2 * ((N u).ncard + R.ncard) := by
      change n ≤ 2 * (d u + R.ncard); change 12 ≤ n at hn; omega
    have hnr : n ≤ 2 * (R.ncard + (N v).ncard) := by
      change n ≤ 2 * (R.ncard + d v); change 12 ≤ n at hn; omega
    have hnru : n ≤ 2 * (R.ncard + (N u).ncard) := by
      change n ≤ 2 * (R.ncard + d u); change 12 ≤ n at hn; omega
    have hab := gap_product G (N u) R hiA hi hdRA.symm hnc (by change 2 * d u < n; change 12 ≤ n at hn; omega)
      (d v) (by change 12 ≤ n at hn; omega) (fun x hx => le_of_lt (haCap x hx)) hfrac
    have har := gap_product G R (N v) hi hiB hdRB hnr (by change 2 * R.ncard < n; change 12 ≤ n at hn; omega)
      (d u) (by change 12 ≤ n at hn; omega) (fun x hx => le_of_lt (hRbCap x hx)) hfrac
    have hbr := gap_product G R (N u) hi hiA hdRA hnru (by change 2 * R.ncard < n; change 12 ≤ n at hn; omega)
      (d v) (by change 12 ≤ n at hn; omega) (fun x hx => le_of_lt (hRaCap x hx)) hfrac
    change 2 * (n : ℚ) ^ 2 < 25 * ((n : ℚ) - 2 * d u) * ((n : ℚ) - 2 * d v) at hab
    change 2 * (n : ℚ) ^ 2 < 25 * ((n : ℚ) - 2 * R.ncard) * ((n : ℚ) - 2 * d u) at har
    change 2 * (n : ℚ) ^ 2 < 25 * ((n : ℚ) - 2 * R.ncard) * ((n : ℚ) - 2 * d v) at hbr
    have haLo : 707 * n < 2500 * d u := large_part (by change 12 ≤ n at hn; omega)
      (show d u + d v + R.ncard = n from hcount) (by
      linarith only [hbr, show 25 * ((n : ℚ) - 2 * R.ncard) * ((n : ℚ) - 2 * d v) =
        25 * ((n : ℚ) - 2 * d v) * ((n : ℚ) - 2 * R.ncard) by ring])
    have hbLo : 707 * n < 2500 * d v := large_part (by change 12 ≤ n at hn; omega)
      (show d v + R.ncard + d u = n by omega) (by
      linarith only [har, show 25 * ((n : ℚ) - 2 * R.ncard) * ((n : ℚ) - 2 * d u) =
        25 * ((n : ℚ) - 2 * d u) * ((n : ℚ) - 2 * R.ncard) by ring])
    have hrLo : 707 * n < 2500 * R.ncard := large_part (by change 12 ≤ n at hn; omega)
      (show R.ncard + d u + d v = n by omega) hab
    have hRdeg (x : V) (hx : x ∈ R) : d x < R.ncard := by
      have hh := hlocal x hx; omega
    have hbudget' : 2 * e + R.ncard ≤ 2 * d u * d v + R.ncard ^ 2 := by omega
    exact h1 V G c u v hTF hn heLo heHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin
      hsum hD hquad hcub hmom hcomp huv hu hv hmax htriple hC4 hpairFloor hNcut he01 he01up
      hi hcount hRdeg haLo hbLo hrLo hbudget' hfrac
  · have heR : ∃ x ∈ R, ∃ y ∈ R, G.Adj x y := by
      by_contra! hf
      exact hi fun x hx y hy _ => hf x hx y hy
    have hinside (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ R) (hxy : G.Adj x y) :
        n + 2 * ((N x ∩ R).ncard + (N y ∩ R).ncard) < 4 * R.ncard := by
      have hleft := hlocal x hx
      have hright := hlocal y hy
      have hsumxy := (hsum x y hxy).1
      change n ≤ 2 * (d x + d y) at hsumxy
      omega
    exact h2 V G c u v hTF hn heLo heHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin
      hsum hD hquad hcub hmom hcomp huv hu hv hmax hR htriple hC4 hpairFloor hNcut he01 he01up
      heR hcount hlocal hinside hbudget hfrac

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
