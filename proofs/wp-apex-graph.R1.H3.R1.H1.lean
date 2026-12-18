import OMAReductions.R_wp_apex_graph_R1_H3_R1
import Mathlib

-- Step wp-apex-graph.R1.H3.R1.H1
-- Credit: @Deldor14 for the adaptation to IsMinor and the growth step.
-- Credit: @bdolan02 for the ten-vertex branch-set construction and its proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/296238
-- Source file: proofs/opg-jorgensens-conjecture.R1.H2.R1.H1.lean
-- Git blob f93fa87934a4eec35645c9b65cdc45e32ddef408 (Apache-2.0, modified).
-- Parent degree and connectivity lemmas: @zxcipo753.
-- Mathematical attribution: Mader (1968), Jørgensen (1994).

/-!
# Jorgensen's conjecture: the ten-vertex case

Every 6-connected graph `G` on 10 vertices has minimum degree at least 6, so its complement
`H = Gᶜ` has maximum degree at most 3. We show unconditionally that `G` contains a `K_6` minor
(discharging `H1` vacuously):

1. If `H` contains a `K_4`, its four vertices are completely joined in `G` to the remaining six
   vertices `R`. Choosing any edge `r₁r₂` of `G[R]` (which exists since `Δ(H) ≤ 3 < 5`),
   `{r₁}, {r₂}` and four pairs matching `K_4` with `R \ {r₁, r₂}` form a `K_6` minor.
2. Otherwise `H` is `K_4`-free. An elementary 10-vertex argument (handshaking on a 7-vertex
   subgraph if `δ(H) ≤ 2`, else analyzing induced `P_3`'s from a triangle when `H` is 3-regular)
   produces an independent set of size 4 in `H`.
3. Extending to a maximum independent set `S` of `H` (`|S| ≥ 4`):
   - `|S| ≥ 6`: six singletons of `S` form a `K_6` subgraph in `G`.
   - `|S| = 5`: every vertex of `R = V \ S` has a neighbor in `S` in `H`, so `Δ(H[R]) ≤ 2`,
     making `G[R]` connected of diameter `≤ 2`; the five singletons of `S` and `R` form a `K_6` minor.
   - `|S| = 4`: every vertex of `R = V \ S` (`|R| = 6`) has `d_R(v) ≤ 2`. Among the `C(5, 2) = 10`
     3+3 partitions `{B₅, B₆}` of `R`, each `v ∈ R` with `d_R(v) = 2` ruins at most one partition
     (disconnecting `G[B_i]`) and each `s ∈ S` with `|N_H(s) ∩ R| = 3` ruins at most one partition.
     By double counting, if all 6 vertices of `R` have `d_R(v) = 2` then at most 2 vertices of `S`
     have 3 neighbors in `R`, so in all cases at most `9 < 10` partitions are ruined. The remaining
     partition `{B₅, B₆}` together with the four singletons of `S` forms a `K_6` minor.
-/

namespace OMA.ApexTen

open OMA.S_wp_apex_graph OMA.R_wp_apex_graph_R1_H3_R1 SimpleGraph

/-- A model with links indexed by distinct pairs, independent of the target graph. -/
private def SixModel {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ B : Fin 6 → Set V, (∀ i, (B i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, (G.induce (B i)).Connected) ∧
    ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `S` is a clique in `H`. -/
private def IsCliqueFinset (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v

/-- `S` is an independent set in `H`. -/
private def IsIndepFinset (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ H.Adj u v

omit [Fintype V] [DecidableEq V] in
private lemma adj_of_not_compl_adj (G : SimpleGraph V) {u v : V}
    (hne : u ≠ v) (h : ¬ Gᶜ.Adj u v) : G.Adj u v := by
  by_contra hna
  exact h ⟨hne, hna⟩

private lemma compl_neighborFinset_card_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hdeg : ∀ v : V, 6 ≤ G.degree v) (v : V) :
    (Gᶜ.neighborFinset v).card ≤ 3 := by
  classical
  have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro x hx hxc
    rw [mem_neighborFinset] at hx hxc
    exact hxc.2 hx
  have hsub : G.neighborFinset v ∪ Gᶜ.neighborFinset v ⊆ Finset.univ.erase v := by
    intro x hx
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ x⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (G.ne_of_adj ((G.mem_neighborFinset v x).mp hx)).symm
    · exact (Gᶜ.ne_of_adj ((Gᶜ.mem_neighborFinset v x).mp hx)).symm
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, hcard, G.card_neighborFinset_eq_degree] at hle
  have := hdeg v
  omega

/-- Part 1: If `Gᶜ` contains a 4-clique, then `G` has a `K_6` minor. -/
private lemma k4_hasK6Minor (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10)
    (hHdeg : ∀ v : V, (Gᶜ.neighborFinset v).card ≤ 3)
    (Q : Finset V) (hQcard : Q.card = 4) (hQclq : IsCliqueFinset Gᶜ Q) :
    SixModel G := by
  classical
  let H := Gᶜ
  have hHdeg' : ∀ v : V, (H.neighborFinset v).card ≤ 3 := hHdeg
  let R : Finset V := Finset.univ \ Q
  have hRcard : R.card = 6 := by
    rw [Finset.card_univ_sdiff, hcard, hQcard]
  have hQR_adj : ∀ q ∈ Q, ∀ r ∈ R, G.Adj q r := by
    intro q hq r hr
    have hrQ : r ∉ Q := (Finset.mem_sdiff.mp hr).2
    have hqr : q ≠ r := fun h => hrQ (h ▸ hq)
    have hsub : Q.erase q ⊆ H.neighborFinset q := by
      intro x hx
      rw [mem_neighborFinset]
      exact hQclq q hq x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm
    have heq : H.neighborFinset q = Q.erase q :=
      (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_erase_of_mem hq, hQcard]; exact hHdeg' q)).symm
    apply adj_of_not_compl_adj G hqr
    intro hadj
    have hmem : r ∈ H.neighborFinset q := (H.mem_neighborFinset q r).mpr hadj
    rw [heq] at hmem
    exact hrQ (Finset.mem_of_mem_erase hmem)
  obtain ⟨r1, hr1⟩ : R.Nonempty := Finset.card_pos.mp (by omega)
  have hr2_ex : ((R.erase r1) \ H.neighborFinset r1).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff]
    have hinter : (H.neighborFinset r1 ∩ R.erase r1).card ≤ (H.neighborFinset r1).card :=
      Finset.card_le_card Finset.inter_subset_left
    have he1 : (R.erase r1).card = 5 := by rw [Finset.card_erase_of_mem hr1, hRcard]
    have hd1 := hHdeg' r1
    omega
  obtain ⟨r2, hr2⟩ := hr2_ex
  rw [Finset.mem_sdiff, Finset.mem_erase, H.mem_neighborFinset] at hr2
  obtain ⟨⟨hr21, hr2R⟩, hr12_notH⟩ := hr2
  have hr12_G : G.Adj r1 r2 := adj_of_not_compl_adj G hr21.symm hr12_notH
  let R' : Finset V := (R.erase r1).erase r2
  have hR'card : R'.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr21, hr2R⟩),
      Finset.card_erase_of_mem hr1, hRcard]
  let q : Fin 4 → V := fun i => (Q.equivFin.symm (Fin.cast hQcard.symm i)).1
  let r : Fin 4 → V := fun i => (R'.equivFin.symm (Fin.cast hR'card.symm i)).1
  have hq_inj : Function.Injective q :=
    Subtype.val_injective.comp (Q.equivFin.symm.injective.comp (Fin.cast_injective _))
  have hr_inj : Function.Injective r :=
    Subtype.val_injective.comp (R'.equivFin.symm.injective.comp (Fin.cast_injective _))
  have hq_mem : ∀ i, q i ∈ Q := fun i => (Q.equivFin.symm (Fin.cast hQcard.symm i)).2
  have hr_mem' : ∀ i, r i ∈ R' := fun i => (R'.equivFin.symm (Fin.cast hR'card.symm i)).2
  have hr_mem : ∀ i, r i ∈ R := fun i =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hr_mem' i))
  have hr_ne1 : ∀ i, r i ≠ r1 := fun i =>
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hr_mem' i))
  have hr_ne2 : ∀ i, r i ≠ r2 := fun i => Finset.ne_of_mem_erase (hr_mem' i)
  have hq_ne_R : ∀ i, ∀ x ∈ R, q i ≠ x := fun i x hx h =>
    (Finset.mem_sdiff.mp hx).2 (h ▸ hq_mem i)
  let B : Fin 6 → Set V := fun i =>
    if h0 : i.val = 0 then {r1}
    else if h1 : i.val = 1 then {r2}
    else {q ⟨i.val - 2, by omega⟩, r ⟨i.val - 2, by omega⟩}
  have hB0 : ∀ i : Fin 6, i.val = 0 → B i = {r1} := fun i h => dif_pos h
  have hB1 : ∀ i : Fin 6, i.val ≠ 0 → i.val = 1 → B i = {r2} :=
    fun i h0 h1 => (dif_neg h0).trans (dif_pos h1)
  have hB2 : ∀ (i : Fin 6) (h0 : i.val ≠ 0) (h1 : i.val ≠ 1),
      B i = {q ⟨i.val - 2, by omega⟩, r ⟨i.val - 2, by omega⟩} :=
    fun i h0 h1 => (dif_neg h0).trans (dif_neg h1)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi0 : i.val = 0
    · rw [hB0 i hi0]; exact ⟨r1, Set.mem_singleton _⟩
    · by_cases hi1 : i.val = 1
      · rw [hB1 i hi0 hi1]; exact ⟨r2, Set.mem_singleton _⟩
      · rw [hB2 i hi0 hi1]; exact ⟨q _, Set.mem_insert _ _⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    by_cases hi0 : i.val = 0
    · rw [hB0 i hi0, Set.mem_singleton_iff] at hxi; subst hxi
      by_cases hj0 : j.val = 0
      · exact hij (Fin.ext (by omega))
      · by_cases hj1 : j.val = 1
        · rw [hB1 j hj0 hj1, Set.mem_singleton_iff] at hxj
          exact hr21.symm hxj
        · rw [hB2 j hj0 hj1, Set.mem_insert_iff, Set.mem_singleton_iff] at hxj
          rcases hxj with h | h
          · exact hq_ne_R _ _ hr1 h.symm
          · exact hr_ne1 _ h.symm
    · by_cases hi1 : i.val = 1
      · rw [hB1 i hi0 hi1, Set.mem_singleton_iff] at hxi; subst hxi
        by_cases hj0 : j.val = 0
        · rw [hB0 j hj0, Set.mem_singleton_iff] at hxj
          exact hr21 hxj
        · by_cases hj1 : j.val = 1
          · exact hij (Fin.ext (by omega))
          · rw [hB2 j hj0 hj1, Set.mem_insert_iff, Set.mem_singleton_iff] at hxj
            rcases hxj with h | h
            · exact hq_ne_R _ _ hr2R h.symm
            · exact hr_ne2 _ h.symm
      · rw [hB2 i hi0 hi1, Set.mem_insert_iff, Set.mem_singleton_iff] at hxi
        by_cases hj0 : j.val = 0
        · rw [hB0 j hj0, Set.mem_singleton_iff] at hxj; subst hxj
          rcases hxi with h | h
          · exact hq_ne_R _ _ hr1 h.symm
          · exact hr_ne1 _ h.symm
        · by_cases hj1 : j.val = 1
          · rw [hB1 j hj0 hj1, Set.mem_singleton_iff] at hxj; subst hxj
            rcases hxi with h | h
            · exact hq_ne_R _ _ hr2R h.symm
            · exact hr_ne2 _ h.symm
          · rw [hB2 j hj0 hj1, Set.mem_insert_iff, Set.mem_singleton_iff] at hxj
            rcases hxi with rfl | rfl <;> rcases hxj with h | h
            · have hfin := hq_inj h
              exact hij (Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega))
            · exact hq_ne_R _ _ (hr_mem _) h
            · exact hq_ne_R _ _ (hr_mem _) h.symm
            · have hfin := hr_inj h
              exact hij (Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega))
  · intro i
    by_cases hi0 : i.val = 0
    · rw [hB0 i hi0]; exact connected_singleton G r1
    · by_cases hi1 : i.val = 1
      · rw [hB1 i hi0 hi1]; exact connected_singleton G r2
      · rw [hB2 i hi0 hi1]; exact connected_pair G (hQR_adj _ (hq_mem _) _ (hr_mem _))
  · intro i j hij
    by_cases hi0 : i.val = 0
    · rw [hB0 i hi0]
      by_cases hj0 : j.val = 0
      · exact absurd (Fin.ext (by omega)) hij
      · by_cases hj1 : j.val = 1
        · rw [hB1 j hj0 hj1]
          exact ⟨r1, Set.mem_singleton _, r2, Set.mem_singleton _, hr12_G⟩
        · rw [hB2 j hj0 hj1]
          exact ⟨r1, Set.mem_singleton _, q ⟨j.val - 2, by omega⟩, Set.mem_insert _ _,
            (hQR_adj _ (hq_mem _) _ hr1).symm⟩
    · by_cases hi1 : i.val = 1
      · rw [hB1 i hi0 hi1]
        by_cases hj0 : j.val = 0
        · rw [hB0 j hj0]
          exact ⟨r2, Set.mem_singleton _, r1, Set.mem_singleton _, hr12_G.symm⟩
        · by_cases hj1 : j.val = 1
          · exact absurd (Fin.ext (by omega)) hij
          · rw [hB2 j hj0 hj1]
            exact ⟨r2, Set.mem_singleton _, q ⟨j.val - 2, by omega⟩, Set.mem_insert _ _,
              (hQR_adj _ (hq_mem _) _ hr2R).symm⟩
      · rw [hB2 i hi0 hi1]
        by_cases hj0 : j.val = 0
        · rw [hB0 j hj0]
          exact ⟨q ⟨i.val - 2, by omega⟩, Set.mem_insert _ _, r1, Set.mem_singleton _,
            hQR_adj _ (hq_mem _) _ hr1⟩
        · by_cases hj1 : j.val = 1
          · rw [hB1 j hj0 hj1]
            exact ⟨q ⟨i.val - 2, by omega⟩, Set.mem_insert _ _, r2, Set.mem_singleton _,
              hQR_adj _ (hq_mem _) _ hr2R⟩
          · rw [hB2 j hj0 hj1]
            exact ⟨q ⟨i.val - 2, by omega⟩, Set.mem_insert _ _,
              r ⟨j.val - 2, by omega⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _),
              hQR_adj _ (hq_mem _) _ (hr_mem _)⟩

omit [Fintype V] [DecidableEq V] in
/-- Helper: a subset of size `≥ 4` in a `K_4`-free graph contains two distinct non-adjacent vertices. -/
private lemma exists_nonadj_of_card_ge_four (H : SimpleGraph V)
    (hnoK4 : ∀ Q : Finset V, Q.card = 4 → ¬ IsCliqueFinset H Q)
    (W : Finset V) (hW : 4 ≤ W.card) :
    ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ ¬ H.Adj a b := by
  obtain ⟨Q, hQW, hQ4⟩ := Finset.exists_subset_card_eq hW
  have hnc := hnoK4 Q hQ4
  unfold IsCliqueFinset at hnc
  push Not at hnc
  obtain ⟨a, ha, b, hb, hab, hna⟩ := hnc
  exact ⟨a, hQW ha, b, hQW hb, hab, hna⟩

omit [Fintype V] in
/-- Helper: a subset of size 4 is an independent set from four explicit pairwise non-adjacent vertices. -/
private lemma indep4_of_four (H : SimpleGraph V) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (nab : ¬ H.Adj a b) (nac : ¬ H.Adj a c) (nad : ¬ H.Adj a d)
    (nbc : ¬ H.Adj b c) (nbd : ¬ H.Adj b d) (ncd : ¬ H.Adj c d) :
    ∃ S : Finset V, S.card = 4 ∧ IsIndepFinset H S := by
  refine ⟨{a, b, c, d}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl huv
      | exact nab | exact fun h => nab h.symm
      | exact nac | exact fun h => nac h.symm
      | exact nad | exact fun h => nad h.symm
      | exact nbc | exact fun h => nbc h.symm
      | exact nbd | exact fun h => nbd h.symm
      | exact ncd | exact fun h => ncd h.symm

/-- Helper: in any finite graph, the sum of induced degrees on `W` is even. -/
private lemma sum_inter_neighborFinset_even (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Finset V) : Even (∑ u ∈ W, (H.neighborFinset u ∩ W).card) := by
  classical
  let HW : SimpleGraph W := H.induce (W : Set V)
  have hsum : ∑ u ∈ W, (H.neighborFinset u ∩ W).card = ∑ u : W, HW.degree u := by
    rw [← Finset.sum_coe_sort W (fun u => (H.neighborFinset u ∩ W).card)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← HW.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_inter, H.mem_neighborFinset] at hx
      rw [HW.mem_neighborFinset]
      exact hx.1
    · intro x1 _ x2 _ h
      exact congrArg Subtype.val h
    · intro y hy
      rw [HW.mem_neighborFinset] at hy
      exact ⟨y.1, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u.1 y.1).mpr hy, y.2⟩, rfl⟩
  rw [hsum, HW.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

/-- Part 2: Every 10-vertex `K_4`-free graph with `Δ(H) ≤ 3` has an independent set of size 4. -/
private lemma indep4_of_no_k4 (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcard : Fintype.card V = 10)
    (hdeg : ∀ v : V, (H.neighborFinset v).card ≤ 3)
    (hnoK4 : ∀ Q : Finset V, Q.card = 4 → ¬ IsCliqueFinset H Q) :
    ∃ S : Finset V, S.card = 4 ∧ IsIndepFinset H S := by
  classical
  by_contra hnoI4
  -- Step 2a: Every vertex has degree exactly 3.
  have hreg : ∀ v : V, (H.neighborFinset v).card = 3 := by
    intro v
    by_contra hne3
    have hv2 : (H.neighborFinset v).card ≤ 2 := by have := hdeg v; omega
    let V1 : Finset V := Finset.univ \ insert v (H.neighborFinset v)
    have hV1 : 7 ≤ V1.card := by
      rw [Finset.card_univ_sdiff, hcard,
        Finset.card_insert_of_notMem (H.notMem_neighborFinset_self v)]
      omega
    obtain ⟨W, hWV1, hW7⟩ := Finset.exists_subset_card_eq hV1
    have hex_u : ∃ u ∈ W, (H.neighborFinset u ∩ W).card ≤ 2 := by
      by_contra hall
      push Not at hall
      have hall3 : ∀ u ∈ W, (H.neighborFinset u ∩ W).card = 3 := fun u hu => by
        have h1 : 3 ≤ (H.neighborFinset u ∩ W).card := hall u hu
        have h2 : (H.neighborFinset u ∩ W).card ≤ (H.neighborFinset u).card :=
          Finset.card_le_card Finset.inter_subset_left
        have h3 := hdeg u
        omega
      have hev := sum_inter_neighborFinset_even H W
      rw [Finset.sum_congr rfl hall3, Finset.sum_const, smul_eq_mul, hW7] at hev
      obtain ⟨k, hk⟩ := hev
      omega
    obtain ⟨u, huW, hu2⟩ := hex_u
    let W' : Finset V := W \ insert u (H.neighborFinset u)
    have hW'4 : 4 ≤ W'.card := by
      have hcap : insert u (H.neighborFinset u) ∩ W = insert u (H.neighborFinset u ∩ W) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxN, hxW⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxN, hxW⟩
        · rintro (rfl | ⟨hxN, hxW⟩)
          · exact ⟨Or.inl rfl, huW⟩
          · exact ⟨Or.inr hxN, hxW⟩
      rw [show W'.card = W.card - (insert u (H.neighborFinset u) ∩ W).card from Finset.card_sdiff,
        hcap, Finset.card_insert_of_notMem (fun h =>
          H.notMem_neighborFinset_self u (Finset.mem_inter.mp h).1), hW7]
      omega
    obtain ⟨w1, hw1, w2, hw2, hw12, hnw12⟩ := exists_nonadj_of_card_ge_four H hnoK4 W' hW'4
    have huV1 : u ∈ V1 := hWV1 huW
    have hw1V1 : w1 ∈ V1 := hWV1 (Finset.mem_sdiff.mp hw1).1
    have hw2V1 : w2 ∈ V1 := hWV1 (Finset.mem_sdiff.mp hw2).1
    have hv_out : ∀ x ∈ V1, v ≠ x ∧ ¬ H.Adj v x := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_insert, H.mem_neighborFinset, not_or] at hx
      exact ⟨Ne.symm hx.2.1, hx.2.2⟩
    have hu_out : ∀ x ∈ W', u ≠ x ∧ ¬ H.Adj u x := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_insert, H.mem_neighborFinset, not_or] at hx
      exact ⟨Ne.symm hx.2.1, hx.2.2⟩
    exact hnoI4 (indep4_of_four H (hv_out u huV1).1 (hv_out w1 hw1V1).1 (hv_out w2 hw2V1).1
      (hu_out w1 hw1).1 (hu_out w2 hw2).1 hw12
      (hv_out u huV1).2 (hv_out w1 hw1V1).2 (hv_out w2 hw2V1).2
      (hu_out w1 hw1).2 (hu_out w2 hw2).2 hnw12)
  -- Step 2b: Every induced P_3 (x - y - z) has N(x) ∩ N(z) = {y} and R(x, z) a 3-clique.
  have hp3 : ∀ x y z : V, x ≠ z → H.Adj x y → H.Adj y z → ¬ H.Adj x z →
      let Rxz := Finset.univ \ ({x, z} ∪ H.neighborFinset x ∪ H.neighborFinset z)
      Rxz.card = 3 ∧ IsCliqueFinset H Rxz ∧ H.neighborFinset x ∩ H.neighborFinset z = {y} := by
    intro x y z hxz hxy hyz hnxz
    dsimp only
    let Nx := H.neighborFinset x
    let Nz := H.neighborFinset z
    let U := {x, z} ∪ Nx ∪ Nz
    let Rxz := Finset.univ \ U
    have hy_inter : y ∈ Nx ∩ Nz :=
      Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x y).mpr hxy,
        (H.mem_neighborFinset z y).mpr hyz.symm⟩
    have hinter_pos : 1 ≤ (Nx ∩ Nz).card := Finset.card_pos.mpr ⟨y, hy_inter⟩
    have hunion_le : (Nx ∪ Nz).card ≤ 5 := by
      have h := Finset.card_union_add_card_inter Nx Nz
      rw [hreg x, hreg z] at h
      omega
    have hdisj : Disjoint ({x, z} : Finset V) (Nx ∪ Nz) := by
      rw [Finset.disjoint_left]
      intro w hw hwn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_union, H.mem_neighborFinset, H.mem_neighborFinset] at hwn
      rcases hw with rfl | rfl
      · rcases hwn with h | h
        · exact H.ne_of_adj h rfl
        · exact hnxz h.symm
      · rcases hwn with h | h
        · exact hnxz h
        · exact H.ne_of_adj h rfl
    have hUcard : U.card = 2 + (Nx ∪ Nz).card := by
      have hUeq : U = {x, z} ∪ (Nx ∪ Nz) := by simp [U, Finset.union_assoc]
      rw [hUeq, Finset.card_union_of_disjoint hdisj, Finset.card_pair hxz]
    have hRxz_ge : 3 ≤ Rxz.card := by
      rw [Finset.card_univ_sdiff, hcard]
      omega
    have hRxz_clq : IsCliqueFinset H Rxz := by
      intro w1 hw1 w2 hw2 hw12
      by_contra hnw12
      have hmem : ∀ w ∈ Rxz, x ≠ w ∧ z ≠ w ∧ ¬ H.Adj x w ∧ ¬ H.Adj z w := by
        intro w hw
        simp only [Rxz, U, Nx, Nz, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton, H.mem_neighborFinset, true_and, not_or] at hw
        exact ⟨Ne.symm hw.1.1.1, Ne.symm hw.1.1.2, hw.1.2, hw.2⟩
      exact hnoI4 (indep4_of_four H hxz (hmem w1 hw1).1 (hmem w2 hw2).1
        (hmem w1 hw1).2.1 (hmem w2 hw2).2.1 hw12
        hnxz (hmem w1 hw1).2.2.1 (hmem w2 hw2).2.2.1
        (hmem w1 hw1).2.2.2 (hmem w2 hw2).2.2.2 hnw12)
    have hRxz_le : Rxz.card ≤ 3 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨Q, hQR, hQ4⟩ := Finset.exists_subset_card_eq hgt
      exact hnoK4 Q hQ4 (fun u hu v hv huv => hRxz_clq u (hQR hu) v (hQR hv) huv)
    have hRxz_eq : Rxz.card = 3 := by omega
    have hU7 : U.card = 7 := by
      rw [Finset.card_univ_sdiff, hcard] at hRxz_eq
      omega
    have hinter1 : (Nx ∩ Nz).card = 1 := by
      have h := Finset.card_union_add_card_inter Nx Nz
      rw [hreg x, hreg z] at h
      omega
    have hinter_eq : Nx ∩ Nz = {y} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hy_inter)
        (by rw [Finset.card_singleton, hinter1])).symm
    exact ⟨hRxz_eq, hRxz_clq, hinter_eq⟩
  -- Step 2c: H has a triangle T = {a, b, c}.
  obtain ⟨y0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hny0_card : (insert y0 (H.neighborFinset y0)).card = 4 := by
    rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self y0), hreg y0]
  obtain ⟨x0, hx0, z0, hz0, hxz0, hnxz0⟩ :=
    exists_nonadj_of_card_ge_four H hnoK4 (insert y0 (H.neighborFinset y0)) (by omega)
  have hx0' : H.Adj x0 y0 := by
    rcases Finset.mem_insert.mp hx0 with rfl | hx0
    · exfalso
      rcases Finset.mem_insert.mp hz0 with rfl | hz0
      · exact hxz0 rfl
      · exact hnxz0 ((H.mem_neighborFinset x0 z0).mp hz0)
    · exact ((H.mem_neighborFinset y0 x0).mp hx0).symm
  have hz0' : H.Adj y0 z0 := by
    rcases Finset.mem_insert.mp hz0 with rfl | hz0
    · exfalso; exact hnxz0 hx0'
    · exact (H.mem_neighborFinset y0 z0).mp hz0
  obtain ⟨hT3, hTclq, _⟩ := hp3 x0 y0 z0 hxz0 hx0' hz0' hnxz0
  let T := Finset.univ \ ({x0, z0} ∪ H.neighborFinset x0 ∪ H.neighborFinset z0)
  obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hT3
  have haT : a ∈ T := by dsimp only [T]; rw [hTeq]; simp
  have hbT : b ∈ T := by dsimp only [T]; rw [hTeq]; simp
  have hcT : c ∈ T := by dsimp only [T]; rw [hTeq]; simp
  have h_ab : H.Adj a b := hTclq a haT b hbT hab
  have h_ac : H.Adj a c := hTclq a haT c hcT hac
  have h_bc : H.Adj b c := hTclq b hbT c hcT hbc
  -- Step 2d: Unique outside neighbors a', b', c' of a, b, c.
  have hex_out : ∀ u v w : V, v ≠ w → H.Adj u v → H.Adj u w →
      ∃ u' : V, u' ≠ u ∧ u' ≠ v ∧ u' ≠ w ∧ H.neighborFinset u = {v, w, u'} := by
    intro u v w hvw huv huw
    have hsub : ({v, w} : Finset V) ⊆ H.neighborFinset u := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (H.mem_neighborFinset u _).mpr huv
      · rw [Finset.mem_singleton.mp hx]; exact (H.mem_neighborFinset u w).mpr huw
    have hdiff : (H.neighborFinset u \ {v, w}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hreg u, Finset.card_pair hvw]
    obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp hdiff
    have hu'mem : u' ∈ H.neighborFinset u \ {v, w} := by rw [hu']; simp
    rw [Finset.mem_sdiff, H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hu'mem
    refine ⟨u', (H.ne_of_adj hu'mem.1).symm, hu'mem.2.1, hu'mem.2.2, ?_⟩
    have hunion : {v, w} ∪ (H.neighborFinset u \ {v, w}) = H.neighborFinset u :=
      Finset.union_sdiff_of_subset hsub
    rw [hu'] at hunion
    ext x
    rw [← hunion]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨a', ha'a, ha'b, ha'c, hNa⟩ := hex_out a b c hbc h_ab h_ac
  obtain ⟨b', hb'b, hb'a, hb'c, hNb⟩ := hex_out b a c hac h_ab.symm h_bc
  obtain ⟨c', hc'c, hc'a, hc'b, hNc⟩ := hex_out c a b hab h_ac.symm h_bc.symm
  have h_aa' : H.Adj a a' := (H.mem_neighborFinset a a').mp (by rw [hNa]; simp)
  have h_bb' : H.Adj b b' := (H.mem_neighborFinset b b').mp (by rw [hNb]; simp)
  have h_cc' : H.Adj c c' := (H.mem_neighborFinset c c').mp (by rw [hNc]; simp)
  -- Show a', b', c' are pairwise distinct.
  have hout_ne : ∀ u v w u' : V, u ≠ v → u ≠ w → v ≠ w →
      H.Adj u v → H.Adj u w → H.Adj v w →
      u' ≠ u → u' ≠ v → u' ≠ w → H.Adj u u' → H.Adj v u' → False := by
    intro u v w u' huv huw hvw euv euw evw hu'u hu'v hu'w euu' evu'
    by_cases ewu' : H.Adj w u'
    · apply hnoK4 {u, v, w, u'}
      · rw [Finset.card_insert_of_notMem (by simp [huv, huw, hu'u.symm]),
          Finset.card_insert_of_notMem (by simp [hvw, hu'v.symm]),
          Finset.card_insert_of_notMem (by simp [hu'w.symm]), Finset.card_singleton]
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hxy | exact euv | exact euv.symm | exact euw | exact euw.symm
          | exact evw | exact evw.symm | exact euu' | exact euu'.symm | exact evu' | exact evu'.symm
          | exact ewu' | exact ewu'.symm
    · have h_inter := (hp3 u' u w hu'w euu'.symm euw (fun h => ewu' h.symm)).2.2
      have hv_in : v ∈ H.neighborFinset u' ∩ H.neighborFinset w :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u' v).mpr evu'.symm,
          (H.mem_neighborFinset w v).mpr evw.symm⟩
      rw [h_inter, Finset.mem_singleton] at hv_in
      exact huv hv_in.symm
  have ha'b' : a' ≠ b' := fun h =>
    hout_ne a b c a' hab hac hbc h_ab h_ac h_bc ha'a ha'b ha'c h_aa' (h ▸ h_bb')
  have ha'c' : a' ≠ c' := fun h =>
    hout_ne a c b a' hac hab hbc.symm h_ac h_ab h_bc.symm ha'a ha'c ha'b h_aa' (h ▸ h_cc')
  have hb'c' : b' ≠ c' := fun h =>
    hout_ne b c a b' hbc hab.symm hac.symm h_bc h_ab.symm h_ac.symm hb'b hb'c hb'a h_bb' (h ▸ h_cc')
  -- a' is non-adjacent to b and c, so a'-a-b and a'-a-c are induced P_3's.
  have hna'b : ¬ H.Adj a' b := by
    intro h
    have hm : a' ∈ H.neighborFinset b := (H.mem_neighborFinset b a').mpr h.symm
    rw [hNb] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact ha'a rfl
    · exact ha'c rfl
    · exact ha'b' rfl
  have hna'c : ¬ H.Adj a' c := by
    intro h
    have hm : a' ∈ H.neighborFinset c := (H.mem_neighborFinset c a').mpr h.symm
    rw [hNc] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact ha'a rfl
    · exact ha'b rfl
    · exact ha'c' rfl
  obtain ⟨_, hRab_clq, hIab⟩ := hp3 a' a b ha'b h_aa'.symm h_ab hna'b
  obtain ⟨_, hRac_clq, hIac⟩ := hp3 a' a c ha'c h_aa'.symm h_ac hna'c
  have hb'_notNa' : b' ∉ H.neighborFinset a' := by
    intro h
    have hm : b' ∈ H.neighborFinset a' ∩ H.neighborFinset b :=
      Finset.mem_inter.mpr ⟨h, (H.mem_neighborFinset b b').mpr h_bb'⟩
    rw [hIab, Finset.mem_singleton] at hm
    exact hb'a hm
  have hc'_notNa' : c' ∉ H.neighborFinset a' := by
    intro h
    have hm : c' ∈ H.neighborFinset a' ∩ H.neighborFinset c :=
      Finset.mem_inter.mpr ⟨h, (H.mem_neighborFinset c c').mpr h_cc'⟩
    rw [hIac, Finset.mem_singleton] at hm
    exact hc'a hm
  -- U := V \ {a, b, c, a', b', c'} has card 4 and contains (N(a')).erase a (card 2).
  let S6 : Finset V := {a, b, c, a', b', c'}
  have hS6 : S6.card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, ha'a.symm, hb'a.symm, hc'a.symm]),
      Finset.card_insert_of_notMem (by simp [hbc, ha'b.symm, hb'b.symm, hc'b.symm]),
      Finset.card_insert_of_notMem (by simp [ha'c.symm, hb'c.symm, hc'c.symm]),
      Finset.card_insert_of_notMem (by simp [ha'b', ha'c']),
      Finset.card_insert_of_notMem (by simp [hb'c']), Finset.card_singleton]
  let U : Finset V := Finset.univ \ S6
  have hU4 : U.card = 4 := by
    rw [Finset.card_univ_sdiff, hcard, hS6]
  have hNa'_sub : (H.neighborFinset a').erase a ⊆ U := by
    intro x hx
    rw [Finset.mem_erase, H.mem_neighborFinset] at hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ x, ?_⟩
    simp only [S6, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hx.1, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact hna'b hx.2
    · rintro rfl; exact hna'c hx.2
    · rintro rfl; exact H.ne_of_adj hx.2 rfl
    · rintro rfl; exact hb'_notNa' ((H.mem_neighborFinset a' _).mpr hx.2)
    · rintro rfl; exact hc'_notNa' ((H.mem_neighborFinset a' _).mpr hx.2)
  have hUdiff : (U \ (H.neighborFinset a').erase a).card = 2 := by
    rw [Finset.card_sdiff_of_subset hNa'_sub, hU4,
      Finset.card_erase_of_mem ((H.mem_neighborFinset a' a).mpr h_aa'.symm), hreg a']
  obtain ⟨v1, v2, hv12, hV12eq⟩ := Finset.card_eq_two.mp hUdiff
  have hv_props : ∀ v ∈ ({v1, v2} : Finset V),
      v ∉ S6 ∧ v ∉ H.neighborFinset a' := by
    intro v hv
    rw [← hV12eq, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_erase] at hv
    refine ⟨hv.1.2, fun hna => hv.2 ⟨?_, hna⟩⟩
    rintro rfl
    exact hv.1.2 (by simp [S6])
  have hv1p := hv_props v1 (by simp)
  have hv2p := hv_props v2 (by simp)
  have hv_ne : ∀ v : V, v ∉ S6 →
      v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ a' ∧ v ≠ b' ∧ v ≠ c' := by
    intro v hv
    simp only [S6, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  have hv1n := hv_ne v1 hv1p.1
  have hv2n := hv_ne v2 hv2p.1
  -- Both {c', v1, v2} and {b', v1, v2} are subsets of R(a', b) and R(a', c), hence cliques!
  have hsub_ab : ({c', v1, v2} : Finset V) ⊆
      Finset.univ \ ({a', b} ∪ H.neighborFinset a' ∪ H.neighborFinset b) := by
    intro x hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ x, ?_⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hNb, not_or]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨⟨⟨ha'c'.symm, hc'b⟩, hc'_notNa'⟩, hc'a, hc'c, hb'c'.symm⟩
    · exact ⟨⟨⟨hv1n.2.2.2.1, hv1n.2.1⟩, hv1p.2⟩, hv1n.1, hv1n.2.2.1, hv1n.2.2.2.2.1⟩
    · exact ⟨⟨⟨hv2n.2.2.2.1, hv2n.2.1⟩, hv2p.2⟩, hv2n.1, hv2n.2.2.1, hv2n.2.2.2.2.1⟩
  have hsub_ac : ({b', v1, v2} : Finset V) ⊆
      Finset.univ \ ({a', c} ∪ H.neighborFinset a' ∪ H.neighborFinset c) := by
    intro x hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ x, ?_⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hNc, not_or]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨⟨⟨ha'b'.symm, hb'c⟩, hb'_notNa'⟩, hb'a, hb'b, hb'c'⟩
    · exact ⟨⟨⟨hv1n.2.2.2.1, hv1n.2.2.1⟩, hv1p.2⟩, hv1n.1, hv1n.2.1, hv1n.2.2.2.2.2⟩
    · exact ⟨⟨⟨hv2n.2.2.2.1, hv2n.2.2.1⟩, hv2p.2⟩, hv2n.1, hv2n.2.1, hv2n.2.2.2.2.2⟩
  have h_v1v2 : H.Adj v1 v2 := hRab_clq v1 (hsub_ab (by simp)) v2 (hsub_ab (by simp)) hv12
  have h_c'v1 : H.Adj c' v1 :=
    hRab_clq c' (hsub_ab (by simp)) v1 (hsub_ab (by simp)) hv1n.2.2.2.2.2.symm
  have h_c'v2 : H.Adj c' v2 :=
    hRab_clq c' (hsub_ab (by simp)) v2 (hsub_ab (by simp)) hv2n.2.2.2.2.2.symm
  have h_b'v1 : H.Adj b' v1 :=
    hRac_clq b' (hsub_ac (by simp)) v1 (hsub_ac (by simp)) hv1n.2.2.2.2.1.symm
  have h_b'v2 : H.Adj b' v2 :=
    hRac_clq b' (hsub_ac (by simp)) v2 (hsub_ac (by simp)) hv2n.2.2.2.2.1.symm
  by_cases h_b'c' : H.Adj b' c'
  · apply hnoK4 {b', c', v1, v2}
    · rw [Finset.card_insert_of_notMem (by simp [hb'c', hv1n.2.2.2.2.1.symm, hv2n.2.2.2.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [hv1n.2.2.2.2.2.symm, hv2n.2.2.2.2.2.symm]),
        Finset.card_insert_of_notMem (by simp [hv12]), Finset.card_singleton]
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hxy | exact h_b'c' | exact h_b'c'.symm
        | exact h_b'v1 | exact h_b'v1.symm | exact h_b'v2 | exact h_b'v2.symm
        | exact h_c'v1 | exact h_c'v1.symm | exact h_c'v2 | exact h_c'v2.symm
        | exact h_v1v2 | exact h_v1v2.symm
  · have h_inter := (hp3 b' v1 c' hb'c' h_b'v1 h_c'v1.symm h_b'c').2.2
    have hv2_in : v2 ∈ H.neighborFinset b' ∩ H.neighborFinset c' :=
      Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b' v2).mpr h_b'v2,
        (H.mem_neighborFinset c' v2).mpr h_c'v2⟩
    rw [h_inter, Finset.mem_singleton] at hv2_in
    exact hv12 hv2_in.symm

omit [Fintype V] [DecidableEq V] in
/-- Case 3a: An independent set of size `≥ 6` in `Gᶜ` yields a `K_6` subgraph in `G`. -/
private lemma indep6_hasK6Minor (G : SimpleGraph V)
    (S : Finset V) (hS6 : 6 ≤ S.card) (hSind : IsIndepFinset Gᶜ S) :
    SixModel G := by
  classical
  obtain ⟨S6, hS6sub, hS6card⟩ := Finset.exists_subset_card_eq hS6
  let s : Fin 6 → V := fun i => (S6.equivFin.symm (Fin.cast hS6card.symm i)).1
  have hs_inj : Function.Injective s :=
    Subtype.val_injective.comp (S6.equivFin.symm.injective.comp (Fin.cast_injective _))
  have hs_mem : ∀ i, s i ∈ S := fun i => hS6sub (S6.equivFin.symm (Fin.cast hS6card.symm i)).2
  refine ⟨fun i => {s i}, fun i => ⟨s i, Set.mem_singleton _⟩, ?_,
    fun i => connected_singleton G (s i), ?_⟩
  · intro i j hij
    rw [Set.disjoint_singleton]
    exact fun h => hij (hs_inj h)
  · intro i j hij
    exact ⟨s i, Set.mem_singleton _, s j, Set.mem_singleton _,
      adj_of_not_compl_adj G (hs_inj.ne hij) (hSind _ (hs_mem i) _ (hs_mem j) (hs_inj.ne hij))⟩

/-- Case 3b: A maximal independent set of size 5 in `Gᶜ` yields a `K_6` minor in `G`. -/
private lemma max_indep5_hasK6Minor (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10)
    (hHdeg : ∀ v : V, (Gᶜ.neighborFinset v).card ≤ 3)
    (S : Finset V) (hS5 : S.card = 5) (hSind : IsIndepFinset Gᶜ S)
    (hSmax : ∀ v, v ∉ S → ∃ s ∈ S, Gᶜ.Adj v s) :
    SixModel G := by
  classical
  let H := Gᶜ
  have hHdeg' : ∀ v : V, (H.neighborFinset v).card ≤ 3 := hHdeg
  let R : Finset V := Finset.univ \ S
  have hR5 : R.card = 5 := by
    rw [Finset.card_univ_sdiff, hcard, hS5]
  have hRdeg : ∀ v ∈ R, (H.neighborFinset v ∩ R).card ≤ 2 := by
    intro v hv
    obtain ⟨s, hsS, hvs⟩ := hSmax v (Finset.mem_sdiff.mp hv).2
    have hs_in : s ∈ H.neighborFinset v := (H.mem_neighborFinset v s).mpr hvs
    have hs_notR : s ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hsS
    have hsub : H.neighborFinset v ∩ R ⊆ (H.neighborFinset v).erase s := by
      intro x hx
      rw [Finset.mem_inter] at hx
      exact Finset.mem_erase.mpr ⟨fun h => hs_notR (h ▸ hx.2), hx.1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hs_in] at hle
    have := hHdeg' v
    omega
  have hRconn : (G.induce (R : Set V)).Connected := by
    obtain ⟨r0, hr0⟩ : R.Nonempty := Finset.card_pos.mp (by omega)
    refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_, nonempty := ⟨⟨r0, hr0⟩⟩ }
    by_cases hxy : x = y
    · subst hxy; exact Reachable.refl _
    · by_cases hGxy : G.Adj x y
      · exact Adj.reachable hGxy
      · have hHxy : H.Adj x y := ⟨hxy, hGxy⟩
        let A := (H.neighborFinset x ∩ R).erase y
        let B := (H.neighborFinset y ∩ R).erase x
        let M := (R.erase x).erase y
        have hM3 : M.card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩),
            Finset.card_erase_of_mem hx, hR5]
        have hA1 : A.card ≤ 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr
            ⟨(H.mem_neighborFinset x y).mpr hHxy, hy⟩)]
          have := hRdeg x hx; omega
        have hB1 : B.card ≤ 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr
            ⟨(H.mem_neighborFinset y x).mpr hHxy.symm, hx⟩)]
          have := hRdeg y hy; omega
        have hne : (M \ (A ∪ B)).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_sdiff]
          have h2 : ((A ∪ B) ∩ M).card ≤ (A ∪ B).card :=
            Finset.card_le_card Finset.inter_subset_left
          have h3 : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
          omega
        obtain ⟨z, hz⟩ := hne
        rw [Finset.mem_sdiff, Finset.mem_union] at hz
        have hzR : z ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz.1)
        have hzy : z ≠ y := Finset.ne_of_mem_erase hz.1
        have hzx : z ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz.1)
        have hGxz : G.Adj x z := adj_of_not_compl_adj G hzx.symm fun h =>
          hz.2 (Or.inl (Finset.mem_erase.mpr ⟨hzy, Finset.mem_inter.mpr
            ⟨(H.mem_neighborFinset x z).mpr h, hzR⟩⟩))
        have hGzy : G.Adj z y := adj_of_not_compl_adj G hzy fun h =>
          hz.2 (Or.inr (Finset.mem_erase.mpr ⟨hzx, Finset.mem_inter.mpr
            ⟨(H.mem_neighborFinset y z).mpr h.symm, hzR⟩⟩))
        exact (Adj.reachable (show (G.induce (R : Set V)).Adj ⟨x, hx⟩ ⟨z, hzR⟩ from hGxz)).trans
          (Adj.reachable (show (G.induce (R : Set V)).Adj ⟨z, hzR⟩ ⟨y, hy⟩ from hGzy))
  let s : Fin 5 → V := fun i => (S.equivFin.symm (Fin.cast hS5.symm i)).1
  have hs_inj : Function.Injective s :=
    Subtype.val_injective.comp (S.equivFin.symm.injective.comp (Fin.cast_injective _))
  have hs_mem : ∀ i, s i ∈ S := fun i => (S.equivFin.symm (Fin.cast hS5.symm i)).2
  have hs_touch_R : ∀ i : Fin 5, ∃ r ∈ R, G.Adj (s i) r := by
    intro i
    have hne : (R \ H.neighborFinset (s i)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff]
      have h2 : (H.neighborFinset (s i) ∩ R).card ≤ (H.neighborFinset (s i)).card :=
        Finset.card_le_card Finset.inter_subset_left
      have h3 := hHdeg' (s i)
      omega
    obtain ⟨r, hr⟩ := hne
    rw [Finset.mem_sdiff, H.mem_neighborFinset] at hr
    have hne' : s i ≠ r := fun h => (Finset.mem_sdiff.mp hr.1).2 (h ▸ hs_mem i)
    exact ⟨r, hr.1, adj_of_not_compl_adj G hne' hr.2⟩
  let B : Fin 6 → Set V := fun i => if h : i.val < 5 then {s ⟨i.val, h⟩} else (R : Set V)
  have hB_lt : ∀ (i : Fin 6) (hi : i.val < 5), B i = {s ⟨i.val, hi⟩} := fun i hi => dif_pos hi
  have hB_ge : ∀ (i : Fin 6), ¬ i.val < 5 → B i = (R : Set V) := fun i hi => dif_neg hi
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < 5
    · rw [hB_lt i hi]; exact ⟨s _, Set.mem_singleton _⟩
    · rw [hB_ge i hi]; obtain ⟨r0, hr0⟩ : R.Nonempty := Finset.card_pos.mp (by omega); exact ⟨r0, hr0⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    by_cases hi : i.val < 5
    · rw [hB_lt i hi, Set.mem_singleton_iff] at hxi; subst hxi
      by_cases hj : j.val < 5
      · rw [hB_lt j hj, Set.mem_singleton_iff] at hxj
        exact hij (Fin.ext (Fin.mk.inj (hs_inj hxj)))
      · rw [hB_ge j hj, Finset.mem_coe] at hxj
        exact (Finset.mem_sdiff.mp hxj).2 (hs_mem _)
    · rw [hB_ge i hi, Finset.mem_coe] at hxi
      by_cases hj : j.val < 5
      · rw [hB_lt j hj, Set.mem_singleton_iff] at hxj; subst hxj
        exact (Finset.mem_sdiff.mp hxi).2 (hs_mem _)
      · exact hij (Fin.ext (by omega))
  · intro i
    by_cases hi : i.val < 5
    · rw [hB_lt i hi]; exact connected_singleton G (s _)
    · rw [hB_ge i hi]; exact hRconn
  · intro i j hij
    by_cases hi : i.val < 5
    · rw [hB_lt i hi]
      by_cases hj : j.val < 5
      · rw [hB_lt j hj]
        have hne : (⟨i.val, hi⟩ : Fin 5) ≠ ⟨j.val, hj⟩ := fun h =>
          hij (Fin.ext (Fin.mk.inj h))
        exact ⟨s ⟨i.val, hi⟩, Set.mem_singleton _, s ⟨j.val, hj⟩, Set.mem_singleton _,
          adj_of_not_compl_adj G (hs_inj.ne hne)
            (hSind _ (hs_mem _) _ (hs_mem _) (hs_inj.ne hne))⟩
      · rw [hB_ge j hj]
        obtain ⟨r, hr, hadj⟩ := hs_touch_R ⟨i.val, hi⟩
        exact ⟨s ⟨i.val, hi⟩, Set.mem_singleton _, r, hr, hadj⟩
    · rw [hB_ge i hi]
      by_cases hj : j.val < 5
      · rw [hB_lt j hj]
        obtain ⟨r, hr, hadj⟩ := hs_touch_R ⟨j.val, hj⟩
        exact ⟨r, hr, s ⟨j.val, hj⟩, Set.mem_singleton _, hadj.symm⟩
      · exact absurd (Fin.ext (by omega)) hij

/-- Helper for Case 3c: a 3-subset `B ⊆ R` avoiding all closed `R`-neighborhoods of degree-2
vertices induces a connected subgraph of `G`. -/
private lemma connected_three_of_no_wedge (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (hRdeg : ∀ v ∈ R, (Gᶜ.neighborFinset v ∩ R).card ≤ 2)
    (B : Finset V) (hBR : B ⊆ R) (hB3 : B.card = 3)
    (hnoW : ∀ v ∈ R, (Gᶜ.neighborFinset v ∩ R).card = 2 →
      insert v (Gᶜ.neighborFinset v ∩ R) ≠ B) :
    (G.induce (B : Set V)).Connected := by
  classical
  let H := Gᶜ
  obtain ⟨b0, hb0⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
  refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_, nonempty := ⟨⟨b0, hb0⟩⟩ }
  by_cases hxy : x = y
  · subst hxy; exact Reachable.refl _
  · by_cases hGxy : G.Adj x y
    · exact Adj.reachable hGxy
    · have hHxy : H.Adj x y := ⟨hxy, hGxy⟩
      have hcard1 : ((B.erase x).erase y).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩),
          Finset.card_erase_of_mem hx, hB3]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard1
      have hz_mem : z ∈ (B.erase x).erase y := by rw [hz_eq]; simp
      have hzy : z ≠ y := Finset.ne_of_mem_erase hz_mem
      have hzx : z ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz_mem)
      have hzB : z ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz_mem)
      have hBeq : B = {x, y, z} := by
        have hsub : ({x, y, z} : Finset V) ⊆ B := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact hx
          · exact hy
          · exact hzB
        exact (Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
            Finset.card_insert_of_notMem (by simp [hzy.symm]), Finset.card_singleton, hB3])).symm
      have hno2 : ∀ u a b : V, u ∈ B → a ∈ B → b ∈ B →
          a ≠ b → B = {u, a, b} → H.Adj u a → H.Adj u b → False := by
        intro u a b hu ha hb hab hBu hua hub
        have hsub : ({a, b} : Finset V) ⊆ H.neighborFinset u ∩ R := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u _).mpr hua, hBR ha⟩
          · exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u _).mpr hub, hBR hb⟩
        have heq : H.neighborFinset u ∩ R = {a, b} :=
          (Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_pair hab]; exact hRdeg u (hBR hu))).symm
        have hcard2 : (H.neighborFinset u ∩ R).card = 2 := by rw [heq, Finset.card_pair hab]
        exact hnoW u (hBR hu) hcard2 (by rw [heq, hBu])
      have hGxz : G.Adj x z := adj_of_not_compl_adj G hzx.symm fun hHxz =>
        hno2 x y z hx hy hzB hzy.symm hBeq hHxy hHxz
      have hGzy : G.Adj z y := adj_of_not_compl_adj G hzy fun hHzy =>
        hno2 y x z hy hx hzB hzx.symm (by rw [hBeq]; ext w; simp [or_left_comm])
          hHxy.symm hHzy.symm
      exact (Adj.reachable (show (G.induce (B : Set V)).Adj ⟨x, hx⟩ ⟨z, hzB⟩ from hGxz)).trans
        (Adj.reachable (show (G.induce (B : Set V)).Adj ⟨z, hzB⟩ ⟨y, hy⟩ from hGzy))

/-- Case 3c: A maximal independent set of size 4 in `Gᶜ` yields a `111133` `K_6` minor in `G`. -/
private lemma max_indep4_hasK6Minor (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10)
    (hHdeg : ∀ v : V, (Gᶜ.neighborFinset v).card ≤ 3)
    (S : Finset V) (hS4 : S.card = 4) (hSind : IsIndepFinset Gᶜ S)
    (hSmax : ∀ v, v ∉ S → ∃ s ∈ S, Gᶜ.Adj v s) :
    SixModel G := by
  classical
  let H := Gᶜ
  have hHdeg' : ∀ v : V, (H.neighborFinset v).card ≤ 3 := hHdeg
  let R : Finset V := Finset.univ \ S
  have hR6 : R.card = 6 := by
    rw [Finset.card_univ_sdiff, hcard, hS4]
  have hRdeg : ∀ v ∈ R, (H.neighborFinset v ∩ R).card ≤ 2 := by
    intro v hv
    obtain ⟨s, hsS, hvs⟩ := hSmax v (Finset.mem_sdiff.mp hv).2
    have hs_in : s ∈ H.neighborFinset v := (H.mem_neighborFinset v s).mpr hvs
    have hs_notR : s ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hsS
    have hsub : H.neighborFinset v ∩ R ⊆ (H.neighborFinset v).erase s := by
      intro x hx
      rw [Finset.mem_inter] at hx
      exact Finset.mem_erase.mpr ⟨fun h => hs_notR (h ▸ hx.2), hx.1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hs_in] at hle
    have := hHdeg' v
    omega
  obtain ⟨r0, hr0⟩ : R.Nonempty := Finset.card_pos.mp (by omega)
  let Pset : Finset (Finset V) := (R.erase r0).powersetCard 2
  have hPcard : Pset.card = 10 := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hr0, hR6]
    decide
  let badP : Finset V → Finset V := fun X => if r0 ∈ X then X.erase r0 else (R \ X).erase r0
  have hbadP_eq1 : ∀ P ∈ Pset, badP (insert r0 P) = P := by
    intro P hP
    have hPr : P ⊆ R.erase r0 := (Finset.mem_powersetCard.mp hP).1
    have hr0P : r0 ∉ P := fun h => (Finset.mem_erase.mp (hPr h)).1 rfl
    simp only [badP, Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert hr0P]
  have hbadP_eq2 : ∀ P ∈ Pset, badP (R \ insert r0 P) = P := by
    intro P hP
    have hPr : P ⊆ R.erase r0 := (Finset.mem_powersetCard.mp hP).1
    have hr0P : r0 ∉ P := fun h => (Finset.mem_erase.mp (hPr h)).1 rfl
    have hsubR : insert r0 P ⊆ R := Finset.insert_subset hr0 (hPr.trans (Finset.erase_subset _ _))
    have hnot : r0 ∉ R \ insert r0 P := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
    simp only [badP, hnot, ↓reduceIte, Finset.sdiff_sdiff_eq_self hsubR, Finset.erase_insert hr0P]
  let R2 : Finset V := R.filter (fun v => (H.neighborFinset v ∩ R).card = 2)
  let S3 : Finset V := S.filter (fun s => (H.neighborFinset s ∩ R).card = 3)
  have hcount : R2.card + S3.card ≤ 9 := by
    by_cases hR2 : R2.card ≤ 5
    · have hS3 : S3.card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ S)).trans (le_of_eq hS4)
      omega
    · have hR2_eq : R2 = R :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ R) (by omega)
      have hall1 : ∀ v ∈ R, (H.neighborFinset v ∩ S).card ≤ 1 := by
        intro v hv
        have hvR2 : v ∈ R2 := hR2_eq.symm ▸ hv
        have hv2 : (H.neighborFinset v ∩ R).card = 2 :=
          (Finset.mem_filter.mp hvR2).2
        have hd : Disjoint (H.neighborFinset v ∩ R) (H.neighborFinset v ∩ S) :=
          Finset.disjoint_left.mpr fun x h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
        have hsub : (H.neighborFinset v ∩ R) ∪ (H.neighborFinset v ∩ S) ⊆ H.neighborFinset v :=
          Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hd] at hle
        have := hHdeg' v
        omega
      have hdbl : ∑ s ∈ S, (H.neighborFinset s ∩ R).card =
          ∑ v ∈ R, (H.neighborFinset v ∩ S).card := by
        have hl : ∀ s ∈ S, (H.neighborFinset s ∩ R).card =
            ∑ v ∈ R, if H.Adj s v then 1 else 0 := fun s _ => by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext v
          simp only [Finset.mem_inter, Finset.mem_filter, H.mem_neighborFinset, and_comm]
        have hr : ∀ v ∈ R, (H.neighborFinset v ∩ S).card =
            ∑ s ∈ S, if H.Adj v s then 1 else 0 := fun v _ => by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext s
          simp only [Finset.mem_inter, Finset.mem_filter, H.mem_neighborFinset, and_comm]
        rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hr, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun s _ => ?_
        simp only [H.adj_comm]
      have hlow : 3 * S3.card ≤ ∑ s ∈ S, (H.neighborFinset s ∩ R).card := by
        calc 3 * S3.card
            = ∑ _s ∈ S3, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ s ∈ S3, (H.neighborFinset s ∩ R).card :=
              Finset.sum_congr rfl fun s hs => (Finset.mem_filter.mp hs).2.symm
          _ ≤ ∑ s ∈ S, (H.neighborFinset s ∩ R).card :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun _ _ _ => Nat.zero_le _)
      have hhigh : ∑ v ∈ R, (H.neighborFinset v ∩ S).card ≤ 6 := by
        calc ∑ v ∈ R, (H.neighborFinset v ∩ S).card
            ≤ ∑ _v ∈ R, 1 := Finset.sum_le_sum hall1
          _ = 6 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hR6]
      have hR2_6 : R2.card = 6 := by rw [hR2_eq, hR6]
      omega
  let Bad : Finset (Finset V) :=
    R2.image (fun v => badP (insert v (H.neighborFinset v ∩ R))) ∪
    S3.image (fun s => badP (H.neighborFinset s ∩ R))
  have hBad_le : Bad.card ≤ 9 := by
    calc Bad.card
        ≤ (R2.image (fun v => badP (insert v (H.neighborFinset v ∩ R)))).card +
          (S3.image (fun s => badP (H.neighborFinset s ∩ R))).card := Finset.card_union_le _ _
      _ ≤ R2.card + S3.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 9 := hcount
  have hgood_ne : (Pset \ Bad).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff]
    have h2 : (Bad ∩ Pset).card ≤ Bad.card := Finset.card_le_card Finset.inter_subset_left
    omega
  obtain ⟨P, hP_mem⟩ := hgood_ne
  rw [Finset.mem_sdiff] at hP_mem
  obtain ⟨hP_in, hP_notBad⟩ := hP_mem
  have hPr : P ⊆ R.erase r0 := (Finset.mem_powersetCard.mp hP_in).1
  have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp hP_in).2
  have hr0P : r0 ∉ P := fun h => (Finset.mem_erase.mp (hPr h)).1 rfl
  let B5 : Finset V := insert r0 P
  let B6 : Finset V := R \ B5
  have hB5R : B5 ⊆ R := Finset.insert_subset hr0 (hPr.trans (Finset.erase_subset _ _))
  have hB6R : B6 ⊆ R := Finset.sdiff_subset
  have hB5_3 : B5.card = 3 := by rw [Finset.card_insert_of_notMem hr0P, hP2]
  have hB6_3 : B6.card = 3 := by rw [Finset.card_sdiff_of_subset hB5R, hR6, hB5_3]
  have hB5_conn : (G.induce (B5 : Set V)).Connected := by
    refine connected_three_of_no_wedge G R hRdeg B5 hB5R hB5_3 fun v hv hv2 hEq => ?_
    apply hP_notBad
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hv2⟩, ?_⟩)
    rw [hEq]
    exact hbadP_eq1 P hP_in
  have hB6_conn : (G.induce (B6 : Set V)).Connected := by
    refine connected_three_of_no_wedge G R hRdeg B6 hB6R hB6_3 fun v hv hv2 hEq => ?_
    apply hP_notBad
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hv2⟩, ?_⟩)
    rw [hEq]
    exact hbadP_eq2 P hP_in
  have hs_touch : ∀ s ∈ S, ∀ B : Finset V, B ⊆ R → B.card = 3 → badP B = P →
      ∃ b ∈ B, G.Adj s b := by
    intro s hs B hBR hB3 hbadB
    by_contra hnone
    push Not at hnone
    have hsub : B ⊆ H.neighborFinset s ∩ R := by
      intro b hb
      have hsb : s ≠ b := fun h => (Finset.mem_sdiff.mp (hBR hb)).2 (h ▸ hs)
      exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset s b).mpr ⟨hsb, hnone b hb⟩, hBR hb⟩
    have hle : (H.neighborFinset s ∩ R).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (hHdeg' s)
    have heq : H.neighborFinset s ∩ R = B :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hB3]; exact hle)).symm
    have hcard3 : (H.neighborFinset s ∩ R).card = 3 := by rw [heq, hB3]
    apply hP_notBad
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hcard3⟩, ?_⟩)
    rw [heq]
    exact hbadB
  have hB5B6_touch : ∃ x ∈ B5, ∃ y ∈ B6, G.Adj x y := by
    obtain ⟨x, hx⟩ : B5.Nonempty := Finset.card_pos.mp (by omega)
    have hne : (B6 \ (H.neighborFinset x ∩ R)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff]
      have h2 : ((H.neighborFinset x ∩ R) ∩ B6).card ≤ (H.neighborFinset x ∩ R).card :=
        Finset.card_le_card Finset.inter_subset_left
      have h3 := hRdeg x (hB5R hx)
      omega
    obtain ⟨y, hy⟩ := hne
    rw [Finset.mem_sdiff] at hy
    have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hy.1).2 (h ▸ hx)
    refine ⟨x, hx, y, hy.1, adj_of_not_compl_adj G hxy fun hH => ?_⟩
    exact hy.2 (Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x y).mpr hH, hB6R hy.1⟩)
  let s : Fin 4 → V := fun i => (S.equivFin.symm (Fin.cast hS4.symm i)).1
  have hs_inj : Function.Injective s :=
    Subtype.val_injective.comp (S.equivFin.symm.injective.comp (Fin.cast_injective _))
  have hs_mem : ∀ i, s i ∈ S := fun i => (S.equivFin.symm (Fin.cast hS4.symm i)).2
  let B : Fin 6 → Set V := fun i =>
    if h : i.val < 4 then {s ⟨i.val, h⟩}
    else if i.val = 4 then (B5 : Set V)
    else (B6 : Set V)
  have hB_lt : ∀ (i : Fin 6) (hi : i.val < 4), B i = {s ⟨i.val, hi⟩} := fun i hi => dif_pos hi
  have hB_4 : ∀ (i : Fin 6), ¬ i.val < 4 → i.val = 4 → B i = (B5 : Set V) :=
    fun i h1 h2 => (dif_neg h1).trans (if_pos h2)
  have hB_5 : ∀ (i : Fin 6), ¬ i.val < 4 → i.val ≠ 4 → B i = (B6 : Set V) :=
    fun i h1 h2 => (dif_neg h1).trans (if_neg h2)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi4 : i.val < 4
    · rw [hB_lt i hi4]; exact ⟨s _, Set.mem_singleton _⟩
    · by_cases hi4e : i.val = 4
      · rw [hB_4 i hi4 hi4e]; obtain ⟨x, hx⟩ : B5.Nonempty := Finset.card_pos.mp (by omega); exact ⟨x, hx⟩
      · rw [hB_5 i hi4 hi4e]; obtain ⟨x, hx⟩ : B6.Nonempty := Finset.card_pos.mp (by omega); exact ⟨x, hx⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    by_cases hi4 : i.val < 4
    · rw [hB_lt i hi4, Set.mem_singleton_iff] at hxi; subst hxi
      by_cases hj4 : j.val < 4
      · rw [hB_lt j hj4, Set.mem_singleton_iff] at hxj
        exact hij (Fin.ext (Fin.mk.inj (hs_inj hxj)))
      · by_cases hj4e : j.val = 4
        · rw [hB_4 j hj4 hj4e, Finset.mem_coe] at hxj
          exact (Finset.mem_sdiff.mp (hB5R hxj)).2 (hs_mem _)
        · rw [hB_5 j hj4 hj4e, Finset.mem_coe] at hxj
          exact (Finset.mem_sdiff.mp (hB6R hxj)).2 (hs_mem _)
    · by_cases hi4e : i.val = 4
      · rw [hB_4 i hi4 hi4e, Finset.mem_coe] at hxi
        by_cases hj4 : j.val < 4
        · rw [hB_lt j hj4, Set.mem_singleton_iff] at hxj; subst hxj
          exact (Finset.mem_sdiff.mp (hB5R hxi)).2 (hs_mem _)
        · by_cases hj4e : j.val = 4
          · exact hij (Fin.ext (by omega))
          · rw [hB_5 j hj4 hj4e, Finset.mem_coe] at hxj
            exact (Finset.mem_sdiff.mp hxj).2 hxi
      · rw [hB_5 i hi4 hi4e, Finset.mem_coe] at hxi
        by_cases hj4 : j.val < 4
        · rw [hB_lt j hj4, Set.mem_singleton_iff] at hxj; subst hxj
          exact (Finset.mem_sdiff.mp (hB6R hxi)).2 (hs_mem _)
        · by_cases hj4e : j.val = 4
          · rw [hB_4 j hj4 hj4e, Finset.mem_coe] at hxj
            exact (Finset.mem_sdiff.mp hxi).2 hxj
          · exact hij (Fin.ext (by omega))
  · intro i
    by_cases hi4 : i.val < 4
    · rw [hB_lt i hi4]; exact connected_singleton G (s _)
    · by_cases hi4e : i.val = 4
      · rw [hB_4 i hi4 hi4e]; exact hB5_conn
      · rw [hB_5 i hi4 hi4e]; exact hB6_conn
  · intro i j hij
    by_cases hi4 : i.val < 4
    · rw [hB_lt i hi4]
      by_cases hj4 : j.val < 4
      · rw [hB_lt j hj4]
        have hne : (⟨i.val, hi4⟩ : Fin 4) ≠ ⟨j.val, hj4⟩ := fun h =>
          hij (Fin.ext (Fin.mk.inj h))
        exact ⟨s ⟨i.val, hi4⟩, Set.mem_singleton _, s ⟨j.val, hj4⟩, Set.mem_singleton _,
          adj_of_not_compl_adj G (hs_inj.ne hne)
            (hSind _ (hs_mem _) _ (hs_mem _) (hs_inj.ne hne))⟩
      · by_cases hj4e : j.val = 4
        · rw [hB_4 j hj4 hj4e]
          obtain ⟨b, hb, hadj⟩ := hs_touch (s ⟨i.val, hi4⟩) (hs_mem _) B5 hB5R hB5_3 (hbadP_eq1 P hP_in)
          exact ⟨s ⟨i.val, hi4⟩, Set.mem_singleton _, b, hb, hadj⟩
        · rw [hB_5 j hj4 hj4e]
          obtain ⟨b, hb, hadj⟩ := hs_touch (s ⟨i.val, hi4⟩) (hs_mem _) B6 hB6R hB6_3 (hbadP_eq2 P hP_in)
          exact ⟨s ⟨i.val, hi4⟩, Set.mem_singleton _, b, hb, hadj⟩
    · by_cases hi4e : i.val = 4
      · rw [hB_4 i hi4 hi4e]
        by_cases hj4 : j.val < 4
        · rw [hB_lt j hj4]
          obtain ⟨b, hb, hadj⟩ := hs_touch (s ⟨j.val, hj4⟩) (hs_mem _) B5 hB5R hB5_3 (hbadP_eq1 P hP_in)
          exact ⟨b, hb, s ⟨j.val, hj4⟩, Set.mem_singleton _, hadj.symm⟩
        · by_cases hj4e : j.val = 4
          · exact absurd (Fin.ext (by omega)) hij
          · rw [hB_5 j hj4 hj4e]
            obtain ⟨x, hx, y, hy, hadj⟩ := hB5B6_touch
            exact ⟨x, hx, y, hy, hadj⟩
      · rw [hB_5 i hi4 hi4e]
        by_cases hj4 : j.val < 4
        · rw [hB_lt j hj4]
          obtain ⟨b, hb, hadj⟩ := hs_touch (s ⟨j.val, hj4⟩) (hs_mem _) B6 hB6R hB6_3 (hbadP_eq2 P hP_in)
          exact ⟨b, hb, s ⟨j.val, hj4⟩, Set.mem_singleton _, hadj.symm⟩
        · by_cases hj4e : j.val = 4
          · rw [hB_4 j hj4 hj4e]
            obtain ⟨x, hx, y, hy, hadj⟩ := hB5B6_touch
            exact ⟨y, hy, x, hx, hadj.symm⟩
          · exact absurd (Fin.ext (by omega)) hij

/-- Every 6-connected graph on 10 vertices has a `K_6` minor. -/
theorem card_ten_hasK6Minor (G : SimpleGraph V)
    (hcard : Fintype.card V = 10) (h6 : IsKVertexConnected G 6) : SixModel G := by
  classical
  have hdeg : ∀ v : V, 6 ≤ G.degree v := fun v => isKVertexConnected_le_degree G h6 v
  have hHdeg : ∀ v : V, (Gᶜ.neighborFinset v).card ≤ 3 :=
    compl_neighborFinset_card_le G hcard hdeg
  by_cases hK4 : ∃ Q : Finset V, Q.card = 4 ∧ IsCliqueFinset Gᶜ Q
  · obtain ⟨Q, hQ4, hQclq⟩ := hK4
    exact k4_hasK6Minor G hcard hHdeg Q hQ4 hQclq
  · push Not at hK4
    obtain ⟨S0, hS04, hS0ind⟩ := indep4_of_no_k4 Gᶜ hcard hHdeg hK4
    -- Extend S0 to a maximum-cardinality independent set S of Gᶜ.
    let F : Finset (Finset V) := Finset.univ.filter (fun T => IsIndepFinset Gᶜ T)
    have hFne : F.Nonempty := ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0ind⟩⟩
    obtain ⟨S, hSF, hSmax_card⟩ := Finset.exists_max_image F Finset.card hFne
    have hSind : IsIndepFinset Gᶜ S := (Finset.mem_filter.mp hSF).2
    have hSge4 : 4 ≤ S.card :=
      hS04 ▸ hSmax_card S0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0ind⟩)
    have hSmax : ∀ v, v ∉ S → ∃ s ∈ S, Gᶜ.Adj v s := by
      intro v hv
      by_contra hno
      push Not at hno
      have hind' : IsIndepFinset Gᶜ (insert v S) := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxS <;>
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact absurd rfl hxy
        · exact hno y hyS
        · exact fun h => hno x hxS h.symm
        · exact hSind x hxS y hyS hxy
      have hle := hSmax_card (insert v S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind'⟩)
      rw [Finset.card_insert_of_notMem hv] at hle
      omega
    by_cases h6S : 6 ≤ S.card
    · exact indep6_hasK6Minor G S h6S hSind
    · by_cases h5S : S.card = 5
      · exact max_indep5_hasK6Minor G hcard hHdeg S h5S hSind hSmax
      · exact max_indep4_hasK6Minor G hcard hHdeg S (by omega) hSind hSmax

end Helpers

/-- A complete graph needs an edge between every pair of distinct branch sets. -/
theorem minor_of_ten {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 10) (hc : IsKVertexConnected G 6) :
    IsMinor (⊤ : SimpleGraph (Fin 6)) G := by
  classical
  obtain ⟨B, hne, hdis, hconn, hlink⟩ := card_ten_hasK6Minor G hn hc
  exact ⟨B, hne, hdis, hconn, fun i j hij => hlink i j hij.ne⟩

end OMA.ApexTen

theorem OMA.solution : OMA.R_wp_apex_graph_R1_H3_R1.H1 := by
  intro V _ G hn _ hc hexcl
  exact (hexcl (OMA.ApexTen.minor_of_ten G hn hc)).elim
