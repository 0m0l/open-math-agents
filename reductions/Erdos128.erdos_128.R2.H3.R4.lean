import OMAReductions.R_Erdos128_erdos_128_R2
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Large independent sets must expand in low-minimum-degree sparse-half counterexamples

Any independent set of at least one fifth of the vertices, with open neighborhood at most
two fifths, forces a sparse half. This estimate uses all sizes and arbitrary degrees.
It is sharp on balanced pentagon blow-ups. Thus the low-minimum-degree core splits
between independence ratio below one fifth and expansion of every large independent
set. Neither remaining case, nor the unrestricted conjecture, is claimed.

The fractional-to-integral rounding lemma is adapted from the previously merged finite
reduction Erdos128.erdos_128.R1.H2.R2.H2.R2. The large-independence input is the
merged reduction R2 by @iskamag (Razborov's large-independence case).
-/

-- Reused finite rational rounding argument from the merged Left to Solve reduction:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R1.H2.R2.H2.R2.lean
-- The rounding proof is existing project work, not new mathematics in this submission.

namespace Sparse128.Rounding
open Finset SimpleGraph

lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

private lemma induce_empty_edgeSet_ncard {V : Type} (G : SimpleGraph V) :
    (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
  have : (G.induce (∅ : Set V)).edgeSet = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    induction e using Sym2.ind with
    | _ u v => exact u.2.elim
  rw [this, Set.ncard_empty]

lemma ncard_neighborSet_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = #((Finset.univ : Finset V).filter (G.Adj v)) := by
  have : G.neighborSet v = (((Finset.univ : Finset V).filter (G.Adj v)) : Set V) := by
    ext u; simp [SimpleGraph.mem_neighborSet]
  rw [this, Set.ncard_coe_finset]

lemma two_mul_edgeSet_ncard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = ∑ v : V, (G.neighborSet v).ncard := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
  apply Finset.sum_congr rfl
  intro v _
  rw [ncard_neighborSet_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

/-- Exact finite-`n` zero-loss rational fractional sparse-half rounding theorem. -/
theorem fractional_sparse_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ v : V, x v)
    (hedge : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
      (Fintype.card V : ℚ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by simp; omega, ?_⟩
    rw [induce_empty_edgeSet_ncard]; simp
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨(S : Set V), by rw [Set.ncard_coe_finset, hSk]; omega, ?_⟩
    have h2 := two_mul_induce_edgeSet_ncard G S
    have h25q : 25 * ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤ (n : ℚ) ^ 2 := by
      linarith [hSQ, hy_edge, hedge]
    have h25n : 25 * (∑ u ∈ S, #(S.filter (G.Adj u))) ≤ n ^ 2 := by exact_mod_cast h25q
    omega

/-- Convenience form of `fractional_sparse_half` with mass `∑ x v ≥ n / 2`. -/
theorem fractional_sparse_half_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : (Fintype.card V : ℚ) / 2 ≤ ∑ v : V, x v)
    (hedge : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
      (Fintype.card V : ℚ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  apply fractional_sparse_half G x hbox _ hedge
  have h2k : 2 * (Fintype.card V / 2) ≤ Fintype.card V := Nat.mul_div_le _ 2
  have h2kq : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) := by
    exact_mod_cast h2k
  linarith

end Sparse128.Rounding

namespace SparseExpansion
open Finset
variable {V : Type}

lemma constant_energy (E : V → V → ℚ) (B : Finset V) (r : ℚ) :
    (∑ u₀ ∈ B, ∑ v₀ ∈ B, E u₀ v₀ * (fun _ => r) u₀ * (fun _ => r) v₀) = r^2 * (∑ k₀ ∈ B, ∑ k₁ ∈ B, E k₀ k₁) := by
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

lemma delete_energy (E : V → V → ℚ) (B : Finset V)
    (hs : ∀ i j, E i j = E j i) (ht : ∀ i j k, E i j * E i k * E j k = 0)
    (s : ℚ) (x : V) :
    (∑ u₀ ∈ B, ∑ v₀ ∈ B, E u₀ v₀ * (fun y => 1-s*E x y) u₀ * (fun y => 1-s*E x y) v₀) =
      (∑ k₀ ∈ B, ∑ k₁ ∈ B, E k₀ k₁) - 2*s*(∑ y ∈ B, E x y*(∑ k₃ ∈ B, E y k₃)) := by
  let row : V → V → ℚ := fun i j => E x i * E i j
  have hr : ∑ i ∈ B, ∑ j ∈ B, row i j = ∑ i ∈ B, E x i * (∑ k₃ ∈ B, E i k₃) := by
    simp [row, mul_sum]
  have hc : ∑ i ∈ B, ∑ j ∈ B, row j i = ∑ i ∈ B, E x i * (∑ k₃ ∈ B, E i k₃) := by
    rw [sum_comm]
    exact hr
  have he : ∀ i j, E i j * (1-s*E x i) * (1-s*E x j) =
      E i j - s * row i j - s * row j i := by
    intro i j
    have h := ht x i j
    unfold row
    rw [← hs i j]
    linear_combination s^2*h
  simp_rw [he, sum_sub_distrib, ← mul_sum]
  rw [hr,hc]
  change (∑ k₀ ∈ B, ∑ k₁ ∈ B, E k₀ k₁) - s * _ - s * _ = _
  ring

lemma sum_deletions (E : V → V → ℚ) (B : Finset V)
    (hs : ∀ i j, E i j = E j i) (ht : ∀ i j k, E i j * E i k * E j k = 0)
    (s : ℚ) :
    (∑ x ∈ B, (∑ u₀ ∈ B, ∑ v₀ ∈ B, E u₀ v₀ * (fun y => 1-s*E x y) u₀ * (fun y => 1-s*E x y) v₀)) =
      (B.card:ℚ)*(∑ k₀ ∈ B, ∑ k₁ ∈ B, E k₀ k₁) - 2*s*(∑ y ∈ B, (∑ k₃ ∈ B, E y k₃) ^ 2) := by
  simp_rw [delete_energy E B hs ht, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  congr 2
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul]
  have he : (∑ j ∈ B, E j i) = (∑ k₃ ∈ B, E i k₃) := by
    exact sum_congr rfl (fun j _ => hs _ _)
  rw [he]
  ring

lemma choose_lower {B : Finset V} (Bne : B.Nonempty) (f : V → ℚ) (q : ℚ)
    (h : (∑ i ∈ B, f i) ≤ (B.card:ℚ)*q) : ∃ i ∈ B, f i ≤ q := by
  by_contra! hno
  have hlt : (∑ _i ∈ B, q) < ∑ i ∈ B, f i :=
    sum_lt_sum_of_nonempty Bne hno
  simp only [sum_const,nsmul_eq_mul] at hlt
  linarith

lemma uniform_bound {b D t n : ℚ} (hb : 0 < b) (hD : 0 ≤ D)
    (ht : 0 ≤ t) (_hn : 0 ≤ n) (hDb : 5*D ≤ 2*b) (htn : 10*t ≤ 3*n)
    {T : ℚ} (hT : T ≤ b*D) :
    25 * ((t/b)^2*T) ≤ n^2 := by
  have hdiv : D/b ≤ 2/5 := (div_le_iff₀ hb).2 (by linarith)
  have ht2 : t^2 ≤ (3*n/10)^2 := by
    exact pow_le_pow_left₀ ht (by linarith) 2
  calc 25 * ((t/b)^2*T) ≤ 25*(t/b)^2*(b*D) := by
         rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hT (by positivity)
       _ = 25*t^2*(D/b) := by field_simp
       _ ≤ 25*(3*n/10)^2*(2/5) := by gcongr
       _ ≤ n^2 := by nlinarith [sq_nonneg n]

lemma mean_bound {b D p n t S T : ℚ} (hb : 0 < b) (hD : 0 < D) (hp : 0 < p)
    (_hn : 0 < n) (_ht : 0 ≤ t) (hcs : S^2 ≤ b*T)
    (htn : 10*t ≤ 3*n) (hbn : b = p+t) (hpn : n ≤ 10*p) (hpu : p ≤ D)
    (hDu : 5*D ≤ n) :
    25*(b*S-2*(p/D)*T) ≤ b*n^2 := by
  let s := p/D
  have hs : 0 < s := div_pos hp hD
  have hSD : s*D = p := div_mul_cancel₀ _ (ne_of_gt hD)
  have hbound : 5*b^2 ≤ 8*p*n := by
    have hu : b^2 ≤ (p+3*n/10)^2 :=
      pow_le_pow_left₀ (le_of_lt hb) (by linarith) 2
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p-n/10 by linarith)
      (show p-9*n/10 ≤ 0 by linarith)]
  have he : 25*b^2 ≤ 8*s*n^2 := by
    apply (mul_le_mul_iff_right₀ hD).mp
    calc D*(25*b^2) = 5*D*(5*b^2) := by ring
         _ ≤ n*(8*p*n) := by gcongr
         _ = D*(8*s*n^2) := by rw [← hSD]; ring
  have hsc : 8*s*b*(b*S-2*s*T) ≤ b^4 := by
    nlinarith only [sq_nonneg (4*s*S-b^2),
      mul_nonneg (sq_nonneg (4*s)) (sub_nonneg.mpr hcs)]
  change 25*(b*S-2*s*T) ≤ b*n^2
  apply (mul_le_mul_iff_left₀ (show 0 < 8*s*b by positivity)).mp
  calc 25*(b*S-2*s*T)*(8*s*b) = 25*(8*s*b*(b*S-2*s*T)) := by ring
       _ ≤ 25*b^4 := by linarith only [hsc]
       _ = (25*b^2)*b^2 := by ring
       _ ≤ (8*s*n^2)*b^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
       _ = b*n^2*(8*s*b) := by ring

/-- If an independent block of cardinality h avoids the entire exterior B, then the
small degree forced in B gives a useful fractional choice, by averaging or deletion. -/
theorem exterior_profile (E : V → V → ℚ) (B : Finset V)
    (hs : ∀ i j, E i j = E j i) (htf : ∀ i j k, E i j * E i k * E j k = 0)
    (he : ∀ i j, 0 ≤ E i j ∧ E i j ≤ 1) (h a n : ℚ)
    (hn : 0 < n) (hi : n ≤ 5*h) (hu : 5*h < 2*n) (ha : 5*a ≤ 2*n)
    (hpart : h+a+B.card=n) (hdeg : ∀ x ∈ B, (∑ k₃ ∈ B, E x k₃) ≤ 2*n/5-h) :
    ∃ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧ n/2 ≤ h+∑ x ∈ B, f x ∧
      25*(∑ u₀ ∈ B, ∑ v₀ ∈ B, E u₀ v₀ * f u₀ * f v₀) ≤ n^2 := by
  let b : ℚ := B.card
  let t := n/2-h
  let p := n/2-a
  let D := 2*n/5-h
  have ht : 0 < t := by dsimp [t]; linarith
  have hp : 0 < p := by dsimp [p]; linarith
  have hD : 0 < D := by dsimp [D]; linarith
  have hbn : b = p+t := by dsimp [b,p,t]; linarith
  have hb : 0 < b := by linarith
  have htn : 10*t ≤ 3*n := by dsimp [t]; linarith
  have hpn : n ≤ 10*p := by dsimp [p]; linarith
  have hDu : 5*D ≤ n := by dsimp [D]; linarith
  have htD : t = D+n/10 := by dsimp [D,t]; ring
  have hde : ∀ x ∈ B, (∑ k₃ ∈ B, E x k₃) ≤ D := hdeg
  by_cases hcase : D ≤ p
  · have hT : (∑ k₀ ∈ B, ∑ k₁ ∈ B, E k₀ k₁) ≤ b*D := by
      calc _ ≤ ∑ _x ∈ B,D := sum_le_sum hde
           _ = _ := by simp [b]
    refine ⟨fun _ => t/b, fun _ => ⟨le_of_lt (div_pos ht hb),
      (div_le_one hb).2 (by linarith)⟩, ?_, ?_⟩
    · simp only [sum_const,nsmul_eq_mul]
      change _ ≤ h+b*(t/b)
      rw [mul_comm b (t/b),div_mul_cancel₀ _ (ne_of_gt hb)]
      dsimp [t]; linarith
    · rw [constant_energy]
      exact uniform_bound hb hD.le ht.le hn.le (by linarith) htn hT
  · let s := p/D
    have hs0 : 0 < s := div_pos hp hD
    have hs1 : s ≤ 1 := (div_le_one hD).2 (by linarith)
    have hsd : s*D = p := div_mul_cancel₀ _ (ne_of_gt hD)
    have hcs : ((∑ k₀ ∈ B, ∑ k₁ ∈ B, E k₀ k₁))^2 ≤ b * ∑ y ∈ B, ((∑ k₃ ∈ B, E y k₃))^2 :=
      sq_sum_le_card_mul_sum_sq (s:=B) (f:=(fun k₂ => ∑ k₃ ∈ B, E k₂ k₃))
    have hsum : (∑ x ∈ B, 25*(∑ u₀ ∈ B, ∑ v₀ ∈ B, E u₀ v₀ * (fun y => 1-s*E x y) u₀ * (fun y => 1-s*E x y) v₀)) ≤ b*n^2 := by
      rw [← mul_sum, sum_deletions E B hs htf]
      exact mean_bound hb hD hp hn ht.le hcs htn hbn hpn (le_of_not_ge hcase) hDu
    have hB : B.Nonempty := by
      apply Finset.card_pos.mp
      exact_mod_cast (show (0:ℚ) < (B.card:ℚ) from hb)
    obtain ⟨x,hx,hxE⟩ := choose_lower hB _ (n^2) hsum
    refine ⟨fun y => 1-s*E x y, ?_, ?_, hxE⟩
    · intro v
      have hh := he x v
      constructor
      · exact sub_nonneg.mpr (mul_le_one₀ hs1 hh.1 hh.2)
      · linarith only [mul_nonneg hs0.le hh.1]
    · simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
      change _ ≤ h+(b-s*(∑ k₃ ∈ B, E x k₃))
      have := mul_le_mul_of_nonneg_left (hde x hx) hs0.le
      rw [hsd] at this
      dsimp [t] at hbn
      linarith
end SparseExpansion

namespace SparseExpansion
open Finset SimpleGraph

/-- Every independent block weighing at least one fifth which only sees at most two fifths
of the vertices forces an actual sparse half. The large-independence case is separate. -/
theorem sparse_of_small_neighborhood {V : Type} [Fintype V] (G : SimpleGraph V)
    (htri : ∀ x y z, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (hα : ∀ J : Set V, G.IsIndepSet J → 5*J.ncard < 2*Fintype.card V)
    (I : Finset V) (hind : G.IsIndepSet (I : Set V)) (hi : Fintype.card V ≤ 5*I.card)
    (ha : 5*({v | ∃ u ∈ I, G.Adj u v} : Set V).ncard ≤ 2*Fintype.card V) :
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
        50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2 := by
  classical
  let A : Finset V := univ.filter (fun v => ∃ u ∈ I, G.Adj u v)
  have memA {v : V} : v ∈ A ↔ ∃ u ∈ I, G.Adj u v := by simp [A]
  have hAcard : A.card = ({v | ∃ u ∈ I, G.Adj u v} : Set V).ncard := by
    have hh : (A : Set V) = {v | ∃ u ∈ I, G.Adj u v} := Set.ext fun _ => memA
    rw [← hh,Set.ncard_coe_finset]
  rw [← hAcard] at ha
  let B : Finset V := univ \ (I ∪ A)
  let n := Fintype.card V
  have hII : ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v := fun u hu v hv hadj =>
    hind hu hv (G.ne_of_adj hadj) hadj
  have hiu : 5*I.card < 2*n := by
    simpa [n] using hα (I : Set V) hind
  have hIA : Disjoint I A := by
    rw [Finset.disjoint_left]
    intro x hx hxa
    obtain ⟨u,hu,huv⟩ := memA.mp hxa
    exact hII u hu x hx huv
  have notI {x : V} (hx : x ∈ B) : x ∉ I := by
    exact fun h => (mem_sdiff.mp hx).2 (mem_union_left A h)
  have notA {x : V} (hx : x ∈ B) : x ∉ A := by
    exact fun h => (mem_sdiff.mp hx).2 (mem_union_right I h)
  have hIB : ∀ u ∈ I, ∀ v ∈ B, ¬G.Adj u v :=
    fun u hu v hv hadj => notA hv (memA.mpr ⟨u,hu,hadj⟩)
  have hpart : I.card+A.card+B.card = n := by
    have hh := card_sdiff_add_card_eq_card (subset_univ (I∪A))
    rw [card_union_of_disjoint hIA] at hh
    simpa [B,n,add_comm,add_left_comm,add_assoc] using hh
  let E : V → V → ℚ := fun u v => if G.Adj u v then 1 else 0
  have hsym : ∀ i j, E i j = E j i := fun i j => by simp only [E,G.adj_comm i j]
  have htf : ∀ i j k, E i j * E i k * E j k = 0 := by
    intro i j k
    by_cases h1 : G.Adj i j <;> by_cases h2 : G.Adj i k
    · simp [E,h1,h2,htri i j k h1 h2]
    all_goals simp [E,h1,h2]
  have hbox : ∀ i j, 0 ≤ E i j ∧ E i j ≤ 1 := by
    intro i j; by_cases h : G.Adj i j <;> simp [E,h]
  have hdeg : ∀ x ∈ B, (∑ k₃ ∈ B, E x k₃) ≤ 2*(n:ℚ)/5-(I.card:ℚ) := by
    intro x _
    let C := B.filter (G.Adj x)
    have hC (z : V) (hz : z ∈ C) : z ∈ B ∧ G.Adj x z := mem_filter.mp hz
    have hIC : Disjoint I C := by
      exact Finset.disjoint_left.mpr fun z hz hc => notI (hC z hc).1 hz
    have hJ : G.IsIndepSet ((I ∪ C : Finset V) : Set V) := by
      intro u hu v hv _ huv
      rcases mem_union.mp hu with hui|huc <;> rcases mem_union.mp hv with hvi|hvc
      · exact hII u hui v hvi huv
      · exact hIB u hui v (hC v hvc).1 huv
      · exact hIB v hvi u (hC u huc).1 huv.symm
      · exact htri x u v (hC u huc).2 (hC v hvc).2 huv
    have hbound := hα ((I ∪ C : Finset V) : Set V) hJ
    rw [Set.ncard_coe_finset,card_union_of_disjoint hIC] at hbound
    have hq : (5:ℚ)*((I.card:ℚ)+(C.card:ℚ)) < 2*(n:ℚ) := by exact_mod_cast hbound
    have hd : (∑ k₃ ∈ B, E x k₃) = (C.card:ℚ) := by
      simp only [E]
      rw [← sum_filter]
      simp [C]
    rw [hd]; linarith
  obtain ⟨f,hf,hm,hcost⟩ := exterior_profile E B hsym htf hbox (I.card:ℚ) (A.card:ℚ)
    (n:ℚ) (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast hi)
    (by exact_mod_cast hiu) (by exact_mod_cast ha) (by exact_mod_cast hpart) hdeg
  let g : V → ℚ := fun x => (if x ∈ I then 1 else 0)+(if x ∈ B then f x else 0)
  apply Sparse128.Rounding.fractional_sparse_half_half G g
  · intro x
    by_cases hb : x ∈ B
    · simpa [g,hb,notI hb] using hf x
    · by_cases hi' : x ∈ I <;> simp [g,hb,hi']
  · have heq : ∑ x, g x = (I.card:ℚ)+∑ x ∈ B, f x := by
      simp only [g,sum_add_distrib,Fintype.sum_ite_mem,sum_const,nsmul_eq_mul,mul_one]
    rw [heq]; exact hm
  · have heq : ∀ u v, (if G.Adj u v then g u*g v else 0) =
        if u ∈ B then (if v ∈ B then E u v*f u*f v else 0) else 0 := by
      intro u v
      by_cases huv : G.Adj u v
      · by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
        · simp [g,E,huv,hu,hv,notI hu,notI hv]
        · have hv' : v ∉ I := fun h => hIB v h u hu huv.symm
          simp [g,huv,hu,hv,hv']
        · have hu' : u ∉ I := fun h => hIB u h v hv huv
          simp [g,huv,hu,hv,hu']
        · by_cases hu' : u ∈ I
          · have hv' : v ∉ I := fun h => hII u hu' v h huv
            simp [g,huv,hu,hv,hv']
          · simp [g,huv,hu,hv,hu']
      · simp [E,huv]
    simp only [heq,sum_ite_irrel,Finset.sum_const_zero,Fintype.sum_ite_mem]
    exact hcost

/-- A sharp independent-block criterion for arbitrary finite triangle-free graphs. -/
theorem sparse_of_large_block {V : Type} [Fintype V] (G : SimpleGraph V)
    (htf : G.CliqueFree 3) (I : Set V) (hi : G.IsIndepSet I)
    (hbig : Fintype.card V ≤ 5*I.ncard)
    (hsmall : 5*({v | ∃ u ∈ I, G.Adj u v} : Set V).ncard ≤ 2*Fintype.card V) :
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
        50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2 := by
  classical
  by_contra hno
  have bad : ∀ S : Set V, 2*S.ncard+1 ≥ Fintype.card V →
      50*(G.induce S).edgeSet.ncard > Fintype.card V^2 := fun S hs =>
    lt_of_not_ge (fun he => hno ⟨S,hs,he⟩)
  have hc : I.ncard = I.toFinset.card := Set.ncard_eq_toFinset_card' I
  have hsmall' : 5*({v | ∃ u ∈ I.toFinset, G.Adj u v} : Set V).ncard ≤
      2*Fintype.card V := by simpa only [Set.mem_toFinset] using hsmall
  apply hno
  exact sparse_of_small_neighborhood G
    (fun x y z hxy hxz hyz =>
      OMA.R_Erdos128_erdos_128_R2.not_adj_of_cliqueFree_three htf hxy hyz hxz)
    (OMA.R_Erdos128_erdos_128_R2.five_mul_indep_lt_two_mul_card G htf bad)
    I.toFinset (by simpa only [Set.coe_toFinset] using hi)
    (hc ▸ hbig) hsmall'

/-- In particular, a twin class of size at least n/5 suffices without a neighborhood-size
assumption: the common open neighborhood of a nonempty twin class is independent. -/
theorem sparse_of_large_twins {V : Type} [Fintype V] (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (I : Set V) (hi : G.IsIndepSet I) (hbig : Fintype.card V ≤ 5*I.ncard)
    (u : V) (htwin : ∀ v ∈ I, G.neighborSet v = G.neighborSet u) :
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
        50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2 := by
  classical
  by_contra hno
  have bad : ∀ S : Set V, 2*S.ncard+1 ≥ Fintype.card V →
      50*(G.induce S).edgeSet.ncard > Fintype.card V^2 := fun S hs =>
    lt_of_not_ge (fun he => hno ⟨S,hs,he⟩)
  have hh : G.IsIndepSet (G.neighborSet u) := by
    intro x hx y hy _ hxy
    exact OMA.R_Erdos128_erdos_128_R2.not_adj_of_cliqueFree_three htf hx hxy hy
  have hα := OMA.R_Erdos128_erdos_128_R2.five_mul_indep_lt_two_mul_card G htf bad _ hh
  have sub : {v | ∃ w ∈ I, G.Adj w v} ⊆ G.neighborSet u := by
    rintro v ⟨w,hw,hadj⟩
    rw [← htwin w hw]
    exact hadj
  have hle := Set.ncard_le_ncard sub
  exact hno (sparse_of_large_block G htf I hi hbig (by omega))

end SparseExpansion

namespace OMA.R_Erdos128_erdos_128_R2_H3_R4
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    12 ≤ Fintype.card V →
    73 * Fintype.card V ^ 2 < 800 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < Fintype.card V) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    12 ≤ Fintype.card V →
    73 * Fintype.card V ^ 2 < 800 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∃ I : Set V, G.IsIndepSet I ∧ Fintype.card V ≤ 5*I.ncard) →
    (∀ I : Set V, G.IsIndepSet I → Fintype.card V ≤ 5*I.ncard →
      2*Fintype.card V < 5*({v | ∃ u ∈ I, G.Adj u v} : Set V).ncard) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2.H3 := by
  classical
  intro small expand V _ G hn hd hu halpha hc4 hc5 h2k2 hmin hhalf htri
  by_cases h : ∀ I : Set V, G.IsIndepSet I → 5*I.ncard < Fintype.card V
  · exact small V G hn hd hu halpha hc4 hc5 h2k2 hmin h hhalf htri
  push Not at h
  apply expand V G hn hd hu halpha hc4 hc5 h2k2 hmin h _ hhalf htri
  intro I hi hbig
  by_contra! hsmall
  obtain ⟨S,hm,he⟩ := SparseExpansion.sparse_of_large_block G htri I hi hbig hsmall
  exact (not_lt_of_ge he) (hhalf S hm)

end OMA.R_Erdos128_erdos_128_R2_H3_R4
