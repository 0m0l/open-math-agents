import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R1
import Mathlib
/-
# Five-colour sparse halves without an equitability hypothesis
Reduction Erdos128.erdos_128.R1.H2.R1.H1.R1.H2.R2 of Erdos128.erdos_128.R1.H2.R1.H1.R1.H2. Credit: @damred.
Every finite properly five-colourable graph has a set of exactly floor(n/2) vertices spanning at most one fifth of its original edges. No triangle, equitable-class, density, parity, or symmetry assumption is needed for this auxiliary theorem. The lemma five_colour_sparse_half is the complete proof. Pairwise colour inclusion is certified by an explicit central sum of squares and five fixed, unsubdivided heavy-pair simplices with positive integer interpolation coefficients. All finite checks run inside the Lean kernel. The reciprocal polynomial constraints involve only five real dimensions, and all constructions used here are rational.
Hence in the parent any properly five-colourable counterexample satisfies n^2 < 10e. Arbitrary improper cyclic-role assignments independently give the universal discrepancy obstruction described in H1/H2. The two genuine residuals are non-five-colourable graphs and five-colourable graphs above the new cutoff, in both cases subject to those obstructions. This is not a solution of all of Erdos 128 or a prize claim.
Credit: @rickmanelius for the merged independence-number parent; @bigdegenenergy for the rational rounding and edge-counting bridge from merged #260573; @damred for the five-colour sharp bound, finite certificates, five-role discrepancy and their formalization.
-/
namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2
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


private lemma color_class_sum_weight {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : V → Fin k) (w : Fin k → ℚ) :
    (∑ v : V, w (c v)) =
      ∑ i : Fin k, w i * (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := (Finset.univ : Finset (Fin k)))
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro i _
  have : ∑ v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w (c v) =
      ∑ _v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w i :=
    Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2])
  rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Rotation of a repaired half-profile. No colouring, regularity, parity or triangle assumption
is needed here: edges within a role are charged 9, cyclic neighbours 6 and the other pairs 2. -/
theorem rotation {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
 (c:V→Fin 5)(t:ℚ)(m:ℕ)(ht:0≤t ∧ t≤1)
 (floor:∀ j:Fin 5,m≤(univ.filter (fun v=>c v=j)).card)
 (mass:(Fintype.card V:ℚ)≤2*t*(Fintype.card V:ℚ)+5*(1-t)*(m:ℚ))
 (budget:25*(∑u:V,∑v:V,if G.Adj u v then
      (1-t)^2*(if c u=c v then 9 else if c u+1=c v ∨ c v+1=c u then 6 else 2)+20*t else 0)
     ≤20*(Fintype.card V:ℚ)^2):
 ∃ S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤Fintype.card V^2:=by
 classical
 let z (k i:Fin 5):ℚ:=if (i.val+5-k.val)%5<2 then 1 else if (i.val+5-k.val)%5=2 then 1/2 else 0
 let y (k:Fin 5)(v:V) :ℚ:=t+(1-t)*z k (c v)
 let Q (k:Fin 5) :ℚ:=∑u:V,∑v:V,if G.Adj u v then y k u*y k v else 0
 have box (k i:Fin 5):0≤z k i ∧ z k i≤1:=by dsimp[z];split_ifs <;> norm_num
 have row :∀k:Fin 5,∑i:Fin 5,z k i=5/2:=by
   intro k;fin_cases k <;> norm_num [z,Fin.sum_univ_five,Fin.reduceFinMk,Fin.add_def]
 have col :∀i:Fin 5,∑k:Fin 5,z k i=5/2:=by
   intro i;fin_cases i <;> norm_num [z,Fin.sum_univ_five,Fin.reduceFinMk,Fin.add_def]
 have pc :∀i j:Fin 5,4*(∑k:Fin 5,z k i*z k j)=
    (if i=j then 9 else if i+1=j ∨ j+1=i then 6 else 2:ℚ):=by
   intro i j;fin_cases i <;> fin_cases j <;> norm_num [z,Fin.sum_univ_five,Fin.reduceFinMk,Fin.add_def]
 have cardinal (k:Fin 5):5/2*(m:ℚ)≤∑v:V,z k (c v):=by
   rw[color_class_sum_weight c (z k),←row k,sum_mul]
   apply sum_le_sum;intro i _
   exact mul_le_mul_of_nonneg_left (by exact_mod_cast floor i) (box k i).1
 have hit (k:Fin 5):(Fintype.card V:ℚ)/2≤∑v:V,y k v:=by
   simp only[y,sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
   nlinarith only[mass,mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (cardinal k))]
 have fc (i j:Fin 5):
    4*(∑ k:Fin 5,(t+(1-t)*z k i)*(t+(1-t)*z k j))=
        (1-t)^2*(if i=j then 9 else if i+1=j ∨ j+1=i then 6 else 2)+20*t:=by
   have e (k:Fin 5):(t+(1-t)*z k i)*(t+(1-t)*z k j)=
       t^2+t*(1-t)*z k i+t*(1-t)*z k j+(1-t)^2*(z k i*z k j):=by ring
   simp_rw[e];simp only[sum_add_distrib,←mul_sum,col,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
   rw[←pc i j];ring
 have total : 4*(∑k:Fin 5,Q k) =
   ∑u:V,∑v:V,if G.Adj u v then
     (1-t)^2*(if c u=c v then 9 else if c u+1=c v ∨ c v+1=c u then 6 else 2)+20*t else 0:=by
   unfold Q;rw[sum_comm,mul_sum];apply sum_congr rfl;intro u _
   rw[sum_comm,mul_sum];apply sum_congr rfl;intro v _
   by_cases e:G.Adj u v
   · simpa only[e,if_true,y] using fc (c u) (c v)
   · simp[e]
 have someK :∃k:Fin 5,25*Q k≤(Fintype.card V:ℚ)^2:=by
   by_contra! h
   have big: (∑_k:Fin 5,(Fintype.card V:ℚ)^2)<∑k:Fin 5,25*Q k:=by
     apply sum_lt_sum_of_nonempty univ_nonempty;intro k _;exact h k
   simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at big
   rw[←total]at budget;norm_num at big;linarith only[budget,big]
 obtain ⟨k,hk⟩:=someK
 apply fractional_sparse_half_half G (y k) _ (hit k) hk
 intro v;dsimp[y];constructor
 · exact add_nonneg ht.1 (mul_nonneg (sub_nonneg.mpr ht.2) (box k (c v)).1)
 · nlinarith only[mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (box k (c v)).2)]

namespace FiveColourArithmetic
open Finset
theorem controls {I:Type} [Fintype I] (x:I→ℚ)(h:I→I→ℚ)(hx:∀i,0≤x i)
  (hb:∀i j,h i j+h j i≤0) : (∑i,∑j,x i*x j*h i j)≤0:=by
  have v: (∑i,∑j,x i*x j*h j i)=∑i,∑j,x i*x j*h i j:=by
    rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  have e: (∑i,∑j,x i*x j*(h i j+h j i)) =
    (∑i,∑j,x i*x j*h i j)+(∑i,∑j,x i*x j*h j i):=by simp_rw[mul_add,sum_add_distrib]
  have z:(∑i,∑j,x i*x j*(h i j+h j i))≤0:=by
    apply sum_nonpos;intro i _;apply sum_nonpos;intro j _;exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hx i) (hx j)) (hb i j)
  rw[e,v]at z;linarith
end FiveColourArithmetic

namespace FloorFifth
open Finset SimpleGraph
theorem round {V:Type}[Fintype V][DecidableEq V]
 (G:SimpleGraph V)[DecidableRel G.Adj](x:V→ℚ)(hbox:∀v,0≤x v ∧ x v≤1)
 (mass:(Fintype.card V:ℚ)/2≤∑v,x v)
 (hedge:5*(∑u:V,∑v:V,if G.Adj u v then x u*x v else 0)≤2*(G.edgeSet.ncard:ℚ)):
 ∃S:Set V,S.ncard=Fintype.card V/2 ∧ 5*(G.induce S).edgeSet.ncard≤G.edgeSet.ncard:=by
  have hn : 2*(Fintype.card V/2)≤Fintype.card V:=Nat.mul_div_le _ 2
  have hnq:(2:ℚ)*((Fintype.card V/2:ℕ):ℚ)≤(Fintype.card V:ℚ):=by exact_mod_cast hn
  have hsum:((Fintype.card V/2:ℕ):ℚ)≤∑v,x v:=by linarith only[hnq,mass]
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[Set.ncard_empty];exact hk0.symm, ?_⟩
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
    refine ⟨(S : Set V), by rw [Set.ncard_coe_finset, hSk], ?_⟩
    have h2 := two_mul_induce_edgeSet_ncard G S
    have hhq : 5*((∑u∈S,#(S.filter (G.Adj u)):ℕ):ℚ)≤2*(G.edgeSet.ncard:ℚ):=by
      linarith only[hSQ,hy_edge,hedge]
    have hhn : 5*(∑u∈S,#(S.filter (G.Adj u)))≤2*G.edgeSet.ncard:=by exact_mod_cast hhq
    omega
end FloorFifth

namespace FifthMixture
open Finset SimpleGraph
theorem sparse {T C V:Type}[Fintype T][Fintype V][DecidableEq V]
 (G:SimpleGraph V)[DecidableRel G.Adj](color:V→C)(proper:∀u v,G.Adj u v→color u≠color v)
 (w:T→ℚ)(x:T→C→ℚ)(nw:∀t,0≤w t)(nonzero:0<∑t,w t)
 (box:∀t c,0≤x t c ∧ x t c≤1)
 (mass:∀t,0<w t→(Fintype.card V:ℚ)/2≤∑v,x t (color v))
 (pairs:∀i j,i≠j→5*(∑t,w t*(x t i*x t j))≤∑t,w t)
 :
 ∃ S:Set V,S.ncard=Fintype.card V/2 ∧ 5*(G.induce S).edgeSet.ncard≤G.edgeSet.ncard:=by
 classical
 let q (t:T):ℚ:=∑u:V,∑v:V,if G.Adj u v then x t (color u)*x t (color v) else 0
 let W:=∑t,w t
 have census : (∑u:V,∑v:V,if G.Adj u v then (1:ℚ) else 0)=2*(G.edgeSet.ncard:ℚ):=by
   have per (u:V):(∑v:V,if G.Adj u v then (1:ℚ) else 0)=(G.degree u:ℚ):=by
     rw[←sum_filter];simp only[sum_const,nsmul_eq_mul,mul_one]
     rw[←SimpleGraph.neighborFinset_eq_filter,SimpleGraph.card_neighborFinset_eq_degree]
   simp_rw[per];rw[←Nat.cast_sum,←G.coe_edgeFinset,Set.ncard_coe_finset]
   exact_mod_cast G.sum_degrees_eq_twice_card_edges
 have swap:(∑t,w t*q t)=
    ∑u:V,∑v:V,∑t,if G.Adj u v then w t*(x t (color u)*x t (color v))else 0:=by
   have a (t:T)(u v:V):w t*(if G.Adj u v then x t (color u)*x t (color v) else 0)=
       (if G.Adj u v then w t*(x t (color u)*x t (color v)) else 0):=by by_cases h:G.Adj u v <;> simp[h]
   simp only[q,mul_sum];simp_rw[a];rw[sum_comm];apply sum_congr rfl;intro u _;rw[sum_comm]
 have low : 5*(∑t,w t*q t)≤W*(2*(G.edgeSet.ncard:ℚ)):=by
   rw[swap,←census,mul_sum,mul_sum];apply sum_le_sum;intro u _
   rw[mul_sum,mul_sum];apply sum_le_sum;intro v _
   by_cases e:G.Adj u v
   · simpa only[e,if_true,mul_one,W] using pairs (color u) (color v) (proper u v e)
   · simp[e]
 have hsum : (∑t,w t*(5*q t))≤∑t,w t*(2*(G.edgeSet.ncard:ℚ)):=by
   rw[←sum_mul]
   have num:(∑t,w t*(5*q t))=5*(∑t,w t*q t):=by
     rw[mul_sum];apply sum_congr rfl;intro t _;ring
   rw[num];exact low
 have alive:∃t,0<w t:=by by_contra! h;simp_rw[show ∀ t,w t=0 from fun t=>le_antisymm (h t) (nw t)]at nonzero;simp at nonzero
 by_contra neg
 obtain ⟨t,ht⟩:=alive
 have fail (i:T)(good:0<w i):2*(G.edgeSet.ncard:ℚ)<5*q i:=by
   apply lt_of_not_ge;intro budget
   exact neg (FloorFifth.round G (fun v=>x i (color v)) (fun v=>box i (color v)) (mass i good) budget)
 have strict : (∑i,w i*(2*(G.edgeSet.ncard:ℚ)))<∑i,w i*(5*q i):=by
   apply sum_lt_sum
   · intro i _;by_cases z:w i=0
     · simp[z]
     · exact mul_le_mul_of_nonneg_left (fail i (lt_of_le_of_ne (nw i) (Ne.symm z))).le (nw i)
   · exact ⟨t,mem_univ _,mul_lt_mul_of_pos_left (fail t ht) ht⟩
 exact (not_lt_of_ge hsum) strict
end FifthMixture

namespace SharpParts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem pol_kernel {C:Type} (A:Finset C)(k:C)(p:C→ℚ)
 (lo:0≤1/2-∑j∈A,p j)(up:1/2-∑j∈A,p j≤p k):p k*((1/2-∑j∈A,p j)/p k)=1/2-∑j∈A,p j:=by
 by_cases z:p k=0
 · have :1/2-∑j∈A,p j=0:=le_antisymm (up.trans z.le) lo
   rw[z,this];simp
 · field_simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem pol_box :
 let pol_profile {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(i:C):ℚ:=
  if i∈A then 1 else if i=k then (1/2-∑j∈A,p j)/p k else 0
 ∀ {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)
  (lo:0≤1/2-∑j∈A,p j)(up:1/2-∑j∈A,p j≤p k)(i:C), 0≤pol_profile A k p i ∧ pol_profile A k p i≤1:=by
 intro pol_profile
 have aux {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)
  (lo:0≤1/2-∑j∈A,p j)(up:1/2-∑j∈A,p j≤p k)(i:C) : 0≤pol_profile A k p i ∧ pol_profile A k p i≤1 := by
  unfold pol_profile;split_ifs
  · norm_num
  · refine ⟨div_nonneg lo (lo.trans up),?_⟩
    by_cases z:p k=0
    · simp[z]
    · exact (div_le_one (lt_of_le_of_ne (lo.trans up) (Ne.symm z))).mpr up
  · norm_num
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem pol_mass :
 let pol_profile {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(i:C):ℚ:=
  if i∈A then 1 else if i=k then (1/2-∑j∈A,p j)/p k else 0
 ∀ {C:Type} [Fintype C] [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(hk:k∉A)
  (lo:0≤1/2-∑j∈A,p j)(up:1/2-∑j∈A,p j≤p k), ∑i,p i*pol_profile A k p i=1/2:=by
 intro pol_profile
 have aux {C:Type} [Fintype C] [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(hk:k∉A)
  (lo:0≤1/2-∑j∈A,p j)(up:1/2-∑j∈A,p j≤p k) : ∑i,p i*pol_profile A k p i=1/2 := by
  have term (i:C):p i*pol_profile A k p i=(if i∈A then p i else 0)+(if i=k then 1/2-∑j∈A,p j else 0):=by
    by_cases a:i∈A
    · have h:i≠k:=fun e=>hk (e▸a)
      simp[pol_profile,a,h]
    · by_cases eq:i=k
      · subst i;simpa[pol_profile,hk] using pol_kernel A k p lo up
      · simp[pol_profile,a,eq]
  simp_rw[term];rw[sum_add_distrib,←sum_filter];simp
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem pol_joint :
 let pol_profile {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(i:C):ℚ:=
  if i∈A then 1 else if i=k then (1/2-∑j∈A,p j)/p k else 0
 ∀ {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(hk:k∉A)
  (lo:0≤1/2-∑j∈A,p j)(up:1/2-∑j∈A,p j≤p k)(i j:C)(ij:i≠j), p k*(pol_profile A k p i*pol_profile A k p j)=
     (if i∈A ∧ j∈A then p k else if (i∈A ∧ j=k)∨(j∈A ∧ i=k) then 1/2-∑l∈A,p l else 0):=by
 intro pol_profile
 have aux {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(hk:k∉A)
  (lo:0≤1/2-∑j∈A,p j)(up:1/2-∑j∈A,p j≤p k)(i j:C)(ij:i≠j) : p k*(pol_profile A k p i*pol_profile A k p j)=
     (if i∈A ∧ j∈A then p k else if (i∈A ∧ j=k)∨(j∈A ∧ i=k) then 1/2-∑l∈A,p l else 0) := by
  have cc:=pol_kernel A k p lo up
  by_cases a:i∈A <;> by_cases b:j∈A <;> by_cases x:i=k <;> by_cases y:j=k <;> simp_all [pol_profile]
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem bilin {I U:Type}[Fintype I][Fintype U](a:I→ℚ) (M N:I→U→ℚ):
 (∑u,(∑i,a i*M i u)*(∑j,a j*N j u))=∑i,∑j,a i*a j*(∑u,M i u*N j u):=by
 have ass (u:U) (i j:I):(a i*M i u)*(a j*N j u)=a i*a j*(M i u*N j u):=by ring
 simp_rw[sum_mul,mul_sum,ass];rw[sum_comm];apply sum_congr rfl;intro i _;rw[sum_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem rem_lin :
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 ∀ {I C:Type}[Fintype I](a:I→ℚ) (ha:∑i,a i=1) (V:I→C→ℚ) (A:Finset C), rem A (fun c=>∑j,a j*V j c)=∑j,a j*rem A (V j):=by
 intro rem
 have aux {I C:Type}[Fintype I](a:I→ℚ) (ha:∑i,a i=1) (V:I→C→ℚ) (A:Finset C) : rem A (fun c=>∑j,a j*V j c)=∑j,a j*rem A (V j) := by
  simp only[rem,mul_sub,sum_sub_distrib];rw[←sum_mul,ha,one_mul];congr 1
  simp only[mul_sum];rw[sum_comm]
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem interp :
 let pol_profile {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(i:C):ℚ:=
  if i∈A then 1 else if i=k then (1/2-∑j∈A,p j)/p k else 0
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→5*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ {I U C:Type}[Fintype I][Fintype U][Fintype C][DecidableEq C]
  (a:I→ℚ) (ha:∀i,0≤a i) (one:∑i,a i=1) (V:I→C→ℚ) (vnon:∀i c,0≤V i c)
  (A:U→Finset C) (k:U→C) (away:∀u,k u∉A u) (R:I→U→ℚ) (rnon:∀i u,0≤R i u)
  (bot:∀u j,0≤rem (A u) (V j)) (top:∀u j,rem (A u) (V j)≤V j (k u))
  (diag:∀i,0<∑u,R i u*V i (k u))
  (bound:∀i j c d,c≠d→
   5*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
   ≤(∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))), Admits (fun c=>∑j,a j*V j c):=by
 intro pol_profile Good Admits rem ec
 have aux {I U C:Type}[Fintype I][Fintype U][Fintype C][DecidableEq C]
  (a:I→ℚ) (ha:∀i,0≤a i) (one:∑i,a i=1) (V:I→C→ℚ) (vnon:∀i c,0≤V i c)
  (A:U→Finset C) (k:U→C) (away:∀u,k u∉A u) (R:I→U→ℚ) (rnon:∀i u,0≤R i u)
  (bot:∀u j,0≤rem (A u) (V j)) (top:∀u j,rem (A u) (V j)≤V j (k u))
  (diag:∀i,0<∑u,R i u*V i (k u))
  (bound:∀i j c d,c≠d→
   5*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
   ≤(∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))) : Admits (fun c=>∑j,a j*V j c) := by
  let p (c:C):ℚ:=∑j,a j*V j c
  let r (u:U):ℚ:=∑j,a j*R j u
  let w (u:U):ℚ:=r u*p (k u)
  let x (u:U):C→ℚ:=pol_profile (A u) (k u) p
  have nonp(c:C):0≤p c:=sum_nonneg fun i _=>mul_nonneg (ha i) (vnon i c)
  have nonr(u:U):0≤r u:=sum_nonneg fun i _=>mul_nonneg (ha i) (rnon i u)
  have L(u:U):rem (A u) p=∑j,a j*rem (A u) (V j):=rem_lin a one V (A u)
  have lo(u:U):0≤rem (A u) p:=by rw[L];exact sum_nonneg fun i _=>mul_nonneg (ha i) (bot u i)
  have up(u:U):rem (A u) p≤p (k u):=by rw[L];exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (top u i) (ha i)
  have W:(∑u,w u)=∑i,∑j,a i*a j*(∑u,R i u*V j (k u)):=bilin a R (fun j u=>V j (k u))
  have part:∃i,0<a i:=by by_contra! h;simp_rw[show ∀i,a i=0 from fun i=>le_antisymm (h i) (ha i)]at one;simp at one
  obtain ⟨t,ht⟩:=part
  have nn(i j:I):0≤a i*a j*(∑u,R i u*V j (k u)):=mul_nonneg (mul_nonneg (ha i) (ha j)) (sum_nonneg fun u _=>mul_nonneg (rnon i u) (vnon j (k u)))
  refine ⟨U,(inferInstance : Fintype U),w,x,?_⟩
  change Good p w x
  refine ⟨(fun u=>mul_nonneg (nonr u) (nonp (k u))),?_,?_,?_,?_⟩
  · rw[W];apply sum_pos' (fun i _=>sum_nonneg (fun j _=>nn i j))
    exact ⟨t,mem_univ _,sum_pos' (fun j _=>nn t j) ⟨t,mem_univ _,mul_pos (mul_pos ht ht) (diag t)⟩⟩
  · intro u c;exact pol_box (A u) (k u) p (lo u) (up u) c
  · intro u _;exact (pol_mass (A u) (k u) p (away u) (lo u) (up u)).ge
  · intro c d hcd
    have eclin(u:U):ec (A u) (k u) p c d=∑j,a j*ec (A u) (k u) (V j) c d:=by
      unfold ec;split_ifs
      · rfl
      · exact L u
      · simp
    have e(u:U):w u*(x u c*x u d)=r u*(∑j,a j*ec (A u) (k u) (V j) c d):=by
      rw[←eclin];unfold w;rw[mul_assoc]
      congr 1;exact pol_joint (A u) (k u) p (away u) (lo u) (up u) c d hcd
    let P (i j:I):ℚ:=∑u,R i u*ec (A u) (k u) (V j) c d
    let D (i j:I):ℚ:=∑u,R i u*V j (k u)
    have fl:(∑u,w u*(x u c*x u d))=∑i,∑j,a i*a j*P i j:=by
      simp_rw[e];exact bilin a R (fun j u=>ec (A u) (k u) (V j) c d)
    have ctrl:=FiveColourArithmetic.controls a (fun i j=>5*P i j-D i j) ha (fun i j=>by
      have b:5*(P i j+P j i)≤D i j+D j i:=bound i j c d hcd;linarith only[b])
    have dist(i j:I):a i*a j*(5*P i j-D i j)=5*(a i*a j*P i j)-a i*a j*D i j:=by ring
    simp_rw[dist,sum_sub_distrib,←mul_sum]at ctrl;rw[fl,W]
    exact sub_nonpos.mp ctrl
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem fixed :
 let pol_profile {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(i:C):ℚ:=
  if i∈A then 1 else if i=k then (1/2-∑j∈A,p j)/p k else 0
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→5*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ {U C:Type}[Fintype U][Fintype C][DecidableEq C]
  (p:C→ℚ)(pn:∀c,0≤p c)(A:U→Finset C)(k:U→C)(away:∀u,k u∉A u)
  (r:U→ℚ)(rn:∀u,0≤r u)(lo:∀u,0≤rem (A u) p)(up:∀u,rem (A u) p≤p (k u))
  (pos:0<∑u,r u*p (k u))(pc:∀c d,c≠d→5*(∑u,r u*ec (A u) (k u) p c d)≤∑u,r u*p (k u)), Admits p:=by
 intro pol_profile Good Admits rem ec
 have aux {U C:Type}[Fintype U][Fintype C][DecidableEq C]
  (p:C→ℚ)(pn:∀c,0≤p c)(A:U→Finset C)(k:U→C)(away:∀u,k u∉A u)
  (r:U→ℚ)(rn:∀u,0≤r u)(lo:∀u,0≤rem (A u) p)(up:∀u,rem (A u) p≤p (k u))
  (pos:0<∑u,r u*p (k u))(pc:∀c d,c≠d→5*(∑u,r u*ec (A u) (k u) p c d)≤∑u,r u*p (k u)) : Admits p := by
  let w (u:U):ℚ:=r u*p (k u)
  let x (u:U):C→ℚ:=pol_profile (A u) (k u) p
  refine ⟨U,(inferInstance:Fintype U),w,x,?_⟩
  refine ⟨(fun u=>mul_nonneg (rn u) (pn (k u))),pos,(fun u c=>pol_box (A u) (k u) p (lo u) (up u) c),
    (fun u _=>(pol_mass (A u) (k u) p (away u) (lo u) (up u)).ge),?_⟩
  intro c d hcd
  have h(u:U):w u*(x u c*x u d)=r u*ec (A u) (k u) p c d:=by
    unfold w;rw[mul_assoc];congr 1;exact pol_joint (A u) (k u) p (away u) (lo u) (up u) c d hcd
  simp_rw[h];exact pc c d hcd
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem large :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→5*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 ∀ {C:Type}[Fintype C][DecidableEq C](p:C→ℚ)(k:C)(big:1/2≤p k), Admits p:=by
 intro Good Admits
 have aux {C:Type}[Fintype C][DecidableEq C](p:C→ℚ)(k:C)(big:1/2≤p k) : Admits p := by
  let x (_:Unit)(c:C):ℚ:=if c=k then 1 else 0
  refine ⟨Unit,(inferInstance:Fintype Unit),(fun _=>1),x,?_⟩
  refine ⟨(fun _=>by norm_num),(by norm_num),(fun _ c=>by dsimp[x];split_ifs <;> norm_num),?_,?_⟩
  · intro _ _;simpa[x,mul_ite]using big
  · intro c d ne;by_cases a:c=k <;> by_cases b:d=k <;> simp_all[x]
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem perm :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→5*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 ∀ {C:Type}[Fintype C](p:C→ℚ)(s:Equiv.Perm C)(h:Admits (p ∘ s)), Admits p:=by
 intro Good Admits
 have aux {C:Type}[Fintype C](p:C→ℚ)(s:Equiv.Perm C)(h:Admits (p ∘ s)) : Admits p := by
  obtain ⟨T,ft,w,x,nt,np,box,mass,pair⟩:=h
  let _ : Fintype T := ft
  let y(t:T)(c:C):ℚ:=x t (s.symm c)
  refine ⟨T,ft,w,y,nt,np,fun t c=>box t (s.symm c),?_,fun c d cd=>pair (s.symm c) (s.symm d) (fun e=>cd (s.symm.injective e))⟩
  intro t wt
  have tr:(∑c,p c*y t c)=∑c,p (s c)*x t c:=by
    rw[←Equiv.sum_comp s (fun c=>p c*y t c)];simp[y]
  rw[tr];exact mass t wt
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem chartCentral :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→5*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ (p:(Fin 5)→ℚ)(tot:p 0+p 1+p 2+p 3+p 4=1)(dp1:p 1≤p 0)(dp2:p 2≤p 1)(dp3:p 3≤p 2)(dp4:p 4≤p 3)(zp:0≤p 4)(noHeavy:p 0+p 1≤1/2), Admits p:=by
 intro Good Admits rem ec
 have aux (p:(Fin 5)→ℚ)(tot:p 0+p 1+p 2+p 3+p 4=1)(dp1:p 1≤p 0)(dp2:p 2≤p 1)(dp3:p 3≤p 2)(dp4:p 4≤p 3)(zp:0≤p 4)(noHeavy:p 0+p 1≤1/2) : Admits p := by
  let A:(Fin 30)→Finset (Fin 5):=(fun i => match i.val with | 0 => {0,1} | 1 => {0,1} | 2 => {0,1} | 3 => {0,2} | 4 => {0,2} | 5 => {0,2} | 6 => {0,3} | 7 => {0,3} | 8 => {0,3} | 9 => {0,4} | 10 => {0,4} | 11 => {0,4} | 12 => {1,2} | 13 => {1,2} | 14 => {1,2} | 15 => {1,3} | 16 => {1,3} | 17 => {1,3} | 18 => {1,4} | 19 => {1,4} | 20 => {1,4} | 21 => {2,3} | 22 => {2,3} | 23 => {2,3} | 24 => {2,4} | 25 => {2,4} | 26 => {2,4} | 27 => {3,4} | 28 => {3,4} | _ => {3,4})
  let k:(Fin 30)→(Fin 5):=(fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 3 | 5 => 4 | 6 => 1 | 7 => 2 | 8 => 4 | 9 => 1 | 10 => 2 | 11 => 3 | 12 => 0 | 13 => 3 | 14 => 4 | 15 => 0 | 16 => 2 | 17 => 4 | 18 => 0 | 19 => 2 | 20 => 3 | 21 => 0 | 22 => 1 | 23 => 4 | 24 => 0 | 25 => 1 | 26 => 3 | 27 => 0 | 28 => 1 | _ => 2)
  let R (p:(Fin 5)→ℚ):(Fin 30)→ℚ:=(fun i => match i.val with | 0 => 20*(p 0+p 1)-1 | 1 => 20*(p 0+p 1)-1 | 2 => 20*(p 0+p 1)-1 | 3 => 20*(p 0+p 2)-1 | 4 => 20*(p 0+p 2)-1 | 5 => 20*(p 0+p 2)-1 | 6 => 20*(p 0+p 3)-1 | 7 => 20*(p 0+p 3)-1 | 8 => 20*(p 0+p 3)-1 | 9 => 20*(p 0+p 4)-1 | 10 => 20*(p 0+p 4)-1 | 11 => 20*(p 0+p 4)-1 | 12 => 20*(p 1+p 2)-1 | 13 => 20*(p 1+p 2)-1 | 14 => 20*(p 1+p 2)-1 | 15 => 20*(p 1+p 3)-1 | 16 => 20*(p 1+p 3)-1 | 17 => 20*(p 1+p 3)-1 | 18 => 20*(p 1+p 4)-1 | 19 => 20*(p 1+p 4)-1 | 20 => 20*(p 1+p 4)-1 | 21 => 20*(p 2+p 3)-1 | 22 => 20*(p 2+p 3)-1 | 23 => 20*(p 2+p 3)-1 | 24 => 20*(p 2+p 4)-1 | 25 => 20*(p 2+p 4)-1 | 26 => 20*(p 2+p 4)-1 | 27 => 20*(p 3+p 4)-1 | 28 => 20*(p 3+p 4)-1 | _ => 20*(p 3+p 4)-1)
  have away:∀u,k u∉A u:=by
   dsimp only [A,k]
   decide +kernel
  have enum30 (g:(Fin 30)→ℚ):(∑u,g u)=g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7+g 8+g 9+g 10+g 11+g 12+g 13+g 14+g 15+g 16+g 17+g 18+g 19+g 20+g 21+g 22+g 23+g 24+g 25+g 26+g 27+g 28+g 29:=by
   simp [Fin.sum_univ_succ];ring
  have ne01 : (0:(Fin 5))≠1:=by decide
  have ne02 : (0:(Fin 5))≠2:=by decide
  have ne03 : (0:(Fin 5))≠3:=by decide
  have ne04 : (0:(Fin 5))≠4:=by decide
  have ne10 : (1:(Fin 5))≠0:=by decide
  have ne12 : (1:(Fin 5))≠2:=by decide
  have ne13 : (1:(Fin 5))≠3:=by decide
  have ne14 : (1:(Fin 5))≠4:=by decide
  have ne20 : (2:(Fin 5))≠0:=by decide
  have ne21 : (2:(Fin 5))≠1:=by decide
  have ne23 : (2:(Fin 5))≠3:=by decide
  have ne24 : (2:(Fin 5))≠4:=by decide
  have ne30 : (3:(Fin 5))≠0:=by decide
  have ne31 : (3:(Fin 5))≠1:=by decide
  have ne32 : (3:(Fin 5))≠2:=by decide
  have ne34 : (3:(Fin 5))≠4:=by decide
  have ne40 : (4:(Fin 5))≠0:=by decide
  have ne41 : (4:(Fin 5))≠1:=by decide
  have ne42 : (4:(Fin 5))≠2:=by decide
  have ne43 : (4:(Fin 5))≠3:=by decide
  have gap01 (p:(Fin 5)→ℚ)(tot:p 0+p 1+p 2+p 3+p 4=1):
   5*(∑u,R p u*ec (A u) (k u) p 0 1)≤∑u,R p u*p (k u):=by
   have idn:(∑u,R p u*p (k u))-5*(∑u,R p u*ec (A u) (k u) p 0 1)=5*(24*(p 0-p 1)^2+(28/3)*((p 2-p 3)^2+(p 2-p 4)^2+(p 3-p 4)^2)+(40/3)*(p 0+p 1-2/5)^2):=by
     rw[enum30,enum30];norm_num [A,k,R,ec,rem,Finset.sum_insert,ne01,ne02,ne03,ne04,ne10,ne12,ne13,ne14,ne20,ne21,ne23,ne24,ne30,ne31,ne32,ne34,ne40,ne41,ne42,ne43];rw[show p 4=1-p 0-p 1-p 2-p 3 by linarith only[tot]];ring
   apply sub_nonneg.mp;rw[idn];positivity
  have gap02 (p:(Fin 5)→ℚ)(tot:p 0+p 1+p 2+p 3+p 4=1):
   5*(∑u,R p u*ec (A u) (k u) p 0 2)≤∑u,R p u*p (k u):=by
   have idn:(∑u,R p u*p (k u))-5*(∑u,R p u*ec (A u) (k u) p 0 2)=5*(24*(p 0-p 2)^2+(28/3)*((p 1-p 3)^2+(p 1-p 4)^2+(p 3-p 4)^2)+(40/3)*(p 0+p 2-2/5)^2):=by
     rw[enum30,enum30];norm_num [A,k,R,ec,rem,Finset.sum_insert,ne01,ne02,ne03,ne04,ne10,ne12,ne13,ne14,ne20,ne21,ne23,ne24,ne30,ne31,ne32,ne34,ne40,ne41,ne42,ne43];rw[show p 4=1-p 0-p 1-p 2-p 3 by linarith only[tot]];ring
   apply sub_nonneg.mp;rw[idn];positivity
  have gap03 (p:(Fin 5)→ℚ)(tot:p 0+p 1+p 2+p 3+p 4=1):
   5*(∑u,R p u*ec (A u) (k u) p 0 3)≤∑u,R p u*p (k u):=by
   have idn:(∑u,R p u*p (k u))-5*(∑u,R p u*ec (A u) (k u) p 0 3)=5*(24*(p 0-p 3)^2+(28/3)*((p 1-p 2)^2+(p 1-p 4)^2+(p 2-p 4)^2)+(40/3)*(p 0+p 3-2/5)^2):=by
     rw[enum30,enum30];norm_num [A,k,R,ec,rem,Finset.sum_insert,ne01,ne02,ne03,ne04,ne10,ne12,ne13,ne14,ne20,ne21,ne23,ne24,ne30,ne31,ne32,ne34,ne40,ne41,ne42,ne43];rw[show p 4=1-p 0-p 1-p 2-p 3 by linarith only[tot]];ring
   apply sub_nonneg.mp;rw[idn];positivity
  have gap04 (p:(Fin 5)→ℚ)(tot:p 0+p 1+p 2+p 3+p 4=1):
   5*(∑u,R p u*ec (A u) (k u) p 0 4)≤∑u,R p u*p (k u):=by
   have idn:(∑u,R p u*p (k u))-5*(∑u,R p u*ec (A u) (k u) p 0 4)=5*(24*(p 0-p 4)^2+(28/3)*((p 1-p 2)^2+(p 1-p 3)^2+(p 2-p 3)^2)+(40/3)*(p 0+p 4-2/5)^2):=by
     rw[enum30,enum30];norm_num [A,k,R,ec,rem,Finset.sum_insert,ne01,ne02,ne03,ne04,ne10,ne12,ne13,ne14,ne20,ne21,ne23,ne24,ne30,ne31,ne32,ne34,ne40,ne41,ne42,ne43];rw[show p 4=1-p 0-p 1-p 2-p 3 by linarith only[tot]];ring
   apply sub_nonneg.mp;rw[idn];positivity
  have gap12 (p:(Fin 5)→ℚ)(tot:p 0+p 1+p 2+p 3+p 4=1):
   5*(∑u,R p u*ec (A u) (k u) p 1 2)≤∑u,R p u*p (k u):=by
   have idn:(∑u,R p u*p (k u))-5*(∑u,R p u*ec (A u) (k u) p 1 2)=5*(24*(p 1-p 2)^2+(28/3)*((p 0-p 3)^2+(p 0-p 4)^2+(p 3-p 4)^2)+(40/3)*(p 1+p 2-2/5)^2):=by
     rw[enum30,enum30];norm_num [A,k,R,ec,rem,Finset.sum_insert,ne01,ne02,ne03,ne04,ne10,ne12,ne13,ne14,ne20,ne21,ne23,ne24,ne30,ne31,ne32,ne34,ne40,ne41,ne42,ne43];rw[show p 4=1-p 0-p 1-p 2-p 3 by linarith only[tot]];ring
   apply sub_nonneg.mp;rw[idn];positivity
  have gap13 (p:(Fin 5)→ℚ)(tot:p 0+p 1+p 2+p 3+p 4=1):
   5*(∑u,R p u*ec (A u) (k u) p 1 3)≤∑u,R p u*p (k u):=by
   have idn:(∑u,R p u*p (k u))-5*(∑u,R p u*ec (A u) (k u) p 1 3)=5*(24*(p 1-p 3)^2+(28/3)*((p 0-p 2)^2+(p 0-p 4)^2+(p 2-p 4)^2)+(40/3)*(p 1+p 3-2/5)^2):=by
     rw[enum30,enum30];norm_num [A,k,R,ec,rem,Finset.sum_insert,ne01,ne02,ne03,ne04,ne10,ne12,ne13,ne14,ne20,ne21,ne23,ne24,ne30,ne31,ne32,ne34,ne40,ne41,ne42,ne43];rw[show p 4=1-p 0-p 1-p 2-p 3 by linarith only[tot]];ring
   apply sub_nonneg.mp;rw[idn];positivity
  have gap14 (p:(Fin 5)→ℚ)(tot:p 0+p 1+p 2+p 3+p 4=1):
   5*(∑u,R p u*ec (A u) (k u) p 1 4)≤∑u,R p u*p (k u):=by
   have idn:(∑u,R p u*p (k u))-5*(∑u,R p u*ec (A u) (k u) p 1 4)=5*(24*(p 1-p 4)^2+(28/3)*((p 0-p 2)^2+(p 0-p 3)^2+(p 2-p 3)^2)+(40/3)*(p 1+p 4-2/5)^2):=by
     rw[enum30,enum30];norm_num [A,k,R,ec,rem,Finset.sum_insert,ne01,ne02,ne03,ne04,ne10,ne12,ne13,ne14,ne20,ne21,ne23,ne24,ne30,ne31,ne32,ne34,ne40,ne41,ne42,ne43];rw[show p 4=1-p 0-p 1-p 2-p 3 by linarith only[tot]];ring
   apply sub_nonneg.mp;rw[idn];positivity
  have gap23 (p:(Fin 5)→ℚ)(tot:p 0+p 1+p 2+p 3+p 4=1):
   5*(∑u,R p u*ec (A u) (k u) p 2 3)≤∑u,R p u*p (k u):=by
   have idn:(∑u,R p u*p (k u))-5*(∑u,R p u*ec (A u) (k u) p 2 3)=5*(24*(p 2-p 3)^2+(28/3)*((p 0-p 1)^2+(p 0-p 4)^2+(p 1-p 4)^2)+(40/3)*(p 2+p 3-2/5)^2):=by
     rw[enum30,enum30];norm_num [A,k,R,ec,rem,Finset.sum_insert,ne01,ne02,ne03,ne04,ne10,ne12,ne13,ne14,ne20,ne21,ne23,ne24,ne30,ne31,ne32,ne34,ne40,ne41,ne42,ne43];rw[show p 4=1-p 0-p 1-p 2-p 3 by linarith only[tot]];ring
   apply sub_nonneg.mp;rw[idn];positivity
  have gap24 (p:(Fin 5)→ℚ)(tot:p 0+p 1+p 2+p 3+p 4=1):
   5*(∑u,R p u*ec (A u) (k u) p 2 4)≤∑u,R p u*p (k u):=by
   have idn:(∑u,R p u*p (k u))-5*(∑u,R p u*ec (A u) (k u) p 2 4)=5*(24*(p 2-p 4)^2+(28/3)*((p 0-p 1)^2+(p 0-p 3)^2+(p 1-p 3)^2)+(40/3)*(p 2+p 4-2/5)^2):=by
     rw[enum30,enum30];norm_num [A,k,R,ec,rem,Finset.sum_insert,ne01,ne02,ne03,ne04,ne10,ne12,ne13,ne14,ne20,ne21,ne23,ne24,ne30,ne31,ne32,ne34,ne40,ne41,ne42,ne43];rw[show p 4=1-p 0-p 1-p 2-p 3 by linarith only[tot]];ring
   apply sub_nonneg.mp;rw[idn];positivity
  have gap34 (p:(Fin 5)→ℚ)(tot:p 0+p 1+p 2+p 3+p 4=1):
   5*(∑u,R p u*ec (A u) (k u) p 3 4)≤∑u,R p u*p (k u):=by
   have idn:(∑u,R p u*p (k u))-5*(∑u,R p u*ec (A u) (k u) p 3 4)=5*(24*(p 3-p 4)^2+(28/3)*((p 0-p 1)^2+(p 0-p 2)^2+(p 1-p 2)^2)+(40/3)*(p 3+p 4-2/5)^2):=by
     rw[enum30,enum30];norm_num [A,k,R,ec,rem,Finset.sum_insert,ne01,ne02,ne03,ne04,ne10,ne12,ne13,ne14,ne20,ne21,ne23,ne24,ne30,ne31,ne32,ne34,ne40,ne41,ne42,ne43];rw[show p 4=1-p 0-p 1-p 2-p 3 by linarith only[tot]];ring
   apply sub_nonneg.mp;rw[idn];positivity
  have pn(c:(Fin 5)):0≤p c:=by
    fin_cases c
    · change 0≤p 0;linarith
    · change 0≤p 1;linarith
    · change 0≤p 2;linarith
    · change 0≤p 3;linarith
    · change 0≤p 4;linarith
  have rn(u:(Fin 30)):0≤R p u:=by fin_cases u <;> norm_num [R] <;> linarith
  have lo(u:(Fin 30)):0≤rem (A u) p:=by fin_cases u <;> norm_num [A,rem,Finset.sum_insert,ne01,ne02,ne03,ne04,ne10,ne12,ne13,ne14,ne20,ne21,ne23,ne24,ne30,ne31,ne32,ne34,ne40,ne41,ne42,ne43] <;> linarith
  have up(u:(Fin 30)):rem (A u) p≤p (k u):=by fin_cases u <;> norm_num [A,k,rem,Finset.sum_insert,ne01,ne02,ne03,ne04,ne10,ne12,ne13,ne14,ne20,ne21,ne23,ne24,ne30,ne31,ne32,ne34,ne40,ne41,ne42,ne43] <;> linarith
  have pos:0<∑u,R p u*p (k u):=by
    apply sum_pos' (fun u _=>mul_nonneg (rn u) (pn (k u)))
    refine ⟨29,mem_univ _,?_⟩
    apply mul_pos <;> norm_num [R,k] <;> linarith
  have sym (c d:(Fin 5)):(∑u,R p u*ec (A u) (k u) p c d)=∑u,R p u*ec (A u) (k u) p d c:=by
    apply sum_congr rfl;intro u _;congr 1;unfold ec
    by_cases f:c∈A u <;> by_cases g:d∈A u <;> by_cases e:c=k u <;> by_cases l:d=k u <;> simp_all
  apply fixed p pn A k away (R p) rn lo up pos
  intro c d hcd;fin_cases c <;> fin_cases d
  · exact False.elim (hcd rfl)
  · exact gap01 p tot
  · exact gap02 p tot
  · exact gap03 p tot
  · exact gap04 p tot
  · rw[sym];exact gap01 p tot
  · exact False.elim (hcd rfl)
  · exact gap12 p tot
  · exact gap13 p tot
  · exact gap14 p tot
  · rw[sym];exact gap02 p tot
  · rw[sym];exact gap12 p tot
  · exact False.elim (hcd rfl)
  · exact gap23 p tot
  · exact gap24 p tot
  · rw[sym];exact gap03 p tot
  · rw[sym];exact gap13 p tot
  · rw[sym];exact gap23 p tot
  · exact False.elim (hcd rfl)
  · exact gap34 p tot
  · rw[sym];exact gap04 p tot
  · rw[sym];exact gap14 p tot
  · rw[sym];exact gap24 p tot
  · rw[sym];exact gap34 p tot
  · exact False.elim (hcd rfl)
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem chartStar1 :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→5*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 1) (_ntri:p 1+p 2≤1/2) (_light:p 0+p 2≤1/2), Admits p:=by
 intro Good Admits rem ec
 have aux (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 1) (_ntri:p 1+p 2≤1/2) (_light:p 0+p 2≤1/2) : Admits p := by
  let V : (Fin 5)→(Fin 5)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/6) | 3 => (1/6) | _ => (1/6)) | 1 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/4) | 3 => (1/8) | _ => (1/8)) | 2 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/4) | 3 => (1/4) | _ => 0) | 3 => (fun i => match i.val with | 0 => (1/3) | 1 => (1/6) | 2 => (1/6) | 3 => (1/6) | _ => (1/6)) | _ => (fun i => match i.val with | 0 => (1/2) | 1 => (1/2) | 2 => 0 | 3 => 0 | _ => 0))
  let A : (Fin 28)→Finset (Fin 5) := (fun i => match i.val with | 0 => {0} | 1 => {1} | 2 => {0,2} | 3 => {0,2} | 4 => {0,2} | 5 => {1,2} | 6 => {1,2} | 7 => {1,2} | 8 => {0,3} | 9 => {0,3} | 10 => {0,3} | 11 => {1,3} | 12 => {1,3} | 13 => {1,3} | 14 => {2,3} | 15 => {2,3} | 16 => {0,4} | 17 => {0,4} | 18 => {0,4} | 19 => {1,4} | 20 => {1,4} | 21 => {1,4} | 22 => {2,4} | 23 => {2,4} | 24 => {3,4} | 25 => {3,4} | 26 => {2,3,4} | _ => {2,3,4})
  let k : (Fin 28)→(Fin 5) := (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 0 | 6 => 3 | 7 => 4 | 8 => 1 | 9 => 2 | 10 => 4 | 11 => 0 | 12 => 2 | 13 => 4 | 14 => 0 | 15 => 1 | 16 => 1 | 17 => 2 | 18 => 3 | 19 => 0 | 20 => 2 | 21 => 3 | 22 => 0 | 23 => 1 | 24 => 0 | 25 => 1 | 26 => 0 | _ => 1)
  let R : (Fin 5)→(Fin 28)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => 1 | 1 => 14 | 2 => 5 | 3 => 0 | 4 => 0 | 5 => 10 | 6 => 3 | 7 => 3 | 8 => 7 | 9 => 20 | 10 => 3 | 11 => 2 | 12 => 5 | 13 => 6 | 14 => 1 | 15 => 6 | 16 => 5 | 17 => 16 | 18 => 5 | 19 => 3 | 20 => 8 | 21 => 6 | 22 => 6 | 23 => 1 | 24 => 0 | 25 => 10 | 26 => 8 | _ => 0) | 1 => (fun i => match i.val with | 0 => 0 | 1 => 21 | 2 => 13 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => 1 | 7 => 0 | 8 => 2 | 9 => 9 | 10 => 0 | 11 => 0 | 12 => 14 | 13 => 0 | 14 => 0 | 15 => 10 | 16 => 1 | 17 => 8 | 18 => 3 | 19 => 0 | 20 => 16 | 21 => 0 | 22 => 4 | 23 => 6 | 24 => 12 | 25 => 5 | 26 => 2 | _ => 1) | 2 => (fun i => match i.val with | 0 => 1 | 1 => 19 | 2 => 13 | 3 => 5 | 4 => 0 | 5 => 0 | 6 => 5 | 7 => 0 | 8 => 1 | 9 => 12 | 10 => 0 | 11 => 0 | 12 => 15 | 13 => 0 | 14 => 0 | 15 => 15 | 16 => 5 | 17 => 4 | 18 => 0 | 19 => 0 | 20 => 11 | 21 => 6 | 22 => 0 | 23 => 0 | 24 => 9 | 25 => 3 | 26 => 4 | _ => 0) | 3 => (fun i => match i.val with | 0 => 0 | 1 => 15 | 2 => 4 | 3 => 9 | 4 => 2 | 5 => 3 | 6 => 0 | 7 => 0 | 8 => 2 | 9 => 16 | 10 => 0 | 11 => 2 | 12 => 3 | 13 => 6 | 14 => 9 | 15 => 10 | 16 => 3 | 17 => 11 | 18 => 0 | 19 => 2 | 20 => 7 | 21 => 1 | 22 => 10 | 23 => 6 | 24 => 9 | 25 => 12 | 26 => 0 | _ => 0) | _ => (fun i => match i.val with | 0 => 0 | 1 => 35 | 2 => 2 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 10 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 0 | 16 => 4 | 17 => 0 | 18 => 0 | 19 => 0 | 20 => 0 | 21 => 0 | 22 => 0 | 23 => 10 | 24 => 0 | 25 => 0 | 26 => 2 | _ => 0))
  let coords (p:(Fin 5)→ℚ):(Fin 5)→ℚ:=(fun i => match i.val with | 0 => (-6)*p 0+(6)*p 1+(-6)*p 2+(6)*p 3+(6)*p 4 | 1 => (8)*p 2+(-8)*p 3 | 2 => (4)*p 3+(-4)*p 4 | 3 => (6)*p 0+(-6)*p 1 | _ => (1)*p 0+(1)*p 1+(-1)*p 2+(-1)*p 3+(-1)*p 4)
  have cert : (∀i c,0≤V i c) ∧ (∀u,k u∉A u) ∧ (∀i u,0≤R i u) ∧
   (∀u j,0≤rem (A u) (V j)) ∧ (∀u j,rem (A u) (V j)≤V j (k u)) ∧ (∀i,0<∑u,R i u*V i (k u)) ∧
   (∀i j c d,c≠d→5*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
   ≤(∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))) := by
   dsimp only [V,A,k,R,rem,ec]
   decide +kernel
  have ha(i:(Fin 5)):0≤coords p i:=by fin_cases i <;> norm_num [coords] <;> linarith
  have one:∑i,coords p i=1:=by norm_num [coords,Fin.sum_univ_five];linarith
  have comp:(fun c=>∑j,coords p j*V j c)=p:=by
    funext c;fin_cases c
    · change (∑j,coords p j*V j 0)=p 0;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 1)=p 1;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 2)=p 2;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 3)=p 3;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 4)=p 4;norm_num [coords,V,Fin.sum_univ_five];linarith
  obtain ⟨vn,away,rn,bot,top,diag,bound⟩:=cert
  have ans:=interp (coords p) ha one V vn A k away R rn bot top diag bound
  rwa[comp]at ans
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem chartStar2 :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→5*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 2) (_ntri:p 1+p 2≤1/2) (_light:p 0+p 3≤1/2), Admits p:=by
 intro Good Admits rem ec
 have aux (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 2) (_ntri:p 1+p 2≤1/2) (_light:p 0+p 3≤1/2) : Admits p := by
  let V : (Fin 5)→(Fin 5)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/4) | 3 => (1/8) | _ => (1/8)) | 1 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/4) | 3 => (1/4) | _ => 0) | 2 => (fun i => match i.val with | 0 => (1/3) | 1 => (1/6) | 2 => (1/6) | 3 => (1/6) | _ => (1/6)) | 3 => (fun i => match i.val with | 0 => (1/2) | 1 => (1/4) | 2 => (1/4) | 3 => 0 | _ => 0) | _ => (fun i => match i.val with | 0 => (1/2) | 1 => (1/2) | 2 => 0 | 3 => 0 | _ => 0))
  let A : (Fin 25)→Finset (Fin 5) := (fun i => match i.val with | 0 => {0} | 1 => {0} | 2 => {1} | 3 => {2} | 4 => {1,2} | 5 => {1,2} | 6 => {0,3} | 7 => {0,3} | 8 => {0,3} | 9 => {1,3} | 10 => {1,3} | 11 => {2,3} | 12 => {2,3} | 13 => {0,4} | 14 => {0,4} | 15 => {0,4} | 16 => {1,4} | 17 => {1,4} | 18 => {2,4} | 19 => {2,4} | 20 => {3,4} | 21 => {1,3,4} | 22 => {1,3,4} | 23 => {2,3,4} | _ => {2,3,4})
  let k : (Fin 25)→(Fin 5) := (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 3 | 6 => 1 | 7 => 2 | 8 => 4 | 9 => 0 | 10 => 2 | 11 => 0 | 12 => 1 | 13 => 1 | 14 => 2 | 15 => 3 | 16 => 0 | 17 => 2 | 18 => 0 | 19 => 1 | 20 => 0 | 21 => 0 | 22 => 2 | 23 => 0 | _ => 1)
  let R : (Fin 5)→(Fin 25)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 11 | 3 => 12 | 4 => 13 | 5 => 0 | 6 => 9 | 7 => 11 | 8 => 0 | 9 => 6 | 10 => 2 | 11 => 4 | 12 => 5 | 13 => 14 | 14 => 11 | 15 => 0 | 16 => 0 | 17 => 4 | 18 => 0 | 19 => 8 | 20 => 0 | 21 => 10 | 22 => 0 | 23 => 9 | _ => 0) | 1 => (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 16 | 3 => 20 | 4 => 0 | 5 => 8 | 6 => 4 | 7 => 7 | 8 => 0 | 9 => 6 | 10 => 12 | 11 => 2 | 12 => 11 | 13 => 6 | 14 => 1 | 15 => 0 | 16 => 2 | 17 => 0 | 18 => 3 | 19 => 9 | 20 => 14 | 21 => 0 | 22 => 4 | 23 => 0 | _ => 5) | 2 => (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 12 | 4 => 9 | 5 => 0 | 6 => 6 | 7 => 9 | 8 => 1 | 9 => 13 | 10 => 0 | 11 => 4 | 12 => 6 | 13 => 10 | 14 => 7 | 15 => 2 | 16 => 9 | 17 => 4 | 18 => 0 | 19 => 9 | 20 => 4 | 21 => 1 | 22 => 3 | 23 => 10 | _ => 2) | 3 => (fun i => match i.val with | 0 => 4 | 1 => 2 | 2 => 16 | 3 => 16 | 4 => 3 | 5 => 0 | 6 => 2 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 8 | 13 => 4 | 14 => 0 | 15 => 0 | 16 => 3 | 17 => 0 | 18 => 4 | 19 => 2 | 20 => 1 | 21 => 6 | 22 => 0 | 23 => 5 | _ => 1) | _ => (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 39 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 6 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 5 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => 0 | 18 => 0 | 19 => 0 | 20 => 0 | 21 => 7 | 22 => 0 | 23 => 0 | _ => 5))
  let coords (p:(Fin 5)→ℚ):(Fin 5)→ℚ:=(fun i => match i.val with | 0 => (-4)*p 0+(4)*p 1+(4)*p 2+(-4)*p 3+(4)*p 4 | 1 => (4)*p 3+(-4)*p 4 | 2 => (3)*p 0+(-3)*p 1+(-3)*p 2+(3)*p 3+(3)*p 4 | 3 => (2)*p 0+(-2)*p 1+(2)*p 2+(-2)*p 3+(-2)*p 4 | _ => (2)*p 1+(-2)*p 2)
  have cert : (∀i c,0≤V i c) ∧ (∀u,k u∉A u) ∧ (∀i u,0≤R i u) ∧
   (∀u j,0≤rem (A u) (V j)) ∧ (∀u j,rem (A u) (V j)≤V j (k u)) ∧ (∀i,0<∑u,R i u*V i (k u)) ∧
   (∀i j c d,c≠d→5*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
   ≤(∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))) := by
   dsimp only [V,A,k,R,rem,ec]
   decide +kernel
  have ha(i:(Fin 5)):0≤coords p i:=by fin_cases i <;> norm_num [coords] <;> linarith
  have one:∑i,coords p i=1:=by norm_num [coords,Fin.sum_univ_five];linarith
  have comp:(fun c=>∑j,coords p j*V j c)=p:=by
    funext c;fin_cases c
    · change (∑j,coords p j*V j 0)=p 0;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 1)=p 1;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 2)=p 2;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 3)=p 3;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 4)=p 4;norm_num [coords,V,Fin.sum_univ_five];linarith
  obtain ⟨vn,away,rn,bot,top,diag,bound⟩:=cert
  have ans:=interp (coords p) ha one V vn A k away R rn bot top diag bound
  rwa[comp]at ans
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem chartStar3 :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→5*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 3) (_ntri:p 1+p 2≤1/2) (_light:p 0+p 4≤1/2), Admits p:=by
 intro Good Admits rem ec
 have aux (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 3) (_ntri:p 1+p 2≤1/2) (_light:p 0+p 4≤1/2) : Admits p := by
  let V : (Fin 5)→(Fin 5)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/4) | 3 => (1/4) | _ => 0) | 1 => (fun i => match i.val with | 0 => (1/3) | 1 => (1/6) | 2 => (1/6) | 3 => (1/6) | _ => (1/6)) | 2 => (fun i => match i.val with | 0 => (1/2) | 1 => (1/6) | 2 => (1/6) | 3 => (1/6) | _ => 0) | 3 => (fun i => match i.val with | 0 => (1/2) | 1 => (1/4) | 2 => (1/4) | 3 => 0 | _ => 0) | _ => (fun i => match i.val with | 0 => (1/2) | 1 => (1/2) | 2 => 0 | 3 => 0 | _ => 0))
  let A : (Fin 20)→Finset (Fin 5) := (fun i => match i.val with | 0 => {0} | 1 => {0} | 2 => {0} | 3 => {1} | 4 => {2} | 5 => {1,2} | 6 => {1,2} | 7 => {3} | 8 => {1,3} | 9 => {2,3} | 10 => {2,3} | 11 => {0,4} | 12 => {0,4} | 13 => {2,4} | 14 => {1,2,4} | 15 => {1,2,4} | 16 => {3,4} | 17 => {1,3,4} | 18 => {1,3,4} | _ => {2,3,4})
  let k : (Fin 20)→(Fin 5) := (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 3 | 7 => 0 | 8 => 2 | 9 => 0 | 10 => 1 | 11 => 1 | 12 => 2 | 13 => 0 | 14 => 0 | 15 => 3 | 16 => 0 | 17 => 0 | 18 => 2 | _ => 0)
  let R : (Fin 5)→(Fin 20)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => 6 | 1 => 5 | 2 => 11 | 3 => 9 | 4 => 7 | 5 => 0 | 6 => 12 | 7 => 14 | 8 => 11 | 9 => 1 | 10 => 13 | 11 => 10 | 12 => 6 | 13 => 7 | 14 => 1 | 15 => 9 | 16 => 0 | 17 => 2 | 18 => 2 | _ => 1) | 1 => (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 16 | 4 => 10 | 5 => 5 | 6 => 0 | 7 => 16 | 8 => 3 | 9 => 4 | 10 => 9 | 11 => 13 | 12 => 8 | 13 => 8 | 14 => 8 | 15 => 0 | 16 => 0 | 17 => 10 | 18 => 1 | _ => 2) | 2 => (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 12 | 4 => 12 | 5 => 0 | 6 => 0 | 7 => 13 | 8 => 4 | 9 => 0 | 10 => 3 | 11 => 17 | 12 => 0 | 13 => 0 | 14 => 10 | 15 => 0 | 16 => 3 | 17 => 2 | 18 => 0 | _ => 2) | 3 => (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 18 | 4 => 15 | 5 => 6 | 6 => 0 | 7 => 1 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 6 | 14 => 5 | 15 => 0 | 16 => 5 | 17 => 7 | 18 => 0 | _ => 0) | _ => (fun i => match i.val with | 0 => 4 | 1 => 0 | 2 => 0 | 3 => 31 | 4 => 0 | 5 => 4 | 6 => 0 | 7 => 4 | 8 => 0 | 9 => 6 | 10 => 3 | 11 => 0 | 12 => 0 | 13 => 0 | 14 => 2 | 15 => 0 | 16 => 0 | 17 => 9 | 18 => 0 | _ => 0))
  let coords (p:(Fin 5)→ℚ):(Fin 5)→ℚ:=(fun i => match i.val with | 0 => (-2)*p 0+(2)*p 1+(2)*p 2+(2)*p 3+(-2)*p 4 | 1 => (6)*p 4 | 2 => (3)*p 0+(-3)*p 1+(-3)*p 2+(3)*p 3+(-3)*p 4 | 3 => (4)*p 2+(-4)*p 3 | _ => (2)*p 1+(-2)*p 2)
  have cert : (∀i c,0≤V i c) ∧ (∀u,k u∉A u) ∧ (∀i u,0≤R i u) ∧
   (∀u j,0≤rem (A u) (V j)) ∧ (∀u j,rem (A u) (V j)≤V j (k u)) ∧ (∀i,0<∑u,R i u*V i (k u)) ∧
   (∀i j c d,c≠d→5*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
   ≤(∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))) := by
   dsimp only [V,A,k,R,rem,ec]
   decide +kernel
  have ha(i:(Fin 5)):0≤coords p i:=by fin_cases i <;> norm_num [coords] <;> linarith
  have one:∑i,coords p i=1:=by norm_num [coords,Fin.sum_univ_five];linarith
  have comp:(fun c=>∑j,coords p j*V j c)=p:=by
    funext c;fin_cases c
    · change (∑j,coords p j*V j 0)=p 0;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 1)=p 1;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 2)=p 2;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 3)=p 3;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 4)=p 4;norm_num [coords,V,Fin.sum_univ_five];linarith
  obtain ⟨vn,away,rn,bot,top,diag,bound⟩:=cert
  have ans:=interp (coords p) ha one V vn A k away R rn bot top diag bound
  rwa[comp]at ans
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem chartStar4 :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→5*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 4) (_ntri:p 1+p 2≤1/2), Admits p:=by
 intro Good Admits rem ec
 have aux (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_heavy:1/2≤p 0+p 4) (_ntri:p 1+p 2≤1/2) : Admits p := by
  let V : (Fin 5)→(Fin 5)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => (1/3) | 1 => (1/6) | 2 => (1/6) | 3 => (1/6) | _ => (1/6)) | 1 => (fun i => match i.val with | 0 => (1/2) | 1 => (1/8) | 2 => (1/8) | 3 => (1/8) | _ => (1/8)) | 2 => (fun i => match i.val with | 0 => (1/2) | 1 => (1/6) | 2 => (1/6) | 3 => (1/6) | _ => 0) | 3 => (fun i => match i.val with | 0 => (1/2) | 1 => (1/4) | 2 => (1/4) | 3 => 0 | _ => 0) | _ => (fun i => match i.val with | 0 => (1/2) | 1 => (1/2) | 2 => 0 | 3 => 0 | _ => 0))
  let A : (Fin 15)→Finset (Fin 5) := (fun i => match i.val with | 0 => {0} | 1 => {1} | 2 => {2} | 3 => {1,2} | 4 => {3} | 5 => {1,3} | 6 => {2,3} | 7 => {1,2,3} | 8 => {4} | 9 => {1,4} | 10 => {2,4} | 11 => {1,2,4} | 12 => {3,4} | 13 => {1,3,4} | _ => {2,3,4})
  let k : (Fin 15)→(Fin 5) := (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 0 | _ => 0)
  let R : (Fin 5)→(Fin 15)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => 0 | 1 => 15 | 2 => 27 | 3 => 0 | 4 => 25 | 5 => 3 | 6 => 0 | 7 => 22 | 8 => 18 | 9 => 19 | 10 => 0 | 11 => 6 | 12 => 0 | 13 => 3 | _ => 6) | 1 => (fun i => match i.val with | 0 => 0 | 1 => 16 | 2 => 12 | 3 => 0 | 4 => 19 | 5 => 0 | 6 => 0 | 7 => 10 | 8 => 12 | 9 => 0 | 10 => 10 | 11 => 9 | 12 => 0 | 13 => 9 | _ => 0) | 2 => (fun i => match i.val with | 0 => 0 | 1 => 18 | 2 => 17 | 3 => 0 | 4 => 16 | 5 => 1 | 6 => 0 | 7 => 9 | 8 => 7 | 9 => 0 | 10 => 0 | 11 => 10 | 12 => 1 | 13 => 9 | _ => 9) | 3 => (fun i => match i.val with | 0 => 0 | 1 => 15 | 2 => 14 | 3 => 6 | 4 => 10 | 5 => 0 | 6 => 1 | 7 => 12 | 8 => 0 | 9 => 12 | 10 => 14 | 11 => 0 | 12 => 0 | 13 => 6 | _ => 5) | _ => (fun i => match i.val with | 0 => 35 | 1 => 28 | 2 => 0 | 3 => 14 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 9 | 10 => 0 | 11 => 0 | 12 => 11 | 13 => 0 | _ => 0))
  let coords (p:(Fin 5)→ℚ):(Fin 5)→ℚ:=(fun i => match i.val with | 0 => (-3)*p 0+(3)*p 1+(3)*p 2+(3)*p 3+(3)*p 4 | 1 => (4)*p 0+(-4)*p 1+(-4)*p 2+(-4)*p 3+(4)*p 4 | 2 => (6)*p 3+(-6)*p 4 | 3 => (4)*p 2+(-4)*p 3 | _ => (2)*p 1+(-2)*p 2)
  have cert : (∀i c,0≤V i c) ∧ (∀u,k u∉A u) ∧ (∀i u,0≤R i u) ∧
   (∀u j,0≤rem (A u) (V j)) ∧ (∀u j,rem (A u) (V j)≤V j (k u)) ∧ (∀i,0<∑u,R i u*V i (k u)) ∧
   (∀i j c d,c≠d→5*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
   ≤(∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))) := by
   dsimp only [V,A,k,R,rem,ec]
   decide +kernel
  have ha(i:(Fin 5)):0≤coords p i:=by fin_cases i <;> norm_num [coords] <;> linarith
  have one:∑i,coords p i=1:=by norm_num [coords,Fin.sum_univ_five];linarith
  have comp:(fun c=>∑j,coords p j*V j c)=p:=by
    funext c;fin_cases c
    · change (∑j,coords p j*V j 0)=p 0;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 1)=p 1;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 2)=p 2;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 3)=p 3;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 4)=p 4;norm_num [coords,V,Fin.sum_univ_five];linarith
  obtain ⟨vn,away,rn,bot,top,diag,bound⟩:=cert
  have ans:=interp (coords p) ha one V vn A k away R rn bot top diag bound
  rwa[comp]at ans
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem chartTriangle :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→5*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=1/2-∑i∈A,p i
 let ec {C:Type}[DecidableEq C](A:Finset C) (k:C) (p:C→ℚ) (c d:C):ℚ:=
  if c∈A ∧ d∈A then p k else if (c∈A ∧ d=k)∨(d∈A ∧ c=k) then rem A p else 0
 ∀ (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_tri:1/2≤p 1+p 2), Admits p:=by
 intro Good Admits rem ec
 have aux (p:(Fin 5)→ℚ) (tot:p 0+p 1+p 2+p 3+p 4=1) (_dp0:p 0≤1/2) (_dp1:p 1≤p 0) (_dp2:p 2≤p 1) (_dp3:p 3≤p 2) (_dp4:p 4≤p 3) (_zp:0≤p 4) (_tri:1/2≤p 1+p 2) : Admits p := by
  let V : (Fin 5)→(Fin 5)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/4) | 3 => (1/8) | _ => (1/8)) | 1 => (fun i => match i.val with | 0 => (1/4) | 1 => (1/4) | 2 => (1/4) | 3 => (1/4) | _ => 0) | 2 => (fun i => match i.val with | 0 => (1/3) | 1 => (1/3) | 2 => (1/3) | 3 => 0 | _ => 0) | 3 => (fun i => match i.val with | 0 => (1/2) | 1 => (1/4) | 2 => (1/4) | 3 => 0 | _ => 0) | _ => (fun i => match i.val with | 0 => (1/2) | 1 => (1/2) | 2 => 0 | 3 => 0 | _ => 0))
  let A : (Fin 23)→Finset (Fin 5) := (fun i => match i.val with | 0 => {0} | 1 => {0} | 2 => {1} | 3 => {1} | 4 => {2} | 5 => {2} | 6 => {0,3} | 7 => {0,3} | 8 => {1,3} | 9 => {1,3} | 10 => {2,3} | 11 => {2,3} | 12 => {0,4} | 13 => {0,4} | 14 => {1,4} | 15 => {2,4} | 16 => {2,4} | 17 => {0,3,4} | 18 => {0,3,4} | 19 => {1,3,4} | 20 => {1,3,4} | 21 => {2,3,4} | _ => {2,3,4})
  let k : (Fin 23)→(Fin 5) := (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 2 | 4 => 0 | 5 => 1 | 6 => 1 | 7 => 2 | 8 => 0 | 9 => 2 | 10 => 0 | 11 => 1 | 12 => 1 | 13 => 2 | 14 => 2 | 15 => 0 | 16 => 1 | 17 => 1 | 18 => 2 | 19 => 0 | 20 => 2 | 21 => 0 | _ => 1)
  let R : (Fin 5)→(Fin 23)→ℚ := (fun i => match i.val with | 0 => (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 30 | 3 => 5 | 4 => 30 | 5 => 0 | 6 => 12 | 7 => 0 | 8 => 0 | 9 => 9 | 10 => 0 | 11 => 29 | 12 => 2 | 13 => 7 | 14 => 19 | 15 => 7 | 16 => 8 | 17 => 23 | 18 => 1 | 19 => 8 | 20 => 0 | 21 => 2 | _ => 0) | 1 => (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 28 | 3 => 14 | 4 => 18 | 5 => 3 | 6 => 23 | 7 => 0 | 8 => 0 | 9 => 5 | 10 => 5 | 11 => 28 | 12 => 6 | 13 => 1 | 14 => 8 | 15 => 18 | 16 => 10 | 17 => 12 | 18 => 0 | 19 => 13 | 20 => 0 | 21 => 0 | _ => 0) | 2 => (fun i => match i.val with | 0 => 0 | 1 => 12 | 2 => 9 | 3 => 23 | 4 => 28 | 5 => 0 | 6 => 0 | 7 => 12 | 8 => 5 | 9 => 3 | 10 => 0 | 11 => 0 | 12 => 14 | 13 => 0 | 14 => 5 | 15 => 0 | 16 => 5 | 17 => 4 | 18 => 4 | 19 => 0 | 20 => 4 | 21 => 0 | _ => 17) | 3 => (fun i => match i.val with | 0 => 15 | 1 => 0 | 2 => 21 | 3 => 0 | 4 => 19 | 5 => 0 | 6 => 0 | 7 => 7 | 8 => 3 | 9 => 0 | 10 => 4 | 11 => 3 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 14 | 16 => 8 | 17 => 10 | 18 => 0 | 19 => 13 | 20 => 1 | 21 => 0 | _ => 0) | _ => (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 70 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 7 | 12 => 7 | 13 => 0 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => 2 | 18 => 0 | 19 => 0 | 20 => 0 | 21 => 0 | _ => 9))
  let coords (p:(Fin 5)→ℚ):(Fin 5)→ℚ:=(fun i => match i.val with | 0 => (8)*p 4 | 1 => (4)*p 3+(-4)*p 4 | 2 => (-3)*p 0+(3)*p 1+(3)*p 2+(-3)*p 3+(-3)*p 4 | 3 => (4)*p 0+(-4)*p 1 | _ => (2)*p 1+(-2)*p 2)
  have cert : (∀i c,0≤V i c) ∧ (∀u,k u∉A u) ∧ (∀i u,0≤R i u) ∧
   (∀u j,0≤rem (A u) (V j)) ∧ (∀u j,rem (A u) (V j)≤V j (k u)) ∧ (∀i,0<∑u,R i u*V i (k u)) ∧
   (∀i j c d,c≠d→5*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
   ≤(∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))) := by
   dsimp only [V,A,k,R,rem,ec]
   decide +kernel
  have ha(i:(Fin 5)):0≤coords p i:=by fin_cases i <;> norm_num [coords] <;> linarith
  have one:∑i,coords p i=1:=by norm_num [coords,Fin.sum_univ_five];linarith
  have comp:(fun c=>∑j,coords p j*V j c)=p:=by
    funext c;fin_cases c
    · change (∑j,coords p j*V j 0)=p 0;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 1)=p 1;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 2)=p 2;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 3)=p 3;norm_num [coords,V,Fin.sum_univ_five];linarith
    · change (∑j,coords p j*V j 4)=p 4;norm_num [coords,V,Fin.sum_univ_five];linarith
  obtain ⟨vn,away,rn,bot,top,diag,bound⟩:=cert
  have ans:=interp (coords p) ha one V vn A k away R rn bot top diag bound
  rwa[comp]at ans
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem unsort :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→5*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let SortedCover:Prop:=∀p:(Fin 5)→ℚ,(∀c,0≤p c)→(∑c,p c)=1→Antitone p→Admits p
 ∀ (cv:SortedCover)(p:(Fin 5)→ℚ)(pn:∀c,0≤p c)(one:∑c,p c=1), Admits p:=by
 intro Good Admits SortedCover
 have aux (cv:SortedCover)(p:(Fin 5)→ℚ)(pn:∀c,0≤p c)(one:∑c,p c=1) : Admits p := by
  let s:=Tuple.sort (fun i=> -(p i))
  have D:Antitone (p ∘ s):=by
    intro i j h
    have L:-(p (s i))≤ -(p (s j)):=Tuple.monotone_sort (fun k=> -(p k)) h
    exact neg_le_neg_iff.mp L
  have T:(∑c,p (s c))=1:=(Equiv.sum_comp s p).trans one
  exact perm p s (cv (p ∘ s) (fun c=>pn (s c)) T D)
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem groups {V:Type}[Fintype V][DecidableEq V](c:V→(Fin 5))(x:(Fin 5)→ℚ):
 (∑v,x (c v))=∑i,x i*(#((univ:Finset V).filter (fun v=>c v=i)):ℚ):=by
 rw[←sum_fiberwise_of_maps_to (g:=c) (t:=(univ:Finset (Fin 5))) (fun _ _=>mem_univ _)]
 apply sum_congr rfl;intro i _
 have :(∑v∈(univ:Finset V).filter (fun v=>c v=i),x (c v))=∑_v∈(univ:Finset V).filter (fun v=>c v=i),x i:=
   sum_congr rfl fun v hv=>by rw[(mem_filter.mp hv).2]
 rw[this,sum_const,nsmul_eq_mul,mul_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem realise :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→5*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let SortedCover:Prop:=∀p:(Fin 5)→ℚ,(∀c,0≤p c)→(∑c,p c)=1→Antitone p→Admits p
 let Actual {T V:Type}[Fintype T][Fintype V](color:V→(Fin 5))(w:T→ℚ)(x:T→(Fin 5)→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → (Fintype.card V:ℚ)/2≤∑v,x t (color v)) ∧ (∀c d,c≠d→5*(∑t,w t*(x t c*x t d))≤∑t,w t)
 ∀ {V:Type}[Fintype V][DecidableEq V](color:V→(Fin 5))(cv:SortedCover), ∃ (T:Type)(f:Fintype T)(w:T→ℚ)(x:T→(Fin 5)→ℚ),@Actual T V f _ color w x:=by
 intro Good Admits SortedCover Actual
 have aux {V:Type}[Fintype V][DecidableEq V](color:V→(Fin 5))(cv:SortedCover) : ∃ (T:Type)(f:Fintype T)(w:T→ℚ)(x:T→(Fin 5)→ℚ),@Actual T V f _ color w x := by
  by_cases zero:Fintype.card V=0
  · refine ⟨Unit,(inferInstance:Fintype Unit),(fun _=>1),(fun _ _=>0),?_⟩
    simp[Actual,zero]
  let N:ℚ:=Fintype.card V
  have hN:0<N:=by dsimp[N];exact_mod_cast Nat.pos_of_ne_zero zero
  let f (i:(Fin 5)):ℚ:=#((univ:Finset V).filter (fun v=>color v=i))
  let p(i:(Fin 5)):ℚ:=f i/N
  have ft:(∑i,f i)=N:=by
    have z:=groups color (fun _=>1)
    simp only[sum_const,card_univ,nsmul_eq_mul,mul_one,one_mul]at z
    exact z.symm
  have tot:(∑i,p i)=1:=by simp only[p,←sum_div,ft,div_self hN.ne']
  have pn(i:(Fin 5)):0≤p i:=div_nonneg (by dsimp[f];positivity) hN.le
  obtain ⟨T,ftype,w,x,nt,np,box,mass,pair⟩:=unsort cv p pn tot
  let _ :Fintype T:=ftype
  refine ⟨T,ftype,w,x,nt,np,box,?_,pair⟩
  intro t ht
  have eq:N*(∑i,p i*x t i)=∑v,x t (color v):=by
    rw[groups color (x t),mul_sum];apply sum_congr rfl;intro i _
    change N*(f i/N*x t i)=x t i*f i;field_simp
  rw[←eq]
  change N/2≤N*(∑i,p i*x t i)
  nlinarith only[mul_nonneg hN.le (sub_nonneg.mpr (mass t ht))]
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem sorted :
 let Good {T C:Type} [Fintype T] [Fintype C] (p:C→ℚ) (w:T→ℚ) (x:T→C→ℚ):Prop:=
  (∀t,0≤w t) ∧ (0<∑t,w t) ∧ (∀t c,0≤x t c ∧ x t c≤1) ∧
  (∀t,0<w t → 1/2≤∑c,p c*x t c) ∧ (∀c d,c≠d→5*(∑t,w t*(x t c*x t d))≤∑t,w t)
 let Admits {C:Type} [Fintype C] (p:C→ℚ):Prop:=
  ∃ (T:Type) (f:Fintype T) (w:T→ℚ) (x:T→C→ℚ),@Good T C f _ p w x
 let SortedCover:Prop:=∀p:(Fin 5)→ℚ,(∀c,0≤p c)→(∑c,p c)=1→Antitone p→Admits p
 SortedCover:=by
 intro Good Admits SortedCover
 have aux  : SortedCover := by
  intro p pn hp ant
  have tot:p 0+p 1+p 2+p 3+p 4=1:=by simpa only[Fin.sum_univ_five]using hp
  have d1:p 1≤p 0:=ant (by decide : (0:(Fin 5))≤1)
  have d2:p 2≤p 1:=ant (by decide : (1:(Fin 5))≤2)
  have d3:p 3≤p 2:=ant (by decide : (2:(Fin 5))≤3)
  have d4:p 4≤p 3:=ant (by decide : (3:(Fin 5))≤4)
  by_cases h:1/2≤p 0
  · exact large p 0 h
  have cap:p 0≤1/2:=(lt_of_not_ge h).le
  by_cases initial:p 0+p 1≤1/2
  · exact chartCentral p tot d1 d2 d3 d4 (pn 4) initial
  by_cases tri:1/2≤p 1+p 2
  · exact chartTriangle p tot cap d1 d2 d3 d4 (pn 4) tri
  have light:p 1+p 2≤1/2:=(lt_of_not_ge tri).le
  by_cases s4:1/2≤p 0+p 4
  · exact chartStar4 p tot cap d1 d2 d3 d4 (pn 4) s4 light
  by_cases s3:1/2≤p 0+p 3
  · exact chartStar3 p tot cap d1 d2 d3 d4 (pn 4) s3 light (lt_of_not_ge s4).le
  by_cases s2:1/2≤p 0+p 2
  · exact chartStar2 p tot cap d1 d2 d3 d4 (pn 4) s2 light (lt_of_not_ge s3).le
  exact chartStar1 p tot cap d1 d2 d3 d4 (pn 4) (lt_of_not_ge initial).le light (lt_of_not_ge s2).le
 exact @aux

end SharpParts
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 100000 in
/-- A sharp colour theorem: no triangle, density or equality-of-fibres assumption. The
local tables do not define additional submission propositions or new graph parameters. -/
theorem five_colour_sparse_half {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (color:V→Fin 5)(proper:∀u v,G.Adj u v→color u≠color v):
 ∃S:Set V,S.ncard=Fintype.card V/2 ∧ 5*(G.induce S).edgeSet.ncard≤G.edgeSet.ncard:=by
 obtain ⟨T,ft,w,x,nt,np,box,mass,edge⟩:=SharpParts.realise color SharpParts.sorted
 let _ :Fintype T:=ft
 exact FifthMixture.sparse G color proper w x nt np box mass edge

/-- Non-five-colourable case, with a universal pentagonal discrepancy obstruction even for
improper or unbalanced role assignments. -/
def H1 : Prop := ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → Fintype.card V^2<12*G.edgeSet.ncard → 20*G.edgeSet.ncard≤3*Fintype.card V^2 →
    (∀I:Set V,G.IsIndepSet I → 5*I.ncard<2*Fintype.card V) →
    (¬ (∃ c:V→Fin 5,∀u v,G.Adj u v → c u≠c v)) → (∀ (b:V→Fin 5)(t:ℚ)(m:ℕ), 0≤t → t≤1 →
       (∀j:Fin 5,m≤(univ.filter (fun v=>b v=j)).card) →
       (Fintype.card V:ℚ)≤2*t*(Fintype.card V:ℚ)+5*(1-t)*(m:ℚ) →
       20*(Fintype.card V:ℚ)^2 <25*(∑u:V,∑v:V,if G.Adj u v then
           (1-t)^2*(if b u=b v then 9 else if b u+1=b v ∨ b v+1=b u then 6 else 2)+20*t else 0)) → ∃ S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤Fintype.card V^2

/-- The properly five-colourable case, now strictly above the one-tenth edge-density threshold and
with all orderings and all allowed partial uniform fills obstructed. -/
def H2 : Prop := ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → Fintype.card V^2<12*G.edgeSet.ncard → 20*G.edgeSet.ncard≤3*Fintype.card V^2 →
    (∀I:Set V,G.IsIndepSet I → 5*I.ncard<2*Fintype.card V) →
    (∃ c:V→Fin 5,∀u v,G.Adj u v → c u≠c v) → Fintype.card V^2<10*G.edgeSet.ncard → (∀ (b:V→Fin 5)(t:ℚ)(m:ℕ), 0≤t → t≤1 →
       (∀j:Fin 5,m≤(univ.filter (fun v=>b v=j)).card) →
       (Fintype.card V:ℚ)≤2*t*(Fintype.card V:ℚ)+5*(1-t)*(m:ℚ) →
       20*(Fintype.card V:ℚ)^2 <25*(∑u:V,∑v:V,if G.Adj u v then
           (1-t)^2*(if b u=b v then 9 else if b u+1=b v ∨ b v+1=b u then 6 else 2)+20*t else 0)) → ∃ S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤Fintype.card V^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1.H2 := by
  classical
  intro hn he V _ G tri lo hi alpha
  by_contra fail
  have barrier : ∀ (b:V→Fin 5)(t:ℚ)(m:ℕ), 0≤t → t≤1 →
       (∀j:Fin 5,m≤(univ.filter (fun v=>b v=j)).card) →
       (Fintype.card V:ℚ)≤2*t*(Fintype.card V:ℚ)+5*(1-t)*(m:ℚ) →
       20*(Fintype.card V:ℚ)^2 <25*(∑u:V,∑v:V,if G.Adj u v then
           (1-t)^2*(if b u=b v then 9 else if b u+1=b v ∨ b v+1=b u then 6 else 2)+20*t else 0) := by
    intro b t m ht ht' hm hmass
    apply lt_of_not_ge;intro budget
    exact fail (rotation G b t m ⟨ht,ht'⟩ hm hmass budget)
  by_cases eq5 : ∃ c:V→Fin 5,∀u v,G.Adj u v → c u≠c v
  · have den : Fintype.card V^2<10*G.edgeSet.ncard:=by
      apply lt_of_not_ge;intro small
      obtain ⟨c,hc⟩:=eq5
      obtain ⟨S,hs,he⟩:=five_colour_sparse_half G c hc
      exact fail ⟨S, by omega, by omega⟩
    exact fail (he V G tri lo hi alpha eq5 den barrier)
  · exact fail (hn V G tri lo hi alpha eq5 barrier)
end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2
