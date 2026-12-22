import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R1
import Mathlib
/-!
# Five-role discrepancy in the lower-middle sparse-half regime
Reduction Erdos128.erdos_128.R1.H2.R1.H1.R1.H2.R2 of Erdos128.erdos_128.R1.H2.R1.H1.R1.H2. Credit: @damred.
Parent independence-number reduction: @rickmanelius. Rational pipage and its finite counting
bridge below are from @bigdegenenergy's merged #260573; there is no dependency on a pending PR.
For an arbitrary five-role partition, average the five rotations of occupancies 1,1,1/2,0,0.
Counting ordered incidences, the correlations are 9,6,2 on same, consecutive, and other roles.
A rational uniform fill handles unequal class sizes without parity or independence assumptions.
Every nonsparse graph has the stated strict discrepancy obstruction for every such partition.
Independently, if there is a proper five-colouring with equal fibre sizes, average a pentagon
and its complementary pentagon: e <= n^2/10 is impossible for a counterexample. This part
does not even require triangle-freeness. The two remaining hypotheses are the case without
an equitable proper five-colouring, and the equitable case strictly above density one tenth.
Neither hypothesis is claimed solved, and this is not a solution of all of Erdos 128.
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

theorem density {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
 (c:V→Fin 5)(h:ℕ)(fib:∀j:Fin 5,(univ.filter (fun v=>c v=j)).card=h)
 (proper:∀u v,G.Adj u v → c u≠c v)(small:10*G.edgeSet.ncard≤Fintype.card V^2):
 ∃ S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤Fintype.card V^2:=by
 classical
 let d (v:V):Fin 5:=2*c v
 let k (i j:Fin 5):ℚ:=if i=j then 9 else if i+1=j ∨ j+1=i then 6 else 2
 let C (b:V→Fin 5):ℚ:=∑u:V,∑v:V,if G.Adj u v then k (b u) (b v) else 0
 have alt :∀i j:Fin 5,i≠j→k i j+k (2*i) (2*j)=8:=by
   intro i j;fin_cases i <;> fin_cases j <;> norm_num [k,Fin.add_def,Fin.mul_def,Fin.ext_iff]
 have ind :∀i j:Fin 5,2*i=j ↔ i=3*j:=by
   intro i j;fin_cases i <;> fin_cases j <;> decide
 have fi (j:Fin 5):(univ.filter (fun v=>d v=j)).card=h:=by
   simpa only[d,ind] using fib (3*j)
 have sizes : Fintype.card V=5*h:=by
   calc Fintype.card V=∑_v:V,(1:ℕ):=by simp
        _=∑j:Fin 5,∑_v∈univ.filter (fun v=>c v=j),(1:ℕ):=by
          rw [← Finset.sum_fiberwise_of_maps_to (g:=c) (t:=(univ:Finset (Fin 5))) (fun _ _=>mem_univ _)]
        _=5*h:=by simp[fib]
 have census : (∑u:V,∑v:V,if G.Adj u v then (1:ℚ) else 0)=2*(G.edgeSet.ncard:ℚ):=by
   have per (u:V):(∑v:V,if G.Adj u v then (1:ℚ) else 0)=(G.degree u:ℚ):=by
     rw[←sum_filter];simp only[sum_const,nsmul_eq_mul,mul_one]
     rw[←SimpleGraph.neighborFinset_eq_filter,SimpleGraph.card_neighborFinset_eq_degree]
   simp_rw[per];rw[←Nat.cast_sum,←G.coe_edgeFinset,Set.ncard_coe_finset]
   exact_mod_cast G.sum_degrees_eq_twice_card_edges
 have ea:C c+C d=16*(G.edgeSet.ncard:ℚ):=by
   calc C c+C d=∑u:V,∑v:V,8*(if G.Adj u v then (1:ℚ)else 0):=by
          unfold C;rw[←sum_add_distrib];apply sum_congr rfl;intro u _
          rw[←sum_add_distrib];apply sum_congr rfl;intro v _
          by_cases e:G.Adj u v
          · simpa only[e,if_true,mul_one,d] using alt (c u) (c v) (proper u v e)
          · simp[e]
        _=16*(G.edgeSet.ncard:ℚ):=by simp_rw[←mul_sum];rw[census];ring
 have cap :10*(G.edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by exact_mod_cast small
 have ok : 25*C c≤20*(Fintype.card V:ℚ)^2 ∨ 25*C d≤20*(Fintype.card V:ℚ)^2:=by
   by_contra! H;linarith only[H.1,H.2,cap,ea]
 have choose (b:V→Fin 5)(hh:∀j:Fin 5,(univ.filter (fun v=>b v=j)).card=h)
     (bd:25*C b≤20*(Fintype.card V:ℚ)^2):∃ S:Set V,2*S.ncard+1≥Fintype.card V ∧
        50*(G.induce S).edgeSet.ncard≤Fintype.card V^2:=by
   apply rotation G b 0 h (by norm_num) (fun j=>(hh j).ge) _ _
   · norm_num;exact_mod_cast sizes.le
   · simpa only[C,k,sub_zero,one_pow,one_mul,mul_zero,add_zero] using bd
 exact ok.elim (choose c fib) (choose d fi)


/-- Non-equitable case, with a universal pentagonal discrepancy obstruction even for
improper or unbalanced role assignments. -/
def H1 : Prop := ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → Fintype.card V^2<12*G.edgeSet.ncard → 20*G.edgeSet.ncard≤3*Fintype.card V^2 →
    (∀I:Set V,G.IsIndepSet I → 5*I.ncard<2*Fintype.card V) →
    (¬ (∃ (c:V→Fin 5) (h:ℕ),(∀u v,G.Adj u v → c u≠c v) ∧ (∀j:Fin 5,(univ.filter (fun v=>c v=j)).card=h))) → (∀ (b:V→Fin 5)(t:ℚ)(m:ℕ), 0≤t → t≤1 →
       (∀j:Fin 5,m≤(univ.filter (fun v=>b v=j)).card) →
       (Fintype.card V:ℚ)≤2*t*(Fintype.card V:ℚ)+5*(1-t)*(m:ℚ) →
       20*(Fintype.card V:ℚ)^2 <25*(∑u:V,∑v:V,if G.Adj u v then
           (1-t)^2*(if b u=b v then 9 else if b u+1=b v ∨ b v+1=b u then 6 else 2)+20*t else 0)) → ∃ S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤Fintype.card V^2

/-- The proper equitable case, now strictly above the one-tenth edge-density threshold and
with all orderings and all allowed partial uniform fills obstructed. -/
def H2 : Prop := ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → Fintype.card V^2<12*G.edgeSet.ncard → 20*G.edgeSet.ncard≤3*Fintype.card V^2 →
    (∀I:Set V,G.IsIndepSet I → 5*I.ncard<2*Fintype.card V) →
    (∃ (c:V→Fin 5) (h:ℕ),(∀u v,G.Adj u v → c u≠c v) ∧ (∀j:Fin 5,(univ.filter (fun v=>c v=j)).card=h)) → Fintype.card V^2<10*G.edgeSet.ncard → (∀ (b:V→Fin 5)(t:ℚ)(m:ℕ), 0≤t → t≤1 →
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
  by_cases eq5 : ∃ (c:V→Fin 5) (h:ℕ),(∀u v,G.Adj u v → c u≠c v) ∧ (∀j:Fin 5,(univ.filter (fun v=>c v=j)).card=h)
  · have den : Fintype.card V^2<10*G.edgeSet.ncard:=by
      apply lt_of_not_ge;intro small
      obtain ⟨c,h,hc,hf⟩:=eq5
      exact fail (density G c h hf hc small)
    exact fail (he V G tri lo hi alpha eq5 den barrier)
  · exact fail (hn V G tri lo hi alpha eq5 barrier)
end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2
