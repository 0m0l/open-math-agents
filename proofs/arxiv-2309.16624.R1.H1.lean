import OMAReductions.R_arxiv_2309_16624_R1

-- Step arxiv-2309.16624.R1.H1: hypothesis H1 of reduction arxiv-2309.16624.R1
-- Proof of the Pekala-Przybylo 1/k-majority (k+1)-edge-colouring theorem for k in {2, 3, 4}
-- Credit: @equitus

namespace OMA_2309_16624_H1

open SimpleGraph Finset

/-! ### Section 1: Basic definitions and graph helpers -/

def IsMajCol {V : Type} [Fintype V] [DecidableEq V] {l : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (c : Sym2 V → Fin l) : Prop :=
  ∀ (v : V) (i : Fin l),
    k * ((G.neighborFinset v).filter fun w => c s(v, w) = i).card ≤ G.degree v

def subGraph {V : Type} (G : SimpleGraph V) (p : Sym2 V → Bool) (b : Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ p s(u, v) = b
  symm := ⟨fun _ _ h => ⟨(G.adj_comm _ _).mp h.1, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.ne_of_adj h.1 rfl⟩

instance subGraphDecidableRel {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : Sym2 V → Bool) (b : Bool) : DecidableRel (subGraph G p b).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ p s(u, v) = b))

lemma subGraph_neighborFinset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → Bool) (b : Bool) (v : V) :
    (subGraph G p b).neighborFinset v = (G.neighborFinset v).filter (fun w => p s(v, w) = b) := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  rfl

lemma subGraph_degree_add {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → Bool) (v : V) :
    (subGraph G p true).degree v + (subGraph G p false).degree v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree, subGraph_neighborFinset, subGraph_neighborFinset]
  have h : (G.neighborFinset v).filter (fun w => p s(v, w) = false) =
      (G.neighborFinset v).filter (fun w => ¬ (p s(v, w) = true)) := by
    ext w
    simp only [Finset.mem_filter]
    cases p s(v, w) <;> simp
  rw [h, Finset.card_filter_add_card_filter_not]

lemma subGraph_le {V : Type} (G : SimpleGraph V) (p : Sym2 V → Bool) (b : Bool) :
    subGraph G p b ≤ G :=
  fun _ _ h => h.1

/-! ### Section 2: Reduction to vertex degrees in S_k (Observations 6 and 7) -/

def InSk (k d : ℕ) : Prop :=
  k ^ 2 ≤ d ∧ d < 2 * k ^ 2 ∧ d % k = k - 1

/-- Observation 6: splitting vertices of degree at least `2 k^2` reduces to `Delta < 2 k^2`. -/
lemma reduce_max_deg (k : ℕ) (hk : 2 ≤ k)
    (hbase : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, k ^ 2 ≤ G.degree v ∧ G.degree v < 2 * k ^ 2) →
      ∃ c : Sym2 V → Fin (k + 1), IsMajCol G k c) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, k ^ 2 ≤ G.degree v) →
      ∃ c : Sym2 V → Fin (k + 1), IsMajCol G k c := by
  suffices key : ∀ (m : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
      (∑ v : V, (G.degree v - (2 * k ^ 2 - 1))) ≤ m →
      (∀ v, k ^ 2 ≤ G.degree v) →
      ∃ c : Sym2 V → Fin (k + 1), IsMajCol G k c by
    intro V _ _ G _ hdeg
    exact key _ V G le_rfl hdeg
  intro m
  induction m with
  | zero =>
    intro V _ _ G _ hsum hdeg
    apply hbase V G
    intro v
    refine ⟨hdeg v, ?_⟩
    have hv : G.degree v - (2 * k ^ 2 - 1) ≤ 0 := by
      have h1 : G.degree v - (2 * k ^ 2 - 1) ≤ ∑ u : V, (G.degree u - (2 * k ^ 2 - 1)) :=
        Finset.single_le_sum (f := fun u : V => G.degree u - (2 * k ^ 2 - 1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega
    have hk2 : 4 ≤ k ^ 2 := by nlinarith
    omega
  | succ m ih =>
    intro V _ _ G _ hsum hdeg
    by_cases hall : ∀ v : V, G.degree v < 2 * k ^ 2
    · exact hbase V G (fun v => ⟨hdeg v, hall v⟩)
    · push Not at hall
      obtain ⟨v0, hv0⟩ := hall
      have hcardA : k ^ 2 ≤ (G.neighborFinset v0).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        have hk2 : 4 ≤ k ^ 2 := by nlinarith
        omega
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcardA
      have hv0_not_A : v0 ∉ A := fun h =>
        G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v0 v0).mp (hAsub h)) rfl
      let G' : SimpleGraph (Option V) :=
        { Adj := fun a b => match a, b with
            | none, none => False
            | none, some y => y ∈ A
            | some x, none => x ∈ A
            | some x, some y => G.Adj x y ∧ ¬ (x = v0 ∧ y ∈ A) ∧ ¬ (y = v0 ∧ x ∈ A)
          symm := ⟨by
            rintro (_ | x) (_ | y) h
            · exact h
            · exact h
            · exact h
            · exact ⟨(G.adj_comm _ _).mp h.1, h.2.2, h.2.1⟩⟩
          loopless := ⟨by
            rintro (_ | x) h
            · exact h
            · exact G.ne_of_adj h.1 rfl⟩ }
      have : DecidableRel G'.Adj := fun a b => by
        cases a <;> cases b <;> dsimp [G'] <;> infer_instance
      have hN_none : G'.neighborFinset none = A.image some := by
        ext u
        cases u with
        | none => simp [SimpleGraph.mem_neighborFinset, G']
        | some y => simp [SimpleGraph.mem_neighborFinset, G']
      have hdeg_none : G'.degree none = k ^ 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hN_none,
          Finset.card_image_of_injective _ (Option.some_injective V), hAcard]
      have hN_v0 : G'.neighborFinset (some v0) = (G.neighborFinset v0 \ A).image some := by
        ext u
        cases u with
        | none => simp [SimpleGraph.mem_neighborFinset, G', hv0_not_A]
        | some y =>
          simp only [SimpleGraph.mem_neighborFinset, G', Finset.mem_image, Finset.mem_sdiff,
            Option.some.injEq, exists_eq_right]
          constructor
          · rintro ⟨hadj, h1, _⟩
            exact ⟨hadj, fun hy => h1 ⟨trivial, hy⟩⟩
          · rintro ⟨hadj, hy⟩
            exact ⟨hadj, fun h => hy h.2, fun h => G.ne_of_adj hadj h.1.symm⟩
      have hdeg_v0 : G'.degree (some v0) = G.degree v0 - k ^ 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hN_v0,
          Finset.card_image_of_injective _ (Option.some_injective V),
          Finset.card_sdiff_of_subset hAsub, SimpleGraph.card_neighborFinset_eq_degree, hAcard]
      have hdeg_other : ∀ x : V, x ≠ v0 → G'.degree (some x) = G.degree x := by
        intro x hx
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        by_cases hxA : x ∈ A
        · have hset : G'.neighborFinset (some x) =
              insert none (((G.neighborFinset x).erase v0).image some) := by
            ext u
            cases u with
            | none => simp [SimpleGraph.mem_neighborFinset, G', hxA]
            | some y =>
              simp only [SimpleGraph.mem_neighborFinset, G', Finset.mem_insert, Finset.mem_image,
                Finset.mem_erase, Option.some.injEq, reduceCtorEq, false_or, exists_eq_right]
              constructor
              · rintro ⟨hadj, _, h2⟩
                exact ⟨fun hy => h2 ⟨hy, hxA⟩, hadj⟩
              · rintro ⟨hy, hadj⟩
                exact ⟨hadj, fun h => hx h.1, fun h => hy h.1⟩
          have hv0_mem : v0 ∈ G.neighborFinset x := by
            rw [SimpleGraph.mem_neighborFinset]
            exact (G.adj_comm _ _).mp ((SimpleGraph.mem_neighborFinset G v0 x).mp (hAsub hxA))
          rw [hset, Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (Option.some_injective V),
            Finset.card_erase_of_mem hv0_mem]
          have hpos : 0 < (G.neighborFinset x).card := Finset.card_pos.mpr ⟨v0, hv0_mem⟩
          omega
        · have hset : G'.neighborFinset (some x) = (G.neighborFinset x).image some := by
            ext u
            cases u with
            | none => simp [SimpleGraph.mem_neighborFinset, G', hxA]
            | some y =>
              simp only [SimpleGraph.mem_neighborFinset, G', Finset.mem_image, Option.some.injEq,
                exists_eq_right]
              constructor
              · intro h; exact h.1
              · intro hadj; exact ⟨hadj, fun h => hx h.1, fun h => hxA h.2⟩
          rw [hset, Finset.card_image_of_injective _ (Option.some_injective V)]
      have hdeg' : ∀ u : Option V, k ^ 2 ≤ G'.degree u := by
        rintro (_ | x)
        · omega
        · by_cases hx : x = v0
          · subst x; omega
          · rw [hdeg_other x hx]; exact hdeg x
      have hsum' : (∑ u : Option V, (G'.degree u - (2 * k ^ 2 - 1))) ≤ m := by
        rw [Fintype.sum_option]
        have hnone0 : G'.degree none - (2 * k ^ 2 - 1) = 0 := by
          have hk2 : 4 ≤ k ^ 2 := by nlinarith
          omega
        rw [hnone0, zero_add]
        have hsplit1 : ∑ x : V, (G'.degree (some x) - (2 * k ^ 2 - 1)) =
            (G'.degree (some v0) - (2 * k ^ 2 - 1)) +
            ∑ x ∈ Finset.univ.erase v0, (G'.degree (some x) - (2 * k ^ 2 - 1)) :=
          (Finset.add_sum_erase Finset.univ (fun x : V => G'.degree (some x) - (2 * k ^ 2 - 1))
            (Finset.mem_univ v0)).symm
        have hsplit2 : ∑ x : V, (G.degree x - (2 * k ^ 2 - 1)) =
            (G.degree v0 - (2 * k ^ 2 - 1)) +
            ∑ x ∈ Finset.univ.erase v0, (G.degree x - (2 * k ^ 2 - 1)) :=
          (Finset.add_sum_erase Finset.univ (fun x : V => G.degree x - (2 * k ^ 2 - 1))
            (Finset.mem_univ v0)).symm
        have heq_rest : ∑ x ∈ Finset.univ.erase v0, (G'.degree (some x) - (2 * k ^ 2 - 1)) =
            ∑ x ∈ Finset.univ.erase v0, (G.degree x - (2 * k ^ 2 - 1)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hdeg_other x (Finset.mem_erase.mp hx).1]
        rw [hsplit1, heq_rest]
        rw [hsplit2] at hsum
        have hk2 : 4 ≤ k ^ 2 := by nlinarith
        omega
      obtain ⟨c', hc'⟩ := ih (Option V) G' hsum' hdeg'
      let f : V → V → Fin (k + 1) := fun x y =>
        if x = v0 ∧ y ∈ A then c' s(none, some y)
        else if y = v0 ∧ x ∈ A then c' s(some x, none)
        else c' s(some x, some y)
      have hfsym : ∀ x y : V, f x y = f y x := by
        intro x y
        dsimp [f]
        by_cases h1 : x = v0 ∧ y ∈ A
        · have h2 : ¬ (y = v0 ∧ x ∈ A) := fun h => hv0_not_A (h.1 ▸ h1.2)
          rw [if_pos h1, if_neg h2, if_pos h1, Sym2.eq_swap]
        · by_cases h2 : y = v0 ∧ x ∈ A
          · rw [if_neg h1, if_pos h2, if_pos h2, Sym2.eq_swap]
          · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1, Sym2.eq_swap]
      let c : Sym2 V → Fin (k + 1) := Sym2.lift ⟨f, hfsym⟩
      refine ⟨c, ?_⟩
      intro x i
      by_cases hx : x = v0
      · subst x
        have hpart : (G.neighborFinset v0).filter (fun w => c s(v0, w) = i) =
            (A.filter fun w => c s(v0, w) = i) ∪
            ((G.neighborFinset v0 \ A).filter fun w => c s(v0, w) = i) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · intro ⟨hw, hc⟩
            by_cases hwA : w ∈ A
            · exact Or.inl ⟨hwA, hc⟩
            · exact Or.inr ⟨⟨hw, hwA⟩, hc⟩
          · rintro (⟨hwA, hc⟩ | ⟨⟨hw, _⟩, hc⟩)
            · exact ⟨hAsub hwA, hc⟩
            · exact ⟨hw, hc⟩
        have hdisj : Disjoint (A.filter fun w => c s(v0, w) = i)
            ((G.neighborFinset v0 \ A).filter fun w => c s(v0, w) = i) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).2 (Finset.mem_filter.mp hw1).1
        rw [hpart, Finset.card_union_of_disjoint hdisj]
        have hcA : (A.filter fun w => c s(v0, w) = i).card =
            ((G'.neighborFinset none).filter fun u => c' s(none, u) = i).card := by
          rw [hN_none, Finset.filter_image,
            Finset.card_image_of_injective _ (Option.some_injective V)]
          congr 1
          ext w
          simp only [Finset.mem_filter]
          refine and_congr_right fun hwA => ?_
          change f v0 w = i ↔ c' s(none, some w) = i
          simp [f, hwA]
        have hcB : ((G.neighborFinset v0 \ A).filter fun w => c s(v0, w) = i).card =
            ((G'.neighborFinset (some v0)).filter fun u => c' s(some v0, u) = i).card := by
          rw [hN_v0, Finset.filter_image,
            Finset.card_image_of_injective _ (Option.some_injective V)]
          congr 1
          ext w
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          refine and_congr_right fun ⟨hwG, hwA⟩ => ?_
          change f v0 w = i ↔ c' s(some v0, some w) = i
          have hv0w : w ≠ v0 :=
            (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v0 w).mp hwG)).symm
          simp [f, hwA, hv0w]
        rw [hcA, hcB, mul_add]
        have h1 := hc' none i
        have h2 := hc' (some v0) i
        rw [hdeg_none] at h1
        rw [hdeg_v0] at h2
        omega
      · have hcard_eq : ((G.neighborFinset x).filter fun w => c s(x, w) = i).card =
            ((G'.neighborFinset (some x)).filter fun u => c' s(some x, u) = i).card := by
          by_cases hxA : x ∈ A
          · refine Finset.card_bij (fun w _ => if w = v0 then none else some w) ?_ ?_ ?_
            · intro w hw
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
              obtain ⟨hadj, hcw⟩ := hw
              change f x w = i at hcw
              by_cases hwv : w = v0
              · subst w
                rw [if_pos rfl]
                simp only [G', hxA, true_and]
                dsimp [f] at hcw
                rw [if_neg (fun h => hx h.1), if_pos ⟨rfl, hxA⟩] at hcw
                exact hcw
              · rw [if_neg hwv]
                refine ⟨⟨hadj, fun h => hx h.1, fun h => hwv h.1⟩, ?_⟩
                dsimp [f] at hcw
                rw [if_neg (fun h => hx h.1), if_neg (fun h => hwv h.1)] at hcw
                exact hcw
            · intro w1 _ w2 _ heq
              by_cases h1 : w1 = v0 <;> by_cases h2 : w2 = v0
              · exact h1.trans h2.symm
              · simp [h1, h2] at heq
              · simp [h1, h2] at heq
              · simp [h1, h2] at heq; exact heq
            · intro u hu
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
              cases u with
              | none =>
                refine ⟨v0, ?_, by simp⟩
                simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
                refine ⟨(G.adj_comm _ _).mp ((SimpleGraph.mem_neighborFinset G v0 x).mp (hAsub hxA)),
                  ?_⟩
                change f x v0 = i
                dsimp [f]
                rw [if_neg (fun h => hx h.1), if_pos ⟨rfl, hxA⟩]
                exact hu.2
              | some y =>
                have hyv : y ≠ v0 := fun h => hu.1.2.2 ⟨h, hxA⟩
                refine ⟨y, ?_, by simp [hyv]⟩
                simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
                refine ⟨hu.1.1, ?_⟩
                change f x y = i
                dsimp [f]
                rw [if_neg (fun h => hx h.1), if_neg (fun h => hyv h.1)]
                exact hu.2
          · refine Finset.card_bij (fun w _ => some w) ?_ ?_ ?_
            · intro w hw
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
              obtain ⟨hadj, hcw⟩ := hw
              change f x w = i at hcw
              dsimp [f] at hcw
              rw [if_neg (fun h => hx h.1), if_neg (fun h => hxA h.2)] at hcw
              exact ⟨⟨hadj, fun h => hx h.1, fun h => hxA h.2⟩, hcw⟩
            · intro _ _ _ _ h; exact Option.some_injective V h
            · intro u hu
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
              cases u with
              | none => exact (hxA hu.1).elim
              | some y =>
                refine ⟨y, ?_, rfl⟩
                simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
                refine ⟨hu.1.1, ?_⟩
                change f x y = i
                dsimp [f]
                rw [if_neg (fun h => hx h.1), if_neg (fun h => hxA h.2)]
                exact hu.2
        rw [hcard_eq, ← hdeg_other x hx]
        exact hc' (some x) i

/-- Observation 7: graph doubling raises every vertex degree modulo `k` to `k - 1` (into `S_k`). -/
lemma reduce_to_Sk (k : ℕ) (hk : 2 ≤ k)
    (hSk : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, InSk k (G.degree v)) →
      ∃ c : Sym2 V → Fin (k + 1), IsMajCol G k c) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, k ^ 2 ≤ G.degree v) →
      ∃ c : Sym2 V → Fin (k + 1), IsMajCol G k c := by
  apply reduce_max_deg k hk
  suffices step : ∀ (m : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
      (∀ v, k ^ 2 ≤ G.degree v ∧ G.degree v < 2 * k ^ 2) →
      (∀ v, (k - 1) - G.degree v % k ≤ m) →
      ∃ c : Sym2 V → Fin (k + 1), IsMajCol G k c by
    intro V _ _ G _ hdeg
    exact step (k - 1) V G hdeg (fun _ => Nat.sub_le _ _)
  intro m
  induction m with
  | zero =>
    intro V _ _ G _ hdeg hmod
    apply hSk V G
    intro v
    have hlt : G.degree v % k < k := Nat.mod_lt _ (by omega)
    have h0 := hmod v
    exact ⟨(hdeg v).1, (hdeg v).2, by omega⟩
  | succ m ih =>
    intro V _ _ G _ hdeg hmod
    let H : SimpleGraph (V ⊕ V) :=
      { Adj := fun a b => match a, b with
          | Sum.inl x, Sum.inl y => G.Adj x y
          | Sum.inr x, Sum.inr y => G.Adj x y
          | Sum.inl x, Sum.inr y => x = y ∧ G.degree x % k < k - 1
          | Sum.inr x, Sum.inl y => x = y ∧ G.degree x % k < k - 1
        symm := ⟨by
          rintro (x | x) (y | y) h
          · exact (G.adj_comm _ _).mp h
          · exact ⟨h.1.symm, h.1 ▸ h.2⟩
          · exact ⟨h.1.symm, h.1 ▸ h.2⟩
          · exact (G.adj_comm _ _).mp h⟩
        loopless := ⟨by
          rintro (x | x) h <;> exact G.ne_of_adj h rfl⟩ }
    have : DecidableRel H.Adj := fun a b => by
      cases a <;> cases b <;> dsimp [H] <;> infer_instance
    have hdeg_inl : ∀ x : V,
        H.degree (Sum.inl x) = if G.degree x % k < k - 1 then G.degree x + 1 else G.degree x := by
      intro x
      by_cases hlt : G.degree x % k < k - 1
      · rw [if_pos hlt, ← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        have hset : H.neighborFinset (Sum.inl x) =
            insert (Sum.inr x) ((G.neighborFinset x).image Sum.inl) := by
          ext u
          cases u with
          | inl y => simp [SimpleGraph.mem_neighborFinset, H]
          | inr y =>
            simp only [SimpleGraph.mem_neighborFinset, H, Finset.mem_insert, Finset.mem_image,
              Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false]
            exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hlt⟩⟩
        rw [hset, Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ Sum.inl_injective]
      · rw [if_neg hlt, ← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        have hset : H.neighborFinset (Sum.inl x) = (G.neighborFinset x).image Sum.inl := by
          ext u
          cases u with
          | inl y => simp [SimpleGraph.mem_neighborFinset, H]
          | inr y =>
            simp only [SimpleGraph.mem_neighborFinset, H, Finset.mem_image, reduceCtorEq,
              and_false, exists_false, iff_false]
            intro h; exact hlt h.2
        rw [hset, Finset.card_image_of_injective _ Sum.inl_injective]
    have hdeg_inr : ∀ x : V,
        H.degree (Sum.inr x) = if G.degree x % k < k - 1 then G.degree x + 1 else G.degree x := by
      intro x
      by_cases hlt : G.degree x % k < k - 1
      · rw [if_pos hlt, ← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        have hset : H.neighborFinset (Sum.inr x) =
            insert (Sum.inl x) ((G.neighborFinset x).image Sum.inr) := by
          ext u
          cases u with
          | inl y =>
            simp only [SimpleGraph.mem_neighborFinset, H, Finset.mem_insert, Finset.mem_image,
              Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
            exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hlt⟩⟩
          | inr y => simp [SimpleGraph.mem_neighborFinset, H]
        rw [hset, Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ Sum.inr_injective]
      · rw [if_neg hlt, ← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        have hset : H.neighborFinset (Sum.inr x) = (G.neighborFinset x).image Sum.inr := by
          ext u
          cases u with
          | inl y =>
            simp only [SimpleGraph.mem_neighborFinset, H, Finset.mem_image, reduceCtorEq,
              and_false, exists_false, iff_false]
            intro h; exact hlt h.2
          | inr y => simp [SimpleGraph.mem_neighborFinset, H]
        rw [hset, Finset.card_image_of_injective _ Sum.inr_injective]
    have hstep_deg : ∀ x : V,
        let d' := if G.degree x % k < k - 1 then G.degree x + 1 else G.degree x
        (k ^ 2 ≤ d' ∧ d' < 2 * k ^ 2) ∧ (k - 1) - d' % k ≤ m := by
      intro x
      dsimp only
      have ⟨hd1, hd2⟩ := hdeg x
      have hmx := hmod x
      have hmodlt : G.degree x % k < k := Nat.mod_lt _ (by omega)
      by_cases hlt : G.degree x % k < k - 1
      · rw [if_pos hlt]
        have hmod_top : (2 * k ^ 2 - 1) % k = k - 1 := by
          have : 2 * k ^ 2 - 1 = k * (2 * k - 1) + (k - 1) := by
            have hmul : k * (2 * k - 1) + k = 2 * k ^ 2 := by
              have : 2 * k - 1 + 1 = 2 * k := by omega
              nlinarith
            omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hne_top : G.degree x ≠ 2 * k ^ 2 - 1 := by
          intro heq
          rw [heq, hmod_top] at hlt
          omega
        have hmod_succ : (G.degree x + 1) % k = G.degree x % k + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt (by omega)]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [hmod_succ]; omega
      · rw [if_neg hlt]
        refine ⟨⟨hd1, hd2⟩, by omega⟩
    have hHdeg : ∀ u : V ⊕ V, k ^ 2 ≤ H.degree u ∧ H.degree u < 2 * k ^ 2 := by
      rintro (x | x)
      · rw [hdeg_inl x]; exact (hstep_deg x).1
      · rw [hdeg_inr x]; exact (hstep_deg x).1
    have hHmod : ∀ u : V ⊕ V, (k - 1) - H.degree u % k ≤ m := by
      rintro (x | x)
      · rw [hdeg_inl x]; exact (hstep_deg x).2
      · rw [hdeg_inr x]; exact (hstep_deg x).2
    obtain ⟨cH, hcH⟩ := ih (V ⊕ V) H hHdeg hHmod
    let c : Sym2 V → Fin (k + 1) := fun e => cH (e.map Sum.inl)
    refine ⟨c, ?_⟩
    intro x i
    have hle_card : ((G.neighborFinset x).filter fun w => c s(x, w) = i).card ≤
        ((H.neighborFinset (Sum.inl x)).filter fun u => cH s(Sum.inl x, u) = i).card := by
      refine Finset.card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ h => Sum.inl_injective h)
      intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
      exact ⟨hw.1, by simpa [c, Sym2.map_mk] using hw.2⟩
    have hbound := (Nat.mul_le_mul_left k hle_card).trans (hcH (Sum.inl x) i)
    rw [hdeg_inl x] at hbound
    by_cases hlt : G.degree x % k < k - 1
    · rw [if_pos hlt] at hbound
      have hdiv := Nat.div_add_mod (G.degree x) k
      set q := G.degree x / k
      set r := G.degree x % k
      set cnt := ((G.neighborFinset x).filter fun w => c s(x, w) = i).card
      have hq : cnt ≤ q := by
        by_contra hgt
        have hge : q + 1 ≤ cnt := by omega
        have hmul : k * (q + 1) ≤ k * cnt := Nat.mul_le_mul_left k hge
        have hkq : k * (q + 1) = k * q + k := by ring
        omega
      have hmul2 : k * cnt ≤ k * q := Nat.mul_le_mul_left k hq
      omega
    · rw [if_neg hlt] at hbound
      exact hbound

/-! ### Section 3: Handshaking, Hierholzer Euler trails, and Observation 4 -/

lemma even_card_odd_degrees {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Even (Finset.univ.filter fun v : V => Odd (G.degree v)).card := by
  have hsum : Even (∑ v : V, G.degree v) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  have hmod : ((∑ v : V, G.degree v : ℕ) : ZMod 2) =
      (((Finset.univ.filter fun v : V => Odd (G.degree v)).card : ℕ) : ZMod 2) := by
    rw [Nat.cast_sum, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases ho : Odd (G.degree v)
    · rw [if_pos ho]
      obtain ⟨k, hk⟩ := ho
      rw [hk]; push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul, zero_add]
    · rw [if_neg ho]
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ho
      rw [hk]; push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [← two_mul, h2, zero_mul]
  have hzero : ((∑ v : V, G.degree v : ℕ) : ZMod 2) = 0 := by
    obtain ⟨k, hk⟩ := hsum
    rw [hk]; push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [← two_mul, h2, zero_mul]
  rw [hzero] at hmod
  have hdvd : 2 ∣ (Finset.univ.filter fun v : V => Odd (G.degree v)).card :=
    (ZMod.natCast_eq_zero_iff _ 2).mp hmod.symm
  exact even_iff_two_dvd.mpr hdvd

lemma exists_other_odd_degree_in_comp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : Odd (G.degree v)) :
    ∃ w : V, w ≠ v ∧ G.Reachable v w ∧ Odd (G.degree w) := by
  classical
  let S : Set V := {x | G.Reachable v x}
  let GS : SimpleGraph S := G.induce S
  have hdeg_eq : ∀ x : S, GS.degree x = G.degree x.val := by
    intro ⟨x, hx⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hwS : w ∈ S := hx.trans (SimpleGraph.Adj.reachable hw)
      refine ⟨⟨w, hwS⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hw
  have hev := even_card_odd_degrees GS
  have hv_mem : (⟨v, SimpleGraph.Reachable.refl v⟩ : S) ∈
      Finset.univ.filter (fun x : S => Odd (GS.degree x)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg_eq]
    exact hv
  have hcard_ge : 2 ≤ (Finset.univ.filter fun x : S => Odd (GS.degree x)).card := by
    have hpos : 0 < (Finset.univ.filter fun x : S => Odd (GS.degree x)).card :=
      Finset.card_pos.mpr ⟨_, hv_mem⟩
    obtain ⟨m, hm⟩ := hev
    omega
  obtain ⟨x, hx, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (Finset.univ.filter fun x : S => Odd (GS.degree x)).card)
    ⟨v, SimpleGraph.Reachable.refl v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg_eq] at hx
  exact ⟨x.val, fun h => hne (Subtype.ext h), x.property, hx⟩

lemma two_edge_connected_of_even_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) (hev : ∀ w : V, G.Reachable u w → Even (G.degree w)) :
    (G.deleteEdges {s(u, v)}).Reachable u v := by
  classical
  let G' := G.deleteEdges {s(u, v)}
  have hdeg_u : G'.degree u + 1 = G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : G'.neighborFinset u = (G.neighborFinset u).erase v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, G', SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hadj, hne⟩
        exact ⟨fun h => hne (by subst h; rfl), hadj⟩
      · rintro ⟨hwv, hadj⟩
        refine ⟨hadj, fun heq => ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨_, h2⟩
        · exact hwv rfl
        · exact G.ne_of_adj hadj h2.symm
    rw [hset, Finset.card_erase_add_one ((SimpleGraph.mem_neighborFinset G u v).mpr huv)]
  have hodd_u : Odd (G'.degree u) := by
    obtain ⟨m, hm⟩ := hev u (SimpleGraph.Reachable.refl u)
    exact ⟨m - 1, by omega⟩
  obtain ⟨w, hwu, hreach, hodd_w⟩ := exists_other_odd_degree_in_comp G' hodd_u
  have hreachG : G.Reachable u w := hreach.mono (SimpleGraph.deleteEdges_le _)
  have hev_w : Even (G.degree w) := hev w hreachG
  by_cases hwv : w = v
  · subst w; exact hreach
  · exfalso
    have hdeg_w : G'.degree w = G.degree w := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext z
      simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff]
      refine ⟨fun h => h.1, fun hadj => ⟨hadj, fun heq => ?_⟩⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hwu rfl
      · exact hwv rfl
    rw [hdeg_w] at hodd_w
    exact (Nat.not_odd_iff_even.mpr hev_w) hodd_w

def trailParityCol {V : Type} [DecidableEq V] {G : SimpleGraph V} :
    Bool → ∀ {a z : V}, G.Walk a z → Sym2 V → Bool
  | _, _, _, .nil, _ => false
  | b0, a, _, .cons (v := c) _ rest, e =>
    if e = s(a, c) then b0 else trailParityCol (!b0) rest e

def boolSgn (b : Bool) : ℤ := if b then 1 else -1

lemma boolSgn_not (b : Bool) : boolSgn (!b) = -boolSgn b := by
  cases b <;> rfl

lemma trail_incident_card_mod2 {V : Type} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {a z : V} (w : G.Walk a z), w.IsTrail → ∀ v : V,
      ((w.edges.toFinset.filter fun e => v ∈ e).card : ZMod 2) =
        (if v = a then (1 : ZMod 2) else 0) + (if v = z then (1 : ZMod 2) else 0)
  | a, _, .nil, _, v => by
    simp only [SimpleGraph.Walk.edges_nil, List.toFinset_nil, Finset.filter_empty,
      Finset.card_empty, Nat.cast_zero]
    by_cases h : v = a
    · rw [if_pos h]; rfl
    · rw [if_neg h]; rfl
  | a, z, .cons (v := c) hadj rest, hw, v => by
    have hnodup : (s(a, c) :: rest.edges).Nodup := hw.edges_nodup
    obtain ⟨hnotmem, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    have hrest_trail : rest.IsTrail := ⟨hrest_nodup⟩
    have ih := trail_incident_card_mod2 rest hrest_trail v
    have hac : a ≠ c := G.ne_of_adj hadj
    have htoFin : (SimpleGraph.Walk.cons hadj rest).edges.toFinset =
        insert s(a, c) rest.edges.toFinset := by
      simp [SimpleGraph.Walk.edges_cons]
    have hnotmem' : s(a, c) ∉ rest.edges.toFinset := by
      simpa [List.mem_toFinset] using hnotmem
    rw [htoFin, Finset.filter_insert]
    have hmem_pair : (v ∈ s(a, c)) ↔ (v = a ∨ v = c) := Sym2.mem_iff
    by_cases hv : v ∈ s(a, c)
    · rw [if_pos hv, Finset.card_insert_of_notMem (fun h => hnotmem' (Finset.mem_filter.mp h).1),
        Nat.cast_add, Nat.cast_one, ih]
      rcases hmem_pair.mp hv with rfl | rfl
      · rw [if_pos rfl, if_neg hac, zero_add]
        ring
      · rw [if_neg hac.symm, if_pos rfl, zero_add]
        have h2 : (1 : ZMod 2) + 1 = 0 := rfl
        rw [add_comm (1 : ZMod 2), add_assoc, h2, add_zero]
    · rw [if_neg hv, ih]
      have hva : v ≠ a := fun h => hv (hmem_pair.mpr (Or.inl h))
      have hvc : v ≠ c := fun h => hv (hmem_pair.mpr (Or.inr h))
      rw [if_neg hva, if_neg hvc]

lemma trailDiff_eq {V : Type} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {a z : V} (w : G.Walk a z), w.IsTrail → ∀ (b0 : Bool) (v : V),
      (∑ e ∈ w.edges.toFinset.filter (fun e => v ∈ e), boolSgn (trailParityCol b0 w e)) =
        if w.length = 0 then 0
        else (if v = a then boolSgn b0 else 0) +
             (if v = z then boolSgn (xor b0 (decide (Even w.length))) else 0)
  | a, _, .nil, _, b0, v => by
    simp
  | a, z, .cons (v := c) hadj rest, hw, b0, v => by
    have hnodup : (s(a, c) :: rest.edges).Nodup := hw.edges_nodup
    obtain ⟨hnotmem, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    have hrest_trail : rest.IsTrail := ⟨hrest_nodup⟩
    have ih := trailDiff_eq rest hrest_trail (!b0) v
    have hac : a ≠ c := G.ne_of_adj hadj
    have htoFin : (SimpleGraph.Walk.cons hadj rest).edges.toFinset =
        insert s(a, c) rest.edges.toFinset := by
      simp [SimpleGraph.Walk.edges_cons]
    have hnotmem' : s(a, c) ∉ rest.edges.toFinset := by
      simpa [List.mem_toFinset] using hnotmem
    have hsum_rest : ∑ e ∈ rest.edges.toFinset.filter (fun e => v ∈ e),
        boolSgn (trailParityCol b0 (.cons hadj rest) e) =
        ∑ e ∈ rest.edges.toFinset.filter (fun e => v ∈ e),
        boolSgn (trailParityCol (!b0) rest e) := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hne : e ≠ s(a, c) := fun h => hnotmem' (h ▸ (Finset.mem_filter.mp he).1)
      simp [trailParityCol, hne]
    rw [htoFin, Finset.filter_insert]
    have hlen_ne : (SimpleGraph.Walk.cons hadj rest).length ≠ 0 := by simp
    rw [if_neg hlen_ne]
    have hmem_pair : (v ∈ s(a, c)) ↔ (v = a ∨ v = c) := Sym2.mem_iff
    have hfirst_val : (if v ∈ s(a, c) then boolSgn b0 else 0) =
        (if v = a then boolSgn b0 else 0) + (if v = c then boolSgn b0 else 0) := by
      by_cases hva : v = a
      · subst hva; rw [if_pos (hmem_pair.mpr (Or.inl rfl)), if_pos rfl, if_neg hac, add_zero]
      · by_cases hvc : v = c
        · subst hvc; rw [if_pos (hmem_pair.mpr (Or.inr rfl)), if_neg hva, if_pos rfl, zero_add]
        · rw [if_neg (fun h => (hmem_pair.mp h).elim hva hvc), if_neg hva, if_neg hvc, add_zero]
    have hlhs : (∑ e ∈ (if v ∈ s(a, c) then insert s(a, c) (rest.edges.toFinset.filter fun e => v ∈ e)
          else rest.edges.toFinset.filter fun e => v ∈ e),
          boolSgn (trailParityCol b0 (.cons hadj rest) e)) =
        (if v ∈ s(a, c) then boolSgn b0 else 0) +
        ∑ e ∈ rest.edges.toFinset.filter (fun e => v ∈ e), boolSgn (trailParityCol (!b0) rest e) := by
      by_cases hv : v ∈ s(a, c)
      · rw [if_pos hv, if_pos hv,
          Finset.sum_insert (fun h => hnotmem' (Finset.mem_filter.mp h).1), hsum_rest]
        simp [trailParityCol]
      · rw [if_neg hv, if_neg hv, zero_add, hsum_rest]
    rw [hlhs, hfirst_val, ih]
    cases rest with
    | nil =>
      simp only [SimpleGraph.Walk.length_nil, ↓reduceIte, add_zero, SimpleGraph.Walk.length_cons]
      have hnot_ev : ¬ Even (0 + 1) := by decide
      simp [hnot_ev]
    | cons h2 rest2 =>
      have hlen2 : (SimpleGraph.Walk.cons h2 rest2).length ≠ 0 := by simp
      rw [if_neg hlen2]
      have hcancel : (if v = c then boolSgn b0 else 0) + (if v = c then boolSgn (!b0) else 0) = 0 := by
        by_cases hvc : v = c
        · rw [if_pos hvc, if_pos hvc, boolSgn_not]; ring
        · rw [if_neg hvc, if_neg hvc]; ring
      have hxor : xor (!b0) (decide (Even (SimpleGraph.Walk.cons h2 rest2).length)) =
          xor b0 (decide (Even (SimpleGraph.Walk.cons hadj (.cons h2 rest2)).length)) := by
        have hL : (SimpleGraph.Walk.cons hadj (.cons h2 rest2)).length =
            (SimpleGraph.Walk.cons h2 rest2).length + 1 := rfl
        rw [hL]
        by_cases hev : Even (SimpleGraph.Walk.cons h2 rest2).length
        · have hne : ¬ Even ((SimpleGraph.Walk.cons h2 rest2).length + 1) := by
            obtain ⟨k, hk⟩ := hev; intro ⟨m, hm⟩; omega
          rw [decide_eq_true_eq.mpr hev, decide_eq_false_iff_not.mpr hne]
          cases b0 <;> rfl
        · have hev' : Even ((SimpleGraph.Walk.cons h2 rest2).length + 1) := by
            obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev; exact ⟨k + 1, by omega⟩
          rw [decide_eq_false_iff_not.mpr hev, decide_eq_true_eq.mpr hev']
          cases b0 <;> rfl
      rw [hxor]
      linarith

lemma walk_find_unused_edge {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (w : G.Walk u u) :
    ∀ {a x : V}, G.Walk a x → a ∈ w.support →
      (∃ b, (G.deleteEdges {e | e ∈ w.edges}).Adj x b) →
      ∃ v ∈ w.support, ∃ b, (G.deleteEdges {e | e ∈ w.edges}).Adj v b
  | a, _, .nil, ha, hx => ⟨a, ha, hx⟩
  | a, _, .cons (v := c) hac rest, ha, hx => by
    by_cases hc : c ∈ w.support
    · exact walk_find_unused_edge w rest hc hx
    · refine ⟨a, ha, c, SimpleGraph.deleteEdges_adj.mpr ⟨hac, fun hmem => hc ?_⟩⟩
      exact SimpleGraph.Walk.snd_mem_support_of_mem_edges w hmem

lemma card_incident_edges_subset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, e ∈ G.edgeSet) (v : V) :
    (E.filter fun e => v ∈ e).card = ((G.neighborFinset v).filter fun u => s(v, u) ∈ E).card := by
  symm
  refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu ⊢
    exact ⟨hu.2, Sym2.mem_mk_left v u⟩
  · intro u1 _ u2 _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨rfl, h⟩
    · exact h
    · exact h
  · intro e he
    simp only [Finset.mem_filter] at he
    obtain ⟨heE, hve⟩ := he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := hE s(x, y) heE
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨y, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, heE⟩, rfl⟩
      · exact ⟨x, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
          ((G.adj_comm _ _).mp hadj), by rw [Sym2.eq_swap]; exact heE⟩, Sym2.eq_swap⟩

lemma sum_incident_edges_eq_sum_neighbors {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℤ) (v : V) :
    (∑ e ∈ G.edgeFinset.filter (fun e => v ∈ e), f e) =
      ∑ u ∈ G.neighborFinset v, f s(v, u) := by
  symm
  refine Finset.sum_bij (fun u _ => s(v, u)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hu, Sym2.mem_mk_left v u⟩
  · intro u1 _ u2 _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨rfl, h⟩
    · exact h
    · exact h
  · intro e he
    obtain ⟨heG, hve⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp heG
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨y, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj, rfl⟩
      · exact ⟨x, (SimpleGraph.mem_neighborFinset G _ _).mpr ((G.adj_comm _ _).mp hadj),
          Sym2.eq_swap⟩

/-- Hierholzer theorem: every connected even-degree finite graph has a closed Eulerian trail
starting at any given vertex `u`. -/
lemma exists_euler_trail {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hev : ∀ v : V, Even (G.degree v)) (u : V) :
    ∃ w : G.Walk u u, w.IsTrail ∧ ∀ e ∈ G.edgeFinset, e ∈ w.edges := by
  classical
  let S : Finset ℕ := (Finset.range (G.edgeFinset.card + 1)).filter
    fun l => ∃ w : G.Walk u u, w.IsTrail ∧ w.length = l
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.succ_pos, true_and]
    exact ⟨.nil, SimpleGraph.Walk.IsTrail.nil, rfl⟩
  let L := S.max' ⟨0, h0⟩
  have hL_mem : L ∈ S := Finset.max'_mem S ⟨0, h0⟩
  obtain ⟨_, w, hw_trail, hw_len⟩ := Finset.mem_filter.mp hL_mem
  have hmax : ∀ w' : G.Walk u u, w'.IsTrail → w'.length ≤ w.length := by
    intro w' hw'
    rw [hw_len]
    apply Finset.le_max'
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, w', hw', rfl⟩
    have hsub : w'.edges.toFinset ⊆ G.edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset]
      exact SimpleGraph.Walk.edges_subset_edgeSet w' (List.mem_toFinset.mp he)
    have hcard : w'.length ≤ G.edgeFinset.card := by
      calc w'.length = w'.edges.length := w'.length_edges.symm
        _ = w'.edges.toFinset.card := (List.toFinset_card_of_nodup hw'.edges_nodup).symm
        _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
    omega
  refine ⟨w, hw_trail, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨e0, he0G, he0w⟩ := hnot
  let H := G.deleteEdges {e | e ∈ w.edges}
  have he0H : e0 ∈ H.edgeSet := by
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨SimpleGraph.mem_edgeFinset.mp he0G, he0w⟩
  obtain ⟨x, y, hxy⟩ : ∃ x y, H.Adj x y := by
    induction e0 using Sym2.ind with
    | _ x y => exact ⟨x, y, he0H⟩
  obtain ⟨p⟩ := hconn u x
  obtain ⟨v, hv_supp, a, hva⟩ :=
    walk_find_unused_edge w p (SimpleGraph.Walk.start_mem_support w) ⟨y, hxy⟩
  have hH_even : ∀ z : V, Even (H.degree z) := by
    intro z
    have hsum_deg : H.degree z + (w.edges.toFinset.filter fun e => z ∈ e).card = G.degree z := by
      rw [card_incident_edges_subset G w.edges.toFinset
        (fun e he => SimpleGraph.Walk.edges_subset_edgeSet w (List.mem_toFinset.mp he)) z,
        ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hH_nf : H.neighborFinset z =
          (G.neighborFinset z).filter fun t => ¬ (s(z, t) ∈ w.edges.toFinset) := by
        ext t
        simp [SimpleGraph.mem_neighborFinset, H, SimpleGraph.deleteEdges_adj, List.mem_toFinset]
      rw [hH_nf, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hmod_w := trail_incident_card_mod2 w hw_trail z
    have hzero_w : ((w.edges.toFinset.filter fun e => z ∈ e).card : ZMod 2) = 0 := by
      rw [hmod_w]
      by_cases hzu : z = u
      · rw [if_pos hzu]; rfl
      · rw [if_neg hzu]; rfl
    have hev_w : Even (w.edges.toFinset.filter fun e => z ∈ e).card :=
      even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp hzero_w)
    obtain ⟨m1, hm1⟩ := hev z
    obtain ⟨m2, hm2⟩ := hev_w
    exact ⟨m1 - m2, by omega⟩
  have hreach_av : (H.deleteEdges {s(v, a)}).Reachable a v :=
    (two_edge_connected_of_even_deg H hva (fun z _ => hH_even z)).symm
  obtain ⟨q0⟩ := hreach_av
  let q := q0.toPath
  have hq_trail : q.val.IsTrail := q.property.isTrail
  have hq_not_va : s(v, a) ∉ q.val.edges := by
    intro hmem
    have h1 := SimpleGraph.Walk.edges_subset_edgeSet q.val hmem
    rw [SimpleGraph.edgeSet_deleteEdges] at h1
    exact h1.2 (Set.mem_singleton _)
  let qH : H.Walk a v := q.val.mapLe (SimpleGraph.deleteEdges_le _)
  let w' : H.Walk v v := SimpleGraph.Walk.cons hva qH
  have hw'_edges : w'.edges = s(v, a) :: q.val.edges := by
    simp [w', qH, SimpleGraph.Walk.edges_cons]
  have hw'_nodup : w'.edges.Nodup := by
    rw [hw'_edges]
    exact List.nodup_cons.mpr ⟨hq_not_va, hq_trail.edges_nodup⟩
  have hw'_disj : ∀ e ∈ w'.edges, e ∉ w.edges := by
    intro e he
    have heH := SimpleGraph.Walk.edges_subset_edgeSet w' he
    rw [SimpleGraph.edgeSet_deleteEdges] at heH
    exact heH.2
  let w'_G : G.Walk v v := w'.mapLe (SimpleGraph.deleteEdges_le _)
  let w1 : G.Walk u v := w.takeUntil v hv_supp
  let w2 : G.Walk v u := w.dropUntil v hv_supp
  let w_big : G.Walk u u := w1.append (w'_G.append w2)
  have hspec : w1.append w2 = w := w.take_spec hv_supp
  have hw12_edges : w1.edges ++ w2.edges = w.edges := by
    rw [← SimpleGraph.Walk.edges_append, hspec]
  have hw12_nodup : (w1.edges ++ w2.edges).Nodup := by
    rw [hw12_edges]; exact hw_trail.edges_nodup
  have hw_big_trail : w_big.IsTrail := by
    refine ⟨?_⟩
    have hedges : w_big.edges = w1.edges ++ (w'.edges ++ w2.edges) := by
      simp [w_big, w'_G, SimpleGraph.Walk.edges_append]
    rw [hedges]
    obtain ⟨hn1, hn2, hdisj12⟩ := List.nodup_append.mp hw12_nodup
    rw [List.nodup_append, List.nodup_append]
    refine ⟨hn1, ⟨hw'_nodup, hn2, ?_⟩, ?_⟩
    · intro e1 he' e2 he2 heq
      subst heq
      exact hw'_disj e1 he' (hw12_edges ▸ List.mem_append_right _ he2)
    · intro e1 he1 e2 he'2 heq
      subst heq
      rcases List.mem_append.mp he'2 with he' | he2
      · exact hw'_disj e1 he' (hw12_edges ▸ List.mem_append_left _ he1)
      · exact hdisj12 e1 he1 e1 he2 rfl
  have hlen_big : w_big.length = w.length + w'.length := by
    have h12 : w1.length + w2.length = w.length := by
      rw [← SimpleGraph.Walk.length_append, hspec]
    simp only [w_big, w'_G, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_mapLe]
    omega
  have hw'_pos : 0 < w'.length := by simp [w']
  have hle := hmax w_big hw_big_trail
  omega

/-- Observation 4 on a connected graph: balanced 2-edge-colouring with at most one bad vertex `u0`
when all degrees are even and the edge count is odd. -/
lemma euler_connected {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (u0 : V) :
    ∃ p : Sym2 V → Bool,
      ((∃ v : V, Odd (G.degree v)) ∨ Even G.edgeFinset.card →
        ∀ v : V, 2 * (subGraph G p true).degree v ≤ G.degree v + 1 ∧
                 2 * (subGraph G p false).degree v ≤ G.degree v + 1) ∧
      ((∀ v : V, Even (G.degree v)) ∧ Odd G.edgeFinset.card →
        (∀ v : V, v ≠ u0 → 2 * (subGraph G p true).degree v = G.degree v ∧
                           2 * (subGraph G p false).degree v = G.degree v) ∧
        2 * (subGraph G p true).degree u0 = G.degree u0 + 2 ∧
        2 * (subGraph G p false).degree u0 + 2 = G.degree u0) := by
  classical
  have hcol_diff : ∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj]
      (p : Sym2 W → Bool) (v : W),
      (∑ e ∈ K.edgeFinset.filter (fun e => v ∈ e), boolSgn (p e)) =
        ((subGraph K p true).degree v : ℤ) - ((subGraph K p false).degree v : ℤ) := by
    intro W _ _ K _ p v
    rw [sum_incident_edges_eq_sum_neighbors]
    have hsplit : (K.neighborFinset v) =
        ((K.neighborFinset v).filter fun u => p s(v, u) = true) ∪
        ((K.neighborFinset v).filter fun u => p s(v, u) = false) := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter]
      cases p s(v, u) <;> simp
    have hdisj : Disjoint ((K.neighborFinset v).filter fun u => p s(v, u) = true)
        ((K.neighborFinset v).filter fun u => p s(v, u) = false) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp hu1).2
      have h2 := (Finset.mem_filter.mp hu2).2
      rw [h1] at h2; cases h2
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj]
    have hs1 : ∑ u ∈ (K.neighborFinset v).filter (fun u => p s(v, u) = true), boolSgn (p s(v, u)) =
        ((subGraph K p true).degree v : ℤ) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, subGraph_neighborFinset]
      calc ∑ u ∈ (K.neighborFinset v).filter (fun u => p s(v, u) = true), boolSgn (p s(v, u))
          = ∑ _u ∈ (K.neighborFinset v).filter (fun u => p s(v, u) = true), (1 : ℤ) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [(Finset.mem_filter.mp hu).2]; rfl
        _ = _ := by simp
    have hs2 : ∑ u ∈ (K.neighborFinset v).filter (fun u => p s(v, u) = false), boolSgn (p s(v, u)) =
        -((subGraph K p false).degree v : ℤ) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, subGraph_neighborFinset]
      calc ∑ u ∈ (K.neighborFinset v).filter (fun u => p s(v, u) = false), boolSgn (p s(v, u))
          = ∑ _u ∈ (K.neighborFinset v).filter (fun u => p s(v, u) = false), (-1 : ℤ) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [(Finset.mem_filter.mp hu).2]; rfl
        _ = _ := by simp
    rw [hs1, hs2]; ring
  by_cases hodd : ∃ v : V, Odd (G.degree v)
  · obtain ⟨vodd, hvodd⟩ := hodd
    let Gstar : SimpleGraph (Option V) :=
      { Adj := fun a b => match a, b with
          | none, none => False
          | none, some y => Odd (G.degree y)
          | some x, none => Odd (G.degree x)
          | some x, some y => G.Adj x y
        symm := ⟨by
          rintro (_ | x) (_ | y) h
          · exact h
          · exact h
          · exact h
          · exact (G.adj_comm _ _).mp h⟩
        loopless := ⟨by
          rintro (_ | x) h
          · exact h
          · exact G.ne_of_adj h rfl⟩ }
    have : DecidableRel Gstar.Adj := fun a b => by
      cases a <;> cases b <;> dsimp [Gstar] <;> infer_instance
    have hstar_conn : Gstar.Connected := by
      have : Nonempty (Option V) := ⟨none⟩
      have hlift : ∀ {a b : V}, G.Walk a b → Gstar.Reachable (some a) (some b) := by
        intro a b p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih =>
          exact (SimpleGraph.Adj.reachable (show Gstar.Adj (some _) (some _) from hadj)).trans ih
      have hreach_none : ∀ u : Option V, Gstar.Reachable none u := by
        rintro (_ | x)
        · exact SimpleGraph.Reachable.refl none
        · have h1 : Gstar.Adj none (some vodd) := hvodd
          obtain ⟨p⟩ := hconn vodd x
          exact (SimpleGraph.Adj.reachable h1).trans (hlift p)
      exact SimpleGraph.Connected.mk fun a b => (hreach_none a).symm.trans (hreach_none b)
    have hstar_even : ∀ u : Option V, Even (Gstar.degree u) := by
      rintro (_ | x)
      · rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hset : Gstar.neighborFinset none =
            (Finset.univ.filter fun y : V => Odd (G.degree y)).image some := by
          ext u
          cases u with
          | none => simp [SimpleGraph.mem_neighborFinset, Gstar]
          | some y => simp [SimpleGraph.mem_neighborFinset, Gstar]
        rw [hset, Finset.card_image_of_injective _ (Option.some_injective V)]
        exact even_card_odd_degrees G
      · rw [← SimpleGraph.card_neighborFinset_eq_degree]
        by_cases hx : Odd (G.degree x)
        · have hset : Gstar.neighborFinset (some x) =
              insert none ((G.neighborFinset x).image some) := by
            ext u
            cases u with
            | none => simp [SimpleGraph.mem_neighborFinset, Gstar, hx]
            | some y => simp [SimpleGraph.mem_neighborFinset, Gstar]
          rw [hset, Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (Option.some_injective V),
            SimpleGraph.card_neighborFinset_eq_degree]
          obtain ⟨k, hk⟩ := hx
          exact ⟨k + 1, by omega⟩
        · have hset : Gstar.neighborFinset (some x) = (G.neighborFinset x).image some := by
            ext u
            cases u with
            | none => simp [SimpleGraph.mem_neighborFinset, Gstar, hx]
            | some y => simp [SimpleGraph.mem_neighborFinset, Gstar]
          rw [hset, Finset.card_image_of_injective _ (Option.some_injective V),
            SimpleGraph.card_neighborFinset_eq_degree]
          exact Nat.not_odd_iff_even.mp hx
    obtain ⟨w, hw_trail, hw_all⟩ := exists_euler_trail Gstar hstar_conn hstar_even none
    let pstar : Sym2 (Option V) → Bool := trailParityCol true w
    let p : Sym2 V → Bool := fun e => pstar (e.map some)
    refine ⟨p, ?_, ?_⟩
    · intro _ v
      have htoFin : w.edges.toFinset = Gstar.edgeFinset := by
        ext e
        simp only [List.mem_toFinset, SimpleGraph.mem_edgeFinset]
        exact ⟨fun h => SimpleGraph.Walk.edges_subset_edgeSet w h,
          fun h => hw_all e (SimpleGraph.mem_edgeFinset.mpr h)⟩
      have hdiff_star := trailDiff_eq w hw_trail true (some v)
      rw [htoFin, hcol_diff (Option V) Gstar pstar (some v)] at hdiff_star
      have hzero_star : ((subGraph Gstar pstar true).degree (some v) : ℤ) -
          ((subGraph Gstar pstar false).degree (some v) : ℤ) = 0 := by
        rw [hdiff_star]
        simp
      have heq_star : (subGraph Gstar pstar true).degree (some v) =
          (subGraph Gstar pstar false).degree (some v) := by omega
      have hle_b : ∀ b : Bool, (subGraph G p b).degree v ≤ (subGraph Gstar pstar b).degree (some v) := by
        intro b
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn some ?_ (fun _ _ _ _ h => Option.some_injective V h)
        intro y hy
        simp only [Finset.mem_coe, subGraph_neighborFinset, Finset.mem_filter,
          SimpleGraph.mem_neighborFinset] at hy ⊢
        exact ⟨hy.1, by simpa [p, Sym2.map_mk] using hy.2⟩
      have hsum_star := subGraph_degree_add Gstar pstar (some v)
      have hdeg_star : Gstar.degree (some v) ≤ G.degree v + 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : Gstar.neighborFinset (some v) ⊆
            insert none ((G.neighborFinset v).image some) := by
          intro u hu
          cases u with
          | none => exact Finset.mem_insert_self _ _
          | some y =>
            have hadj : G.Adj v y := (SimpleGraph.mem_neighborFinset Gstar (some v) (some y)).mp hu
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
              ((SimpleGraph.mem_neighborFinset G v y).mpr hadj))
        have hc := Finset.card_le_card hsub
        have hc2 : (insert (none : Option V) ((G.neighborFinset v).image some)).card ≤
            (G.neighborFinset v).card + 1 := by
          rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (Option.some_injective V)]
        omega
      have h1 := hle_b true
      have h2 := hle_b false
      omega
    · rintro ⟨hall_even, _⟩
      exact ((Nat.not_odd_iff_even.mpr (hall_even vodd)) hvodd).elim
  · push Not at hodd
    have hall_even : ∀ v : V, Even (G.degree v) := fun v => Nat.not_odd_iff_even.mp (hodd v)
    obtain ⟨w, hw_trail, hw_all⟩ := exists_euler_trail G hconn hall_even u0
    let p : Sym2 V → Bool := trailParityCol true w
    have htoFin : w.edges.toFinset = G.edgeFinset := by
      ext e
      simp only [List.mem_toFinset, SimpleGraph.mem_edgeFinset]
      exact ⟨fun h => SimpleGraph.Walk.edges_subset_edgeSet w h,
        fun h => hw_all e (SimpleGraph.mem_edgeFinset.mpr h)⟩
    have hlen_eq : w.length = G.edgeFinset.card := by
      calc w.length = w.edges.length := w.length_edges.symm
        _ = w.edges.toFinset.card := (List.toFinset_card_of_nodup hw_trail.edges_nodup).symm
        _ = G.edgeFinset.card := by rw [htoFin]
    refine ⟨p, ?_, ?_⟩
    · intro hcond v
      have hev_e : Even G.edgeFinset.card := by
        rcases hcond with ⟨u, hu⟩ | he
        · exact ((Nat.not_odd_iff_even.mpr (hall_even u)) hu).elim
        · exact he
      have hdiff := trailDiff_eq w hw_trail true v
      rw [htoFin, hcol_diff V G p v, hlen_eq] at hdiff
      have hzero : ((subGraph G p true).degree v : ℤ) - ((subGraph G p false).degree v : ℤ) = 0 := by
        rw [hdiff]
        split_ifs with h0 hvu
        · rfl
        · simp [hev_e, boolSgn]
        · simp
      have hsum := subGraph_degree_add G p v
      omega
    · rintro ⟨_, hodd_e⟩
      have hnot_ev : ¬ Even G.edgeFinset.card := Nat.not_even_iff_odd.mpr hodd_e
      have hne0 : G.edgeFinset.card ≠ 0 := by
        intro h0; rw [h0] at hodd_e; exact (Nat.not_odd_iff_even.mpr Even.zero) hodd_e
      refine ⟨?_, ?_, ?_⟩
      · intro v hvu
        have hdiff := trailDiff_eq w hw_trail true v
        rw [htoFin, hcol_diff V G p v, hlen_eq, if_neg hne0, if_neg hvu, if_neg hvu] at hdiff
        have hsum := subGraph_degree_add G p v
        omega
      · have hdiff := trailDiff_eq w hw_trail true u0
        rw [htoFin, hcol_diff V G p u0, hlen_eq, if_neg hne0, if_pos rfl, if_pos rfl] at hdiff
        simp only [hnot_ev, decide_false, Bool.xor_false, boolSgn, ↓reduceIte] at hdiff
        have hsum := subGraph_degree_add G p u0
        omega
      · have hdiff := trailDiff_eq w hw_trail true u0
        rw [htoFin, hcol_diff V G p u0, hlen_eq, if_neg hne0, if_pos rfl, if_pos rfl] at hdiff
        simp only [hnot_ev, decide_false, Bool.xor_false, boolSgn, ↓reduceIte] at hdiff
        have hsum := subGraph_degree_add G p u0
        omega

/-- Edges belonging to connected component `C` of `G`. -/
noncomputable def compEdges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent) : Finset (Sym2 V) :=
  open Classical in
  G.edgeFinset.filter fun e => ∃ v ∈ e, G.connectedComponentMk v = C

/-- Observation 4 on an arbitrary finite graph `G`, applied per connected component with a chosen
designated vertex `chooseBad C` in each component `C`. -/
lemma euler_graph {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (chooseBad : G.ConnectedComponent → V)
    (hchoose : ∀ C, G.connectedComponentMk (chooseBad C) = C) :
    ∃ p : Sym2 V → Bool,
      ∀ (C : G.ConnectedComponent),
        (((∃ v : V, G.connectedComponentMk v = C ∧ Odd (G.degree v)) ∨
          Even (compEdges G C).card) →
          ∀ v : V, G.connectedComponentMk v = C →
            2 * (subGraph G p true).degree v ≤ G.degree v + 1 ∧
            2 * (subGraph G p false).degree v ≤ G.degree v + 1) ∧
        (((∀ v : V, G.connectedComponentMk v = C → Even (G.degree v)) ∧
          Odd (compEdges G C).card) →
          (∀ v : V, G.connectedComponentMk v = C → v ≠ chooseBad C →
            2 * (subGraph G p true).degree v = G.degree v ∧
            2 * (subGraph G p false).degree v = G.degree v) ∧
          2 * (subGraph G p true).degree (chooseBad C) = G.degree (chooseBad C) + 2 ∧
          2 * (subGraph G p false).degree (chooseBad C) + 2 = G.degree (chooseBad C)) := by
  classical
  have hcomp_col : ∀ C : G.ConnectedComponent,
      let VC := {x : V // G.connectedComponentMk x = C}
      let GC : SimpleGraph VC := G.induce {x : V | G.connectedComponentMk x = C}
      ∃ pC : Sym2 VC → Bool,
        ((∃ v : VC, Odd (GC.degree v)) ∨ Even GC.edgeFinset.card →
          ∀ v : VC, 2 * (subGraph GC pC true).degree v ≤ GC.degree v + 1 ∧
                    2 * (subGraph GC pC false).degree v ≤ GC.degree v + 1) ∧
        ((∀ v : VC, Even (GC.degree v)) ∧ Odd GC.edgeFinset.card →
          (∀ v : VC, v ≠ ⟨chooseBad C, hchoose C⟩ →
            2 * (subGraph GC pC true).degree v = GC.degree v ∧
            2 * (subGraph GC pC false).degree v = GC.degree v) ∧
          2 * (subGraph GC pC true).degree ⟨chooseBad C, hchoose C⟩ =
            GC.degree ⟨chooseBad C, hchoose C⟩ + 2 ∧
          2 * (subGraph GC pC false).degree ⟨chooseBad C, hchoose C⟩ + 2 =
            GC.degree ⟨chooseBad C, hchoose C⟩) := by
    intro C
    let VC := {x : V // G.connectedComponentMk x = C}
    let GC : SimpleGraph VC := G.induce {x : V | G.connectedComponentMk x = C}
    have hGC_conn : GC.Connected := by
      have : Nonempty VC := ⟨⟨chooseBad C, hchoose C⟩⟩
      have hlift : ∀ {x y : V} (w : G.Walk x y) (hx : G.connectedComponentMk x = C)
          (hy : G.connectedComponentMk y = C), GC.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y w
        induction w with
        | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy rest ih =>
          intro hx hz
          have hy : G.connectedComponentMk y = C :=
            (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hxy)).symm.trans hx
          have h1 : GC.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
          exact (SimpleGraph.Adj.reachable h1).trans (ih hy hz)
      refine SimpleGraph.Connected.mk fun a b => ?_
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (a.property.trans b.property.symm)
      exact hlift w a.property b.property
    exact euler_connected GC hGC_conn ⟨chooseBad C, hchoose C⟩
  choose pC hpC using hcomp_col
  let f : V → V → Bool := fun x y =>
    if h : G.connectedComponentMk x = G.connectedComponentMk y then
      pC (G.connectedComponentMk x) s(⟨x, rfl⟩, ⟨y, h.symm⟩)
    else false
  have hpC_symm : ∀ (x y : V) (Cx Cy : G.ConnectedComponent) (h : Cx = Cy)
      (hx : G.connectedComponentMk x = Cx) (hy : G.connectedComponentMk y = Cy),
      pC Cx s(⟨x, hx⟩, ⟨y, hy.trans h.symm⟩) = pC Cy s(⟨y, hy⟩, ⟨x, hx.trans h⟩) := by
    rintro x y Cx _ rfl hx hy
    rw [Sym2.eq_swap]
  have hfsym : ∀ x y : V, f x y = f y x := by
    intro x y
    dsimp [f]
    by_cases h : G.connectedComponentMk x = G.connectedComponentMk y
    · rw [dif_pos h, dif_pos h.symm]
      exact hpC_symm x y (G.connectedComponentMk x) (G.connectedComponentMk y) h rfl rfl
    · rw [dif_neg h, dif_neg (Ne.symm h)]
  let p : Sym2 V → Bool := Sym2.lift ⟨f, hfsym⟩
  refine ⟨p, fun C => ?_⟩
  let VC := {x : V // G.connectedComponentMk x = C}
  let GC : SimpleGraph VC := G.induce {x : V | G.connectedComponentMk x = C}
  have hdeg_GC : ∀ v : VC, GC.degree v = G.degree v.val := by
    intro ⟨x, hx⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact hy
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      have hyC : G.connectedComponentMk y = C :=
        (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hy)).symm.trans hx
      exact ⟨⟨y, hyC⟩, (SimpleGraph.mem_neighborFinset GC _ _).mpr hy, rfl⟩
  have hsub_GC : ∀ (b : Bool) (v : VC),
      (subGraph GC (pC C) b).degree v = (subGraph G p b).degree v.val := by
    intro b ⟨x, hx⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro ⟨y, hy⟩ hmem
      simp only [subGraph_neighborFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hmem ⊢
      refine ⟨hmem.1, ?_⟩
      change f x y = b
      dsimp [f]
      have hxy : G.connectedComponentMk x = G.connectedComponentMk y := hx.trans hy.symm
      rw [dif_pos hxy]
      subst hx
      exact hmem.2
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro y hy
      simp only [subGraph_neighborFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
      have hyC : G.connectedComponentMk y = C :=
        (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hy.1)).symm.trans hx
      refine ⟨⟨y, hyC⟩, ?_, rfl⟩
      simp only [subGraph_neighborFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      refine ⟨hy.1, ?_⟩
      have hf : f x y = b := hy.2
      dsimp [f] at hf
      have hxy : G.connectedComponentMk x = G.connectedComponentMk y := hx.trans hyC.symm
      rw [dif_pos hxy] at hf
      subst hx
      exact hf
  have hedges_GC : GC.edgeFinset.card = (compEdges G C).card := by
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [compEdges, Sym2.map_mk]
        exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he,
          a.val, Sym2.mem_mk_left _ _, a.property⟩
    · intro e1 _ e2 _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      simp only [compEdges] at he
      obtain ⟨heG, v, hve, hvC⟩ := Finset.mem_filter.mp he
      rw [SimpleGraph.mem_edgeFinset] at heG
      induction e using Sym2.ind with
      | _ x y =>
        have hxC : G.connectedComponentMk x = C := by
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact hvC
          · exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable heG)).trans hvC
        have hyC : G.connectedComponentMk y = C :=
          (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable heG)).symm.trans hxC
        refine ⟨s(⟨x, hxC⟩, ⟨y, hyC⟩), SimpleGraph.mem_edgeFinset.mpr heG, by simp [Sym2.map_mk]⟩
  obtain ⟨h1, h2⟩ := hpC C
  constructor
  · intro hcond v hvC
    have hcond' : (∃ u : VC, Odd (GC.degree u)) ∨ Even GC.edgeFinset.card := by
      rcases hcond with ⟨u, huC, hodd⟩ | hev
      · exact Or.inl ⟨⟨u, huC⟩, by rw [hdeg_GC]; exact hodd⟩
      · exact Or.inr (hedges_GC ▸ hev)
    have hr := h1 hcond' ⟨v, hvC⟩
    rw [hsub_GC true ⟨v, hvC⟩, hsub_GC false ⟨v, hvC⟩, hdeg_GC ⟨v, hvC⟩] at hr
    exact hr
  · intro ⟨hall, hodd⟩
    have hcond' : (∀ u : VC, Even (GC.degree u)) ∧ Odd GC.edgeFinset.card :=
      ⟨fun u => by rw [hdeg_GC]; exact hall u.val u.property, hedges_GC ▸ hodd⟩
    obtain ⟨hother, hbad1, hbad2⟩ := h2 hcond'
    refine ⟨?_, ?_, ?_⟩
    · intro v hvC hne
      have hr := hother ⟨v, hvC⟩ (fun h => hne (congrArg Subtype.val h))
      rw [hsub_GC true ⟨v, hvC⟩, hsub_GC false ⟨v, hvC⟩, hdeg_GC ⟨v, hvC⟩] at hr
      exact hr
    · rw [hsub_GC true ⟨chooseBad C, hchoose C⟩, hdeg_GC ⟨chooseBad C, hchoose C⟩] at hbad1
      exact hbad1
    · rw [hsub_GC false ⟨chooseBad C, hchoose C⟩, hdeg_GC ⟨chooseBad C, hchoose C⟩] at hbad2
      exact hbad2

/-! ### Section 4: Alon-Wei rounding lemma for non-integer degree sums (Lemma 2 (i), (ii)) -/

noncomputable def fracEdges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) : Finset (Sym2 V) :=
  open Classical in
  G.edgeFinset.filter fun e => 0 < w e ∧ w e < 1

noncomputable def fracDeg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (v : V) : ℕ :=
  open Classical in
  ((G.neighborFinset v).filter fun u => 0 < w s(v, u) ∧ w s(v, u) < 1).card

def wSum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (v : V) : ℝ :=
  ∑ u ∈ G.neighborFinset v, w s(v, u)

lemma twice_fracEdges_eq_sum_fracDeg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    2 * (fracEdges G w).card = ∑ v : V, fracDeg G w v := by
  classical
  let F : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ 0 < w s(u, v) ∧ w s(u, v) < 1
      symm := ⟨fun _ _ h => ⟨(G.adj_comm _ _).mp h.1, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩ }
  have hF_edges : F.edgeFinset = fracEdges G w := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, fracEdges, Finset.mem_filter]
      rfl
  have hF_deg : ∀ v : V, F.degree v = fracDeg G w v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold fracDeg
    congr 1
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    rfl
  rw [← hF_edges, ← SimpleGraph.sum_degrees_eq_twice_card_edges F]
  exact Finset.sum_congr rfl fun v _ => hF_deg v

lemma alon_wei_round {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hnonint : ∀ v : V, ∀ m : ℤ, (G.degree v : ℝ) * q ≠ (m : ℝ)) :
    ∃ p : Sym2 V → Bool,
      (∀ v : V, (G.degree v : ℝ) * q - 1 < ((subGraph G p true).degree v : ℝ) ∧
                ((subGraph G p true).degree v : ℝ) < (G.degree v : ℝ) * q + 1) ∧
      (∀ u v : V, G.Adj u v →
        ((subGraph G p true).degree u : ℝ) < (G.degree u : ℝ) * q →
        ((subGraph G p true).degree v : ℝ) < (G.degree v : ℝ) * q →
        p s(u, v) = true) := by
  classical
  let Good (w : Sym2 V → ℝ) : Prop :=
    (∀ e ∈ G.edgeFinset, 0 ≤ w e ∧ w e ≤ 1) ∧
    (∀ v : V, 2 ≤ fracDeg G w v → wSum G w v = (G.degree v : ℝ) * q) ∧
    (∀ v : V, fracDeg G w v ≤ 1 → ∀ w' : Sym2 V → ℝ,
      (∀ e ∈ G.edgeFinset, e ∉ fracEdges G w → w' e = w e) →
      (∀ e ∈ fracEdges G w, 0 ≤ w' e ∧ w' e ≤ 1) →
      |wSum G w' v - (G.degree v : ℝ) * q| < 1)
  have hGood_init : Good (fun _ => q) := by
    refine ⟨fun _ _ => ⟨hq0.le, hq1.le⟩, ?_, ?_⟩
    · intro v _
      simp [wSum, SimpleGraph.card_neighborFinset_eq_degree]
    · intro v hv1 w' _ hbd
      have hfd_eq : fracDeg G (fun _ => q) v = G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        unfold fracDeg
        congr 1
        ext u
        simp [hq0, hq1]
      rw [hfd_eq] at hv1
      have hdeg_pos : 0 < G.degree v := by
        by_contra h0
        have hd0 : G.degree v = 0 := by omega
        have hbad := hnonint v 0
        simp [hd0] at hbad
      have hdeg1 : G.degree v = 1 := by omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg1
      obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp hdeg1
      have hu0_adj : G.Adj v u0 := by
        rw [← SimpleGraph.mem_neighborFinset, hu0]
        exact Finset.mem_singleton_self u0
      have he_frac : s(v, u0) ∈ fracEdges G (fun _ => q) := by
        simp only [fracEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨hu0_adj, hq0, hq1⟩
      have hbd0 := hbd s(v, u0) he_frac
      have hsum' : wSum G w' v = w' s(v, u0) := by
        simp [wSum, hu0]
      have hd1 : (G.degree v : ℝ) = 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hu0]
        simp
      rw [hsum', hd1, one_mul, abs_lt]
      constructor <;> linarith
  have hreduce : ∀ m : ℕ, ∀ w : Sym2 V → ℝ, Good w → (fracEdges G w).card ≤ m →
      ∃ w1 : Sym2 V → ℝ, Good w1 ∧
        (fracEdges G w1).card ≤ (Finset.univ.filter fun v : V => 2 ≤ fracDeg G w1 v).card := by
    intro m
    induction m with
    | zero =>
      intro w hw hm
      exact ⟨w, hw, Nat.le_trans hm (Nat.zero_le _)⟩
    | succ m ih =>
      intro w hw hm
      by_cases hle : (fracEdges G w).card ≤ (Finset.univ.filter fun v : V => 2 ≤ fracDeg G w v).card
      · exact ⟨w, hw, hle⟩
      · let E := {e : Sym2 V // e ∈ fracEdges G w}
        let U := {v : V // 2 ≤ fracDeg G w v}
        have hlt_card : Fintype.card U < Fintype.card E := by
          simp only [E, U, Fintype.card_coe]
          have hU : Fintype.card {v : V // 2 ≤ fracDeg G w v} =
              (Finset.univ.filter fun v : V => 2 ≤ fracDeg G w v).card := by
            rw [Fintype.card_subtype]
          rw [hU]
          omega
        let L : (E → ℝ) →ₗ[ℝ] (U → ℝ) :=
          { toFun := fun α u => ∑ e : E, if u.val ∈ e.val then α e else 0
            map_add' := fun α β => by
              ext u
              simp only [Pi.add_apply, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e _ => ?_
              split_ifs <;> ring
            map_smul' := fun r α => by
              ext u
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => ?_
              split_ifs <;> ring }
        have hnot_inj : ¬ Function.Injective L := by
          intro hinj
          have hfin := LinearMap.finrank_le_finrank_of_injective hinj
          rw [Module.finrank_pi, Module.finrank_pi] at hfin
          omega
        obtain ⟨α1, α2, hLeq, hne12⟩ : ∃ α1 α2 : E → ℝ, L α1 = L α2 ∧ α1 ≠ α2 := by
          by_contra hall
          push Not at hall
          exact hnot_inj fun a b hab => hall a b hab
        let α : E → ℝ := α1 - α2
        have hα_ne : α ≠ 0 := sub_ne_zero.mpr hne12
        have hLα : L α = 0 := by
          change L (α1 - α2) = 0
          rw [map_sub, hLeq, sub_self]
        let S : Finset E := Finset.univ.filter fun e => α e ≠ 0
        have hS_ne : S.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hα_ne
          ext e
          by_contra hne
          have : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩
          rw [hemp] at this
          exact Finset.notMem_empty e this
        let step : E → ℝ := fun e => if 0 < α e then (1 - w e.val) / α e else w e.val / (-α e)
        have hstep_pos : ∀ e ∈ S, 0 < step e := by
          intro e he
          have hαe : α e ≠ 0 := (Finset.mem_filter.mp he).2
          have hwe : 0 < w e.val ∧ w e.val < 1 := (Finset.mem_filter.mp e.property).2
          dsimp [step]
          by_cases hp : 0 < α e
          · rw [if_pos hp]; exact div_pos (by linarith) hp
          · rw [if_neg hp]
            have hn : 0 < -α e := by
              have : α e < 0 := lt_of_le_of_ne (not_lt.mp hp) hαe
              linarith
            exact div_pos hwe.1 hn
        obtain ⟨e_min, he_min, hmin⟩ := Finset.exists_min_image S step hS_ne
        let t : ℝ := step e_min
        have ht_pos : 0 < t := hstep_pos e_min he_min
        let w_new : Sym2 V → ℝ := fun e =>
          if h : e ∈ fracEdges G w then w e + t * α ⟨e, h⟩ else w e
        have hw_new_bd : ∀ e ∈ G.edgeFinset, 0 ≤ w_new e ∧ w_new e ≤ 1 := by
          intro e heG
          dsimp [w_new]
          by_cases hf : e ∈ fracEdges G w
          · rw [dif_pos hf]
            have hwe : 0 < w e ∧ w e < 1 := (Finset.mem_filter.mp hf).2
            by_cases hα0 : α ⟨e, hf⟩ = 0
            · rw [hα0, mul_zero, add_zero]; exact ⟨hwe.1.le, hwe.2.le⟩
            · have hmemS : ⟨e, hf⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα0⟩
              have htle : t ≤ step ⟨e, hf⟩ := hmin ⟨e, hf⟩ hmemS
              dsimp [step] at htle
              by_cases hp : 0 < α ⟨e, hf⟩
              · rw [if_pos hp] at htle
                have hmul : t * α ⟨e, hf⟩ ≤ 1 - w e := (le_div_iff₀ hp).mp htle
                have hpos' : 0 < t * α ⟨e, hf⟩ := mul_pos ht_pos hp
                exact ⟨by linarith, by linarith⟩
              · rw [if_neg hp] at htle
                have hn : 0 < -α ⟨e, hf⟩ := by
                  have : α ⟨e, hf⟩ < 0 := lt_of_le_of_ne (not_lt.mp hp) hα0
                  linarith
                have hmul : t * (-α ⟨e, hf⟩) ≤ w e := (le_div_iff₀ hn).mp htle
                have hpos' : 0 < t * (-α ⟨e, hf⟩) := mul_pos ht_pos hn
                exact ⟨by linarith, by linarith⟩
          · rw [dif_neg hf]; exact hw.1 e heG
        have he_min_not_frac : e_min.val ∉ fracEdges G w_new := by
          intro hmem
          have hbd := (Finset.mem_filter.mp hmem).2
          have hαe : α e_min ≠ 0 := (Finset.mem_filter.mp he_min).2
          have hval : w_new e_min.val = w e_min.val + t * α e_min := by
            simp [w_new, e_min.property]
          dsimp [t, step] at hval
          by_cases hp : 0 < α e_min
          · rw [if_pos hp, div_mul_cancel₀ _ hp.ne'] at hval
            linarith
          · rw [if_neg hp] at hval
            have hn : -α e_min ≠ 0 := by intro h0; apply hαe; linarith
            have hcalc : w e_min.val / (-α e_min) * α e_min = -w e_min.val := by
              field_simp [hn]
            rw [hcalc] at hval
            linarith
        have hfrac_sub : fracEdges G w_new ⊆ (fracEdges G w).erase e_min.val := by
          intro e he
          rw [Finset.mem_erase]
          refine ⟨fun heq => he_min_not_frac (heq ▸ he), ?_⟩
          have ⟨heG, h0, h1⟩ := Finset.mem_filter.mp he
          by_cases hf : e ∈ fracEdges G w
          · exact hf
          · exfalso
            have heq : w_new e = w e := by simp [w_new, hf]
            rw [heq] at h0 h1
            exact hf (Finset.mem_filter.mpr ⟨heG, h0, h1⟩)
        have hcard_lt : (fracEdges G w_new).card ≤ m := by
          have h1 := Finset.card_le_card hfrac_sub
          rw [Finset.card_erase_of_mem e_min.property] at h1
          have hpos : 0 < (fracEdges G w).card := Finset.card_pos.mpr ⟨e_min.val, e_min.property⟩
          omega
        have hsum_pres : ∀ v : V, 2 ≤ fracDeg G w v → wSum G w_new v = wSum G w v := by
          intro v hv2
          let αext : Sym2 V → ℝ := fun e => if h : e ∈ fracEdges G w then α ⟨e, h⟩ else 0
          have hdiff : wSum G w_new v - wSum G w v = t * L α ⟨v, hv2⟩ := by
            unfold wSum
            rw [← Finset.sum_sub_distrib]
            have hlhs : ∑ u ∈ G.neighborFinset v, (w_new s(v, u) - w s(v, u)) =
                ∑ u ∈ (G.neighborFinset v).filter (fun u => s(v, u) ∈ fracEdges G w),
                  t * αext s(v, u) := by
              rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset v)
                (fun u => s(v, u) ∈ fracEdges G w)]
              have hzero : ∑ u ∈ (G.neighborFinset v).filter (fun u => ¬ s(v, u) ∈ fracEdges G w),
                  (w_new s(v, u) - w s(v, u)) = 0 := by
                refine Finset.sum_eq_zero fun u hu => ?_
                have hnf := (Finset.mem_filter.mp hu).2
                simp [w_new, hnf]
              rw [hzero, add_zero]
              refine Finset.sum_congr rfl fun u hu => ?_
              have hf := (Finset.mem_filter.mp hu).2
              simp [w_new, αext, hf]
            have hrhs : t * L α ⟨v, hv2⟩ =
                ∑ e ∈ (Finset.univ : Finset E).filter (fun e => v ∈ e.val), t * α e := by
              change t * (∑ e : E, if v ∈ e.val then α e else 0) = _
              rw [← Finset.sum_filter, Finset.mul_sum]
            rw [hlhs, hrhs]
            refine Finset.sum_bij (fun u hu => ⟨s(v, u), (Finset.mem_filter.mp hu).2⟩)
              ?_ ?_ ?_ (fun u hu => by simp [αext, (Finset.mem_filter.mp hu).2])
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact Sym2.mem_mk_left v u
            · intro u1 _ u2 _ heq
              have hval := congrArg Subtype.val heq
              dsimp at hval
              rw [Sym2.eq_iff] at hval
              rcases hval with ⟨_, h⟩ | ⟨rfl, h⟩
              · exact h
              · exact h
            · intro e he
              have hve : v ∈ e.val := (Finset.mem_filter.mp he).2
              have ⟨heG, hw0, hw1⟩ := Finset.mem_filter.mp e.property
              rcases e with ⟨e0, he0⟩
              induction e0 using Sym2.ind with
              | _ x y =>
                have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp heG
                rcases Sym2.mem_iff.mp hve with rfl | rfl
                · refine ⟨y, Finset.mem_filter.mpr
                    ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, he0⟩, rfl⟩
                · refine ⟨x, Finset.mem_filter.mpr
                    ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((G.adj_comm _ _).mp hadj),
                      by rw [Sym2.eq_swap]; exact he0⟩, Subtype.ext Sym2.eq_swap⟩
          rw [hLα, Pi.zero_apply, mul_zero] at hdiff
          linarith
        have hfd_le : ∀ v : V, fracDeg G w_new v ≤ fracDeg G w v := by
          intro v
          unfold fracDeg
          refine Finset.card_le_card fun u hu => ?_
          have ⟨huN, h0, h1⟩ := Finset.mem_filter.mp hu
          refine Finset.mem_filter.mpr ⟨huN, ?_⟩
          have heG : s(v, u) ∈ G.edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v u).mp huN)
          have heF : s(v, u) ∈ fracEdges G w_new := Finset.mem_filter.mpr ⟨heG, h0, h1⟩
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hfrac_sub heF))).2
        have hw_new_good : Good w_new := by
          refine ⟨hw_new_bd, ?_, ?_⟩
          · intro v hv2
            have hv2_old : 2 ≤ fracDeg G w v := le_trans hv2 (hfd_le v)
            rw [hsum_pres v hv2_old, hw.2.1 v hv2_old]
          · intro v hv1 w' heq_out hbd_in
            by_cases hv2_old : 2 ≤ fracDeg G w v
            · have hsum_v : wSum G w_new v = (G.degree v : ℝ) * q := by
                rw [hsum_pres v hv2_old, hw.2.1 v hv2_old]
              rw [← hsum_v]
              unfold wSum
              rw [← Finset.sum_sub_distrib]
              have hsplit : ∑ u ∈ G.neighborFinset v, (w' s(v, u) - w_new s(v, u)) =
                  ∑ u ∈ (G.neighborFinset v).filter (fun u => 0 < w_new s(v, u) ∧ w_new s(v, u) < 1),
                    (w' s(v, u) - w_new s(v, u)) := by
                rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset v)
                  (fun u => 0 < w_new s(v, u) ∧ w_new s(v, u) < 1)]
                have h0 : ∑ u ∈ (G.neighborFinset v).filter
                    (fun u => ¬ (0 < w_new s(v, u) ∧ w_new s(v, u) < 1)),
                    (w' s(v, u) - w_new s(v, u)) = 0 := by
                  refine Finset.sum_eq_zero fun u hu => ?_
                  have ⟨huN, hnf⟩ := Finset.mem_filter.mp hu
                  have heG : s(v, u) ∈ G.edgeFinset :=
                    SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v u).mp huN)
                  have henf : s(v, u) ∉ fracEdges G w_new := fun hm => hnf (Finset.mem_filter.mp hm).2
                  rw [heq_out s(v, u) heG henf, sub_self]
                rw [h0, add_zero]
              rw [hsplit]
              set Fv := (G.neighborFinset v).filter (fun u => 0 < w_new s(v, u) ∧ w_new s(v, u) < 1)
              have hcard_le1 : Fv.card ≤ 1 := hv1
              rcases Nat.eq_zero_or_pos Fv.card with hc0 | hcpos
              · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty, abs_zero]
                norm_num
              · have hc1 : Fv.card = 1 := by omega
                obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp hc1
                have hu0_mem : u0 ∈ Fv := hu0 ▸ Finset.mem_singleton_self u0
                have ⟨hu0N, hw0, hw1⟩ := Finset.mem_filter.mp hu0_mem
                have heG : s(v, u0) ∈ G.edgeFinset :=
                  SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v u0).mp hu0N)
                have heF : s(v, u0) ∈ fracEdges G w_new := Finset.mem_filter.mpr ⟨heG, hw0, hw1⟩
                have ⟨h0', h1'⟩ := hbd_in s(v, u0) heF
                rw [hu0, Finset.sum_singleton, abs_lt]
                constructor <;> linarith
            · have hv1_old : fracDeg G w v ≤ 1 := by omega
              refine hw.2.2 v hv1_old w' ?_ ?_
              · intro e heG hnf
                have hnf' : e ∉ fracEdges G w_new :=
                  fun hm => hnf (Finset.mem_of_mem_erase (hfrac_sub hm))
                rw [heq_out e heG hnf']
                simp [w_new, hnf]
              · intro e heF
                by_cases hf' : e ∈ fracEdges G w_new
                · exact hbd_in e hf'
                · have heG := (Finset.mem_filter.mp heF).1
                  rw [heq_out e heG hf']
                  exact hw_new_bd e heG
        exact ih w_new hw_new_good hcard_lt
  obtain ⟨w, hw_good, hw_term⟩ := hreduce (fracEdges G (fun _ => q)).card (fun _ => q) hGood_init le_rfl
  have hdeg_02 : ∀ v : V, fracDeg G w v = 0 ∨ fracDeg G w v = 2 := by
    have hhs := twice_fracEdges_eq_sum_fracDeg G w
    have hsplit : ∑ v : V, fracDeg G w v =
        (∑ v ∈ Finset.univ.filter (fun v : V => 2 ≤ fracDeg G w v), fracDeg G w v) +
        (∑ v ∈ Finset.univ.filter (fun v : V => ¬ 2 ≤ fracDeg G w v), fracDeg G w v) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => 2 ≤ fracDeg G w v) _).symm
    have hge2 : 2 * (Finset.univ.filter fun v : V => 2 ≤ fracDeg G w v).card ≤
        ∑ v ∈ Finset.univ.filter (fun v : V => 2 ≤ fracDeg G w v), fracDeg G w v := by
      calc 2 * (Finset.univ.filter fun v : V => 2 ≤ fracDeg G w v).card
          = ∑ _v ∈ Finset.univ.filter (fun v : V => 2 ≤ fracDeg G w v), 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Finset.univ.filter (fun v : V => 2 ≤ fracDeg G w v), fracDeg G w v :=
            Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    have hrest0 : ∑ v ∈ Finset.univ.filter (fun v : V => ¬ 2 ≤ fracDeg G w v), fracDeg G w v = 0 := by
      omega
    have hge2_eq : ∑ v ∈ Finset.univ.filter (fun v : V => 2 ≤ fracDeg G w v), fracDeg G w v =
        ∑ _v ∈ Finset.univ.filter (fun v : V => 2 ≤ fracDeg G w v), 2 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]; omega
    intro v
    by_cases hv2 : 2 ≤ fracDeg G w v
    · right
      have hv_mem : v ∈ Finset.univ.filter (fun v : V => 2 ≤ fracDeg G w v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩
      by_contra hne2
      have hgt : 2 < fracDeg G w v := by omega
      have hstrict : ∑ _u ∈ Finset.univ.filter (fun u : V => 2 ≤ fracDeg G w u), 2 <
          ∑ u ∈ Finset.univ.filter (fun u : V => 2 ≤ fracDeg G w u), fracDeg G w u :=
        Finset.sum_lt_sum (fun u hu => (Finset.mem_filter.mp hu).2) ⟨v, hv_mem, hgt⟩
      omega
    · left
      have hv_mem : v ∈ Finset.univ.filter (fun v : V => ¬ 2 ≤ fracDeg G w v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩
      exact Finset.sum_eq_zero_iff.mp hrest0 v hv_mem
  let p0 : Sym2 V → Bool := fun e => if 1 / 2 ≤ w e then true else false
  let w_round : Sym2 V → ℝ := fun e => if p0 e = true then 1 else 0
  have hsum_round : ∀ (p : Sym2 V → Bool) (v : V),
      wSum G (fun e => if p e = true then (1 : ℝ) else 0) v = ((subGraph G p true).degree v : ℝ) := by
    intro p v
    unfold wSum
    rw [← SimpleGraph.card_neighborFinset_eq_degree, subGraph_neighborFinset, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> rfl
  have hp0_bound : ∀ v : V,
      (G.degree v : ℝ) * q - 1 < ((subGraph G p0 true).degree v : ℝ) ∧
      ((subGraph G p0 true).degree v : ℝ) < (G.degree v : ℝ) * q + 1 := by
    intro v
    rw [← hsum_round p0 v]
    have habs : |wSum G w_round v - (G.degree v : ℝ) * q| < 1 := by
      rcases hdeg_02 v with hd0 | hd2
      · refine hw_good.2.2 v (by omega) w_round ?_ ?_
        · intro e heG hnf
          have ⟨h0, h1⟩ := hw_good.1 e heG
          have h01 : w e = 0 ∨ w e = 1 := by
            by_contra hnot
            push Not at hnot
            exact hnf (Finset.mem_filter.mpr ⟨heG, lt_of_le_of_ne h0 (Ne.symm hnot.1),
              lt_of_le_of_ne h1 hnot.2⟩)
          rcases h01 with h | h <;> (simp only [w_round, p0, h]; norm_num)
        · intro e _
          dsimp [w_round]; split_ifs <;> norm_num
      · rw [← hw_good.2.1 v (by omega)]
        unfold wSum
        rw [← Finset.sum_sub_distrib]
        set Fv := (G.neighborFinset v).filter (fun u => 0 < w s(v, u) ∧ w s(v, u) < 1)
        have hsplit : ∑ u ∈ G.neighborFinset v, (w_round s(v, u) - w s(v, u)) =
            ∑ u ∈ Fv, (w_round s(v, u) - w s(v, u)) := by
          rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset v)
            (fun u => 0 < w s(v, u) ∧ w s(v, u) < 1)]
          have h0 : ∑ u ∈ (G.neighborFinset v).filter (fun u => ¬ (0 < w s(v, u) ∧ w s(v, u) < 1)),
              (w_round s(v, u) - w s(v, u)) = 0 := by
            refine Finset.sum_eq_zero fun u hu => ?_
            have ⟨huN, hnf⟩ := Finset.mem_filter.mp hu
            have heG : s(v, u) ∈ G.edgeFinset :=
              SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v u).mp huN)
            have ⟨h0, h1⟩ := hw_good.1 s(v, u) heG
            have h01 : w s(v, u) = 0 ∨ w s(v, u) = 1 := by
              by_contra hnot
              push Not at hnot
              exact hnf ⟨lt_of_le_of_ne h0 (Ne.symm hnot.1), lt_of_le_of_ne h1 hnot.2⟩
            rcases h01 with h | h <;> (simp only [w_round, p0, h]; norm_num)
          rw [h0, add_zero]
        rw [hsplit]
        obtain ⟨u1, u2, hne12, hFv⟩ := Finset.card_eq_two.mp hd2
        have hFv' : Fv = {u1, u2} := hFv
        rw [hFv', Finset.sum_pair hne12]
        have hu1_mem : u1 ∈ Fv := hFv' ▸ Finset.mem_insert_self u1 {u2}
        have hu2_mem : u2 ∈ Fv := hFv' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u2)
        have ⟨_, hw1_0, hw1_1⟩ := Finset.mem_filter.mp hu1_mem
        have ⟨_, hw2_0, hw2_1⟩ := Finset.mem_filter.mp hu2_mem
        have hnot_both_half : ¬ (w s(v, u1) = 1 / 2 ∧ w s(v, u2) = 1 / 2) := by
          rintro ⟨h1h, h2h⟩
          let rest := (G.neighborFinset v).filter (fun u => ¬ (0 < w s(v, u) ∧ w s(v, u) < 1))
          have hrest_int : ∃ m : ℤ, ∑ u ∈ rest, w s(v, u) = (m : ℝ) := by
            refine ⟨(rest.filter fun u => w s(v, u) = 1).card, ?_⟩
            rw [Finset.card_filter]
            push_cast
            refine Finset.sum_congr rfl fun u hu => ?_
            have ⟨huN, hnf⟩ := Finset.mem_filter.mp hu
            have heG : s(v, u) ∈ G.edgeFinset :=
              SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v u).mp huN)
            have ⟨h0, h1⟩ := hw_good.1 s(v, u) heG
            have h01 : w s(v, u) = 0 ∨ w s(v, u) = 1 := by
              by_contra hnot
              push Not at hnot
              exact hnf ⟨lt_of_le_of_ne h0 (Ne.symm hnot.1), lt_of_le_of_ne h1 hnot.2⟩
            rcases h01 with h | h <;> simp [h]
          obtain ⟨m, hm⟩ := hrest_int
          have htot : wSum G w v = ((m + 1 : ℤ) : ℝ) := by
            unfold wSum
            rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset v)
              (fun u => 0 < w s(v, u) ∧ w s(v, u) < 1)]
            change (∑ u ∈ Fv, w s(v, u)) + (∑ u ∈ rest, w s(v, u)) = _
            rw [hFv', Finset.sum_pair hne12, h1h, h2h, hm]
            push_cast; ring
          rw [hw_good.2.1 v (by omega)] at htot
          exact hnonint v (m + 1) htot
        have herr_le : ∀ x : ℝ, 0 < x → x < 1 →
            |(if (if 1 / 2 ≤ x then true else false) = true then (1 : ℝ) else 0) - x| ≤ 1 / 2 := by
          intro x hx0 hx1
          by_cases hx : 1 / 2 ≤ x
          · rw [if_pos hx, if_pos rfl, abs_le]; constructor <;> linarith
          · rw [if_neg hx, if_neg (by decide), abs_le]; constructor <;> linarith
        have herr_lt : ∀ x : ℝ, 0 < x → x < 1 → x ≠ 1 / 2 →
            |(if (if 1 / 2 ≤ x then true else false) = true then (1 : ℝ) else 0) - x| < 1 / 2 := by
          intro x hx0 hx1 hne
          by_cases hx : 1 / 2 ≤ x
          · have hgt : 1 / 2 < x := lt_of_le_of_ne hx (Ne.symm hne)
            rw [if_pos hx, if_pos rfl, abs_lt]; constructor <;> linarith
          · rw [if_neg hx, if_neg (by decide), abs_lt]; constructor <;> linarith
        have htri := abs_add_le (w_round s(v, u1) - w s(v, u1)) (w_round s(v, u2) - w s(v, u2))
        by_cases h1h : w s(v, u1) = 1 / 2
        · have h2ne : w s(v, u2) ≠ 1 / 2 := fun h2h => hnot_both_half ⟨h1h, h2h⟩
          have ha := herr_le _ hw1_0 hw1_1
          have hb := herr_lt _ hw2_0 hw2_1 h2ne
          dsimp [w_round, p0] at htri ⊢
          linarith
        · have ha := herr_lt _ hw1_0 hw1_1 h1h
          have hb := herr_le _ hw2_0 hw2_1
          dsimp [w_round, p0] at htri ⊢
          linarith
    have ⟨h1, h2⟩ := abs_lt.mp habs
    exact ⟨by linarith, by linarith⟩
  -- Greedy augmentation to ensure property (ii)
  have haug : ∀ m : ℕ, ∀ p : Sym2 V → Bool,
      (∀ v : V, (G.degree v : ℝ) * q - 1 < ((subGraph G p true).degree v : ℝ) ∧
                ((subGraph G p true).degree v : ℝ) < (G.degree v : ℝ) * q + 1) →
      G.edgeFinset.card - (subGraph G p true).edgeFinset.card ≤ m →
      ∃ p' : Sym2 V → Bool,
        (∀ v : V, (G.degree v : ℝ) * q - 1 < ((subGraph G p' true).degree v : ℝ) ∧
                  ((subGraph G p' true).degree v : ℝ) < (G.degree v : ℝ) * q + 1) ∧
        (∀ u v : V, G.Adj u v →
          ((subGraph G p' true).degree u : ℝ) < (G.degree u : ℝ) * q →
          ((subGraph G p' true).degree v : ℝ) < (G.degree v : ℝ) * q →
          p' s(u, v) = true) := by
    intro m
    induction m with
    | zero =>
      intro p hp hm
      refine ⟨p, hp, fun u v huv _ _ => ?_⟩
      by_contra hne
      have hsub : (subGraph G p true).edgeFinset ⊆ G.edgeFinset.erase s(u, v) := by
        intro e he
        rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
        rw [SimpleGraph.mem_edgeFinset] at he
        refine ⟨?_, ?_⟩
        · rintro rfl
          exact hne he.2
        · exact SimpleGraph.edgeSet_mono (subGraph_le G p true) he
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr huv)] at hcard
      have hpos : 0 < G.edgeFinset.card :=
        Finset.card_pos.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv⟩
      omega
    | succ m ih =>
      intro p hp hm
      by_cases hex : ∃ u v : V, G.Adj u v ∧
          ((subGraph G p true).degree u : ℝ) < (G.degree u : ℝ) * q ∧
          ((subGraph G p true).degree v : ℝ) < (G.degree v : ℝ) * q ∧
          p s(u, v) ≠ true
      · obtain ⟨u0, v0, huv, hu_lt, hv_lt, hpf⟩ := hex
        let p' : Sym2 V → Bool := fun e => if e = s(u0, v0) then true else p e
        have huv_ne : u0 ≠ v0 := G.ne_of_adj huv
        have hdeg_u0 : (subGraph G p' true).degree u0 = (subGraph G p true).degree u0 + 1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          have hset : (subGraph G p' true).neighborFinset u0 =
              insert v0 ((subGraph G p true).neighborFinset u0) := by
            ext x
            simp only [subGraph_neighborFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
              Finset.mem_insert, p']
            by_cases hx : x = v0
            · subst x; simp [huv]
            · have hne : s(u0, x) ≠ s(u0, v0) := by
                intro h
                rw [Sym2.eq_iff] at h
                rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
                · exact hx rfl
                · exact huv_ne h1
              simp [hx, hne]
          have hnot : v0 ∉ (subGraph G p true).neighborFinset u0 := by
            simp [subGraph_neighborFinset, hpf]
          rw [hset, Finset.card_insert_of_notMem hnot]
        have hdeg_v0 : (subGraph G p' true).degree v0 = (subGraph G p true).degree v0 + 1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          have hset : (subGraph G p' true).neighborFinset v0 =
              insert u0 ((subGraph G p true).neighborFinset v0) := by
            ext x
            simp only [subGraph_neighborFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
              Finset.mem_insert, p']
            by_cases hx : x = u0
            · subst x; simp [(G.adj_comm _ _).mp huv, Sym2.eq_swap]
            · have hne : s(v0, x) ≠ s(u0, v0) := by
                intro h
                rw [Sym2.eq_iff] at h
                rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩
                · exact huv_ne h1.symm
                · exact hx rfl
              simp [hx, hne]
          have hnot : u0 ∉ (subGraph G p true).neighborFinset v0 := by
            simp [subGraph_neighborFinset, Sym2.eq_swap, hpf]
          rw [hset, Finset.card_insert_of_notMem hnot]
        have hdeg_other : ∀ x : V, x ≠ u0 → x ≠ v0 →
            (subGraph G p' true).degree x = (subGraph G p true).degree x := by
          intro x hxu hxv
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1
          ext y
          simp only [subGraph_neighborFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset, p']
          have hne : s(x, y) ≠ s(u0, v0) := by
            intro h
            rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hxu rfl
            · exact hxv rfl
          simp [hne]
        have hp' : ∀ x : V,
            (G.degree x : ℝ) * q - 1 < ((subGraph G p' true).degree x : ℝ) ∧
            ((subGraph G p' true).degree x : ℝ) < (G.degree x : ℝ) * q + 1 := by
          intro x
          by_cases hxu : x = u0
          · subst x
            rw [hdeg_u0]; push_cast
            have ⟨h1, _⟩ := hp u0
            exact ⟨by linarith, by linarith⟩
          · by_cases hxv : x = v0
            · subst x
              rw [hdeg_v0]; push_cast
              have ⟨h1, _⟩ := hp v0
              exact ⟨by linarith, by linarith⟩
            · rw [hdeg_other x hxu hxv]; exact hp x
        have hedges_inc : (subGraph G p' true).edgeFinset =
            insert s(u0, v0) (subGraph G p true).edgeFinset := by
          ext e
          simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert]
          induction e using Sym2.ind with
          | _ x y =>
            change (G.Adj x y ∧ p' s(x, y) = true) ↔ s(x, y) = s(u0, v0) ∨ (G.Adj x y ∧ p s(x, y) = true)
            dsimp [p']
            by_cases he : s(x, y) = s(u0, v0)
            · rw [if_pos he, he]
              have hadj : G.Adj x y := by
                rw [Sym2.eq_iff] at he
                rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact huv
                · exact (G.adj_comm _ _).mp huv
              simp [hadj]
            · simp [he]
        have hnot_mem : s(u0, v0) ∉ (subGraph G p true).edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset]
          intro h; exact hpf h.2
        have hle_G : (subGraph G p' true).edgeFinset.card ≤ G.edgeFinset.card :=
          Finset.card_le_card fun e he =>
            SimpleGraph.mem_edgeFinset.mpr
              (SimpleGraph.edgeSet_mono (subGraph_le G p' true) (SimpleGraph.mem_edgeFinset.mp he))
        have hcard' : (subGraph G p' true).edgeFinset.card =
            (subGraph G p true).edgeFinset.card + 1 := by
          rw [hedges_inc, Finset.card_insert_of_notMem hnot_mem]
        exact ih p' hp' (by omega)
      · push Not at hex
        exact ⟨p, hp, hex⟩
  exact haug _ p0 hp0_bound le_rfl

/-! ### Section 5: Component parity and bad-component elimination -/

lemma even_compEdges_of_deg_mod4 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    (h4 : ∀ v : V, G.connectedComponentMk v = C → 4 ∣ G.degree v) :
    Even (compEdges G C).card := by
  classical
  let VC := {x : V // G.connectedComponentMk x = C}
  let GC : SimpleGraph VC := G.induce {x : V | G.connectedComponentMk x = C}
  have hdeg_GC : ∀ v : VC, GC.degree v = G.degree v.val := by
    intro ⟨x, hx⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact hy
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      have hyC : G.connectedComponentMk y = C :=
        (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hy)).symm.trans hx
      exact ⟨⟨y, hyC⟩, (SimpleGraph.mem_neighborFinset GC _ _).mpr hy, rfl⟩
  have hedges_GC : GC.edgeFinset.card = (compEdges G C).card := by
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [compEdges, Sym2.map_mk]
        exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he,
          a.val, Sym2.mem_mk_left _ _, a.property⟩
    · intro e1 _ e2 _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      simp only [compEdges] at he
      obtain ⟨heG, v, hve, hvC⟩ := Finset.mem_filter.mp he
      rw [SimpleGraph.mem_edgeFinset] at heG
      induction e using Sym2.ind with
      | _ x y =>
        have hxC : G.connectedComponentMk x = C := by
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact hvC
          · exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable heG)).trans hvC
        have hyC : G.connectedComponentMk y = C :=
          (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable heG)).symm.trans hxC
        refine ⟨s(⟨x, hxC⟩, ⟨y, hyC⟩), SimpleGraph.mem_edgeFinset.mpr heG, by simp [Sym2.map_mk]⟩
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges GC
  have hdvd4 : 4 ∣ ∑ v : VC, GC.degree v :=
    Finset.dvd_sum fun v _ => by rw [hdeg_GC v]; exact h4 v.val v.property
  rw [hsum, hedges_GC] at hdvd4
  obtain ⟨m, hm⟩ := hdvd4
  exact ⟨m, by omega⟩

def flipEdge {V : Type} [DecidableEq V] (p : Sym2 V → Bool) (v u : V) (e : Sym2 V) : Bool :=
  if e = s(v, u) then !(p e) else p e

lemma flipEdge_degrees {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : Sym2 V → Bool) (b : Bool) {v u : V} (hvu : (subGraph H p b).Adj v u) :
    let p' := flipEdge p v u
    (subGraph H p' b).degree v + 1 = (subGraph H p b).degree v ∧
    (subGraph H p' b).degree u + 1 = (subGraph H p b).degree u ∧
    (subGraph H p' (!b)).degree v = (subGraph H p (!b)).degree v + 1 ∧
    (subGraph H p' (!b)).degree u = (subGraph H p (!b)).degree u + 1 ∧
    (∀ x : V, x ≠ v → x ≠ u → ∀ c : Bool,
      (subGraph H p' c).degree x = (subGraph H p c).degree x) := by
  have huv_H : H.Adj v u := hvu.1
  have hp_vu : p s(v, u) = b := hvu.2
  have hne_vu : v ≠ u := H.ne_of_adj huv_H
  have hnb : !b ≠ b := by cases b <;> decide
  have hdec_b : ∀ a c : V, (a = v ∧ c = u) ∨ (a = u ∧ c = v) →
      (subGraph H (flipEdge p v u) b).degree a + 1 = (subGraph H p b).degree a := by
    intro a c hac
    have haH : H.Adj a c := by
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv_H
      · exact (H.adj_comm _ _).mp huv_H
    have hsa : s(a, c) = s(v, u) := by
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    have hne_ac : a ≠ c := H.ne_of_adj haH
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : (subGraph H (flipEdge p v u) b).neighborFinset a =
        ((subGraph H p b).neighborFinset a).erase c := by
      ext x
      simp only [subGraph_neighborFinset, Finset.mem_filter, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset]
      dsimp only [flipEdge]
      by_cases hxc : x = c
      · subst x
        rw [hsa, if_pos rfl, hp_vu]
        simp
      · have hne : s(a, x) ≠ s(v, u) := by
          rw [← hsa]
          intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact hxc rfl
          · exact hne_ac h1
        rw [if_neg hne]
        simp [hxc]
    have hc_mem : c ∈ (subGraph H p b).neighborFinset a := by
      simp [subGraph_neighborFinset, SimpleGraph.mem_neighborFinset, haH, hsa, hp_vu]
    rw [hset, Finset.card_erase_add_one hc_mem]
  have hinc_nb : ∀ a c : V, (a = v ∧ c = u) ∨ (a = u ∧ c = v) →
      (subGraph H (flipEdge p v u) (!b)).degree a = (subGraph H p (!b)).degree a + 1 := by
    intro a c hac
    have h1 := subGraph_degree_add H (flipEdge p v u) a
    have h2 := subGraph_degree_add H p a
    have h3 := hdec_b a c hac
    cases b
    · change (subGraph H (flipEdge p v u) true).degree a = (subGraph H p true).degree a + 1
      omega
    · change (subGraph H (flipEdge p v u) false).degree a = (subGraph H p false).degree a + 1
      omega
  refine ⟨hdec_b v u (Or.inl ⟨rfl, rfl⟩), hdec_b u v (Or.inr ⟨rfl, rfl⟩),
    hinc_nb v u (Or.inl ⟨rfl, rfl⟩), hinc_nb u v (Or.inr ⟨rfl, rfl⟩), ?_⟩
  intro x hxv hxu c
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [subGraph_neighborFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  dsimp only [flipEdge]
  have hne : s(x, y) ≠ s(v, u) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hxv rfl
    · exact hxu rfl
  rw [if_neg hne]

def isBadComp {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (BadNode : V → ℕ → Prop) (p : Sym2 V → Bool) (b : Bool)
    (C : (subGraph H p b).ConnectedComponent) : Prop :=
  Odd (compEdges (subGraph H p b) C).card ∧
  ∀ v : V, (subGraph H p b).connectedComponentMk v = C →
    Even ((subGraph H p b).degree v) ∧ BadNode v ((subGraph H p b).degree v)

noncomputable def numBadSide {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (BadNode : V → ℕ → Prop) (p : Sym2 V → Bool) (b : Bool) : ℕ :=
  open Classical in
  (Finset.univ.filter fun C : (subGraph H p b).ConnectedComponent =>
    isBadComp H BadNode p b C).card

noncomputable def numBad {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (BadNode : V → ℕ → Prop) (p : Sym2 V → Bool) : ℕ :=
  numBadSide H BadNode p true + numBadSide H BadNode p false

/-- Unified bad-component elimination lemma (used in both `k = 3` and `k = 4`). -/
lemma elim_bad_components {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (Valid : (Sym2 V → Bool) → Prop) (BadNode : V → ℕ → Prop)
    (p0 : Sym2 V → Bool) (hp0 : Valid p0)
    (hstep : ∀ (p : Sym2 V → Bool) (b : Bool) (C : (subGraph H p b).ConnectedComponent),
      Valid p → isBadComp H BadNode p b C →
      ∃ v u1 u2 : V,
        (subGraph H p b).connectedComponentMk v = C ∧
        u1 ≠ u2 ∧ (subGraph H p b).Adj v u1 ∧ (subGraph H p b).Adj v u2 ∧
        Odd ((subGraph H p (!b)).degree v) ∧
        Odd ((subGraph H p (!b)).degree u1) ∧
        Odd ((subGraph H p (!b)).degree u2) ∧
        Valid (flipEdge p v u1) ∧ Valid (flipEdge p v u2)) :
    ∃ p : Sym2 V → Bool, Valid p ∧
      (∀ b : Bool, ∀ C : (subGraph H p b).ConnectedComponent, ¬ isBadComp H BadNode p b C) := by
  classical
  suffices key : ∀ m : ℕ, ∀ p : Sym2 V → Bool, Valid p → numBad H BadNode p ≤ m →
      ∃ p' : Sym2 V → Bool, Valid p' ∧
        (∀ b : Bool, ∀ C : (subGraph H p' b).ConnectedComponent, ¬ isBadComp H BadNode p' b C) by
    exact key (numBad H BadNode p0) p0 hp0 le_rfl
  intro m
  induction m with
  | zero =>
    intro p hp hm
    refine ⟨p, hp, fun b C hbad => ?_⟩
    have hmem : C ∈ Finset.univ.filter (fun C' : (subGraph H p b).ConnectedComponent =>
        isBadComp H BadNode p b C') := Finset.mem_filter.mpr ⟨Finset.mem_univ C, hbad⟩
    have hpos : 0 < numBadSide H BadNode p b := Finset.card_pos.mpr ⟨C, hmem⟩
    unfold numBad at hm
    cases b <;> omega
  | succ m ih =>
    intro p hp hm
    by_cases hnone : ∀ b : Bool, ∀ C : (subGraph H p b).ConnectedComponent, ¬ isBadComp H BadNode p b C
    · exact ⟨p, hp, hnone⟩
    · push Not at hnone
      obtain ⟨b, C0, hC0_bad⟩ := hnone
      obtain ⟨v, u1, u2, hvC0, hu12, hvu1, hvu2, hodd_v, hodd_u1, hodd_u2, hval1, hval2⟩ :=
        hstep p b C0 hp hC0_bad
      let Hb := subGraph H p b
      let Ho := subGraph H p (!b)
      -- Choose u in {u1, u2} so that after flipping (v, u), the new (!b)-component of v has an odd-degree vertex
      obtain ⟨u, hvu_b, hval_u, hex_odd_after⟩ :
          ∃ u : V, Hb.Adj v u ∧ Valid (flipEdge p v u) ∧
            ∃ w : V, (subGraph H (flipEdge p v u) (!b)).Reachable v w ∧
              Odd ((subGraph H (flipEdge p v u) (!b)).degree w) := by
        by_cases hr1 : Ho.Reachable v u1
        · by_cases hr2 : Ho.Reachable v u2
          · refine ⟨u1, hvu1, hval1, u2, ?_, ?_⟩
            · refine hr2.mono fun x y hxy => ?_
              have hne : s(x, y) ≠ s(v, u1) := by
                intro heq
                have hp1 : p s(x, y) = !b := hxy.2
                rw [heq, hvu1.2] at hp1
                cases b <;> cases hp1
              exact ⟨hxy.1, by simp [flipEdge, hne, hxy.2]⟩
            · have hne_u2v : u2 ≠ v := (H.ne_of_adj hvu2.1).symm
              have hdeg := (flipEdge_degrees H p b hvu1).2.2.2.2 u2 hne_u2v hu12.symm (!b)
              rw [hdeg]; exact hodd_u2
          · obtain ⟨w, hwv, hreach_vw, hodd_w⟩ := exists_other_odd_degree_in_comp Ho hodd_v
            have hwu2 : w ≠ u2 := fun h => hr2 (h ▸ hreach_vw)
            refine ⟨u2, hvu2, hval2, w, ?_, ?_⟩
            · refine hreach_vw.mono fun x y hxy => ?_
              have hne : s(x, y) ≠ s(v, u2) := by
                intro heq
                have hp2 : p s(x, y) = !b := hxy.2
                rw [heq, hvu2.2] at hp2
                cases b <;> cases hp2
              exact ⟨hxy.1, by simp [flipEdge, hne, hxy.2]⟩
            · have hdeg := (flipEdge_degrees H p b hvu2).2.2.2.2 w hwv hwu2 (!b)
              rw [hdeg]; exact hodd_w
        · obtain ⟨w, hwv, hreach_vw, hodd_w⟩ := exists_other_odd_degree_in_comp Ho hodd_v
          have hwu1 : w ≠ u1 := fun h => hr1 (h ▸ hreach_vw)
          refine ⟨u1, hvu1, hval1, w, ?_, ?_⟩
          · refine hreach_vw.mono fun x y hxy => ?_
            have hne : s(x, y) ≠ s(v, u1) := by
              intro heq
              have hp1 : p s(x, y) = !b := hxy.2
              rw [heq, hvu1.2] at hp1
              cases b <;> cases hp1
            exact ⟨hxy.1, by simp [flipEdge, hne, hxy.2]⟩
          · have hdeg := (flipEdge_degrees H p b hvu1).2.2.2.2 w hwv hwu1 (!b)
            rw [hdeg]; exact hodd_w
      let p' := flipEdge p v u
      let Hb' := subGraph H p' b
      let Ho' := subGraph H p' (!b)
      have hdegs := flipEdge_degrees H p b hvu_b
      have hHb'_eq : Hb' = Hb.deleteEdges {s(v, u)} := by
        ext x y
        simp only [Hb', Hb, subGraph, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
          p', flipEdge]
        by_cases he : s(x, y) = s(v, u)
        · rw [if_pos he, he, hvu_b.2]
          simp
        · rw [if_neg he]; simp [he]
      have h2conn : Hb'.Reachable v u := by
        rw [hHb'_eq]
        refine two_edge_connected_of_even_deg Hb hvu_b fun z hz => ?_
        have hzC : Hb.connectedComponentMk z = C0 :=
          (SimpleGraph.ConnectedComponent.sound hz).symm.trans hvC0
        exact (hC0_bad.2 z hzC).1
      have hreach_b_iff : ∀ x y : V, Hb'.Reachable x y ↔ Hb.Reachable x y := by
        intro x y
        constructor
        · intro hr; exact hr.mono (hHb'_eq ▸ SimpleGraph.deleteEdges_le _)
        · intro ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a c d hac _ ih =>
            by_cases he : s(a, c) = s(v, u)
            · rw [Sym2.eq_iff] at he
              rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h2conn.trans ih
              · exact h2conn.symm.trans ih
            · have hac' : Hb'.Adj a c := by
                rw [hHb'_eq, SimpleGraph.deleteEdges_adj]
                exact ⟨hac, he⟩
              exact (SimpleGraph.Adj.reachable hac').trans ih
      -- Side b: strictly fewer bad components
      have hlt_b : numBadSide H BadNode p' b < numBadSide H BadNode p b := by
        let Sb' := Finset.univ.filter fun C : Hb'.ConnectedComponent => isBadComp H BadNode p' b C
        let Sb := Finset.univ.filter fun C : Hb.ConnectedComponent => isBadComp H BadNode p b C
        have hC0_in : C0 ∈ Sb := Finset.mem_filter.mpr ⟨Finset.mem_univ C0, hC0_bad⟩
        have hle_er : Sb'.card ≤ (Sb.erase C0).card := by
          refine Finset.card_le_card_of_injOn (fun C' => Hb.connectedComponentMk C'.out) ?_ ?_
          · intro C' hC'
            have hbad' : isBadComp H BadNode p' b C' := (Finset.mem_filter.mp hC').2
            have hC'_out : Hb'.connectedComponentMk C'.out = C' := Quot.out_eq C'
            have hne_C0 : Hb.connectedComponentMk C'.out ≠ C0 := by
              intro heq
              have hrv : Hb.Reachable C'.out v :=
                SimpleGraph.ConnectedComponent.exact (heq.trans hvC0.symm)
              have hrv' : Hb'.Reachable C'.out v := (hreach_b_iff _ _).mpr hrv
              have hvC' : Hb'.connectedComponentMk v = C' :=
                (SimpleGraph.ConnectedComponent.sound hrv').symm.trans hC'_out
              have hev_v' := (hbad'.2 v hvC').1
              have hev_v := (hC0_bad.2 v hvC0).1
              have hdv := hdegs.1
              obtain ⟨k1, hk1⟩ := hev_v
              obtain ⟨k2, hk2⟩ := hev_v'
              dsimp only [p'] at hk2
              omega
            have hnot_vu : ∀ x : V, Hb.connectedComponentMk x = Hb.connectedComponentMk C'.out →
                x ≠ v ∧ x ≠ u := by
              intro x hx
              constructor
              · intro hxv; subst x; exact hne_C0 (hx.symm.trans hvC0)
              · intro hxu; subst x
                have huC0 : Hb.connectedComponentMk u = C0 :=
                  (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hvu_b)).symm.trans hvC0
                exact hne_C0 (hx.symm.trans huC0)
            have hsame_comp : ∀ x : V,
                Hb.connectedComponentMk x = Hb.connectedComponentMk C'.out ↔
                Hb'.connectedComponentMk x = C' := by
              intro x
              exact ⟨fun h => (SimpleGraph.ConnectedComponent.sound ((hreach_b_iff _ _).mpr
                (SimpleGraph.ConnectedComponent.exact h))).trans hC'_out,
                fun h => SimpleGraph.ConnectedComponent.sound ((hreach_b_iff _ _).mp
                (SimpleGraph.ConnectedComponent.exact (h.trans hC'_out.symm)))⟩
            have hedges_eq : compEdges Hb (Hb.connectedComponentMk C'.out) = compEdges Hb' C' := by
              ext e
              simp only [compEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
              constructor
              · rintro ⟨heHb, x, hxe, hxC⟩
                have ⟨hxv, hxu⟩ := hnot_vu x hxC
                have hne_e : e ≠ s(v, u) := by
                  rintro rfl
                  rcases Sym2.mem_iff.mp hxe with rfl | rfl
                  · exact hxv rfl
                  · exact hxu rfl
                have heHb' : e ∈ Hb'.edgeSet := by
                  rw [hHb'_eq, SimpleGraph.edgeSet_deleteEdges]
                  exact ⟨heHb, hne_e⟩
                exact ⟨heHb', x, hxe, (hsame_comp x).mp hxC⟩
              · rintro ⟨heHb', x, hxe, hxC'⟩
                have heHb : e ∈ Hb.edgeSet :=
                  SimpleGraph.edgeSet_mono (hHb'_eq ▸ SimpleGraph.deleteEdges_le _) heHb'
                exact ⟨heHb, x, hxe, (hsame_comp x).mpr hxC'⟩
            rw [Finset.mem_coe, Finset.mem_erase]
            refine ⟨hne_C0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
            · rw [hedges_eq]; exact hbad'.1
            · intro x hx
              have ⟨hxv, hxu⟩ := hnot_vu x hx
              have hdegx := hdegs.2.2.2.2 x hxv hxu b
              rw [← hdegx]
              exact hbad'.2 x ((hsame_comp x).mp hx)
          · intro C1 _ C2 _ heq
            have hr : Hb.Reachable C1.out C2.out := SimpleGraph.ConnectedComponent.exact heq
            have hr' : Hb'.Reachable C1.out C2.out := (hreach_b_iff _ _).mpr hr
            calc C1 = Hb'.connectedComponentMk C1.out := (Quot.out_eq C1).symm
              _ = Hb'.connectedComponentMk C2.out := SimpleGraph.ConnectedComponent.sound hr'
              _ = C2 := Quot.out_eq C2
        have hpos : 0 < Sb.card := Finset.card_pos.mpr ⟨C0, hC0_in⟩
        rw [Finset.card_erase_of_mem hC0_in] at hle_er
        change Sb'.card < Sb.card
        omega
      -- Side !b: number of bad components does not increase
      have hle_o : numBadSide H BadNode p' (!b) ≤ numBadSide H BadNode p (!b) := by
        let So' := Finset.univ.filter fun D : Ho'.ConnectedComponent => isBadComp H BadNode p' (!b) D
        let So := Finset.univ.filter fun D : Ho.ConnectedComponent => isBadComp H BadNode p (!b) D
        have hHo_le : Ho ≤ Ho' := by
          intro x y hxy
          have hne : s(x, y) ≠ s(v, u) := by
            intro heq
            have hp_xy : p s(x, y) = !b := hxy.2
            rw [heq, hvu_b.2] at hp_xy
            cases b <;> cases hp_xy
          exact ⟨hxy.1, by simp [p', flipEdge, hne, hxy.2]⟩
        have hHo'_adj : ∀ x y : V, Ho'.Adj x y → Ho.Adj x y ∨ s(x, y) = s(v, u) := by
          intro x y hxy
          by_cases he : s(x, y) = s(v, u)
          · exact Or.inr he
          · left
            refine ⟨hxy.1, ?_⟩
            have hp' := hxy.2
            simp [p', flipEdge, he] at hp'
            exact hp'
        have hvu_Ho' : Ho'.Adj v u := by
          refine ⟨hvu_b.1, ?_⟩
          simp [p', flipEdge, hvu_b.2]
        have hreach_away : ∀ x y : V, ¬ Ho'.Reachable v x →
            (Ho'.Reachable x y ↔ Ho.Reachable x y) := by
          intro x y hnv
          constructor
          · intro ⟨w⟩
            have hwalk : ∀ {a c : V} (w0 : Ho'.Walk a c), ¬ Ho'.Reachable v a → Ho.Reachable a c := by
              intro a c w0
              induction w0 with
              | nil => intro _; exact SimpleGraph.Reachable.refl _
              | @cons a1 a2 a3 ha12 _ ih =>
                intro hna1
                have ha12_Ho : Ho.Adj a1 a2 := by
                  rcases hHo'_adj a1 a2 ha12 with h | he
                  · exact h
                  · exfalso
                    rw [Sym2.eq_iff] at he
                    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact hna1 (SimpleGraph.Reachable.refl _)
                    · exact hna1 (SimpleGraph.Adj.reachable hvu_Ho')
                have hna2 : ¬ Ho'.Reachable v a2 :=
                  fun hr => hna1 (hr.trans (SimpleGraph.Adj.reachable ha12).symm)
                exact (SimpleGraph.Adj.reachable ha12_Ho).trans (ih hna2)
            exact hwalk w hnv
          · intro hr; exact hr.mono hHo_le
        refine Finset.card_le_card_of_injOn (fun D' => Ho.connectedComponentMk D'.out) ?_ ?_
        · intro D' hD'
          have hbad' : isBadComp H BadNode p' (!b) D' := (Finset.mem_filter.mp hD').2
          have hD'_out : Ho'.connectedComponentMk D'.out = D' := Quot.out_eq D'
          have hnv : ¬ Ho'.Reachable v D'.out := by
            intro hr
            obtain ⟨w, hvw, hodd_w⟩ := hex_odd_after
            have hwD' : Ho'.connectedComponentMk w = D' :=
              (SimpleGraph.ConnectedComponent.sound (hr.symm.trans hvw)).symm.trans hD'_out
            have hev_w := (hbad'.2 w hwD').1
            exact (Nat.not_odd_iff_even.mpr hev_w) hodd_w
          have hsame_comp : ∀ x : V,
              Ho.connectedComponentMk x = Ho.connectedComponentMk D'.out ↔
              Ho'.connectedComponentMk x = D' := by
            intro x
            constructor
            · intro h
              exact (SimpleGraph.ConnectedComponent.sound
                ((SimpleGraph.ConnectedComponent.exact h).mono hHo_le)).trans hD'_out
            · intro h
              have hr' : Ho'.Reachable D'.out x :=
                (SimpleGraph.ConnectedComponent.exact (h.trans hD'_out.symm)).symm
              exact SimpleGraph.ConnectedComponent.sound (((hreach_away D'.out x hnv).mp hr').symm)
          have hnot_vu : ∀ x : V, Ho'.connectedComponentMk x = D' → x ≠ v ∧ x ≠ u := by
            intro x hx
            have hrx : Ho'.Reachable x D'.out :=
              SimpleGraph.ConnectedComponent.exact (hx.trans hD'_out.symm)
            constructor
            · rintro rfl; exact hnv hrx
            · rintro rfl; exact hnv ((SimpleGraph.Adj.reachable hvu_Ho').trans hrx)
          have hedges_eq : compEdges Ho (Ho.connectedComponentMk D'.out) = compEdges Ho' D' := by
            ext e
            simp only [compEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
            constructor
            · rintro ⟨heHo, x, hxe, hxD⟩
              exact ⟨SimpleGraph.edgeSet_mono hHo_le heHo, x, hxe, (hsame_comp x).mp hxD⟩
            · rintro ⟨heHo', x, hxe, hxD'⟩
              have ⟨hxv, hxu⟩ := hnot_vu x hxD'
              have hne_e : e ≠ s(v, u) := by
                rintro rfl
                rcases Sym2.mem_iff.mp hxe with rfl | rfl
                · exact hxv rfl
                · exact hxu rfl
              have heHo : e ∈ Ho.edgeSet := by
                induction e using Sym2.ind with
                | _ a c =>
                  exact (hHo'_adj a c heHo').resolve_right hne_e
              exact ⟨heHo, x, hxe, (hsame_comp x).mpr hxD'⟩
          rw [Finset.mem_coe]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [hedges_eq]; exact hbad'.1
          · intro x hx
            have hxD' : Ho'.connectedComponentMk x = D' := (hsame_comp x).mp hx
            have ⟨hxv, hxu⟩ := hnot_vu x hxD'
            have hdegx := hdegs.2.2.2.2 x hxv hxu (!b)
            rw [← hdegx]
            exact hbad'.2 x hxD'
        · intro D1 hD1 D2 hD2 heq
          have hr : Ho.Reachable D1.out D2.out := SimpleGraph.ConnectedComponent.exact heq
          have hr' : Ho'.Reachable D1.out D2.out := hr.mono hHo_le
          calc D1 = Ho'.connectedComponentMk D1.out := (Quot.out_eq D1).symm
            _ = Ho'.connectedComponentMk D2.out := SimpleGraph.ConnectedComponent.sound hr'
            _ = D2 := Quot.out_eq D2
      have hnum_lt : numBad H BadNode p' < numBad H BadNode p := by
        unfold numBad
        cases b
        · simp only [Bool.not_false] at hle_o; omega
        · simp only [Bool.not_true] at hle_o; omega
      exact ih p' hval_u (by omega)

/-! ### Section 6: Proofs of cases k = 2, k = 3, and k = 4 -/

/-- Case `k = 2`: every graph with minimum degree at least 4 has a `1/2`-majority 3-edge-colouring. -/
lemma case_k2 :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, 2 ^ 2 ≤ G.degree v) →
      ∃ c : Sym2 V → Fin (2 + 1), IsMajCol G 2 c := by
  apply reduce_to_Sk 2 (by omega)
  intro V _ _ G _ hSk
  classical
  have hdeg57 : ∀ v : V, G.degree v = 5 ∨ G.degree v = 7 := by
    intro v
    have ⟨h1, h2, h3⟩ := hSk v
    omega
  have hnonint : ∀ v : V, ∀ m : ℤ, (G.degree v : ℝ) * (1 / 3 : ℝ) ≠ (m : ℝ) := by
    intro v m heq
    have hmul : (G.degree v : ℝ) = 3 * (m : ℝ) := by linarith
    have hint : (G.degree v : ℤ) = 3 * m := by exact_mod_cast hmul
    rcases hdeg57 v with h | h <;> rw [h] at hint <;> omega
  obtain ⟨p0, hp0_bd, _⟩ := alon_wei_round G (1 / 3) (by norm_num) (by norm_num) hnonint
  let H := subGraph G p0 false
  have hdeg_p0_H : ∀ v : V,
      ((G.degree v = 5 ∧ (subGraph G p0 true).degree v ≤ 2 ∧ (H.degree v = 3 ∨ H.degree v = 4)) ∨
       (G.degree v = 7 ∧ (subGraph G p0 true).degree v ≤ 3 ∧ (H.degree v = 4 ∨ H.degree v = 5))) := by
    intro v
    have ⟨hl, hu⟩ := hp0_bd v
    have hsum := subGraph_degree_add G p0 v
    change (subGraph G p0 true).degree v + H.degree v = G.degree v at hsum
    have h1 : (G.degree v : ℝ) * (1 / 3 : ℝ) - 1 < ((subGraph G p0 true).degree v : ℝ) := hl
    have h2 : ((subGraph G p0 true).degree v : ℝ) < (G.degree v : ℝ) * (1 / 3 : ℝ) + 1 := hu
    rcases hdeg57 v with hd | hd
    · left
      rw [hd] at h1 h2 hsum
      have hd_lo : 1 ≤ (subGraph G p0 true).degree v := by
        by_contra hlt; have h0 : (subGraph G p0 true).degree v = 0 := by omega
        rw [h0] at h1; norm_num at h1
      have hd_hi : (subGraph G p0 true).degree v ≤ 2 := by
        by_contra hgt; have h3 : (3 : ℝ) ≤ ((subGraph G p0 true).degree v : ℝ) := by
          exact_mod_cast (show 3 ≤ (subGraph G p0 true).degree v by omega)
        norm_num at h2; linarith
      refine ⟨hd, hd_hi, by omega⟩
    · right
      rw [hd] at h1 h2 hsum
      have hd_lo : 2 ≤ (subGraph G p0 true).degree v := by
        by_contra hlt; have h1' : ((subGraph G p0 true).degree v : ℝ) ≤ 1 := by
          exact_mod_cast (show (subGraph G p0 true).degree v ≤ 1 by omega)
        norm_num at h1; linarith
      have hd_hi : (subGraph G p0 true).degree v ≤ 3 := by
        by_contra hgt; have h4 : (4 : ℝ) ≤ ((subGraph G p0 true).degree v : ℝ) := by
          exact_mod_cast (show 4 ≤ (subGraph G p0 true).degree v by omega)
        norm_num at h2; linarith
      refine ⟨hd, hd_hi, by omega⟩
  obtain ⟨p1, hp1⟩ := euler_graph H (fun C => C.out) (fun C => Quot.out_eq C)
  have hp1_bal : ∀ v : V, 2 * (subGraph H p1 true).degree v ≤ H.degree v + 1 ∧
      2 * (subGraph H p1 false).degree v ≤ H.degree v + 1 := by
    intro v
    let C := H.connectedComponentMk v
    by_cases hodd : ∃ u : V, H.connectedComponentMk u = C ∧ Odd (H.degree u)
    · exact (hp1 C).1 (Or.inl hodd) v rfl
    · push Not at hodd
      have h4 : ∀ u : V, H.connectedComponentMk u = C → 4 ∣ H.degree u := by
        intro u huC
        have hev_u : Even (H.degree u) := Nat.not_odd_iff_even.mp (hodd u huC)
        rcases hdeg_p0_H u with ⟨_, _, h3 | h4⟩ | ⟨_, _, h4 | h5⟩
        · rw [h3] at hev_u; exact absurd hev_u (by decide)
        · rw [h4]
        · rw [h4]
        · rw [h5] at hev_u; exact absurd hev_u (by decide)
      exact (hp1 C).1 (Or.inr (even_compEdges_of_deg_mod4 H C h4)) v rfl
  let c : Sym2 V → Fin 3 := fun e =>
    if p0 e = true then 0 else if p1 e = true then 1 else 2
  refine ⟨c, fun v i => ?_⟩
  have hcol0 : ((G.neighborFinset v).filter fun w => c s(v, w) = 0).card =
      (subGraph G p0 true).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, subGraph_neighborFinset]
    congr 1; ext w
    simp only [Finset.mem_filter, c]
    cases p0 s(v, w) <;> cases p1 s(v, w) <;> simp
  have hcol1 : ((G.neighborFinset v).filter fun w => c s(v, w) = 1).card =
      (subGraph H p1 true).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, subGraph_neighborFinset,
      subGraph_neighborFinset, Finset.filter_filter]
    congr 1; ext w
    simp only [Finset.mem_filter, c]
    cases p0 s(v, w) <;> cases p1 s(v, w) <;> simp
  have hcol2 : ((G.neighborFinset v).filter fun w => c s(v, w) = 2).card =
      (subGraph H p1 false).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, subGraph_neighborFinset,
      subGraph_neighborFinset, Finset.filter_filter]
    congr 1; ext w
    simp only [Finset.mem_filter, c]
    cases p0 s(v, w) <;> cases p1 s(v, w) <;> simp
  have ⟨hb1, hb2⟩ := hp1_bal v
  fin_cases i
  · change 2 * ((G.neighborFinset v).filter fun w => c s(v, w) = 0).card ≤ G.degree v
    rw [hcol0]; rcases hdeg_p0_H v with ⟨hd, h0, _⟩ | ⟨hd, h0, _⟩ <;> omega
  · change 2 * ((G.neighborFinset v).filter fun w => c s(v, w) = 1).card ≤ G.degree v
    rw [hcol1]; rcases hdeg_p0_H v with ⟨hd, _, hH | hH⟩ | ⟨hd, _, hH | hH⟩ <;> omega
  · change 2 * ((G.neighborFinset v).filter fun w => c s(v, w) = 2).card ≤ G.degree v
    rw [hcol2]; rcases hdeg_p0_H v with ⟨hd, _, hH | hH⟩ | ⟨hd, _, hH | hH⟩ <;> omega

/-- Case `k = 3`: every graph with minimum degree at least 9 has a `1/3`-majority 4-edge-colouring. -/
lemma case_k3 :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, 3 ^ 2 ≤ G.degree v) →
      ∃ c : Sym2 V → Fin (3 + 1), IsMajCol G 3 c := by
  apply reduce_to_Sk 3 (by omega)
  intro V _ _ G _ hSk
  classical
  have hdeg3 : ∀ v : V, G.degree v = 11 ∨ G.degree v = 14 ∨ G.degree v = 17 := by
    intro v
    have ⟨h1, h2, h3⟩ := hSk v
    omega
  obtain ⟨p0, hp0⟩ := euler_graph G (fun C => C.out) (fun C => Quot.out_eq C)
  let Valid3 (p : Sym2 V → Bool) : Prop :=
    (∀ v : V, G.degree v = 11 → (subGraph G p true).degree v = 5 ∨ (subGraph G p true).degree v = 6) ∧
    (∀ v : V, G.degree v = 17 → (subGraph G p true).degree v = 8 ∨ (subGraph G p true).degree v = 9) ∧
    (∀ v : V, G.degree v = 14 →
      (subGraph G p true).degree v = 7 ∨
      ((subGraph G p true).degree v = 8 ∧
        ∀ w : V, G.Reachable v w → w ≠ v → (subGraph G p true).degree w = 7))
  have hp0_valid : Valid3 p0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv11
      let C := G.connectedComponentMk v
      have hodd : ∃ u : V, G.connectedComponentMk u = C ∧ Odd (G.degree u) :=
        ⟨v, rfl, by rw [hv11]; exact ⟨5, rfl⟩⟩
      have ⟨h1, h2⟩ := (hp0 C).1 (Or.inl hodd) v rfl
      have hsum := subGraph_degree_add G p0 v
      omega
    · intro v hv17
      let C := G.connectedComponentMk v
      have hodd : ∃ u : V, G.connectedComponentMk u = C ∧ Odd (G.degree u) :=
        ⟨v, rfl, by rw [hv17]; exact ⟨8, rfl⟩⟩
      have ⟨h1, h2⟩ := (hp0 C).1 (Or.inl hodd) v rfl
      have hsum := subGraph_degree_add G p0 v
      omega
    · intro v hv14
      let C := G.connectedComponentMk v
      by_cases hcond : (∃ u : V, G.connectedComponentMk u = C ∧ Odd (G.degree u)) ∨
          Even (compEdges G C).card
      · left
        have ⟨h1, h2⟩ := (hp0 C).1 hcond v rfl
        have hsum := subGraph_degree_add G p0 v
        omega
      · push Not at hcond
        have hall_ev : ∀ u : V, G.connectedComponentMk u = C → Even (G.degree u) :=
          fun u hu => Nat.not_odd_iff_even.mp (hcond.1 u hu)
        have hodd_e : Odd (compEdges G C).card := Nat.not_even_iff_odd.mp hcond.2
        have hall14 : ∀ u : V, G.connectedComponentMk u = C → G.degree u = 14 := by
          intro u hu
          have hev := hall_ev u hu
          rcases hdeg3 u with h | h | h
          · rw [h] at hev; exact absurd hev (by decide)
          · exact h
          · rw [h] at hev; exact absurd hev (by decide)
        obtain ⟨hother, hbad1, _⟩ := (hp0 C).2 ⟨hall_ev, hodd_e⟩
        by_cases hvc : v = C.out
        · right
          have hbad1_v : 2 * (subGraph G p0 true).degree v = G.degree v + 2 := hvc.symm ▸ hbad1
          refine ⟨by omega, fun w hrw hne => ?_⟩
          have hwC : G.connectedComponentMk w = C :=
            (SimpleGraph.ConnectedComponent.sound hrw).symm
          have hdw := (hother w hwC (hvc ▸ hne)).1
          have hw14 := hall14 w hwC
          omega
        · left
          have hdv := (hother v rfl hvc).1
          omega
  let BadNode3 (_ : V) (d : ℕ) : Prop := d = 6
  obtain ⟨p, hp_val, hp_nobad⟩ :=
    elim_bad_components G Valid3 BadNode3 p0 hp0_valid (by
      intro p b C hval hbad
      have hne_C : ∃ v : V, (subGraph G p b).connectedComponentMk v = C := ⟨C.out, Quot.out_eq C⟩
      obtain ⟨v, hvC⟩ := hne_C
      have hv6 : (subGraph G p b).degree v = 6 := (hbad.2 v hvC).2
      have hv11 : ∀ x : V, (subGraph G p b).connectedComponentMk x = C → G.degree x = 11 := by
        intro x hxC
        have hx6 : (subGraph G p b).degree x = 6 := (hbad.2 x hxC).2
        have hsumx := subGraph_degree_add G p x
        rcases hdeg3 x with h11 | h14 | h17
        · exact h11
        · exfalso
          rcases hval.2.2 x h14 with h7 | ⟨h8, hother7⟩
          · cases b <;> omega
          · have hpos : 0 < ((subGraph G p b).neighborFinset x).card := by
              rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
            obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
            have hxy : (subGraph G p b).Adj x y :=
              (SimpleGraph.mem_neighborFinset _ _ _).mp hy
            have hyC : (subGraph G p b).connectedComponentMk y = C :=
              (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hxy)).symm.trans hxC
            have hy6 : (subGraph G p b).degree y = 6 := (hbad.2 y hyC).2
            have hy7 := hother7 y (SimpleGraph.Adj.reachable hxy.1) (G.ne_of_adj hxy.1).symm
            have hsumy := subGraph_degree_add G p y
            have hy14 : G.degree y = 14 := by
              rcases hdeg3 y with h | h | h
              · have := hval.1 y h; omega
              · exact h
              · have := hval.2.1 y h; omega
            cases b <;> omega
        · exfalso
          have := hval.2.1 x h17
          cases b <;> omega
      have hcard_v : 2 ≤ ((subGraph G p b).neighborFinset v).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((subGraph G p b).neighborFinset v).card)
      have hvu1 : (subGraph G p b).Adj v u1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hu1
      have hvu2 : (subGraph G p b).Adj v u2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hu2
      have hu1C : (subGraph G p b).connectedComponentMk u1 = C :=
        (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hvu1)).symm.trans hvC
      have hu2C : (subGraph G p b).connectedComponentMk u2 = C :=
        (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hvu2)).symm.trans hvC
      have hodd_other : ∀ x : V, (subGraph G p b).connectedComponentMk x = C →
          Odd ((subGraph G p (!b)).degree x) := by
        intro x hxC
        have hx11 := hv11 x hxC
        have hx6 := (hbad.2 x hxC).2
        have hsumx := subGraph_degree_add G p x
        have hd5 : (subGraph G p (!b)).degree x = 5 := by
          cases b
          · change (subGraph G p true).degree x = 5; omega
          · change (subGraph G p false).degree x = 5; omega
        rw [hd5]; exact ⟨2, rfl⟩
      have hpres_valid : ∀ u : V, (subGraph G p b).connectedComponentMk u = C →
          (subGraph G p b).Adj v u → Valid3 (flipEdge p v u) := by
        intro u huC hvu
        have hfd := flipEdge_degrees G p b hvu
        have hv11' := hv11 v hvC
        have hu11' := hv11 u huC
        have hu6 := (hbad.2 u huC).2
        have hsum_v := subGraph_degree_add G p v
        have hsum_u := subGraph_degree_add G p u
        refine ⟨?_, ?_, ?_⟩
        · intro x hx11
          by_cases hxv : x = v
          · subst x
            rcases hfd with ⟨hd1, _, hd3, _, _⟩
            cases b
            · change (subGraph G (flipEdge p v u) true).degree v = (subGraph G p true).degree v + 1 at hd3
              omega
            · omega
          · by_cases hxu : x = u
            · subst x
              rcases hfd with ⟨_, hd2, _, hd4, _⟩
              cases b
              · change (subGraph G (flipEdge p v u) true).degree u = (subGraph G p true).degree u + 1 at hd4
                omega
              · omega
            · rw [hfd.2.2.2.2 x hxv hxu true]; exact hval.1 x hx11
        · intro x hx17
          have hxv : x ≠ v := by rintro rfl; omega
          have hxu : x ≠ u := by rintro rfl; omega
          rw [hfd.2.2.2.2 x hxv hxu true]; exact hval.2.1 x hx17
        · intro x hx14
          have hxv : x ≠ v := by rintro rfl; omega
          have hxu : x ≠ u := by rintro rfl; omega
          rw [hfd.2.2.2.2 x hxv hxu true]
          rcases hval.2.2 x hx14 with h7 | ⟨h8, hother7⟩
          · exact Or.inl h7
          · right
            refine ⟨h8, fun w hrw hwx => ?_⟩
            have hw7 := hother7 w hrw hwx
            have hwv : w ≠ v := by intro h; subst w; have := hval.1 v hv11'; omega
            have hwu : w ≠ u := by intro h; subst w; have := hval.1 u hu11'; omega
            rw [hfd.2.2.2.2 w hwv hwu true]; exact hw7
      exact ⟨v, u1, u2, hvC, hu12, hvu1, hvu2, hodd_other v hvC, hodd_other u1 hu1C,
        hodd_other u2 hu2C, hpres_valid u1 hu1C hvu1, hpres_valid u2 hu2C hvu2⟩)
  -- Split each colour subgraph using Observation 4, picking a degree-8 vertex from D_5 as bad vertex when needed
  have hsplit_side : ∀ b : Bool,
      ∃ q : Sym2 V → Bool, ∀ (v : V) (c2 : Bool),
        3 * (subGraph (subGraph G p b) q c2).degree v ≤ G.degree v := by
    intro b
    let Hb := subGraph G p b
    let pickBad : Hb.ConnectedComponent → V := fun C =>
      if h : ∃ w : V, Hb.connectedComponentMk w = C ∧ G.degree w = 17 ∧ Hb.degree w = 8 then
        Classical.choose h
      else C.out
    have hpick : ∀ C : Hb.ConnectedComponent, Hb.connectedComponentMk (pickBad C) = C := by
      intro C
      dsimp [pickBad]
      by_cases h : ∃ w : V, Hb.connectedComponentMk w = C ∧ G.degree w = 17 ∧ Hb.degree w = 8
      · rw [dif_pos h]; exact (Classical.choose_spec h).1
      · rw [dif_neg h]; exact Quot.out_eq C
    obtain ⟨q, hq⟩ := euler_graph Hb pickBad hpick
    refine ⟨q, fun v c2 => ?_⟩
    change 3 * (subGraph Hb q c2).degree v ≤ G.degree v
    let C := Hb.connectedComponentMk v
    have hsum_v := subGraph_degree_add G p v
    have hdeg_Hb : (G.degree v = 11 ∧ (Hb.degree v = 5 ∨ Hb.degree v = 6)) ∨
        (G.degree v = 14 ∧ (Hb.degree v = 6 ∨ Hb.degree v = 7 ∨ Hb.degree v = 8)) ∨
        (G.degree v = 17 ∧ (Hb.degree v = 8 ∨ Hb.degree v = 9)) := by
      dsimp only [Hb]
      rcases hdeg3 v with h11 | h14 | h17
      · left; have := hp_val.1 v h11; refine ⟨h11, by cases b <;> omega⟩
      · right; left; rcases hp_val.2.2 v h14 with h7 | ⟨h8, _⟩ <;> refine ⟨h14, by cases b <;> omega⟩
      · right; right; have := hp_val.2.1 v h17; refine ⟨h17, by cases b <;> omega⟩
    by_cases hcond : (∃ u : V, Hb.connectedComponentMk u = C ∧ Odd (Hb.degree u)) ∨
        Even (compEdges Hb C).card
    · have ⟨h1, h2⟩ := (hq C).1 hcond v rfl
      cases c2 <;> rcases hdeg_Hb with ⟨hG, h | h⟩ | ⟨hG, h | h | h⟩ | ⟨hG, h | h⟩ <;> omega
    · push Not at hcond
      have hall_ev : ∀ u : V, Hb.connectedComponentMk u = C → Even (Hb.degree u) :=
        fun u hu => Nat.not_odd_iff_even.mp (hcond.1 u hu)
      have hodd_e : Odd (compEdges Hb C).card := Nat.not_even_iff_odd.mp hcond.2
      have hex17 : ∃ w : V, Hb.connectedComponentMk w = C ∧ G.degree w = 17 ∧ Hb.degree w = 8 := by
        by_contra hno17
        push Not at hno17
        apply hp_nobad b C
        refine ⟨hodd_e, fun u huC => ⟨hall_ev u huC, ?_⟩⟩
        have hev_u := hall_ev u huC
        have hsum_u := subGraph_degree_add G p u
        rcases hdeg3 u with h11 | h14 | h17
        · have := hp_val.1 u h11
          change Hb.degree u = 6
          have h56 : Hb.degree u = 5 ∨ Hb.degree u = 6 := by dsimp only [Hb]; cases b <;> omega
          rcases h56 with h5 | h6
          · rw [h5] at hev_u; exact absurd hev_u (by decide)
          · exact h6
        · exfalso
          rcases hp_val.2.2 u h14 with h7 | ⟨h8, hother7⟩
          · have h7b : Hb.degree u = 7 := by dsimp only [Hb]; cases b <;> omega
            rw [h7b] at hev_u; exact absurd hev_u (by decide)
          · have hpos : 0 < (Hb.neighborFinset u).card := by
              rw [SimpleGraph.card_neighborFinset_eq_degree]; dsimp only [Hb]; cases b <;> omega
            obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
            have huy : Hb.Adj u y := (SimpleGraph.mem_neighborFinset Hb u y).mp hy
            have hyC : Hb.connectedComponentMk y = C :=
              (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huy)).symm.trans huC
            have hy7 := hother7 y (SimpleGraph.Adj.reachable huy.1) (G.ne_of_adj huy.1).symm
            have hsumy := subGraph_degree_add G p y
            have hy14 : G.degree y = 14 := by
              rcases hdeg3 y with h | h | h
              · have := hp_val.1 y h; omega
              · exact h
              · have := hp_val.2.1 y h; omega
            have hy7b : Hb.degree y = 7 := by dsimp only [Hb]; cases b <;> omega
            exact (Nat.not_odd_iff_even.mpr (hall_ev y hyC)) (by rw [hy7b]; exact ⟨3, rfl⟩)
        · exfalso
          have := hp_val.2.1 u h17
          have h89 : Hb.degree u = 8 ∨ Hb.degree u = 9 := by dsimp only [Hb]; cases b <;> omega
          rcases h89 with h8 | h9
          · exact hno17 u huC h17 h8
          · rw [h9] at hev_u; exact absurd hev_u (by decide)
      obtain ⟨hother, hbad1, hbad2⟩ := (hq C).2 ⟨hall_ev, hodd_e⟩
      by_cases hvp : v = pickBad C
      · have hpk : pickBad C = Classical.choose hex17 := dif_pos hex17
        have hspec : G.degree v = 17 ∧ Hb.degree v = 8 :=
          (hvp.trans hpk).symm ▸ (Classical.choose_spec hex17).2
        have hbad1_v : 2 * (subGraph Hb q true).degree v = Hb.degree v + 2 := hvp.symm ▸ hbad1
        have hbad2_v : 2 * (subGraph Hb q false).degree v + 2 = Hb.degree v := hvp.symm ▸ hbad2
        cases c2 <;> omega
      · have ⟨h1, h2⟩ := hother v rfl hvp
        cases c2 <;> rcases hdeg_Hb with ⟨hG, h | h⟩ | ⟨hG, h | h | h⟩ | ⟨hG, h | h⟩ <;> omega
  obtain ⟨qT, hqT⟩ := hsplit_side true
  obtain ⟨qF, hqF⟩ := hsplit_side false
  let c : Sym2 V → Fin 4 := fun e =>
    if p e = true then (if qT e = true then 0 else 1)
    else (if qF e = true then 2 else 3)
  refine ⟨c, fun v i => ?_⟩
  have hcol : ∀ (idx : Fin 4) (b1 b2 : Bool) (q : Sym2 V → Bool),
      (∀ e, c e = idx ↔ p e = b1 ∧ q e = b2) →
      ((G.neighborFinset v).filter fun w => c s(v, w) = idx).card =
        (subGraph (subGraph G p b1) q b2).degree v := by
    intro idx b1 b2 q hiff
    rw [← SimpleGraph.card_neighborFinset_eq_degree, subGraph_neighborFinset,
      subGraph_neighborFinset, Finset.filter_filter]
    congr 1; ext w
    simp only [Finset.mem_filter, hiff]
  fin_cases i
  · change 3 * ((G.neighborFinset v).filter fun w => c s(v, w) = 0).card ≤ G.degree v
    rw [hcol 0 true true qT (fun e => by dsimp [c]; cases p e <;> cases qT e <;> cases qF e <;> simp)]
    exact hqT v true
  · change 3 * ((G.neighborFinset v).filter fun w => c s(v, w) = 1).card ≤ G.degree v
    rw [hcol 1 true false qT (fun e => by dsimp [c]; cases p e <;> cases qT e <;> cases qF e <;> simp)]
    exact hqT v false
  · change 3 * ((G.neighborFinset v).filter fun w => c s(v, w) = 2).card ≤ G.degree v
    rw [hcol 2 false true qF (fun e => by dsimp [c]; cases p e <;> cases qT e <;> cases qF e <;> simp)]
    exact hqF v true
  · change 3 * ((G.neighborFinset v).filter fun w => c s(v, w) = 3).card ≤ G.degree v
    rw [hcol 3 false false qF (fun e => by dsimp [c]; cases p e <;> cases qT e <;> cases qF e <;> simp)]
    exact hqF v false

/-- Case `k = 4`: every graph with minimum degree at least 16 has a `1/4`-majority 5-edge-colouring. -/
lemma case_k4 :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, 4 ^ 2 ≤ G.degree v) →
      ∃ c : Sym2 V → Fin (4 + 1), IsMajCol G 4 c := by
  apply reduce_to_Sk 4 (by omega)
  intro V _ _ G _ hSk
  classical
  have hdeg4 : ∀ v : V, G.degree v = 19 ∨ G.degree v = 23 ∨ G.degree v = 27 ∨ G.degree v = 31 := by
    intro v
    have ⟨h1, h2, h3⟩ := hSk v
    omega
  have hnonint : ∀ v : V, ∀ m : ℤ, (G.degree v : ℝ) * (1 / 5 : ℝ) ≠ (m : ℝ) := by
    intro v m heq
    have hmul : (G.degree v : ℝ) = 5 * (m : ℝ) := by linarith
    have hint : (G.degree v : ℤ) = 5 * m := by exact_mod_cast hmul
    rcases hdeg4 v with h | h | h | h <;> rw [h] at hint <;> omega
  obtain ⟨p0, hp0_bd, hp0_ii⟩ := alon_wei_round G (1 / 5) (by norm_num) (by norm_num) hnonint
  let H := subGraph G p0 false
  have hdeg_H : ∀ v : V,
      (G.degree v = 19 ∧ (subGraph G p0 true).degree v ≤ 4 ∧ (H.degree v = 15 ∨ H.degree v = 16)) ∨
      (G.degree v = 23 ∧ (subGraph G p0 true).degree v ≤ 5 ∧ (H.degree v = 18 ∨ H.degree v = 19)) ∨
      (G.degree v = 27 ∧ (subGraph G p0 true).degree v ≤ 6 ∧ (H.degree v = 21 ∨ H.degree v = 22)) ∨
      (G.degree v = 31 ∧ (subGraph G p0 true).degree v ≤ 7 ∧ (H.degree v = 24 ∨ H.degree v = 25)) := by
    intro v
    have ⟨hl, hu⟩ := hp0_bd v
    have hsum := subGraph_degree_add G p0 v
    change (subGraph G p0 true).degree v + H.degree v = G.degree v at hsum
    rcases hdeg4 v with hd | hd | hd | hd
    · left
      rw [hd] at hl hu hsum
      have hlo : 3 ≤ (subGraph G p0 true).degree v := by
        by_contra h; have : ((subGraph G p0 true).degree v : ℝ) ≤ 2 := by
          exact_mod_cast (show (subGraph G p0 true).degree v ≤ 2 by omega)
        norm_num at hl; linarith
      have hhi : (subGraph G p0 true).degree v ≤ 4 := by
        by_contra h; have : (5 : ℝ) ≤ ((subGraph G p0 true).degree v : ℝ) := by
          exact_mod_cast (show 5 ≤ (subGraph G p0 true).degree v by omega)
        norm_num at hu; linarith
      exact ⟨hd, hhi, by omega⟩
    · right; left
      rw [hd] at hl hu hsum
      have hlo : 4 ≤ (subGraph G p0 true).degree v := by
        by_contra h; have : ((subGraph G p0 true).degree v : ℝ) ≤ 3 := by
          exact_mod_cast (show (subGraph G p0 true).degree v ≤ 3 by omega)
        norm_num at hl; linarith
      have hhi : (subGraph G p0 true).degree v ≤ 5 := by
        by_contra h; have : (6 : ℝ) ≤ ((subGraph G p0 true).degree v : ℝ) := by
          exact_mod_cast (show 6 ≤ (subGraph G p0 true).degree v by omega)
        norm_num at hu; linarith
      exact ⟨hd, hhi, by omega⟩
    · right; right; left
      rw [hd] at hl hu hsum
      have hlo : 5 ≤ (subGraph G p0 true).degree v := by
        by_contra h; have : ((subGraph G p0 true).degree v : ℝ) ≤ 4 := by
          exact_mod_cast (show (subGraph G p0 true).degree v ≤ 4 by omega)
        norm_num at hl; linarith
      have hhi : (subGraph G p0 true).degree v ≤ 6 := by
        by_contra h; have : (7 : ℝ) ≤ ((subGraph G p0 true).degree v : ℝ) := by
          exact_mod_cast (show 7 ≤ (subGraph G p0 true).degree v by omega)
        norm_num at hu; linarith
      exact ⟨hd, hhi, by omega⟩
    · right; right; right
      rw [hd] at hl hu hsum
      have hlo : 6 ≤ (subGraph G p0 true).degree v := by
        by_contra h; have : ((subGraph G p0 true).degree v : ℝ) ≤ 5 := by
          exact_mod_cast (show (subGraph G p0 true).degree v ≤ 5 by omega)
        norm_num at hl; linarith
      have hhi : (subGraph G p0 true).degree v ≤ 7 := by
        by_contra h; have : (8 : ℝ) ≤ ((subGraph G p0 true).degree v : ℝ) := by
          exact_mod_cast (show 8 ≤ (subGraph G p0 true).degree v by omega)
        norm_num at hu; linarith
      exact ⟨hd, hhi, by omega⟩
  -- Vertices with H.degree in {16, 19, 22, 25} form an independent set in H (by Lemma 2 (ii))
  let isLow (v : V) : Prop :=
    H.degree v = 16 ∨ H.degree v = 19 ∨ H.degree v = 22 ∨ H.degree v = 25
  have hlow_lt : ∀ v : V, isLow v → ((subGraph G p0 true).degree v : ℝ) < (G.degree v : ℝ) * (1 / 5 : ℝ) := by
    intro v hlv
    have hsum := subGraph_degree_add G p0 v
    change (subGraph G p0 true).degree v + H.degree v = G.degree v at hsum
    rcases hdeg_H v with ⟨hG, _, h15 | h16⟩ | ⟨hG, _, h18 | h19⟩ |
        ⟨hG, _, h21 | h22⟩ | ⟨hG, _, h24 | h25⟩ <;> rcases hlv with h | h | h | h <;> try omega
    · have h3 : (subGraph G p0 true).degree v = 3 := by omega
      rw [hG, h3]; norm_num
    · have h4 : (subGraph G p0 true).degree v = 4 := by omega
      rw [hG, h4]; norm_num
    · have h5 : (subGraph G p0 true).degree v = 5 := by omega
      rw [hG, h5]; norm_num
    · have h6 : (subGraph G p0 true).degree v = 6 := by omega
      rw [hG, h6]; norm_num
  have hlow_indep : ∀ u v : V, H.Adj u v → isLow u → isLow v → False := by
    intro u v huv hlu hlv
    have htrue := hp0_ii u v huv.1 (hlow_lt u hlu) (hlow_lt v hlv)
    have hfalse : p0 s(u, v) = false := huv.2
    rw [htrue] at hfalse
    cases hfalse
  -- Step 2: initial 2-colouring p1 of H, picking degree 18 or 22 as bad vertex in all-even odd-edge components
  let chooseBadH : H.ConnectedComponent → V := fun C =>
    if h : ∃ w : V, H.connectedComponentMk w = C ∧ (H.degree w = 18 ∨ H.degree w = 22) then
      Classical.choose h
    else C.out
  have hchooseH : ∀ C : H.ConnectedComponent, H.connectedComponentMk (chooseBadH C) = C := by
    intro C
    dsimp [chooseBadH]
    by_cases h : ∃ w : V, H.connectedComponentMk w = C ∧ (H.degree w = 18 ∨ H.degree w = 22)
    · rw [dif_pos h]; exact (Classical.choose_spec h).1
    · rw [dif_neg h]; exact Quot.out_eq C
  obtain ⟨p1, hp1⟩ := euler_graph H chooseBadH hchooseH
  have hchooseH_18_22 : ∀ C : H.ConnectedComponent,
      (∀ v : V, H.connectedComponentMk v = C → Even (H.degree v)) →
      Odd (compEdges H C).card →
      H.degree (chooseBadH C) = 18 ∨ H.degree (chooseBadH C) = 22 := by
    intro C hall_ev hodd_e
    have hex : ∃ w : V, H.connectedComponentMk w = C ∧ (H.degree w = 18 ∨ H.degree w = 22) := by
      by_contra hno
      push Not at hno
      have h4 : ∀ u : V, H.connectedComponentMk u = C → 4 ∣ H.degree u := by
        intro u huC
        have hev := hall_ev u huC
        have ⟨h18, h22⟩ := hno u huC
        rcases hdeg_H u with ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩
        · rw [h] at hev; exact absurd hev (by decide)
        · rw [h]; decide
        · exact (h18 h).elim
        · rw [h] at hev; exact absurd hev (by decide)
        · rw [h] at hev; exact absurd hev (by decide)
        · exact (h22 h).elim
        · rw [h]; decide
        · rw [h] at hev; exact absurd hev (by decide)
      exact (Nat.not_odd_iff_even.mpr (even_compEdges_of_deg_mod4 H C h4)) hodd_e
    have hch : chooseBadH C = Classical.choose hex := dif_pos hex
    exact hch.symm ▸ (Classical.choose_spec hex).2
  -- Valid4: all-even components of H are frozen at p1; odd-containing components satisfy balanced bounds
  let isAllEvenH (v : V) : Prop := ∀ w : V, H.Reachable v w → Even (H.degree w)
  let Valid4 (p : Sym2 V → Bool) : Prop :=
    (∀ u v : V, H.Adj u v → isAllEvenH u → p s(u, v) = p1 s(u, v)) ∧
    (∀ v : V, ¬ isAllEvenH v →
      2 * (subGraph H p true).degree v ≤ H.degree v + 1 ∧
      2 * (subGraph H p false).degree v ≤ H.degree v + 1)
  have hp1_valid : Valid4 p1 := by
    refine ⟨fun _ _ _ _ => rfl, fun v hnot_ev => ?_⟩
    dsimp only [isAllEvenH] at hnot_ev
    push Not at hnot_ev
    obtain ⟨w, hrw, hodd_w⟩ := hnot_ev
    have hodd_C : ∃ u : V, H.connectedComponentMk u = H.connectedComponentMk v ∧ Odd (H.degree u) :=
      ⟨w, (SimpleGraph.ConnectedComponent.sound hrw).symm, Nat.not_even_iff_odd.mp hodd_w⟩
    exact (hp1 (H.connectedComponentMk v)).1 (Or.inl hodd_C) v rfl
  let BadNode4 (v : V) (d : ℕ) : Prop :=
    (G.degree v = 19 ∧ d = 8) ∨ (G.degree v = 23 ∧ d = 10)
  have hfrozen_deg : ∀ (p : Sym2 V → Bool), Valid4 p → ∀ (b : Bool) (v : V), isAllEvenH v →
      (subGraph H p b).degree v = (subGraph H p1 b).degree v := by
    intro p hp b v hev
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    simp only [subGraph_neighborFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    refine and_congr_right fun hvw => ?_
    rw [hp.1 v w hvw hev]
  -- Eliminate all bad components from subGraph H p true and subGraph H p false
  obtain ⟨p, hp_val, hp_nobad⟩ :=
    elim_bad_components H Valid4 BadNode4 p1 hp1_valid (by
      intro p b C hval hbad
      let Hb := subGraph H p b
      -- C cannot consist solely of deg-8 vertices (since 4 | 8 would make edge count even)
      obtain ⟨v, hvC, hvG23, hv10⟩ : ∃ v : V, Hb.connectedComponentMk v = C ∧
          G.degree v = 23 ∧ Hb.degree v = 10 := by
        by_contra hno
        push Not at hno
        have h4 : ∀ x : V, Hb.connectedComponentMk x = C → 4 ∣ Hb.degree x := by
          intro x hxC
          rcases (hbad.2 x hxC).2 with ⟨_, h8⟩ | ⟨h23, h10⟩
          · change 4 ∣ (subGraph H p b).degree x; rw [h8]; decide
          · exact (hno x hxC h23 h10).elim
        exact (Nat.not_odd_iff_even.mpr (even_compEdges_of_deg_mod4 Hb C h4)) hbad.1
      -- v cannot lie in an all-even component of H
      have hv_not_allEven : ¬ isAllEvenH v := by
        intro hev_v
        let Ch := H.connectedComponentMk v
        have hall_Ch : ∀ x : V, H.connectedComponentMk x = Ch → Even (H.degree x) :=
          fun x hx => hev_v x (SimpleGraph.ConnectedComponent.exact hx.symm)
        have hdeg_p1_v : (subGraph H p1 b).degree v = 10 := by
          rw [← hfrozen_deg p hval b v hev_v]; exact hv10
        have hHdeg_v : H.degree v = 18 := by
          have hevv := hev_v v (SimpleGraph.Reachable.refl v)
          rcases hdeg_H v with ⟨hG, _, _⟩ | ⟨_, _, h18 | h19⟩ | ⟨hG, _, _⟩ | ⟨hG, _, _⟩ <;> try omega
          rw [h19] at hevv; exact absurd hevv (by decide)
        -- If compEdges H Ch were even, then (subGraph H p1 b).degree v = 9, contradicting 10
        have hodd_Ch : Odd (compEdges H Ch).card := by
          by_contra hnot_odd
          have ⟨h1, h2⟩ := (hp1 Ch).1 (Or.inr (Nat.not_odd_iff_even.mp hnot_odd)) v rfl
          have hsum := subGraph_degree_add H p1 v
          cases b <;> omega
        obtain ⟨hother_Ch, hbad1_Ch, hbad2_Ch⟩ := (hp1 Ch).2 ⟨hall_Ch, hodd_Ch⟩
        have hv_is_bad : v = chooseBadH Ch := by
          by_contra hne
          have ⟨h1, h2⟩ := hother_Ch v rfl hne
          cases b <;> omega
        -- Pick neighbor w1 of v in C, then neighbor w2 != v of w1 in C; both have H.degree = 16 (isLow!)
        have hpos_v : 0 < (Hb.neighborFinset v).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
        obtain ⟨w1, hw1⟩ := Finset.card_pos.mp hpos_v
        have hvw1 : Hb.Adj v w1 := (SimpleGraph.mem_neighborFinset Hb v w1).mp hw1
        have hw1_ne_v : w1 ≠ v := (H.ne_of_adj hvw1.1).symm
        have hw1C : Hb.connectedComponentMk w1 = C :=
          (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hvw1)).symm.trans hvC
        have hw1_low : isLow w1 ∧ Hb.degree w1 = 8 := by
          have hw1_Ch : H.connectedComponentMk w1 = Ch :=
            (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hvw1.1)).symm
          have hw1_allEv : isAllEvenH w1 := fun z hz =>
            hev_v z ((SimpleGraph.Adj.reachable hvw1.1).trans hz)
          have hdeg_p1_w1 : (subGraph H p1 b).degree w1 = (subGraph H p b).degree w1 :=
            (hfrozen_deg p hval b w1 hw1_allEv).symm
          have ⟨h1, h2⟩ := hother_Ch w1 hw1_Ch (hv_is_bad ▸ hw1_ne_v)
          rcases (hbad.2 w1 hw1C).2 with ⟨h19, h8⟩ | ⟨h23, h10⟩
          · have hH16 : H.degree w1 = 16 := by cases b <;> omega
            exact ⟨Or.inl hH16, h8⟩
          · exfalso
            have hH20 : H.degree w1 = 20 := by cases b <;> omega
            rcases hdeg_H w1 with ⟨hG, _, _⟩ | ⟨_, _, h18 | h19⟩ | ⟨hG, _, _⟩ | ⟨hG, _, _⟩ <;> omega
        have hcard_w1 : 1 < (Hb.neighborFinset w1).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
        obtain ⟨w2, hw2, hw2_ne_v⟩ := Finset.exists_mem_ne hcard_w1 v
        have hw1w2 : Hb.Adj w1 w2 := (SimpleGraph.mem_neighborFinset Hb w1 w2).mp hw2
        have hw2C : Hb.connectedComponentMk w2 = C :=
          (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hw1w2)).symm.trans hw1C
        have hw2_low : isLow w2 := by
          have hw2_Ch : H.connectedComponentMk w2 = Ch :=
            (SimpleGraph.ConnectedComponent.sound
              ((SimpleGraph.Adj.reachable hvw1.1).trans (SimpleGraph.Adj.reachable hw1w2.1))).symm
          have hw2_allEv : isAllEvenH w2 := fun z hz =>
            hev_v z (((SimpleGraph.Adj.reachable hvw1.1).trans (SimpleGraph.Adj.reachable hw1w2.1)).trans hz)
          have hdeg_p1_w2 : (subGraph H p1 b).degree w2 = (subGraph H p b).degree w2 :=
            (hfrozen_deg p hval b w2 hw2_allEv).symm
          have ⟨h1, h2⟩ := hother_Ch w2 hw2_Ch (hv_is_bad ▸ hw2_ne_v)
          rcases (hbad.2 w2 hw2C).2 with ⟨h19, h8⟩ | ⟨h23, h10⟩
          · have hH16 : H.degree w2 = 16 := by cases b <;> omega
            exact Or.inl hH16
          · exfalso
            have hH20 : H.degree w2 = 20 := by cases b <;> omega
            rcases hdeg_H w2 with ⟨hG, _, _⟩ | ⟨_, _, h18 | h19⟩ | ⟨hG, _, _⟩ | ⟨hG, _, _⟩ <;> omega
        exact hlow_indep w1 w2 hw1w2.1 hw1_low.1 hw2_low
      -- Now v is in an odd-containing component of H, so H.degree v = 19 (isLow!)
      have hHv19 : H.degree v = 19 := by
        have ⟨h1, h2⟩ := hval.2 v hv_not_allEven
        dsimp only [Hb] at hv10
        rcases hdeg_H v with ⟨hG, _, _⟩ | ⟨_, _, h18 | h19⟩ | ⟨hG, _, _⟩ | ⟨hG, _, _⟩ <;> try omega
        cases b <;> omega
      have hodd_v : Odd ((subGraph H p (!b)).degree v) := by
        have hsum := subGraph_degree_add H p v
        dsimp only [Hb] at hv10
        have h9 : (subGraph H p (!b)).degree v = 9 := by
          cases b
          · change (subGraph H p true).degree v = 9; omega
          · change (subGraph H p false).degree v = 9; omega
        rw [h9]; exact ⟨4, rfl⟩
      have hcard_v : 1 < (Hb.neighborFinset v).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp hcard_v
      have hvu1 : Hb.Adj v u1 := (SimpleGraph.mem_neighborFinset Hb v u1).mp hu1
      have hvu2 : Hb.Adj v u2 := (SimpleGraph.mem_neighborFinset Hb v u2).mp hu2
      have hnbr_props : ∀ u : V, Hb.Adj v u →
          ¬ isAllEvenH u ∧ H.degree u = 15 ∧ Hb.degree u = 8 ∧
          Odd ((subGraph H p (!b)).degree u) ∧ Valid4 (flipEdge p v u) := by
        intro u hvu
        have hu_not_ev : ¬ isAllEvenH u := fun hev_u =>
          hv_not_allEven fun z hz => hev_u z ((SimpleGraph.Adj.reachable hvu.1).symm.trans hz)
        have huC : Hb.connectedComponentMk u = C :=
          (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hvu)).symm.trans hvC
        have hu_not_low : ¬ isLow u := fun hlu => hlow_indep v u hvu.1 (Or.inr (Or.inl hHv19)) hlu
        have ⟨hHu15, hHb8⟩ : H.degree u = 15 ∧ Hb.degree u = 8 := by
          have ⟨h1, h2⟩ := hval.2 u hu_not_ev
          rcases (hbad.2 u huC).2 with ⟨h19, h8⟩ | ⟨h23, h10⟩
          · rcases hdeg_H u with ⟨_, _, h15 | h16⟩ | ⟨hG, _, _⟩ | ⟨hG, _, _⟩ | ⟨hG, _, _⟩ <;> try omega
            exact ⟨h15, h8⟩
          · exfalso
            rcases hdeg_H u with ⟨hG, _, _⟩ | ⟨_, _, h18 | h19⟩ | ⟨hG, _, _⟩ | ⟨hG, _, _⟩ <;> try omega
            cases b <;> omega
        have hsum_u := subGraph_degree_add H p u
        have hodd_u : Odd ((subGraph H p (!b)).degree u) := by
          dsimp only [Hb] at hHb8
          have h7 : (subGraph H p (!b)).degree u = 7 := by
            cases b
            · change (subGraph H p true).degree u = 7; omega
            · change (subGraph H p false).degree u = 7; omega
          rw [h7]; exact ⟨3, rfl⟩
        have hval' : Valid4 (flipEdge p v u) := by
          have hfd := flipEdge_degrees H p b hvu
          refine ⟨?_, ?_⟩
          · intro x y hxy hevx
            have hne_e : s(x, y) ≠ s(v, u) := by
              intro he
              rw [Sym2.eq_iff] at he
              rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hv_not_allEven hevx
              · exact hu_not_ev hevx
            simp only [flipEdge, if_neg hne_e]
            exact hval.1 x y hxy hevx
          · intro x hnot_ev
            have hsum_v := subGraph_degree_add H p v
            dsimp only [Hb] at hv10 hHb8
            by_cases hxv : x = v
            · subst x
              rcases hfd with ⟨hd1, _, hd3, _, _⟩
              cases b
              · change (subGraph H (flipEdge p v u) true).degree v = (subGraph H p true).degree v + 1 at hd3
                omega
              · change (subGraph H (flipEdge p v u) false).degree v = (subGraph H p false).degree v + 1 at hd3
                omega
            · by_cases hxu : x = u
              · subst x
                rcases hfd with ⟨_, hd2, _, hd4, _⟩
                cases b
                · change (subGraph H (flipEdge p v u) true).degree u = (subGraph H p true).degree u + 1 at hd4
                  omega
                · change (subGraph H (flipEdge p v u) false).degree u = (subGraph H p false).degree u + 1 at hd4
                  omega
              · rw [hfd.2.2.2.2 x hxv hxu true, hfd.2.2.2.2 x hxv hxu false]
                exact hval.2 x hnot_ev
        exact ⟨hu_not_ev, hHu15, hHb8, hodd_u, hval'⟩
      have h1 := hnbr_props u1 hvu1
      have h2 := hnbr_props u2 hvu2
      exact ⟨v, u1, u2, hvC, hu12, hvu1, hvu2, hodd_v, h1.2.2.2.1, h2.2.2.2.1,
        h1.2.2.2.2, h2.2.2.2.2⟩)
  -- Step 4: split each colour subgraph subGraph H p b using Observation 4
  have hsplit_side : ∀ b : Bool,
      ∃ q : Sym2 V → Bool, ∀ (v : V) (c2 : Bool),
        4 * (subGraph (subGraph H p b) q c2).degree v ≤ G.degree v := by
    intro b
    let Hb := subGraph H p b
    let canBeBad (v : V) : Prop :=
      (G.degree v = 23 ∧ Hb.degree v = 8) ∨
      (G.degree v = 27 ∧ Hb.degree v = 10) ∨
      (G.degree v = 31 ∧ Hb.degree v = 12)
    let pickBad : Hb.ConnectedComponent → V := fun C =>
      if h : ∃ w : V, Hb.connectedComponentMk w = C ∧ canBeBad w then
        Classical.choose h
      else C.out
    have hpick : ∀ C : Hb.ConnectedComponent, Hb.connectedComponentMk (pickBad C) = C := by
      intro C
      dsimp [pickBad]
      by_cases h : ∃ w : V, Hb.connectedComponentMk w = C ∧ canBeBad w
      · rw [dif_pos h]; exact (Classical.choose_spec h).1
      · rw [dif_neg h]; exact Quot.out_eq C
    obtain ⟨q, hq⟩ := euler_graph Hb pickBad hpick
    have hdeg_Hb : ∀ v : V,
        (G.degree v = 19 ∧ (Hb.degree v = 7 ∨ Hb.degree v = 8)) ∨
        (G.degree v = 23 ∧ (Hb.degree v = 8 ∨ Hb.degree v = 9 ∨ Hb.degree v = 10)) ∨
        (G.degree v = 27 ∧ (Hb.degree v = 10 ∨ Hb.degree v = 11 ∨ Hb.degree v = 12)) ∨
        (G.degree v = 31 ∧ (Hb.degree v = 12 ∨ Hb.degree v = 13)) := by
      intro v
      dsimp only [Hb]
      have hsum_v := subGraph_degree_add H p v
      by_cases hev_v : isAllEvenH v
      · have hfr := hfrozen_deg p hp_val b v hev_v
        let Ch := H.connectedComponentMk v
        have hall_Ch : ∀ x : V, H.connectedComponentMk x = Ch → Even (H.degree x) :=
          fun x hx => hev_v x (SimpleGraph.ConnectedComponent.exact hx.symm)
        have hsum1 := subGraph_degree_add H p1 v
        by_cases hev_e : Even (compEdges H Ch).card
        · have ⟨h1, h2⟩ := (hp1 Ch).1 (Or.inr hev_e) v rfl
          rcases hdeg_H v with ⟨hG, _, h | h⟩ | ⟨hG, _, h | h⟩ | ⟨hG, _, h | h⟩ | ⟨hG, _, h | h⟩
          · left; exact ⟨hG, by cases b <;> omega⟩
          · left; exact ⟨hG, by cases b <;> omega⟩
          · right; left; exact ⟨hG, by cases b <;> omega⟩
          · right; left; exact ⟨hG, by cases b <;> omega⟩
          · right; right; left; exact ⟨hG, by cases b <;> omega⟩
          · right; right; left; exact ⟨hG, by cases b <;> omega⟩
          · right; right; right; exact ⟨hG, by cases b <;> omega⟩
          · right; right; right; exact ⟨hG, by cases b <;> omega⟩
        · have hodd_e : Odd (compEdges H Ch).card := Nat.not_even_iff_odd.mp hev_e
          obtain ⟨hother, hbad1, hbad2⟩ := (hp1 Ch).2 ⟨hall_Ch, hodd_e⟩
          by_cases hvc : v = chooseBadH Ch
          · have h1822 : H.degree v = 18 ∨ H.degree v = 22 :=
              hvc.symm ▸ hchooseH_18_22 Ch hall_Ch hodd_e
            have hbad1_v : 2 * (subGraph H p1 true).degree v = H.degree v + 2 := hvc.symm ▸ hbad1
            have hbad2_v : 2 * (subGraph H p1 false).degree v + 2 = H.degree v := hvc.symm ▸ hbad2
            rcases hdeg_H v with ⟨hG, _, h | h⟩ | ⟨hG, _, h | h⟩ | ⟨hG, _, h | h⟩ | ⟨hG, _, h | h⟩ <;>
              rcases h1822 with hc | hc <;> try omega
            · right; left; exact ⟨hG, by cases b <;> omega⟩
            · right; right; left; exact ⟨hG, by cases b <;> omega⟩
          · have ⟨h1, h2⟩ := hother v rfl hvc
            rcases hdeg_H v with ⟨hG, _, h | h⟩ | ⟨hG, _, h | h⟩ | ⟨hG, _, h | h⟩ | ⟨hG, _, h | h⟩
            · left; exact ⟨hG, by cases b <;> omega⟩
            · left; exact ⟨hG, by cases b <;> omega⟩
            · right; left; exact ⟨hG, by cases b <;> omega⟩
            · right; left; exact ⟨hG, by cases b <;> omega⟩
            · right; right; left; exact ⟨hG, by cases b <;> omega⟩
            · right; right; left; exact ⟨hG, by cases b <;> omega⟩
            · right; right; right; exact ⟨hG, by cases b <;> omega⟩
            · right; right; right; exact ⟨hG, by cases b <;> omega⟩
      · have ⟨h1, h2⟩ := hp_val.2 v hev_v
        rcases hdeg_H v with ⟨hG, _, h | h⟩ | ⟨hG, _, h | h⟩ | ⟨hG, _, h | h⟩ | ⟨hG, _, h | h⟩
        · left; exact ⟨hG, by cases b <;> omega⟩
        · left; exact ⟨hG, by cases b <;> omega⟩
        · right; left; exact ⟨hG, by cases b <;> omega⟩
        · right; left; exact ⟨hG, by cases b <;> omega⟩
        · right; right; left; exact ⟨hG, by cases b <;> omega⟩
        · right; right; left; exact ⟨hG, by cases b <;> omega⟩
        · right; right; right; exact ⟨hG, by cases b <;> omega⟩
        · right; right; right; exact ⟨hG, by cases b <;> omega⟩
    refine ⟨q, fun v c2 => ?_⟩
    change 4 * (subGraph Hb q c2).degree v ≤ G.degree v
    let C := Hb.connectedComponentMk v
    by_cases hcond : (∃ u : V, Hb.connectedComponentMk u = C ∧ Odd (Hb.degree u)) ∨
        Even (compEdges Hb C).card
    · have ⟨h1, h2⟩ := (hq C).1 hcond v rfl
      cases c2 <;>
        rcases hdeg_Hb v with ⟨hG, h | h⟩ | ⟨hG, h | h | h⟩ | ⟨hG, h | h | h⟩ | ⟨hG, h | h⟩ <;> omega
    · push Not at hcond
      have hall_ev : ∀ u : V, Hb.connectedComponentMk u = C → Even (Hb.degree u) :=
        fun u hu => Nat.not_odd_iff_even.mp (hcond.1 u hu)
      have hodd_e : Odd (compEdges Hb C).card := Nat.not_even_iff_odd.mp hcond.2
      have hex_canBad : ∃ w : V, Hb.connectedComponentMk w = C ∧ canBeBad w := by
        by_contra hno
        push Not at hno
        -- First check if any vertex in C has G.degree = 27 and Hb.degree = 12
        by_cases hex27 : ∃ x0 : V, Hb.connectedComponentMk x0 = C ∧ G.degree x0 = 27 ∧ Hb.degree x0 = 12
        · obtain ⟨x0, hx0C, hx0G, hx0_12⟩ := hex27
          dsimp only [Hb] at hx0_12
          -- x0 must be in an all-even component Ch of H, and must be chooseBadH Ch!
          have hx0_allEv : isAllEvenH x0 := by
            by_contra hnev
            have ⟨h1, h2⟩ := hp_val.2 x0 hnev
            rcases hdeg_H x0 with ⟨hG, _, _⟩ | ⟨hG, _, _⟩ | ⟨_, _, h21 | h22⟩ | ⟨hG, _, _⟩ <;>
              try omega
            · cases b <;> omega
            · cases b <;> omega
          let Ch := H.connectedComponentMk x0
          have hall_Ch : ∀ y : V, H.connectedComponentMk y = Ch → Even (H.degree y) :=
            fun y hy => hx0_allEv y (SimpleGraph.ConnectedComponent.exact hy.symm)
          have hodd_Ch : Odd (compEdges H Ch).card := by
            by_contra hnot_odd
            have ⟨h1, h2⟩ := (hp1 Ch).1 (Or.inr (Nat.not_odd_iff_even.mp hnot_odd)) x0 rfl
            have hfr := hfrozen_deg p hp_val b x0 hx0_allEv
            rcases hdeg_H x0 with ⟨hG, _, _⟩ | ⟨hG, _, _⟩ | ⟨_, _, h21 | h22⟩ | ⟨hG, _, _⟩ <;>
              try omega
            · cases b <;> omega
            · cases b <;> omega
          obtain ⟨hother_Ch, _, _⟩ := (hp1 Ch).2 ⟨hall_Ch, hodd_Ch⟩
          have hx0_bad : x0 = chooseBadH Ch := by
            by_contra hne
            have ⟨h1, h2⟩ := hother_Ch x0 rfl hne
            have hfr := hfrozen_deg p hp_val b x0 hx0_allEv
            rcases hdeg_H x0 with ⟨hG, _, _⟩ | ⟨hG, _, _⟩ | ⟨_, _, h21 | h22⟩ | ⟨hG, _, _⟩ <;>
              try omega
            cases b <;> omega
          -- Every vertex u in C has Hb.degree u in {8, 12}, so 4 | Hb.degree u, contradicting Odd edge count!
          have h4 : ∀ u : V, Hb.connectedComponentMk u = C → 4 ∣ Hb.degree u := by
            intro u huC
            have hev_u := hall_ev u huC
            have hnot_cb := hno u huC
            rcases hdeg_Hb u with ⟨hG, h7 | h8⟩ | ⟨hG, h8 | h9 | h10⟩ |
                ⟨hG, h10 | h11 | h12⟩ | ⟨hG, h12 | h13⟩
            · rw [h7] at hev_u; exact absurd hev_u (by decide)
            · rw [h8]; decide
            · exact (hnot_cb (Or.inl ⟨hG, h8⟩)).elim
            · rw [h9] at hev_u; exact absurd hev_u (by decide)
            · exfalso
              have hru : H.Reachable x0 u :=
                (SimpleGraph.ConnectedComponent.exact (hx0C.trans huC.symm)).mono (subGraph_le H p b)
              have hu_Ch : H.connectedComponentMk u = Ch :=
                (SimpleGraph.ConnectedComponent.sound hru).symm
              have hu_ne_x0 : u ≠ x0 := by rintro rfl; omega
              have hu_allEv : isAllEvenH u := fun z hz => hx0_allEv z (hru.trans hz)
              have hfr_u := hfrozen_deg p hp_val b u hu_allEv
              have ⟨h1, h2⟩ := hother_Ch u hu_Ch (hx0_bad ▸ hu_ne_x0)
              dsimp only [Hb] at h10
              rcases hdeg_H u with ⟨hG', _, _⟩ | ⟨_, _, h18 | h19⟩ | ⟨hG', _, _⟩ | ⟨hG', _, _⟩ <;>
                try omega
              cases b <;> omega
            · exact (hnot_cb (Or.inr (Or.inl ⟨hG, h10⟩))).elim
            · rw [h11] at hev_u; exact absurd hev_u (by decide)
            · rw [h12]; decide
            · exact (hnot_cb (Or.inr (Or.inr ⟨hG, h12⟩))).elim
            · rw [h13] at hev_u; exact absurd hev_u (by decide)
          exact (Nat.not_odd_iff_even.mpr (even_compEdges_of_deg_mod4 Hb C h4)) hodd_e
        · push Not at hex27
          apply hp_nobad b C
          refine ⟨hodd_e, fun u huC => ⟨hall_ev u huC, ?_⟩⟩
          have hev_u := hall_ev u huC
          have hnot_cb := hno u huC
          rcases hdeg_Hb u with ⟨hG, h7 | h8⟩ | ⟨hG, h8 | h9 | h10⟩ |
              ⟨hG, h10 | h11 | h12⟩ | ⟨hG, h12 | h13⟩
          · rw [h7] at hev_u; exact absurd hev_u (by decide)
          · exact Or.inl ⟨hG, h8⟩
          · exact (hnot_cb (Or.inl ⟨hG, h8⟩)).elim
          · rw [h9] at hev_u; exact absurd hev_u (by decide)
          · exact Or.inr ⟨hG, h10⟩
          · exact (hnot_cb (Or.inr (Or.inl ⟨hG, h10⟩))).elim
          · rw [h11] at hev_u; exact absurd hev_u (by decide)
          · exact (hex27 u huC hG h12).elim
          · exact (hnot_cb (Or.inr (Or.inr ⟨hG, h12⟩))).elim
          · rw [h13] at hev_u; exact absurd hev_u (by decide)
      obtain ⟨hother, hbad1, hbad2⟩ := (hq C).2 ⟨hall_ev, hodd_e⟩
      by_cases hvp : v = pickBad C
      · have hpk : pickBad C = Classical.choose hex_canBad := dif_pos hex_canBad
        have hspec : canBeBad v := (hvp.trans hpk).symm ▸ (Classical.choose_spec hex_canBad).2
        have hbad1_v : 2 * (subGraph Hb q true).degree v = Hb.degree v + 2 := hvp.symm ▸ hbad1
        have hbad2_v : 2 * (subGraph Hb q false).degree v + 2 = Hb.degree v := hvp.symm ▸ hbad2
        cases c2 <;> rcases hspec with ⟨hG, hH⟩ | ⟨hG, hH⟩ | ⟨hG, hH⟩ <;> omega
      · have ⟨h1, h2⟩ := hother v rfl hvp
        cases c2 <;>
          rcases hdeg_Hb v with ⟨hG, h | h⟩ | ⟨hG, h | h | h⟩ | ⟨hG, h | h | h⟩ | ⟨hG, h | h⟩ <;> omega
  obtain ⟨qT, hqT⟩ := hsplit_side true
  obtain ⟨qF, hqF⟩ := hsplit_side false
  let c : Sym2 V → Fin 5 := fun e =>
    if p0 e = true then 0
    else if p e = true then (if qT e = true then 1 else 2)
    else (if qF e = true then 3 else 4)
  refine ⟨c, fun v i => ?_⟩
  have hcol0 : ((G.neighborFinset v).filter fun w => c s(v, w) = 0).card =
      (subGraph G p0 true).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, subGraph_neighborFinset]
    congr 1; ext w
    simp only [Finset.mem_filter, c]
    cases p0 s(v, w) <;> cases p s(v, w) <;> cases qT s(v, w) <;> cases qF s(v, w) <;> simp
  have hcol : ∀ (idx : Fin 5) (b1 b2 : Bool) (q : Sym2 V → Bool),
      (∀ e, c e = idx ↔ p0 e = false ∧ p e = b1 ∧ q e = b2) →
      ((G.neighborFinset v).filter fun w => c s(v, w) = idx).card =
        (subGraph (subGraph H p b1) q b2).degree v := by
    intro idx b1 b2 q hiff
    rw [← SimpleGraph.card_neighborFinset_eq_degree, subGraph_neighborFinset,
      subGraph_neighborFinset, subGraph_neighborFinset, Finset.filter_filter, Finset.filter_filter]
    congr 1; ext w
    simp only [Finset.mem_filter, hiff]
  fin_cases i
  · change 4 * ((G.neighborFinset v).filter fun w => c s(v, w) = 0).card ≤ G.degree v
    rw [hcol0]
    rcases hdeg_H v with ⟨hG, h0, _⟩ | ⟨hG, h0, _⟩ | ⟨hG, h0, _⟩ | ⟨hG, h0, _⟩ <;> omega
  · change 4 * ((G.neighborFinset v).filter fun w => c s(v, w) = 1).card ≤ G.degree v
    rw [hcol 1 true true qT (fun e => by
      dsimp [c]; cases p0 e <;> cases p e <;> cases qT e <;> cases qF e <;> simp)]
    exact hqT v true
  · change 4 * ((G.neighborFinset v).filter fun w => c s(v, w) = 2).card ≤ G.degree v
    rw [hcol 2 true false qT (fun e => by
      dsimp [c]; cases p0 e <;> cases p e <;> cases qT e <;> cases qF e <;> simp)]
    exact hqT v false
  · change 4 * ((G.neighborFinset v).filter fun w => c s(v, w) = 3).card ≤ G.degree v
    rw [hcol 3 false true qF (fun e => by
      dsimp [c]; cases p0 e <;> cases p e <;> cases qT e <;> cases qF e <;> simp)]
    exact hqF v true
  · change 4 * ((G.neighborFinset v).filter fun w => c s(v, w) = 4).card ≤ G.degree v
    rw [hcol 4 false false qF (fun e => by
      dsimp [c]; cases p0 e <;> cases p e <;> cases qT e <;> cases qF e <;> simp)]
    exact hqF v false

end OMA_2309_16624_H1

theorem OMA.solution : OMA.R_arxiv_2309_16624_R1.H1 := by
  intro k n hk2 hk4 _ G _ hdeg
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · exact OMA_2309_16624_H1.case_k2 (Fin n) G hdeg
  · exact OMA_2309_16624_H1.case_k3 (Fin n) G hdeg
  · exact OMA_2309_16624_H1.case_k4 (Fin n) G hdeg
