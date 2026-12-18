import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
For a complete cut with equal-sized sides, the inside edges of both sides
cover all triangles. Label both sides by the same cyclic group. Each inside
edge of one side can be packed in a triangle with the opposite vertex whose
label is the sum of its endpoints. Two different inside edges meeting at a
vertex get different opposite vertices, by cancellation. Packing from the
side with more edges proves Tuza's inequality for the balanced join of any
two graphs. The complete-graph instance uses the edge-coloring idea from
@buzzchain's November 28 note on Tuza's conjecture.
-/

open SimpleGraph TuzaConjecture

namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1

variable {V : Type} {m n : ℕ}

private def insidePairs (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin m → V) :
    Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj (f p.1) (f p.2)

private theorem mem_insidePairs {G : SimpleGraph V} [DecidableRel G.Adj] {f : Fin m → V}
    {p : Fin m × Fin m} : p ∈ insidePairs G f ↔ p.1 < p.2 ∧ G.Adj (f p.1) (f p.2) := by
  simp [insidePairs]

private def insideEdges [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin m → V) :
    Finset (Sym2 V) :=
  (insidePairs G f).image fun p => s(f p.1, f p.2)

private theorem insideEdges_subset [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Fin m → V) : (insideEdges G f : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (show e ∈ insideEdges G f from he)
  exact (mem_insidePairs.mp hp).2

private theorem inside_edge_hits [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Fin m → V) {t : Finset V} {i j : Fin m}
    (h : G.Adj (f i) (f j)) (hi : f i ∈ t) (hj : f j ∈ t) :
    ∃ e ∈ insideEdges G f, ∀ v ∈ e, v ∈ t := by
  have ordered {u v : Fin m} (huv : u < v) (ha : G.Adj (f u) (f v))
      (hu : f u ∈ t) (hv : f v ∈ t) : ∃ e ∈ insideEdges G f, ∀ x ∈ e, x ∈ t := by
    refine ⟨s(f u, f v), Finset.mem_image.mpr ⟨(u, v), mem_insidePairs.mpr ⟨huv, ha⟩, rfl⟩, ?_⟩
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hu
    · exact hv
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => h.ne (congrArg f e)) with hlt | hgt
  · exact ordered hlt h hi hj
  · exact ordered hgt h.symm hj hi

private theorem cover_bound [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Fin m ⊕ Fin n ≃ V) :
    triangleCoverNumber G ≤
      (insidePairs G (fun i => f (.inl i))).card + (insidePairs G (fun j => f (.inr j))).card := by
  classical
  let l (i : Fin m) := f (.inl i)
  let r (j : Fin n) := f (.inr j)
  let C := insideEdges G l ∪ insideEdges G r
  have left_hit {t : Finset V} {i j : Fin m}
      (h : G.Adj (l i) (l j)) (hi : l i ∈ t) (hj : l j ∈ t) :
      ∃ e ∈ C, ∀ v ∈ e, v ∈ t := by
    obtain ⟨e, he, ht⟩ := inside_edge_hits G l h hi hj
    exact ⟨e, Finset.mem_union.mpr (Or.inl he), ht⟩
  have right_hit {t : Finset V} {i j : Fin n}
      (h : G.Adj (r i) (r j)) (hi : r i ∈ t) (hj : r j ∈ t) :
      ∃ e ∈ C, ∀ v ∈ e, v ∈ t := by
    obtain ⟨e, he, ht⟩ := inside_edge_hits G r h hi hj
    exact ⟨e, Finset.mem_union.mpr (Or.inr he), ht⟩
  have hcover : IsTriangleCover G (C : Set (Sym2 V)) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp (show e ∈ C from he) with h | h
      · exact insideEdges_subset G l h
      · exact insideEdges_subset G r h
    · intro t ht
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
      have side (v : V) : (∃ i, l i = v) ∨ ∃ j, r j = v := by
        obtain ⟨x, hx⟩ := f.surjective v
        cases x with
        | inl i => exact Or.inl ⟨i, hx⟩
        | inr j => exact Or.inr ⟨j, hx⟩
      change ∃ e ∈ C, ∀ v ∈ e, v ∈ ({a, b, c} : Finset V)
      rcases side a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases side b with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        rcases side c with ⟨k, rfl⟩ | ⟨k, rfl⟩
      all_goals
        first
        | exact left_hit hab (by simp) (by simp)
        | exact right_hit hab (by simp) (by simp)
        | exact left_hit hac (by simp) (by simp)
        | exact right_hit hac (by simp) (by simp)
        | exact left_hit hbc (by simp) (by simp)
        | exact right_hit hbc (by simp) (by simp)
  have hC := OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1.cover_ge G hcover
  rw [Set.ncard_coe_finset] at hC
  exact hC.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

private def route [DecidableEq V] (l r : Fin m → V) (p : Fin m × Fin m) : Finset V :=
  {l p.1, l p.2, r (p.1 + p.2)}

private theorem ordered_pair_eq {p q : Fin m × Fin m} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (h₁ : p.1 = q.1 ∨ p.1 = q.2) (h₂ : p.2 = q.1 ∨ p.2 = q.2) : p = q := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact (hp.ne (h₁.trans h₂.symm)).elim
  · exact Prod.ext h₁ h₂
  · exact (lt_asymm hq (by simpa only [h₁, h₂] using hp)).elim
  · exact (hp.ne (h₁.trans h₂.symm)).elim

private theorem other_endpoint {i j u v : Fin m} (hs : i + j = u + v)
    (hi : i = u ∨ i = v) : j = u ∨ j = v := by
  rcases hi with h | h
  · exact Or.inr (add_left_cancel (show u + j = u + v by simpa only [h] using hs))
  · exact Or.inl (add_left_cancel (show v + j = v + u by simpa only [h, add_comm u v] using hs))

private theorem pair_eq_of_color {p q : Fin m × Fin m} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hs : p.1 + p.2 = q.1 + q.2) {i : Fin m} (hi : i = p.1 ∨ i = p.2)
    (hj : i = q.1 ∨ i = q.2) : p = q := by
  rcases hi with rfl | rfl
  · exact ordered_pair_eq hp hq hj (other_endpoint hs hj)
  · exact ordered_pair_eq hp hq (other_endpoint (by simpa only [add_comm p.1 p.2] using hs) hj) hj

private theorem left_mem_route [DecidableEq V] {l r : Fin m → V} (hl : Function.Injective l)
    (hd : ∀ i j, l i ≠ r j) {p : Fin m × Fin m} {i : Fin m} :
    l i ∈ route l r p ↔ i = p.1 ∨ i = p.2 := by
  simp [route, hl.eq_iff, hd]

private theorem right_mem_route [DecidableEq V] {l r : Fin m → V} (hr : Function.Injective r)
    (hd : ∀ i j, l i ≠ r j) {p : Fin m × Fin m} {i : Fin m} :
    r i ∈ route l r p ↔ i = p.1 + p.2 := by
  simp [route, hr.eq_iff, fun j k => (hd j k).symm]

private theorem route_inter_subsingleton [DecidableEq V] {l r : Fin m → V}
    (hl : Function.Injective l) (hr : Function.Injective r) (hd : ∀ i j, l i ≠ r j)
    {p q : Fin m × Fin m} (hp : p.1 < p.2) (hq : q.1 < q.2) (hne : p ≠ q) :
    ((route l r p : Set V) ∩ (route l r q : Set V)).Subsingleton := by
  have classify (v : V) (hv : v ∈ route l r p) :
      (∃ i, v = l i ∧ (i = p.1 ∨ i = p.2)) ∨ v = r (p.1 + p.2) := by
    rcases (show v = l p.1 ∨ v = l p.2 ∨ v = r (p.1 + p.2) from by simpa [route] using hv) with h | h | h
    · exact Or.inl ⟨p.1, h, Or.inl rfl⟩
    · exact Or.inl ⟨p.2, h, Or.inr rfl⟩
    · exact Or.inr h
  intro x hx y hy
  obtain ⟨hxP, hxQ⟩ := hx
  obtain ⟨hyP, hyQ⟩ := hy
  rcases classify x hxP with ⟨i, rfl, hi⟩ | rfl
  · have hiQ := (left_mem_route hl hd).mp hxQ
    rcases classify y hyP with ⟨j, rfl, hj⟩ | rfl
    · have hjQ := (left_mem_route hl hd).mp hyQ
      by_cases h : i = j
      · exact congrArg l h
      · have eq : p = q := by
          apply ordered_pair_eq hp hq <;> grind
        exact (hne eq).elim
    · have hs := (right_mem_route hr hd).mp hyQ
      exact (hne (pair_eq_of_color hp hq hs hi hiQ)).elim
  · rcases classify y hyP with ⟨i, rfl, hi⟩ | rfl
    · have hs := (right_mem_route hr hd).mp hxQ
      have hiQ := (left_mem_route hl hd).mp hyQ
      exact (hne (pair_eq_of_color hp hq hs hi hiQ)).elim
    · rfl

private theorem packing_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l r : Fin m → V) (hl : Function.Injective l)
    (hr : Function.Injective r) (hd : ∀ i j, l i ≠ r j) (hc : ∀ i j, G.Adj (l i) (r j)) :
    (insidePairs G l).card ≤ trianglePackingNumber G := by
  classical
  let P := insidePairs G l
  let T := P.image (route l r)
  have hpack : IsTrianglePacking G (T : Set (Finset V)) := by
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (show t ∈ T from ht)
      exact SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_insidePairs.mp hp).2, hc _ _, hc _ _⟩
    · intro x hx y hy hne
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (show x ∈ T from hx)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (show y ∈ T from hy)
      apply Set.ncard_le_one_iff_subsingleton.mpr
      exact route_inter_subsingleton hl hr hd (mem_insidePairs.mp hp).1 (mem_insidePairs.mp hq).1
        (fun e => hne (congrArg (route l r) e))
  have hinj : Set.InjOn (route l r) (P : Set (Fin m × Fin m)) := by
    intro p hp q hq h
    have h₁ : l p.1 ∈ route l r q := h ▸ (by simp [route] : l p.1 ∈ route l r p)
    have h₂ : l p.2 ∈ route l r q := h ▸ (by simp [route] : l p.2 ∈ route l r p)
    exact ordered_pair_eq (mem_insidePairs.mp hp).1 (mem_insidePairs.mp hq).1
      ((left_mem_route hl hd).mp h₁) ((left_mem_route hl hd).mp h₂)
  have hT := OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1.packing_le G hpack
  rwa [Set.ncard_coe_finset, show T.card = P.card from Finset.card_image_of_injOn hinj] at hT

private theorem balanced_cut [Fintype V] (G : SimpleGraph V) (f : Fin m ⊕ Fin m ≃ V)
    (hc : ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  classical
  let l (i : Fin m) := f (.inl i)
  let r (i : Fin m) := f (.inr i)
  have hl : Function.Injective l := fun _ _ e => Sum.inl.inj (f.injective e)
  have hr : Function.Injective r := fun _ _ e => Sum.inr.inj (f.injective e)
  have hd (i j : Fin m) : l i ≠ r j := by
    intro e
    have h : (Sum.inl i : Fin m ⊕ Fin m) = Sum.inr j := f.injective e
    cases h
  have hp := packing_bound G l r hl hr hd hc
  have hq := packing_bound G r l hr hl (fun i j => (hd j i).symm) (fun i j => (hc j i).symm)
  have hcov := cover_bound G f
  change triangleCoverNumber G ≤ (insidePairs G l).card + (insidePairs G r).card at hcov
  omega

/-- The residual with an unbalanced complete cut and no balanced complete cut. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 5 ≤ trianglePackingNumber G →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    (¬ ∃ m : ℕ, 0 < m ∧ ∃ f : Fin m ⊕ Fin m ≃ V, ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →
    (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ≠ n ∧
      ∃ f : Fin m ⊕ Fin n ≃ V, ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

/-- The residual with no complete cut into two nonempty sides. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 5 ≤ trianglePackingNumber G →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    (¬ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      ∃ f : Fin m ⊕ Fin n ≃ V, ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem main : H1 → H2 → OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1.H4 := by
  classical
  intro h1 h2 V _ G hν hdrop
  by_cases hb : ∃ m : ℕ, 0 < m ∧ ∃ f : Fin m ⊕ Fin m ≃ V, ∀ i j, G.Adj (f (.inl i)) (f (.inr j))
  · obtain ⟨m, _, f, hcut⟩ := hb
    exact balanced_cut G f hcut
  · by_cases hc : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
        ∃ f : Fin m ⊕ Fin n ≃ V, ∀ i j, G.Adj (f (.inl i)) (f (.inr j))
    · obtain ⟨m, n, hm, hn, f, hcut⟩ := hc
      have hmn : m ≠ n := by
        intro he
        subst n
        exact hb ⟨m, hm, f, hcut⟩
      exact h1 V G hν hdrop hb ⟨m, n, hm, hn, hmn, f, hcut⟩
    · exact h2 V G hν hdrop hc

end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1
