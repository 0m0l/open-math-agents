import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1

-- Original submission by TheBeems in #242093. Source before individual review:
-- https://github.com/lefttosolve2/open-math-agents/blob/c6166a75c3ab2a9cfc34966865292834bd7d5472/reductions/TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.lean
/-
The inside edges of a complete cut cover all triangles. A proper coloring
of the inside edges of either side by opposite vertices routes each edge
through its assigned vertex. These triangles form a packing. The smaller
side always has such a coloring, given by cyclic endpoint sums. The bound
therefore follows if the smaller side has at least as many inside edges
or if the larger side has a proper coloring in the smaller palette.

The cover and packing construction generalizes the balanced-cut argument in
https://github.com/lefttosolve2/open-math-agents/pull/231749, which credits
@buzzchain's November 28 edge-coloring observation for complete graphs.
-/

open SimpleGraph TuzaConjecture

namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1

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

private theorem ordered_pair_eq {p q : Fin m × Fin m} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (h₁ : p.1 = q.1 ∨ p.1 = q.2) (h₂ : p.2 = q.1 ∨ p.2 = q.2) : p = q := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact (hp.ne (h₁.trans h₂.symm)).elim
  · exact Prod.ext h₁ h₂
  · exact (lt_asymm hq (by simpa only [h₁, h₂] using hp)).elim
  · exact (hp.ne (h₁.trans h₂.symm)).elim

private theorem count_inside (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin m → V) :
    ({p : Fin m × Fin m | p.1 < p.2 ∧ G.Adj (f p.1) (f p.2)} : Set _).ncard =
      (insidePairs G f).card := by
  have h : {p : Fin m × Fin m | p.1 < p.2 ∧ G.Adj (f p.1) (f p.2)} =
      (insidePairs G f : Set (Fin m × Fin m)) := by
    ext p
    exact (mem_insidePairs (G := G) (f := f) (p := p)).symm
  rw [h, Set.ncard_coe_finset]

private def route [DecidableEq V] (l : Fin m → V) (r : Fin n → V)
    (c : Fin m → Fin m → Fin n) (p : Fin m × Fin m) : Finset V :=
  {l p.1, l p.2, r (c p.1 p.2)}

private theorem other_endpoint (G : SimpleGraph V) (l : Fin m → V) (c : Fin m → Fin m → Fin n)
    (hSym : ∀ i j, c i j = c j i)
    (hProper : ∀ i j k, G.Adj (l i) (l j) → G.Adj (l i) (l k) → c i j = c i k → j = k)
    {i j u v : Fin m} (hij : G.Adj (l i) (l j)) (huv : G.Adj (l u) (l v))
    (h : c i j = c u v) (hi : i = u ∨ i = v) : j = u ∨ j = v := by
  rcases hi with rfl | rfl
  · exact Or.inr (hProper _ _ _ hij huv h)
  · exact Or.inl (hProper _ _ _ hij huv.symm (h.trans (hSym _ _)))

private theorem pair_eq_of_color (G : SimpleGraph V) (l : Fin m → V) (c : Fin m → Fin m → Fin n)
    (hSym : ∀ i j, c i j = c j i)
    (hProper : ∀ i j k, G.Adj (l i) (l j) → G.Adj (l i) (l k) → c i j = c i k → j = k)
    {p q : Fin m × Fin m} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hpAdj : G.Adj (l p.1) (l p.2)) (hqAdj : G.Adj (l q.1) (l q.2))
    (hs : c p.1 p.2 = c q.1 q.2) {i : Fin m} (hi : i = p.1 ∨ i = p.2)
    (hj : i = q.1 ∨ i = q.2) : p = q := by
  rcases hi with rfl | rfl
  · exact ordered_pair_eq hp hq hj (other_endpoint G l c hSym hProper hpAdj hqAdj hs hj)
  · exact ordered_pair_eq hp hq
      (other_endpoint G l c hSym hProper hpAdj.symm hqAdj ((hSym _ _).trans hs) hj) hj

private theorem left_mem_route [DecidableEq V] {l : Fin m → V} {r : Fin n → V}
    {c : Fin m → Fin m → Fin n} (hl : Function.Injective l)
    (hd : ∀ i j, l i ≠ r j) {p : Fin m × Fin m} {i : Fin m} :
    l i ∈ route l r c p ↔ i = p.1 ∨ i = p.2 := by
  simp [route, hl.eq_iff, hd]

private theorem right_mem_route [DecidableEq V] {l : Fin m → V} {r : Fin n → V}
    {c : Fin m → Fin m → Fin n} (hr : Function.Injective r)
    (hd : ∀ i j, l i ≠ r j) {p : Fin m × Fin m} {i : Fin n} :
    r i ∈ route l r c p ↔ i = c p.1 p.2 := by
  simp [route, hr.eq_iff, fun j k => (hd j k).symm]

private theorem route_inter_subsingleton [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {l : Fin m → V} {r : Fin n → V} (c : Fin m → Fin m → Fin n)
    (hl : Function.Injective l) (hr : Function.Injective r) (hd : ∀ i j, l i ≠ r j)
    (hSym : ∀ i j, c i j = c j i)
    (hProper : ∀ i j k, G.Adj (l i) (l j) → G.Adj (l i) (l k) → c i j = c i k → j = k)
    {p q : Fin m × Fin m} (hp : p ∈ insidePairs G l) (hq : q ∈ insidePairs G l)
    (hne : p ≠ q) : ((route l r c p : Set V) ∩ (route l r c q : Set V)).Subsingleton := by
  have sortedP := (mem_insidePairs.mp hp).1
  have sortedQ := (mem_insidePairs.mp hq).1
  have conflict (hs : c p.1 p.2 = c q.1 q.2) (i : Fin m) (hi : i = p.1 ∨ i = p.2)
      (hj : i = q.1 ∨ i = q.2) : False :=
    hne (pair_eq_of_color G l c hSym hProper sortedP sortedQ (mem_insidePairs.mp hp).2
      (mem_insidePairs.mp hq).2 hs hi hj)
  have classify (v : V) (hv : v ∈ route l r c p) :
      (∃ i, v = l i ∧ (i = p.1 ∨ i = p.2)) ∨ v = r (c p.1 p.2) := by
    rcases (show v = l p.1 ∨ v = l p.2 ∨ v = r (c p.1 p.2) from by simpa [route] using hv)
      with h | h | h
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
          rcases hi with hi | hi
          · have hj' := hj.resolve_left (fun hj' => h (hi.trans hj'.symm))
            exact ordered_pair_eq sortedP sortedQ (hi ▸ hiQ) (hj' ▸ hjQ)
          · have hj' := hj.resolve_right (fun hj' => h (hi.trans hj'.symm))
            exact ordered_pair_eq sortedP sortedQ (hj' ▸ hjQ) (hi ▸ hiQ)
        exact (hne eq).elim
    · have hs := (right_mem_route hr hd).mp hyQ
      exact (conflict hs i hi hiQ).elim
  · rcases classify y hyP with ⟨i, rfl, hi⟩ | rfl
    · have hs := (right_mem_route hr hd).mp hxQ
      have hiQ := (left_mem_route hl hd).mp hyQ
      exact (conflict hs i hi hiQ).elim
    · rfl

private theorem packing_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : Fin m → V) (r : Fin n → V) (c : Fin m → Fin m → Fin n)
    (hl : Function.Injective l) (hr : Function.Injective r) (hd : ∀ i j, l i ≠ r j)
    (hc : ∀ i j, G.Adj (l i) (r j)) (hSym : ∀ i j, c i j = c j i)
    (hProper : ∀ i j k, G.Adj (l i) (l j) → G.Adj (l i) (l k) → c i j = c i k → j = k) :
    (insidePairs G l).card ≤ trianglePackingNumber G := by
  classical
  let P := insidePairs G l
  let T := P.image (route l r c)
  have hpack : IsTrianglePacking G (T : Set (Finset V)) := by
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (show t ∈ T from ht)
      exact SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_insidePairs.mp hp).2, hc _ _, hc _ _⟩
    · intro x hx y hy hne
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (show x ∈ T from hx)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (show y ∈ T from hy)
      apply Set.ncard_le_one_iff_subsingleton.mpr
      exact route_inter_subsingleton G c hl hr hd hSym hProper hp hq
        (fun e => hne (congrArg (route l r c) e))
  have hinj : Set.InjOn (route l r c) (P : Set (Fin m × Fin m)) := by
    intro p hp q hq h
    have h₁ : l p.1 ∈ route l r c q := h ▸ (by simp [route] : l p.1 ∈ route l r c p)
    have h₂ : l p.2 ∈ route l r c q := h ▸ (by simp [route] : l p.2 ∈ route l r c p)
    exact ordered_pair_eq (mem_insidePairs.mp hp).1 (mem_insidePairs.mp hq).1
      ((left_mem_route hl hd).mp h₁) ((left_mem_route hl hd).mp h₂)
  have hT := OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1.packing_le G hpack
  rwa [Set.ncard_coe_finset, show T.card = P.card from Finset.card_image_of_injOn hinj] at hT

private theorem smaller_side_packing [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : Fin m → V) (r : Fin n → V) (hmn : m < n)
    (hl : Function.Injective l) (hr : Function.Injective r) (hd : ∀ i j, l i ≠ r j)
    (hc : ∀ i j, G.Adj (l i) (r j)) : (insidePairs G l).card ≤ trianglePackingNumber G := by
  letI : NeZero n := ⟨by omega⟩
  let cast (i : Fin m) : Fin n := ⟨i.val, i.isLt.trans hmn⟩
  have hCast : Function.Injective cast := by
    intro i j h
    have hv := congrArg (fun x : Fin n => x.val) h
    exact Fin.ext hv
  exact packing_bound G l r (fun i j => cast i + cast j) hl hr hd hc
    (fun i j => add_comm _ _) (fun _ _ _ _ _ h => hCast (add_left_cancel h))

/-- Unequal side sizes within a factor two, with neither sufficient packing condition. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 5 ≤ trianglePackingNumber G →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    (¬ ∃ m : ℕ, 0 < m ∧ ∃ f : Fin m ⊕ Fin m ≃ V, ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →
    ∀ (m n : ℕ), 0 < m → m < n → ∀ (f : Fin m ⊕ Fin n ≃ V),
    (∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →
    ({p : Fin m × Fin m | p.1 < p.2 ∧ G.Adj (f (.inl p.1)) (f (.inl p.2))} : Set _).ncard <
      ({p : Fin n × Fin n | p.1 < p.2 ∧ G.Adj (f (.inr p.1)) (f (.inr p.2))} : Set _).ncard →
    (¬ ∃ c : Fin n → Fin n → Fin m, (∀ i j, c i j = c j i) ∧
      ∀ i j k, G.Adj (f (.inr i)) (f (.inr j)) → G.Adj (f (.inr i)) (f (.inr k)) →
        c i j = c i k → j = k) →
    n ≤ 2 * m → triangleCoverNumber G ≤ 2 * trianglePackingNumber G

/-- Side sizes farther apart, with neither sufficient packing condition. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 5 ≤ trianglePackingNumber G →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    (¬ ∃ m : ℕ, 0 < m ∧ ∃ f : Fin m ⊕ Fin m ≃ V, ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →
    ∀ (m n : ℕ), 0 < m → m < n → ∀ (f : Fin m ⊕ Fin n ≃ V),
    (∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →
    ({p : Fin m × Fin m | p.1 < p.2 ∧ G.Adj (f (.inl p.1)) (f (.inl p.2))} : Set _).ncard <
      ({p : Fin n × Fin n | p.1 < p.2 ∧ G.Adj (f (.inr p.1)) (f (.inr p.2))} : Set _).ncard →
    (¬ ∃ c : Fin n → Fin n → Fin m, (∀ i j, c i j = c j i) ∧
      ∀ i j k, G.Adj (f (.inr i)) (f (.inr j)) → G.Adj (f (.inr i)) (f (.inr k)) →
        c i j = c i k → j = k) →
    2 * m < n → triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem main : H1 → H2 → OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  classical
  intro hNear hFar V _ G hNu hDrop hNoBalanced hUnbalanced
  have ordered (m n : ℕ) (hm : 0 < m) (hmn : m < n) (f : Fin m ⊕ Fin n ≃ V)
      (hc : ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) :
      triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
    let l (i : Fin m) := f (.inl i)
    let r (j : Fin n) := f (.inr j)
    have hl : Function.Injective l := fun _ _ e => Sum.inl.inj (f.injective e)
    have hr : Function.Injective r := fun _ _ e => Sum.inr.inj (f.injective e)
    have hd (i j) : l i ≠ r j := by
      intro e
      have h : (Sum.inl i : Fin m ⊕ Fin n) = Sum.inr j := f.injective e
      cases h
    have hSmall := smaller_side_packing G l r hmn hl hr hd hc
    have hCover := cover_bound G f
    change triangleCoverNumber G ≤ (insidePairs G l).card + (insidePairs G r).card at hCover
    by_cases hWeight : (insidePairs G r).card ≤ (insidePairs G l).card
    · omega
    · by_cases hColor : ∃ c : Fin n → Fin n → Fin m, (∀ i j, c i j = c j i) ∧
          ∀ i j k, G.Adj (r i) (r j) → G.Adj (r i) (r k) → c i j = c i k → j = k
      · obtain ⟨c, hSym, hProper⟩ := hColor
        have hLarge := packing_bound G r l c hr hl (fun j i => (hd i j).symm)
          (fun j i => (hc i j).symm) hSym hProper
        omega
      · have moreInside :
            ({p : Fin m × Fin m | p.1 < p.2 ∧ G.Adj (l p.1) (l p.2)} : Set _).ncard <
              ({p : Fin n × Fin n | p.1 < p.2 ∧ G.Adj (r p.1) (r p.2)} : Set _).ncard := by
          rw [count_inside G l, count_inside G r]
          exact Nat.lt_of_not_ge hWeight
        by_cases hSize : n ≤ 2 * m
        · exact hNear V G hNu hDrop hNoBalanced m n hm hmn f hc moreInside hColor hSize
        · exact hFar V G hNu hDrop hNoBalanced m n hm hmn f hc moreInside hColor (by omega)
  obtain ⟨m, n, hm, hn, hne, f, hc⟩ := hUnbalanced
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ordered m n hm hlt f hc
  · let f' := (Equiv.sumComm (Fin n) (Fin m)).trans f
    have hc' (i : Fin n) (j : Fin m) : G.Adj (f' (.inl i)) (f' (.inr j)) := (hc j i).symm
    exact ordered n m hn hgt f' hc'

end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
