import OMAStatements.S_bujtas_et_al_majority_coloring_edge_critical

open OMA.S_bujtas_et_al_majority_coloring_edge_critical

namespace MajorityExample

open Finset

abbrev V := Fin 23

/-
Each vertex of the triangle 0,1,2 has two spokes to the cycle 3,...,9.
Vertex 9 has one leaf, and each of 3,...,8 has two leaves.
-/
def nbr (v : V) : Finset V :=
  match v.val with
  | 0 => {1, 2, 3, 4}
  | 1 => {0, 2, 5, 6}
  | 2 => {0, 1, 7, 8}
  | 3 => {9, 4, 0, 10, 17}
  | 4 => {3, 5, 0, 11, 18}
  | 5 => {4, 6, 1, 12, 19}
  | 6 => {5, 7, 1, 13, 20}
  | 7 => {6, 8, 2, 14, 21}
  | 8 => {7, 9, 2, 15, 22}
  | 9 => {8, 3, 16}
  | n => {Fin.ofNat 23 (3 + (n - 10) % 7)}

set_option maxHeartbeats 1000000 in
def G : SimpleGraph V where
  Adj v w := w ∈ nbr v
  symm := ⟨by
    have h : ∀ v w : V, w ∈ nbr v → v ∈ nbr w := by decide
    exact fun {v w} => h v w⟩
  loopless := ⟨by
    have h : ∀ v : V, v ∉ nbr v := by decide
    exact h⟩

/-- Equal indices allow us to handle the intact graph with the same formulas. -/
def cut (i j : V) := G.deleteEdges {s(i,j)}

lemma cut_self : cut 0 0 = G := by
  ext v w
  rw [cut, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  exact ⟨And.left, fun h => ⟨h, fun h' => h.ne (by grind)⟩⟩

def row (i j v : V) : Finset V :=
  (nbr v).filter fun w => ¬ ((v = i ∧ w = j) ∨ (v = j ∧ w = i))

open scoped Classical in
lemma row_eq (i j v : V) : (cut i j).neighborFinset v = row i j v := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, cut, SimpleGraph.deleteEdges_adj,
    Set.mem_singleton_iff, Sym2.eq_iff, row, mem_filter]
  rfl

lemma local_iff (i j : V) (c : V → V) :
    Admissible (cut i j) c ↔ ∀ v, (row i j v).card ≤
      2 * ((row i j v).filter fun w => c w = c v).card := by
  simp only [Admissible, SimpleGraph.degree, row_eq]
  congr!

def rim : Finset V := {3, 4, 5, 6, 7, 8, 9}

/-
Suppose a color occurs on the cycle only at d, or nowhere on it.
For the intact graph we also exclude the color at 0.
Rank zero means a vertex has thus been excluded. Positive ranks give
an order for ruling out the remaining vertices using the majority condition.
-/
def rank (i j d v : V) : ℕ :=
  if i = j ∧ v = 0 then 0
  else if v ∈ rim then if v = d then 4 else 0
  else if 10 ≤ v then 5
  else if d ∈ nbr v then 3
  else if v = i ∨ v = j then 1 else 2

set_option maxHeartbeats 3000000 in
lemma rank_check :
    ∀ i ∈ ({0, 1, 2} : Finset V), ∀ j ∈ ({0, 1, 2} : Finset V),
    (i < j ∨ (i = 0 ∧ j = 0)) →
    ∀ d ∈ rim, ∀ v : V, 0 < rank i j d v →
      2 * ((row i j v).filter fun w => rank i j d v ≤ rank i j d w).card <
        (row i j v).card := by
  decide

lemma twice (i j : V) (hi : i ∈ ({0, 1, 2} : Finset V))
    (hj : j ∈ ({0, 1, 2} : Finset V)) (hij : i < j ∨ (i = 0 ∧ j = 0))
    (c : V → V) (hc : Admissible (cut i j) c)
    (a : V) (ha : a ∈ univ.image c) (hex : i = j → c 0 ≠ a) :
    2 ≤ (rim.filter fun v => c v = a).card := by
  by_contra! h
  have hle : (rim.filter fun v => c v = a).card ≤ 1 := Nat.le_of_lt_succ h
  obtain ⟨d, hd, hd'⟩ : ∃ d ∈ rim, ∀ v ∈ rim, c v = a → v = d := by
    by_cases hsome : ∃ d ∈ rim, c d = a
    · obtain ⟨d, hd, hda⟩ := hsome
      exact ⟨d, hd, fun v hv hva =>
        card_le_one_iff.mp hle (mem_filter.mpr ⟨hv, hva⟩) (mem_filter.mpr ⟨hd, hda⟩)⟩
    · exact ⟨3, by decide, fun v hv hva => (hsome ⟨v, hv, hva⟩).elim⟩
  -- A least-rank vertex of this color would have too few neighbors of this color.
  obtain ⟨u, hu, hua⟩ := mem_image.mp ha
  obtain ⟨v, hv, hmin⟩ := exists_min_image (univ.filter fun x => c x = a)
    (rank i j d) ⟨u, mem_filter.mpr ⟨hu, hua⟩⟩
  have hva := (mem_filter.mp hv).2
  have hvpos : 0 < rank i j d v := by
    have h0 : ¬ (i = j ∧ v = 0) := fun he =>
      hex he.1 (he.2 ▸ hva)
    unfold rank
    rw [if_neg h0]
    by_cases hm : v ∈ rim
    · rw [if_pos hm, if_pos (hd' v hm hva)]
      decide
    · rw [if_neg hm]
      split_ifs <;> decide
  have hs : ((row i j v).filter fun w => c w = c v) ⊆
      ((row i j v).filter fun w => rank i j d v ≤ rank i j d w) := by
    intro w hw
    obtain ⟨hw', he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hw', hmin w (mem_filter.mpr ⟨mem_univ _, he.trans hva⟩)⟩
  exact (rank_check i hi j hj hij d hd v hvpos).not_ge
    (((local_iff i j c).mp hc v).trans (Nat.mul_le_mul_left 2 (card_le_card hs)))

/-- At most three colors can each occur at least twice on the seven-cycle. -/
lemma count_colors (c : V → V) (t : Finset V)
    (h : ∀ a ∈ t, 2 ≤ (rim.filter fun v => c v = a).card) : t.card ≤ 3 := by
  have hsum : t.card * 2 ≤ 7 := calc
    t.card * 2 = ∑ _a ∈ t, (2 : ℕ) := by simp
    _ ≤ ∑ a ∈ t, (rim.filter fun v => c v = a).card := sum_le_sum h
    _ = (rim.filter fun v => c v ∈ t).card := sum_card_fiberwise_eq_card_filter rim t c
    _ ≤ rim.card := card_filter_le _ _
    _ = 7 := by decide
  omega

section
variable {W : Type*} [Fintype W] [DecidableEq W]

lemma mc_upper (H : SimpleGraph W) (n : ℕ)
    (h : ∀ c : W → W, Admissible H c → (univ.image c).card ≤ n) : mc H ≤ n := by
  classical
  unfold mc
  rw [Subsingleton.elim (fun a b : W => Classical.propDecidable (a = b)) (inferInstance : DecidableEq W)]
  refine Finset.sup_le_iff.mpr fun c hc => ?_
  exact h c (mem_filter.mp hc).2

lemma mc_lower (H : SimpleGraph W) (c : W → W) (hc : Admissible H c)
    (n : ℕ) (hn : n ≤ (univ.image c).card) : n ≤ mc H := by
  classical
  unfold mc
  rw [Subsingleton.elim (fun a b : W => Classical.propDecidable (a = b)) (inferInstance : DecidableEq W)]
  refine Finset.le_sup_of_le (b := c) (mem_filter.mpr ⟨mem_univ _, hc⟩) ?_
  exact hn

end

lemma triangle_upper (i j : V) (hij : i < j) (hj : j < 3) : mc (cut i j) ≤ 3 := by
  have hm : ∀ v : V, v < 3 → v ∈ ({0, 1, 2} : Finset V) := by decide
  apply mc_upper
  intro c hc
  exact count_colors c _ fun a ha =>
    twice i j (hm i (hij.trans hj)) (hm j hj) (.inl hij) c hc a ha
      (fun he => (hij.ne he).elim)

lemma intact_upper : mc G ≤ 4 := by
  rw [← cut_self]
  apply mc_upper
  intro c hc
  have h := count_colors c ((univ.image c) \ {c 0}) (by
    intro a ha
    obtain ⟨ha', he⟩ := mem_sdiff.mp ha
    exact twice 0 0 (by decide) (by decide) (.inr ⟨rfl, rfl⟩) c hc a ha'
      (fun _ heq => he (mem_singleton.mpr heq.symm)))
  exact card_le_card_sdiff_add_card.trans
    (show ((univ.image c) \ {c 0}).card + ({c 0} : Finset V).card ≤ 4 by
      rw [card_singleton]
      omega)

/-
The intact coloring gives 0 to the triangle and to 3, and pairs the
other cycle vertices consecutively. When deleting a leaf edge, give
the isolated leaf color 1. When deleting a spoke or cycle edge with
larger endpoint j, give j color 1 and pair the other six cyclically
starting just after j. All other leaves copy their support vertex.
-/
def paint (j v : V) : V :=
  let x := if v.val < 10 then v.val else 3 + (v.val - 10) % 7
  let start := if 3 ≤ j.val ∧ j.val < 10 then j.val else 3
  let offset := (x + 7 - start) % 7
  if v.val < 3 then 0
  else if v = j then 1
  else if offset = 0 then (if start = j.val then 1 else 0)
  else Fin.ofNat 23 (1 + (offset + 1) / 2)

lemma intact_lower : 4 ≤ mc G := by
  rw [← cut_self]
  apply mc_lower _ (paint 0)
  · rw [local_iff]
    decide
  · decide

set_option maxHeartbeats 4000000 in
lemma paint_check :
    ∀ i : V, ∀ j ∈ nbr i, i < j → 3 ≤ j →
    (∀ v, (row i j v).card ≤
      2 * ((row i j v).filter fun w => paint j w = paint j v).card) ∧
    5 ≤ (univ.image (paint j)).card := by
  decide

lemma other_lower (i j : V) (hij : i < j) (hj : 3 ≤ j) (h : G.Adj i j) :
    5 ≤ mc (cut i j) := by
  obtain ⟨ha, hb⟩ := paint_check i j h hij hj
  exact mc_lower _ (paint j) ((local_iff i j _).mpr ha) _ hb

lemma intact_value : mc G = 4 := le_antisymm intact_upper intact_lower

/-- Merging the colors of the two endpoints allows the edge to be restored. -/
lemma delete_bound {W : Type*} [Fintype W] (H : SimpleGraph W) (x y : W) :
    mc (H.deleteEdges {s(x,y)}) ≤ mc H + 1 := by
  classical
  apply mc_upper
  intro c hc
  generalize hk : H.deleteEdges {s(x,y)} = K at hc
  let merge : W → W := fun a => if a = c y then c x else a
  let b := merge ∘ c
  have hxy : b x = b y := by simp [b, merge]
  have hb : Admissible H b := by
    intro v
    -- No new neighbor of a different color can appear.
    have hbad : (H.neighborFinset v).filter (fun w => ¬ b w = b v) ⊆
        (K.neighborFinset v).filter (fun w => ¬ c w = c v) := by
      intro w hw
      obtain ⟨hw', hne⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨?_, fun he => hne (congrArg merge he)⟩
      rw [SimpleGraph.mem_neighborFinset] at hw' ⊢
      rw [← hk]
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨hw', ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne hxy.symm
      · exact hne hxy
    have hsub : K.neighborFinset v ⊆ H.neighborFinset v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      rw [← hk] at hw
      exact H.deleteEdges_le _ hw
    have hm := hc v
    unfold SimpleGraph.degree at hm
    have hn := card_le_card hsub
    have hd := card_le_card hbad
    have ht := card_filter_add_card_filter_not (s := H.neighborFinset v) (fun w => b w = b v)
    have ht' := card_filter_add_card_filter_not (s := K.neighborFinset v) (fun w => c w = c v)
    suffices (H.neighborFinset v).card ≤
        2 * ((H.neighborFinset v).filter fun w => b w = b v).card by
      convert this using 1
      congr!
    omega
  have hs : univ.image c ⊆ insert (c y) (univ.image b) := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
    by_cases he : c v = c y
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (mem_image.mpr ⟨v, hv, if_neg he⟩))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (mc_lower H b hb _ le_rfl) 1))

/-- The pairs 4,5 and 8,9 get separate colors. The other three cycle
vertices give each triangle vertex an additional match. -/
def three (v : V) : V :=
  let x := if v.val < 10 then v.val else 3 + (v.val - 10) % 7
  if x = 4 ∨ x = 5 then 1 else if x = 8 ∨ x = 9 then 2 else 0

lemma triangle_value (i j : V) (hij : i < j) (hj : j < 3) : mc (cut i j) = 3 := by
  refine le_antisymm (triangle_upper i j hij hj) (mc_lower _ three ?_ 3 (by decide))
  rw [local_iff]
  have h : ∀ j : V, j < 3 → ∀ i : V, i < j → ∀ v, (row i j v).card ≤
      2 * ((row i j v).filter fun w => three w = three v).card := by decide
  exact h j hj i hij

lemma other_value (i j : V) (hij : i < j) (hj : 3 ≤ j) (h : G.Adj i j) :
    mc (cut i j) = 5 := by
  refine le_antisymm ?_ (other_lower i j hij hj h)
  have hb := delete_bound G i j
  rw [intact_value] at hb
  exact hb

lemma ordered_change (i j : V) (hij : i < j) (h : G.Adj i j) :
    mc (cut i j) ≠ mc G := by
  rw [intact_value]
  rcases lt_or_ge j 3 with hj | hj
  · rw [triangle_value i j hij hj]
    decide
  · rw [other_value i j hij hj h]
    decide

lemma critical : ∀ e ∈ G.edgeSet, mc (G.deleteEdges {e}) ≠ mc G := by
  intro e
  induction e using Sym2.inductionOn with
  | _ i j =>
    intro h
    change G.Adj i j at h
    rcases lt_or_gt_of_ne h.ne with hij | hji
    · exact ordered_change i j hij h
    · rw [Sym2.eq_swap]
      exact ordered_change j i hji h.symm

/- Transport the example to any universe of finite vertex types. -/
section
variable {X Y : Type*} [Fintype X] [Fintype Y] {H : SimpleGraph X} {K : SimpleGraph Y}

lemma mc_le_iso (f : H ≃g K) : mc H ≤ mc K := by
  classical
  apply mc_upper
  intro c hc
  let e := f.toEquiv
  let b : Y → Y := fun y => e (c (e.symm y))
  have hb (x : X) : b (e x) = e (c x) := by simp [b]
  have hadj (x y : X) : K.Adj (e x) (e y) ↔ H.Adj x y := f.map_adj_iff
  apply mc_lower K b
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hdeg : K.degree (e x) = H.degree x := f.degree_eq x
    rw [hdeg]
    apply (hc x).trans
    apply Nat.mul_le_mul_left
    apply le_of_eq
    apply card_equiv e
    intro z
    simp only [mem_filter, SimpleGraph.mem_neighborFinset, hadj, hb, e.injective.eq_iff]
  · apply le_of_eq
    apply card_equiv e
    intro a
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, hb x⟩
    · rintro ⟨y, hy⟩
      exact ⟨e.symm y, e.injective hy⟩

lemma mc_iso (f : H ≃g K) : mc H = mc K :=
  le_antisymm (mc_le_iso f) (mc_le_iso f.symm)

lemma mc_delete_iso (f : H ≃g K) (x y : X) :
    mc (H.deleteEdges {s(x,y)}) = mc (K.deleteEdges {s(f x,f y)}) := by
  apply mc_iso
  refine { toEquiv := f.toEquiv, map_rel_iff' := ?_ }
  intro u v
  change (K.deleteEdges {s(f x,f y)}).Adj (f u) (f v) ↔ _
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
    f.map_adj_iff, f.injective.eq_iff]

open scoped Classical in
lemma violates (f : H ≃g G)
    (claim : 2 ≤ H.edgeFinset.card →
      (∀ e ∈ H.edgeSet, mc (H.deleteEdges {e}) ≠ mc H) →
      ¬ ∃ e ∈ H.edgeSet, ∃ g ∈ H.edgeSet,
        mc (H.deleteEdges {e}) < mc H ∧ mc H < mc (H.deleteEdges {g})) : False := by
  have he : s(0, 1) ∈ G.edgeSet := by
    change (1 : V) ∈ nbr 0
    decide
  have hf : s(0, 3) ∈ G.edgeSet := by
    change (3 : V) ∈ nbr 0
    decide
  have htwo : 1 < G.edgeFinset.card := by
    refine Finset.one_lt_card.mpr ⟨_, SimpleGraph.mem_edgeFinset.mpr he,
      _, SimpleGraph.mem_edgeFinset.mpr hf, ?_⟩
    rw [Ne, Sym2.eq_iff]
    decide
  apply claim
  · rw [f.card_edgeFinset_eq]
    exact htwo
  · intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro h
      rw [mc_delete_iso f, mc_iso f]
      exact critical _ (f.map_adj_iff.mpr h)
  · refine ⟨s(f.symm 0, f.symm 1), f.symm.map_adj_iff.mpr he,
      s(f.symm 0, f.symm 3), f.symm.map_adj_iff.mpr hf, ?_, ?_⟩
    · rw [← mc_delete_iso f.symm, mc_iso f, intact_value]
      change mc (cut 0 1) < 4
      rw [triangle_value 0 1 (by decide) (by decide)]
      decide
    · rw [← mc_delete_iso f.symm, mc_iso f, intact_value]
      change 4 < mc (cut 0 3)
      rw [other_value 0 3 (by decide) (by decide) hf]
      decide

end
end MajorityExample

open MajorityExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_bujtas_et_al_majority_coloring_edge_critical.main) := by
  intro claim
  exact violates (SimpleGraph.Iso.comap (Equiv.ulift : ULift V ≃ V) G) (claim _ _)
