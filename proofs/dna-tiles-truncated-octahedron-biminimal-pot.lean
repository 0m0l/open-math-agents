import OMAStatements.S_dna_tiles_truncated_octahedron_biminimal_pot

namespace TruncOctProof

open OMA.S_dna_tiles_truncated_octahedron_biminimal_pot

abbrev V := Fin 24
abbrev F := Fin 6
abbrev Edges (n m : ℕ) := Fin m → Fin n × Fin n × ℕ

section Incidences

variable {n m : ℕ}

def graphOf (E : Edges n m) : Multigraph n := fun p =>
  ((Finset.univ : Finset (Fin m)).filter fun i => s((E i).1, (E i).2.1) = p).card

def tileAt (E : Edges n m) (v : Fin n) : Tile :=
  ((Finset.univ : Finset (Fin m)).val.filter fun i => (E i).1 = v).map
      (fun i => ((E i).2.2, true)) +
  ((Finset.univ : Finset (Fin m)).val.filter fun i => (E i).2.1 = v).map
      (fun i => ((E i).2.2, false))

lemma count_out (E : Edges n m) (v : Fin n) (a : ℕ) :
    Multiset.count (a, true) (tileAt E v) =
      ((Finset.univ : Finset (Fin m)).filter fun i => a = (E i).2.2 ∧ (E i).1 = v).card := by
  simp only [tileAt, Multiset.count_add, Multiset.count_map, Multiset.filter_filter,
    Prod.mk.injEq, eq_self, Bool.true_eq_false, and_true, and_false, false_and, Multiset.filter_false,
    Multiset.card_zero, add_zero, Finset.card, Finset.filter_val]

lemma count_in (E : Edges n m) (v : Fin n) (a : ℕ) :
    Multiset.count (a, false) (tileAt E v) =
      ((Finset.univ : Finset (Fin m)).filter fun i => a = (E i).2.2 ∧ (E i).2.1 = v).card := by
  simp only [tileAt, Multiset.count_add, Multiset.count_map, Multiset.filter_filter,
    Prod.mk.injEq, eq_self, Bool.false_eq_true, and_true, and_false, false_and, Multiset.filter_false,
    Multiset.card_zero, zero_add, Finset.card, Finset.filter_val]

lemma mem_out (E : Edges n m) (v : Fin n) (a : ℕ) :
    (a, true) ∈ tileAt E v ↔ ∃ i, a = (E i).2.2 ∧ (E i).1 = v := by
  rw [← Multiset.count_pos, count_out, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_in (E : Edges n m) (v : Fin n) (a : ℕ) :
    (a, false) ∈ tileAt E v ↔ ∃ i, a = (E i).2.2 ∧ (E i).2.1 = v := by
  rw [← Multiset.count_pos, count_in, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]

lemma has_edge (E : Edges n m) (i : Fin m) :
    0 < graphOf E s((E i).1, (E i).2.1) :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

lemma has_bond {P : Pot} {t : Tile} {a : ℕ} {b : Bool}
    (ht : t ∈ P) (ha : (a, b) ∈ t) : a ∈ bondTypes P :=
  Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr
    ⟨(a, b), Multiset.mem_toFinset.mpr ha, rfl⟩⟩

-- Change two heads. The two old and the two new contributions are kept
-- on opposite sides of an equality, so that no subtraction is needed here.
def newHead (p q : Fin n × Fin n × ℕ) : Fin n × Fin n × ℕ :=
  (p.1, q.2.1, p.2.2)

def switched (E : Edges n m) (i j : Fin m) : Edges n m := fun k =>
  if k = i then newHead (E i) (E j) else if k = j then newHead (E j) (E i) else E k

lemma switch_sum (E : Edges n m) (i j : Fin m) (h : i ≠ j)
    (f : Fin n × Fin n × ℕ → ℕ) :
    (∑ k, f (switched E i j k)) + (f (E i) + f (E j)) =
    (∑ k, f (E k)) + (f (newHead (E i) (E j)) + f (newHead (E j) (E i))) := by
  let S := (Finset.univ : Finset (Fin m)).erase i
  have hj : j ∈ S := Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ j⟩
  have same : (∑ k ∈ S.erase j, f (switched E i j k)) =
      ∑ k ∈ S.erase j, f (E k) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    obtain ⟨kj, ks⟩ := Finset.mem_erase.mp hk
    have ki : k ≠ i := (Finset.mem_erase.mp ks).1
    rw [switched, if_neg ki, if_neg kj]
  have hi : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
  rw [← Finset.add_sum_erase _ (fun k => f (switched E i j k)) hi,
    ← Finset.add_sum_erase _ (fun k => f (E k)) hi,
    ← Finset.add_sum_erase S (fun k => f (switched E i j k)) hj,
    ← Finset.add_sum_erase S (fun k => f (E k)) hj, same]
  have si : switched E i j i = newHead (E i) (E j) := by
    rw [switched, if_pos rfl]
  have sj : switched E i j j = newHead (E j) (E i) := by
    rw [switched, if_neg h.symm, if_pos rfl]
  rw [si, sj]
  ac_rfl

lemma switch_equal (E : Edges n m) (i j : Fin m) (h : i ≠ j)
    (f : Fin n × Fin n × ℕ → ℕ)
    (he : f (E i) + f (E j) = f (newHead (E i) (E j)) + f (newHead (E j) (E i))) :
    (∑ k, f (switched E i j k)) = ∑ k, f (E k) := by
  have hs := switch_sum E i j h f
  rw [← he] at hs
  exact Nat.add_right_cancel hs

lemma switched_tiles (E : Edges n m) (i j : Fin m) (h : i ≠ j)
    (hc : (E i).2.2 = (E j).2.2) (v : Fin n) :
    tileAt (switched E i j) v = tileAt E v := by
  apply Multiset.ext.mpr
  rintro ⟨a, b⟩
  cases b
  · rw [count_in, count_in, Finset.card_filter, Finset.card_filter]
    exact switch_equal E i j h (fun p => if a = p.2.2 ∧ p.2.1 = v then 1 else 0)
      (by simp only [newHead, hc]; exact add_comm _ _)
  · rw [count_out, count_out, Finset.card_filter, Finset.card_filter]
    exact switch_equal E i j h (fun p => if a = p.2.2 ∧ p.1 = v then 1 else 0) rfl

end Incidences

-- Each row lists two square neighbours and the unique neighbour off the square.
def turnA : V → V :=
  ![1, 3, 0, 2, 9, 10, 13, 14, 4, 16, 17, 6, 5, 18, 19, 7, 8, 12, 11, 15, 22, 20, 23, 21]

def turnB : V → V :=
  ![2, 0, 3, 1, 8, 12, 11, 15, 16, 4, 5, 18, 17, 6, 7, 19, 9, 10, 13, 14, 21, 23, 20, 22]

def link : V → V :=
  ![4, 5, 6, 7, 0, 1, 2, 3, 10, 11, 8, 9, 14, 15, 12, 13, 20, 21, 22, 23, 16, 17, 18, 19]

def opp : V → V :=
  ![3, 2, 1, 0, 16, 17, 18, 19, 9, 8, 12, 13, 10, 11, 15, 14, 4, 5, 6, 7, 23, 22, 21, 20]

def face : V → F :=
  ![0, 0, 0, 0, 1, 2, 3, 4, 1, 1, 2, 3, 2, 3, 4, 4, 1, 2, 3, 4, 5, 5, 5, 5]

def root : F → V :=
  ![0, 4, 5, 6, 7, 20]

abbrev Adj (u v : V) : Prop := v = turnA u ∨ v = turnB u ∨ v = link u

abbrev Allowed (u v x y : V) : Prop :=
  u = x ∨ v = y ∨ (v = link u ∧ y = link x ∧ (x = opp u ∨ y = opp v))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma neighbours : ∀ u v : V,
    truncOct s(u, v) =
      (if turnA u = v then 1 else 0) + (if turnB u = v then 1 else 0) +
        (if link u = v then 1 else 0) ∧
    (0 < truncOct s(u, v) ↔ Adj u v) := by
  decide +kernel

lemma loopless : ∀ u : V, truncOct s(u, u) = 0 := by decide +kernel

abbrev Operator := (V → ℕ) → V → ℕ

def baseRow : Operator := fun f z => f (turnA z) + f (turnB z) + f (link z)

def contribution (a b : V) : Operator := fun f z =>
  (if a = z then f b else 0) + (if b = z then f a else 0)

def changeRow (u v x y : V) : Operator := fun f z =>
  baseRow f z + (contribution u y f z + contribution x v f z) -
    (contribution u v f z + contribution x y f z)

def row {m : ℕ} (E : Edges 24 m) : Operator := fun f z =>
  ∑ i, contribution (E i).1 (E i).2.1 f z

lemma one_row (a b : V) (h : a ≠ b) (f : V → ℕ) (z : V) :
    (∑ w : V, (if s(a, b) = s(z, w) then 1 else 0) * f w) = contribution a b f z := by
  simp only [Sym2.eq_iff]
  by_cases ha : a = z
  · subst z
    simp [contribution, h.symm, ite_mul]
  · by_cases hb : b = z
    · subst z
      simp [contribution, h, ite_mul]
    · simp [contribution, ha, hb]

lemma row_eq {m : ℕ} (E : Edges 24 m) (h : ∀ i, (E i).1 ≠ (E i).2.1)
    (f : V → ℕ) (z : V) :
    row E f z = ∑ w : V, graphOf E s(z, w) * f w := by
  simp only [graphOf, Finset.card_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (one_row _ _ (h i) f z).symm

lemma base_eq (f : V → ℕ) (z : V) :
    (∑ w : V, truncOct s(z, w) * f w) = baseRow f z := by
  have h (w : V) := (neighbours z w).1
  simp only [h, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq, baseRow]

lemma row_iso {m : ℕ} (E : Edges 24 m) (e : V ≃ V)
    (he : ∀ u v, graphOf E s(u, v) = truncOct s(e u, e v))
    (f : V → ℕ) (z : V) :
    row E (fun w => f (e w)) z = baseRow f (e z) := by
  have hn : ∀ i, (E i).1 ≠ (E i).2.1 := by
    intro i hi
    have hp := has_edge E i
    rw [he, hi, loopless] at hp
    exact (Nat.lt_irrefl 0) hp
  rw [row_eq E hn]
  simp only [he]
  exact (Equiv.sum_comp e (fun w => truncOct s(e z, w) * f w)).trans (base_eq f (e z))

lemma row_switch {m : ℕ} (E : Edges 24 m) (hg : ∀ p, truncOct p = graphOf E p)
    (i j : Fin m) (h : i ≠ j) (f : V → ℕ) (z : V) :
    row (switched E i j) f z =
      changeRow (E i).1 (E i).2.1 (E j).1 (E j).2.1 f z := by
  have horig : row E f z = baseRow f z :=
    row_iso E (Equiv.refl V) (fun u v => (hg s(u, v)).symm) f z
  have hs := switch_sum E i j h (fun p => contribution p.1 p.2.1 f z)
  change row (switched E i j) f z +
      (contribution (E i).1 (E i).2.1 f z + contribution (E j).1 (E j).2.1 f z) =
    row E f z + (contribution (E i).1 (E j).2.1 f z +
      contribution (E j).1 (E i).2.1 f z) at hs
  rw [horig] at hs
  unfold changeRow
  rw [← hs, Nat.add_sub_cancel]

-- The number of walks of length five between the endpoints of an edge
-- in the original graph is either 35 or 40.
def five (L : Operator) (s t : V) : ℕ :=
  L (L (L (L (L (fun z => if z = t then 1 else 0))))) s

abbrev Hit (L : Operator) (s t : V) : Prop := five L s t = 35 ∨ five L s t = 40

lemma five_map {L M : Operator} {g : V → V} (hg : Function.Injective g)
    (h : ∀ (f : V → ℕ) (z : V), L (fun w => f (g w)) z = M f (g z)) (s t : V) :
    five L s t = five M (g s) (g t) := by
  let d : V → ℕ := fun w => if w = g t then 1 else 0
  have start : (fun z : V => if z = t then 1 else 0) = (fun z => d (g z)) := by
    funext z
    simp only [d, hg.eq_iff]
  have step : ∀ f : V → ℕ, L (fun w => f (g w)) = fun z => M f (g z) :=
    fun f => funext (h f)
  unfold five
  rw [start, step d, step (M d), step (M (M d)), step (M (M (M d))),
    step (M (M (M (M d))))]

-- Row u gives the rotation carrying u to 0. Reflection in the third
-- coordinate fixes 0 and exchanges its two square neighbours.
def move : V → V → V :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
    ![2, 0, 3, 1, 6, 4, 7, 5, 11, 13, 9, 15, 8, 14, 10, 12, 18, 16, 19, 17, 22, 20, 23, 21],
    ![1, 3, 0, 2, 5, 7, 4, 6, 12, 10, 14, 8, 15, 9, 13, 11, 17, 19, 16, 18, 21, 23, 20, 22],
    ![3, 2, 1, 0, 7, 6, 5, 4, 15, 14, 13, 12, 11, 10, 9, 8, 19, 18, 17, 16, 23, 22, 21, 20],
    ![4, 9, 8, 16, 0, 11, 10, 20, 2, 1, 6, 5, 18, 17, 22, 21, 3, 13, 12, 23, 7, 15, 14, 19],
    ![8, 4, 16, 9, 10, 0, 20, 11, 5, 17, 1, 21, 2, 22, 6, 18, 12, 3, 23, 13, 14, 7, 19, 15],
    ![9, 16, 4, 8, 11, 20, 0, 10, 18, 6, 22, 2, 21, 1, 17, 5, 13, 23, 3, 12, 15, 19, 7, 14],
    ![16, 8, 9, 4, 20, 10, 11, 0, 21, 22, 17, 18, 5, 6, 1, 2, 23, 12, 13, 3, 19, 14, 15, 7],
    ![5, 10, 12, 17, 1, 8, 14, 21, 0, 3, 4, 7, 16, 19, 20, 23, 2, 9, 15, 22, 6, 11, 13, 18],
    ![6, 13, 11, 18, 2, 15, 9, 22, 3, 0, 7, 4, 19, 16, 23, 20, 1, 14, 8, 21, 5, 12, 10, 17],
    ![11, 6, 18, 13, 9, 2, 22, 15, 4, 16, 0, 20, 3, 23, 7, 19, 8, 1, 21, 14, 10, 5, 17, 12],
    ![10, 17, 5, 12, 8, 21, 1, 14, 16, 4, 20, 0, 23, 3, 19, 7, 9, 22, 2, 15, 11, 18, 6, 13],
    ![12, 5, 17, 10, 14, 1, 21, 8, 7, 19, 3, 23, 0, 20, 4, 16, 15, 2, 22, 9, 13, 6, 18, 11],
    ![13, 18, 6, 11, 15, 22, 2, 9, 19, 7, 23, 3, 20, 0, 16, 4, 14, 21, 1, 8, 12, 17, 5, 10],
    ![18, 11, 13, 6, 22, 9, 15, 2, 20, 23, 16, 19, 4, 7, 0, 3, 21, 8, 14, 1, 17, 10, 12, 5],
    ![17, 12, 10, 5, 21, 14, 8, 1, 23, 20, 19, 16, 7, 4, 3, 0, 22, 15, 9, 2, 18, 13, 11, 6],
    ![7, 14, 15, 19, 3, 12, 13, 23, 1, 2, 5, 6, 17, 18, 21, 22, 0, 10, 11, 20, 4, 8, 9, 16],
    ![15, 7, 19, 14, 13, 3, 23, 12, 6, 18, 2, 22, 1, 21, 5, 17, 11, 0, 20, 10, 9, 4, 16, 8],
    ![14, 19, 7, 15, 12, 23, 3, 13, 17, 5, 21, 1, 22, 2, 18, 6, 10, 20, 0, 11, 8, 16, 4, 9],
    ![19, 15, 14, 7, 23, 13, 12, 3, 22, 21, 18, 17, 6, 5, 2, 1, 20, 11, 10, 0, 16, 9, 8, 4],
    ![20, 22, 21, 23, 16, 18, 17, 19, 9, 8, 11, 10, 13, 12, 15, 14, 4, 6, 5, 7, 0, 2, 1, 3],
    ![21, 20, 23, 22, 17, 16, 19, 18, 10, 12, 8, 14, 9, 15, 11, 13, 5, 4, 7, 6, 1, 0, 3, 2],
    ![22, 23, 20, 21, 18, 19, 16, 17, 13, 11, 15, 9, 14, 8, 12, 10, 6, 7, 4, 5, 2, 3, 0, 1],
    ![23, 21, 22, 20, 19, 17, 18, 16, 14, 15, 12, 13, 10, 11, 8, 9, 7, 5, 6, 4, 3, 1, 2, 0]]

def mirror : V → V :=
  ![0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 11, 10, 13, 12, 15, 14, 16, 18, 17, 19, 20, 22, 21, 23]

def reflectIf (u v z : V) : V :=
  if v = turnB u then mirror z else z

def toBase (u v z : V) : V := reflectIf u v (move u z)

abbrev Preserves (g : V → V) (z : V) : Prop :=
  g (link z) = link (g z) ∧ g (opp z) = opp (g z) ∧
    ((g (turnA z) = turnA (g z) ∧ g (turnB z) = turnB (g z)) ∨
     (g (turnA z) = turnB (g z) ∧ g (turnB z) = turnA (g z)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma toBase_data : ∀ u v : V, Adj u v →
    toBase u v u = 0 ∧ (toBase u v v = 1 ∨ toBase u v v = 4) ∧
    ∀ z : V, move (move u 0) (reflectIf u v (toBase u v z)) = z ∧
      Preserves (toBase u v) z := by
  decide +kernel

lemma normalise (u v : V) (ha : Adj u v) :
    ∃ g : V → V, Function.Injective g ∧ g u = 0 ∧ (g v = 1 ∨ g v = 4) ∧
      ∀ z, Preserves g z := by
  obtain ⟨h0, hv, hm⟩ := toBase_data u v ha
  refine ⟨toBase u v, ?_, h0, hv, fun z => (hm z).2⟩
  intro a b hab
  exact (hm a).1.symm.trans ((congrArg (fun z => move (move u 0) (reflectIf u v z)) hab).trans
    (hm b).1)

lemma map_adj {g : V → V} (hg : ∀ z, Preserves g z) {u v : V}
    (ha : Adj u v) : Adj (g u) (g v) := by
  obtain ⟨hc, _, ht⟩ := hg u
  rcases ha with rfl | rfl | rfl
  · exact ht.elim (fun h => Or.inl h.1) (fun h => Or.inr (Or.inl h.1))
  · exact ht.elim (fun h => Or.inr (Or.inl h.2)) (fun h => Or.inl h.2)
  · exact Or.inr (Or.inr hc)

lemma map_base {g : V → V} (hg : ∀ z, Preserves g z) (f : V → ℕ) (z : V) :
    baseRow (fun w => f (g w)) z = baseRow f (g z) := by
  obtain ⟨hc, _, ht⟩ := hg z
  unfold baseRow
  dsimp only
  rcases ht with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [hc, ha, hb]
  · rw [hc, ha, hb, add_comm (f (turnB (g z))) (f (turnA (g z)))]

lemma map_change {g : V → V} (hi : Function.Injective g) (hg : ∀ z, Preserves g z)
    (u v x y : V) (f : V → ℕ) (z : V) :
    changeRow u v x y (fun w => f (g w)) z =
      changeRow (g u) (g v) (g x) (g y) f (g z) := by
  unfold changeRow
  rw [map_base hg]
  simp only [contribution, hi.eq_iff]

lemma base_hit (u v : V) (ha : Adj u v) : Hit baseRow u v := by
  obtain ⟨g, hi, hu, hv, hp⟩ := normalise u v ha
  unfold Hit
  rw [five_map (L := baseRow) (M := baseRow) hi (map_base hp) u v, hu]
  have good : ∀ w : V, w = 1 ∨ w = 4 → Hit baseRow 0 w := by decide +kernel
  exact good _ hv

-- Both new edges have to pass the test. The second test removes the three
-- false positives that occur when the first edge is a square edge.
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
lemma sample_swaps : ∀ v : V, v = 1 ∨ v = 4 → ∀ x y : V, Adj x y →
    0 ≠ x → 0 ≠ y → v ≠ x → v ≠ y →
    Hit (changeRow 0 v x y) 0 y → Hit (changeRow 0 v x y) x v → Allowed 0 v x y := by
  decide +kernel

lemma allowed_of_tests {u v x y : V} (huv : Adj u v) (hxy : Adj x y)
    (huy : u ≠ y) (hvx : v ≠ x)
    (ha : Hit (changeRow u v x y) u y) (hb : Hit (changeRow u v x y) x v) :
    Allowed u v x y := by
  by_cases hux : u = x
  · exact Or.inl hux
  by_cases hvy : v = y
  · exact Or.inr (Or.inl hvy)
  obtain ⟨g, hi, hu, hv, hp⟩ := normalise u v huv
  have commute := five_map (L := changeRow u v x y)
    (M := changeRow (g u) (g v) (g x) (g y)) hi (map_change hi hp u v x y)
  simp only [Hit, commute] at ha hb
  have hs := sample_swaps (g v) hv (g x) (g y) (map_adj hp hxy)
  rw [← hu] at hs
  have ok := hs (fun h => hux (hi h)) (fun h => huy (hi h))
    (fun h => hvx (hi h)) (fun h => hvy (hi h)) ha hb
  have hc : ∀ z, g (link z) = link (g z) := fun z => (hp z).1
  have hd : ∀ z, g (opp z) = opp (g z) := fun z => (hp z).2.1
  simpa only [Allowed, ← hc, ← hd, hi.eq_iff] using ok

lemma adj_ne : ∀ u v : V, Adj u v → u ≠ v := by decide +kernel

lemma edge_adj {m : ℕ} (E : Edges 24 m) (h : ∀ p, truncOct p = graphOf E p) (i : Fin m) :
    Adj (E i).1 (E i).2.1 := by
  apply (neighbours _ _).2.mp
  rw [h]
  exact has_edge E i

lemma switch_rule {P : Pot} (safe : BuildsSafely P truncOct) {m : ℕ} (E : Edges 24 m)
    (hg : ∀ p, truncOct p = graphOf E p) (ht : ∀ v, tileAt E v ∈ P)
    (i j : Fin m) (hc : (E i).2.2 = (E j).2.2) :
    Allowed (E i).1 (E i).2.1 (E j).1 (E j).2.1 := by
  by_cases hij : i = j
  · subst j
    exact Or.inl rfl
  have real : Realises P (graphOf (switched E i j)) := by
    refine ⟨m, switched E i j, fun _ => rfl, ?_⟩
    intro z
    change tileAt (switched E i j) z ∈ P
    rw [switched_tiles E i j hij hc z]
    exact ht z
  obtain ⟨e, he⟩ := safe.2.2 _ real
  have hadj (k : Fin m) :
      Adj (e (switched E i j k).1) (e (switched E i j k).2.1) := by
    apply (neighbours _ _).2.mp
    rw [← he]
    exact has_edge (switched E i j) k
  have hai := hadj i
  have haj := hadj j
  simp [switched, Ne.symm hij, newHead] at hai haj
  have hmap : ∀ (f : V → ℕ) (z : V),
      changeRow (E i).1 (E i).2.1 (E j).1 (E j).2.1 (fun w => f (e w)) z =
        baseRow f (e z) := by
    intro f z
    rw [← row_switch E hg i j hij]
    exact row_iso (switched E i j) e he f z
  have hw := five_map (L := changeRow (E i).1 (E i).2.1 (E j).1 (E j).2.1)
    (M := baseRow) e.injective hmap
  refine allowed_of_tests (edge_adj E hg i) (edge_adj E hg j)
    (fun h => adj_ne _ _ hai (congrArg e h))
    (fun h => adj_ne _ _ haj (congrArg e h.symm)) ?_ ?_
  · unfold Hit
    rw [hw]
    exact base_hit _ _ hai
  · unfold Hit
    rw [hw]
    exact base_hit _ _ haj

-- The two alternatives correspond to the two possible relative directions.
abbrev Possible (u v x y : V) : Prop := Allowed u v x y ∨ Allowed u v y x

lemma link_inv : ∀ u : V, link (link u) = u := by decide +kernel

lemma allowed_reverse {u v x y : V} (h : Allowed u v x y) : Allowed v u y x := by
  rcases h with ha | hb | ⟨hv, hy, hd⟩
  · exact Or.inr (Or.inl ha)
  · exact Or.inl hb
  · exact Or.inr (Or.inr ⟨by rw [hv, link_inv], by rw [hy, link_inv], hd.symm⟩)

lemma face_link : ∀ u : V, face u ≠ face (link u) := by decide +kernel

lemma square_rule {u v x y : V} (hs : face u = face v) (h : Allowed u v x y) :
    u = x ∨ v = y := by
  rcases h with ha | hb | ⟨hv, _⟩
  · exact Or.inl ha
  · exact Or.inr hb
  · exact (face_link u (hs.trans (congrArg face hv))).elim

lemma face_a : ∀ u : V, face (turnA u) = face u := by decide +kernel
lemma face_b : ∀ u : V, face (turnB u) = face u := by decide +kernel
lemma face_d : ∀ u : V, face (opp u) = face u := by decide +kernel
lemma face_root : ∀ r : F, face (root r) = r := by decide +kernel
lemma adj_reverse : ∀ u v : V, Adj u v → Adj v u := by decide +kernel
lemma adj_da : ∀ u : V, Adj (opp u) (turnA u) := by decide +kernel
lemma adj_db : ∀ u : V, Adj (opp u) (turnB u) := by decide +kernel
lemma opp_diag : ∀ u : V, opp (turnA u) = turnB u := by decide +kernel
lemma ne_opp : ∀ u : V, u ≠ opp u := by decide +kernel
lemma ne_ab : ∀ u : V, turnA u ≠ turnB u := by decide +kernel

lemma common_neighbours : ∀ u x : V, u ≠ x → Adj x (turnA u) → Adj x (turnB u) →
    x = opp u := by decide +kernel

lemma link_match : ∀ u y : V, Adj (opp u) y → Allowed u (link u) (opp u) y →
    y = link (opp u) := by decide +kernel

lemma disjoint_sides : ∀ u : V, ¬ Possible (opp u) (turnA u) u (turnB u) := by
  decide +kernel

lemma disjoint_sides_alt : ∀ u : V, ¬ Possible u (turnA u) (opp u) (turnB u) := by
  decide +kernel

-- The two links at the ends of a diagonal exhaust their common colour.
abbrev PairEnd (u x : V) : Prop :=
  x = u ∨ x = opp u ∨ x = link u ∨ x = link (opp u)

set_option maxHeartbeats 3000000 in
lemma pair_support : ∀ x y : V, Adj x y → ∀ u : V,
    Possible u (link u) x y → Possible (opp u) (link (opp u)) x y →
    y = link x ∧ PairEnd u x := by
  decide +kernel

lemma pair_centre : ∀ u x : V, PairEnd u x → PairEnd u (opp x) → face u = face x := by
  decide +kernel

-- A labelling records the necessary swap condition just proved.
structure Labelling (P : Pot) where
  m : ℕ
  E : Edges 24 m
  graph : ∀ p, truncOct p = graphOf E p
  tiles : ∀ z, tileAt E z ∈ P
  rule : ∀ i j, (E i).2.2 = (E j).2.2 → Allowed (E i).1 (E i).2.1 (E j).1 (E j).2.1

namespace Labelling

variable {P : Pot} (L : Labelling P)

def tile (u : V) : Tile := tileAt L.E u

def Arrow (u v : V) (a : ℕ) : Prop :=
  ∃ i, a = (L.E i).2.2 ∧ (L.E i).1 = u ∧ (L.E i).2.1 = v

def Uses (u v : V) (a : ℕ) : Prop := L.Arrow u v a ∨ L.Arrow v u a

lemma some_colour (u v : V) (h : Adj u v) : ∃ a, L.Uses u v a := by
  have hp := (neighbours u v).2.mpr h
  rw [L.graph, graphOf, Finset.card_pos] at hp
  obtain ⟨i, hi⟩ := hp
  have he := Sym2.eq_iff.mp (Finset.mem_filter.mp hi).2
  refine ⟨(L.E i).2.2, ?_⟩
  rcases he with he | he
  · exact Or.inl ⟨i, rfl, he⟩
  · exact Or.inr ⟨i, rfl, he⟩

lemma arrow_adj {u v : V} {a : ℕ} (h : L.Arrow u v a) : Adj u v := by
  obtain ⟨i, _, rfl, rfl⟩ := h
  exact edge_adj L.E L.graph i

lemma uses_adj {u v : V} {a : ℕ} (h : L.Uses u v a) : Adj u v :=
  Or.elim h (fun p => L.arrow_adj p) (fun p => adj_reverse v u (L.arrow_adj p))

lemma arrow_out {u v : V} {a : ℕ} (h : L.Arrow u v a) : (a, true) ∈ L.tile u := by
  obtain ⟨i, h1, h2, _⟩ := h
  exact (mem_out L.E u a).mpr ⟨i, h1, h2⟩

lemma arrow_in {u v : V} {a : ℕ} (h : L.Arrow u v a) : (a, false) ∈ L.tile v := by
  obtain ⟨i, h1, _, h2⟩ := h
  exact (mem_in L.E v a).mpr ⟨i, h1, h2⟩

lemma used_bond {u v : V} {a : ℕ} (h : L.Uses u v a) : a ∈ bondTypes P := by
  rcases h with h | h
  · exact has_bond (L.tiles u) (L.arrow_out h)
  · exact has_bond (L.tiles u) (L.arrow_in h)

lemma arrow_rule {u v x y : V} {a : ℕ} (h : L.Arrow u v a) (k : L.Arrow x y a) :
    Allowed u v x y := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  obtain ⟨j, hj, rfl, rfl⟩ := k
  exact L.rule i j (hi.symm.trans hj)

lemma possible {u v x y : V} {a : ℕ} (h : L.Uses u v a) (k : L.Uses x y a) :
    Possible u v x y := by
  rcases h with h | h <;> rcases k with k | k
  · exact Or.inl (L.arrow_rule h k)
  · exact Or.inr (L.arrow_rule h k)
  · exact Or.inr (allowed_reverse (L.arrow_rule h k))
  · exact Or.inl (allowed_reverse (L.arrow_rule h k))

lemma matched {u v x : V} {a : ℕ} (h : L.Uses u v a) (he : L.tile u = L.tile x) :
    ∃ y, L.Uses x y a ∧ Allowed u v x y := by
  rcases h with h | h
  · have hm := L.arrow_out h
    rw [he] at hm
    obtain ⟨j, hj, hx⟩ := (mem_out L.E x a).mp hm
    have p : L.Arrow x (L.E j).2.1 a := ⟨j, hj, hx, rfl⟩
    exact ⟨_, Or.inl p, L.arrow_rule h p⟩
  · have hm := L.arrow_in h
    rw [he] at hm
    obtain ⟨j, hj, hx⟩ := (mem_in L.E x a).mp hm
    have p : L.Arrow (L.E j).1 x a := ⟨j, hj, rfl, hx⟩
    exact ⟨_, Or.inr p, allowed_reverse (L.arrow_rule h p)⟩

lemma matched_side {u v x : V} {a : ℕ} (h : L.Uses u v a)
    (hs : face u = face v) (hx : u ≠ x) (he : L.tile u = L.tile x) :
    L.Uses x v a := by
  obtain ⟨y, hy, hr⟩ := L.matched h he
  rw [(square_rule hs hr).resolve_left hx]
  exact hy

lemma diagonal {u x : V} (hne : u ≠ x) (he : L.tile u = L.tile x) : x = opp u := by
  obtain ⟨a, ha⟩ := L.some_colour u (turnA u) (Or.inl rfl)
  obtain ⟨b, hb⟩ := L.some_colour u (turnB u) (Or.inr (Or.inl rfl))
  exact common_neighbours u x hne
    (L.uses_adj (L.matched_side ha (face_a u).symm hne he))
    (L.uses_adj (L.matched_side hb (face_b u).symm hne he))

lemma same_face {u x : V} (he : L.tile u = L.tile x) : face u = face x := by
  by_cases hx : u = x
  · rw [hx]
  · rw [L.diagonal hx he, face_d]

lemma distinct_adj {u v : V} (ha : Adj u v) : L.tile u ≠ L.tile v := by
  intro h
  have hno : ∀ z : V, ¬ Adj z (opp z) := by decide +kernel
  rw [L.diagonal (adj_ne u v ha) h] at ha
  exact hno u ha

lemma other_diag (u : V) (he : L.tile u = L.tile (opp u)) :
    L.tile (turnA u) ≠ L.tile (turnB u) := by
  intro hf
  obtain ⟨a, ha⟩ := L.some_colour u (turnA u) (Or.inl rfl)
  have hd := L.matched_side ha (face_a u).symm (ne_opp u) he
  have hr : L.Uses (turnA u) u a := Or.symm ha
  have hb := L.matched_side hr (face_a u) (ne_ab u) hf
  exact disjoint_sides u (L.possible hd (Or.symm hb))

lemma shared_links (u : V) (he : L.tile u = L.tile (opp u)) :
    ∃ a, L.Uses u (link u) a ∧ L.Uses (opp u) (link (opp u)) a := by
  obtain ⟨a, ha⟩ := L.some_colour u (link u) (Or.inr (Or.inr rfl))
  obtain ⟨y, hy, hr⟩ := L.matched ha he
  rw [link_match u y (L.uses_adj hy) hr] at hy
  exact ⟨a, ha, hy⟩

end Labelling

lemma card_three {α : Type} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  have ha : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset α) := by simp [hbc]
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_singleton]

lemma card_square {p d a b : Tile}
    (hpa : p ≠ a) (hpb : p ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hdiag : p = d → a ≠ b) :
    3 ≤ ({p, d, a, b} : Finset Tile).card ∧
    (({p, d, a, b} : Finset Tile).card = 3 → p = d ∨ a = b) := by
  by_cases hp : p = d
  · rw [hp, Finset.insert_idem, card_three hda hdb (hdiag hp)]
    exact ⟨le_rfl, fun _ => Or.inl rfl⟩
  by_cases ha : a = b
  · rw [ha, Finset.insert_eq_of_mem (Finset.mem_singleton_self b), card_three hp hpb hdb]
    exact ⟨le_rfl, fun _ => Or.inr rfl⟩
  have hn : p ∉ ({d, a, b} : Finset Tile) := by simp [hp, hpa, hpb]
  rw [Finset.card_insert_of_notMem hn, card_three hda hdb ha]
  omega

lemma grouped_bound {α : Type} [DecidableEq α] (S : F → Finset α) (T : Finset α)
    (sub : ∀ r x, x ∈ S r → x ∈ T)
    (unique : ∀ r s x, x ∈ S r → x ∈ S s → r = s) :
    (∑ r, (S r).card) ≤ T.card := by
  have hd : ((Finset.univ : Finset F) : Set F).PairwiseDisjoint S := by
    intro r _ s _ h
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact h (unique r s x hx hy)
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hx
  exact sub r x hr

lemma six_triples : (∑ _ : F, (3 : ℕ)) = 18 := by decide +kernel

namespace Labelling

variable {P : Pot} (L : Labelling P)

def block (r : F) : Finset Tile :=
  {L.tile (root r), L.tile (opp (root r)), L.tile (turnA (root r)), L.tile (turnB (root r))}

lemma block_info (r : F) :
    3 ≤ (L.block r).card ∧ ((L.block r).card = 3 →
      L.tile (root r) = L.tile (opp (root r)) ∨
      L.tile (turnA (root r)) = L.tile (turnB (root r))) := by
  unfold block
  apply card_square
  · exact L.distinct_adj (Or.inl rfl)
  · exact L.distinct_adj (Or.inr (Or.inl rfl))
  · exact L.distinct_adj (adj_da _)
  · exact L.distinct_adj (adj_db _)
  · exact L.other_diag _

lemma block_mem {r : F} {t : Tile} (ht : t ∈ L.block r) :
    ∃ u : V, face u = r ∧ L.tile u = t := by
  simp only [block, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with h | h | h | h
  · exact ⟨_, face_root r, h.symm⟩
  · exact ⟨_, (face_d _).trans (face_root r), h.symm⟩
  · exact ⟨_, (face_a _).trans (face_root r), h.symm⟩
  · exact ⟨_, (face_b _).trans (face_root r), h.symm⟩

lemma block_bound : (∑ r, (L.block r).card) ≤ P.card := by
  apply grouped_bound
  · intro r t ht
    obtain ⟨u, _, rfl⟩ := L.block_mem ht
    exact L.tiles u
  · intro r s t ht kt
    obtain ⟨u, hu, he⟩ := L.block_mem ht
    obtain ⟨v, hv, hf⟩ := L.block_mem kt
    exact hu.symm.trans ((L.same_face (he.trans hf.symm)).trans hv)

lemma repeated (hc : P.card = 18) (r : F) :
    ∃ u : V, face u = r ∧ L.tile u = L.tile (opp u) := by
  have he : (L.block r).card = 3 := by
    by_contra hn
    have hl := (L.block_info r).1
    have hlt : (∑ _ : F, (3 : ℕ)) < ∑ s, (L.block s).card :=
      Finset.sum_lt_sum (fun s _ => (L.block_info s).1) ⟨r, Finset.mem_univ _, by omega⟩
    rw [six_triples] at hlt
    have hb := L.block_bound
    omega
  rcases (L.block_info r).2 he with h | h
  · exact ⟨_, face_root r, h⟩
  · exact ⟨turnA (root r), (face_a _).trans (face_root r), by rw [opp_diag, h]⟩

def OnSide (r : F) (a : ℕ) : Prop :=
  ∃ u v : V, face u = r ∧ face v = r ∧ L.Uses u v a

def OnPair (r : F) (a : ℕ) : Prop :=
  ∃ u : V, face u = r ∧ L.Uses u (link u) a ∧ L.Uses (opp u) (link (opp u)) a

lemma side_unique {r s : F} {a : ℕ} (h : L.OnSide r a) (k : L.OnSide s a) : r = s := by
  obtain ⟨u, v, hu, hv, hp⟩ := h
  obtain ⟨x, y, hx, hy, hq⟩ := k
  have he := hu.trans hv.symm
  rcases L.possible hp hq with h1 | h2
  · rcases square_rule he h1 with h | h
    · exact hu.symm.trans ((congrArg face h).trans hx)
    · exact hv.symm.trans ((congrArg face h).trans hy)
  · rcases square_rule he h2 with h | h
    · exact hu.symm.trans ((congrArg face h).trans hy)
    · exact hv.symm.trans ((congrArg face h).trans hx)

lemma pair_unique {r s : F} {a : ℕ} (h : L.OnPair r a) (k : L.OnPair s a) : r = s := by
  obtain ⟨u, hu, h1, h2⟩ := h
  obtain ⟨x, hx, k1, k2⟩ := k
  have hfirst := pair_support _ _ (L.uses_adj k1) u (L.possible h1 k1) (L.possible h2 k1)
  have hsecond := pair_support _ _ (L.uses_adj k2) u (L.possible h1 k2) (L.possible h2 k2)
  have he := pair_centre u x hfirst.2 hsecond.2
  exact hu.symm.trans (he.trans hx)

lemma pair_not_side {r s : F} {a : ℕ} (h : L.OnPair r a) (k : L.OnSide s a) : False := by
  obtain ⟨u, _, h1, h2⟩ := h
  obtain ⟨x, y, hx, hy, hk⟩ := k
  have he := pair_support x y (L.uses_adj hk) u (L.possible h1 hk) (L.possible h2 hk)
  exact face_link x ((hx.trans hy.symm).trans (congrArg face he.1))

lemma charge_unique {r s : F} {a : ℕ}
    (h : L.OnSide r a ∨ L.OnPair r a) (k : L.OnSide s a ∨ L.OnPair s a) : r = s := by
  rcases h with h | h <;> rcases k with k | k
  · exact L.side_unique h k
  · exact (L.pair_not_side k h).elim
  · exact (L.pair_not_side h k).elim
  · exact L.pair_unique h k

lemma three_colours (hc : P.card = 18) (r : F) :
    ∃ S : Finset ℕ, S.card = 3 ∧ ∀ a ∈ S, a ∈ bondTypes P ∧ (L.OnSide r a ∨ L.OnPair r a) := by
  obtain ⟨u, fu, he⟩ := L.repeated hc r
  obtain ⟨a, ha⟩ := L.some_colour u (turnA u) (Or.inl rfl)
  obtain ⟨b, hb⟩ := L.some_colour (opp u) (turnB u) (adj_db u)
  obtain ⟨c, h1, h2⟩ := L.shared_links u he
  have pa : L.OnSide r a := ⟨u, turnA u, fu, (face_a u).trans fu, ha⟩
  have pb : L.OnSide r b := ⟨opp u, turnB u, (face_d u).trans fu, (face_b u).trans fu, hb⟩
  have pc : L.OnPair r c := ⟨u, fu, h1, h2⟩
  have hab : a ≠ b := by
    intro h
    rw [h] at ha
    exact disjoint_sides_alt u (L.possible ha hb)
  have hac : a ≠ c := by
    intro h
    rw [h] at pa
    exact L.pair_not_side pc pa
  have hbc : b ≠ c := by
    intro h
    rw [h] at pb
    exact L.pair_not_side pc pb
  refine ⟨{a, b, c}, card_three hab hac hbc, ?_⟩
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨L.used_bond ha, Or.inl pa⟩
  · exact ⟨L.used_bond hb, Or.inl pb⟩
  · exact ⟨L.used_bond h1, Or.inr pc⟩

end Labelling

theorem lower_bound {P : Pot} (safe : BuildsSafely P truncOct) (hc : P.card = 18) :
    18 ≤ (bondTypes P).card := by
  obtain ⟨m, E, hg, ht⟩ := safe.1
  let L : Labelling P := ⟨m, E, hg, ht, switch_rule safe E hg ht⟩
  choose S hS using L.three_colours hc
  have h := grouped_bound S (bondTypes P) (fun r a ha => ((hS r).2 a ha).1)
    (fun r s a ha hb => L.charge_unique ((hS r).2 a ha).2 ((hS s).2 a hb).2)
  have size : ∀ r, (S r).card = 3 := fun r => (hS r).1
  simpa only [size, six_triples] using h

-- The companion problem gives this orientation in lexicographic vertex order.
def arrows : Fin 36 → V × V :=
  ![(1, 0), (0, 2), (3, 1), (3, 2), (0, 4), (1, 5),
    (6, 2), (3, 7), (8, 4), (9, 4), (10, 5), (10, 8),
    (6, 11), (9, 11), (12, 5), (6, 13), (14, 7), (14, 12),
    (15, 7), (13, 15), (8, 16), (9, 16), (17, 10), (12, 17),
    (18, 11), (13, 18), (14, 19), (15, 19), (20, 16), (17, 21),
    (20, 21), (18, 22), (20, 22), (23, 19), (23, 21), (23, 22)]

def witness : Edges 24 36 := fun i =>
  ((arrows i).1, (arrows i).2, (arrows i).1.val)

def design : Pot := Finset.univ.image (tileAt witness)

-- The outgoing neighbours at each vertex.
def fan : V → List V :=
  ![[2, 4], [0, 5], [], [1, 2, 7], [], [],
    [2, 11, 13], [], [4, 16], [4, 11, 16], [5, 8], [],
    [5, 17], [15, 18], [7, 12, 19], [7, 19], [], [10, 21],
    [11, 22], [], [16, 21, 22], [], [], [19, 21, 22]]

def occurrences : List V → V → ℕ
  | [], _ => 0
  | u :: us, v => (if u = v then 1 else 0) + occurrences us v

def weighted (x : V → ℕ) : List V → ℕ
  | [] => 0
  | u :: us => x u + weighted x us

lemma weighted_eq (x : V → ℕ) (us : List V) :
    (∑ v : V, x v * occurrences us v) = weighted x us := by
  induction us with
  | nil => simp [occurrences, weighted]
  | cons u us ih =>
    simp only [occurrences, weighted, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Fintype.sum_ite_eq, ih]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
lemma witness_graph : ∀ u v : V, graphOf witness s(u, v) = truncOct s(u, v) := by
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
lemma witness_counts : ∀ u v : V,
    Multiset.count (u.val, true) (tileAt witness v) =
      (if u = v then (fan u).length else 0) ∧
    Multiset.count (u.val, false) (tileAt witness v) = occurrences (fan u) v := by
  simp only [count_out, count_in]
  decide +kernel

lemma witness_mem (v : V) : tileAt witness v ∈ design :=
  Finset.mem_image_of_mem (tileAt witness) (Finset.mem_univ v)

lemma witness_realises : Realises design truncOct := by
  refine ⟨36, witness, ?_, witness_mem⟩
  change ∀ p, truncOct p = graphOf witness p
  exact Sym2.ind fun u v => (witness_graph u v).symm

lemma witness_types :
    bondTypes design = Finset.univ.image (fun i => (witness i).2.2) := by
  ext a
  constructor
  · intro ha
    obtain ⟨t, ht, hmem⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨⟨b, flag⟩, hx, hb⟩ := Finset.mem_image.mp hmem
    change b = a at hb
    subst b
    have hm := Multiset.mem_toFinset.mp hx
    cases flag
    · obtain ⟨i, hi, _⟩ := (mem_in witness v a).mp hm
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩
    · obtain ⟨i, hi, _⟩ := (mem_out witness v a).mp hm
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩
  · intro ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact has_bond (witness_mem (witness i).1)
      ((mem_out witness _ _).mpr ⟨i, rfl, rfl⟩)

set_option maxHeartbeats 1000000 in
lemma witness_size : (bondTypes design).card = 15 := by
  rw [witness_types]
  decide +kernel

section Balance

variable {n m : ℕ}

-- Summing either polarity over all vertices counts exactly the edges of that colour.
lemma total_ends (p : Fin m → Fin n) (b : Fin m → ℕ) (a : ℕ) :
    (∑ v : Fin n, ((Finset.univ : Finset (Fin m)).filter fun i => a = b i ∧ p i = v).card) =
    ∑ i : Fin m, if a = b i then 1 else 0 := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : a = b i <;> simp [h]

lemma balanced (E : Edges n m) (a : ℕ) :
    (∑ z, Multiset.count (a, true) (tileAt E z)) =
      ∑ z, Multiset.count (a, false) (tileAt E z) := by
  simp only [count_out, count_in]
  exact (total_ends (fun i => (E i).1) (fun i => (E i).2.2) a).trans
    (total_ends (fun i => (E i).2.1) (fun i => (E i).2.2) a).symm

def freq (p : Fin n → V) (v : V) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun z => p z = v).card

lemma sum_by_tile (p : Fin n → V) (f : V → ℕ) :
    (∑ z, f (p z)) = ∑ v, freq p v * f v := by
  simp only [freq, Finset.card_filter, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq]

lemma total_freq (p : Fin n → V) : (∑ v, freq p v) = n := by
  simpa only [mul_one, ← Fintype.card_eq_sum_ones, Fintype.card_fin] using
    (sum_by_tile p (fun _ => 1)).symm

lemma equations (E : Edges n m) (p : Fin n → V)
    (ht : ∀ z, tileAt E z = tileAt witness (p z)) (u : V) :
    (fan u).length * freq p u = weighted (freq p) (fan u) := by
  have h := balanced E u.val
  simp only [ht] at h
  rw [sum_by_tile p (fun v => Multiset.count (u.val, true) (tileAt witness v)),
    sum_by_tile p (fun v => Multiset.count (u.val, false) (tileAt witness v))] at h
  have hout (v : V) := (witness_counts u v).1
  have hin (v : V) := (witness_counts u v).2
  simp only [hout, hin, mul_ite, mul_zero, Fintype.sum_ite_eq, weighted_eq] at h
  rw [Nat.mul_comm]
  exact h

end Balance

-- The nine arguments below are the counts at sinks 4, 16, 5, 21, 2, 7, 19, 22, 11.
-- Introduce one count at a time, testing each known divisibility immediately.
abbrev SinkResult (b f c h a d g i e : ℕ) : Prop :=
  b + f + c + h + a + d + g + i + e = 0 ∨
  (b = 1 ∧ f = 1 ∧ c = 1 ∧ h = 1 ∧ a = 1 ∧ d = 1 ∧ g = 1 ∧ i = 1 ∧ e = 1)

def allLe (n : ℕ) (P : ℕ → Bool) : Bool :=
  match n with
  | 0 => P 0
  | k + 1 => P (k + 1) && allLe k P

lemma allLe_sound {n : ℕ} {P : ℕ → Bool} (h : allLe n P = true) {k : ℕ} (hk : k ≤ n) :
    P k = true := by
  induction n with
  | zero =>
    have r : k = 0 := Nat.le_zero.mp hk
    subst r
    exact h
  | succ m ih =>
    simp only [allLe, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact h.1
    · exact ih h.2 (Nat.le_of_lt_succ hlt)

def check9 (b f c h a d g i e : ℕ) : Bool :=
  if (b + (e + f)) % 3 == 0 && (e + i) % 2 == 0 &&
     (d + e + g + i) % 4 == 0 && (4*a + 5*e + d + g + i) % 12 == 0 then
    (b + f + c + h + a + d + g + i + e == 0) ||
    (b == 1 && f == 1 && c == 1 && h == 1 && a == 1 && d == 1 && g == 1 && i == 1 && e == 1)
  else true

def chk8 (b f c h a d g i : ℕ) : Bool :=
  if (f + (h + i)) % 3 == 0 && (g + (h + i)) % 3 == 0 then
    allLe (9 - (b + f + c + h + a + d + g + i)) (check9 b f c h a d g i)
  else true

def chk7 (b f c h a d g : ℕ) : Bool :=
  if (d + g) % 2 == 0 && (b + f + 10*c + 4*h + 16*d + 16*g) % 48 == 0 then
    allLe (9 - (b + f + c + h + a + d + g)) (chk8 b f c h a d g)
  else true

def chk6 (b f c h a d : ℕ) : Bool :=
  if (5*a + b + 2*c + 4*d) % 12 == 0 then
    allLe (9 - (b + f + c + h + a + d)) (chk7 b f c h a d)
  else true

def chk5 (b f c h a : ℕ) : Bool :=
  if (a + b + 2*c) % 4 == 0 then
    allLe (9 - (b + f + c + h + a)) (chk6 b f c h a)
  else true

def chk4 (b f c h : ℕ) : Bool :=
  if (b + f + 10*c + 4*h) % 16 == 0 then
    allLe (9 - (b + f + c + h)) (chk5 b f c h)
  else true

def chk3 (b f c : ℕ) : Bool :=
  if (b + f + 2*c) % 4 == 0 then
    allLe (9 - (b + f + c)) (chk4 b f c)
  else true

def chk2 (b f : ℕ) : Bool :=
  if (b + f) % 2 == 0 then
    allLe (9 - (b + f)) (chk3 b f)
  else true

def chk1 (b : ℕ) : Bool := allLe (9 - b) (chk2 b)

def chk0 : Bool := allLe 9 chk1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma chk0_ok : chk0 = true := by
  decide +kernel

lemma sink_search :
    ∀ b : ℕ, b ≤ 9 →
    ∀ f : ℕ, f ≤ 9 - b → (b + f) % 2 = 0 →
    ∀ c : ℕ, c ≤ 9 - (b + f) → (b + f + 2*c) % 4 = 0 →
    ∀ h : ℕ, h ≤ 9 - (b + f + c) → (b + f + 10*c + 4*h) % 16 = 0 →
    ∀ a : ℕ, a ≤ 9 - (b + f + c + h) → (a + b + 2*c) % 4 = 0 →
    ∀ d : ℕ, d ≤ 9 - (b + f + c + h + a) → (5*a + b + 2*c + 4*d) % 12 = 0 →
    ∀ g : ℕ, g ≤ 9 - (b + f + c + h + a + d) →
      (d + g) % 2 = 0 → (b + f + 10*c + 4*h + 16*d + 16*g) % 48 = 0 →
    ∀ i : ℕ, i ≤ 9 - (b + f + c + h + a + d + g) →
      (f + (h + i)) % 3 = 0 → (g + (h + i)) % 3 = 0 →
    ∀ e : ℕ, e ≤ 9 - (b + f + c + h + a + d + g + i) →
      (b + (e + f)) % 3 = 0 → (e + i) % 2 = 0 →
      (d + e + g + i) % 4 = 0 → (4*a + 5*e + d + g + i) % 12 = 0 →
      SinkResult b f c h a d g i e := by
  intro b hb f hf hbf c hc hbfc h hh hbfch a ha habc d hd habcd g hg hdg h14 i hi hfhi hghi e he hbef hei hdegi h6
  have p1 : chk1 b = true := allLe_sound (P := chk1) chk0_ok hb
  have p2 : chk2 b f = true := allLe_sound (P := chk2 b) p1 hf
  simp only [chk2, hbf, beq_self_eq_true, ite_true] at p2
  have p3 : chk3 b f c = true := allLe_sound (P := chk3 b f) p2 hc
  simp only [chk3, hbfc, beq_self_eq_true, ite_true] at p3
  have p4 : chk4 b f c h = true := allLe_sound (P := chk4 b f c) p3 hh
  simp only [chk4, hbfch, beq_self_eq_true, ite_true] at p4
  have p5 : chk5 b f c h a = true := allLe_sound (P := chk5 b f c h) p4 ha
  simp only [chk5, habc, beq_self_eq_true, ite_true] at p5
  have p6 : chk6 b f c h a d = true := allLe_sound (P := chk6 b f c h a) p5 hd
  simp only [chk6, habcd, beq_self_eq_true, ite_true] at p6
  have p7 : chk7 b f c h a d g = true := allLe_sound (P := chk7 b f c h a d) p6 hg
  simp only [chk7, hdg, h14, beq_self_eq_true, Bool.and_self, ite_true] at p7
  have p8 : chk8 b f c h a d g i = true := allLe_sound (P := chk8 b f c h a d g) p7 hi
  simp only [chk8, hfhi, hghi, beq_self_eq_true, Bool.and_self, ite_true] at p8
  have p9 : check9 b f c h a d g i e = true := allLe_sound (P := check9 b f c h a d g i) p8 he
  simp only [check9, hbef, hei, hdegi, h6, beq_self_eq_true, Bool.and_self, ite_true] at p9
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at p9
  rcases p9 with h0 | ⟨⟨⟨⟨⟨⟨⟨⟨hb1, hf1⟩, hc1⟩, hh1⟩, ha1⟩, hd1⟩, hg1⟩, hi1⟩, he1⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hb1, hf1, hc1, hh1, ha1, hd1, hg1, hi1, he1⟩

lemma sum24 (x : V → ℕ) :
    (∑ v, x v) =
      x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 +
      x 12 + x 13 + x 14 + x 15 + x 16 + x 17 + x 18 + x 19 + x 20 + x 21 + x 22 + x 23 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

def Law (x : V → ℕ) : Prop := ∀ u, (fan u).length * x u = weighted x (fan u)

def sinkTotal (x : V → ℕ) : ℕ :=
  x 4 + x 16 + x 5 + x 21 + x 2 + x 7 + x 19 + x 22 + x 11

-- Three times the identity with denominator eight.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma weight_identity (x : V → ℕ) (law : Law x) :
    24 * (∑ v, x v) = 60 * sinkTotal x + 15 * x 4 + 18 * x 5 + 3 * x 16 := by
  have e0 : 2 * x 0 = x 2 + x 4 := law 0
  have e1 : 2 * x 1 = x 0 + x 5 := law 1
  have e3 : 3 * x 3 = x 1 + (x 2 + x 7) := law 3
  have e6 : 3 * x 6 = x 2 + (x 11 + x 13) := law 6
  have e8 : 2 * x 8 = x 4 + x 16 := law 8
  have e9 : 3 * x 9 = x 4 + (x 11 + x 16) := law 9
  have e10 : 2 * x 10 = x 5 + x 8 := law 10
  have e12 : 2 * x 12 = x 5 + x 17 := law 12
  have e13 : 2 * x 13 = x 15 + x 18 := law 13
  have e14 : 3 * x 14 = x 7 + (x 12 + x 19) := law 14
  have e15 : 2 * x 15 = x 7 + x 19 := law 15
  have e17 : 2 * x 17 = x 10 + x 21 := law 17
  have e18 : 2 * x 18 = x 11 + x 22 := law 18
  have e20 : 3 * x 20 = x 16 + (x 21 + x 22) := law 20
  have e23 : 3 * x 23 = x 19 + (x 21 + x 22) := law 23
  rw [sum24, sinkTotal]
  linear_combination 20*e0 + 16*e1 + 8*e3 + 8*e6 + 23*e8 + 8*e9 + 22*e10 +
    16*e12 + 16*e13 + 8*e14 + 20*e15 + 20*e17 + 20*e18 + 8*e20 + 8*e23

lemma mod_of_multiple {m x y : ℕ} (h : m * x = y) : y % m = 0 := by
  rw [← h, Nat.mul_mod_right]

lemma sink_limits (x : V → ℕ) (law : Law x)
    (hpos : 1 ≤ ∑ v, x v) (hmax : (∑ v, x v) ≤ 24) :
    sinkTotal x ≠ 0 ∧ sinkTotal x ≤ 9 := by
  have hw := weight_identity x law
  unfold sinkTotal at hw ⊢
  omega

set_option maxHeartbeats 3000000 in
lemma solve_sinks (x : V → ℕ) (law : Law x) (lim : sinkTotal x ≤ 9) :
    SinkResult (x 4) (x 16) (x 5) (x 21) (x 2) (x 7) (x 19) (x 22) (x 11) := by
  have e0 : 2 * x 0 = x 2 + x 4 := law 0
  have e1 : 2 * x 1 = x 0 + x 5 := law 1
  have e3 : 3 * x 3 = x 1 + (x 2 + x 7) := law 3
  have e6 : 3 * x 6 = x 2 + (x 11 + x 13) := law 6
  have e8 : 2 * x 8 = x 4 + x 16 := law 8
  have e9 : 3 * x 9 = x 4 + (x 11 + x 16) := law 9
  have e10 : 2 * x 10 = x 5 + x 8 := law 10
  have e12 : 2 * x 12 = x 5 + x 17 := law 12
  have e13 : 2 * x 13 = x 15 + x 18 := law 13
  have e14 : 3 * x 14 = x 7 + (x 12 + x 19) := law 14
  have e15 : 2 * x 15 = x 7 + x 19 := law 15
  have e17 : 2 * x 17 = x 10 + x 21 := law 17
  have e18 : 2 * x 18 = x 11 + x 22 := law 18
  have e20 : 3 * x 20 = x 16 + (x 21 + x 22) := law 20
  have e23 : 3 * x 23 = x 19 + (x 21 + x 22) := law 23
  have r10 : 4 * x 10 = x 4 + x 16 + 2*x 5 := by linear_combination 2*e10 + e8
  have r12 : 16 * x 12 = x 4 + x 16 + 10*x 5 + 4*x 21 := by
    linear_combination 8*e12 + 4*e17 + r10
  have r1 : 4 * x 1 = x 2 + x 4 + 2*x 5 := by linear_combination 2*e1 + e0
  have r3 : 12 * x 3 = 5*x 2 + x 4 + 2*x 5 + 4*x 7 := by
    linear_combination 4*e3 + r1
  have r14 : 48 * x 14 = x 4 + x 16 + 10*x 5 + 4*x 21 + 16*x 7 + 16*x 19 := by
    linear_combination 16*e14 + r12
  have r13 : 4 * x 13 = x 7 + x 11 + x 19 + x 22 := by
    linear_combination 2*e13 + e15 + e18
  have r6 : 12 * x 6 = 4*x 2 + 5*x 11 + x 7 + x 19 + x 22 := by
    linear_combination 4*e6 + r13
  refine sink_search (x 4) ?_ (x 16) ?_ (mod_of_multiple e8)
    (x 5) ?_ (mod_of_multiple r10) (x 21) ?_ (mod_of_multiple r12)
    (x 2) ?_ (mod_of_multiple r1) (x 7) ?_ (mod_of_multiple r3)
    (x 19) ?_ (mod_of_multiple e15) (mod_of_multiple r14)
    (x 22) ?_ (mod_of_multiple e20) (mod_of_multiple e23)
    (x 11) ?_ (mod_of_multiple e9) (mod_of_multiple e18) (mod_of_multiple r13)
    (mod_of_multiple r6)
  all_goals
    clear * - lim
    unfold sinkTotal at lim
    omega

lemma mean2 {t u v : ℕ} (h : 2 * t = u + v) (hu : u = 1) (hv : v = 1) : t = 1 := by
  omega

lemma mean3 {t u v w : ℕ} (h : 3 * t = u + (v + w))
    (hu : u = 1) (hv : v = 1) (hw : w = 1) : t = 1 := by
  omega

set_option maxHeartbeats 1500000 in
lemma ones (x : V → ℕ) (law : Law x) (hpos : 1 ≤ ∑ v, x v) (hmax : (∑ v, x v) ≤ 24) :
    ∀ v, x v = 1 := by
  obtain ⟨hn, hl⟩ := sink_limits x law hpos hmax
  have hs := solve_sinks x law hl
  unfold SinkResult at hs
  obtain ⟨v4, v16, v5, v21, v2, v7, v19, v22, v11⟩ := hs.resolve_left hn
  have v0 : x 0 = 1 := mean2 (law 0) v2 v4
  have v1 : x 1 = 1 := mean2 (law 1) v0 v5
  have v3 : x 3 = 1 := mean3 (law 3) v1 v2 v7
  have v8 : x 8 = 1 := mean2 (law 8) v4 v16
  have v9 : x 9 = 1 := mean3 (law 9) v4 v11 v16
  have v10 : x 10 = 1 := mean2 (law 10) v5 v8
  have v15 : x 15 = 1 := mean2 (law 15) v7 v19
  have v17 : x 17 = 1 := mean2 (law 17) v10 v21
  have v18 : x 18 = 1 := mean2 (law 18) v11 v22
  have v20 : x 20 = 1 := mean3 (law 20) v16 v21 v22
  have v23 : x 23 = 1 := mean3 (law 23) v19 v21 v22
  have v12 : x 12 = 1 := mean2 (law 12) v5 v17
  have v13 : x 13 = 1 := mean2 (law 13) v15 v18
  have v14 : x 14 = 1 := mean3 (law 14) v7 v12 v19
  have v6 : x 6 = 1 := mean3 (law 6) v2 v11 v13
  intro v
  fin_cases v <;> assumption

-- In a small realisation each tile index is used exactly once.
lemma small_realisation {n : ℕ} (H : Multigraph n) (h : Realises design H)
    (hn : 1 ≤ n) (hle : n ≤ 24) :
    n = 24 ∧ ∃ (m : ℕ) (E : Edges n m) (p : Fin n → V),
      (∀ z, tileAt E z = tileAt witness (p z)) ∧
      (∀ q, H q = graphOf E q) ∧ Function.Surjective p := by
  obtain ⟨m, E, hg, ht⟩ := h
  have hi : ∀ z, ∃ v, tileAt E z = tileAt witness v := by
    intro z
    obtain ⟨v, _, he⟩ := Finset.mem_image.mp (ht z)
    exact ⟨v, he.symm⟩
  choose p hp using hi
  have hall := ones (freq p) (equations E p hp)
    (by rw [total_freq]; exact hn) (by rw [total_freq]; exact hle)
  constructor
  · rw [← total_freq p]
    simp only [hall, ← Fintype.card_eq_sum_ones, Fintype.card_fin]
  · refine ⟨m, E, p, hp, hg, ?_⟩
    intro v
    have hpos : 0 < freq p v := by rw [hall]; exact Nat.zero_lt_one
    unfold freq at hpos
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    exact ⟨z, (Finset.mem_filter.mp hz).2⟩

-- Recover the undirected edge counts from the hatted ends. In the
-- diagonal case the same loop is counted only once.
lemma recover_edges {m : ℕ} (E : Edges 24 m) (p : V → V) (hi : Function.Injective p)
    (hc : ∀ i, (E i).2.2 = (p (E i).1).val) (u v : V) :
    graphOf E s(u, v) = Multiset.count ((p u).val, false) (tileAt E v) +
      (if u = v then 0 else Multiset.count ((p v).val, false) (tileAt E u)) := by
  have key (z : V) (i : Fin m) : (p z).val = (E i).2.2 ↔ (E i).1 = z := by
    rw [hc, Fin.val_inj, hi.eq_iff, eq_comm]
  simp only [graphOf, count_in, Finset.card_filter]
  by_cases h : u = v
  · subst v
    rw [if_pos rfl, add_zero]
    simp only [Sym2.eq_iff, key, or_self]
  · rw [if_neg h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [Sym2.eq_iff, key]
    by_cases he : (E i).1 = u
    · simp [he, h]
    · simp [he]

lemma rigid (H : Multigraph 24) (h : Realises design H) : Iso H truncOct := by
  obtain ⟨_, m, E, p, ht, hg, hs⟩ := small_realisation H h (by decide) le_rfl
  have hb : Function.Bijective p := Finite.surjective_iff_bijective.mp hs
  have hc (i : Fin m) : (E i).2.2 = (p (E i).1).val := by
    have htai : ((E i).2.2, true) ∈ tileAt E (E i).1 :=
      (mem_out E _ _).mpr ⟨i, rfl, rfl⟩
    rw [ht] at htai
    obtain ⟨j, hj, hz⟩ := (mem_out witness _ _).mp htai
    exact hj.trans (congrArg Fin.val hz)
  refine ⟨Equiv.ofBijective p hb, ?_⟩
  intro u v
  change H s(u, v) = truncOct s(p u, p v)
  rw [hg, ← witness_graph, recover_edges E p hb.1 hc,
    recover_edges witness (fun z => z) (fun _ _ hxy => hxy) (fun _ => rfl)]
  simp only [ht, hb.1.eq_iff]

theorem witness_safe : BuildsSafely design truncOct := by
  refine ⟨witness_realises, ?_, rigid⟩
  intro n hn hlt H hr
  exact (Nat.ne_of_lt hlt) (small_realisation H hr hn (Nat.le_of_lt hlt)).1

end TruncOctProof

theorem OMA.solution : type_of% @OMA.S_dna_tiles_truncated_octahedron_biminimal_pot.main := by
  rintro ⟨P, hs, hc, hmin⟩
  have hl := TruncOctProof.lower_bound hs hc
  have hu := hmin TruncOctProof.design TruncOctProof.witness_safe
  rw [TruncOctProof.witness_size] at hu
  omega
