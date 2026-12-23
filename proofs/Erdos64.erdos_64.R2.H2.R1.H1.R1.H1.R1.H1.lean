import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1

/-!
# An eight-cycle under the mixed degree condition through order sixteen

The density equality forces the order to be a multiple of three and gives a
degree-four vertex. Thus we only need to search through order fifteen. First
grow a triangle, ruling out all completions avoiding squares and octagons.
Then grow a four-star and also forbid triangles. Each extension retains the
known neighbors and selects just enough more to witness minimum degree three.
The certificates below have 93 and 10 states respectively. A transition
either exhibits a forbidden cycle or points to a smaller-index state via an
explicit embedding. Lean checks both alternatives and coverage of the choices.

The graph-growth and quotient checker is adapted from @tharunekam's triangle proof
(Left to Solve receipt 45971) at
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos64.erdos_64.R2.H2.R1.H2.R1.H1.lean
(blob 83dfec4461cba4cf0695d64d175070532eafb3f4), extended here with a
triangle-free mode, bounded-cardinality search and fresh certificates for the two searches. Its named
vertices and recorded edges adapt W141's four-regular checker, math-work
commit 0e5c0461829a7165e4342af83c4b0047935cb988. The bounded candidate
filter and sorted range enumeration follow W141 commit
ddf824c13713674aa25306ff29b6432bf402708e. The cycle-from-list lemma is
credited to @ubuwaits' Erdős 64 reduction R4, PR 28718, blob
b95f27cb00fe32aad7e3e1dc6079854615a4ed93. Daniel Garcia checked a broader
small-order bound by DRAT (Zenodo 10.5281/zenodo.22180583).

-- Credit: @sturdy4days
-/

namespace MixedOctagon
open SimpleGraph Finset Function Fin.NatCast

theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

theorem name_new_neighbors {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (xs : List W) (hx : xs.Nodup) (c : W) :
    ∃ ys : List W,
      (xs ++ ys).Nodup ∧
      (∀ w, w ∈ ys ↔ G.Adj c w ∧ w ∉ xs) ∧
      (xs.filter (fun w => decide (G.Adj c w))).length + ys.length = G.degree c ∧
      (xs ++ ys).length ≤ Fintype.card W := by
  classical
  let fresh := G.neighborFinset c \ xs.toFinset
  let ys := fresh.toList
  let old := xs.filter (fun w => decide (G.Adj c w))
  have hy (w : W) : w ∈ ys ↔ G.Adj c w ∧ w ∉ xs := by
    simp [ys, fresh, SimpleGraph.mem_neighborFinset]
  have disj (a : W) (ha : a ∈ xs) (b : W) (hb : b ∈ ys) : a ≠ b := by
    rintro rfl
    exact ((hy a).mp hb).2 ha
  have hxy : (xs ++ ys).Nodup := List.nodup_append.mpr ⟨hx, fresh.nodup_toList, disj⟩
  have ho (w : W) : w ∈ old ↔ w ∈ xs ∧ G.Adj c w := by simp [old]
  have hold : old.Nodup := List.Pairwise.filter _ hx
  have hboth : (old ++ ys).Nodup := by
    refine List.nodup_append.mpr ⟨hold, fresh.nodup_toList, ?_⟩
    exact fun a ha => disj a ((ho a).mp ha).1
  have heq : (old ++ ys).toFinset = G.neighborFinset c := by
    ext w
    simp only [List.mem_toFinset, List.mem_append, ho, hy, SimpleGraph.mem_neighborFinset]
    tauto
  have hcount := congrArg Finset.card heq
  rw [List.toFinset_card_of_nodup hboth, List.length_append,
    SimpleGraph.card_neighborFinset_eq_degree] at hcount
  have hbound := Finset.card_le_univ (xs ++ ys).toFinset
  rw [List.toFinset_card_of_nodup hxy] at hbound
  exact ⟨ys, hxy, hy, hcount, hbound⟩

def named {V : Type*} (xs : List V) (fallback : V) (i : ℕ) : V :=
  (xs[i]?).getD fallback

theorem named_of_lt {V : Type*} (xs : List V) (fallback : V) {i : ℕ} (hi : i < xs.length) :
    named xs fallback i = xs[i] := by
  have h : xs[i]? = some xs[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  exact congrArg (fun x : Option V => x.getD fallback) h

theorem named_injective_on_indices {V : Type*} {xs : List V} (hx : xs.Nodup)
    (fallback : V) {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length)
    (h : named xs fallback i = named xs fallback j) : i = j := by
  have eq : xs.get ⟨i, hi⟩ = xs.get ⟨j, hj⟩ := by
    simpa only [named_of_lt xs fallback hi, named_of_lt xs fallback hj, List.get_eq_getElem] using h
  exact congrArg Fin.val (hx.injective_get eq)

def oldNeighborIds {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (fallback c : W) : Finset ℕ :=
  (Finset.range xs.length).filter (fun i => G.Adj c (named xs fallback i))

theorem oldNeighborIds_spec {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (fallback c : W) (i : ℕ) :
    i ∈ oldNeighborIds G xs fallback c ↔ i < xs.length ∧ G.Adj c (named xs fallback i) := by
  simp [oldNeighborIds]

theorem named_mem {W : Type*} (xs : List W) (fallback : W) {i : ℕ}
    (hi : i < xs.length) : named xs fallback i ∈ xs := by
  rw [named_of_lt xs fallback hi]
  exact List.getElem_mem hi

theorem exists_named {W : Type*} (xs : List W) (fallback : W) {w : W}
    (hw : w ∈ xs) : ∃ i < xs.length, named xs fallback i = w := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hw
  exact ⟨i, hi, (named_of_lt xs fallback hi).trans heq⟩

theorem oldNeighborIds_count {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (hx : xs.Nodup) (fallback c : W) :
    (oldNeighborIds G xs fallback c).card =
      (xs.filter (fun w => decide (G.Adj c w))).length := by
  classical
  let f := named xs fallback
  let ids := oldNeighborIds G xs fallback c
  let old := xs.filter (fun w => decide (G.Adj c w))
  have inj : Set.InjOn f (ids : Set ℕ) := by
    intro i hi j hj h
    exact named_injective_on_indices hx fallback
      ((oldNeighborIds_spec G xs fallback c i).mp hi).1
      ((oldNeighborIds_spec G xs fallback c j).mp hj).1 h
  have image : ids.image f = old.toFinset := by
    ext w
    constructor
    · intro hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨bound, adj⟩ := (oldNeighborIds_spec G xs fallback c i).mp hi
      simpa [old, f, adj] using named_mem xs fallback bound
    · intro hw
      have h : w ∈ xs ∧ G.Adj c w := by simpa [old] using hw
      obtain ⟨i, bound, hi⟩ := exists_named xs fallback h.1
      exact Finset.mem_image.mpr ⟨i, (oldNeighborIds_spec G xs fallback c i).mpr
        ⟨bound, hi.symm ▸ h.2⟩, hi⟩
  have hcard := congrArg Finset.card image
  rw [Finset.card_image_iff.mpr inj, List.toFinset_card_of_nodup (List.Pairwise.filter _ hx)] at hcard
  exact hcard

abbrev Edges := List (ℕ × ℕ)

/-- Every recorded ordered pair names an actual edge between vertices already discovered. -/
structure Realizes {W : Type*} (G : SimpleGraph W) (xs : List W) (fb : W)
    (k : ℕ) (E : Edges) : Prop where
  length_eq : xs.length = k
  nodup : xs.Nodup
  edge : ∀ e ∈ E, e.1 < k ∧ e.2 < k ∧ G.Adj (named xs fb e.1) (named xs fb e.2)

/-- Add the pivot's old neighbors in increasing order, then its freshly named neighbors. -/
def growEdges (E : Edges) (i k : ℕ) (B : Finset ℕ) : Edges :=
  E ++ ((List.range k).filter (fun j => decide (j ∈ B))).map (fun j => (i, j)) ++
    (List.range (3 - B.card)).map (fun j => (i, k + j))

theorem named_append_old {W : Type*} {xs : List W} (ys : List W) (fb : W) {j : ℕ}
    (hj : j < xs.length) : named (xs ++ ys) fb j = named xs fb j := by
  simp only [named, List.getElem?_append_left hj]

theorem named_append_new {W : Type*} (xs ys : List W) (fb : W) (j : ℕ) :
    named (xs ++ ys) fb (xs.length + j) = named ys fb j := by
  have bound : xs.length ≤ xs.length + j := by omega
  have index : xs.length + j - xs.length = j := by omega
  simp only [named, List.getElem?_append_right bound, index]

def linked (E : Edges) (i j : ℕ) : Bool :=
  E.contains (i,j) || E.contains (j,i)

def neighbors (k : ℕ) (E : Edges) (i : ℕ) : Finset ℕ :=
  (range k).filter fun j => linked E i j

theorem linked_sound {W : Type*} {G : SimpleGraph W} {xs : List W} {fb : W}
    {k : ℕ} {E : Edges} (h : Realizes G xs fb k E) {i j : ℕ} (edge : linked E i j) :
    G.Adj (named xs fb i) (named xs fb j) := by
  have alternatives : (i,j) ∈ E ∨ (j,i) ∈ E := by simpa [linked] using edge
  rcases alternatives with f | b
  · exact (h.edge _ f).2.2
  · exact (h.edge _ b).2.2.symm

theorem neighbors_sub {W : Type*} {G : SimpleGraph W} [DecidableRel G.Adj]
    {xs : List W} {fb : W} {k : ℕ} {E : Edges} (h : Realizes G xs fb k E) (i : ℕ) :
    neighbors k E i ⊆ oldNeighborIds G xs fb (named xs fb i) := by
  intro j hj
  obtain ⟨hj, edge⟩ := mem_filter.mp hj
  exact (oldNeighborIds_spec _ _ _ _ _).mpr ⟨h.length_eq.symm ▸ mem_range.mp hj, linked_sound h edge⟩

/-- Bounding every codegree by one rules out a copy of the four-cycle. -/
theorem noFour {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (codeg : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) :
    ¬ cycleGraph 4 ⊑ G := by
  rintro ⟨f⟩
  let g := f.toHom
  have h02 : g 0 ≠ g 2 := fun eq => (by decide : (0 : Fin 4) ≠ 2) (f.injective eq)
  have h13 : g 1 ≠ g 3 := fun eq => (by decide : (1 : Fin 4) ≠ 3) (f.injective eq)
  have mem (i : Fin 4) (a : (cycleGraph 4).Adj 0 i) (b : (cycleGraph 4).Adj 2 i) :
      g i ∈ G.neighborFinset (g 0) ∩ G.neighborFinset (g 2) := by
    exact Finset.mem_inter.mpr ⟨by simpa only [SimpleGraph.mem_neighborFinset] using g.map_adj a,
      by simpa only [SimpleGraph.mem_neighborFinset] using g.map_adj b⟩
  exact h13 (Finset.card_le_one.mp (codeg _ _ h02) _ (mem 1 (by decide) (by decide))
    _ (mem 3 (by decide) (by decide)))

/-- Choose exactly three neighbors of the pivot, retaining all known neighbors.
If fewer than three named vertices are adjacent to it, take the missing number
from the list of as yet unnamed neighbors. -/
theorem selectThree {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (hx : xs.Nodup) (fb c : W) (known : Finset ℕ)
    (known_actual : known ⊆ oldNeighborIds G xs fb c) (small : known.card ≤ 3)
    (enough : 3 ≤ G.degree c) :
    ∃ (B : Finset ℕ) (ys : List W),
      known ⊆ B ∧ B ⊆ oldNeighborIds G xs fb c ∧ B.card ≤ 3 ∧
      ys.length = 3 - B.card ∧ (xs ++ ys).Nodup ∧
      (∀ w ∈ ys, G.Adj c w) ∧ (xs ++ ys).length ≤ Fintype.card W := by
  classical
  let A := oldNeighborIds G xs fb c
  obtain ⟨fresh, allDistinct, adj, count, bound⟩ := name_new_neighbors G xs hx c
  have total : A.card + fresh.length = G.degree c := by
    simpa only [A, oldNeighborIds_count G xs hx fb c] using count
  by_cases many : 3 ≤ A.card
  · obtain ⟨B, contain, subset, size⟩ := Finset.exists_subsuperset_card_eq known_actual small many
    refine ⟨B, [], contain, subset, size.le, by simp [size], by simpa using hx, by simp, ?_⟩
    simpa using (show xs.length ≤ Fintype.card W by rw [List.length_append] at bound; omega)
  · have need : 3 - A.card ≤ fresh.length := by omega
    have short : (fresh.take (3 - A.card)).Sublist fresh := List.take_sublist _ _
    have incl := short.append_left xs
    refine ⟨A, fresh.take (3 - A.card), known_actual, fun _ h => h, by omega,
      List.length_take_of_le need, List.Nodup.sublist incl allDistinct, ?_, incl.length_le.trans bound⟩
    exact fun w hw => ((adj w).mp (short.subset hw)).1

/-- The triangle supplies three distinct initial names in cyclic order. -/
theorem triangleSeed {W : Type*} {G : SimpleGraph W} {a b c : W}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    Realizes G [a,b,c] a 3 [(0,1), (0,2), (1,2)] := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [hab.ne, hbc.ne, hca.ne.symm]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨by decide, by decide, hab⟩
    · exact ⟨by decide, by decide, hca.symm⟩
    · exact ⟨by decide, by decide, hbc⟩


theorem realize_growth {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (minimum : ∀ v, 3 ≤ G.degree v) (limit : Fintype.card W ≤ 15)
    {xs : List W} {fb : W} {k i : ℕ} {E : Edges}
    (state : Realizes G xs fb k E) (hi : i < k) (few : (neighbors k E i).card ≤ 3) :
    ∃ (B : Finset ℕ) (ys : List W),
      neighbors k E i ⊆ B ∧ B ⊆ oldNeighborIds G xs fb (named xs fb i) ∧ B.card ≤ 3 ∧
      Realizes G (xs ++ ys) fb (k + (3 - B.card)) (growEdges E i k B) ∧
      k + (3 - B.card) ≤ 15 := by
  obtain ⟨B, ys, retain, actual, atMost, count, hxy, fresh, bound⟩ :=
    selectThree G xs state.nodup fb (named xs fb i) (neighbors k E i)
      (neighbors_sub state i) few (minimum _)
  have limit' := bound.trans limit
  have size : (xs ++ ys).length = k + (3 - B.card) := by
    rw [List.length_append, state.length_eq, count]
  have old (j : ℕ) (hj : j < k) : named (xs ++ ys) fb j = named xs fb j :=
    named_append_old ys fb (state.length_eq.symm ▸ hj)
  refine ⟨B, ys, retain, actual, atMost, ⟨size, hxy, ?_⟩, size ▸ limit'⟩
  intro e he
  simp only [growEdges, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨first, second, hedge⟩ := state.edge e he
    exact ⟨by omega, by omega, by rwa [old e.1 first, old e.2 second]⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have hjB : j ∈ B := of_decide_eq_true (List.mem_filter.mp hj).2
    obtain ⟨jl, hadj⟩ := (oldNeighborIds_spec G xs fb (named xs fb i) j).mp (actual hjB)
    have jk : j < k := state.length_eq ▸ jl
    exact ⟨by change i < k + (3 - B.card); omega,
      by change j < k + (3 - B.card); omega,
      by
        change G.Adj (named (xs ++ ys) fb i) (named (xs ++ ys) fb j)
        rwa [old i hi, old j jk]⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have jbound := List.mem_range.mp hj
    have jlen : j < ys.length := by omega
    have hadj := fresh _ (named_mem ys fb jlen)
    refine ⟨by change i < k + (3 - B.card); omega,
      by change k + j < k + (3 - B.card); omega, ?_⟩
    change G.Adj (named (xs ++ ys) fb i) (named (xs ++ ys) fb (k + j))
    rw [old i hi, ← state.length_eq, named_append_new]
    exact hadj


theorem no_closing_edge {V : Type*} (G : SimpleGraph V)
    {tri : Bool} (h4 : ¬ cycleGraph 4 ⊑ G) (h8 : ¬ cycleGraph 8 ⊑ G)
    (h3 : tri = true → ¬cycleGraph 3 ⊑ G)
    {xs : List V} (hx : xs.Nodup) (fallback : V)
    (p : List ℕ) (hne : p ≠ []) (hlen : p.length = 4 ∨ p.length = 8 ∨ (tri = true ∧ p.length = 3))
    (hd : p.Nodup) (bound : ∀ i ∈ p, i < xs.length)
    (chain : p.IsChain (fun i j => G.Adj (named xs fallback i) (named xs fallback j))) :
    ¬ G.Adj (named xs fallback (p.head hne)) (named xs fallback (p.getLast hne)) := by
  intro closing
  let f := named xs fallback
  have mapped : (p.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ hd
    intro i j hi hj hij heq
    exact hij (named_injective_on_indices hx fallback (bound i hi) (bound j hj) heq)
  have ring := cycle_of_ring G (p.map f)
    (by rw [List.length_map]; omega) mapped ((List.isChain_map f).mpr chain)
    (fun h => by simpa only [List.getLast_map, List.head_map] using closing.symm)
  rw [List.length_map] at ring
  rcases hlen with h | h | ⟨ht, h⟩
  · rw [h] at ring
    exact h4 ring
  · rw [h] at ring
    exact h8 ring
  · rw [h] at ring
    exact h3 ht ring


def witnessed (tri : Bool) (k : ℕ) (E : Edges) (i j : ℕ) (word : List ℕ) : Bool :=
  decide (word.length = 4 ∨ word.length = 8 ∨ (tri = true ∧ word.length = 3)) && decide word.Nodup &&
  word.all (fun t => decide (t < k)) && decide (word.IsChain (fun a b => linked E a b = true)) &&
  decide (word.head? = some i) && decide (word.getLast? = some j)

theorem witnessed_sound {W : Type*} {G : SimpleGraph W} {xs : List W} {fb : W}
    {k : ℕ} {E : Edges} (h : Realizes G xs fb k E)
    {tri : Bool} (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h3 : tri = true → ¬cycleGraph 3 ⊑ G) {i j : ℕ} {word : List ℕ}
    (hw : witnessed tri k E i j word) : ¬ G.Adj (named xs fb i) (named xs fb j) := by
  simp only [witnessed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨len, nodup⟩, bound⟩, chain⟩, start⟩, finish⟩ := hw
  have nonempty : word ≠ [] := by intro eq; simp [eq] at len
  have hstart : word.head nonempty = i := by
    simpa [List.head?_eq_some_head nonempty] using start
  have hend : word.getLast nonempty = j := by
    simpa [List.getLast?_eq_some_getLast nonempty] using finish
  have excluded := no_closing_edge G h4 h8 h3 h.nodup fb word nonempty len nodup
    (fun a ha => h.length_eq.symm ▸ bound a ha) (chain.imp (fun _ _ he => linked_sound h he))
  simpa [hstart, hend] using excluded

abbrev Blockers := List (ℕ × List ℕ)

def blockedIds (blocks : Blockers) : Finset ℕ := (blocks.map Prod.fst).toFinset

def allowed (k i : ℕ) (blocks : Blockers) : Finset ℕ :=
  (range k).filter fun j => j ≠ i ∧ j ∉ blockedIds blocks

/-- Only enumerate additions whose cardinality fits the remaining slots.
No duplicate removal or enumeration of the rest of the powerset is needed. -/
def allChoices (k : ℕ) (E : Edges) (i : ℕ) (blocks : Blockers)
    (accept : Finset ℕ → Bool) : Bool :=
  let K := neighbors k E i
  let extras := allowed k i blocks \ K
  (List.range (4 - K.card)).all fun j =>
    if k + (3 - (K.card + j)) ≤ 15 then
      decide (∀ T ∈ extras.powersetCard j, accept (K ∪ T) = true)
    else true

theorem oldChoices_complete {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    {tri : Bool} (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h3 : tri = true → ¬cycleGraph 3 ⊑ G)
    {xs : List W} {fb : W} {k i : ℕ} {E : Edges} (h : Realizes G xs fb k E) (blocks : Blockers)
    (verified : ∀ b ∈ blocks, witnessed tri k E i b.1 b.2)
    (B : Finset ℕ) (retain : neighbors k E i ⊆ B)
    (actual : B ⊆ oldNeighborIds G xs fb (named xs fb i)) (atMost : B.card ≤ 3)
    (capacity : k + (3-B.card) ≤ 15)
    (accept : Finset ℕ → Bool)
    (ok : allChoices k E i blocks accept = true) : accept B = true := by
  classical
  let K := neighbors k E i
  have hallow : B ⊆ allowed k i blocks := by
    intro j hj
    obtain ⟨jbound, adj⟩ := (oldNeighborIds_spec _ _ _ _ _).mp (actual hj)
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (h.length_eq ▸ jbound), ?_, ?_⟩
    · rintro rfl
      exact (G.loopless.irrefl _) adj
    · intro hb
      have hmem : j ∈ blocks.map Prod.fst := by simpa [blockedIds] using hb
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hmem
      exact witnessed_sound h h4 h8 h3 (verified b hb) (he.symm ▸ adj)
  have hKB : K ⊆ B := retain
  have hs : B \ K ⊆ allowed k i blocks \ K := sdiff_subset_sdiff hallow (Subset.rfl)
  have decomp : K ∪ (B \ K) = B := by ext a; simp only [mem_union, mem_sdiff]; grind
  change (List.range (4 - K.card)).all (fun j =>
    if k + (3 - (K.card + j)) ≤ 15 then
      decide (∀ T ∈ (allowed k i blocks \ K).powersetCard j, accept (K ∪ T) = true)
    else true) = true at ok
  have sum := card_sdiff_add_card_eq_card hKB
  have fit : k + (3 - (K.card + (B \ K).card)) ≤ 15 := by omega
  have selected := List.all_eq_true.mp ok (B \ K).card (List.mem_range.mpr (by omega))
  rw [if_pos fit] at selected
  have result := of_decide_eq_true selected (B \ K) (mem_powersetCard.mpr ⟨hs, rfl⟩)
  rwa [decomp] at result

def wordLen (w : ℕ) : ℕ := if 2 ^ 41 ≤ w then 3 else if 2 ^ 40 ≤ w then 8 else 4

def wordAt (w idx : ℕ) : ℕ := w / (32 ^ idx) % 32

def decodePath (w : ℕ) : List ℕ := (List.range (wordLen w)).map (wordAt w)

def firstId (w : ℕ) : ℕ := wordAt w 0

def lastId (w : ℕ) : ℕ := wordAt w (wordLen w - 1)

def cycleWitness (tri : Bool) (k : ℕ) (E : Edges) (w : ℕ) : Bool :=
  witnessed tri k E (firstId w) (lastId w) (decodePath w) && linked E (firstId w) (lastId w)

def stateKey (B : Finset ℕ) : ℕ := ∑ i ∈ B, 2 ^ i

end MixedOctagon

namespace MixedOctagon

open SimpleGraph

/-- A certificate can reuse an already refuted state after naming its vertices
by a duplicate-free list of indices in the current state. Only recorded edges
need to be preserved. -/
theorem realizes_relabel {V : Type*} {G : SimpleGraph V} {xs : List V} {fb : V}
    {k : ℕ} {E : Edges} (r : Realizes G xs fb k E) (names : List ℕ)
    (distinct : names.Nodup) (bound : ∀ j ∈ names, j < k)
    (target : Edges)
    (edges : ∀ e ∈ target,
      e.1 < names.length ∧ e.2 < names.length ∧
      ((named names 0 e.1, named names 0 e.2) ∈ E ∨
       (named names 0 e.2, named names 0 e.1) ∈ E)) :
    Realizes G (names.map (named xs fb)) fb names.length target := by
  let f := named xs fb
  have at_index (j : ℕ) (hj : j < names.length) :
      named (names.map f) fb j = f (named names 0 j) := by
    have hmap : j < (names.map f).length := by simpa using hj
    rw [named_of_lt (names.map f) fb hmap, named_of_lt names 0 hj, List.getElem_map]
  constructor
  · simp
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro i j hi hj hij eq
    exact hij (named_injective_on_indices r.nodup fb
      (r.length_eq.symm ▸ bound i hi) (r.length_eq.symm ▸ bound j hj) eq)
  · intro e he
    obtain ⟨ha, hb, h⟩ := edges e he
    refine ⟨ha, hb, ?_⟩
    change G.Adj (named (names.map f) fb e.1) (named (names.map f) fb e.2)
    rw [at_index e.1 ha, at_index e.2 hb]
    rcases h with h | h
    · exact (r.edge _ h).2.2
    · exact (r.edge _ h).2.2.symm

end MixedOctagon

namespace MixedOctagon

open SimpleGraph Finset

/-- One numerically named representative of a graph-extension state. Each transition
contains a mask of old neighbors, an action code, and a relabeling word. Odd action
codes witness a cycle. Even action codes reference a preceding representative. -/
structure QuotientRow where
  order : ℕ
  edges : Edges
  pivot : ℕ
  denials : List ℕ
  transitions : List (ℕ × ℕ × ℕ)
  deriving Inhabited

def QuotientRow.blocks (r : QuotientRow) : Blockers :=
  r.denials.map fun w => (lastId w, decodePath w)

def relabelNames (n code : ℕ) : List ℕ :=
  if code = 0 then List.range n else (List.range n).map (wordAt code)

@[simp] theorem relabelNames_length (n code : ℕ) : (relabelNames n code).length = n := by
  unfold relabelNames
  split <;> simp

def copyOK (k : ℕ) (E : Edges) (child : QuotientRow) (code : ℕ) : Bool :=
  let names := relabelNames child.order code
  decide names.Nodup && names.all (fun x => decide (x < k)) &&
  child.edges.all (fun e => decide (e.1 < child.order ∧ e.2 < child.order) &&
    linked E (named names 0 e.1) (named names 0 e.2))

theorem copyOK_sound {V : Type*} {G : SimpleGraph V} {xs : List V} {fb : V}
    {k : ℕ} {E : Edges} (r : Realizes G xs fb k E) (child : QuotientRow) (code : ℕ)
    (cert : copyOK k E child code) :
    ∃ ys, Realizes G ys fb child.order child.edges := by
  let names := relabelNames child.order code
  change ((decide names.Nodup && names.all (fun x => decide (x < k))) &&
    child.edges.all (fun e => decide (e.1 < child.order ∧ e.2 < child.order) &&
      linked E (named names 0 e.1) (named names 0 e.2))) = true at cert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at cert
  obtain ⟨⟨distinct, bounds⟩, allEdges⟩ := cert
  have size : names.length = child.order := relabelNames_length _ _
  refine ⟨names.map (named xs fb), ?_⟩
  rw [← size]
  refine realizes_relabel r names distinct bounds child.edges ?_
  intro e he
  obtain ⟨⟨hu, hv⟩, edge⟩ := allEdges e he
  exact ⟨size.symm ▸ hu, size.symm ▸ hv, by simpa [linked] using edge⟩

def actionOK (tri : Bool) (db : ℕ → QuotientRow) (idx : ℕ) (row : QuotientRow) (B : Finset ℕ) : Bool :=
  let action := ((row.transitions.find? (fun a => a.1 == stateKey B)).map Prod.snd).getD (1,0)
  let k := row.order + (3 - B.card)
  let E := growEdges row.edges row.pivot row.order B
  if action.1 % 2 = 1 then cycleWitness tri k E (action.1 / 2)
  else decide (action.1 / 2 < idx) && copyOK k E (db (action.1 / 2)) action.2

def quotientOK (tri : Bool) (db : ℕ → QuotientRow) (idx : ℕ) : Bool :=
  let r := db idx
  decide (r.pivot < r.order ∧ (neighbors r.order r.edges r.pivot).card ≤ 3) &&
    r.blocks.all (fun b => witnessed tri r.order r.edges r.pivot b.1 b.2) &&
    allChoices r.order r.edges r.pivot r.blocks (actionOK tri db idx r)

theorem quotient_sound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : ∀ v, 3 ≤ G.degree v) (limit : Fintype.card V ≤ 15)
    {tri : Bool} (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h3 : tri = true → ¬cycleGraph 3 ⊑ G)
    (db : ℕ → QuotientRow) (total : ℕ) (allGood : ∀ i : Fin total, quotientOK tri db i = true)
    (fb : V) : ∀ idx < total, ∀ xs,
      Realizes G xs fb (db idx).order (db idx).edges → False := by
  intro idx
  refine Nat.strongRecOn idx ?_
  intro idx ih hi xs state
  let r := db idx
  have ok := allGood ⟨idx, hi⟩
  change ((decide (r.pivot < r.order ∧ (neighbors r.order r.edges r.pivot).card ≤ 3) &&
      r.blocks.all (fun b => witnessed tri r.order r.edges r.pivot b.1 b.2)) &&
      allChoices r.order r.edges r.pivot r.blocks (actionOK tri db idx r)) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨hp, few⟩, blockers⟩, choices⟩ := ok
  obtain ⟨B, ys, retain, actual, small, grown, capacity⟩ := realize_growth G minimum limit state hp few
  have checked := oldChoices_complete G h4 h8 h3 state r.blocks blockers B retain actual small
    capacity _ choices
  let action := ((r.transitions.find? (fun a => a.1 == stateKey B)).map Prod.snd).getD (1,0)
  let nextOrder := r.order + (3 - B.card)
  let nextEdges := growEdges r.edges r.pivot r.order B
  change (if action.1 % 2 = 1 then cycleWitness tri nextOrder nextEdges (action.1 / 2)
    else decide (action.1 / 2 < idx) && copyOK nextOrder nextEdges (db (action.1 / 2)) action.2) = true at checked
  by_cases odd : action.1 % 2 = 1
  · rw [if_pos odd] at checked
    simp only [cycleWitness, Bool.and_eq_true] at checked
    exact witnessed_sound grown h4 h8 h3 checked.1 (linked_sound grown checked.2)
  · rw [if_neg odd] at checked
    simp only [Bool.and_eq_true] at checked
    obtain ⟨less, copy⟩ := checked
    have earlier := of_decide_eq_true less
    obtain ⟨zs, sub⟩ := copyOK_sound grown _ _ copy
    exact ih _ earlier (lt_trans earlier hi) zs sub


namespace TriangleSearch

private def row0 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(1,12),(1,14),(2,7),(3,4),(3,5),(4,12),(4,13),(5,14),(6,8),(6,9),(7,10),(7,11),(12,14)], 13,
    [3213,1450693364877,1485053103245,1286746410125,1380867640461,1415227378829,1593468521613,1526896528525,1168279506061,1342225681549,1307161300109,45197,1202659471501],
    []⟩

private def row1 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(1,12),(2,7),(3,4),(3,5),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11),(12,14)], 14,
    [1422,66958,1550583924110,198030,102798,1342210937230,1380865642894,1415225381262,1450692415886,1485052154254],
    [(4114,286813,0),(4144,334109,0),(4130,0,0)]⟩

private def row2 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(3,12),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11),(12,14)], 13,
    [3213,1450693364877,1485053103245,1380867640461,1415227378829,167053,396429,110733,1342210945165,1306811019405,471181],
    [(22,131163,0)]⟩

private def row3 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,12),(4,13),(6,8),(6,9),(6,12),(7,10),(7,11),(12,14)], 13,
    [3213,1450693364877,1485053103245,1593635245197,1380867640461,1415227378829,1518306593933,167053,209037,1342178537613,1202659209357],
    [(22,131163,0)]⟩

private def row4 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11),(12,13),(12,14)], 14,
    [102798,1342210937230,1380865642894,1415225381262,1306811011470,1450692415886,1485052154254,430478,144782,1169308136846,1136022140302],
    [(4129,333853,0)]⟩

private def row5 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(1,12),(2,7),(3,4),(3,5),(4,12),(4,13),(5,6),(5,14),(6,8),(6,9),(6,12),(7,10),(7,11)], 13,
    [3213,1450693364877,1485053103245,1586119052429,1278156475533,1381235690637,1415595429005,1518306593933,1318590614669,1168271117453,1342217292941,45197,1202659209357],
    []⟩

private def row6 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(1,12),(2,7),(3,4),(3,5),(4,12),(4,13),(6,8),(6,9),(6,12),(7,10),(7,11)], 5,
    [32869,1550892171365,65637,1250037923941,1381235753061,1415595491429,397413,1342178725989,1450693759077,1485053497445,1101699354725],
    [(72,10,0)]⟩

private def row7 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(1,12),(2,7),(3,4),(3,5),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11),(12,13),(13,14)], 5,
    [32869,1594653442149,65637,1550886961253,1251312992357,397413,1342178725989,1450693759077,1485053497445,1101705678949,1380878553189,1415238291557],
    []⟩

private def row8 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(1,12),(2,7),(3,4),(3,5),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11),(12,13)], 13,
    [3213,1450693364877,1485053103245,1380867640461,1415227378829,167053,45197,66957,198029,102797,1342210937229],
    [(4112,14,0)]⟩

private def row9 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(1,13),(2,7),(3,4),(3,5),(3,12),(4,12),(4,13),(6,8),(6,9),(6,12),(7,10),(7,11),(13,14)], 5,
    [32869,1550892171365,1318702841957,65637,1250037923941,1516560777317,1101699354725,1342217523301,1594546851941,1450693791845,1485053530213,1380879315045,1415239053413],
    []⟩

private def row10 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(3,12),(4,12),(4,13),(6,8),(6,9),(6,12),(7,10),(7,11)], 13,
    [3213,1450693364877,1485053103245,1380867640461,1415227378829,1518306593933,167053,1168271346829,1342217522317,110733,1306811019405],
    [(18,18,0)]⟩

private def row11 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,12),(4,13),(6,8),(6,9),(6,12),(7,10),(7,11),(7,12)], 5,
    [32869,1250072494181,1318791970917,1550892171365,1176156274789,1451034181733,1485393920101,1353117139045,1381242044517,1415601782885,397413,1101699354725],
    []⟩

private def row12 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11)], 12,
    [3212,1450693364876,1485053103244,1380867640460,1415227378828,167052],
    [(22,131161,0),(26,196697,0),(146,462937,0),(28,196761,0),(84,395417,0),(8216,860377,0),(8272,3101167847833,0),(8336,3101167784409,0),(18,2,0),(20,2,17022066758624970114112),(24,4,0),(80,6,0),(144,6,17022066758624970114112),(8208,8,0),(82,12,0),(8210,16,0),(148,12,493784068581211866176),(8212,16,493784068581211866176),(88,20,0),(152,20,493784068581211866176),(208,22,0)]⟩

private def row13 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(2,7),(3,4),(3,5),(4,12),(5,13),(5,14),(6,8),(6,9),(6,12),(7,10),(7,11),(7,12)], 8,
    [1224,1250072462536,1353052062920,1551661794504,1586021532872,1176154145992,1451032052936,1485391791304,1516224185544,1274665829576,1207295870152,1136022139080],
    []⟩

private def row14 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(2,7),(3,4),(3,5),(4,12),(5,13),(5,14),(6,8),(6,9),(7,10),(7,11)], 12,
    [32908,65676,98444,3212,1450693364876,1485053103244,1380867640460,1415227378828,167052],
    [(8272,3103323589017,0),(16464,3172043065753,0),(8336,3103323591129,0),(16528,3172043067865,0),(24592,928601,0),(208,26,0)]⟩

private def row15 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(2,7),(3,4),(3,5),(4,12),(5,6),(5,13),(6,8),(6,9),(6,12),(7,10),(7,11),(12,14)], 13,
    [3245,1450693364909,1485053103277,1250037861549,1593635245229,1380867640493,1415227378861,1518306593965,1140720667821,1342210968749,1306811042989,1169518890157,1206887946413],
    []⟩

private def row16 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(2,7),(3,4),(3,5),(4,12),(5,6),(5,13),(6,8),(6,9),(7,10),(7,11)], 12,
    [32908,65676,1208161992844,1551759376524,3212,1450693364876,1485053103244,1277788425356,1380867640460,1415227378828,1342217292940],
    [(80,30,0)]⟩

private def row17 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(2,7),(3,4),(3,5),(4,12),(5,6),(5,7),(6,8),(6,9),(7,10),(7,11)], 12,
    [32908,1208196563084,1311275778188,1175921393804,1450799300748,1485159039116,1345600946316,1381007163532,1415366901900,3212,1278894673036],
    [(16,26,17014070544952326228000)]⟩

private def row18 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(2,7),(3,4),(3,5),(4,12),(6,8),(6,9),(7,10),(7,11)], 5,
    [32869,65637,131173,4197,1450693365861,1485053104229,1380867641445,1415227379813,397413],
    [(8,28,0),(72,32,0),(136,32,493784068581211866176),(200,34,0)]⟩

private def row19 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(1,12),(2,7),(3,4),(3,5),(4,5),(4,12),(5,13),(6,8),(6,9),(7,10),(7,11),(12,14)], 14,
    [1422,1551694300558,66958,1275706017166,1242420020622,198030,102798,1342210937230,1380865642894,1415225381262,1450692415886,1485052154254,1136022163854],
    []⟩

private def row20 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,5),(4,12),(5,13),(6,8),(6,9),(7,10),(7,11)], 12,
    [3212,1450693364876,1485053103244,1380867640460,1415227378828,167052,103564,1342210937996,1306811012236,431244],
    [(22,131161,0),(18,38,0),(20,38,17022066758624970114112)]⟩

private def row21 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,5),(4,12),(5,6),(6,8),(6,9),(7,10),(7,11),(8,13),(8,14)], 9,
    [1225,1516294374601,66761,1275706016969,1242420020425,103625,1342210938057,1450692416713,1485052155081,1136022131913,434377,467145],
    []⟩

private def row22 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,5),(4,12),(5,6),(6,8),(6,9),(7,10),(7,11),(8,9),(8,13)], 13,
    [39181,1450692352269,1485052090637,1275705989389,1516224157965,1242419992845,1169308162317,1342180595981,301325,206093,1202659206413,1102872519949],
    []⟩

private def row23 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,5),(4,12),(5,6),(6,8),(6,9),(7,10),(7,11)], 8,
    [1224,1516294374600,66760,1275706016968,1242420020424,103624,1342210938056,1450692416712,1485052155080,1136022131912],
    [(64,42,0),(576,44,0)]⟩

private def row24 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,5),(4,12),(6,8),(6,9),(7,10),(7,11)], 5,
    [32869,65637,397413,3205,1450693364869,1485053103237,1380867640453,1415227378821],
    [(24,40,0),(88,46,0),(152,46,14168722664763524160)]⟩

private def row25 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(2,11),(3,4),(3,5),(4,6),(4,11),(4,12),(6,8),(6,9),(7,10),(7,11),(10,13),(10,14)], 5,
    [32869,1557162655845,1591522394213,1248998752357,1310336254053,1516494684261,1450996432997,1180182806629,1351981498469,1481966157925,1380977803365,1415337541733,1100660183141],
    []⟩

private def row26 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,12),(6,8),(6,9),(7,10),(7,11),(10,13),(10,14)], 11,
    [2283,1207088187627,1516325832939,1140451182827,1380969351403,1415329089771,1310065723627,1274672089323,436459,469227],
    [(1156,669847,0),(1168,2901386729751,0),(148,50,0)]⟩

private def row27 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(2,10),(3,4),(3,5),(4,6),(4,12),(6,8),(6,9),(7,10),(7,11),(10,13)], 11,
    [2283,1207088187627,1516325832939,1140451182827,1380969351403,1415329089771,1310065723627,1274672089323,329963,76011,1243426662635,436459],
    []⟩

private def row28 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,10),(4,12),(6,8),(6,9),(7,10),(7,11),(10,13)], 11,
    [2283,1207088187627,1447606356203,1516325832939,1140451182827,1380969351403,1415329089771,1557063010539,1310065723627,1274672089323,141547,1169308133611],
    []⟩

private def row29 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,12),(6,8),(6,9),(7,10),(7,11),(10,11),(10,13),(11,14)], 13,
    [73037,1243426659661,1380865613133,1415225351501,1310065761613,1516224191821,1274532666701,1207088258381,367949,240973,470349],
    [(1027,69659,0)]⟩

private def row30 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,12),(6,8),(6,9),(7,10),(7,11),(10,11),(10,13)], 11,
    [2283,1207088187627,1516325832939,1140451182827,1380969351403,1415329089771,1310065723627,1274672089323,436459,73035,1243426659659],
    [(1152,58,0)]⟩

private def row31 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(2,10),(3,4),(3,5),(4,6),(4,10),(4,12),(5,13),(5,14),(6,8),(6,9),(7,10),(7,11)], 11,
    [2283,1207088187627,1447606356203,1516325832939,1140451182827,1380969351403,1415329089771,1310065723627,1551657634027,1586017372395,1274672089323,76011,1243426662635],
    []⟩

private def row32 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(2,10),(3,4),(3,5),(4,6),(4,10),(4,12),(6,8),(6,9),(7,10),(7,11)], 5,
    [32869,1247925010533,1310302699621,1516461129829,1485322616933,1179109064805,1350907756645,1447606419557,1380976754789,1415336493157,1100660150373],
    [(8,62,0)]⟩

private def row33 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,12),(6,8),(6,9),(7,10),(7,11)], 10,
    [2282,1207088187626,1516325832938,1140451182826,1380969351402,1415329089770,1310065723626,1274672089322],
    [(2180,735381,0),(2192,2970106206485,0),(128,52,0),(132,54,0),(144,56,0),(2176,60,0),(148,64,0)]⟩

private def row34 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,8),(4,12),(6,8),(6,9),(7,10),(7,11),(12,13),(12,14)], 10,
    [2282,1245742893290,1314397358314,1559210494186,1593570232554,35050,1378785200362,1516224153834,1207160572138],
    [(164,2549348698261,0),(644,2830928904341,0),(2180,735381,0),(672,2830454757717,0),(2208,2970106206549,0),(2688,2970104181333,0)]⟩

private def row35 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(1,12),(2,7),(3,4),(3,5),(4,8),(4,12),(5,9),(5,14),(6,8),(6,9),(7,10),(7,11),(12,13)], 13,
    [1421,1314397357453,66957,1378785232269,1414218712461,1586017404301,1274674349453,1240349214093,102797,1342210937229,1450692415885,1485052154253,1140621152653],
    []⟩

private def row36 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(1,12),(2,7),(3,4),(3,5),(4,8),(4,12),(6,8),(6,9),(7,10),(7,11),(12,13)], 5,
    [32869,1516398215269,1314406826085,65637,1245742956645,1379088269413,1101699223653,1342217392229,1559113240677,1450693759077,1485053497445],
    [(520,70,0)]⟩

private def row37 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(2,12),(3,4),(3,5),(4,8),(4,12),(6,8),(6,9),(7,10),(7,11),(12,13)], 9,
    [1225,1207290561737,1379089253577,1181253371081,1559210493129,1516224185545,1274678412489,139465,1136022134985,1342180565193,1450705035465,1485064773833],
    []⟩

private def row38 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,8),(4,12),(6,8),(6,9),(7,10),(7,11)], 12,
    [3212,1450693364876,1485053103244,1380867640460,1415227378828,167052,204940,1342178533516,1202659205260],
    [(22,131161,0),(16,68,0),(18,72,0),(20,74,0)]⟩

private def row39 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(2,7),(3,4),(3,5),(3,9),(4,8),(5,12),(5,13),(6,8),(6,9),(7,10),(7,11),(9,14)], 14,
    [3374,1450693365038,1485053103406,1245742894382,1380867640622,1140586450222,1342210968878,1306811043118,1169514695982,167214,1517297899822,1551657638190,1206887946542],
    []⟩

private def row40 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(2,7),(3,4),(3,5),(4,8),(5,12),(5,13),(6,8),(6,9),(7,10),(7,11)], 9,
    [1225,1517302056137,1551661794505,66761,1378785232073,1274665829577,139465,1342210973897,1450692452553,1485052190921,1136022134985],
    [(72,78,0)]⟩

private def row41 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(2,7),(3,4),(3,5),(4,8),(5,6),(5,12),(6,8),(6,9),(7,10),(7,11),(9,13),(9,14)], 12,
    [3244,1450693364908,1485053103276,1245742894252,1556054281388,1590414019756,1380867640492,1415227378860,1140586450092,1342210968748,1306811042988,1169514695852,1206887946412],
    []⟩

private def row42 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(2,7),(3,4),(3,5),(4,8),(5,6),(5,12),(6,8),(6,9),(7,10),(7,11)], 9,
    [1225,1517302056137,66761,1378785232073,1274665829577,103625,1342210938057,1450692416713,1485052155081,1136023147721,139465],
    [(64,82,0)]⟩

private def row43 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(2,7),(3,4),(3,5),(4,8),(6,8),(6,9),(7,10),(7,11)], 5,
    [32869,65637,1245742956645,4197,1450693365861,1485053104229,1380867641445,1415227379813,1342217392229],
    [(8,80,0),(72,84,0)]⟩

private def row44 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,5),(4,6),(6,8),(6,9),(7,10),(7,11)], 5,
    [32869,65637,200805,1342178529381,1450693562469,1485053300837,3205,1380867640453,1415227378821],
    [(24,46,14242959524101195808)]⟩

private def row45 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(3,12),(4,6),(4,7),(5,12),(5,13),(6,8),(6,9),(7,10),(7,11),(12,14)], 13,
    [3245,1244534934701,1450693364909,1485053103277,1344527142061,1380867640493,1415227378861,1310202006701,1168271084717,1133945949357,396461,110765,471213],
    []⟩

private def row46 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,7),(5,12),(5,13),(6,8),(6,9),(7,10),(7,11),(12,13),(12,14)], 14,
    [103822,1342210938254,1243426690446,1380865643918,1415225382286,1306811012494,1450692416910,1485052155278,1100790994318,1169510471054,1136258028942,431502,177550],
    []⟩

private def row47 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,7),(5,12),(5,13),(6,8),(6,9),(7,10),(7,11)], 12,
    [3244,1244534934700,1450693364908,1485053103276,1344527142060,1380867640492,1415227378860,1310202006700,1168271084716,1133945949356],
    [(8232,862425,0),(40,90,0),(8224,92,0)]⟩

private def row48 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,5),(4,6),(4,7),(5,12),(6,8),(6,9),(7,10),(7,11),(12,13),(12,14)], 8,
    [1224,1207122789576,1275842266312,1517334561992,1175884661960,1450762568904,1485122307272,1344495682760,1559244047560,1593603785928,1242420020424,1136022163656],
    []⟩

private def row49 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,5),(4,6),(4,7),(5,12),(6,8),(6,9),(7,10),(7,11)], 12,
    [3244,1244534934700,1450693364908,1485053103276,1344527142060,1380867640492,1415227378860,1310202006700,1168271084716,1133945949356,102572],
    [(32,96,0)]⟩

private def row50 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,7),(6,8),(6,9),(7,10),(7,11)], 5,
    [32869,1310202036325,1175887839333,1450765746277,1485125484645,1344527204453,1380973609061,1415333347429],
    [(25,268299,0),(8,94,0),(9,34,14242959524101195808),(24,98,0)]⟩

private def row51 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,8),(5,13),(5,14),(6,8),(6,9),(7,10),(7,11),(8,12)], 9,
    [1225,1520555787465,66761,1378785232073,1551657665737,1586017404105,102601,1342210937033,1450692415689,1485052154057,139465,1136022134985],
    []⟩

private def row52 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,8),(5,9),(5,13),(6,8),(6,9),(7,10),(7,11),(8,12)], 12,
    [102668,1342210937100,1415225381132,1306811011340,1450692415756,1485052154124,1140621152524,1274532794636,1102910263564,1551657638156,1240173943052,1169308129548],
    []⟩

private def row53 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,8),(6,8),(6,9),(7,10),(7,11),(8,12)], 5,
    [32869,1520558964837,65637,1378886942821,1245742956645,200805,1342178529381,1450693562469,1485053300837,1101699223653],
    [(8,102,0),(520,104,0)]⟩

private def row54 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,8),(6,8),(6,9),(7,10),(7,11)], 8,
    [3208,1450693364872,1485053103240,1415227378824,167048,39048,66760,102600,1342210937032],
    [(80,106,0)]⟩

private def row55 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,10),(6,8),(6,9),(7,10),(7,11),(10,14),(11,12),(11,13)], 5,
    [32869,1247925010533,1591522394213,1523876659301,1558236397669,1350907756645,65637,1447606419557,1310307975269,1485053300837,1100660150373],
    [(776,602635,0)]⟩

private def row56 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(2,10),(3,4),(3,5),(4,6),(4,10),(6,8),(6,9),(7,10),(7,11),(11,12),(11,13)], 5,
    [32869,1247925010533,1523876659301,1558236397669,1310302699621,1485322616933,1179109064805,1350907756645,1447606419557,1380976754789,1415336493157,1100660150373],
    []⟩

private def row57 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,10),(6,8),(6,9),(7,10),(7,11),(11,12),(11,13)], 10,
    [3210,1485053103242,1380867640458,1415227378826,1523876629642,1558236368010,167050,39050,1207088187626,1310065723626],
    [(144,110,0),(148,112,0)]⟩

private def row58 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,10),(6,8),(6,9),(7,10),(7,11)], 11,
    [2283,1207088187627,1447606356203,1140451182827,1380969351403,1415329089771,1310065723627,1274672089323,141547,1169308133611],
    [(128,114,0)]⟩

private def row59 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(6,8),(6,9),(7,10),(7,11)], 4,
    [32868,65636],
    [(41,333833,0),(73,395273,0),(137,462857,0),(296,2761735280969,0),(552,2830454757705,0),(1064,2901386729801,0),(2088,2970106206537,0),(776,602633,0),(1288,2901384704521,0),(2312,2970104181257,0),(1544,2901384704585,0),(2568,2970104181321,0),(3080,735881,0),(8,24,0),(9,36,0),(40,48,0),(72,66,0),(136,66,14168722664763524160),(264,76,0),(520,76,14242925439273240608),(1032,76,14168722664763524160),(2056,76,14168688579903063104),(265,86,0),(521,86,407867383991076896),(1033,86,333664609481360448),(2057,86,333630524620899392),(104,88,0),(168,88,333664609481360448),(200,100,0),(328,108,0),(584,108,407867383991076896),(1096,116,0),(2120,116,372998571739416608),(392,116,333664609481360448),(648,116,298761712369239104),(1160,108,333664609481360448),(2184,108,333630524620899392)]⟩

private def row60 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(1,9),(2,7),(3,4),(3,5),(4,7),(4,9),(5,11),(5,12),(6,8),(6,9),(7,10),(8,13),(8,14)], 10,
    [2282,1554980538602,1589340276970,1246816635114,1207188850922,1381135026410,1143672408298,1315471100138,1413144938730,1482938157290,1517297895658,1274675235050,1168271249642],
    []⟩

private def row61 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,7),(5,11),(5,12),(6,8),(6,9),(7,10),(8,13),(8,14)], 9,
    [1225,1207122789577,1175884661961,1450762568905,1344425493705,1482938189001,1517297927369,1274673169609,434377,467145],
    [(322,536659,0),(336,2761735280915,0),(82,120,0)]⟩

private def row62 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(1,8),(2,7),(3,4),(3,5),(4,7),(5,11),(5,12),(6,8),(6,9),(7,10),(8,13)], 9,
    [1225,1207122789577,1175884661961,1450762568905,1344425493705,1482938189001,1517297927369,1274673169609,263369,41161,1244533924041,434377],
    []⟩

private def row63 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,7),(4,8),(5,11),(5,12),(6,8),(6,9),(7,10),(8,13)], 9,
    [1225,1207122789577,1378921481417,1175884661961,1450762568905,1554915525833,1344425493705,1482938189001,1517297927369,1274673169609,139465,1136022134985],
    []⟩

private def row64 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,7),(5,11),(5,12),(6,8),(6,9),(7,10),(8,9),(8,13),(9,14)], 13,
    [39181,1244533922061,1450692352269,1344425466125,1482938161421,1517297899789,1274533681421,1207122827533,301325,206093,468237],
    [(261,133147,0)]⟩

private def row65 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,7),(5,11),(5,12),(6,8),(6,9),(7,10),(8,9),(8,13)], 9,
    [1225,1207122789577,1175884661961,1450762568905,1344425493705,1482938189001,1517297927369,1274673169609,434377,39177,1244533922057],
    [(320,128,0)]⟩

private def row66 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,6),(1,8),(2,7),(3,4),(3,5),(4,7),(4,8),(5,11),(5,12),(6,8),(6,9),(7,10)], 9,
    [1225,1207122789577,1378921481417,1175884661961,1450762568905,1344425493705,1482938189001,1517297927369,1274673169609,41161,1244533924041],
    [(64,120,17022140961399479830560)]⟩

private def row67 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,7),(5,11),(5,12),(6,8),(6,9),(7,10)], 8,
    [1224,1207122789576,1175884661960,1450762568904,1344425493704,1482938189000,1517297927368,1274673169608],
    [(578,602193,0),(592,2830454757649,0),(64,122,0),(66,124,0),(80,126,0),(576,130,0),(82,132,0)]⟩

private def row68 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(2,11),(3,4),(3,5),(4,5),(4,7),(5,11),(6,8),(6,9),(7,10),(10,12),(10,13),(11,14)], 14,
    [2414,1450762570094,1344495683950,35182,1275705985390,1242419988846,103790,1380865643886,1415225382254,1306811012462,1522805085550,1557164823918,1169308128622],
    []⟩

private def row69 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,5),(4,7),(5,11),(6,8),(6,9),(7,10),(10,12),(10,13)], 11,
    [3243,1244534934699,1450693364907,1380867640491,1415227378859,1522802887851,1557162626219,1133945949355,1306818383019,102571,1342210937003],
    [(36,136,0)]⟩

private def row70 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,5),(4,7),(5,11),(6,8),(6,9),(7,10)], 10,
    [2282,1482974824682,35050,1275705985258,1242419988714,102634,1380865642730,1415225381098,1306811011306,1169308160234],
    [(128,138,0)]⟩

private def row71 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,7),(5,10),(5,11),(6,8),(6,9),(7,10),(10,14),(11,12),(11,13)], 14,
    [103758,1342210938190,1380865643854,1415225382222,1306811012430,1244533986638,1101898290510,1136258028878,365902,73038,1274532666702,1523810704718,1558170443086],
    []⟩

private def row72 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(2,10),(3,4),(3,5),(4,7),(5,10),(5,11),(6,8),(6,9),(7,10),(11,12),(11,13)], 4,
    [32868,1282284748900,1483175133284,65636,1523817971812,1558177710180,332900,1306746229860,1380867970148,1415227708516,1100660151396],
    [(136,120,10935908586094821809226)]⟩

private def row73 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,7),(5,10),(5,11),(6,8),(6,9),(7,10),(11,12),(11,13)], 10,
    [3242,1244534934698,1380867640490,1415227378858,1133945949354,1306818383018,404650,437418,1482938157290,102634],
    [(160,142,0),(164,144,0)]⟩

private def row74 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,7),(5,10),(5,11),(6,8),(6,9),(7,10)], 11,
    [3243,1244534934699,1450693364907,1380867640491,1415227378859,1133945949355,1306818383019,239787,1202626734251,1168336201899],
    [(32,146,0)]⟩

private def row75 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(0,5),(1,2),(1,6),(2,7),(3,4),(3,5),(4,7),(4,11),(5,10),(6,8),(6,9),(7,10)], 11,
    [3211,1450693364875,1380867640459,1415227378827,1282284719243,1176088087691,1342211001483,1306811075723,1136264383627,1207960673419],
    [(16,144,493850424072487534626)]⟩

private def row76 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(0,5),(1,2),(1,6),(2,7),(3,4),(3,5),(4,7),(5,10),(6,8),(6,9),(7,10)], 4,
    [32868,1282284748900,65636,5220,1450693366884,1380867642468,1415227380836,1306818581604],
    [(136,150,0)]⟩

private def row77 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,7),(6,8),(6,9),(7,10)], 5,
    [32869,65637,233573,1306746130533,1380867870821,1415227609189],
    [(25,268299,0),(1048,2901386729739,0),(8,134,0),(9,86,333622828239848512),(24,140,0),(1032,148,0),(1033,152,0)]⟩

private def row78 : QuotientRow :=
  ⟨10, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(6,8),(6,9)], 7,
    [32839,98375,1095,197703],
    [(52,334095,0),(276,2761735280911,0),(532,2830454757647,0),(292,2761735280975,0),(548,2830454757711,0),(772,602639,0),(4,118,0),(20,154,0),(36,154,11584701610428448),(260,154,11439563025352705),(516,154,11439562992846849)]⟩

private def row79 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(2,9),(3,4),(3,5),(4,6),(4,7),(5,10),(5,11),(6,8),(7,9),(8,12),(8,13),(9,14)], 14,
    [2350,1207088187694,1344527141166,1520620800302,1554980538670,1140451182894,1380969351470,1310065723694,1448578418990,1482938157358,1274672089390,73006,1243426659630],
    []⟩

private def row80 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,7),(4,9),(5,10),(5,11),(6,8),(7,9),(8,12),(8,13),(9,14)], 14,
    [102702,1342210937134,1380865642798,1306811011374,1274532794670,73006,1243426659630,1448578456878,1482938195246,1520620870958,1554980609326,1136022134062,1101699095854],
    []⟩

private def row81 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,7),(5,10),(5,11),(6,8),(7,9),(8,12),(8,13)], 9,
    [2281,1207088187625,1520620800233,1554980538601,1140451182825,1380969351401,1310065723625,1448578418921,1482938157289,1274672089321],
    [(148,276627,0),(132,158,0),(144,160,0)]⟩

private def row82 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,7),(4,8),(5,10),(5,11),(6,8),(7,9),(8,12)], 9,
    [2281,1207088187625,1378886879465,1245742893289,1520620800233,1140451182825,1314397358313,1448578418921,1482938157289,1274672089321,1168271216873],
    [(128,160,14699004129583397176384)]⟩

private def row83 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,7),(5,10),(5,11),(6,8),(7,9)], 8,
    [1224,1207122789576,1175884661960,1416402830536,1344425493704,1448578450632,1482938189000,1274673169608],
    [(82,274513,0),(64,162,0),(66,132,13052986678841542688),(80,164,0)]⟩

private def row84 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(0,5),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,7),(5,10),(6,8),(7,9)], 8,
    [1224,1207122789576,1175884661960,1416402830536,1344430671048,1448578450632,1240339645640,1274673169608,1136024195272],
    [(64,132,14241863310067828737)]⟩

private def row85 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,5),(4,6),(4,7),(5,10),(6,8),(7,9)], 8,
    [1224,1207122789576,1275842266312,1448615085256,1175884661960,1416402830536,1344495682760,1242420020424,1136022163656],
    [(64,164,11974267910190467073)]⟩

private def row86 : QuotientRow :=
  ⟨10, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(4,7),(6,8),(7,9)], 5,
    [32869,1310202036325,1175887839333,1416406007909,1344527204453,1380973609061],
    [(25,268299,0),(8,166,0),(9,168,0),(24,170,0)]⟩

private def row87 : QuotientRow :=
  ⟨9, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5),(4,6),(6,8)], 7,
    [32839,1274672087111,98375,1095,1380969350215,197703],
    [(4,154,9369152426968128),(20,172,0)]⟩

private def row88 : QuotientRow :=
  ⟨8, [(0,1),(0,2),(0,3),(1,2),(1,6),(2,7),(3,4),(3,5)], 6,
    [65574,98342,2086,231462],
    [(50,334093,0),(2,156,0),(18,174,0),(34,174,9043193202720)]⟩

private def row89 : QuotientRow :=
  ⟨7, [(0,1),(0,2),(0,3),(1,2),(1,6),(3,4),(3,5)], 2,
    [197634,134146,166914,98338],
    [(3,176,0)]⟩

private def row90 : QuotientRow :=
  ⟨6, [(0,1),(0,2),(0,3),(1,2),(3,4),(3,5)], 1,
    [134145,166913,98369],
    [(5,178,0)]⟩

private def row91 : QuotientRow :=
  ⟨4, [(0,1),(0,2),(0,3),(1,2)], 3,
    [66563,34819],
    [(1,180,0)]⟩

private def row92 : QuotientRow :=
  ⟨3, [(0,1),(0,2),(1,2)], 0,
    [],
    [(6,182,0)]⟩

private def rows : Array QuotientRow := #[
  row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,
  row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,
  row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,
  row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,
  row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,
  row50,row51,row52,row53,row54,row55,row56,row57,row58,row59,
  row60,row61,row62,row63,row64,row65,row66,row67,row68,row69,
  row70,row71,row72,row73,row74,row75,row76,row77,row78,row79,
  row80,row81,row82,row83,row84,row85,row86,row87,row88,row89,
  row90,row91,row92]

private def db (i : ℕ) : QuotientRow := rows.getD i default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked0 : quotientOK false db 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked1 : quotientOK false db 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked2 : quotientOK false db 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked3 : quotientOK false db 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked4 : quotientOK false db 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked5 : quotientOK false db 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked6 : quotientOK false db 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked7 : quotientOK false db 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked8 : quotientOK false db 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked9 : quotientOK false db 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked10 : quotientOK false db 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked11 : quotientOK false db 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked12 : quotientOK false db 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked13 : quotientOK false db 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked14 : quotientOK false db 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked15 : quotientOK false db 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked16 : quotientOK false db 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked17 : quotientOK false db 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18 : quotientOK false db 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked19 : quotientOK false db 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked20 : quotientOK false db 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked21 : quotientOK false db 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked22 : quotientOK false db 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked23 : quotientOK false db 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked24 : quotientOK false db 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked25 : quotientOK false db 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked26 : quotientOK false db 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked27 : quotientOK false db 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked28 : quotientOK false db 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked29 : quotientOK false db 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked30 : quotientOK false db 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked31 : quotientOK false db 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked32 : quotientOK false db 32 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked33 : quotientOK false db 33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked34 : quotientOK false db 34 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked35 : quotientOK false db 35 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked36 : quotientOK false db 36 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked37 : quotientOK false db 37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked38 : quotientOK false db 38 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked39 : quotientOK false db 39 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked40 : quotientOK false db 40 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked41 : quotientOK false db 41 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked42 : quotientOK false db 42 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked43 : quotientOK false db 43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked44 : quotientOK false db 44 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked45 : quotientOK false db 45 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked46 : quotientOK false db 46 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked47 : quotientOK false db 47 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked48 : quotientOK false db 48 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked49 : quotientOK false db 49 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked50 : quotientOK false db 50 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked51 : quotientOK false db 51 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked52 : quotientOK false db 52 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked53 : quotientOK false db 53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked54 : quotientOK false db 54 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked55 : quotientOK false db 55 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked56 : quotientOK false db 56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked57 : quotientOK false db 57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked58 : quotientOK false db 58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked59 : quotientOK false db 59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked60 : quotientOK false db 60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked61 : quotientOK false db 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked62 : quotientOK false db 62 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked63 : quotientOK false db 63 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked64 : quotientOK false db 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked65 : quotientOK false db 65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked66 : quotientOK false db 66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked67 : quotientOK false db 67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked68 : quotientOK false db 68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked69 : quotientOK false db 69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked70 : quotientOK false db 70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked71 : quotientOK false db 71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked72 : quotientOK false db 72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked73 : quotientOK false db 73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked74 : quotientOK false db 74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked75 : quotientOK false db 75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked76 : quotientOK false db 76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked77 : quotientOK false db 77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked78 : quotientOK false db 78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked79 : quotientOK false db 79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked80 : quotientOK false db 80 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked81 : quotientOK false db 81 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked82 : quotientOK false db 82 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked83 : quotientOK false db 83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked84 : quotientOK false db 84 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked85 : quotientOK false db 85 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked86 : quotientOK false db 86 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked87 : quotientOK false db 87 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked88 : quotientOK false db 88 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked89 : quotientOK false db 89 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked90 : quotientOK false db 90 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked91 : quotientOK false db 91 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked92 : quotientOK false db 92 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allChecked (i : Fin 93) : quotientOK false db i = true := by
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67
  · exact checked68
  · exact checked69
  · exact checked70
  · exact checked71
  · exact checked72
  · exact checked73
  · exact checked74
  · exact checked75
  · exact checked76
  · exact checked77
  · exact checked78
  · exact checked79
  · exact checked80
  · exact checked81
  · exact checked82
  · exact checked83
  · exact checked84
  · exact checked85
  · exact checked86
  · exact checked87
  · exact checked88
  · exact checked89
  · exact checked90
  · exact checked91
  · exact checked92

theorem impossible {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : ∀ v, 3 ≤ G.degree v) (limit : Fintype.card V ≤ 15)
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h3 : false = true → ¬cycleGraph 3 ⊑ G)
    {xs : List V} {fb : V} (seed : Realizes G xs fb 3 [(0, 1), (0, 2), (1, 2)]) : False := by
  have size : (db 92).order = 3 := by decide +kernel
  have edges : (db 92).edges = [(0, 1), (0, 2), (1, 2)] := by decide +kernel
  exact quotient_sound G minimum limit h4 h8 h3 db 93 allChecked fb 92 (by decide) xs
    (by rw [size, edges]; exact seed)

end TriangleSearch

namespace StarSearch

private def row0 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,13),(5,14),(6,7),(6,9)], 8,
    [2199023255624,32840,1446638551112,98376,1272594923592,131144,2199023262792,203848,1411971750984,1481764969544,1516124707912],
    [(24580,928593,0)]⟩

private def row1 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,13),(5,14)], 6,
    [2199023255590,65574,98342,131110,2199023260710,431142,463910],
    [(386,528845,0),(1538,662093,0),(6146,795341,0),(642,0,0),(1154,0,17022139904768805537824),(2178,0,17019765417049645516832),(4226,0,17019764326334110763040),(770,0,17022140994419188402208),(1282,0,17022139903703653648416),(2306,0,17019765415984493627424),(4354,0,17019764325268958873632),(2562,0,17017387518714135579680),(4610,0,17017386427998600825888),(3074,0,17017387517648983690272),(5122,0,17017386426933448936480)]⟩

private def row2 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(5,13),(6,8),(6,14)], 7,
    [2199023255623,32839,98375,131143,2199023263815,204871,1411971752007,1446331490375,1481764970567,1516124708935,1587260949671,2199023269031],
    []⟩

private def row3 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(5,13)], 6,
    [2199023255590,65574,98342,131110,2199023260710,234534,1411972830246,1446332568614,1481766048806,1516125787174,431142],
    [(258,4,0)]⟩

private def row4 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12),(5,7),(5,9)], 6,
    [2199023255590,65574,1212429697062,131110,2199023260710,234534,1411972830246,1446332568614,1481766048806,1516125787174,1376540464166],
    [(2,0,17022140995483300104224)]⟩

private def row5 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,11),(4,12)], 5,
    [2199023255589,65573,98341,131109,2199023261733],
    [(386,528843,0),(1538,662091,0),(6146,795339,0),(2,2,0),(130,6,0),(258,6,493858304375430154272),(514,6,493855985539766881312),(1026,6,493855984474614991904),(2050,6,491478087204256944160),(4098,6,491478086139105054752),(642,8,0),(1154,8,14241868808598947872),(2178,8,11867381089438926880),(4226,8,11866290373904173088),(770,8,14242958458981812256),(1282,8,14241867743447058464),(2306,8,11867380024287037472),(4354,8,11866289308752283680),(2562,8,9489482753928989728),(4610,8,9488392038394235936),(3074,8,9489481688777100320),(5122,8,9488390973242346528)]⟩

private def row6 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10)], 4,
    [2199023256580,164868,197636,2199023257604,231428,264196,2199023258628,297988,330756],
    [(1,10,0)]⟩

private def row7 : QuotientRow :=
  ⟨9, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8)], 3,
    [2199023256579,164867,197635,2199023257603,231427,264195,2199023259651],
    [(1,12,0)]⟩

private def row8 : QuotientRow :=
  ⟨7, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6)], 2,
    [2199023256578,164866,197634,2199023258626,2199023259650],
    [(1,14,0)]⟩

private def row9 : QuotientRow :=
  ⟨5, [(0,1),(0,2),(0,3),(0,4)], 1,
    [2199023257601,2199023258625,2199023259649],
    [(1,16,0)]⟩

private def rows : Array QuotientRow := #[
  row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]

private def db (i : ℕ) : QuotientRow := rows.getD i default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked0 : quotientOK true db 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked1 : quotientOK true db 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked2 : quotientOK true db 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked3 : quotientOK true db 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked4 : quotientOK true db 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked5 : quotientOK true db 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked6 : quotientOK true db 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked7 : quotientOK true db 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked8 : quotientOK true db 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked9 : quotientOK true db 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allChecked (i : Fin 10) : quotientOK true db i = true := by
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9

theorem impossible {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : ∀ v, 3 ≤ G.degree v) (limit : Fintype.card V ≤ 15)
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (h3 : true = true → ¬cycleGraph 3 ⊑ G)
    {xs : List V} {fb : V} (seed : Realizes G xs fb 5 [(0, 1), (0, 2), (0, 3), (0, 4)]) : False := by
  have size : (db 9).order = 5 := by decide +kernel
  have edges : (db 9).edges = [(0, 1), (0, 2), (0, 3), (0, 4)] := by decide +kernel
  exact quotient_sound G minimum limit h4 h8 h3 db 10 allChecked fb 9 (by decide) xs
    (by rw [size, edges]; exact seed)

end StarSearch

/-- Exactly four neighbors allow us to start from a four-star. -/
theorem starSeed {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (deg : G.degree v = 4) :
    ∃ xs, Realizes G xs v 5 [(0,1), (0,2), (0,3), (0,4)] := by
  classical
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,nb⟩ := Finset.card_eq_four.mp
    ((G.card_neighborFinset_eq_degree v).trans deg)
  have va : G.Adj v a := (G.mem_neighborFinset ..).mp (by simp [nb])
  have vb : G.Adj v b := (G.mem_neighborFinset ..).mp (by simp [nb])
  have vc : G.Adj v c := (G.mem_neighborFinset ..).mp (by simp [nb])
  have vd : G.Adj v d := (G.mem_neighborFinset ..).mp (by simp [nb])
  refine ⟨[v,a,b,c,d], rfl, ?_, ?_⟩
  · simp [va.ne,vb.ne,vc.ne,vd.ne,ab,ac,ad,bc,bd,cd]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, va⟩
    · exact ⟨by decide, by decide, vb⟩
    · exact ⟨by decide, by decide, vc⟩
    · exact ⟨by decide, by decide, vd⟩

end MixedOctagon

open SimpleGraph Finset MixedOctagon

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro n G _ connected count degrees codegree small
  have limit : Fintype.card (Fin n) ≤ 15 := by rw [Fintype.card_fin]; omega
  have minimum : ∀ x, 3 ≤ G.degree x := by
    intro x
    rcases degrees x with h | h <;> omega
  have four : ∃ v, G.degree v = 4 := by
    by_contra! no
    have all : univ.filter (fun x => G.degree x = 3) = univ :=
      eq_univ_of_forall fun x => mem_filter.mpr ⟨mem_univ _, (degrees x).resolve_right (no x)⟩
    rw [all, card_univ, Fintype.card_fin] at count
    obtain ⟨w⟩ := connected.nonempty
    have positive := w.isLt
    omega
  obtain ⟨v, degree⟩ := four
  obtain ⟨xs, seed⟩ := starSeed G v degree
  have h4 := noFour G codegree
  by_contra h8
  have h3 : ¬cycleGraph 3 ⊑ G := by
    rintro ⟨f⟩
    let g := f.toHom
    have a : G.Adj (g 0) (g 1) := g.map_adj (by decide)
    have b : G.Adj (g 1) (g 2) := g.map_adj (by decide)
    have c : G.Adj (g 2) (g 0) := g.map_adj (by decide)
    exact TriangleSearch.impossible G minimum limit h4 h8 (by simp) (triangleSeed a b c)
  exact StarSearch.impossible G minimum limit h4 h8 (fun _ => h3) seed

