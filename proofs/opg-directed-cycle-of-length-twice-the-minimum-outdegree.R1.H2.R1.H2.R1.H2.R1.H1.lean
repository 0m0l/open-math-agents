import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1

-- Credit: @realTaki

/-!
# Thomassé at directed girth at least k−1

An exact high-girth slice of Thomassé: the bound holds at directed girth at least k−1.
Arc count and longest-cycle techniques:
Cheng–Keevash, arXiv:2402.16776; Ren–Xue–Yang, arXiv:2611.29486.
The routine closed-set density count is attributed in the base lemmas.
-/

/-! ## PathBoundary -/

namespace OMA.ThomasseGirthBoundary

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

def SimplePath {V : Type} (G : Digraph V) (m : ℕ) (q : ℕ → V) : Prop :=
  (∀ i j, i ≤ m → j ≤ m → q i = q j → i = j) ∧
  (∀ i, i < m → G.Adj (q i) (q (i+1)))

def HasCycle {V : Type} (G : Digraph V) (r : ℕ) : Prop :=
  ∃ q, SimplePath G r q ∧ G.Adj (q r) (q 0)

theorem suffix_cycle {V : Type} {G : Digraph V} {m a : ℕ} {q : ℕ → V}
    (p : SimplePath G m q) (ha : a ≤ m) (arc : G.Adj (q m) (q a)) :
    HasCycle G (m-a) := by
  refine ⟨fun i => q (a+i), ⟨?_, ?_⟩, ?_⟩
  · intro i j hi hj same
    have eq := p.1 (a+i) (a+j) (by omega) (by omega) same
    omega
  · intro i hi
    exact p.2 (a+i) (by omega)
  · simpa [show a+(m-a)=m by omega] using arc

theorem simple_path_prefix {V : Type} {G : Digraph V} {q : ℕ → V} {m n : ℕ}
    (hn : n ≤ m) (p : SimplePath G m q) : HasDirectedPathOfLength G n := by
  refine ⟨fun i => q i, ?_, fun i => p.2 i (by omega)⟩
  intro i j same
  apply Fin.ext
  exact p.1 i j (by omega) (by omega) same

theorem extend_simple_path {V : Type} {G : Digraph V} {m : ℕ} {q : ℕ → V} {y : V}
    (p : SimplePath G m q) (fresh : ∀ j ≤ m, q j ≠ y) (arc : G.Adj (q m) y) :
    ∃ q', SimplePath G (m+1) q' := by
  let q' := fun i => if i ≤ m then q i else y
  refine ⟨q', ?_, ?_⟩
  · intro i j hi hj same
    change (if i ≤ m then q i else y) = (if j ≤ m then q j else y) at same
    split at same <;> split at same
    · exact p.1 _ _ ‹_› ‹_› same
    · exact False.elim (fresh _ ‹_› same)
    · exact False.elim (fresh _ ‹_› same.symm)
    · omega
  · intro i hi
    by_cases e : i < m
    · simpa [q', show i ≤ m by omega, show i+1 ≤ m by omega] using p.2 i e
    · have e' : i = m := by omega
      subst i
      simpa [q'] using arc

theorem long_cycle_of_no_long_path {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (deg : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k → ¬ HasCycle G r)
    (absent : ¬ HasDirectedPathOfLength G (2*k)) :
    ∃ r, (2*k-1 ≤ r+1 ∧ r+1 ≤ 2*k) ∧ HasCycle G r := by
  classical
  let P := fun n => ∃ q, SimplePath G n q
  have p0 : P 0 := ⟨fun _ => Classical.choice ‹Nonempty V›, by omega, by omega⟩
  let m := Nat.findGreatest P (2*k-1)
  have hm : m ≤ 2*k-1 := Nat.findGreatest_le _
  obtain ⟨q, hq⟩ : P m := Nat.findGreatest_spec (by omega) p0
  have contain (y : V) (arc : G.Adj (q m) y) : ∃ j ≤ m, q j = y := by
    by_contra! fresh
    have ex : P (m+1) := extend_simple_path hq fresh arc
    by_cases small : m+1 ≤ 2*k-1
    · exact (Nat.findGreatest_is_greatest (P := P) (n := 2*k-1) (show m < m + 1 by omega) small) ex
    · obtain ⟨q', hq'⟩ := ex
      exact absent (simple_path_prefix (by omega) hq')
  have nonemptyN : (Finset.univ.filter (G.Adj (q m))).Nonempty := by
    apply Finset.card_pos.mp
    exact lt_of_lt_of_le (show 0 < k by omega) (deg (q m))
  obtain ⟨y, hy⟩ := nonemptyN
  obtain ⟨j, hj, eq⟩ := contain y (Finset.mem_filter.mp hy).2
  have arcExists : ∃ i, i ≤ m ∧ G.Adj (q m) (q i) := by
    refine ⟨j, hj, ?_⟩
    simpa [eq] using (Finset.mem_filter.mp hy).2
  let a := Nat.find arcExists
  have ha : a ≤ m := (Nat.find_spec arcExists).1
  have haArc : G.Adj (q m) (q a) := (Nat.find_spec arcExists).2
  let allowed := (Finset.range (m+2-k-a)).image (fun i => q (a+i))
  have incl : Finset.univ.filter (G.Adj (q m)) ⊆ allowed := by
    intro v hv
    have arc := (Finset.mem_filter.mp hv).2
    obtain ⟨i, hi, eq⟩ := contain v arc
    rw [← eq] at arc
    have amin : a ≤ i := Nat.find_min' arcExists ⟨hi, arc⟩
    have old : k ≤ m-i+1 := by
      by_contra! short
      exact girth _ short (suffix_cycle hq hi arc)
    exact Finset.mem_image.mpr ⟨i-a, Finset.mem_range.mpr (by omega), by simpa [show a+(i-a)=i by omega] using eq⟩
  have many := (deg (q m)).trans (Finset.card_le_card incl)
  have cap : allowed.card ≤ m+2-k-a := by
    unfold allowed
    simpa using Finset.card_image_le (s:=Finset.range (m+2-k-a)) (f:=fun i => q (a+i))
  exact ⟨m-a, ⟨by omega, by omega⟩, suffix_cycle hq ha haArc⟩



def cycleIndex {n : ℕ} [NeZero n] (i : ℕ) : Fin n :=
  ⟨i % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

theorem cycleIndex_succ {n : ℕ} [NeZero n] (i : ℕ) :
    cycleIndex (n := n) (i+1) = cycleIndex i + 1 := by
  apply Fin.ext
  simpa only [cycleIndex, Fin.val_add, Fin.val_one'] using Nat.add_mod i 1 n

/-- Follow the cyclic order from any start without wrapping over the same vertex twice. -/
theorem cyclic_run {V : Type} (G : Digraph V) {n : ℕ} [NeZero n]
    (p : Fin n → V) (injective : Function.Injective p)
    (cycleArcs : ∀ i, G.Adj (p i) (p (i+1))) (start : Fin n) {r : ℕ}
    (rShort : r < n) : SimplePath G r (fun i => p (start + cycleIndex i)) := by
  constructor
  · intro i j hi hj eq
    have indices := congrArg Fin.val (add_left_cancel (injective eq))
    simpa [cycleIndex, Nat.mod_eq_of_lt (show i < n by omega),
      Nat.mod_eq_of_lt (show j < n by omega)] using indices
  · intro i hi
    change G.Adj (p (start + cycleIndex i)) (p (start + cycleIndex (i+1)))
    rw [cycleIndex_succ, ← add_assoc]
    exact cycleArcs _


theorem cycle_as_fin {V : Type} (G : Digraph V) {r : ℕ} (h : HasCycle G r) :
    ∃ p : Fin (r+1) → V, Function.Injective p ∧ ∀ i, G.Adj (p i) (p (i+1)) := by
  obtain ⟨q, qp, closes⟩ := h
  refine ⟨fun i => q i, ?_, ?_⟩
  · intro i j eq
    apply Fin.ext
    exact qp.1 i j (by omega) (by omega) eq
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using closes
    · simpa only [Fin.coeSucc_eq_succ, Fin.val_castSucc, Fin.val_succ] using qp.2 j j.isLt

def prependVertex {V : Type} (q : ℕ → V) (x : V) : ℕ → V :=
  fun i => if i = 0 then x else q (i-1)

theorem prependVertex_path {V : Type} {G : Digraph V} {q : ℕ → V} {x : V} {r : ℕ}
    (path : SimplePath G r q) (newVertex : ∀ i ≤ r, q i ≠ x) (arc : G.Adj x (q 0)) :
    SimplePath G (r+1) (prependVertex q x) := by
  constructor
  · intro i j hi hj e
    change (if i = 0 then x else q (i-1)) = (if j = 0 then x else q (j-1)) at e
    split at e <;> split at e
    · omega
    · exact False.elim (newVertex (j-1) (by omega) e.symm)
    · exact False.elim (newVertex (i-1) (by omega) e)
    · have := path.1 (i-1) (j-1) (by omega) (by omega) e
      omega
  · intro i hi
    by_cases hz : i = 0
    · subst i
      simpa [prependVertex] using arc
    · simpa [prependVertex, hz, show i+1 ≠ 0 by omega,
        show i-1+1 = i by omega] using path.2 (i-1) (by omega)


theorem cycleIndex_zero {n : ℕ} [NeZero n] : cycleIndex (n := n) 0 = 0 :=
  Fin.ext (by simp [cycleIndex])

theorem cycleIndex_order {n : ℕ} [NeZero n] : cycleIndex (n := n) n = 0 :=
  Fin.ext (by simp [cycleIndex])

theorem cyclic_end {n : ℕ} [NeZero n] (j : Fin n) :
    j+1+cycleIndex (n-1) = j := by
  have npos := Nat.pos_of_ne_zero (NeZero.ne n)
  have e := cycleIndex_succ (n:=n) (n-1)
  rw [show n-1+1 = n by omega, cycleIndex_order] at e
  rw [add_assoc, add_comm (1 : Fin n), ← e, add_zero]

theorem enter_cycle {V : Type} {G : Digraph V} {n : ℕ} [NeZero n]
    {p : Fin n → V} (injective : Function.Injective p)
    (cycleArcs : ∀ j, G.Adj (p j) (p (j+1))) (s : Fin n)
    (x : V) (newVertex : x ∉ Set.range p) (arc : G.Adj x (p s)) :
    SimplePath G n (prependVertex (fun i => p (s + cycleIndex i)) x) := by
  have npos := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp := cyclic_run G p injective cycleArcs s (show n-1 < n by omega)
  have extend := prependVertex_path hp (x:=x)
    (fun i _ eq => newVertex ⟨_, eq⟩) (by simpa [cycleIndex_zero] using arc)
  rwa [show n-1+1 = n by omega] at extend

theorem outside_independent {V : Type} {G : Digraph V} {n k : ℕ} [NeZero n]
    (len : n = 2*k-1) (hk : 2 ≤ k) (oriented : IsOriented G)
    (noPath : ¬ HasDirectedPathOfLength G (2*k))
    (connected : ∀ T : Set V, T.Nonempty →
      (∀ u ∈ T, ∀ v, G.Adj u v → v ∈ T) → T = Set.univ)
    {p : Fin n → V} (injective : Function.Injective p)
    (cycleArcs : ∀ j, G.Adj (p j) (p (j+1)))
    (x y : V) (hx : x ∉ Set.range p) (hy : y ∉ Set.range p) : ¬ G.Adj x y := by
  intro arc
  let T : Set V := { v | v ∉ Set.range p ∧ ∃ w, w ∉ Set.range p ∧ G.Adj w v }
  have target : y ∈ T := ⟨hy, x, hx, arc⟩
  have outClosed (v : V) (hv : v ∈ T) (w : V) (edge : G.Adj v w) : w ∈ T := by
    obtain ⟨hvOut, z, hzOut, ez⟩ := hv
    refine ⟨?_, v, hvOut, edge⟩
    rintro ⟨s, rfl⟩
    let f := prependVertex (fun i => p (s + cycleIndex i)) v
    have hf : SimplePath G n f := enter_cycle injective cycleArcs s v hvOut edge
    have hf0 : f 0 = v := by simp [f, prependVertex]
    have fresh (j : ℕ) (_hj : j ≤ n) : f j ≠ z := by
      intro eq
      by_cases zj : j = 0
      · subst j
        rw [hf0] at eq
        subst z
        exact oriented _ _ ez ez
      · apply hzOut
        exact ⟨_, by simpa [f, prependVertex, zj] using eq⟩
    have extend := prependVertex_path hf fresh (by simpa [hf0] using ez)
    exact noPath (simple_path_prefix (by omega) extend)
  have all := connected T ⟨y, target⟩ outClosed
  have e : p 0 ∈ T := all.symm ▸ Set.mem_univ (p 0)
  exact e.1 ⟨0, rfl⟩

/-- Chords of a long cycle must not close a cycle shorter than the prescribed girth. -/
theorem chord_distance {V : Type} (G : Digraph V) {k n : ℕ} [NeZero n] (hk : 2 ≤ k)
    (len : n = 2*k-1) (oriented : IsOriented G)
    (girth : ∀ r, r+1 < k → ¬ HasCycle G r)
    (p : Fin n → V) (injective : Function.Injective p)
    (cycleArcs : ∀ i, G.Adj (p i) (p (i+1)))
    (u v : Fin n) (arc : G.Adj (p u) (p v)) :
    1 ≤ (v-u).val ∧ (v-u).val ≤ k := by
  have neq : v ≠ u := fun h => by subst v; exact oriented _ _ arc arc
  have hpos : 0 < (v-u).val := by
    by_contra! zero
    have e : v-u = 0 := Fin.ext (by simpa using zero)
    exact neq (sub_eq_zero.mp e)
  refine ⟨hpos, ?_⟩
  by_contra! long
  let r := (u-v).val
  have rShort : r < n := (u-v).isLt
  have back : u-v = -(v-u) := by abel
  have rEq : r = n - (v-u).val := by
    dsimp [r]
    rw [back, Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
  have endIndex : cycleIndex r = u-v := by
    apply Fin.ext
    change r % n = r
    exact Nat.mod_eq_of_lt rShort
  have firstIndex : cycleIndex (n := n) 0 = 0 := Fin.ext (by simp [cycleIndex])
  let q := fun (i : ℕ) => p (v + cycleIndex i)
  have closes : G.Adj (q r) (q 0) := by
    dsimp [q]
    convert arc using 2 <;> simp [endIndex, firstIndex]
  exact girth r (by omega) ⟨q, cyclic_run G p injective cycleArcs v rShort, closes⟩

/-- On a cycle of order 2k−1, fewer than k positions can each have k outgoing
arcs if all arcs have forward cyclic distance between 1 and k. -/
theorem cyclic_capacity {k n : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : n = 2*k-1)
    (A : Finset (Fin n)) (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (oriented : ∀ u v, adj u v → ¬ adj v u)
    (lengths : ∀ u v, adj u v → 1 ≤ (v-u).val ∧ (v-u).val ≤ k)
    (degree : ∀ u ∈ A, k ≤ (Finset.univ.filter (adj u)).card) :
    A.card < k := by
  classical
  have fill (u v : Fin n) (hu : u ∈ A) (low : 1 ≤ (v-u).val) (high : (v-u).val ≤ k) :
      adj u v := by
    let distances := (Finset.univ.filter (adj u)).image (fun j => (j-u).val)
    have inj : Function.Injective (fun j : Fin n => (j-u).val) := by
      intro j z eq
      exact sub_left_inj.mp (Fin.ext eq)
    have subset : distances ⊆ Finset.Icc 1 k := by
      intro j hj
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_Icc.mpr (lengths u w (Finset.mem_filter.mp hw).2)
    have eqSet := Finset.eq_of_subset_of_card_le subset (by
      rw [Nat.card_Icc, Nat.add_sub_cancel, Finset.card_image_of_injective _ inj]
      exact degree u hu)
    have hv : (v-u).val ∈ distances := eqSet ▸ Finset.mem_Icc.mpr ⟨low, high⟩
    obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp hv
    obtain rfl : w = v := inj eq
    exact (Finset.mem_filter.mp hw).2
  let d : Fin n := ⟨k, by omega⟩
  have opposite (u : Fin n) (hu : u ∈ A) (hv : u+d ∈ A) : False := by
    have e : u+d-u = d := by abel
    have rev : u-(u+d) = -d := by abel
    have hd : d.val = k := rfl
    have hdn : (-d).val = n-k := by
      rw [Fin.val_neg', hd, Nat.mod_eq_of_lt (by omega)]
    exact oriented u (u+d) (fill u (u+d) hu (by rw [e, hd]; omega) (by rw [e, hd]))
      (fill (u+d) u hv (by rw [rev, hdn]; omega) (by rw [rev, hdn]; omega))
  have contain : A.image (fun u => u+d) ⊆ Aᶜ := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_compl.mpr (fun h => opposite u hu h)
  have cardBound := Finset.card_le_card contain
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h),
    Finset.card_compl, Fintype.card_fin] at cardBound
  omega


theorem independent_remainder_boundary {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {k n : ℕ} [NeZero n] (hk : 2 ≤ k) (len : n = 2*k-1)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (noCycle : ¬ HasCycle G n)
    (p : Fin n → V) (injective : Function.Injective p)
    (cycleArcs : ∀ j, G.Adj (p j) (p (j+1)))
    (outIndependent : ∀ x y, x ∉ Set.range p → y ∉ Set.range p → ¬ G.Adj x y)
    (x : V) (ox : x ∉ Set.range p) : False := by
  classical
  let internal := fun (j : Fin n) => ∀ y, G.Adj (p j) y → y ∈ Set.range p
  let A : Finset (Fin n) := Finset.univ.filter internal
  have pred (j : Fin n) (arc : G.Adj x (p (j+1))) : j ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro y exit
    by_contra oy
    let f := prependVertex (fun i => p ((j+1) + cycleIndex i)) x
    have path : SimplePath G n f := enter_cycle injective cycleArcs (j+1) x ox arc
    have first : f 0 = x := by simp [f, prependVertex]
    have last : f n = p j := by simp [f, prependVertex, show n ≠ 0 by omega, cyclic_end]
    by_cases same : y = x
    · subst y
      exact noCycle ⟨f, path, by simpa [first, last] using exit⟩
    · have fresh (i : ℕ) (_hi : i ≤ n) : f i ≠ y := by
        intro eq
        by_cases iz : i = 0
        · subst i
          exact same ((first.symm.trans eq).symm)
        · apply oy
          exact ⟨_, by simpa [f, prependVertex, iz] using eq⟩
      obtain ⟨q, hq⟩ := extend_simple_path path fresh (by simpa [last] using exit)
      exact noPath (simple_path_prefix (by omega) hq)
  have aMany : k ≤ A.card := by
    have sub : Finset.univ.filter (G.Adj x) ⊆ A.image (fun j => p (j+1)) := by
      intro y hy
      have arc : G.Adj x y := (Finset.mem_filter.mp hy).2
      have inC : y ∈ Set.range p := by
        by_contra oy
        exact outIndependent x y ox oy arc
      obtain ⟨j, rfl⟩ := inC
      refine Finset.mem_image.mpr ⟨j-1, ?_, by simp⟩
      exact pred (j-1) (by simpa using arc)
    exact ((degree x).trans (Finset.card_le_card sub)).trans Finset.card_image_le
  let adj := fun (u v : Fin n) => G.Adj (p u) (p v)
  have inDegree (j : Fin n) (hj : j ∈ A) : k ≤ (Finset.univ.filter (adj j)).card := by
    have closed := (Finset.mem_filter.mp hj).2
    have sub : Finset.univ.filter (G.Adj (p j)) ⊆ (Finset.univ.filter (adj j)).image p := by
      intro y hy
      have arc := (Finset.mem_filter.mp hy).2
      obtain ⟨i, rfl⟩ := closed y arc
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, arc⟩, rfl⟩
    exact ((degree (p j)).trans (Finset.card_le_card sub)).trans Finset.card_image_le
  exact (not_lt_of_ge aMany)
    (cyclic_capacity hk len A adj (fun u v => oriented (p u) (p v))
      (chord_distance G hk len oriented girth p injective cycleArcs) inDegree)


-- The routine density-counting lemma below is from @wchen-ai
-- https://github.com/lefttosolve2/open-math-agents/pull/140174
/-- Every nonempty set closed under outgoing arcs contains at least `2*k+1` vertices. -/
theorem closed_set_card {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ) (hor : IsOriented G) (hk : ∀ v, k ≤ outdegree G v)
    (s : Finset V) (hne : s.Nonempty)
    (closed : ∀ v ∈ s, ∀ w, G.Adj v w → w ∈ s) : 2 * k + 1 ≤ s.card := by
  classical
  let outs (v : V) := s.filter (G.Adj v)
  let ins (v : V) := s.filter (fun w => G.Adj w v)
  have bound (v : V) (hv : v ∈ s) : (outs v).card + (ins v).card + 1 ≤ s.card := by
    have dis : Disjoint (outs v) (ins v) := by
      apply Finset.disjoint_left.mpr
      intro w ho hi
      exact hor v w (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp hi).2
    have sub : outs v ∪ ins v ⊆ s.erase v := by
      intro w hw
      rcases Finset.mem_union.mp hw with ho | hi
      · obtain ⟨hs, ha⟩ := Finset.mem_filter.mp ho
        exact Finset.mem_erase.mpr ⟨fun h => by subst w; exact hor v v ha ha, hs⟩
      · obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_erase.mpr ⟨fun h => by subst w; exact hor v v ha ha, hs⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis] at h
    have he := Finset.card_erase_add_one hv
    omega
  have hsum := Finset.sum_le_sum (s := s) (fun v hv => bound v hv)
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one] at hsum
  have hio : (∑ v ∈ s, (ins v).card) = ∑ v ∈ s, (outs v).card := by
    simp only [ins, outs, Finset.card_filter]
    exact Finset.sum_comm
  rw [hio] at hsum
  have hlo : s.card * k ≤ ∑ v ∈ s, (outs v).card := by
    calc
      s.card * k = ∑ _v ∈ s, k := by simp [smul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v hv
        have eq : outs v = Finset.univ.filter (G.Adj v) := by
          ext w
          simp only [outs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨And.right, fun h => ⟨closed v hv w h, h⟩⟩
        simpa only [eq, outdegree] using hk v
  apply Nat.le_of_mul_le_mul_left _ hne.card_pos
  calc
    s.card * (2 * k + 1) = s.card * k + s.card * k + s.card := by ring
    _ ≤ (∑ v ∈ s, (outs v).card) + (∑ v ∈ s, (outs v).card) + s.card := by omega
    _ ≤ s.card * s.card := hsum

theorem no_cycle_order_2k {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {k r : ℕ} (len : r+1 = 2*k) (oriented : IsOriented G)
    (degree : ∀ v, k ≤ outdegree G v) (noPath : ¬ HasDirectedPathOfLength G (2*k)) :
    ¬ HasCycle G r := by
  classical
  intro cyc
  obtain ⟨p, inj, hp⟩ := cycle_as_fin G cyc
  let image := Finset.univ.image p
  have mem (v : V) : v ∈ image ↔ v ∈ Set.range p := by simp [image]
  have closed (v : V) (hv : v ∈ image) (w : V) (arc : G.Adj v w) : w ∈ image := by
    obtain ⟨j,rfl⟩ := (mem v).mp hv
    by_contra outside
    let q := fun i => p ((j+1) + cycleIndex i)
    have path : SimplePath G r q := cyclic_run G p inj hp (j+1) (by omega)
    have endv : q r = p j := by
      have e := cyclic_end (n := r+1) j
      simpa [q] using congrArg p e
    have fresh : ∀ i ≤ r, q i ≠ w := fun i _ h => outside ((mem w).mpr ⟨_,h⟩)
    obtain ⟨q', hq'⟩ := extend_simple_path path fresh (by simpa [endv] using arc)
    exact noPath (simple_path_prefix (by omega) hq')
  have nonempty : image.Nonempty := ⟨p 0, (mem _).mpr ⟨0,rfl⟩⟩
  have enough := closed_set_card G k oriented degree image nonempty closed
  simp [image, Finset.card_image_of_injective _ inj] at enough
  omega

theorem boundary_connected {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (oriented : IsOriented G)
    (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k → ¬ HasCycle G r)
    (connected : ∀ T : Set V, T.Nonempty →
      (∀ u ∈ T, ∀ v, G.Adj u v → v ∈ T) → T = Set.univ) :
    HasDirectedPathOfLength G (2*k) := by
  classical
  by_contra noPath
  obtain ⟨r, hr, hc⟩ := long_cycle_of_no_long_path G hk degree girth noPath
  have rExact : r+1 = 2*k-1 := by
    by_contra ne
    exact no_cycle_order_2k G (by omega) oriented degree noPath hc
  obtain ⟨p, inj, arcs⟩ := cycle_as_fin G hc
  have existsOutside : ∃ x, x ∉ Set.range p := by
    by_contra! all
    have inj' : Function.Surjective p := fun v => all v
    have eq := Fintype.card_congr (Equiv.ofBijective p ⟨inj,inj'⟩)
    have neq : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
    have large := closed_set_card G k oriented degree Finset.univ neq
      (fun _ _ _ _ => Finset.mem_univ _)
    simp at eq large
    omega
  obtain ⟨x, hx⟩ := existsOutside
  exact independent_remainder_boundary G hk rExact oriented degree girth noPath
    (no_cycle_order_2k G (r:=r+1) (by omega) oriented degree noPath) p inj arcs
    (fun x y hx hy => outside_independent rExact hk oriented noPath connected inj arcs x y hx hy)
    x hx


/-- The exact two-path-degree bound holds in any finite oriented graph of girth ≥ k. -/
theorem boundary {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (oriented : IsOriented G)
    (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k → ¬ HasCycle G r) :
    HasDirectedPathOfLength G (2*k) := by
  classical
  let good (s : Finset V) := s.Nonempty ∧ ∀ u ∈ s, ∀ v, G.Adj u v → v ∈ s
  let choices := Finset.univ.filter good
  have one : choices.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨Finset.univ_nonempty, fun _ _ _ _ => Finset.mem_univ _⟩
  obtain ⟨s, sGood, little⟩ := Finset.exists_min_image choices Finset.card one
  have sClosed := (Finset.mem_filter.mp sGood).2.2
  obtain ⟨z, hz⟩ := (Finset.mem_filter.mp sGood).2.1
  let W := {v // v ∈ s}
  have : Nonempty W := ⟨⟨z, hz⟩⟩
  let H : Digraph W := ⟨fun u v => G.Adj u.val v.val⟩
  have hOr : IsOriented H := fun u v => oriented u.val v.val
  have hDegree (u : W) : k ≤ outdegree H u := by
    have sub : Finset.univ.filter (G.Adj u.val) ⊆
        (Finset.univ.filter (H.Adj u)).image Subtype.val := by
      intro v hv
      have ha : G.Adj u.val v := (Finset.mem_filter.mp hv).2
      exact Finset.mem_image.mpr ⟨⟨v, sClosed u.val u.property v ha⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
    exact ((degree u.val).trans (Finset.card_le_card sub)).trans Finset.card_image_le
  have hGirth (r : ℕ) (hr : r+1 < k) : ¬ HasCycle H r := by
    rintro ⟨q, p, e⟩
    exact girth r hr ⟨fun i => (q i).val,
      ⟨fun i j hi hj same => p.1 i j hi hj (Subtype.ext same), p.2⟩, e⟩
  have hConnected (T : Set W) (nonempty : T.Nonempty)
      (closed : ∀ u ∈ T, ∀ v, H.Adj u v → v ∈ T) : T = Set.univ := by
    let t := s.filter (fun v => ∃ h : v ∈ s, (⟨v,h⟩ : W) ∈ T)
    have memt (v : W) : v.val ∈ t ↔ v ∈ T := by
      rcases v with ⟨v,hv⟩
      simp [t, hv]
    obtain ⟨a, ha⟩ := nonempty
    have tGood : good t := by
      refine ⟨⟨a.val, (memt a).2 ha⟩, ?_⟩
      intro u hu v huv
      have uIn : u ∈ s := (Finset.mem_filter.mp hu).1
      have vIn : v ∈ s := sClosed u uIn v huv
      exact (memt (⟨v,vIn⟩ : W)).2 (closed (⟨u,uIn⟩ : W)
        ((memt (⟨u,uIn⟩ : W)).1 hu) (⟨v,vIn⟩ : W) huv)
    have tq : t = s := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (little t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, tGood⟩))
    ext v
    simp [← memt v, tq, v.property]
  obtain ⟨p, hInj, path⟩ := boundary_connected H hk hOr hDegree hGirth hConnected
  exact ⟨fun i => (p i).val, fun _ _ e => hInj (Subtype.ext e), path⟩

end OMA.ThomasseGirthBoundary

/-! ## Local -/

namespace OMA.ThomasseGirthMinusOne

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary

theorem long_cycle_from_girth {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] {k g : ℕ} (hk : 2 ≤ k)
    (deg : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < g → ¬ HasCycle G r)
    (absent : ¬ HasDirectedPathOfLength G (2*k)) :
    ∃ r, (k+g-1 ≤ r+1 ∧ r+1 ≤ 2*k) ∧ HasCycle G r := by
  classical
  let P := fun n => ∃ q, SimplePath G n q
  have p0 : P 0 := ⟨fun _ => Classical.choice ‹Nonempty V›, by omega, by omega⟩
  let m := Nat.findGreatest P (2*k-1)
  have hm : m ≤ 2*k-1 := Nat.findGreatest_le _
  obtain ⟨q, hq⟩ : P m := Nat.findGreatest_spec (by omega) p0
  have contain (y : V) (arc : G.Adj (q m) y) : ∃ j ≤ m, q j = y := by
    by_contra! fresh
    have ex : P (m+1) := extend_simple_path hq fresh arc
    by_cases small : m+1 ≤ 2*k-1
    · exact (Nat.findGreatest_is_greatest (P := P) (n := 2*k-1) (show m < m + 1 by omega) small) ex
    · obtain ⟨q', hq'⟩ := ex
      exact absent (simple_path_prefix (by omega) hq')
  have nonemptyN : (Finset.univ.filter (G.Adj (q m))).Nonempty := by
    apply Finset.card_pos.mp
    exact lt_of_lt_of_le (show 0 < k by omega) (deg (q m))
  obtain ⟨y, hy⟩ := nonemptyN
  obtain ⟨j, hj, eq⟩ := contain y (Finset.mem_filter.mp hy).2
  have arcExists : ∃ i, i ≤ m ∧ G.Adj (q m) (q i) := by
    refine ⟨j, hj, ?_⟩
    simpa [eq] using (Finset.mem_filter.mp hy).2
  let a := Nat.find arcExists
  have ha : a ≤ m := (Nat.find_spec arcExists).1
  have haArc : G.Adj (q m) (q a) := (Nat.find_spec arcExists).2
  let allowed := (Finset.range (m+2-g-a)).image (fun i => q (a+i))
  have incl : Finset.univ.filter (G.Adj (q m)) ⊆ allowed := by
    intro v hv
    have arc := (Finset.mem_filter.mp hv).2
    obtain ⟨i, hi, eq⟩ := contain v arc
    rw [← eq] at arc
    have amin : a ≤ i := Nat.find_min' arcExists ⟨hi, arc⟩
    have old : g ≤ m-i+1 := by
      by_contra! short
      exact girth _ short (suffix_cycle hq hi arc)
    exact Finset.mem_image.mpr ⟨i-a, Finset.mem_range.mpr (by omega), by simpa [show a+(i-a)=i by omega] using eq⟩
  have many := (deg (q m)).trans (Finset.card_le_card incl)
  have cap : allowed.card ≤ m+2-g-a := by
    unfold allowed
    simpa using Finset.card_image_le (s:=Finset.range (m+2-g-a)) (f:=fun i => q (a+i))
  exact ⟨m-a, ⟨by omega, by omega⟩, suffix_cycle hq ha haArc⟩

theorem chord_distance_general {V : Type} (G : Digraph V) {g n : ℕ} [NeZero n]
    (oriented : IsOriented G)
    (girth : ∀ r, r+1 < g → ¬ HasCycle G r)
    (p : Fin n → V) (injective : Function.Injective p)
    (cycleArcs : ∀ i, G.Adj (p i) (p (i+1)))
    (u v : Fin n) (arc : G.Adj (p u) (p v)) :
    1 ≤ (v-u).val ∧ (v-u).val ≤ n+1-g := by
  have neq : v ≠ u := fun h => by subst v; exact oriented _ _ arc arc
  have hpos : 0 < (v-u).val := by
    by_contra! zero
    have e : v-u = 0 := Fin.ext (by simpa using zero)
    exact neq (sub_eq_zero.mp e)
  refine ⟨hpos, ?_⟩
  by_contra! long
  let r := (u-v).val
  have rShort : r < n := (u-v).isLt
  have back : u-v = -(v-u) := by abel
  have rEq : r = n - (v-u).val := by
    dsimp [r]
    rw [back, Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
  have endIndex : cycleIndex r = u-v := by
    apply Fin.ext
    change r % n = r
    exact Nat.mod_eq_of_lt rShort
  have firstIndex : cycleIndex (n := n) 0 = 0 := Fin.ext (by simp [cycleIndex])
  let q := fun (i : ℕ) => p (v + cycleIndex i)
  have closes : G.Adj (q r) (q 0) := by
    dsimp [q]
    convert arc using 2 <;> simp [endIndex, firstIndex]
  exact girth r (by omega) ⟨q, cyclic_run G p injective cycleArcs v rShort, closes⟩

theorem cycle_displacement {n : ℕ} [NeZero n] (z : Fin n) :
    cycleIndex z.val = z := Fin.ext (Nat.mod_eq_of_lt z.isLt)

theorem cycleIndex_val {n j : ℕ} [NeZero n] (h : j < n) :
    (cycleIndex (n:=n) j).val = j := Nat.mod_eq_of_lt h

theorem cycleIndex_sub {n : ℕ} [NeZero n] {a b : ℕ} (hab : b ≤ a) :
    cycleIndex (n:=n) (a-b) = cycleIndex a - cycleIndex b := by
  apply Fin.ext
  have h0 := Nat.sub_add_cancel hab
  have h1 := Nat.add_mod (a-b) b n
  have hi : (cycleIndex (n:=n) (a-b) + cycleIndex b) = cycleIndex a := by
    apply Fin.ext
    simpa only [cycleIndex,Fin.val_add,h0] using h1.symm
  exact congrArg Fin.val (eq_sub_of_add_eq hi)

theorem opposite_distances {n : ℕ} [NeZero n] {u v : Fin n} (different : u ≠ v) :
    (u-v).val + (v-u).val = n := by
  have reverse : u-v = -(v-u) := by abel
  have pos : 0 < (v-u).val := by
    by_contra! none
    have h : v-u = 0 := Fin.ext (by simpa using none)
    exact different (sub_eq_zero.mp h).symm
  have le := (v-u).isLt
  rw [reverse, Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
  omega

/-- If all outneighbors of x lie on the indexed cycle, the index set of those
neighbors has cardinality at least the lower bound on outdegree. -/
theorem card_outneighbors_on_index {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {n k : ℕ} (p : Fin n → V) (x : V)
    (degree : k ≤ outdegree G x) (inside : ∀ y, G.Adj x y → y ∈ Set.range p) :
    k ≤ (Finset.univ.filter (fun i => G.Adj x (p i))).card := by
  classical
  let out := Finset.univ.filter (fun i => G.Adj x (p i))
  have cover : Finset.univ.filter (G.Adj x) ⊆ out.image p := by
    intro y hy
    have arc := (Finset.mem_filter.mp hy).2
    obtain ⟨i,rfl⟩ := inside y arc
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,arc⟩,rfl⟩
  exact (degree.trans (Finset.card_le_card cover)).trans Finset.card_image_le

/-- An interval of k available offsets, when all k must be used, is saturated. -/
theorem saturate_offsets {n k lo hi : ℕ} [NeZero n] (a : Fin n)
    (S : Finset (Fin n)) (many : k ≤ S.card) (cap : hi+1-lo ≤ k)
    (allowed : ∀ b ∈ S, lo ≤ (b-a).val ∧ (b-a).val ≤ hi) :
    ∀ b, b ∈ S ↔ lo ≤ (b-a).val ∧ (b-a).val ≤ hi := by
  classical
  let dist : Fin n → ℕ := fun b => (b-a).val
  have inj : Function.Injective dist := fun _ _ e => sub_left_inj.mp (Fin.ext e)
  have sub : S.image dist ⊆ Finset.Icc lo hi := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_Icc.mpr (allowed b hb)
  have same : S.image dist = Finset.Icc lo hi := Finset.eq_of_subset_of_card_le sub (by
    rw [Nat.card_Icc,Finset.card_image_of_injective _ inj]
    exact cap.trans many)
  intro b
  constructor
  · exact allowed b
  · intro yes
    have hb : dist b ∈ S.image dist := same ▸ Finset.mem_Icc.mpr yes
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hb
    simpa [inj e] using hv

theorem cycle_not_bigger_than_path_bound {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {k r : ℕ} (oriented : IsOriented G)
    (degree : ∀ v, k ≤ outdegree G v) (noPath : ¬ HasDirectedPathOfLength G (2*k))
    (cycle : HasCycle G r) :
    r+1 ≤ 2*k-1 := by
  by_contra! large
  by_cases exactLen : r+1 = 2*k
  · exact no_cycle_order_2k G exactLen oriented degree noPath cycle
  · exact noPath (simple_path_prefix (by omega) cycle.choose_spec.1)

end OMA.ThomasseGirthMinusOne

/-! ## Outside -/

namespace OMA.ThomasseGirthMinusOne
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary

def ForwardConnected {V : Type} (G : Digraph V) : Prop :=
  ∀ T : Set V, T.Nonempty → (∀ u ∈ T, ∀ v, G.Adj u v → v ∈ T) → T = Set.univ

noncomputable def exitIndices {V : Type} {n : ℕ} (G : Digraph V) (p : Fin n → V) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun b => ∃ x, x ∉ Set.range p ∧ G.Adj (p b) x)

theorem mem_exitIndices {V : Type} {n : ℕ} {G : Digraph V} {p : Fin n → V} {b : Fin n} :
    b ∈ exitIndices G p ↔ ∃ x, x ∉ Set.range p ∧ G.Adj (p b) x := by
  classical
  simp [exitIndices]

theorem no_exit_means_inside {V : Type} {n : ℕ} {G : Digraph V} {p : Fin n → V}
    {b : Fin n} (hb : b ∉ exitIndices G p) :
    ∀ x, G.Adj (p b) x → x ∈ Set.range p := by
  intro x arc
  by_contra h
  exact hb (mem_exitIndices.mpr ⟨x,h,arc⟩)

theorem prepend_outside_fresh {V : Type} {n : ℕ} [NeZero n] {p : Fin n → V}
    {start : Fin n} {x y : V} (hy : y ∉ Set.range p) (different : x ≠ y) :
    ∀ i : ℕ, prependVertex (fun j => p (start + cycleIndex j)) x i ≠ y := by
  intro i eq
  by_cases zero : i=0
  · exact different (by simpa [prependVertex,zero] using eq)
  · exact hy ⟨_,by simpa [prependVertex,zero] using eq⟩

theorem cycleAfterOutside {V : Type} {G : Digraph V} {n : ℕ} [NeZero n]
    {p : Fin n → V} (inj : Function.Injective p)
    (cycleArcs : ∀ i, G.Adj (p i) (p (i+1))) {start : Fin n}
    {x y : V} (outX : x ∉ Set.range p) (outY : y ∉ Set.range p) (ne : y ≠ x)
    (xy : G.Adj x y) (into : G.Adj y (p start)) :
    SimplePath G (n+1) (prependVertex (prependVertex (fun i => p (start+cycleIndex i)) y) x) := by
  have f := enter_cycle inj cycleArcs start y outY into
  exact prependVertex_path f (fun i _ => prepend_outside_fresh outX ne i)
    (by simpa [prependVertex] using xy)

/-- Endpoints of outside two-edge paths form an outgoing-closed set, because
entering a (2k−2)-cycle would complete a forbidden 2k-path. -/
theorem even_no_outside_two_path {V : Type} {G : Digraph V} {n k : ℕ} [NeZero n]
    (len : n = 2*k-2) (hk : 2 ≤ k) (oriented : IsOriented G)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    {p : Fin n → V} (inj : Function.Injective p)
    (cycleArcs : ∀ i, G.Adj (p i) (p (i+1)))
    {x y z : V} (ox : x ∉ Set.range p) (oy : y ∉ Set.range p) (oz : z ∉ Set.range p)
    (different : x ≠ z) (xy : G.Adj x y) (yz : G.Adj y z) : False := by
  let T : Set V := {w | w ∉ Set.range p ∧
    ∃ a b, a ∉ Set.range p ∧ b ∉ Set.range p ∧ a ≠ w ∧ G.Adj a b ∧ G.Adj b w}
  have hz : z ∈ T := ⟨oz,x,y,ox,oy,different,xy,yz⟩
  have closed (v : V) (hv : v ∈ T) (w : V) (vw : G.Adj v w) : w ∈ T := by
    obtain ⟨ov,a,b,oa,ob,nav,ab,bv⟩ := hv
    have bw : b ≠ w := by
      intro same
      subst w
      exact oriented _ _ bv vw
    refine ⟨?_,b,v,ob,ov,bw,bv,vw⟩
    rintro ⟨i,rfl⟩
    let f := prependVertex (fun j => p (i+cycleIndex j)) v
    let g := prependVertex f b
    have path : SimplePath G (n+1) g :=
      cycleAfterOutside inj cycleArcs ob ov (fun h => by subst b; exact oriented _ _ bv bv) bv vw
    have fresh (j : ℕ) (_hj : j ≤ n+1) : g j ≠ a := by
      intro same
      by_cases jzero : j=0
      · have eq : b = a := by simpa [g,f,prependVertex,jzero] using same
        subst b
        exact oriented _ _ ab ab
      · exact prepend_outside_fresh oa nav.symm (j-1) (by simpa [g,f,prependVertex,jzero] using same)
    have big := prependVertex_path path fresh (by simpa [g,prependVertex] using ab)
    exact noPath (simple_path_prefix (by omega) big)
  have eq := connected T ⟨z,hz⟩ closed
  have bad : p 0 ∈ T := eq.symm ▸ Set.mem_univ _
  exact bad.1 ⟨0,rfl⟩

theorem even_many_exits {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {n k : ℕ} [NeZero n] (len : n = 2*k-2) (hk : 4 ≤ k)
    (oriented : IsOriented G) (deg : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-1 → ¬ HasCycle G r)
    (p : Fin n → V) (inj : Function.Injective p)
    (cycleArcs : ∀ i, G.Adj (p i) (p (i+1))) :
    k-1 ≤ (exitIndices G p).card := by
  classical
  let B := exitIndices G p
  let A := Bᶜ
  have fill (i : Fin n) (hi : i ∈ A) (j : Fin n)
      (low : 1 ≤ (j-i).val) (up : (j-i).val ≤ k) : G.Adj (p i) (p j) := by
    let N := Finset.univ.filter (fun u => G.Adj (p i) (p u))
    have mn : k ≤ N.card := card_outneighbors_on_index G p (p i) (deg _)
      (no_exit_means_inside (Finset.mem_compl.mp hi))
    have al (u : Fin n) (hu : u ∈ N) : 1 ≤ (u-i).val ∧ (u-i).val ≤ k := by
      obtain ⟨lower,upper⟩ := chord_distance_general G oriented girth p inj cycleArcs i u
        (Finset.mem_filter.mp hu).2
      exact ⟨lower, by omega⟩
    exact (Finset.mem_filter.mp ((saturate_offsets i N mn (by omega) al j).mpr ⟨low,up⟩)).2
  let d : Fin n := ⟨k-1, by omega⟩
  have dnonzero : d ≠ 0 := by
    intro eq
    have zz := congrArg Fin.val eq
    change k-1 = 0 at zz
    omega
  have opp (i : Fin n) (hi : i ∈ A) : i+d ∈ B := by
    by_contra no
    have ij : i ≠ i+d := by
      intro e
      have h : i+d = i+0 := e.symm.trans (add_zero i).symm
      exact dnonzero (add_left_cancel h)
    have iδ : (i+d-i).val = k-1 := by rw [show i+d-i=d by abel]
    have jδ : (i-(i+d)).val = k-1 := by
      have := opposite_distances ij
      omega
    have out : G.Adj (p i) (p (i+d)) := fill i hi _ (by omega) (by omega)
    have back : G.Adj (p (i+d)) (p i) := fill (i+d) (Finset.mem_compl.mpr no) _ (by omega) (by omega)
    exact oriented _ _ out back
  have incl : A.image (fun i => i+d) ⊆ B := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact opp i hi
  have card := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)] at card
  have eq : B.card + A.card = n := by
    simp [A]
  change k-1 ≤ B.card
  omega

/-- The remainder of a (2k−2)-cycle in a minimal counterexample is independent. -/
theorem even_outside_independent {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {n k : ℕ} [NeZero n] (len : n=2*k-2) (hk : 4 ≤ k)
    (oriented : IsOriented G) (deg : ∀ v, k ≤ outdegree G v)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    (noLonger : ∀ r, n < r+1 → ¬ HasCycle G r)
    {p : Fin n → V} (inj : Function.Injective p)
    (cycleArcs : ∀ i, G.Adj (p i) (p (i+1)))
    (manyExits : k-1 ≤ (exitIndices G p).card)
    {x y : V} (ox : x ∉ Set.range p) (oy : y ∉ Set.range p) :
    ¬ G.Adj x y := by
  classical
  intro xy
  have yOnlyCycle (w : V) (yw : G.Adj y w) : w ∈ Set.range p := by
    by_contra ow
    by_cases h : x = w
    · subst w
      exact oriented _ _ xy yw
    · exact even_no_outside_two_path len (by omega) oriented noPath connected inj cycleArcs ox oy ow h xy yw
  let B := exitIndices G p
  have forbid (b : Fin n) (hb : b ∈ B) (arc : G.Adj y (p (b+1))) : False := by
    obtain ⟨z,oz,exit⟩ := mem_exitIndices.mp hb
    let f := prependVertex (fun i => p ((b+1)+cycleIndex i)) y
    let g := prependVertex f x
    have p1 : SimplePath G n f := enter_cycle inj cycleArcs (b+1) y oy arc
    have yNeX : y ≠ x := fun h => by subst x; exact oriented _ _ xy xy
    have p2 : SimplePath G (n+1) g := cycleAfterOutside inj cycleArcs ox oy yNeX xy arc
    have end1 : f n = p b := by simp [f,prependVertex,show n ≠ 0 by omega,cyclic_end]
    have end2 : g (n+1) = p b := by simpa [g,prependVertex] using end1
    by_cases zx : z=x
    · subst z
      exact noLonger _ (by omega) ⟨g,p2,by simpa [g,prependVertex,end2] using exit⟩
    · by_cases zy : z=y
      · subst z
        exact noLonger _ (by omega) ⟨f,p1,by simpa [f,prependVertex,end1] using exit⟩
      · have fresh (i : ℕ) (_hi : i ≤ n+1) : g i ≠ z := by
          intro e
          by_cases i0 : i=0
          · exact zx (by simpa [g,prependVertex,i0] using e.symm)
          · exact prepend_outside_fresh oz (fun eq => zy eq.symm) (i-1) (by simpa [g,f,prependVertex,i0] using e)
        obtain ⟨q, hq⟩ := extend_simple_path p2 fresh (by simpa [end2] using exit)
        exact noPath (simple_path_prefix (by omega) hq)
  let N := Finset.univ.filter (fun j => G.Adj y (p j))
  have Nbig : k ≤ N.card := card_outneighbors_on_index G p y (deg y) yOnlyCycle
  have dis : Disjoint (B.image (·+1)) N := by
    apply Finset.disjoint_left.mpr
    intro a ha hn
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact forbid b hb (Finset.mem_filter.mp hn).2
  have cnt := Finset.card_le_univ (B.image (·+1) ∪ N)
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h),
    Fintype.card_fin] at cnt
  change k-1 ≤ B.card at manyExits
  omega

end OMA.ThomasseGirthMinusOne

/-! ## Splice -/

namespace OMA.ThomasseGirthMinusOne

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary

/-- Labels for three disjoint intervals of the old cycle, interleaved with the
new vertices in order 2, 1, 0. Old vertex 0 closes the third interval. -/
private def spliceKey (n a b i : ℕ) : Sum ℕ (Fin 3) :=
  if i < b-a then .inl (a+1+i)
  else if i = b-a then .inr 2
  else if i ≤ b then .inl (i-(b-a))
  else if i = b+1 then .inr 1
  else if i ≤ n then .inl (i-1)
  else if i = n+1 then .inl 0
  else .inr 0

private theorem spliceKey_index {n a b i j : ℕ} (ab : a < b) (bn : b < n)
    (hi : spliceKey n a b i = .inl j) :
    j < n := by
  unfold spliceKey at hi
  split_ifs at hi <;> simp_all <;> omega

set_option maxHeartbeats 1100000 in
private theorem spliceKey_injective {n a b i j : ℕ} (ha : 0 < a) (ab : a < b) (bn : b < n)
    (hi : i ≤ n+2) (hj : j ≤ n+2) (eq : spliceKey n a b i = spliceKey n a b j) :
    i = j := by
  unfold spliceKey at eq
  split_ifs at eq <;> simp_all <;> omega

/-- Replacing three cycle edges by two-edge excursions to the next chosen edge's
successor produces one cycle. The selected positions are 0, a, b in that order. -/
theorem triple_splice {V : Type} (G : Digraph V) {n a b : ℕ} [NeZero n]
    (ha : 0 < a) (ab : a < b) (bn : b < n)
    (p : Fin n → V) (inj : Function.Injective p)
    (cyc : ∀ i, G.Adj (p i) (p (i+1)))
    (x : Fin 3 → V) (xinj : Function.Injective x)
    (outside : ∀ j, x j ∉ Set.range p)
    (arc0 : G.Adj (p 0) (x 0))
    (arc1 : G.Adj (p (cycleIndex a)) (x 1))
    (arc2 : G.Adj (p (cycleIndex b)) (x 2))
    (ret0 : G.Adj (x 0) (p (cycleIndex (a+1))))
    (ret1 : G.Adj (x 1) (p (cycleIndex (b+1))))
    (ret2 : G.Adj (x 2) (p (cycleIndex 1))) :
    HasCycle G (n+2) := by
  let read : Sum ℕ (Fin 3) → V := Sum.elim (fun z => p (cycleIndex z)) x
  let q : ℕ → V := fun i => read (spliceKey n a b i)
  have hq (i j : ℕ) (hi : i ≤ n+2) (hj : j ≤ n+2) (eq : q i = q j) : i = j := by
    apply spliceKey_injective ha ab bn hi hj
    change read (spliceKey n a b i) = read (spliceKey n a b j) at eq
    cases ei : spliceKey n a b i with
    | inl s =>
      cases ej : spliceKey n a b j with
      | inl t =>
        rw [ei,ej] at eq
        have se := Nat.mod_eq_of_lt (spliceKey_index ab bn ei)
        have te := Nat.mod_eq_of_lt (spliceKey_index ab bn ej)
        have e := congrArg Fin.val (inj eq)
        change s % n = t % n at e
        rw [se,te] at e
        exact congrArg Sum.inl e
      | inr t =>
        rw [ei,ej] at eq
        exact False.elim (outside t ⟨_, eq⟩)
    | inr s =>
      cases ej : spliceKey n a b j with
      | inl t =>
        rw [ei,ej] at eq
        exact False.elim (outside s ⟨_, eq.symm⟩)
      | inr t =>
        rw [ei,ej] at eq
        exact congrArg Sum.inr (xinj eq)
  have qfirst (i : ℕ) (hi : i < b-a) :
      q i = p (cycleIndex (a+1+i)) := by simp [q, read, spliceKey, hi]
  have qx2 : q (b-a) = x 2 := by simp [q, read, spliceKey]
  have qsecond (i : ℕ) (hl : b-a < i) (hi : i ≤ b) :
      q i = p (cycleIndex (i-(b-a))) := by
    simp [q, read, spliceKey, show ¬ i < b-a by omega, show i ≠ b-a by omega, hi]
  have qx1 : q (b+1) = x 1 := by
    simp [q, read, spliceKey, show ¬ b+1 < b-a by omega, show b+1 ≠ b-a by omega]
  have qthird (i : ℕ) (hl : b+1 < i) (hi : i ≤ n) :
      q i = p (cycleIndex (i-1)) := by
    simp [q, read, spliceKey, show ¬ i < b-a by omega, show i ≠ b-a by omega,
      show ¬ i ≤ b by omega, show i ≠ b+1 by omega, hi]
  have qzero : q (n+1) = p 0 := by
    simp [q, read, spliceKey, show ¬ n+1 < b-a by omega, show n+1 ≠ b-a by omega,
      show ¬ n+1 ≤ b by omega, show n ≠ b by omega, cycleIndex_zero]
  have qx0 : q (n+2) = x 0 := by
    simp [q, read, spliceKey, show ¬ n+2 < b-a by omega, show n+2 ≠ b-a by omega,
      show ¬ n+2 ≤ b by omega, show n+2 ≠ b+1 by omega]
  have arc (i : ℕ) (hi : i < n+2) : G.Adj (q i) (q (i+1)) := by
    by_cases h1 : i < b-a
    · rw [qfirst i h1]
      by_cases h2 : i+1 < b-a
      · rw [qfirst (i+1) h2, ← Nat.add_assoc, cycleIndex_succ]
        exact cyc _
      · rw [show i+1 = b-a by omega, qx2, show a+1+i = b by omega]
        exact arc2
    · by_cases h2 : i = b-a
      · rw [h2, qx2, qsecond (b-a+1) (by omega) (by omega),
          show b-a+1-(b-a) = 1 by omega]
        exact ret2
      · by_cases h3 : i ≤ b
        · rw [qsecond i (by omega) h3]
          by_cases h4 : i < b
          · rw [qsecond (i+1) (by omega) (by omega),
              show i+1-(b-a) = i-(b-a)+1 by omega, cycleIndex_succ]
            exact cyc _
          · rw [show i+1 = b+1 by omega, qx1, show i-(b-a) = a by omega]
            exact arc1
        · by_cases h4 : i = b+1
          · rw [h4, qx1]
            by_cases h5 : b+2 ≤ n
            · rw [qthird (b+1+1) (by omega) (by omega),
                show b+1+1-1 = b+1 by omega]
              exact ret1
            · rw [show b+1+1 = n+1 by omega, qzero]
              simpa [show b+1 = n by omega, cycleIndex_order] using ret1
          · by_cases h5 : i < n
            · rw [qthird i (by omega) (by omega), qthird (i+1) (by omega) (by omega),
                show i+1-1 = i-1+1 by omega, cycleIndex_succ]
              exact cyc _
            · by_cases h6 : i = n
              · rw [h6, qthird n (by omega) (by omega), qzero]
                have next : (cycleIndex (n-1) : Fin n) + 1 = 0 := by
                  rw [← cycleIndex_succ, show n-1+1 = n by omega, cycleIndex_order]
                simpa [next] using cyc (cycleIndex (n-1))
              · rw [show i = n+1 by omega, qzero, show n+1+1 = n+2 by omega, qx0]
                exact arc0
  refine ⟨q, ⟨hq, arc⟩, ?_⟩
  rw [qx0, qfirst 0 (by omega), Nat.add_zero]
  exact ret0

end OMA.ThomasseGirthMinusOne

/-! ## Selection -/

namespace OMA.ThomasseGirthMinusOne

open OMA.ThomasseGirthBoundary

/-- With at least k−1 marks on a cycle of length 2k−2, three of the marks
have all clockwise gaps at most k. This version starts at the mark 0. -/
theorem triple_from_zero {k n : ℕ} (hk : 4 ≤ k) (len : n = 2*k-2)
    (S : Finset ℕ) (inside : S ⊆ Finset.range n) (h0 : 0 ∈ S)
    (many : k-1 ≤ S.card) :
    ∃ a b, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ a < b ∧ b < n ∧ a ≤ k ∧ b-a ≤ k ∧ n-b ≤ k := by
  classical
  let L := S.filter (· ≤ k)
  have leftNE : L.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0,Nat.zero_le _⟩⟩
  let a := L.max' leftNE
  have haL := L.max'_mem leftNE
  have ha := (Finset.mem_filter.mp haL).1
  have haUpper := (Finset.mem_filter.mp haL).2
  have aPos : 0 < a := by
    by_contra! az
    have sub : S ⊆ {0} ∪ Finset.Ioo k n := by
      intro x hx
      by_cases small : x ≤ k
      · have cap : x ≤ a := L.le_max' x (Finset.mem_filter.mpr ⟨hx,small⟩)
        exact Finset.mem_union_left _ (by simp [show x=0 by omega])
      · exact Finset.mem_union_right _ (Finset.mem_Ioo.mpr
          ⟨by omega, Finset.mem_range.mp (inside hx)⟩)
    have cnt := (Finset.card_le_card sub).trans (Finset.card_union_le {0} (Finset.Ioo k n))
    rw [Finset.card_singleton,Nat.card_Ioo] at cnt
    omega
  have aLT : a < n := Finset.mem_range.mp (inside ha)
  let U := S.filter (k < ·)
  by_cases nonempty : U.Nonempty
  · let b := U.min' nonempty
    have bInU := U.min'_mem nonempty
    have hb := (Finset.mem_filter.mp bInU).1
    have bAbove := (Finset.mem_filter.mp bInU).2
    have bLT : b < n := Finset.mem_range.mp (inside hb)
    have gap : b-a ≤ k := by
      have dis : Disjoint S (Finset.Ioo a b) := by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        obtain ⟨za,zb⟩ := Finset.mem_Ioo.mp hz'
        by_cases small : z ≤ k
        · have cap : z ≤ a := L.le_max' z (Finset.mem_filter.mpr ⟨hz,small⟩)
          omega
        · have cap : b ≤ z := U.min'_le z (Finset.mem_filter.mpr ⟨hz,by omega⟩)
          omega
      have incl : S ∪ Finset.Ioo a b ⊆ Finset.range n := by
        intro z hz
        rcases Finset.mem_union.mp hz with old | gap
        · exact inside old
        · have hz' := (Finset.mem_Ioo.mp gap).2
          exact Finset.mem_range.mpr (by omega)
      have count := Finset.card_le_card incl
      rw [Finset.card_union_of_disjoint dis, Finset.card_range, Nat.card_Ioo] at count
      omega
    exact ⟨a,b,ha,hb,aPos,by omega,bLT,haUpper,gap,by omega⟩
  · have cap (z : ℕ) (hz : z ∈ S) : z ≤ a := by
      have small : z ≤ k := by
        by_contra! above
        exact nonempty ⟨z, Finset.mem_filter.mpr ⟨hz,above⟩⟩
      exact L.le_max' z (Finset.mem_filter.mpr ⟨hz,small⟩)
    have count : S.card ≤ a+1 := by
      have incl : S ⊆ Finset.range (a+1) := fun z hz =>
        Finset.mem_range.mpr (by have := cap z hz; omega)
      exact (Finset.card_le_card incl).trans_eq (Finset.card_range _)
    let endpoints : Finset ℕ := {0,a}
    have small : endpoints.card < S.card := by
      have bound : endpoints.card ≤ 2 := by
        simpa [endpoints] using Finset.card_insert_le 0 ({a} : Finset ℕ)
      omega
    obtain ⟨z,hz,hFresh⟩ := Finset.exists_mem_notMem_of_card_lt_card small
    have zNe0 : z ≠ 0 := by
      intro eq
      exact hFresh (by simp [endpoints,eq])
    have zNeA : z ≠ a := by
      intro eq
      exact hFresh (by simp [endpoints,eq])
    have zCap := cap z hz
    exact ⟨z,a,hz,ha,by omega,by omega,aLT,by omega,by omega,by omega⟩

/-- Rotate a dense marked set to an arbitrary chosen mark and select the other
two cut positions. The offsets are natural numbers less than the cycle order. -/
theorem triple_on_cycle {k n : ℕ} [NeZero n] (hk : 4 ≤ k) (len : n = 2*k-2)
    (B : Finset (Fin n)) (many : k-1 ≤ B.card) :
    ∃ (origin : Fin n) (a b : ℕ), origin ∈ B ∧ origin+cycleIndex a ∈ B ∧
      origin+cycleIndex b ∈ B ∧ 0 < a ∧ a < b ∧ b < n ∧ a ≤ k ∧ b-a ≤ k ∧ n-b ≤ k := by
  classical
  obtain ⟨o,ho⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  let S := B.image (fun v => (v-o).val)
  have fnInj : Function.Injective (fun v : Fin n => (v-o).val) :=
    fun _ _ eq => sub_left_inj.mp (Fin.ext eq)
  have many' : k-1 ≤ S.card := by
    simpa [S, Finset.card_image_of_injective _ fnInj] using many
  have h0 : 0 ∈ S := Finset.mem_image.mpr ⟨o,ho,by simp⟩
  have inside : S ⊆ Finset.range n := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (v-o).isLt
  obtain ⟨a,b,ha,hb,hpos,hord,hlt,ak,gap,ngap⟩ := triple_from_zero hk len S inside h0 many'
  have mem (z : ℕ) (hz : z ∈ S) (lim : z < n) : o + cycleIndex z ∈ B := by
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hz
    have matchIdx : cycleIndex z = v-o := Fin.ext (by
      simp [cycleIndex, Nat.mod_eq_of_lt lim, e])
    simpa [matchIdx,add_comm] using hv
  exact ⟨o,a,b,ho,mem a ha (by omega),mem b hb hlt,hpos,hord,hlt,ak,gap,ngap⟩

end OMA.ThomasseGirthMinusOne

/-! ## Even -/

namespace OMA.ThomasseGirthMinusOne
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary

theorem cycleIndex_one {n : ℕ} [NeZero n] : cycleIndex (n:=n) 1 = 1 := Fin.ext rfl

/-- Returning from an outside vertex to a sufficiently close predecessor of
the exit would close a short cycle. -/
theorem attachment_distance_bound {V : Type} (G : Digraph V) {g n : ℕ}
    [NeZero n] {p : Fin n → V} (inj : Function.Injective p)
    (cycleArcs : ∀ i, G.Adj (p i) (p (i+1)))
    (girth : ∀ r, r+1 < g → ¬ HasCycle G r)
    {b j : Fin n} {x : V} (outside : x ∉ Set.range p)
    (exit : G.Adj (p b) x) (back : G.Adj x (p j)) :
    g ≤ (b-j).val + 2 := by
  by_contra! small
  let r := (b-j).val
  let f := fun i => p (j+cycleIndex i)
  have path : SimplePath G r f := cyclic_run G p inj cycleArcs j (b-j).isLt
  have f0 : f 0 = p j := by simp [f,cycleIndex_zero]
  have fr : f r = p b := by simp [f,r,cycle_displacement]
  have big := prependVertex_path path (x:=x) (fun i _ same => outside ⟨_,same⟩)
    (by simpa [f0] using back)
  have closes : G.Adj (prependVertex f x (r+1)) (prependVertex f x 0) := by
    simpa [prependVertex,fr] using exit
  exact girth (r+1) (by omega) ⟨_,big,closes⟩

/-- At circumference 2k−2 the k outneighbors of an independent outside vertex
are exactly offsets 2,…,k+1 after its predecessor on the cycle. -/
theorem even_attachment {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {k n : ℕ} [NeZero n] (hk : 4 ≤ k) (len : n=2*k-2)
    (oriented : IsOriented G) (girth : ∀ r, r+1 < k-1 → ¬ HasCycle G r)
    (noLonger : ∀ r, n < r+1 → ¬ HasCycle G r)
    {p : Fin n → V} (inj : Function.Injective p)
    (cycleArcs : ∀ i, G.Adj (p i) (p (i+1)))
    {b : Fin n} {x : V} (outside : x ∉ Set.range p) (exit : G.Adj (p b) x)
    (degree : k ≤ outdegree G x) (onlyCycle : ∀ w, G.Adj x w → w ∈ Set.range p) :
    ∀ j : Fin n, G.Adj x (p j) ↔ 2 ≤ (j-b).val ∧ (j-b).val ≤ k+1 := by
  classical
  have notSuccessor : ¬ G.Adj x (p (b+1)) := by
    intro arc
    let f := prependVertex (fun i => p ((b+1)+cycleIndex i)) x
    have pf : SimplePath G n f := enter_cycle inj cycleArcs (b+1) x outside arc
    have closes : G.Adj (f n) (f 0) := by
      simpa [f,prependVertex,show n ≠ 0 by omega,cyclic_end] using exit
    exact noLonger n (by omega) ⟨f,pf,closes⟩
  let N := Finset.univ.filter (fun i => G.Adj x (p i))
  have many : k ≤ N.card := card_outneighbors_on_index G p x degree onlyCycle
  have allowed (j : Fin n) (hj : j ∈ N) : 2 ≤ (j-b).val ∧ (j-b).val ≤ k+1 := by
    have edge := (Finset.mem_filter.mp hj).2
    have neq : j ≠ b := fun h => by subst j; exact oriented _ _ exit edge
    have nonzero : (j-b).val ≠ 0 := by
      intro z
      exact neq (sub_eq_zero.mp (Fin.ext (by simpa using z)))
    have nonone : (j-b).val ≠ 1 := by
      intro h
      have eq : j-b = 1 := Fin.ext (by rw [h,Fin.val_one',Nat.mod_eq_of_lt (by omega)])
      have e : j = b+1 := by
        calc
          j = (j-b)+b := (sub_add_cancel j b).symm
          _ = b+1 := by rw [eq,add_comm]
      exact notSuccessor (e ▸ edge)
    have minBack := attachment_distance_bound G inj cycleArcs girth outside exit edge
    have counts := opposite_distances neq
    exact ⟨by omega,by omega⟩
  intro j
  simpa [N] using (saturate_offsets b N many (by omega) allowed j)

/-- Saturated offset intervals at two distinct exit points cannot both
describe the same outneighborhood. -/
theorem even_attachment_unique {V : Type} {n k : ℕ} [NeZero n]
    (hk : 4 ≤ k) (len : n=2*k-2) {p : Fin n → V} {G : Digraph V}
    {x : V} {b b' : Fin n}
    (one : ∀ j, G.Adj x (p j) ↔ 2 ≤ (j-b).val ∧ (j-b).val ≤ k+1)
    (two : ∀ j, G.Adj x (p j) ↔ 2 ≤ (j-b').val ∧ (j-b').val ≤ k+1) :
    b = b' := by
  let u := b+cycleIndex 2
  have twoIdx : (cycleIndex (n:=n) 2).val = 2 := cycleIndex_val (by omega)
  have δ : u-b = cycleIndex 2 := by dsimp [u]; abel
  have edge : G.Adj x (p u) := (one u).mpr (by rw [δ,twoIdx]; omega)
  obtain ⟨lower,upper⟩ := (two u).mp edge
  have dva : (u-b').val = 2 := by
    by_contra! ne
    let v := u-1
    have vv : v-b' = u-b'-1 := by dsimp [v]; abel
    have oneVal : (1 : Fin n).val = 1 := by rw [← cycleIndex_one,cycleIndex_val (by omega)]
    have canSub : (1 : Fin n) ≤ u-b' := by
      change (1 : Fin n).val ≤ (u-b').val
      omega
    have vδ : (v-b').val = (u-b').val-1 := by rw [vv,Fin.sub_val_of_le canSub,oneVal]
    have vedge : G.Adj x (p v) := (two v).mpr (by rw [vδ]; omega)
    have vpred : v = b+1 := by
      dsimp [v,u]
      rw [show 2=1+1 by decide,cycleIndex_succ,cycleIndex_one]
      abel
    have contra := ((one v).mp vedge).1
    rw [vpred,show b+1-b=1 by abel,oneVal] at contra
    omega
  have eq : u-b' = u-b := Fin.ext (by rw [δ,twoIdx,dva])
  exact (sub_right_inj.mp eq).symm

/-- Full circumferential case c=2k−2, assuming no longer cycle and no desired path. -/
theorem even_circumference_impossible {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {n k : ℕ} [NeZero n] (hk : 4 ≤ k) (len : n=2*k-2)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-1 → ¬ HasCycle G r)
    (noLonger : ∀ r, n < r+1 → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    (p : Fin n → V) (inj : Function.Injective p)
    (cycleArcs : ∀ i, G.Adj (p i) (p (i+1))) : False := by
  classical
  let B := exitIndices G p
  have many : k-1 ≤ B.card := even_many_exits G len hk oriented degree girth p inj cycleArcs
  have independent {x y : V} (ox : x ∉ Set.range p) (oy : y ∉ Set.range p) : ¬ G.Adj x y :=
    even_outside_independent G len hk oriented degree noPath connected noLonger inj cycleArcs many ox oy
  have attach {b : Fin n} {x : V} (ox : x ∉ Set.range p) (arc : G.Adj (p b) x) :=
    even_attachment G hk len oriented girth noLonger inj cycleArcs ox arc (degree x)
      (fun y a => by by_contra oy; exact independent ox oy a)
  obtain ⟨o,a,b,ho,ha,hb,a0,ab,bn,ag,gap,endgap⟩ := triple_on_cycle hk len B many
  let pts : Fin 3 → Fin n := ![o,o+cycleIndex a,o+cycleIndex b]
  have allB (j : Fin 3) : pts j ∈ B := by
    fin_cases j
    · exact ho
    · exact ha
    · exact hb
  choose x out edge using fun j => (mem_exitIndices.mp (allB j))
  have idxA : (cycleIndex (n:=n) a).val = a := cycleIndex_val (by omega)
  have idxB : (cycleIndex (n:=n) b).val = b := cycleIndex_val bn
  have oA : o ≠ o+cycleIndex a := by
    intro eq
    have c : o+0 = o+cycleIndex a := by simpa using eq
    have := congrArg Fin.val (add_left_cancel c)
    rw [Fin.val_zero,idxA] at this
    omega
  have oB : o ≠ o+cycleIndex b := by
    intro eq
    have c : o+0 = o+cycleIndex b := by simpa using eq
    have := congrArg Fin.val (add_left_cancel c)
    rw [Fin.val_zero,idxB] at this
    omega
  have abNe : o+cycleIndex a ≠ o+cycleIndex b := by
    intro eq
    have val := congrArg Fin.val (add_left_cancel eq)
    rw [idxA,idxB] at val
    omega
  have ptsInj : Function.Injective pts := by
    intro i j eq
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact False.elim (by
      first | exact oA eq | exact oB eq | exact abNe eq |
        exact oA eq.symm | exact oB eq.symm | exact abNe eq.symm)
  have xInj : Function.Injective x := by
    intro i j eq
    apply ptsInj
    have h := attach (out i) (edge i)
    have h' := attach (out j) (edge j)
    rw [← eq] at h'
    exact even_attachment_unique hk len h h'
  let pp := fun (i : Fin n) => p (o+i)
  have ppInj : Function.Injective pp := fun _ _ eq => add_left_cancel (inj eq)
  have ppCyc (i : Fin n) : G.Adj (pp i) (pp (i+1)) := by
    simpa [pp,add_assoc] using cycleArcs (o+i)
  have ppOut (j : Fin 3) : x j ∉ Set.range pp :=
    fun ⟨i,h⟩ => out j ⟨o+i,h⟩
  have ret0 : G.Adj (x 0) (pp (cycleIndex (a+1))) := by
    apply (attach (out 0) (edge 0) _).mpr
    change 2 ≤ (o+cycleIndex (a+1)-o).val ∧
      (o+cycleIndex (a+1)-o).val ≤ k+1
    rw [show o+cycleIndex (a+1)-o=cycleIndex (a+1) by abel,cycleIndex_val (by omega)]
    omega
  have ret1 : G.Adj (x 1) (pp (cycleIndex (b+1))) := by
    apply (attach (out 1) (edge 1) _).mpr
    change 2 ≤ (o+cycleIndex (b+1)-(o+cycleIndex a)).val ∧
      (o+cycleIndex (b+1)-(o+cycleIndex a)).val ≤ k+1
    have e : o+cycleIndex (b+1)-(o+cycleIndex a)=cycleIndex (b+1-a) := by
      rw [cycleIndex_sub (by omega : a ≤ b+1)]
      abel
    rw [e,cycleIndex_val (by omega)]
    omega
  have ret2 : G.Adj (x 2) (pp (cycleIndex 1)) := by
    apply (attach (out 2) (edge 2) _).mpr
    change 2 ≤ (o+cycleIndex 1-(o+cycleIndex b)).val ∧
      (o+cycleIndex 1-(o+cycleIndex b)).val ≤ k+1
    have e : o+cycleIndex 1-(o+cycleIndex b)=cycleIndex 1-cycleIndex b := by abel
    have rev : (cycleIndex b-cycleIndex (n:=n) 1).val=b-1 := by
      rw [← cycleIndex_sub (by omega : 1 ≤ b),cycleIndex_val (by omega)]
    have neq : cycleIndex (n:=n) 1 ≠ cycleIndex b := by
      intro eq
      have hv := congrArg Fin.val eq
      rw [cycleIndex_val (by omega),idxB] at hv
      omega
    have twos := opposite_distances neq
    rw [e]
    omega
  exact noLonger (n+2) (by omega) (triple_splice G a0 ab bn pp ppInj ppCyc x xInj ppOut
    (by simpa [pp,pts] using edge 0) (edge 1) (edge 2) ret0 ret1 ret2)

end OMA.ThomasseGirthMinusOne

/-! ## OddCounts -/

namespace OMA.ThomasseGirthMinusOne
open OMA.ThomasseGirthBoundary

/-- Count pairs with first coordinate in A and with second coordinate at an
offset in the given interval. -/
theorem offset_pairs_card {n lo hi : ℕ} [NeZero n] (below : hi < n)
    (A : Finset (Fin n)) :
    ((A.product Finset.univ).filter (fun z => lo ≤ (z.2-z.1).val ∧
        (z.2-z.1).val ≤ hi)).card = A.card * (hi+1-lo) := by
  classical
  let Z : Finset (Fin n × ℕ) := A.product (Finset.Icc lo hi)
  have zz : Z.card = A.card*(hi+1-lo) := by simp [Z]
  rw [← zz]
  symm
  apply Finset.card_nbij (fun (z : Fin n × ℕ) => (z.1,z.1+cycleIndex z.2))
  · intro z hz
    have h := Finset.mem_product.mp hz
    have hm := Finset.mem_Icc.mp h.2
    have hv : (cycleIndex (n:=n) z.2).val = z.2 := cycleIndex_val (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1,Finset.mem_univ _⟩,
      by simpa [add_comm,hv] using hm⟩
  · intro z hz w hw eq
    have hb := (Finset.mem_Icc.mp (Finset.mem_product.mp hz).2).2
    have hc := (Finset.mem_Icc.mp (Finset.mem_product.mp hw).2).2
    have same := congrArg Prod.fst eq
    have l := congrArg Prod.snd eq
    change z.1+cycleIndex z.2 = w.1+cycleIndex w.2 at l
    rw [same] at l
    have d := congrArg Fin.val (add_left_cancel l)
    rw [cycleIndex_val (by omega),cycleIndex_val (by omega)] at d
    exact Prod.ext same d
  · intro z hz
    have hh := Finset.mem_filter.mp hz
    have h := (Finset.mem_product.mp hh.1).1
    exact ⟨(z.1,(z.2-z.1).val), Finset.mem_product.mpr ⟨h,Finset.mem_Icc.mpr hh.2⟩,
      Prod.ext rfl (by simp [cycle_displacement])⟩

theorem forward_interval_card {n lo hi : ℕ} [NeZero n] (below : hi < n)
    (u : Fin n) :
    (Finset.univ.filter (fun j : Fin n => lo ≤ (j-u).val ∧ (j-u).val ≤ hi)).card =
      hi+1-lo := by
  have pair := offset_pairs_card (lo:=lo) below ({u}:Finset (Fin n))
  rw [Finset.card_singleton,one_mul] at pair
  let S := Finset.univ.filter (fun j : Fin n => lo ≤ (j-u).val ∧ (j-u).val ≤ hi)
  have e : (({u} : Finset (Fin n)).product Finset.univ).filter (fun z : Fin n × Fin n =>
      lo ≤ (z.2-z.1).val ∧ (z.2-z.1).val ≤ hi) = S.image (fun j => (u,j)) := by
    ext z
    rcases z with ⟨a,b⟩
    constructor
    · intro hz
      obtain ⟨h,m⟩ := Finset.mem_filter.mp hz
      obtain rfl : a = u := Finset.mem_singleton.mp (Finset.mem_product.mp h).1
      exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩,rfl⟩
    · intro hz
      obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hz
      have ea : u = a := congrArg Prod.fst e
      have eb : j = b := congrArg Prod.snd e
      subst a
      subst b
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_univ _⟩,
        (Finset.mem_filter.mp hj).2⟩
  rw [e,Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)] at pair
  exact pair

theorem short_back_card {n m : ℕ} [NeZero n] (cap : m ≤ n) (u : Fin n) :
    (Finset.univ.filter (fun j : Fin n => (u-j).val < m)).card = m := by
  classical
  let S := (Finset.univ : Finset (Fin m)).image (fun z => u-cycleIndex z.val)
  have eq : Finset.univ.filter (fun j : Fin n => (u-j).val < m) = S := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,S,Finset.mem_image]
    constructor
    · intro h
      refine ⟨⟨(u-j).val,h⟩,?_⟩
      simp [cycle_displacement]
    · rintro ⟨z,rfl⟩
      simp [cycleIndex_val (z.isLt.trans_le cap)]
  rw [eq,Finset.card_image_of_injective,Finset.card_univ,Fintype.card_fin]
  intro a b same
  apply Fin.ext
  have matchIdx := congrArg Fin.val (sub_right_inj.mp same)
  rw [cycleIndex_val (a.isLt.trans_le cap),cycleIndex_val (b.isLt.trans_le cap)] at matchIdx
  exact matchIdx

/-- Arc count in the oriented relation restricted to a finite set. -/
theorem oriented_sum_bound {V : Type} (s : Finset V) (rel : V → V → Prop)
    [DecidableRel rel] (oriented : ∀ x y, rel x y → ¬ rel y x) :
    (∑ v ∈ s, (s.filter (rel v)).card) + (∑ v ∈ s, (s.filter (rel v)).card)
      + s.card ≤ s.card*s.card := by
  classical
  let outs (v : V) := s.filter (rel v)
  let ins (v : V) := s.filter (fun w => rel w v)
  have bound (v : V) (hv : v ∈ s) : (outs v).card + (ins v).card + 1 ≤ s.card := by
    have dis : Disjoint (outs v) (ins v) := Finset.disjoint_left.mpr (fun w ho hi =>
      oriented v w (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp hi).2)
    have sub : outs v ∪ ins v ⊆ s.erase v := by
      intro w hw
      rcases Finset.mem_union.mp hw with ho | hi
      · obtain ⟨hs,ha⟩ := Finset.mem_filter.mp ho
        exact Finset.mem_erase.mpr ⟨fun h => by subst w; exact oriented v v ha ha,hs⟩
      · obtain ⟨hs,ha⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_erase.mpr ⟨fun h => by subst w; exact oriented v v ha ha,hs⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis] at h
    have he := Finset.card_erase_add_one hv
    omega
  have sum := Finset.sum_le_sum (s := s) bound
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one] at sum
  have reverse : (∑ v ∈ s, (ins v).card) = ∑ v ∈ s, (outs v).card := by
    simp only [ins,outs,Finset.card_filter]
    exact Finset.sum_comm
  rw [reverse] at sum
  exact sum

/-- If every row lacks at most two positions in an oriented relation, there
are at most three positions. -/
theorem near_row_bound {V : Type} (s : Finset V) (rel : V → V → Prop)
    [DecidableRel rel] (oriented : ∀ x y, rel x y→¬rel y x)
    (row : ∀ v ∈ s, s.card ≤ (s.filter (rel v)).card+2) :
    s.card ≤ 3 := by
  have hs := oriented_sum_bound s rel oriented
  have hr := Finset.sum_le_sum (s:=s) row
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hr
  by_contra! large
  have := Nat.mul_lt_mul_of_pos_left large (show 0 < s.card by omega)
  omega

end OMA.ThomasseGirthMinusOne

/-! ## OddIncidence -/

namespace OMA.ThomasseGirthMinusOne
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary

theorem odd_successors_forbidden {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {n k : ℕ} [NeZero n] (len : n=2*k-1) (hk : 2 ≤ k)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (noPath : ¬ HasDirectedPathOfLength G (2*k))
    {p : Fin n → V} (inj : Function.Injective p)
    (cycles : ∀ i, G.Adj (p i) (p (i+1)))
    {x : V} (outside : x ∉ Set.range p) {b : Fin n} (hb : b ∈ exitIndices G p) :
    ¬ G.Adj x (p (b+1)) := by
  intro arc
  obtain ⟨z,oz,exit⟩ := mem_exitIndices.mp hb
  let f := prependVertex (fun i => p ((b+1)+cycleIndex i)) x
  have path : SimplePath G n f := enter_cycle inj cycles (b+1) x outside arc
  have last : f n = p b := by simp [f,prependVertex,show n ≠ 0 by omega,cyclic_end]
  by_cases same : z=x
  · subst z
    exact no_cycle_order_2k G (r:=n) (by omega) oriented degree noPath
      ⟨f,path,by simpa [f,prependVertex,last] using exit⟩
  · obtain ⟨r,pr⟩ := extend_simple_path path
      (fun j _ => prepend_outside_fresh oz (fun e => same e.symm) j) (by simpa [last] using exit)
    exact noPath (simple_path_prefix (by omega) pr)

/-- Positive short backward distances on the odd cycle. -/
abbrev nearBack {n : ℕ} (k : ℕ) (b a : Fin n) : Prop :=
  1 ≤ (b-a).val ∧ (b-a).val ≤ k-3

theorem nearBack_oriented {k n : ℕ} [NeZero n] (len : n=2*k-1) :
    ∀ a b : Fin n, nearBack k a b → ¬ nearBack k b a := by
  intro a b ab ba
  have neq : a ≠ b := by
    intro h
    subst b
    simp [nearBack] at ab
  have sum := opposite_distances neq
  rcases ab with ⟨a1,a2⟩
  rcases ba with ⟨b1,b2⟩
  omega

theorem succ_back_distance {n : ℕ} [NeZero n] {a b : Fin n} (one : 1 < n)
    (different : a ≠ b) : (a-(b+1)).val = (a-b).val-1 := by
  have pos : 0 < (a-b).val := by
    by_contra! hz
    exact different (sub_eq_zero.mp (Fin.ext (by simpa using hz)))
  have val : (1 : Fin n).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt one]
  have enough : (1 : Fin n) ≤ a-b := by change (1 : Fin n).val ≤ (a-b).val; omega
  rw [show a-(b+1)=a-b-1 by abel,Fin.sub_val_of_le enough,val]

/-- Each exit point on an odd maximal cycle has at most one other exit whose
backward distance from it is not short. -/
theorem odd_near_row {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {k n : ℕ} [NeZero n] (hk : 4 ≤ k) (len : n=2*k-1)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-1 → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    {p : Fin n → V} (inj : Function.Injective p)
    (cyc : ∀ i, G.Adj (p i) (p (i+1))) (b : Fin n) (hb : b ∈ exitIndices G p) :
    (exitIndices G p).card ≤ ((exitIndices G p).filter (nearBack k b)).card+2 := by
  classical
  let B := exitIndices G p
  obtain ⟨x,ox,exit⟩ := mem_exitIndices.mp hb
  have only (y : V) (xy : G.Adj x y) : y ∈ Set.range p := by
    by_contra oy
    exact outside_independent len (by omega) oriented noPath connected inj cyc x y ox oy xy
  let N := Finset.univ.filter (fun i => G.Adj x (p i))
  have many : k ≤ N.card := card_outneighbors_on_index G p x (degree x) only
  have succForbid (z : Fin n) (hz : z ∈ B) : ¬ G.Adj x (p (z+1)) :=
    odd_successors_forbidden G len (by omega) oriented degree noPath inj cyc ox hz
  let I := Finset.univ.filter (fun j : Fin n => (b-j).val < k-3)
  let bad := B.filter (fun j => j ≠ b ∧ ¬ nearBack k b j)
  let shift : Fin n → Fin n := (·+1)
  have shiftInj : Function.Injective shift := fun _ _ h => add_right_cancel h
  have iCard : I.card = k-3 := short_back_card (by omega) b
  have shiftOne : (shift b - b).val = 1 := by
    change (b+1-b).val = 1
    rw [show b+1-b=1 by abel,Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have neq : b ≠ shift b := by
    intro e
    rw [← e,sub_self] at shiftOne
    simp at shiftOne
  have oneDist : (b-shift b).val = n-1 := by
    have sum := opposite_distances neq
    omega
  have slot : shift b ∉ I := by
    intro hb
    have con := (Finset.mem_filter.mp hb).2
    omega
  have badAway (z : Fin n) (hz : z ∈ bad) : shift z ∉ I := by
    rintro h
    have key := (Finset.mem_filter.mp hz).2
    have front := (Finset.mem_filter.mp h).2
    change (b-(z+1)).val < k-3 at front
    rw [succ_back_distance (by omega) key.1.symm] at front
    have pos : 1 ≤ (b-z).val := by
      by_contra! neg
      exact key.1 (sub_eq_zero.mp (Fin.ext (by simpa using neg))).symm
    exact key.2 ⟨pos,by omega⟩
  let extra := {shift b} ∪ bad.image shift
  have extraDis : Disjoint ({shift b} : Finset (Fin n)) (bad.image shift) := by
    apply Finset.disjoint_left.mpr
    intro z z0 z1
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp z1
    have zEq : z = shift b := Finset.mem_singleton.mp z0
    exact (Finset.mem_filter.mp hj).2.1 (shiftInj (e.trans zEq))
  have extraCard : extra.card = 1+bad.card := by
    unfold extra
    rw [Finset.card_union_of_disjoint extraDis,Finset.card_singleton,Finset.card_image_of_injective _ shiftInj]
  have exI : Disjoint I extra := by
    apply Finset.disjoint_left.mpr
    intro j ji je
    rcases Finset.mem_union.mp je with e | e
    · rw [Finset.mem_singleton.mp e] at ji
      exact slot ji
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp e
      exact badAway a ha ji
  have noN : Disjoint (I ∪ extra) N := by
    apply Finset.disjoint_left.mpr
    intro j je jn
    have edge := (Finset.mem_filter.mp jn).2
    rcases Finset.mem_union.mp je with ji | jextra
    · have short := (Finset.mem_filter.mp ji).2
      have bound := attachment_distance_bound G inj cyc girth ox exit edge
      omega
    · rcases Finset.mem_union.mp jextra with sj | sj
      · rw [Finset.mem_singleton.mp sj] at edge
        exact succForbid b hb edge
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp sj
        exact succForbid a (Finset.mem_filter.mp ha).1 edge
  have limit := Finset.card_le_univ ((I∪extra)∪N)
  rw [Finset.card_union_of_disjoint noN,Finset.card_union_of_disjoint exI,extraCard,iCard,Fintype.card_fin] at limit
  have atMostOne : bad.card ≤ 1 := by omega
  let good := B.filter (nearBack k b)
  have sub : B ⊆ (good∪bad)∪{b} := by
    intro j hj
    by_cases same : j=b
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr same)
    · apply Finset.mem_union_left
      by_cases close : nearBack k b j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,close⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,same,close⟩)
  have upper := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hbnd := Finset.card_union_le good bad
  rw [Finset.card_singleton] at upper
  change B.card ≤ good.card+2
  omega

end OMA.ThomasseGirthMinusOne

/-! ## Conflict -/

namespace OMA.ThomasseGirthMinusOne
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary

/-- Four mutually admissible offsets on a (2k−1)-cycle impose a capacity of
at least ceil(n/3) exceptional tails. Offsets are allowed only in 1,…,k+1
and each nonexceptional tail omits at most one allowed arc. -/
theorem odd_conflict_capacity {n k : ℕ} [NeZero n] (hk : 4 ≤ k) (len : n=2*k-1)
    (B : Finset (Fin n)) (rel : Fin n → Fin n → Prop) [DecidableRel rel]
    (oriented : ∀ u v, rel u v → ¬ rel v u)
    (omissions : ∀ u ∈ Bᶜ, (Finset.univ.filter (fun v : Fin n =>
      (1 ≤ (v-u).val ∧ (v-u).val ≤ k+1) ∧ ¬ rel u v)).card ≤ 1) :
    n ≤ 3*B.card := by
  classical
  let A := Bᶜ
  let clash (u v : Fin n) := k-2 ≤ (v-u).val ∧ (v-u).val ≤ k+1
  have symmetry {u v : Fin n} (h : clash u v) : clash v u := by
    have neq : u ≠ v := by
      intro z
      subst v
      have hm := h.1
      simp at hm
      omega
    have flip := opposite_distances neq
    exact ⟨by have := h.2; omega,by have := h.1; omega⟩
  let Q := (A.product A).filter (fun z => clash z.1 z.2)
  let M := Q.filter (fun z => ¬ rel z.1 z.2)
  have upperM : M.card ≤ A.card := by
    have sameRowsBound : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) := by
      rintro ⟨u,v⟩ huv ⟨uu,w⟩ huw eq
      change u=uu at eq
      subst uu
      have h1 := Finset.mem_filter.mp huv
      have h2 := Finset.mem_filter.mp huw
      have am := (Finset.mem_product.mp (Finset.mem_filter.mp h1.1).1).1
      have dm := (Finset.mem_filter.mp h1.1).2
      have dn := (Finset.mem_filter.mp h2.1).2
      have dv : k-2 ≤ (v-u).val := dm.1
      have dw : k-2 ≤ (w-u).val := dn.1
      have loV : 1 ≤ (v-u).val := by omega
      have loW : 1 ≤ (w-u).val := by omega
      refine Prod.ext ?_ ?_
      · rfl
      · exact (Finset.card_le_one.mp (omissions u am)) v
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨loV,dm.2⟩,h1.2⟩) w
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨loW,dn.2⟩,h2.2⟩)
    have sub : M.image Prod.fst ⊆ A := by
      intro u hu
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1
    have mm := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn sameRowsBound] at mm
    exact mm
  have upperQ : Q.card ≤ 2*A.card := by
    have incl : Q ⊆ M ∪ M.image Prod.swap := by
      rintro ⟨u,v⟩ uv
      by_cases arc : rel u v
      · apply Finset.mem_union_right
        have h := Finset.mem_filter.mp uv
        obtain ⟨hu,hv⟩ := Finset.mem_product.mp h.1
        refine Finset.mem_image.mpr ⟨(v,u),?_,rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv,hu⟩,symmetry h.2⟩,oriented u v arc⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨uv,arc⟩)
    have lim := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
    have image : (M.image Prod.swap).card ≤ M.card := Finset.card_image_le
    omega
  let Full := ((Finset.univ : Finset (Fin n)).product Finset.univ).filter
    (fun z => clash z.1 z.2)
  let Left := (B.product Finset.univ).filter (fun z => clash z.1 z.2)
  let Right := (Finset.univ.product B).filter (fun z => clash z.1 z.2)
  have size₄ : k+1+1-(k-2) = 4 := by omega
  have big : Full.card = n*4 := by
    unfold Full clash
    rw [offset_pairs_card (by omega),Finset.card_univ,Fintype.card_fin,size₄]
  have left : Left.card = B.card*4 := by
    unfold Left clash
    rw [offset_pairs_card (by omega),size₄]
  have right : Right.card = B.card*4 := by
    have e : Right = Left.image Prod.swap := by
      ext z
      rcases z with ⟨u,v⟩
      constructor
      · intro h
        have en := Finset.mem_filter.mp h
        refine Finset.mem_image.mpr ⟨(v,u),?_,rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_product.mp en.1).2,Finset.mem_univ _⟩,symmetry en.2⟩
      · intro h
        obtain ⟨⟨v',u'⟩,hh,e⟩ := Finset.mem_image.mp h
        have hu : u'=u := congrArg Prod.fst e
        have hv : v'=v := congrArg Prod.snd e
        subst u'
        subst v'
        obtain ⟨h,en⟩ := Finset.mem_filter.mp hh
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ _,(Finset.mem_product.mp h).1⟩,symmetry en⟩
    rw [e,Finset.card_image_of_injective _ Prod.swap_injective,left]
  have incl : Full ⊆ (Q ∪ Left) ∪ Right := by
    rintro ⟨u,v⟩ h
    have m := (Finset.mem_filter.mp h).2
    by_cases hu : u ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,Finset.mem_univ _⟩,m⟩))
    · by_cases hv : v ∈ B
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,hv⟩,m⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_compl.mpr hu,Finset.mem_compl.mpr hv⟩,m⟩))
  have counts := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  have qc := Finset.card_union_le Q Left
  have sum : B.card+A.card = n := by simp [A]
  omega

/-- The degree and girth hypotheses put at most one missing arc in each
nonexit row on the odd maximal cycle. -/
theorem odd_few_omissions {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {n k : ℕ} [NeZero n] (hk : 4 ≤ k) (len : n=2*k-1)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-1 → ¬ HasCycle G r)
    (p : Fin n → V) (inj : Function.Injective p)
    (cyc : ∀ i, G.Adj (p i) (p (i+1)))
    (u : Fin n) (hu : u ∈ (exitIndices G p)ᶜ) :
    (Finset.univ.filter (fun v : Fin n =>
      (1 ≤ (v-u).val ∧ (v-u).val ≤ k+1) ∧ ¬ G.Adj (p u) (p v))).card ≤ 1 := by
  classical
  let A := Finset.univ.filter (fun v : Fin n => 1 ≤ (v-u).val ∧ (v-u).val ≤ k+1)
  let N := Finset.univ.filter (fun v : Fin n => G.Adj (p u) (p v))
  have card := forward_interval_card (n:=n) (lo:=1) (hi:=k+1) (by omega) u
  have lower : k ≤ N.card := card_outneighbors_on_index G p (p u) (degree _)
    (no_exit_means_inside (Finset.mem_compl.mp hu))
  have sub : N ⊆ A := by
    intro v hv
    have b := chord_distance_general G oriented girth p inj cyc u v (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨b.1,by have := b.2; omega⟩⟩
  have e : Finset.univ.filter (fun v : Fin n =>
      (1 ≤ (v-u).val ∧ (v-u).val ≤ k+1) ∧ ¬ G.Adj (p u) (p v)) = A \ N := by
    ext v
    simp [A,N]
  rw [e,Finset.card_sdiff_of_subset sub]
  change A.card = k+1+1-1 at card
  omega

end OMA.ThomasseGirthMinusOne

/-! ## Odd -/

namespace OMA.ThomasseGirthMinusOne
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary

/-- Three short positive steps on a large enough circle cannot repeat a
vertex. Thus a three-element set cannot support such steps forever. -/
theorem short_backward_walk_impossible {n k : ℕ} [NeZero n]
    (hk : k ≤ 5) (len : n=2*k-1) (p : 4 ≤ k) (B : Finset (Fin n))
    (card : B.card=3)
    (step : ∀ j ∈ B, ∃ i ∈ B, nearBack k j i) : False := by
  classical
  obtain ⟨b0,h0⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  obtain ⟨b1,h1,a⟩ := step b0 h0
  obtain ⟨b2,h2,b⟩ := step b1 h1
  obtain ⟨b3,h3,c⟩ := step b2 h2
  have val2 {u v w : Fin n} (h : (u-v).val+(v-w).val < n) :
      (u-w).val = (u-v).val+(v-w).val := by
    rw [show u-w=(u-v)+(v-w) by abel,Fin.val_add_eq_of_add_lt h]
  have lb01 := a.1
  have ub01 := a.2
  have lb12 := b.1
  have ub12 := b.2
  have lb23 := c.1
  have ub23 := c.2
  have v02 := val2 (u:=b0) (v:=b1) (w:=b2) (by omega)
  have v13 := val2 (u:=b1) (v:=b2) (w:=b3) (by omega)
  have v03 := val2 (u:=b0) (v:=b2) (w:=b3) (by omega)
  have neq {u v : Fin n} (hp : 0 < (u-v).val) : u ≠ v := by
    intro eq
    simp [eq] at hp
  have f01 : b0 ≠ b1 := neq (by omega)
  have f02 : b0 ≠ b2 := neq (by omega)
  have f03 : b0 ≠ b3 := neq (by omega)
  have f12 : b1 ≠ b2 := neq (by omega)
  have f13 : b1 ≠ b3 := neq (by omega)
  have f23 : b2 ≠ b3 := neq (by omega)
  let four : Finset (Fin n) := {b0,b1,b2,b3}
  have enough : four.card=4 := by
    simp [four,Finset.card_insert_of_notMem,f01,f02,f03,f12,f13,f23]
  have incl : four ⊆ B := by
    intro j hj
    simp [four] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have cnt := Finset.card_le_card incl
  omega

/-- Full circumferential case c=2k−1. -/
theorem odd_circumference_impossible {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {n k : ℕ} [NeZero n] (hk : 4 ≤ k) (len : n=2*k-1)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-1 → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    (p : Fin n → V) (inj : Function.Injective p)
    (cycles : ∀ i, G.Adj (p i) (p (i+1))) : False := by
  classical
  let B := exitIndices G p
  have row (b : Fin n) (hb : b ∈ B) : B.card ≤ (B.filter (nearBack k b)).card+2 :=
    odd_near_row G hk len oriented degree girth noPath connected inj cycles b hb
  have few : B.card ≤ 3 := near_row_bound B (nearBack k) (nearBack_oriented len) row
  have capacity : n ≤ 3*B.card :=
    odd_conflict_capacity hk len B (fun u v => G.Adj (p u) (p v))
      (fun u v => oriented (p u) (p v))
      (odd_few_omissions G hk len oriented degree girth p inj cycles)
  have exactB : B.card=3 := by omega
  have ksmall : k ≤ 5 := by omega
  have select (v : Fin n) (hv : v ∈ B) : ∃ w ∈ B, nearBack k v w := by
    have h := row v hv
    obtain ⟨w,hw⟩ := Finset.card_pos.mp
      (show 0 < (B.filter (nearBack k v)).card by omega)
    exact ⟨w,(Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2⟩
  exact short_backward_walk_impossible ksmall len hk B exactB select

end OMA.ThomasseGirthMinusOne

/-! ## Main theorem -/

namespace OMA.ThomasseGirthMinusOne
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary

theorem no_cycle_shorter_than_three {V : Type} {G : Digraph V} (oriented : IsOriented G)
    (r : ℕ) (short : r+1 < 3) : ¬ HasCycle G r := by
  intro cycle
  obtain ⟨p,pp,closes⟩ := cycle
  have small : r=0 ∨ r=1 := by omega
  rcases small with h | h
  · subst r
    exact oriented _ _ closes closes
  · subst r
    exact oriented _ _ (pp.2 0 (by omega)) closes

theorem boundary_minus_connected {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (oriented : IsOriented G)
    (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-1 → ¬ HasCycle G r)
    (connected : ForwardConnected G) :
    HasDirectedPathOfLength G (2*k) := by
  classical
  by_cases small : k ≤ 3
  · exact boundary G hk oriented degree (fun r hr => no_cycle_shorter_than_three oriented r (by omega))
  have big : 4 ≤ k := by omega
  by_contra noPath
  by_cases odd : ∃ t, t+1 = 2*k-1 ∧ HasCycle G t
  · obtain ⟨t,h,ct⟩ := odd
    obtain ⟨p,inj,arcs⟩ := cycle_as_fin G ct
    exact odd_circumference_impossible G big h oriented degree girth noPath connected p inj arcs
  · obtain ⟨t,ht,ct⟩ := long_cycle_from_girth G hk degree girth noPath
    have most := cycle_not_bigger_than_path_bound G oriented degree noPath ct
    have eq : t+1=2*k-2 := by
      by_contra! ne
      exact odd ⟨t,by omega,ct⟩
    have noLonger (r : ℕ) (large : t+1 < r+1) : ¬ HasCycle G r := by
      intro cyc
      have cap := cycle_not_bigger_than_path_bound G oriented degree noPath cyc
      exact odd ⟨r,by omega,cyc⟩
    obtain ⟨p,inj,arcs⟩ := cycle_as_fin G ct
    exact even_circumference_impossible G big eq oriented degree girth noLonger noPath connected p inj arcs

/-- The exact two-path-degree bound holds in any finite oriented graph of directed girth ≥ k−1. -/
theorem boundary_minus_one {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (oriented : IsOriented G)
    (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-1 → ¬ HasCycle G r) :
    HasDirectedPathOfLength G (2*k) := by
  classical
  let good (s : Finset V) := s.Nonempty ∧ ∀ u ∈ s, ∀ v, G.Adj u v → v ∈ s
  let choices := Finset.univ.filter good
  have one : choices.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨Finset.univ_nonempty, fun _ _ _ _ => Finset.mem_univ _⟩
  obtain ⟨s, sGood, little⟩ := Finset.exists_min_image choices Finset.card one
  have sClosed := (Finset.mem_filter.mp sGood).2.2
  obtain ⟨z, hz⟩ := (Finset.mem_filter.mp sGood).2.1
  let W := {v // v ∈ s}
  have : Nonempty W := ⟨⟨z, hz⟩⟩
  let H : Digraph W := ⟨fun u v => G.Adj u.val v.val⟩
  have hOr : IsOriented H := fun u v => oriented u.val v.val
  have hDegree (u : W) : k ≤ outdegree H u := by
    have sub : Finset.univ.filter (G.Adj u.val) ⊆
        (Finset.univ.filter (H.Adj u)).image Subtype.val := by
      intro v hv
      have ha : G.Adj u.val v := (Finset.mem_filter.mp hv).2
      exact Finset.mem_image.mpr ⟨⟨v, sClosed u.val u.property v ha⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
    exact ((degree u.val).trans (Finset.card_le_card sub)).trans Finset.card_image_le
  have hGirth (r : ℕ) (hr : r+1 < k-1) : ¬ HasCycle H r := by
    rintro ⟨q, p, e⟩
    exact girth r hr ⟨fun i => (q i).val,
      ⟨fun i j hi hj same => p.1 i j hi hj (Subtype.ext same), p.2⟩, e⟩
  have hConnected (T : Set W) (nonempty : T.Nonempty)
      (closed : ∀ u ∈ T, ∀ v, H.Adj u v → v ∈ T) : T = Set.univ := by
    let t := s.filter (fun v => ∃ h : v ∈ s, (⟨v,h⟩ : W) ∈ T)
    have memt (v : W) : v.val ∈ t ↔ v ∈ T := by
      rcases v with ⟨v,hv⟩
      simp [t, hv]
    obtain ⟨a, ha⟩ := nonempty
    have tGood : good t := by
      refine ⟨⟨a.val, (memt a).2 ha⟩, ?_⟩
      intro u hu v huv
      have uIn : u ∈ s := (Finset.mem_filter.mp hu).1
      have vIn : v ∈ s := sClosed u uIn v huv
      exact (memt (⟨v,vIn⟩ : W)).2 (closed (⟨u,uIn⟩ : W)
        ((memt (⟨u,uIn⟩ : W)).1 hu) (⟨v,vIn⟩ : W) huv)
    have tq : t = s := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (little t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, tGood⟩))
    ext v
    simp [← memt v, tq, v.property]
  obtain ⟨p, hInj, path⟩ := boundary_minus_connected H hk hOr hDegree hGirth hConnected
  exact ⟨fun i => (p i).val, fun _ _ e => hInj (Subtype.ext e), path⟩

end OMA.ThomasseGirthMinusOne

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary

/-- Girth at least k−1 forces a simple directed path of 2k arcs. -/
theorem OMA.solution : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ k oriented degree hk noShort
  apply OMA.ThomasseGirthMinusOne.boundary_minus_one G hk oriented degree
  intro r hr cycle
  obtain ⟨q, path, close⟩ := cycle
  exact noShort ⟨r, hr, q, path.1, path.2, close⟩
