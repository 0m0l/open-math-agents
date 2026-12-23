import OMAStatements.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
import Mathlib

/-!
# Reduction R4 of Thomassé's conjecture: the girth window is proved

Target: every finite oriented graph of minimum outdegree at least `k` has a directed path with
`2k` arcs.

This file proves an infinite family of cases outright and leaves two hypotheses.

* Proved here (`OMA.GirthWindow.Main.girth_window`): if `(j+1)^2 + 2 ≤ k`, every finite oriented
  graph of minimum outdegree at least `k` with no directed cycle of fewer than `k−j` arcs has a
  directed path with `2k` arcs. With `j = ⌊√(k−2)⌋ − 1` this settles, for every `k ≥ 3`, all
  oriented graphs of directed girth at least `k + 1 − ⌊√(k−2)⌋`. For `k = 3` this is every
  oriented graph (oriented graphs have girth at least `3`), so the case `k = 3` of the conjecture
  is proved here in full.
* `H1`: the small degrees `k ≤ 2`.
* `H2`: `k ≥ 3` and some directed cycle has `r+1` arcs with `r + ⌊√(k−2)⌋ < k`, i.e. directed
  girth at most `k − ⌊√(k−2)⌋`. This is the open remainder.

Method of the proved case (the maximum-break longest-path method with the band constant replaced
by `j`):

* `small_set_window`: an oriented graph on at most `g+j` vertices with directed girth at least
  `g > j(j+1)` has a vertex of outdegree at most one. A shortest cycle leaves at most `j` outside
  vertices; one of them receives at least `j+2` arcs from the cycle, and a longest outside path
  from it must return to the cycle within `j+1` steps of every such arc, which is impossible.
* `circumference_window`: in a minimal counterexample (an out-closed set of minimum size, which is
  forward connected) the maximum-break cycle has length `2k−1`.
* `no_odd_cycle_window`: on that cycle at most `2j+1` vertices have an outside neighbour, no
  vertex without one receives a long chord, and every vertex without one sends at least `k−j−1`
  long chords; double counting contradicts `(j+1)^2 + 2 ≤ k`.

No finite search and no assumption of the conjecture is used.
-/

namespace OMA.GirthWindow.Boundary

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

private def SimplePath {V : Type} (G : Digraph V) (m : ℕ) (q : ℕ → V) : Prop :=
  (∀ i j, i ≤ m → j ≤ m → q i = q j → i = j) ∧
  (∀ i, i < m → G.Adj (q i) (q (i+1)))

private def HasCycle {V : Type} (G : Digraph V) (r : ℕ) : Prop :=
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

private def cycleIndex {n : ℕ} [NeZero n] (i : ℕ) : Fin n :=
  ⟨i % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

theorem cycleIndex_succ {n : ℕ} [NeZero n] (i : ℕ) :
    cycleIndex (n := n) (i+1) = cycleIndex i + 1 := by
  apply Fin.ext
  simpa only [cycleIndex, Fin.val_add, Fin.val_one'] using Nat.add_mod i 1 n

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

private def prependVertex {V : Type} (q : ℕ → V) (x : V) : ℕ → V :=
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

end OMA.GirthWindow.Boundary

namespace OMA.GirthWindow.Cycles

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

open OMA.GirthWindow.Boundary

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

theorem cycle_not_bigger_than_path_bound {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {k r : ℕ} (oriented : IsOriented G)
    (degree : ∀ v, k ≤ outdegree G v) (noPath : ¬ HasDirectedPathOfLength G (2*k))
    (cycle : HasCycle G r) :
    r+1 ≤ 2*k-1 := by
  by_contra! large
  by_cases exactLen : r+1 = 2*k
  · exact no_cycle_order_2k G exactLen oriented degree noPath cycle
  · exact noPath (simple_path_prefix (by omega) cycle.choose_spec.1)

end OMA.GirthWindow.Cycles

namespace OMA.GirthWindow.Cycles

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

open OMA.GirthWindow.Boundary

private def ForwardConnected {V : Type} (G : Digraph V) : Prop :=
  ∀ T : Set V, T.Nonempty → (∀ u ∈ T, ∀ v, G.Adj u v → v ∈ T) → T = Set.univ

private noncomputable def exitIndices {V : Type} {n : ℕ} (G : Digraph V) (p : Fin n → V) :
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

end OMA.GirthWindow.Cycles

namespace OMA.GirthWindow.Cycles

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

open OMA.GirthWindow.Boundary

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

end OMA.GirthWindow.Cycles

namespace OMA.GirthWindow.Cycles

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

open OMA.GirthWindow.Boundary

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

end OMA.GirthWindow.Cycles

namespace OMA.GirthWindow.Cycles

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

open OMA.GirthWindow.Boundary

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

private abbrev nearBack {n : ℕ} (k : ℕ) (b a : Fin n) : Prop :=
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

end OMA.GirthWindow.Cycles

namespace OMA.GirthWindow.Cycles

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

open OMA.GirthWindow.Boundary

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

end OMA.GirthWindow.Cycles

/-! ## PathTools -/

namespace OMA.GirthWindow.Paths

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.GirthWindow.Boundary
open OMA.GirthWindow.Cycles

private def joined {V : Type} (m : ℕ) (p q : ℕ → V) : ℕ → V :=
  fun i => if i ≤ m then p i else q (i-(m+1))

theorem joined_left {V : Type} {p q : ℕ → V} {m i : ℕ} (h : i ≤ m) :
    joined m p q i = p i := by simp [joined, h]

theorem joined_right {V : Type} {p q : ℕ → V} (m i : ℕ) :
    joined m p q (m+1+i) = q i := by
  simp [joined, show ¬ m+1+i ≤ m by omega, show m+1+i-(m+1)=i by omega]

theorem simple_truncated {V : Type} {G : Digraph V} {p : ℕ → V} {m n : ℕ}
    (hp : SimplePath G m p) (h : n ≤ m) : SimplePath G n p := by
  exact ⟨fun i j hi hj => hp.1 i j (by omega) (by omega), fun i hi => hp.2 i (by omega)⟩

theorem simple_shifted {V : Type} {G : Digraph V} {p : ℕ → V} {m j r : ℕ}
    (hp : SimplePath G m p) (h : j+r ≤ m) :
    SimplePath G r (fun i => p (j+i)) := by
  refine ⟨?_, ?_⟩
  · intro i i' hi hi' eq
    have := hp.1 (j+i) (j+i') (by omega) (by omega) eq
    omega
  · intro i hi
    simpa [Nat.add_assoc] using hp.2 (j+i) (by omega)

theorem simple_join {V : Type} {G : Digraph V} {p q : ℕ → V} {m n : ℕ}
    (hp : SimplePath G m p) (hq : SimplePath G n q)
    (fresh : ∀ i ≤ m, ∀ j ≤ n, p i ≠ q j)
    (arc : G.Adj (p m) (q 0)) : SimplePath G (m+1+n) (joined m p q) := by
  constructor
  · intro i j hi hj eq
    change (if i ≤ m then p i else q (i-(m+1))) =
      (if j ≤ m then p j else q (j-(m+1))) at eq
    split at eq <;> split at eq
    · exact hp.1 i j ‹i ≤ m› ‹j ≤ m› eq
    · exact (fresh i ‹i ≤ m› (j-(m+1)) (by omega) eq).elim
    · exact (fresh j ‹j ≤ m› (i-(m+1)) (by omega) eq.symm).elim
    · have := hq.1 (i-(m+1)) (j-(m+1)) (by omega) (by omega) eq
      omega
  · intro i hi
    rcases lt_trichotomy i m with h | h | h
    · simpa [joined, (by omega : i ≤ m), (by omega : i+1 ≤ m)] using hp.2 i h
    · subst i
      rw [joined_left (le_refl m)]
      have e : joined m p q (m+1) = q 0 := joined_right m 0
      simpa [e] using arc
    · have a := hq.2 (i-(m+1)) (by omega)
      have ei : i=m+1+(i-(m+1)) := by omega
      have ej : i+1=m+1+(i-(m+1)+1) := by omega
      have li : joined m p q i = q (i-(m+1)) := by conv_lhs => rw [ei]; exact joined_right m _
      have lj : joined m p q (i+1) = q (i-(m+1)+1) := by conv_lhs => rw [ej]; exact joined_right m _
      rwa [li,lj]

private def verts {V : Type} (m : ℕ) (p : ℕ → V) : Set V :=
  {v | ∃ i ≤ m, p i = v}

theorem mem_verts {V : Type} {p : ℕ → V} {m i : ℕ} (h : i ≤ m) :
    p i ∈ verts m p := ⟨i,h,rfl⟩

theorem verts_join {V : Type} {p q : ℕ → V} {m n : ℕ} :
    verts (m+1+n) (joined m p q) = verts m p ∪ verts n q := by
  ext v
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases h : i ≤ m
    · exact Or.inl (by rw [joined_left h]; exact mem_verts h)
    · have eq : i=(m+1)+(i-(m+1)) := by omega
      exact Or.inr (by rw [eq,joined_right]; exact mem_verts (by omega))
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact ⟨i,by omega,joined_left hi⟩
    · exact ⟨m+1+i,by omega,joined_right m i⟩

theorem verts_card {V : Type} [Fintype V] {G : Digraph V} {p : ℕ → V} {m : ℕ}
    (hp : SimplePath G m p) : (verts m p).ncard = m+1 := by
  classical
  let S := (Finset.range (m+1)).image p
  have eq : (S : Set V) = verts m p := by
    ext v
    simp [S,verts,show ∀ i : ℕ, i < m+1 ↔ i ≤ m by intro; omega]
  rw [← eq, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj
  exact hp.1 i j (by simp at hi; omega)
    (by simp at hj; omega)

theorem verts_cyclic_run {V : Type} {n : ℕ} [NeZero n] (p : Fin n → V) (s : Fin n) :
    verts (n-1) (fun i => p (s+cycleIndex i)) = Set.range p := by
  ext v
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨(j-s).val,by have := (j-s).isLt; omega,
      by change p (s+cycleIndex (j-s).val) = p j; rw [cycle_displacement]; simp⟩

theorem cyclic_run_end {V : Type} {n : ℕ} [NeZero n] (p : Fin n → V) (b : Fin n) :
    (fun i => p ((b+1)+cycleIndex i)) (n-1) = p b := congrArg p (cyclic_end b)

theorem path_is_bounded {V : Type} {G : Digraph V} {k m : ℕ} {p : ℕ → V}
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (hp : SimplePath G m p) : m ≤ 2*k-1 := by
  by_contra! h
  exact noPath (simple_path_prefix (by omega) hp)

theorem enough_degree_neighbor_inside {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {m k : ℕ} {p : ℕ → V}
    (degree : k ≤ outdegree G (p m)) (positive : 0 < k)
    (inside : ∀ x, G.Adj (p m) x → x ∈ verts m p) :
    ∃ a ≤ m, G.Adj (p m) (p a) := by
  classical
  have hn := Finset.card_pos.mp (positive.trans_le degree)
  obtain ⟨y,hy⟩ := hn
  have arc := (Finset.mem_filter.mp hy).2
  obtain ⟨a,ha,eq⟩ := inside y arc
  exact ⟨a,ha,by simpa [eq] using arc⟩

theorem path_backedge_count {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {m k g a : ℕ} {p : ℕ → V}
    (hp : SimplePath G m p) (degree : k ≤ outdegree G (p m))
    (girth : ∀ r, r+1 < g → ¬ HasCycle G r)
    (inside : ∀ x, G.Adj (p m) x → x ∈ verts m p)
    (minBack : ∀ i ≤ m, G.Adj (p m) (p i) → a ≤ i) :
    k ≤ m+2-g-a := by
  classical
  let S := (Finset.range (m+2-g-a)).image (fun i => p (a+i))
  have incl : Finset.univ.filter (G.Adj (p m)) ⊆ S := by
    intro v hv
    have arc := (Finset.mem_filter.mp hv).2
    obtain ⟨i,hi,eq⟩ := inside v arc
    rw [← eq] at arc
    have hmin := minBack i hi arc
    have hmax : g ≤ m-i+1 := by
      by_contra! short
      exact girth _ short (suffix_cycle hp hi arc)
    exact Finset.mem_image.mpr ⟨i-a,Finset.mem_range.mpr (by omega), by simpa [show a+(i-a)=i by omega] using eq⟩
  have hb := degree.trans (Finset.card_le_card incl)
  exact hb.trans (Finset.card_image_le.trans_eq (Finset.card_range _))


end OMA.GirthWindow.Paths

/-! ## Bridge -/

namespace OMA.GirthWindow.Paths

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.GirthWindow.Boundary
open OMA.GirthWindow.Cycles

theorem forward_connected_exit {V : Type} {G : Digraph V} (connected : ForwardConnected G)
    {U : Set V} (nonempty : U.Nonempty) (proper : U ≠ Set.univ) :
    ∃ u ∈ U, ∃ v ∉ U, G.Adj u v := by
  by_contra! h
  exact proper (connected U nonempty (fun u hu v arc => by
    by_contra hv
    exact h u hu v hv arc))

theorem shortest_bridge {V : Type} {G : Digraph V} (connected : ForwardConnected G)
    {A B : Set V} (nonemptyA : A.Nonempty) (nonemptyB : B.Nonempty)
    (dis : Disjoint A B) :
    ∃ n, ∃ p : ℕ → V, SimplePath G n p ∧ 0 < n ∧ p 0 ∈ A ∧ p n ∈ B ∧
      (∀ i, 0 < i → i ≤ n → p i ∉ A) ∧ (∀ i, i < n → p i ∉ B) := by
  classical
  let R : Set V := {v | ∃ n, ∃ p : ℕ → V, SimplePath G n p ∧ p 0 ∈ A ∧ p n = v}
  obtain ⟨a,ha⟩ := nonemptyA
  have hR : R.Nonempty := ⟨a,0,fun _ => a,⟨by omega,by omega⟩,ha,rfl⟩
  have closed (u : V) (hu : u ∈ R) (v : V) (arc : G.Adj u v) : v ∈ R := by
    obtain ⟨n,p,hp,hpa,rfl⟩ := hu
    by_cases old : v ∈ verts n p
    · obtain ⟨i,hi,eq⟩ := old
      exact ⟨i,p,simple_truncated hp hi,hpa,eq⟩
    · let q := joined n p (fun _ => v)
      have hq : SimplePath G (n+1) q := by
        simpa [q] using simple_join hp (q:=fun _ => v) (n:=0) ⟨by omega,by omega⟩
          (fun i hi _ _ eq => old ⟨i,hi,eq⟩) arc
      exact ⟨n+1,q,hq,by simpa [q,joined_left (Nat.zero_le n)] using hpa,
        joined_right n 0⟩
  obtain ⟨b,hb⟩ := nonemptyB
  have inR : b ∈ R := (connected R hR closed).symm ▸ Set.mem_univ b
  let P (n : ℕ) := ∃ p : ℕ → V, SimplePath G n p ∧ p 0 ∈ A ∧ p n ∈ B
  have ex : ∃ n, P n := by
    obtain ⟨n,p,hp,hpa,eq⟩ := inR
    exact ⟨n,p,hp,hpa,eq.symm ▸ hb⟩
  let n := Nat.find ex
  obtain ⟨p,hp,hpa,hpb⟩ : P n := Nat.find_spec ex
  have hpos : 0 < n := by
    by_contra! h
    have eq : n=0 := by omega
    rw [eq] at hpb
    exact Set.disjoint_left.mp dis hpa hpb
  refine ⟨n,p,hp,hpos,hpa,hpb,?_,?_⟩
  · intro i hip hin hi
    have smaller : P (n-i) := ⟨fun j => p (i+j),simple_shifted hp (by omega),
      by simpa using hi,by simpa [show i+(n-i)=n by omega] using hpb⟩
    exact Nat.find_min ex (show n-i < n by omega) smaller
  · intro i hin hi
    have smaller : P i := ⟨p,simple_truncated hp (by omega),hpa,hi⟩
    exact Nat.find_min ex hin smaller

theorem simple_glue {V : Type} {G : Digraph V} {p q : ℕ → V} {m n : ℕ}
    (hp : SimplePath G m p) (hq : SimplePath G n q)
    (eq : p m = q 0)
    (fresh : ∀ i ≤ m, ∀ j, 0 < j → j ≤ n → p i ≠ q j) :
    SimplePath G (m+n) (joined m p (fun i => q (1+i))) := by
  by_cases hn : n=0
  · subst n
    exact ⟨fun i j hi hj eq => hp.1 i j (by omega) (by omega)
        (by simpa [joined_left (show i ≤ m by omega),joined_left (show j ≤ m by omega)] using eq),
      fun i hi => by
        simpa [joined_left (show i ≤ m by omega),joined_left (show i+1 ≤ m by omega)]
          using hp.2 i (by omega)⟩
  · have h := simple_join hp (simple_shifted (j:=1) (r:=n-1) hq (by omega))
      (fun i hi j hj => fresh i hi (1+j) (by omega) (by omega))
      (by rw [eq]; simpa using hq.2 0 (by omega))
    rwa [show m+1+(n-1)=m+n by omega] at h

theorem glued_end {V : Type} {p q : ℕ → V} {m n : ℕ} (eq : p m = q 0) :
    joined m p (fun i => q (1+i)) (m+n) = q n := by
  by_cases h : n=0
  · subst n
    simpa [joined_left (Nat.le_refl m)] using eq
  · have idx : m+n=m+1+(n-1) := by omega
    conv_lhs => rw [idx]
    rw [joined_right]
    simp [show 1+(n-1)=n by omega]

theorem glued_mem {V : Type} {p q : ℕ → V} {m n i : ℕ} (hi : i ≤ m+n) :
    joined m p (fun j => q (1+j)) i ∈ verts m p ∨
    ∃ j, 0 < j ∧ j ≤ n ∧ joined m p (fun j => q (1+j)) i = q j := by
  by_cases e : i ≤ m
  · exact Or.inl (by rw [joined_left e]; exact mem_verts e)
  · have idx : i=m+1+(i-(m+1)) := by omega
    refine Or.inr ⟨1+(i-(m+1)),by omega,by omega,?_⟩
    conv_lhs => rw [idx]
    exact joined_right m (i-(m+1))

theorem two_cycles_excluded {V : Type} {G : Digraph V} {n h k : ℕ} [NeZero n] [NeZero h]
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    {c : Fin n → V} {d : Fin h → V}
    (injC : Function.Injective c) (arcsC : ∀ i, G.Adj (c i) (c (i+1)))
    (injD : Function.Injective d) (arcsD : ∀ i, G.Adj (d i) (d (i+1)))
    (dis : Disjoint (Set.range c) (Set.range d))
    (bigC : k+1 ≤ n) (bigD : k+1 ≤ h) : False := by
  obtain ⟨l,p,hp,hl,hs,he,noC,noD⟩ := shortest_bridge connected
    (Set.range_nonempty c) (Set.range_nonempty d) dis
  obtain ⟨s,eqs⟩ := hs
  obtain ⟨e,eqe⟩ := he
  let f := fun i : ℕ => c (s+1+cycleIndex i)
  let g := fun i : ℕ => d (e+cycleIndex i)
  have hf : SimplePath G (n-1) f := cyclic_run G c injC arcsC _ (by omega)
  have hg : SimplePath G (h-1) g := cyclic_run G d injD arcsD _ (by omega)
  have ef : f (n-1) = p 0 := (cyclic_run_end c s).trans eqs
  have eg : p l = g 0 := by simpa [g,cycleIndex_zero] using eqe.symm
  let q := joined (n-1) f (fun j => p (1+j))
  have hq : SimplePath G (n-1+l) q := simple_glue hf hp ef
    (fun i _ j j0 jl eq => noC j j0 jl ⟨_,eq⟩)
  have eqend : q (n-1+l) = g 0 := (glued_end (m:=n-1) (n:=l) ef).trans eg
  have joinedAll := simple_glue hq hg eqend (by
    intro i hi j j0 jh eq
    rcases glued_mem (p:=f) (q:=p) hi with this | other
    · obtain ⟨t,_,same⟩ := this
      exact Set.disjoint_left.mp dis ⟨_,same⟩ ⟨_,eq.symm⟩
    · obtain ⟨t,_,ht,same⟩ := other
      by_cases last : t=l
      · have eq' : g 0 = g j := by simpa only [q,last,eg] using same.symm.trans eq
        have c := hg.1 0 j (by omega) jh eq'
        omega
      · exact noD t (by omega) ⟨_,eq.symm.trans same⟩)
  exact noPath (simple_path_prefix (by omega) joinedAll)


end OMA.GirthWindow.Paths

/-! ## MaxBreak -/

namespace OMA.GirthWindow.Paths

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.GirthWindow.Boundary
open OMA.GirthWindow.Cycles

private structure MaxBreak {V : Type} (G : Digraph V) where
  m : ℕ
  a : ℕ
  p : ℕ → V
  path : SimplePath G m p
  a_le : a ≤ m
  edge : G.Adj (p m) (p a)
  maximal : ∀ n (q : ℕ → V), SimplePath G n q → n ≤ m
  minimal : ∀ (q : ℕ → V) (i : ℕ), SimplePath G m q → i ≤ m → G.Adj (q m) (q i) → a ≤ i

theorem endpoint_inside {V : Type} {G : Digraph V} {m : ℕ} {p : ℕ → V}
    (hp : SimplePath G m p) (maximal : ∀ n (q : ℕ → V), SimplePath G n q → n ≤ m) :
    ∀ x, G.Adj (p m) x → x ∈ verts m p := by
  intro x arc
  by_contra! fresh
  obtain ⟨q,hq⟩ := extend_simple_path hp (fun i hi eq => fresh ⟨i,hi,eq⟩) arc
  have := maximal _ _ hq
  omega

theorem max_break_exists {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (degree : ∀ u, k ≤ outdegree G u)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) : Nonempty (MaxBreak G) := by
  classical
  let P (n : ℕ) := ∃ p, SimplePath G n p
  have p0 : P 0 := ⟨fun _ => Classical.choice ‹Nonempty V›,by omega,by omega⟩
  let m := Nat.findGreatest P (2*k-1)
  have hm : m ≤ 2*k-1 := Nat.findGreatest_le _
  obtain ⟨p,hp⟩ : P m := Nat.findGreatest_spec (by omega) p0
  have maximal (n : ℕ) (q : ℕ → V) (hq : SimplePath G n q) : n ≤ m := by
    by_contra! later
    exact Nat.findGreatest_is_greatest (P:=P) (n:=2*k-1) later (path_is_bounded noPath hq) ⟨q,hq⟩
  let B (a : ℕ) := ∃ q, SimplePath G m q ∧ a ≤ m ∧ G.Adj (q m) (q a)
  obtain ⟨b,hb,edge⟩ := enough_degree_neighbor_inside G (degree (p m)) hk
    (endpoint_inside hp maximal)
  have ex : ∃ a, B a := ⟨b,p,hp,hb,edge⟩
  let a := Nat.find ex
  obtain ⟨q,hq,ha,back⟩ : B a := Nat.find_spec ex
  exact ⟨⟨m,a,q,hq,ha,back,maximal,fun r i hr hi arc => Nat.find_min' ex ⟨r,hr,hi,arc⟩⟩⟩

private def MaxBreak.order {V : Type} {G : Digraph V} (b : MaxBreak G) : ℕ := b.m-b.a+1

private def MaxBreak.cycle {V : Type} {G : Digraph V} (b : MaxBreak G) : Fin b.order → V :=
  fun i => b.p (b.a+i.val)

private instance {V : Type} {G : Digraph V} (b : MaxBreak G) : NeZero b.order :=
  ⟨by simp [MaxBreak.order]⟩

theorem MaxBreak.cycle_inj {V : Type} {G : Digraph V} (b : MaxBreak G) :
    Function.Injective b.cycle := by
  have ha := b.a_le
  intro i j eq
  have hi : i.val < b.m-b.a+1 := i.isLt
  have hj : j.val < b.m-b.a+1 := j.isLt
  have e := b.path.1 _ _ (by omega) (by omega) eq
  apply Fin.ext
  omega

theorem MaxBreak.cycle_arcs {V : Type} {G : Digraph V} (b : MaxBreak G) :
    ∀ i, G.Adj (b.cycle i) (b.cycle (i+1)) := by
  have ha := b.a_le
  change ∀ i : Fin (b.m-b.a+1), _
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change G.Adj (b.p (b.a+(Fin.last (b.m-b.a)).val))
      (b.p (b.a+((Fin.last (b.m-b.a))+1).val))
    simpa [show b.a+(b.m-b.a)=b.m by omega] using b.edge
  · have hj := j.isLt
    change G.Adj (b.p (b.a+j.castSucc.val)) (b.p (b.a+(j.castSucc+1).val))
    simpa only [Fin.coeSucc_eq_succ,Fin.val_castSucc,Fin.val_succ,Nat.add_assoc]
      using b.path.2 (b.a+j) (by omega)

theorem MaxBreak.cycle_mem {V : Type} {G : Digraph V} (b : MaxBreak G) {v : V} :
    v ∈ Set.range b.cycle ↔ ∃ j, b.a ≤ j ∧ j ≤ b.m ∧ b.p j = v := by
  have ha := b.a_le
  constructor
  · rintro ⟨i,rfl⟩
    have hi : i.val < b.m-b.a+1 := i.isLt
    exact ⟨b.a+i.val,by omega,by omega,rfl⟩
  · rintro ⟨j,hlo,hhi,rfl⟩
    exact ⟨⟨j-b.a,by unfold MaxBreak.order; omega⟩,
      by simp [MaxBreak.cycle,show b.a+(j-b.a)=j by omega]⟩

theorem MaxBreak.prefix_outside_cycle {V : Type} {G : Digraph V} (b : MaxBreak G)
    {i : ℕ} (hi : i < b.a) : b.p i ∉ Set.range b.cycle := by
  intro hc
  obtain ⟨j,hja,hjm,eq⟩ := b.cycle_mem.mp hc
  have hm := b.a_le
  have := b.path.1 j i hjm (by omega) eq
  omega

theorem MaxBreak.predecessor_closed {V : Type} {G : Digraph V}
    (b : MaxBreak G) (a0 : 1 ≤ b.a) {i : Fin b.order}
    (arc : G.Adj (b.p (b.a-1)) (b.cycle (i+1))) :
    ∀ x, G.Adj (b.cycle i) x → x ∈ Set.range b.cycle := by
  intro x out
  have ha := b.a_le
  let r := fun j : ℕ => b.cycle (i+1+cycleIndex j)
  have hr : SimplePath G (b.order-1) r := cyclic_run G b.cycle b.cycle_inj b.cycle_arcs _
    (by unfold MaxBreak.order; omega)
  let q := joined (b.a-1) b.p r
  have qlen : b.a-1+1+(b.order-1) = b.m := by unfold MaxBreak.order; omega
  have hq : SimplePath G b.m q := qlen ▸ simple_join
    (simple_truncated b.path (by omega)) hr
    (fun j hj t _ eq => b.prefix_outside_cycle (show j < b.a by omega) ⟨_,eq.symm⟩)
    (by simpa [r,cycleIndex_zero] using arc)
  have qend : q b.m = b.cycle i := by
    conv_lhs => rw [← qlen]
    change joined (b.a-1) b.p r (_+1+(b.order-1)) = _
    rw [joined_right]
    exact cyclic_run_end b.cycle i
  rw [← qend] at out
  obtain ⟨j,hj,eq⟩ := endpoint_inside hq b.maximal x out
  by_cases old : j < b.a
  · have arc' : G.Adj (q b.m) (q j) := by simpa [eq] using out
    have := b.minimal _ j hq hj arc'
    omega
  · have qe : q j = r (j-b.a) := by
      have ej : j=b.a-1+1+(j-b.a) := by omega
      conv_lhs => rw [ej]
      exact joined_right _ _
    exact ⟨_,(show b.cycle (i+1+cycleIndex (j-b.a))=q j from qe.symm).trans eq⟩


end OMA.GirthWindow.Paths

/-! ## Escape -/

namespace OMA.GirthWindow.Paths

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.GirthWindow.Boundary
open OMA.GirthWindow.Cycles

theorem longest_inside_from {V : Type} {G : Digraph V} {k : ℕ}
    (noPath : ¬ HasDirectedPathOfLength G (2*k))
    {U : Set V} {x : V} (hx : x ∈ U) :
    ∃ n, ∃ q : ℕ → V, SimplePath G n q ∧ q 0=x ∧ (∀ j ≤ n, q j ∈ U) ∧
      ∀ y ∈ U, G.Adj (q n) y → y ∈ verts n q := by
  classical
  let P (n : ℕ) := ∃ q : ℕ → V, SimplePath G n q ∧ q 0=x ∧ ∀ j ≤ n, q j ∈ U
  have p0 : P 0 := ⟨fun _ => x,⟨by omega,by omega⟩,rfl,fun _ _ => hx⟩
  let n := Nat.findGreatest P (2*k-1)
  obtain ⟨q,hq,e,inside⟩ : P n := Nat.findGreatest_spec (by omega) p0
  refine ⟨n,q,hq,e,inside,?_⟩
  intro y hy arc
  by_contra! fresh
  let r := joined n q (fun _ => y)
  have hr : SimplePath G (n+1) r := by
    simpa [r] using simple_join hq (q:=fun _ => y) (n:=0) ⟨by omega,by omega⟩
      (fun i hi _ _ eq => fresh ⟨i,hi,eq⟩) arc
  have claim : P (n+1) := by
    refine ⟨r,hr,by simpa [r,joined_left (Nat.zero_le n)] using e,?_⟩
    intro i hi
    by_cases h : i≤n
    · simpa [r,joined_left h] using inside i h
    · have eq : i=n+1 := by omega
      subst i
      have endEq : r (n+1)=y := joined_right n 0
      rwa [endEq]
  exact Nat.findGreatest_is_greatest (P:=P) (n:=2*k-1)
    (show n < n+1 by omega) (path_is_bounded noPath hr) claim

theorem MaxBreak.prefix_endpoint_only_cycle {V : Type} {G : Digraph V}
    {g : ℕ} (girth : ∀ r, r+1 < g → ¬ HasCycle G r)
    (b : MaxBreak G) (short : b.a < g)
    (stays : ∀ x, G.Adj (b.p (b.a-1)) x → x ∈ verts b.m b.p) :
    ∀ x, G.Adj (b.p (b.a-1)) x → x ∈ Set.range b.cycle := by
  intro x arc
  obtain ⟨i,hi,rfl⟩ := stays x arc
  by_cases old : i < b.a
  · have h := suffix_cycle (simple_truncated b.path (show b.a-1≤b.m by have := b.a_le; omega))
      (show i ≤ b.a-1 by omega) arc
    exact (girth (b.a-1-i) (by omega) h).elim
  · exact b.cycle_mem.mpr ⟨i,by omega,hi,rfl⟩


end OMA.GirthWindow.Paths

/-! ## SmallSet -/

namespace OMA.GirthWindow.Paths

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.GirthWindow.Boundary
open OMA.GirthWindow.Cycles

theorem path_order_le {V : Type} [Fintype V] {G : Digraph V}
    {m : ℕ} {p : ℕ → V} (hp : SimplePath G m p) : m+1 ≤ Fintype.card V := by
  have inj : Function.Injective (fun i : Fin (m+1) => p i) := by
    intro i j eq
    exact Fin.ext (hp.1 i j (by omega) (by omega) eq)
  simpa using Fintype.card_le_of_injective _ inj

theorem some_cycle {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (positive : ∀ v, 0 < outdegree G v) : ∃ r, HasCycle G r := by
  classical
  let P (n : ℕ) := ∃ p, SimplePath G n p
  let M := Fintype.card V-1
  let n := Nat.findGreatest P M
  have p0 : P 0 := ⟨fun _ => Classical.choice ‹Nonempty V›,by omega,by omega⟩
  obtain ⟨p,hp⟩ : P n := Nat.findGreatest_spec (by omega) p0
  have maximal (r : ℕ) (q : ℕ → V) (hq : SimplePath G r q) : r ≤ n := by
    by_contra! h
    have bound := path_order_le hq
    exact Nat.findGreatest_is_greatest (P:=P) (n:=M) h (by unfold M; omega) ⟨q,hq⟩
  obtain ⟨i,hi,e⟩ := enough_degree_neighbor_inside G (k:=1) (positive _) (by omega)
    (endpoint_inside hp maximal)
  exact ⟨n-i,suffix_cycle hp hi e⟩

theorem shortest_one_outer_step {V : Type} {G : Digraph V} {n : ℕ} [NeZero n]
    (oriented : IsOriented G) (shortest : ∀ r, r+1 < n → ¬ HasCycle G r)
    {c : Fin n → V} (inj : Function.Injective c) (arcs : ∀ i, G.Adj (c i) (c (i+1)))
    {x : V} (out : x ∉ Set.range c) {i j : Fin n}
    (leave : G.Adj (c i) x) (enter : G.Adj x (c j)) :
    1 ≤ (j-i).val ∧ (j-i).val ≤ 2 := by
  have ne : i ≠ j := by
    intro e
    subst j
    exact oriented _ _ leave enter
  have pos : 0 < (j-i).val := by
    by_contra! h
    have e : j-i=0 := Fin.ext (by simpa using h)
    exact ne (sub_eq_zero.mp e).symm
  refine ⟨pos,?_⟩
  by_contra! long
  let d := (i-j).val
  have bound : d < n := (i-j).isLt
  have opposite := opposite_distances ne
  let p := prependVertex (fun t => c (j+cycleIndex t)) x
  have ps : SimplePath G (d+1) p := simple_truncated (enter_cycle inj arcs j x out enter) (by omega)
  have eq : p (d+1) = c i := by
    change (if d+1=0 then x else c (j+cycleIndex (d+1-1))) = _
    simp [d,cycle_displacement]
  have e0 : p 0=x := by simp [p,prependVertex]
  exact shortest (d+1) (by omega) ⟨p,ps,by simpa [eq,e0] using leave⟩

theorem one_add_one_fin {n : ℕ} [NeZero n] : (1 : Fin n)+1=2 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one']
  change (1%n+1%n)%n=2%n
  exact (Nat.add_mod 1 1 n).symm

theorem within_two_successors {n : ℕ} [NeZero n] {i j : Fin n}
    (hlo : 1 ≤ (j-i).val) (hhi : (j-i).val ≤ 2) : j=i+1 ∨ j=i+2 := by
  have e := cycle_displacement (j-i)
  rcases (show (j-i).val=1 ∨ (j-i).val=2 by omega) with one | two
  · rw [one] at e
    have c : cycleIndex (n:=n) 1=1 := by simpa [cycleIndex_zero] using cycleIndex_succ (n:=n) 0
    left
    rw [c] at e
    calc j = i+(j-i) := by abel
         _ = _ := by rw [← e]
  · rw [two] at e
    have c1 : cycleIndex (n:=n) 1=1 := by simpa [cycleIndex_zero] using cycleIndex_succ (n:=n) 0
    have c : cycleIndex (n:=n) 2=2 := by
      have hh := cycleIndex_succ (n:=n) 1
      rw [c1] at hh
      exact hh.trans one_add_one_fin
    right
    rw [c] at e
    calc j = i+(j-i) := by abel
         _ = _ := by rw [← e]

theorem within_two_predecessors {n : ℕ} [NeZero n] {i j : Fin n}
    (hlo : 1 ≤ (j-i).val) (hhi : (j-i).val ≤ 2) : i=j-1 ∨ i=j-2 := by
  rcases within_two_successors hlo hhi with h | h
  · exact Or.inl (by rw [h]; abel)
  · exact Or.inr (by rw [h]; abel)

theorem two_succ_pair_unique {n : ℕ} [NeZero n] (big : 4 ≤ n) {i j : Fin n}
    (h : ({i+1,i+2} : Finset (Fin n)) = {j+1,j+2}) : i=j := by
  have ni : (1 : Fin n) ≠ 0 := by
    intro e
    have he := congrArg Fin.val e
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at he
    omega
  have nt : (2 : Fin n) ≠ 0 := by
    intro e
    have he := congrArg Fin.val e
    change 2%n=0 at he
    rw [Nat.mod_eq_of_lt (by omega)] at he
    omega
  have a : i+1=j+1 ∨ i+1=j+2 := by
    have hm : i+1 ∈ ({i+1,i+2} : Finset (Fin n)) := by simp
    rwa [h,Finset.mem_insert,Finset.mem_singleton] at hm
  have b : i+2=j+1 ∨ i+2=j+2 := by
    have hm : i+2 ∈ ({i+1,i+2} : Finset (Fin n)) := by simp
    rwa [h,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases a with aa | aa
  · exact add_right_cancel aa
  · have eq : i=j+1 := by
      apply add_right_cancel (b:=(1:Fin n))
      simpa [add_assoc,one_add_one_fin] using aa
    rcases b with bb | bb
    · rw [eq,add_assoc,add_left_cancel_iff] at bb
      exfalso
      apply nt
      apply add_left_cancel (a:=(1:Fin n))
      simpa using bb
    · have ej := add_right_cancel bb
      have h : j+1=j+0 := by rw [← eq,add_zero]; exact ej
      exact (ni (add_left_cancel h)).elim

theorem outdegree_le_one_of_only_neighbor {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {x y : V} (only : ∀ z, G.Adj x z → z=y) : outdegree G x ≤ 1 := by
  classical
  have sub : Finset.univ.filter (G.Adj x) ⊆ {y} := by
    intro a ha
    exact Finset.mem_singleton.mpr (only a (Finset.mem_filter.mp ha).2)
  simpa [outdegree] using Finset.card_le_card sub

end OMA.GirthWindow.Paths

namespace OMA.GirthWindow.Paths

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.GirthWindow.Boundary
open OMA.GirthWindow.Cycles

theorem to_induced_outdegree {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (S : Finset V) (x : {v // v ∈ S}) :
    (S.filter (G.Adj x.val)).card =
      outdegree (⟨fun (u v : {z // z∈S}) => G.Adj u.val v.val⟩ : Digraph {z // z∈S}) x := by
  classical
  let U := Finset.univ.filter (fun z : {v // v ∈ S} => G.Adj x.val z.val)
  have eq : U.image Subtype.val = S.filter (G.Adj x.val) := by
    ext v
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨u.property,(Finset.mem_filter.mp hu).2⟩
    · intro h
      obtain ⟨hv,arc⟩ := Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨⟨v,hv⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,arc⟩,rfl⟩
  rw [← eq,Finset.card_image_of_injective _ Subtype.val_injective]
  rfl

end OMA.GirthWindow.Paths

namespace OMA.GirthWindow.Paths
private def pairs {V : Type} (A B : Finset V) (rel : V → V → Prop) [DecidableRel rel] : Finset (V × V) :=
  (A.product B).filter (fun z => rel z.1 z.2)

theorem mem_pairs {V : Type} {A B : Finset V} {rel : V → V → Prop} [DecidableRel rel] {u v : V} :
    (u,v)∈pairs A B rel ↔ u∈A ∧ v∈B ∧ rel u v := by
  classical
  unfold pairs
  constructor
  · intro h
    obtain ⟨hp,hr⟩ := Finset.mem_filter.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact ⟨ha,hb,hr⟩
  · rintro ⟨ha,hb,hr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hr⟩

theorem pairs_sum {V : Type} (A B : Finset V) (rel : V → V → Prop) [DecidableRel rel] :
    (pairs A B rel).card = ∑ x ∈ A, (B.filter (fun y => rel x y)).card := by
  classical
  simp only [pairs, Finset.card_filter]
  exact Finset.sum_product A B (fun z => if rel z.1 z.2 then 1 else 0)
end OMA.GirthWindow.Paths

namespace OMA.GirthWindow.Cycles
open OMA.GirthWindow.Boundary

theorem cycleIndex_one {n : ℕ} [NeZero n] : cycleIndex (n:=n) 1 = 1 := Fin.ext rfl

theorem cycleIndex_sub {n : ℕ} [NeZero n] {a b : ℕ} (hab : b ≤ a) :
    cycleIndex (n:=n) (a-b) = cycleIndex a - cycleIndex b := by
  apply Fin.ext
  have h0 := Nat.sub_add_cancel hab
  have h1 := Nat.add_mod (a-b) b n
  have hi : (cycleIndex (n:=n) (a-b) + cycleIndex b) = cycleIndex a := by
    apply Fin.ext
    simpa only [cycleIndex,Fin.val_add,h0] using h1.symm
  exact congrArg Fin.val (eq_sub_of_add_eq hi)

end OMA.GirthWindow.Cycles

namespace OMA.GirthWindow.Cycles
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.GirthWindow.Boundary

theorem cycleAfterOutside {V : Type} {G : Digraph V} {n : ℕ} [NeZero n]
    {p : Fin n → V} (inj : Function.Injective p)
    (cycleArcs : ∀ i, G.Adj (p i) (p (i+1))) {start : Fin n}
    {x y : V} (outX : x ∉ Set.range p) (outY : y ∉ Set.range p) (ne : y ≠ x)
    (xy : G.Adj x y) (into : G.Adj y (p start)) :
    SimplePath G (n+1) (prependVertex (prependVertex (fun i => p (start+cycleIndex i)) y) x) := by
  have f := enter_cycle inj cycleArcs start y outY into
  exact prependVertex_path f (fun i _ => prepend_outside_fresh outX ne i)
    (by simpa [prependVertex] using xy)
end OMA.GirthWindow.Cycles


/-! ## Small sets of large girth -/

namespace OMA.GirthWindow.Main

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.GirthWindow.Boundary
open OMA.GirthWindow.Cycles
open OMA.GirthWindow.Paths

theorem backward_interval_card {n lo hi : ℕ} [NeZero n]
    (h : hi<n) (b : Fin n) :
    (Finset.univ.filter (fun i : Fin n => lo≤(b-i).val ∧ (b-i).val≤hi)).card=hi+1-lo := by
  classical
  let X := Finset.univ.filter (fun i : Fin n => lo≤(b-i).val ∧ (b-i).val≤hi)
  let f := fun t : ℕ => b-cycleIndex t
  have eq : (Finset.Icc lo hi).image f=X := by
    ext z
    constructor
    · intro Hz
      obtain ⟨t,hm,rfl⟩ := Finset.mem_image.mp Hz
      obtain ⟨loT,hiT⟩ := Finset.mem_Icc.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [f,cycleIndex_val (hiT.trans_lt h)] using And.intro loT hiT⟩
    · intro Hz
      obtain ⟨loT,hiT⟩ := (Finset.mem_filter.mp Hz).2
      exact Finset.mem_image.mpr ⟨(b-z).val,Finset.mem_Icc.mpr ⟨loT,hiT⟩,
        by simp [f,cycle_displacement]⟩
  have inj : Set.InjOn f (Finset.Icc lo hi) := by
    intro a ha c hc eq
    have hs := congrArg Fin.val (sub_right_inj.mp eq)
    rwa [cycleIndex_val ((Finset.mem_Icc.mp ha).2.trans_lt h),
      cycleIndex_val ((Finset.mem_Icc.mp hc).2.trans_lt h)] at hs
  change X.card=_
  rw [← eq,Finset.card_image_of_injOn inj,Nat.card_Icc]


/-- A path of `t` arcs outside a shortest cycle, entered from `c i` and left towards `c v`,
returns at most `t+2` steps ahead of `i`. -/
theorem outer_path_window {V : Type} {G : Digraph V} {n t : ℕ} [NeZero n]
    (shortest : ∀ r, r+1 < n → ¬ HasCycle G r)
    {c : Fin n → V} (inj : Function.Injective c) (arcs : ∀ i, G.Adj (c i) (c (i+1)))
    {q : ℕ → V} (hq : SimplePath G t q) (out : ∀ s ≤ t, q s ∉ Set.range c)
    (small : t+2 < n) {i v : Fin n}
    (leave : G.Adj (c i) (q 0)) (enter : G.Adj (q t) (c v)) :
    1 ≤ (v-i).val ∧ (v-i).val ≤ t+2 := by
  by_cases same : v = i
  · subst v
    exfalso
    have h0 : SimplePath G 0 (fun _ : ℕ => c i) := ⟨fun a b ha hb _ => by omega, fun a ha => by omega⟩
    have hp := simple_join h0 hq (fun a _ s hs e => out s hs ⟨i, e⟩) leave
    have close : G.Adj (joined 0 (fun _ => c i) q (0+1+t)) (joined 0 (fun _ => c i) q 0) := by
      rw [joined_right, joined_left (le_refl 0)]
      exact enter
    exact shortest (0+1+t) (by omega) ⟨_, hp, close⟩
  · have opposite := opposite_distances same
    have pos : 0 < (v-i).val := by
      by_contra! h
      have e : v-i=0 := Fin.ext (by simpa using h)
      exact same (sub_eq_zero.mp e)
    refine ⟨pos, ?_⟩
    by_contra! long
    let d := (i-v).val
    have bound : d < n := (i-v).isLt
    let f := fun s => c (v+cycleIndex s)
    have hf : SimplePath G d f := cyclic_run G c inj arcs v bound
    have fd : f d = c i := by simp [f, d, cycle_displacement]
    have f0 : f 0 = c v := by simp [f, cycleIndex_zero]
    have hp := simple_join hf hq (fun a _ s hs e => out s hs ⟨_, e⟩) (by rwa [fd])
    have close : G.Adj (joined d f q (d+1+t)) (joined d f q 0) := by
      rw [joined_right, joined_left (Nat.zero_le d), f0]
      exact enter
    exact shortest (d+1+t) (by omega) ⟨_, hp, close⟩

/-- An oriented graph on at most `g+j` vertices with no directed cycle of fewer than `g`
arcs, where `g > j*(j+1)`, has a vertex of outdegree at most one. -/
theorem small_set_window {W : Type} [Fintype W] [Nonempty W] (H : Digraph W)
    [DecidableRel H.Adj] {g j : ℕ} (big : j*j+j+1 ≤ g) (size : Fintype.card W ≤ g+j)
    (oriented : IsOriented H) (girth : ∀ r, r+1 < g → ¬ HasCycle H r) :
    ∃ x, outdegree H x ≤ 1 := by
  classical
  by_contra! two
  obtain ⟨r0, hr0⟩ := some_cycle H (fun v => by have := two v; omega)
  have ex : ∃ r, HasCycle H r := ⟨r0, hr0⟩
  let r := Nat.find ex
  have hr : HasCycle H r := Nat.find_spec ex
  have shortest : ∀ s, s+1 < r+1 → ¬ HasCycle H s := fun s hs h =>
    Nat.find_min ex (show s < r by omega) h
  have jj : j ≤ j*j := Nat.le_mul_self j
  have rg : g ≤ r+1 := by
    by_contra! h
    exact girth r h hr
  obtain ⟨c, inj, arcs⟩ := cycle_as_fin H hr
  have hL : r+1 ≤ Fintype.card W := by simpa using Fintype.card_le_of_injective c inj
  -- every vertex of the shortest cycle leaves it
  have leaves (i : Fin (r+1)) : ∃ x, x ∉ Set.range c ∧ H.Adj (c i) x := by
    by_contra! inside
    have sub : Finset.univ.filter (H.Adj (c i)) ⊆ {c (i+1)} := by
      intro y hy
      have arc := (Finset.mem_filter.mp hy).2
      by_cases hy' : y ∈ Set.range c
      · obtain ⟨v, rfl⟩ := hy'
        have d := chord_distance_general H oriented shortest c inj arcs i v arc
        have one : (v-i).val = 1 := by omega
        have e : v - i = 1 := by
          apply Fin.ext
          rw [one, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        rw [Finset.mem_singleton, ← e, add_sub_cancel]
      · exact absurd arc (inside y hy')
    have h1 := Finset.card_le_card sub
    have h2 : 1 < (Finset.univ.filter (H.Adj (c i))).card := two (c i)
    rw [Finset.card_singleton] at h1
    omega
  choose f fout farc using leaves
  let X := (Finset.univ.image c)ᶜ
  have memX (x : W) : x ∈ X ↔ x ∉ Set.range c := by simp [X]
  have Xcard : X.card + (r+1) = Fintype.card W := by
    have c1 : (Finset.univ.image c).card = r+1 := by
      rw [Finset.card_image_of_injective _ inj]; simp
    have c2 := Finset.card_compl (Finset.univ.image c)
    change X.card = _ at c2
    omega
  have Xj : X.card ≤ j := by omega
  have maps : ∀ i ∈ (Finset.univ : Finset (Fin (r+1))), f i ∈ X := fun i _ =>
    (memX _).2 (fout i)
  have many : X.card * (j+1) < (Finset.univ : Finset (Fin (r+1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have : X.card * (j+1) ≤ j*(j+1) := Nat.mul_le_mul_right _ Xj
    nlinarith
  obtain ⟨x0, x0X, fiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps many
  have x0out : x0 ∉ Set.range c := (memX _).1 x0X
  -- the longest path from x0 avoiding the cycle
  have noLong : ¬ HasDirectedPathOfLength H (2*Fintype.card W) := by
    rintro ⟨p, hp, _⟩
    have := Fintype.card_le_of_injective p hp
    simp at this
    have := Fintype.card_pos (α := W)
    omega
  obtain ⟨t, q, hq, q0, qout, stay⟩ := longest_inside_from noLong (U := (Set.range c)ᶜ) x0out
  have tj : t+1 ≤ j := by
    have sub : (Finset.range (t+1)).image q ⊆ X := by
      intro y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
      exact (memX _).2 (qout s (by simp at hs; omega))
    have injq : Set.InjOn q (Finset.range (t+1)) := by
      intro a ha b hb e
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      exact hq.1 a b (by omega) (by omega) e
    have := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn injq, Finset.card_range] at this
    omega
  -- the endpoint has an out-neighbour on the cycle
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < outdegree H (q t) by have := two (q t); omega)
  have arcY := (Finset.mem_filter.mp hy).2
  have yC : y ∈ Set.range c := by
    by_contra yo
    obtain ⟨s, hs, rfl⟩ := stay y yo arcY
    exact girth (t-s) (by omega) (suffix_cycle hq hs arcY)
  obtain ⟨v, rfl⟩ := yC
  let F := (Finset.univ : Finset (Fin (r+1))).filter (fun i => f i = x0)
  have window : F ⊆ Finset.univ.filter (fun i : Fin (r+1) => 1 ≤ (v-i).val ∧ (v-i).val ≤ j+1) := by
    intro i hi
    have fi := (Finset.mem_filter.mp hi).2
    have w := outer_path_window shortest inj arcs hq (fun s hs => qout s hs) (by omega)
      (i := i) (v := v) (by rw [q0, ← fi]; exact farc i) arcY
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.1, by omega⟩
  have fiber' : j+1 < F.card := fiber
  have cnt := Finset.card_le_card window
  have bc : (Finset.univ.filter (fun i : Fin (r+1) => 1 ≤ (v-i).val ∧ (v-i).val ≤ j+1)).card
      = j+1 := by
    have := backward_interval_card (n := r+1) (lo := 1) (hi := j+1)
      (by omega) v
    simpa using this
  omega

end OMA.GirthWindow.Main

/-! ## Circumference in the girth window -/

namespace OMA.GirthWindow.Main
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.GirthWindow.Boundary
open OMA.GirthWindow.Cycles
open OMA.GirthWindow.Paths

theorem max_break_bounds {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {k j : ℕ} (hk : 2*j+3 ≤ k) (oriented : IsOriented G)
    (degree : ∀ u, k ≤ outdegree G u)
    (girth : ∀ r, r+1 < k-j → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (b : MaxBreak G) :
    1 ≤ b.a ∧ b.a ≤ j+1 ∧ 2*k-j-1 ≤ b.order ∧ b.order ≤ 2*k-1 := by
  classical
  have ha := b.a_le
  have mBound := path_is_bounded noPath b.path
  have cBound := cycle_not_bigger_than_path_bound G oriented degree noPath
    (suffix_cycle b.path ha b.edge)
  have low := path_backedge_count G b.path (degree _) girth
    (endpoint_inside b.path b.maximal) (fun i hi arc => b.minimal _ i b.path hi arc)
  change b.m-b.a+1 ≤ 2*k-1 at cBound
  refine ⟨?_,by omega,by unfold MaxBreak.order; omega,cBound⟩
  by_contra! a0
  have h0 : b.a=0 := by omega
  let S := (Finset.range (b.m+1)).image b.p
  have memS (v : V) : v ∈ S ↔ v ∈ verts b.m b.p := by
    simp [S,verts,show ∀ i : ℕ, i < b.m+1 ↔ i ≤ b.m by intro; omega]
  have nonempty : S.Nonempty := ⟨b.p 0,(memS _).2 (mem_verts (Nat.zero_le _))⟩
  have cap : S.card ≤ b.m+1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have hasExit : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
    by_contra! h
    have ct := closed_set_card G k oriented degree S nonempty (fun u hu v arc => by
      by_contra hv
      exact h u hu v hv arc)
    omega
  obtain ⟨u,hu,v,hv,arc⟩ := hasExit
  obtain ⟨idx,hidx,rfl⟩ := (memS u).1 hu
  have onCycle : b.p idx ∈ Set.range b.cycle := b.cycle_mem.mpr ⟨idx,by omega,hidx,rfl⟩
  obtain ⟨i,eq⟩ := onCycle
  let q := fun t : ℕ => b.cycle (i+1+cycleIndex t)
  have hq : SimplePath G b.m q := by
    have e : b.order-1=b.m := by simp [MaxBreak.order,h0]
    exact e ▸ cyclic_run G b.cycle b.cycle_inj b.cycle_arcs _ (by omega)
  have eqEnd : q b.m = b.p idx := by
    have e : b.order-1=b.m := by simp [MaxBreak.order,h0]
    rw [← e]
    exact (cyclic_run_end b.cycle i).trans eq
  have new (j : ℕ) (_hj : j ≤ b.m) : q j ≠ v := by
    intro qe
    obtain ⟨t,_,ht,te⟩ := b.cycle_mem.mp (show q j ∈ Set.range b.cycle from ⟨_,rfl⟩)
    exact hv ((memS v).2 ⟨t,ht,te.trans qe⟩)
  obtain ⟨r,hr⟩ := extend_simple_path hq new (by rwa [eqEnd])
  have := b.maximal _ _ hr
  omega

theorem prefix_endpoint_stays {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {k j : ℕ} (hk : 2*j+3 ≤ k) (degree : ∀ u, k ≤ outdegree G u)
    (girth : ∀ r, r+1 < k-j → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    (b : MaxBreak G) (a0 : 1 ≤ b.a) (big : 2*k-j-1 ≤ b.order) :
    ∀ x, G.Adj (b.p (b.a-1)) x → x ∈ verts b.m b.p := by
  classical
  intro x arc
  by_contra outside
  have ha := b.a_le
  obtain ⟨n,q,hq,q0,off,stay⟩ := longest_inside_from noPath
    (U:=(verts b.m b.p)ᶜ) (x:=x) outside
  let w := joined (b.a-1) b.p q
  let L := b.a-1+1+n
  have hw : SimplePath G L w := simple_join (simple_truncated b.path (by omega)) hq
    (fun i hi j hj eq => off j hj ⟨i,by omega,eq⟩)
    (by rwa [q0])
  have wEnd : w L=q n := joined_right _ _
  have disjW : Disjoint (verts L w) (Set.range b.cycle) := by
    apply Set.disjoint_left.mpr
    intro v hv hC
    rw [show verts L w = verts (b.a-1) b.p ∪ verts n q from verts_join] at hv
    rcases hv with ⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩
    · exact b.prefix_outside_cycle (show i < b.a by omega) hC
    · obtain ⟨i,_,hi,eq⟩ := b.cycle_mem.mp hC
      exact off j hj ⟨i,hi,eq⟩
  have noInto (i : Fin b.order) (ai : G.Adj (q n) (b.cycle i)) : False := by
    let tour := fun j : ℕ => b.cycle (i+cycleIndex j)
    have ht : SimplePath G (b.order-1) tour := cyclic_run G b.cycle b.cycle_inj b.cycle_arcs _
      (by unfold MaxBreak.order; omega)
    have jp := simple_join hw ht
      (fun j hj t _ eq => Set.disjoint_left.mp disjW (mem_verts hj) ⟨_,eq.symm⟩)
      (by simpa [wEnd,tour,cycleIndex_zero] using ai)
    have bound := b.maximal _ _ jp
    unfold L MaxBreak.order at bound
    omega
  have allBack (y : V) (ay : G.Adj (w L) y) : y ∈ verts L w := by
    rw [wEnd] at ay
    rw [show verts L w = verts (b.a-1) b.p ∪ verts n q from verts_join]
    by_cases inP : y ∈ verts b.m b.p
    · obtain ⟨i,hi,eq⟩ := inP
      by_cases inPrefix : i < b.a
      · exact Or.inl ⟨i,by omega,eq⟩
      · obtain ⟨j,rfl⟩ := b.cycle_mem.mpr ⟨i,by omega,hi,eq⟩
        exact (noInto j ay).elim
    · exact Or.inr (stay y inP ay)
  obtain ⟨j,hj,ej⟩ := enough_degree_neighbor_inside G (degree (w L)) (by omega) allBack
  let P (i : ℕ) := i≤L ∧ G.Adj (w L) (w i)
  have ex : ∃ i, P i := ⟨j,hj,ej⟩
  let t := Nat.find ex
  have hmin (i : ℕ) (hi : i≤L) (ai : G.Adj (w L) (w i)) : t ≤ i :=
    Nat.find_min' ex ⟨hi,ai⟩
  have ht := Nat.find_spec ex
  have hb := path_backedge_count G hw (degree _) girth allBack hmin
  have htL : t ≤ L := ht.1
  have htArc : G.Adj (w L) (w t) := ht.2
  -- Use the explicit suffix witness above so it is manifestly disjoint from C.
  let d : Fin (L-t+1) → V := fun i => w (t+i.val)
  have dint : Function.Injective d := by
    intro i j eq
    have hi := i.isLt
    have hj := j.isLt
    have e := hw.1 _ _ (by omega) (by omega) eq
    apply Fin.ext
    omega
  have darcs (i : Fin (L-t+1)) : G.Adj (d i) (d (i+1)) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [d,show t+(L-t)=L by omega] using htArc
    · have hj := j.isLt
      simpa only [d,Fin.coeSucc_eq_succ,Fin.val_castSucc,Fin.val_succ,Nat.add_assoc]
        using hw.2 (t+j) (by omega)
  have disj : Disjoint (Set.range b.cycle) (Set.range d) := by
    apply Set.disjoint_left.mpr
    rintro _ hc ⟨i,rfl⟩
    have hi := i.isLt
    exact Set.disjoint_left.mp disjW (show d i ∈ verts L w from mem_verts (show t+i.val≤L by omega)) hc
  have : NeZero (L-t+1) := ⟨by omega⟩
  exact two_cycles_excluded noPath connected b.cycle_inj b.cycle_arcs dint darcs disj (by omega) (by omega)




theorem circumference_window {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] {k j : ℕ} (hk : j*j+2*j+3 ≤ k)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-j → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G) :
    ∃ r, r+1=2*k-1 ∧ HasCycle G r := by
  classical
  have jj : j ≤ j*j := Nat.le_mul_self j
  obtain ⟨b⟩ := max_break_exists G (by omega) degree noPath
  obtain ⟨apos,amax,clow,chigh⟩ := max_break_bounds G (show 2*j+3 ≤ k by omega) oriented degree girth noPath b
  have wClosed := b.prefix_endpoint_only_cycle girth (by omega)
    (prefix_endpoint_stays G (show 2*j+3 ≤ k by omega) degree girth noPath connected b apos clow)
  let w := b.p (b.a-1)
  let f := fun i : Fin b.order => b.cycle (i+1)
  let N := Finset.univ.filter (fun i => G.Adj w (f i))
  have fRange : Set.range f = Set.range b.cycle := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i+1,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i-1,by simp [f]⟩
  have kN : k ≤ N.card := card_outneighbors_on_index G f w (degree w) (by
    rw [fRange]
    exact wClosed)
  obtain ⟨I,IN,Icard⟩ := Finset.exists_subset_card_eq kN
  let C := Finset.univ.image b.cycle
  let S := I.image b.cycle
  have Scard : S.card=k := by simpa [S,Finset.card_image_of_injective _ b.cycle_inj] using Icard
  have Ccard : C.card=b.order := by simp [C,Finset.card_image_of_injective _ b.cycle_inj]
  have memC (x : V) : x∈C ↔ x∈Set.range b.cycle := by simp [C]
  have sub : S ⊆ C := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (memC _).2 ⟨i,rfl⟩
  let W := {u // u ∈ S}
  have size : Fintype.card W=k := by simpa [W] using Scard
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let H : Digraph W := ⟨fun u v => G.Adj u.val v.val⟩
  have ho : IsOriented H := fun u v => oriented u.val v.val
  have hGirth (r : ℕ) (hr : r+1 < k-j) : ¬ HasCycle H r := by
    rintro ⟨q,p,e⟩
    exact girth r hr ⟨fun i => (q i).val,
      ⟨fun i j hi hj same => p.1 i j hi hj (Subtype.ext same),p.2⟩,e⟩
  obtain ⟨s,hs⟩ := small_set_window H (g:=k-j) (j:=j) (by omega) (by omega) ho hGirth
  have degInside : (S.filter (G.Adj s.val)).card ≤ 1 := by
    rwa [to_induced_outdegree G S s]
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp s.property
  have inN := (Finset.mem_filter.mp (IN hi)).2
  have closed : ∀ v, G.Adj s.val v → v∈C := by
    rw [← eq]
    exact fun v av => (memC _).2 (b.predecessor_closed apos inN v av)
  have incl : Finset.univ.filter (G.Adj s.val) ⊆ S.filter (G.Adj s.val) ∪ (C \ S) := by
    intro v hv
    have av := (Finset.mem_filter.mp hv).2
    by_cases h : v∈S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,av⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨closed _ av,h⟩)
  have bound := ((degree s.val).trans (Finset.card_le_card incl)).trans (Finset.card_union_le _ _)
  have complement := Finset.card_sdiff_of_subset sub
  have order : b.order=b.m-b.a+1 := rfl
  exact ⟨b.m-b.a,by omega,suffix_cycle b.path b.a_le b.edge⟩



end OMA.GirthWindow.Main

/-! ## The odd cycle in the girth window -/

namespace OMA.GirthWindow.Main
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.GirthWindow.Boundary
open OMA.GirthWindow.Cycles
open OMA.GirthWindow.Paths

private abbrev link {n : ℕ} (k jw : ℕ) (b a : Fin n) : Prop :=
  1 ≤ (b-a).val ∧ (b-a).val ≤ k-jw-2

theorem link_oriented {k jw n : ℕ} [NeZero n] (len : n=2*k-1) :
    ∀ a b : Fin n, link k jw a b → ¬ link k jw b a := by
  intro a b ab ba
  have neq : a ≠ b := by
    intro h
    subst b
    have z := ab.1
    rw [sub_self, Fin.val_zero] at z
    omega
  have sum := opposite_distances neq
  rcases ab with ⟨a1,a2⟩
  rcases ba with ⟨b1,b2⟩
  omega

theorem exit_link_row {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {k jw n : ℕ} [NeZero n] (hk : 2*jw+3 ≤ k) (len : n=2*k-1)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-jw → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    {p : Fin n → V} (inj : Function.Injective p)
    (cyc : ∀ i, G.Adj (p i) (p (i+1))) (b : Fin n) (hb : b ∈ exitIndices G p) :
    (exitIndices G p).card ≤ ((exitIndices G p).filter (link k jw b)).card+(jw+1) := by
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
  let I := Finset.univ.filter (fun i : Fin n => (b-i).val < k-jw-2)
  let bad := B.filter (fun j => j ≠ b ∧ ¬ link k jw b j)
  let shift : Fin n → Fin n := (·+1)
  have shiftInj : Function.Injective shift := fun _ _ h => add_right_cancel h
  have iCard : I.card = k-jw-2 := short_back_card (by omega) b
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
    change (b-(z+1)).val < k-jw-2 at front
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
  have atMostThree : bad.card ≤ jw := by omega
  let good := B.filter (link k jw b)
  have sub : B ⊆ (good∪bad)∪{b} := by
    intro j hj
    by_cases same : j=b
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr same)
    · apply Finset.mem_union_left
      by_cases close : link k jw b j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,close⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,same,close⟩)
  have upper := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hbnd := Finset.card_union_le good bad
  rw [Finset.card_singleton] at upper
  change B.card ≤ good.card+(jw+1)
  omega

theorem nonexit_row_omissions {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {n k jw : ℕ} [NeZero n] (hk : 2*jw+3 ≤ k) (len : n=2*k-1)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-jw → ¬ HasCycle G r)
    (p : Fin n → V) (inj : Function.Injective p)
    (cyc : ∀ i, G.Adj (p i) (p (i+1)))
    (u : Fin n) (hu : u ∈ (exitIndices G p)ᶜ) :
    (Finset.univ.filter (fun v : Fin n =>
      (1 ≤ (v-u).val ∧ (v-u).val ≤ k+jw) ∧ ¬ G.Adj (p u) (p v)  )).card ≤ jw := by
  classical
  let A := Finset.univ.filter (fun v : Fin n => 1 ≤ (v-u).val ∧ (v-u).val ≤ k+jw)
  let N := Finset.univ.filter (fun v : Fin n => G.Adj (p u) (p v))
  have card := forward_interval_card (n:=n) (lo:=1) (hi:=k+jw) (by omega) u
  have lower : k ≤ N.card := card_outneighbors_on_index G p (p u) (degree _)
    (no_exit_means_inside (Finset.mem_compl.mp hu))
  have sub : N ⊆ A := by
    intro v hv
    have b := chord_distance_general G oriented girth p inj cyc u v (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨b.1,by have := b.2; omega⟩⟩
  have e : Finset.univ.filter (fun v : Fin n =>
      (1 ≤ (v-u).val ∧ (v-u).val ≤ k+jw) ∧ ¬ G.Adj (p u) (p v)) = A \ N := by
    ext v
    simp [A,N]
  rw [e,Finset.card_sdiff_of_subset sub]
  change A.card = k+jw+1-1 at card
  omega


theorem link_row_bound {n k jw : ℕ} [NeZero n] (len : n=2*k-1)
    (B : Finset (Fin n)) (row : ∀ u ∈ B, B.card ≤ (B.filter (link k jw u)).card+(jw+1)) :
    B.card ≤ 2*jw+1 := by
  have hs := oriented_sum_bound B (link k jw) (link_oriented len)
  have hr := Finset.sum_le_sum (s:=B) row
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hr
  by_contra! large
  have lt := Nat.mul_lt_mul_of_pos_left large (show 0 < B.card by omega)
  have e1 : B.card*(jw+1) = B.card*jw + B.card := by ring
  have e2 : B.card*(2*jw+1) = 2*(B.card*jw) + B.card := by ring
  omega

private abbrev longStep {n : ℕ} (k jw : ℕ) (u v : Fin n) : Prop :=
  jw+2≤(v-u).val ∧ (v-u).val≤k+jw

theorem long_return_forbidden {V : Type} {n k jw t : ℕ} [NeZero n] (G : Digraph V)
    (hk : 2*jw+3≤k) (len : n=2*k-1)
    (girth : ∀ r, r+1<k-jw → ¬HasCycle G r)
    {p : Fin n → V} (ip : Function.Injective p) (ap : ∀ i, G.Adj (p i) (p (i+1)))
    {s v : Fin n} (hv : longStep k jw s v) (arc : G.Adj (p s) (p v))
    (ht : t≤k-jw-3) : ¬G.Adj (p v) (p (v+cycleIndex (n-(v-s).val-t))) := by
  have lv := hv.1
  have uv := hv.2
  have ne : s≠v := fun e => by subst v; simp at lv
  have rev := opposite_distances ne
  have trev : t<(s-v).val := by omega
  have tn : t<n := by omega
  let a := s-cycleIndex t
  let p0 := fun i : ℕ => p (a+cycleIndex i)
  have hp : SimplePath G t p0 := cyclic_run G p ip ap a tn
  have p0t : p0 t=p s := by simp [p0,a]
  have p00 : p0 0=p a := by simp [p0,cycleIndex_zero]
  have fresh (i : ℕ) (hi : i≤t) : p0 i≠p v := by
    intro eq
    have e : s-cycleIndex t+cycleIndex i = v := ip eq
    have e' : s-v=cycleIndex (t-i) := by rw [← e,cycleIndex_sub hi]; abel
    have vd := congrArg Fin.val e'
    rw [cycleIndex_val (by omega)] at vd
    omega
  have aa : a=v+cycleIndex (n-(v-s).val-t) := by
    have e : n-(v-s).val=(s-v).val := by omega
    have hv0 : t≤(s-v).val := by omega
    rw [e,cycleIndex_sub hv0,cycle_displacement]
    dsimp [a]
    abel
  intro ret
  let q := joined t p0 (fun _ => p v)
  have qp : SimplePath G (t+1) q := by
    simpa [q] using simple_join hp (q:=fun _ => p v) (n:=0) ⟨by omega,by omega⟩
      (fun i hi _ _ => fresh i hi) (by simpa [p0t] using arc)
  have q0 : q 0=p a := (joined_left (Nat.zero_le t)).trans p00
  have qe : q (t+1)=p v := joined_right t 0
  exact girth (t+1) (by omega) ⟨q,qp,by rwa [qe,q0,aa]⟩

theorem long_incoming_none {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {n k jw : ℕ} [NeZero n] (hk : 2*jw+3≤k) (len : n=2*k-1)
    (ori : IsOriented G) (degree : ∀ v, k≤outdegree G v)
    (girth : ∀ r, r+1<k-jw → ¬HasCycle G r)
    {p : Fin n → V} (ip : Function.Injective p) (ap : ∀ i, G.Adj (p i) (p (i+1)))
    {v : Fin n} (vA : v∈(exitIndices G p)ᶜ) :
    (Finset.univ.filter (fun s : Fin n => longStep k jw s v ∧ G.Adj (p s) (p v))).card ≤ 0 := by
  classical
  let M := (Finset.Icc 1 (k+jw)).filter (fun d => ¬G.Adj (p v) (p (v+cycleIndex d)))
  let f := fun d : ℕ => v+cycleIndex (n:=n) d
  have up : M.card≤jw := by
    let I := Finset.univ.filter (fun u : Fin n =>
      (1≤(u-v).val ∧ (u-v).val≤k+jw) ∧ ¬G.Adj (p v) (p u))
    have leI : (M.image f).card ≤ I.card := Finset.card_le_card (by
      intro a ha
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨range,abs⟩ := Finset.mem_filter.mp hd
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp range
      have dv : (f d-v).val=d := by
        rw [show f d-v=cycleIndex d by dsimp [f]; abel,cycleIndex_val (by omega)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨by omega,by omega⟩,abs⟩)
    have inj : Set.InjOn f M := by
      intro x hx y hy e
      have hxL := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
      have hyL := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
      have h := congrArg Fin.val (add_left_cancel e)
      rwa [cycleIndex_val (by omega),cycleIndex_val (by omega)] at h
    rw [Finset.card_image_of_injOn inj] at leI
    exact leI.trans (nonexit_row_omissions G hk len ori degree girth p ip ap v vA)
  have forb {s : Fin n} (hs : longStep k jw s v ∧ G.Adj (p s) (p v)) (t : ℕ)
      (ht : t≤k-jw-3) (lo : 1≤n-(v-s).val-t) (hi : n-(v-s).val-t≤k+jw) :
      n-(v-s).val-t ∈ M :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi⟩,
      long_return_forbidden G hk len girth ip ap hs.1 hs.2 ht⟩
  by_contra! nonempty
  obtain ⟨s,hs⟩ := Finset.card_pos.mp nonempty
  obtain ⟨ld,ud⟩ := (Finset.mem_filter.mp hs).2.1
  have vs := (v-s).isLt
  let a := n-(v-s).val-(k-jw-3)
  have inc : Finset.Icc a (a+jw) ⊆ M := by
    intro t ht
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp ht
    have e : n-(v-s).val-(n-(v-s).val-t)=t := by dsimp [a] at lo hi; omega
    have ft := forb (Finset.mem_filter.mp hs).2 (n-(v-s).val-t)
      (by dsimp [a] at lo hi; omega) (by dsimp [a] at lo hi; omega) (by dsimp [a] at lo hi; omega)
    rwa [e] at ft
  have c := Finset.card_le_card inc
  rw [Nat.card_Icc] at c
  omega


theorem long_outgoing_min {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {n k jw : ℕ} [NeZero n] (hk : 2*jw+3≤k) (len : n=2*k-1)
    (ori : IsOriented G) (degree : ∀ x, k≤outdegree G x)
    (girth : ∀ r, r+1<k-jw → ¬HasCycle G r)
    {p : Fin n → V} (ip : Function.Injective p) (ap : ∀ i, G.Adj (p i) (p (i+1)))
    {u : Fin n} (uA : u∈(exitIndices G p)ᶜ) :
    k-jw-1≤(Finset.univ.filter (fun v : Fin n => longStep k jw u v ∧ G.Adj (p u) (p v))).card := by
  classical
  let N := Finset.univ.filter (fun v : Fin n => G.Adj (p u) (p v))
  let S := Finset.univ.filter (fun v : Fin n => 1≤(v-u).val ∧ (v-u).val≤jw+1)
  let L := Finset.univ.filter (fun v : Fin n => longStep k jw u v ∧ G.Adj (p u) (p v))
  have sub : N ⊆ S∪L := by
    intro v vn
    have arc := (Finset.mem_filter.mp vn).2
    obtain ⟨lo,hi⟩ := chord_distance_general G ori girth p ip ap u v arc
    by_cases o : (v-u).val≤jw+1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo,o⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨by omega,by omega⟩,arc⟩)
  have cardS : S.card=jw+1 := forward_interval_card (by omega) u
  have cardN : k≤N.card := card_outneighbors_on_index G p _ (degree _) (no_exit_means_inside (Finset.mem_compl.mp uA))
  have ct := (cardN.trans (Finset.card_le_card sub)).trans (Finset.card_union_le _ _)
  change k-jw-1≤L.card
  omega

theorem two_row_doublecount {n lo aCap bCap : ℕ} [NeZero n]
    (B : Finset (Fin n)) (R : Fin n → Fin n → Prop) [DecidableRel R]
    (rows : ∀ u∈Bᶜ, lo≤(Finset.univ.filter (R u)).card)
    (inA : ∀ v∈Bᶜ, ((Bᶜ).filter (fun u => R u v)).card≤aCap)
    (inB : ∀ v∈B, ((Bᶜ).filter (fun u => R u v)).card≤bCap) :
    Bᶜ.card*lo≤Bᶜ.card*aCap+B.card*bCap := by
  classical
  let A := Bᶜ
  have lower : A.card*lo≤(pairs A Finset.univ R).card := by
    rw [pairs_sum]
    have e := Finset.sum_le_sum (s:=A) rows
    simpa using e
  have exactSum (D : Finset (Fin n)) : (pairs A D R).card =
      ∑ v∈D,(A.filter (fun u => R u v)).card := by
    rw [pairs_sum]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have ua : (pairs A A R).card≤A.card*aCap := by
    rw [exactSum]
    simpa using Finset.sum_le_sum (s:=A) inA
  have ub : (pairs A B R).card≤B.card*bCap := by
    rw [exactSum]
    simpa using Finset.sum_le_sum (s:=B) inB
  have sub : pairs A Finset.univ R ⊆ pairs A A R ∪ pairs A B R := by
    rintro ⟨u,v⟩ hv
    obtain ⟨uA,_,arc⟩ := mem_pairs.mp hv
    by_cases vB : v∈B
    · exact Finset.mem_union_right _ (mem_pairs.mpr ⟨uA,vB,arc⟩)
    · exact Finset.mem_union_left _ (mem_pairs.mpr ⟨uA,Finset.mem_compl.mpr vB,arc⟩)
  exact ((lower.trans (Finset.card_le_card sub)).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add ua ub)


theorem no_odd_cycle_window {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {n k jw : ℕ} [NeZero n] (hk : jw*jw+2*jw+3≤k) (len : n=2*k-1)
    (ori : IsOriented G) (degree : ∀ v, k≤outdegree G v)
    (girth : ∀ r, r+1<k-jw → ¬HasCycle G r)
    (noPath : ¬HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    (p : Fin n → V) (ip : Function.Injective p) (ap : ∀ i, G.Adj (p i) (p (i+1))) : False := by
  classical
  have jj : jw ≤ jw*jw := Nat.le_mul_self jw
  have hk' : 2*jw+3 ≤ k := by omega
  let B := exitIndices G p
  let A := Bᶜ
  let R : Fin n→Fin n→Prop := fun u v => longStep k jw u v ∧ G.Adj (p u) (p v)
  have lnk : ∀ b∈B, B.card≤(B.filter (link k jw b)).card+(jw+1) :=
    exit_link_row G hk' len ori degree girth noPath connected ip ap
  have Bsmall := link_row_bound len B lnk
  have balance : A.card+B.card=n := by simp [A,add_comm]
  have out : ∀ a∈A, k-jw-1≤(Finset.univ.filter (R a)).card := fun _ h =>
    long_outgoing_min G hk' len ori degree girth ip ap h
  have inboundA : ∀ a∈A, (A.filter (fun u => R u a)).card≤0 := by
    intro a ha
    have sub : A.filter (fun u => R u a) ⊆ Finset.univ.filter (fun u => R u a) := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2⟩
    exact (Finset.card_le_card sub).trans (long_incoming_none G hk' len ori degree girth ip ap ha)
  have inboundB : ∀ b∈B, (A.filter (fun u => R u b)).card≤k-1 := by
    intro b _
    have sub : A.filter (fun u => R u b) ⊆ Finset.univ.filter (fun u => longStep k jw u b) := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.1⟩
    have ct := Finset.card_le_card sub
    have cap := backward_interval_card (lo:=jw+2) (hi:=k+jw) (by omega) b
    have e : k+jw+1-(jw+2)=k-1 := by omega
    exact ct.trans_eq (cap.trans e)
  have cnt := two_row_doublecount B R out inboundA inboundB
  change A.card*(k-jw-1)≤A.card*0+B.card*(k-1) at cnt
  rw [Nat.mul_zero, Nat.zero_add] at cnt
  -- arithmetic: A ≥ 2K, B ≤ 2jw+1 with K = k-jw-1 ≥ jw*jw+jw+2
  obtain ⟨K, hK⟩ : ∃ K, k = K+jw+1 := ⟨k-jw-1, by omega⟩
  subst hK
  have e1 : K+jw+1-jw-1 = K := by omega
  have e2 : K+jw+1-1 = K+jw := by omega
  rw [e1, e2] at cnt
  have Kbig : jw*jw+jw+2 ≤ K := by omega
  have Abig : 2*K ≤ A.card := by omega
  have l1 : 2*K*K ≤ A.card*K := Nat.mul_le_mul_right _ Abig
  have l2 : B.card*(K+jw) ≤ (2*jw+1)*(K+jw) := Nat.mul_le_mul_right _ Bsmall
  have l3 : (2*jw+1)*(K+jw) < 2*K*K := by nlinarith [Nat.mul_le_mul Kbig Kbig]
  omega

theorem window_connected {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {k jw : ℕ} (hk : jw*jw+2*jw+3≤k) (oriented : IsOriented G)
    (degree : ∀ v, k≤outdegree G v) (girth : ∀ r, r+1<k-jw → ¬HasCycle G r)
    (connected : ForwardConnected G) : HasDirectedPathOfLength G (2*k) := by
  by_contra noPath
  obtain ⟨r,len,cc⟩ := circumference_window G hk oriented degree girth noPath connected
  obtain ⟨p,ip,arcs⟩ := cycle_as_fin G cc
  exact no_odd_cycle_window G hk len oriented degree girth noPath connected p ip arcs

/-- **Girth window.** If `(jw+1)^2+2 ≤ k`, every finite oriented graph of minimum outdegree at
least `k` with no directed cycle of fewer than `k-jw` arcs has a directed path with `2k` arcs. -/
theorem girth_window {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {k jw : ℕ} (hk : jw*jw+2*jw+3 ≤ k) (oriented : IsOriented G)
    (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-jw → ¬ HasCycle G r) :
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
  have hGirth (r : ℕ) (hr : r+1 < k-jw) : ¬ HasCycle H r := by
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
  obtain ⟨p, hInj, path⟩ := window_connected H hk hOr hDegree hGirth hConnected
  exact ⟨fun i => (p i).val, fun _ _ e => hInj (Subtype.ext e), path⟩


open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.GirthWindow.Boundary

end OMA.GirthWindow.Main

namespace OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R4

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- Small degrees: `k ≤ 2`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    IsOriented G → (∀ v, k ≤ outdegree G v) → k ≤ 2 → HasDirectedPathOfLength G (2 * k)

/-- The open remainder: `k ≥ 3` and a directed cycle with `r+1` arcs, `r + ⌊√(k−2)⌋ < k`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    IsOriented G → (∀ v, k ≤ outdegree G v) → 3 ≤ k →
    (∃ r : ℕ, r + Nat.sqrt (k-2) < k ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)) →
    HasDirectedPathOfLength G (2 * k)

/-- The girth-window case, proved: `k ≥ 3` and no short directed cycle. -/
theorem window_case (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ) (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v) (three : 3 ≤ k)
    (noShort : ¬ ∃ r : ℕ, r + Nat.sqrt (k-2) < k ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)) :
    HasDirectedPathOfLength G (2 * k) := by
  obtain ⟨t, ht⟩ : ∃ t, Nat.sqrt (k-2) = t+1 :=
    ⟨Nat.sqrt (k-2) - 1, by have := Nat.le_sqrt.mpr (show 1*1 ≤ k-2 by omega); omega⟩
  have sq : Nat.sqrt (k-2) * Nat.sqrt (k-2) ≤ k-2 := Nat.sqrt_le (k-2)
  rw [ht] at sq
  have e : (t+1)*(t+1) = t*t+2*t+1 := by ring
  apply OMA.GirthWindow.Main.girth_window G (jw := t) (by omega) oriented degree
  intro r hr cycle
  obtain ⟨q, path, close⟩ := cycle
  exact noShort ⟨r, by omega, q, path.1, path.2, close⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree.main := by
  intro small rest V _ _ G _ k oriented degree
  by_cases hk : k ≤ 2
  · exact small V G k oriented degree hk
  · by_cases short : ∃ r : ℕ, r + Nat.sqrt (k-2) < k ∧ ∃ q : ℕ → V,
        (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
        (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)
    · exact rest V G k oriented degree (by omega) short
    · exact window_case V G k oriented degree (by omega) short

end OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R4
