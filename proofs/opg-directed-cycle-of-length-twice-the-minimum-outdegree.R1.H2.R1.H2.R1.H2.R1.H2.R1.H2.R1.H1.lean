import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @realTaki

/-!
# The exact girth k−3 boundary of Thomassé, for k ≥ 8

We use the maximum-break longest-path idea of Cheng–Keevash, arXiv:2402.16776.
The graph arguments below are elementary. The new small-set obstruction
uses a shortest cycle with at most three vertices outside it, and the
final contradiction counts long arcs whose return offsets are forbidden.
No finite search of graphs or use of the open conjecture is involved.
-/

/-! ## Supporting path, cycle, and finite-counting lemmas -/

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

def cycleIndex {n : ℕ} [NeZero n] (i : ℕ) : Fin n :=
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

end OMA.ThomasseGirthBoundary

namespace OMA.ThomasseGirthMinusOne

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

open OMA.ThomasseGirthBoundary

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

end OMA.ThomasseGirthMinusOne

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

end OMA.ThomasseGirthMinusOne

namespace OMA.ThomasseGirthMinusOne

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

open OMA.ThomasseGirthBoundary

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

end OMA.ThomasseGirthMinusOne

namespace OMA.ThomasseGirthMinusOne

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

open OMA.ThomasseGirthBoundary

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

end OMA.ThomasseGirthMinusOne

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

end OMA.ThomasseGirthMinusOne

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

end OMA.ThomasseGirthMinusOne

/-! ## PathTools -/

namespace OMA.ThomasseGirthMinusTwo

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne

def joined {V : Type} (m : ℕ) (p q : ℕ → V) : ℕ → V :=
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

def verts {V : Type} (m : ℕ) (p : ℕ → V) : Set V :=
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


end OMA.ThomasseGirthMinusTwo

/-! ## Bridge -/

namespace OMA.ThomasseGirthMinusTwo

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne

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


end OMA.ThomasseGirthMinusTwo

/-! ## MaxBreak -/

namespace OMA.ThomasseGirthMinusTwo

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne

structure MaxBreak {V : Type} (G : Digraph V) where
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

def MaxBreak.order {V : Type} {G : Digraph V} (b : MaxBreak G) : ℕ := b.m-b.a+1

def MaxBreak.cycle {V : Type} {G : Digraph V} (b : MaxBreak G) : Fin b.order → V :=
  fun i => b.p (b.a+i.val)

instance {V : Type} {G : Digraph V} (b : MaxBreak G) : NeZero b.order :=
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

theorem MaxBreak.bounds {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 6 ≤ k) (oriented : IsOriented G)
    (degree : ∀ u, k ≤ outdegree G u)
    (girth : ∀ r, r+1 < k-2 → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (b : MaxBreak G) :
    1 ≤ b.a ∧ b.a ≤ 3 ∧ 2*k-3 ≤ b.order ∧ b.order ≤ 2*k-1 := by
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


end OMA.ThomasseGirthMinusTwo

/-! ## Escape -/

namespace OMA.ThomasseGirthMinusTwo

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne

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

theorem MaxBreak.prefix_endpoint_stays {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 6 ≤ k) (degree : ∀ u, k ≤ outdegree G u)
    (girth : ∀ r, r+1 < k-2 → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    (b : MaxBreak G) (a0 : 1 ≤ b.a) (big : 2*k-3 ≤ b.order) :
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


end OMA.ThomasseGirthMinusTwo

/-! ## SmallSet -/

namespace OMA.ThomasseGirthMinusTwo

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne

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

theorem small_set_degree {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 6 ≤ k) (size : Fintype.card V ≤ k)
    (oriented : IsOriented G) (girth : ∀ r, r+1 < k-2 → ¬ HasCycle G r) :
    ∃ x, outdegree G x ≤ 1 := by
  classical
  by_contra! all
  have deg (x : V) : 2 ≤ outdegree G x := by have := all x; omega
  have hasCycle := some_cycle G (fun x => by have := deg x; omega)
  let r := Nat.find hasCycle
  have cycle : HasCycle G r := Nat.find_spec hasCycle
  let n := r+1
  have sh (t : ℕ) (ht : t+1 < n) : ¬ HasCycle G t := Nat.find_min hasCycle (by unfold n at ht; omega)
  have nlow : k-2 ≤ n := by
    by_contra! h
    exact girth r h cycle
  have : NeZero n := ⟨by simp [n]⟩
  obtain ⟨c,inj,arcs⟩ := cycle_as_fin G cycle
  let C : Finset V := Finset.univ.image c
  let R : Finset V := Cᶜ
  have Ccard : C.card=n := by simp [C, Finset.card_image_of_injective _ inj, n]
  have Rcard : R.card≤2 := by
    have allCards : C.card+R.card=Fintype.card V := by simp [R]
    omega
  have memC (x : V) : x ∈ C ↔ x ∈ Set.range c := by simp [C]
  have memR (x : V) : x ∈ R ↔ x ∉ Set.range c := by simp [R, memC]
  have outOfEach (i : Fin n) : ∃ x∈R, G.Adj (c i) x := by
    by_contra! no
    have bound := outdegree_le_one_of_only_neighbor G (x:=c i) (y:=c (i+1)) (by
      intro x arc
      have inside : x∈Set.range c := by
        by_contra bad
        exact no x ((memR _).2 bad) arc
      obtain ⟨j,rfl⟩ := inside
      obtain ⟨lo,hi⟩ := chord_distance_general G oriented sh c inj arcs i j arc
      have e : (j-i).val=1 := by omega
      rcases within_two_successors lo (by omega : (j-i).val≤2) with one | two
      · rw [one]
      · have e2 : j-i=2 := by rw [two]; abel
        have ve : (j-i).val=2 := by rw [e2]; change 2 % n=2; exact Nat.mod_eq_of_lt (by omega)
        omega)
    have := deg (c i)
    omega
  obtain ⟨z,hz,_⟩ := outOfEach 0
  have Rpos : 0 < R.card := Finset.card_pos.mpr ⟨z,hz⟩
  by_cases one : R.card=1
  · obtain ⟨x,eqR⟩ := Finset.card_eq_one.mp one
    have into (i : Fin n) : G.Adj (c i) x := by
      obtain ⟨t,ht,arc⟩ := outOfEach i
      rw [eqR, Finset.mem_singleton] at ht
      simpa [ht] using arc
    have bound := outdegree_le_one_of_only_neighbor G (x:=x) (y:=x) (by
      intro y arc
      by_contra! ne
      have noy : y∉R := by simp [eqR,ne]
      have hy : y∈Set.range c := by simpa [memR] using noy
      obtain ⟨i,rfl⟩ := hy
      exact oriented _ _ arc (into i))
    have := deg x
    omega
  have eqTwo : R.card=2 := by omega
  obtain ⟨u,v,une,eqR⟩ := Finset.card_eq_two.mp eqTwo
  have choices : ∃ x y : V, x≠y ∧ R = {x,y} ∧ ¬G.Adj y x := by
    by_cases arc : G.Adj v u
    · exact ⟨v,u,une.symm,by rw [eqR,Finset.pair_comm],oriented _ _ arc⟩
    · exact ⟨u,v,une,eqR,arc⟩
  obtain ⟨x,y,ne,Rxy,noYX⟩ := choices
  have Rcases (z : V) : z ∈ R ↔ z=x ∨ z=y := by rw [Rxy]; simp
  have xout : x ∉ Set.range c := (memR _).1 ((Rcases _).2 (Or.inl rfl))
  have yout : y ∉ Set.range c := (memR _).1 ((Rcases _).2 (Or.inr rfl))
  have xOnly (noCX : ∀ i, ¬ G.Adj x (c i)) : False := by
    have bound := outdegree_le_one_of_only_neighbor G (x:=x) (y:=y) (by
      intro z arc
      by_cases zin : z∈Set.range c
      · obtain ⟨i,rfl⟩ := zin
        exact (noCX i arc).elim
      · rcases (Rcases _).1 ((memR _).2 zin) with rfl | same
        · exact (oriented _ _ arc arc).elim
        · exact same)
    have := deg x
    omega
  by_cases clearly : ∀ i, ¬G.Adj (c i) y
  · apply xOnly
    intro i arc
    obtain ⟨z,hz,az⟩ := outOfEach i
    rcases (Rcases _).1 hz with rfl | rfl
    · exact oriented _ _ arc az
    · exact clearly i az
  push Not at clearly
  obtain ⟨i,iy⟩ := clearly
  let N := Finset.univ.filter (fun j : Fin n => G.Adj y (c j))
  have yi (z : V) (a : G.Adj y z) : z∈Set.range c := by
    by_contra bad
    rcases (Rcases _).1 ((memR _).2 bad) with rfl | rfl
    · exact noYX a
    · exact oriented _ _ a a
  have Nbig : 2 ≤ N.card := card_outneighbors_on_index G c y (deg y) yi
  have force (b : Fin n) (byarc : G.Adj (c b) y) : N = {b+1,b+2} := by
    apply Finset.eq_of_subset_of_card_le _ (Finset.card_le_two.trans Nbig)
    intro j hj
    have ret := (Finset.mem_filter.mp hj).2
    obtain ⟨lo,hi⟩ := shortest_one_outer_step oriented sh inj arcs yout byarc ret
    exact Finset.mem_insert.mpr (by simpa using within_two_successors lo hi)
  have unique (b : Fin n) (byarc : G.Adj (c b) y) : b=i :=
    two_succ_pair_unique (by omega) ((force b byarc).symm.trans (force i iy))
  apply xOnly
  intro j xj
  have sub : (Finset.univ : Finset (Fin n)).erase i ⊆ {j-1,j-2} := by
    intro b hb
    have neBI := (Finset.mem_erase.mp hb).1
    obtain ⟨z,hz,az⟩ := outOfEach b
    rcases (Rcases _).1 hz with rfl | rfl
    · obtain ⟨lo,hi⟩ := shortest_one_outer_step oriented sh inj arcs xout az xj
      exact Finset.mem_insert.mpr (by simpa using within_two_predecessors lo hi)
    · exact (neBI (unique b az)).elim
  have small := (Finset.card_le_card sub).trans Finset.card_le_two
  have big : ((Finset.univ : Finset (Fin n)).erase i).card + 1=n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  omega


end OMA.ThomasseGirthMinusTwo

/-! ## Circumference -/

namespace OMA.ThomasseGirthMinusTwo

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne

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

theorem circumference_minus_two {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 6 ≤ k)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-2 → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G) :
    ∃ r, r+1=2*k-1 ∧ HasCycle G r := by
  classical
  obtain ⟨b⟩ := max_break_exists G (by omega) degree noPath
  obtain ⟨apos,amax,clow,chigh⟩ := b.bounds G hk oriented degree girth noPath
  have wClosed := b.prefix_endpoint_only_cycle girth (by omega)
    (b.prefix_endpoint_stays G hk degree girth noPath connected apos clow)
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
  have hGirth (r : ℕ) (hr : r+1 < k-2) : ¬ HasCycle H r := by
    rintro ⟨q,p,e⟩
    exact girth r hr ⟨fun i => (q i).val,
      ⟨fun i j hi hj same => p.1 i j hi hj (Subtype.ext same),p.2⟩,e⟩
  obtain ⟨s,hs⟩ := small_set_degree H hk (by omega) ho hGirth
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


end OMA.ThomasseGirthMinusTwo

/-! ## Rows -/

namespace OMA.ThomasseGirthMinusTwo
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne

abbrev link {n : ℕ} (k : ℕ) (b a : Fin n) : Prop :=
  1 ≤ (b-a).val ∧ (b-a).val ≤ k-4

theorem link_oriented {k n : ℕ} [NeZero n] (len : n=2*k-1) :
    ∀ a b : Fin n, link k a b → ¬ link k b a := by
  intro a b ab ba
  exact nearBack_oriented len a b ⟨ab.1,by have := ab.2; omega⟩
    ⟨ba.1,by have := ba.2; omega⟩

theorem exit_link_row {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {k n : ℕ} [NeZero n] (hk : 6 ≤ k) (len : n=2*k-1)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-2 → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    {p : Fin n → V} (inj : Function.Injective p)
    (cyc : ∀ i, G.Adj (p i) (p (i+1))) (b : Fin n) (hb : b ∈ exitIndices G p) :
    (exitIndices G p).card ≤ ((exitIndices G p).filter (link k b)).card+3 := by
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
  let I := Finset.univ.filter (fun j : Fin n => (b-j).val < k-4)
  let bad := B.filter (fun j => j ≠ b ∧ ¬ link k b j)
  let shift : Fin n → Fin n := (·+1)
  have shiftInj : Function.Injective shift := fun _ _ h => add_right_cancel h
  have iCard : I.card = k-4 := short_back_card (by omega) b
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
    change (b-(z+1)).val < k-4 at front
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
  have atMostTwo : bad.card ≤ 2 := by omega
  let good := B.filter (link k b)
  have sub : B ⊆ (good∪bad)∪{b} := by
    intro j hj
    by_cases same : j=b
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr same)
    · apply Finset.mem_union_left
      by_cases close : link k b j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,close⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,same,close⟩)
  have upper := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hbnd := Finset.card_union_le good bad
  rw [Finset.card_singleton] at upper
  change B.card ≤ good.card+3
  omega

theorem nonexit_row_omissions {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {n k : ℕ} [NeZero n] (hk : 6 ≤ k) (len : n=2*k-1)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-2 → ¬ HasCycle G r)
    (p : Fin n → V) (inj : Function.Injective p)
    (cyc : ∀ i, G.Adj (p i) (p (i+1)))
    (u : Fin n) (hu : u ∈ (exitIndices G p)ᶜ) :
    (Finset.univ.filter (fun v : Fin n =>
      (1 ≤ (v-u).val ∧ (v-u).val ≤ k+2) ∧ ¬ G.Adj (p u) (p v) )).card ≤ 2 := by
  classical
  let A := Finset.univ.filter (fun v : Fin n => 1 ≤ (v-u).val ∧ (v-u).val ≤ k+2)
  let N := Finset.univ.filter (fun v : Fin n => G.Adj (p u) (p v))
  have card := forward_interval_card (n:=n) (lo:=1) (hi:=k+2) (by omega) u
  have lower : k ≤ N.card := card_outneighbors_on_index G p (p u) (degree _)
    (no_exit_means_inside (Finset.mem_compl.mp hu))
  have sub : N ⊆ A := by
    intro v hv
    have b := chord_distance_general G oriented girth p inj cyc u v (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨b.1,by have := b.2; omega⟩⟩
  have e : Finset.univ.filter (fun v : Fin n =>
      (1 ≤ (v-u).val ∧ (v-u).val ≤ k+2) ∧ ¬ G.Adj (p u) (p v)) = A \ N := by
    ext v
    simp [A,N]
  rw [e,Finset.card_sdiff_of_subset sub]
  change A.card = k+2+1-1 at card
  omega


theorem link_row_bound {n k : ℕ} [NeZero n] (len : n=2*k-1)
    (B : Finset (Fin n)) (row : ∀ u ∈ B, B.card ≤ (B.filter (link k u)).card+3) :
    B.card ≤ 5 := by
  have hs := oriented_sum_bound B (link k) (link_oriented len)
  have hr := Finset.sum_le_sum (s:=B) row
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hr
  by_contra! large
  have := Nat.mul_lt_mul_of_pos_left large (show 0 < B.card by omega)
  omega

end OMA.ThomasseGirthMinusTwo

/-! ## Clashes -/

namespace OMA.ThomasseGirthMinusTwo
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne

abbrev eligible {n : ℕ} (k : ℕ) (u v : Fin n) : Prop :=
  1 ≤ (v-u).val ∧ (v-u).val ≤ k+2

abbrev clash {n : ℕ} (k : ℕ) (u v : Fin n) : Prop :=
  k-3 ≤ (v-u).val ∧ (v-u).val ≤ k+2

def pairs {V : Type} (A B : Finset V) (rel : V → V → Prop) [DecidableRel rel] : Finset (V × V) :=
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

theorem pairs_swap {V : Type} [DecidableEq V] (A B : Finset V)
    (rel : V → V → Prop) [DecidableRel rel] (symm : ∀ u v, rel u v → rel v u) :
    (pairs A B rel).image Prod.swap = pairs B A rel := by
  classical
  ext ⟨u,v⟩
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hz,e⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨hv,hu,arc⟩ := mem_pairs.mp hz
    exact mem_pairs.mpr ⟨hu,hv,symm _ _ arc⟩
  · intro h
    obtain ⟨hu,hv,arc⟩ := mem_pairs.mp h
    exact Finset.mem_image.mpr ⟨(v,u),mem_pairs.mpr ⟨hv,hu,symm _ _ arc⟩,rfl⟩

theorem clash_ne {n k : ℕ} [NeZero n] (hk : 6 ≤ k) {u v : Fin n}
    (h : clash k u v) : u ≠ v := by
  intro e
  subst v
  have lo := h.1
  simp at lo
  omega

theorem clash_symmetric {n k : ℕ} [NeZero n] (hk : 6 ≤ k) (len : n=2*k-1) :
    ∀ u v : Fin n, clash k u v → clash k v u := by
  intro u v h
  have sum := opposite_distances (clash_ne hk h)
  exact ⟨by have := h.2; omega,by have := h.1; omega⟩

theorem clash_eligible {n k : ℕ} (hk : 6 ≤ k) {u v : Fin n}
    (h : clash k u v) : eligible k u v :=
  ⟨by have := h.1; omega,h.2⟩

/-- Exact relation on ordered pairs, retaining the correction for conflicts
whose two endpoints are both exit vertices. -/
theorem clash_exact {n k : ℕ} [NeZero n] (hk : 6 ≤ k) (len : n=2*k-1)
    (B : Finset (Fin n)) :
    (pairs Bᶜ Bᶜ (clash k)).card + 12*B.card =
      6*n + (pairs B B (clash k)).card := by
  classical
  let Full := pairs (Finset.univ : Finset (Fin n)) Finset.univ (clash k)
  let Q := pairs Bᶜ Bᶜ (clash k)
  let L := pairs B Finset.univ (clash k)
  let R := pairs Finset.univ B (clash k)
  have hs : k+2+1-(k-3)=6 := by omega
  have full : Full.card=6*n := by
    have h := offset_pairs_card (n:=n) (lo:=k-3) (hi:=k+2) (by omega) Finset.univ
    rw [Finset.card_univ,Fintype.card_fin,hs,Nat.mul_comm] at h
    exact h
  have lc : L.card=6*B.card := by
    have h := offset_pairs_card (n:=n) (lo:=k-3) (hi:=k+2) (by omega) B
    rw [hs,Nat.mul_comm] at h
    exact h
  have rc : R.card=6*B.card := by
    rw [← lc,← show L.image Prod.swap=R from pairs_swap _ _ _ (clash_symmetric hk len),
      Finset.card_image_of_injective _ Prod.swap_injective]
  have parts : Q ∪ (L ∪ R) = Full := by
    ext ⟨u,v⟩
    by_cases hu : u∈B <;> by_cases hv : v∈B <;>
      simp [Q,L,R,Full,mem_pairs,Finset.mem_union,hu,hv]
  have dis : Disjoint Q (L∪R) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ hu either
    obtain ⟨uB,vB,_⟩ := mem_pairs.mp hu
    rcases Finset.mem_union.mp either with first | second
    · exact (Finset.mem_compl.mp uB) (mem_pairs.mp first).1
    · exact (Finset.mem_compl.mp vB) (mem_pairs.mp second).2.1
  have inter : L ∩ R = pairs B B (clash k) := by
    ext ⟨u,v⟩
    simp only [L,R,Finset.mem_inter,mem_pairs,Finset.mem_univ,true_and]
    tauto
  have addParts := Finset.card_union_of_disjoint dis
  rw [parts,full] at addParts
  have aux := Finset.card_union_add_card_inter L R
  rw [inter,lc,rc] at aux
  change Q.card + 12*B.card = _
  omega

/-- All eligible missing directed arcs out of nonexit vertices, ordered by tail. -/
noncomputable def missed {n : ℕ} (k : ℕ) (B : Finset (Fin n))
    (rel : Fin n → Fin n → Prop) [DecidableRel rel] : Finset (Fin n × Fin n) :=
  pairs Bᶜ Finset.univ (fun u v => eligible k u v ∧ ¬ rel u v)

/-- Missing directions belonging to pairs of nonexit vertices in mutual conflict. -/
noncomputable def missedClash {n : ℕ} (k : ℕ) (B : Finset (Fin n))
    (rel : Fin n → Fin n → Prop) [DecidableRel rel] : Finset (Fin n × Fin n) :=
  pairs Bᶜ Bᶜ (fun u v => clash k u v ∧ ¬ rel u v)

theorem missed_clash_subset {n k : ℕ} (hk : 6 ≤ k) (B : Finset (Fin n))
    (rel : Fin n → Fin n → Prop) [DecidableRel rel] : missedClash k B rel ⊆ missed k B rel := by
  rintro ⟨u,v⟩ h
  obtain ⟨uA,_,hc,hr⟩ := mem_pairs.mp h
  exact mem_pairs.mpr ⟨uA,Finset.mem_univ _,clash_eligible hk hc,hr⟩

theorem missed_clash_cover {n k : ℕ} [NeZero n] (hk : 6 ≤ k) (len : n=2*k-1)
    (B : Finset (Fin n)) (rel : Fin n → Fin n → Prop) [DecidableRel rel]
    (oriented : ∀ u v, rel u v → ¬ rel v u) :
    missedClash k B rel ∪ (missedClash k B rel).image Prod.swap =
      pairs Bᶜ Bᶜ (clash k) := by
  classical
  ext ⟨u,v⟩
  constructor
  · intro h
    rcases Finset.mem_union.mp h with straight | flipped
    · obtain ⟨uA,vA,con,_⟩ := mem_pairs.mp straight
      exact mem_pairs.mpr ⟨uA,vA,con⟩
    · obtain ⟨⟨x,y⟩,hm,e⟩ := Finset.mem_image.mp flipped
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨vA,uA,con,_⟩ := mem_pairs.mp hm
      exact mem_pairs.mpr ⟨uA,vA,clash_symmetric hk len _ _ con⟩
  · intro h
    obtain ⟨uA,vA,con⟩ := mem_pairs.mp h
    by_cases ar : rel u v
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(v,u),
        mem_pairs.mpr ⟨vA,uA,clash_symmetric hk len _ _ con,oriented u v ar⟩,rfl⟩)
    · exact Finset.mem_union_left _ (mem_pairs.mpr ⟨uA,vA,con,ar⟩)

theorem missed_total {n k : ℕ} [NeZero n] (B : Finset (Fin n)) (rel : Fin n → Fin n → Prop) [DecidableRel rel]
    (rows : ∀ u ∈ Bᶜ, (Finset.univ.filter (fun v => eligible k u v ∧ ¬ rel u v)).card ≤ 2) :
    (missed k B rel).card ≤ 2*Bᶜ.card := by
  classical
  unfold missed
  rw [pairs_sum]
  have bd := Finset.sum_le_sum (s:=Bᶜ) rows
  simpa [Nat.mul_comm] using bd

theorem clash_budget {n k : ℕ} [NeZero n] (hk : 6 ≤ k) (len : n=2*k-1)
    (B : Finset (Fin n)) (rel : Fin n → Fin n → Prop) [DecidableRel rel]
    (oriented : ∀ u v, rel u v → ¬ rel v u)
    (rows : ∀ u ∈ Bᶜ, (Finset.univ.filter (fun v => eligible k u v ∧ ¬ rel u v)).card ≤ 2) :
    2*n + (pairs B B (clash k)).card ≤ 8*B.card := by
  classical
  have both := clash_exact hk len B
  have cover := missed_clash_cover hk len B rel oriented
  have union := Finset.card_union_le (missedClash k B rel) ((missedClash k B rel).image Prod.swap)
  have flip := Finset.card_image_le (s:=missedClash k B rel) (f:=Prod.swap)
  rw [cover] at union
  have sub := Finset.card_le_card (missed_clash_subset hk B rel)
  have total := missed_total B rel rows
  have sum : B.card+Bᶜ.card=n := by simp
  omega

end OMA.ThomasseGirthMinusTwo

/-! ## Links -/

namespace OMA.ThomasseGirthMinusTwo
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne

theorem cycleIndex_add {n : ℕ} [NeZero n] (a b : ℕ) :
    cycleIndex (n:=n) (a+b)=cycleIndex a+cycleIndex b := by
  apply Fin.ext
  exact Nat.add_mod a b n

theorem two_dist_cast {n : ℕ} [NeZero n] (a b c : Fin n) :
    cycleIndex ((a-b).val+(b-c).val)=a-c := by
  rw [cycleIndex_add,cycle_displacement,cycle_displacement]
  abel

theorem three_dist_mod {n : ℕ} [NeZero n] (a b c : Fin n) :
    ((a-b).val+(b-c).val+(c-a).val)%n=0 := by
  have h : cycleIndex ((a-b).val+(b-c).val+(c-a).val) = (0:Fin n) := by
    rw [cycleIndex_add,two_dist_cast,cycle_displacement]
    abel
  exact congrArg Fin.val h

theorem four_dist_mod {n : ℕ} [NeZero n] (a b c d : Fin n) :
    ((a-b).val+(b-c).val+(c-d).val+(d-a).val)%n=0 := by
  have h : cycleIndex ((a-b).val+(b-c).val+(c-d).val+(d-a).val) = (0:Fin n) := by
    rw [cycleIndex_add,cycleIndex_add,two_dist_cast,cycle_displacement,cycle_displacement]
    abel
  exact congrArg Fin.val h

theorem link_no_triangle {n k : ℕ} [NeZero n] (len : n=2*k-1)
    (kb : k ≤ 10) {a b c : Fin n}
    (ab : link k a b) (bc : link k b c) (ca : link k c a) : False := by
  have eq := three_dist_mod a b c
  obtain ⟨x1,x2⟩ := ab
  obtain ⟨y1,y2⟩ := bc
  obtain ⟨z1,z2⟩ := ca
  rw [Nat.mod_eq_of_lt (by omega)] at eq
  omega

/-- A 4-cycle in the short-link graph at cardinality four forces two diagonals
in the mutual-conflict relation. -/
theorem four_links_force_clashes {n k : ℕ} [NeZero n] (len : n=2*k-1)
    (kb : k≤8) (B : Finset (Fin n))
    {a b c d : Fin n} (ha : a∈B) (hb : b∈B) (hc : c∈B) (hd : d∈B)
    (ab : link k a b) (bc : link k b c) (cd : link k c d) (da : link k d a)
    (neqAB : a≠b) (neqAC : a≠c)
    (neqBC : b≠c) (neqBD : b≠d) (neqCD : c≠d) :
    4 ≤ (pairs B B (clash k)).card := by
  classical
  let x := (a-b).val
  let y := (b-c).val
  let z := (c-d).val
  let w := (d-a).val
  have ea : 1 ≤ x ∧ x≤k-4 := ab
  have eb : 1 ≤ y ∧ y≤k-4 := bc
  have ec : 1 ≤ z ∧ z≤k-4 := cd
  have ed : 1 ≤ w ∧ w≤k-4 := da
  have hmod : (x+y+z+w)%n=0 := four_dist_mod a b c d
  have upperN : n ≤ x+y+z+w := Nat.le_of_dvd (by omega) (Nat.dvd_iff_mod_eq_zero.mpr hmod)
  have keq : k=8 := by omega
  have neq : n=15 := by omega
  have sum : x+y+z+w=15 := by rw [neq] at hmod; omega
  have acDist : (a-c).val=x+y := by
    have e : cycleIndex (x+y)=a-c := two_dist_cast a b c
    rw [← e,cycleIndex_val (by omega)]
  have bdDist : (b-d).val=y+z := by
    have e : cycleIndex (y+z)=b-d := two_dist_cast b c d
    rw [← e,cycleIndex_val (by omega)]
  have ac : clash k c a := ⟨by omega,by omega⟩
  have bd : clash k d b := ⟨by omega,by omega⟩
  have ac' := clash_symmetric (by omega) len c a ac
  have bd' := clash_symmetric (by omega) len d b bd
  let S : Finset (Fin n × Fin n) := {(a,c),(c,a),(b,d),(d,b)}
  have four : S.card=4 := by
    simp [S,Finset.card_insert_of_notMem,neqAB,neqAC,neqBC,neqBD,neqCD,Ne.symm]
  have sub : S ⊆ pairs B B (clash k) := by
    intro p hp
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_pairs.mpr ⟨ha,hc,ac'⟩
    · exact mem_pairs.mpr ⟨hc,ha,ac⟩
    · exact mem_pairs.mpr ⟨hb,hd,bd'⟩
    · exact mem_pairs.mpr ⟨hd,hb,bd⟩
  exact four ▸ Finset.card_le_card sub

theorem link_clash_card {n k : ℕ} [NeZero n] (hk : 6 ≤ k) (len : n=2*k-1)
    (B : Finset (Fin n)) (row : ∀ u ∈ B, B.card ≤ (B.filter (link k u)).card+3)
    (budget : 2*n+(pairs B B (clash k)).card ≤ 8*B.card) :
    k=6 ∧ n=11 ∧ B.card=3 ∧ (pairs B B (clash k)).card≤2 := by
  classical
  have max5 := link_row_bound len B row
  have kb : k≤10 := by omega
  let W := {v // v∈B}
  let H : Digraph W := ⟨fun u v => link k u.val v.val⟩
  let K : Digraph (Fin n) := ⟨link k⟩
  have cardW : Fintype.card W=B.card := by simp [W]
  have ori : IsOriented H := fun u v => link_oriented len u.val v.val
  have out (x : W) : B.card ≤ outdegree H x + 3 := by
    have e := to_induced_outdegree K B x
    exact e ▸ row x.val x.property
  have noTri (cl : HasCycle H 2) : False := by
    obtain ⟨p,hp,closes⟩ := cl
    exact link_no_triangle len kb (hp.2 0 (by omega)) (hp.2 1 (by omega)) closes
  have short (r : ℕ) (sr : r+1<4) : ¬HasCycle H r := by
    by_cases sm : r+1<3
    · exact no_cycle_shorter_than_three ori r sm
    · have er : r=2 := by omega
      subst r
      exact noTri
  have not5 : B.card≠5 := by
    intro exact5
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x,hx⟩ := small_set_degree (k:=6) H (by omega) (by omega) ori short
    have := out x
    omega
  have not4 : B.card≠4 := by
    intro exact4
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨r,cl⟩ := some_cycle H (fun x => by have := out x; omega)
    have atLeast : 4≤r+1 := by by_contra! sm; exact short r sm cl
    obtain ⟨p,hp,closes⟩ := cl
    have atMost := path_order_le hp
    have re : r=3 := by omega
    subst r
    have inj (i j : ℕ) (hi : i≤3) (hj : j≤3) (h : i≠j) :
        (p i).val ≠ (p j).val := fun eq => h (hp.1 i j hi hj (Subtype.ext eq))
    have count := four_links_force_clashes len (by omega) B
      (p 0).property (p 1).property (p 2).property (p 3).property
      (hp.2 0 (by omega)) (hp.2 1 (by omega)) (hp.2 2 (by omega)) closes
      (inj 0 1 (by omega) (by omega) (by omega))
      (inj 0 2 (by omega) (by omega) (by omega))
      (inj 1 2 (by omega) (by omega) (by omega))
      (inj 1 3 (by omega) (by omega) (by omega))
      (inj 2 3 (by omega) (by omega) (by omega))
    have keq : k=8 := by
      -- A positive total of four short links already makes k at least 8.
      have x : link k (p 0).val (p 1).val := hp.2 0 (by omega)
      have y : link k (p 1).val (p 2).val := hp.2 1 (by omega)
      have z : link k (p 2).val (p 3).val := hp.2 2 (by omega)
      have w : link k (p 3).val (p 0).val := closes
      have dm := Nat.dvd_iff_mod_eq_zero.mpr (four_dist_mod (p 0).val (p 1).val (p 2).val (p 3).val)
      have lower := Nat.le_of_dvd (by have := x.1; omega) dm
      obtain ⟨_,xb⟩ := x
      obtain ⟨_,yb⟩ := y
      obtain ⟨_,zb⟩ := z
      obtain ⟨_,wb⟩ := w
      omega
    omega
  omega

end OMA.ThomasseGirthMinusTwo

/-! ## Normalize -/

namespace OMA.ThomasseGirthMinusTwo

def rotateIndices {n : ℕ} (B : Finset (Fin n)) (a : Fin n) : Finset (Fin n) :=
  B.image (·-a)

theorem rotated_mem {n : ℕ} [NeZero n] {B : Finset (Fin n)} {a x : Fin n} :
    x ∈ rotateIndices B a ↔ x+a ∈ B := by
  unfold rotateIndices
  constructor
  · intro h
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp h
    have same : x+a=z := by rw [← e,sub_add_cancel]
    exact same.symm ▸ hz
  · intro h
    exact Finset.mem_image.mpr ⟨x+a,h,by rw [add_sub_cancel_right]⟩

theorem rotate_clash_card {n k : ℕ} [NeZero n] (B : Finset (Fin n)) (a : Fin n) :
    (pairs (rotateIndices B a) (rotateIndices B a) (clash k)).card =
      (pairs B B (clash k)).card := by
  let f : Fin n × Fin n → Fin n × Fin n := fun z => (z.1-a,z.2-a)
  have eq : (pairs B B (clash k)).image f =
      pairs (rotateIndices B a) (rotateIndices B a) (clash k) := by
    ext ⟨u,v⟩
    constructor
    · intro h
      obtain ⟨⟨x,y⟩,hx,ex⟩ := Finset.mem_image.mp h
      obtain ⟨hx',hy',con⟩ := mem_pairs.mp hx
      change (x-a,y-a)=(u,v) at ex
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ex
      exact mem_pairs.mpr ⟨rotated_mem.mpr (by simpa),rotated_mem.mpr (by simpa),
        by simpa [clash] using con⟩
    · intro h
      obtain ⟨hu,hv,con⟩ := mem_pairs.mp h
      refine Finset.mem_image.mpr ⟨(u+a,v+a),
        mem_pairs.mpr ⟨rotated_mem.mp hu,rotated_mem.mp hv,?_⟩,by simp [f]⟩
      have vv : v+a-(u+a)=v-u := by abel
      simpa [clash,vv] using con
  rw [← eq,Finset.card_image_of_injective]
  rintro ⟨u,v⟩ ⟨x,y⟩ h
  obtain ⟨e,d⟩ := Prod.mk.inj h
  exact Prod.ext (sub_left_inj.mp e) (sub_left_inj.mp d)

abbrev CanonicalTriple (B : Finset (Fin 11)) : Prop :=
  B={0,1,2} ∨ B={0,1,3} ∨ B={0,2,3} ∨ B={0,2,4}

set_option maxHeartbeats 1000000 in
/-- The finite check concerns only the placements of the three marks. It neither
enumerates directed graphs nor assumes any invariance under reflections. -/
theorem base_triple_rotate (i j : Fin 11) :
    ({0,i,j} : Finset (Fin 11)).card=3 →
    (pairs ({0,i,j} : Finset (Fin 11)) {0,i,j} (clash 6)).card≤2 →
    ∃ a : Fin 11, CanonicalTriple (rotateIndices {0,i,j} a) := by
  fin_cases i <;> fin_cases j <;> decide

theorem triple_rotate (B : Finset (Fin 11)) (hc : B.card=3)
    (conflicts : (pairs B B (clash 6)).card≤2) :
    ∃ a : Fin 11, CanonicalTriple (rotateIndices B a) := by
  have bpos : 0 < B.card := by omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp bpos
  have two : (B.erase a).card=2 := by
    have := Finset.card_erase_add_one ha
    omega
  obtain ⟨b,c,_,eq⟩ := Finset.card_eq_two.mp two
  have bform : B={a,b,c} := by
    calc
      B=insert a (B.erase a) := (Finset.insert_erase ha).symm
      _={a,b,c} := by rw [eq]
  have rform : rotateIndices B a={0,b-a,c-a} := by
    rw [bform]
    simp [rotateIndices]
  have rc := rotate_clash_card (k:=6) B a
  have rcard : (rotateIndices B a).card=3 := by
    unfold rotateIndices
    rw [Finset.card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e),hc]
  rw [rform] at rc rcard
  obtain ⟨t,ct⟩ := base_triple_rotate (b-a) (c-a) rcard (rc.symm ▸ conflicts)
  have re : rotateIndices (rotateIndices B a) t=rotateIndices B (a+t) := by
    unfold rotateIndices
    rw [Finset.image_image]
    congr 1
    funext z
    dsimp [Function.comp_def]
    abel
  rw [← rform,re] at ct
  exact ⟨a+t, ct⟩

end OMA.ThomasseGirthMinusTwo

/-! ## Eleven -/

namespace OMA.ThomasseGirthMinusTwo
open OMA.ThomasseGirthMinusOne

noncomputable def extraMiss {n : ℕ} (k : ℕ) (B : Finset (Fin n))
    (rel : Fin n → Fin n → Prop) [DecidableRel rel] : Finset (Fin n × Fin n) :=
  missed k B rel \ missedClash k B rel

theorem extra_missing_mem {n k : ℕ} (B : Finset (Fin n))
    (rel : Fin n → Fin n → Prop) [DecidableRel rel] {u v : Fin n}
    (outU : u∉B) (allowed : eligible k u v) (noncore : v∈B ∨ ¬clash k u v)
    (abs : ¬rel u v) : (u,v) ∈ extraMiss k B rel := by
  apply Finset.mem_sdiff.mpr
  refine ⟨mem_pairs.mpr ⟨Finset.mem_compl.mpr outU,Finset.mem_univ _,allowed,abs⟩,?_⟩
  intro h
  obtain ⟨_,outside,cl,_⟩ := mem_pairs.mp h
  exact noncore.elim (fun m => (Finset.mem_compl.mp outside) m) (fun no => no cl)

theorem nonconsecutive_three {B : Finset (Fin 11)} (hc : B.card=3)
    (clash2 : (pairs B B (clash 6)).card=2)
    (rel : Fin 11 → Fin 11 → Prop) [DecidableRel rel]
    (oriented : ∀ u v, rel u v → ¬rel v u)
    (rows : ∀ u∈Bᶜ, (Finset.univ.filter (fun v => eligible 6 u v ∧ ¬rel u v)).card≤2)
    (cycle : ∀ u, rel u (u+1))
    (noTri : ∀ u v w, rel u v → rel v w → rel w u → False)
    (t : Fin 11) (tB : t∈B) (uA : t+1∉B) (vA : t+3∉B)
    (uv : eligible 6 (t+1) (t+3)) (notClash : ¬clash 6 (t+1) (t+3))
    (vt : eligible 6 (t+3) t) : False := by
  classical
  let M := missedClash 6 B rel
  let E := extraMiss 6 B rel
  have c := clash_exact (k:=6) (by decide : 6≤6) (by decide : 11=2*6-1) B
  have cover := missed_clash_cover (k:=6) (by decide) (by decide) B rel oriented
  have pairC : (pairs Bᶜ Bᶜ (clash 6)).card=32 := by omega
  have ct := Finset.card_union_le M (M.image Prod.swap)
  rw [cover, pairC, Finset.card_image_of_injective _ Prod.swap_injective] at ct
  have bound := missed_total B rel rows
  have sz : Bᶜ.card=8 := by rw [Finset.card_compl,Fintype.card_fin,hc]
  have add : E.card + M.card = (missed 6 B rel).card := Finset.card_sdiff_add_card_eq_card
    (missed_clash_subset (by decide) B rel)
  have zero : E.card=0 := by omega
  have forced (u v : Fin 11) (hm : u∉B) (el : eligible 6 u v)
      (no : v∈B ∨ ¬clash 6 u v) : rel u v := by
    by_contra bad
    have h : (u,v) ∈ E := extra_missing_mem B rel hm el no bad
    have pos := Finset.card_pos.mpr ⟨_,h⟩
    omega
  exact noTri t (t+1) (t+3) (cycle t)
    (forced _ _ uA uv (Or.inr notClash)) (forced _ _ vA vt (Or.inl tB))

theorem consecutive_three (rel : Fin 11 → Fin 11 → Prop) [DecidableRel rel]
    (oriented : ∀ u v, rel u v → ¬rel v u)
    (cycle : ∀ u, rel u (u+1))
    (noTri : ∀ u v w, rel u v → rel v w → rel w u → False)
    (rows : ∀ u∈({0,1,2} : Finset (Fin 11))ᶜ,
      (Finset.univ.filter (fun v => eligible 6 u v ∧ ¬rel u v)).card≤2)
    (allowed10 : ∀ v, rel 10 v → eligible 6 10 v)
    (many10 : 6≤(Finset.univ.filter (rel 10)).card) : False := by
  classical
  let B : Finset (Fin 11) := {0,1,2}
  let M := missedClash 6 B rel
  let E := extraMiss 6 B rel
  have c := clash_exact (k:=6) (by decide : 6≤6) (by decide : 11=2*6-1) B
  have cover : M ∪ M.image Prod.swap = pairs Bᶜ Bᶜ (clash 6) :=
    missed_clash_cover (k:=6) (by decide) (by decide) B rel oriented
  have cb : B.card=3 := by decide
  have pcb : (pairs B B (clash 6)).card=0 := by decide
  have pairC : (pairs Bᶜ Bᶜ (clash 6)).card=30 := by omega
  have ct := Finset.card_union_add_card_inter M (M.image Prod.swap)
  rw [cover,pairC,Finset.card_image_of_injective _ Prod.swap_injective] at ct
  have bound := missed_total B rel rows
  have sz : Bᶜ.card=8 := by decide
  have add : E.card + M.card = (missed 6 B rel).card := Finset.card_sdiff_add_card_eq_card
    (missed_clash_subset (by decide) B rel)
  have oneCandidate : ∃ a : Fin 11 × Fin 11, a∈E ∧ (a=(3,5) ∨ a=(5,2)) := by
    by_cases e : rel 3 5
    · have n : ¬ rel 5 2 := fun h => noTri 2 3 5 (cycle 2) e h
      exact ⟨(5,2),extra_missing_mem B rel (by decide) (by decide) (Or.inl (by decide)) n,Or.inr rfl⟩
    · exact ⟨(3,5),extra_missing_mem B rel (by decide) (by decide) (Or.inr (by decide)) e,Or.inl rfl⟩
  obtain ⟨a,ha,acand⟩ := oneCandidate
  have Epos := Finset.card_pos.mpr ⟨a,ha⟩
  have one : E.card≤1 := by omega
  have noBoth : (M ∩ M.image Prod.swap).card=0 := by omega
  have forcedExtra (u v : Fin 11) (memU : u∉B) (eld : eligible 6 u v)
      (other : v∈B ∨ ¬clash 6 u v) (e1 : (u,v)≠(3,5)) (e2 : (u,v)≠(5,2)) :
      rel u v := by
    by_contra q
    have m : (u,v)∈E := extra_missing_mem B rel memU eld other q
    have eq := Finset.card_le_one.mp one (u,v) m a ha
    exact acand.elim (fun x => e1 (eq.trans x)) (fun x => e2 (eq.trans x))
  have forcedClash (u v : Fin 11) (uA : u∉B) (vA : v∉B)
      (cl : clash 6 u v) (no : ¬rel v u) : rel u v := by
    by_contra absent
    have cw := clash_symmetric (by decide : 6≤6) (by decide : 11=2*6-1) _ _ cl
    have m1 : (u,v)∈M := mem_pairs.mpr ⟨Finset.mem_compl.mpr uA,Finset.mem_compl.mpr vA,cl,absent⟩
    have m2 : (v,u)∈M := mem_pairs.mpr ⟨Finset.mem_compl.mpr vA,Finset.mem_compl.mpr uA,cw,no⟩
    have desc : (u,v)∈M ∩ M.image Prod.swap :=
      Finset.mem_inter.mpr ⟨m1,Finset.mem_image.mpr ⟨(v,u),m2,rfl⟩⟩
    have pos := Finset.card_pos.mpr ⟨_,desc⟩
    omega
  have r57 : rel 5 7 := forcedExtra 5 7 (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide)
  have r68 : rel 6 8 := forcedExtra 6 8 (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide)
  have r810 : rel 8 10 := forcedExtra 8 10 (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide)
  have r47 : rel 4 7 := forcedClash 4 7 (by decide) (by decide) (by decide)
    (fun r74 => noTri 4 5 7 (cycle 4) r57 r74)
  have r710 : rel 7 10 := forcedClash 7 10 (by decide) (by decide) (by decide)
    (fun r107 => noTri 7 8 10 (cycle 7) r810 r107)
  have n104 : ¬rel 10 4 := fun e => noTri 4 7 10 r47 r710 e
  have n105 : ¬rel 10 5 := fun e => noTri 5 7 10 r57 r710 e
  have n106 : ¬rel 10 6 := fun e => noTri 6 8 10 r68 r810 e
  have n107 : ¬rel 10 7 := fun e => noTri 7 8 10 (cycle 7) r810 e
  have target : ∀ v : Fin 11, eligible 6 10 v →
      v∈({0,1,2,3} : Finset (Fin 11)) ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 := by decide
  have sub : Finset.univ.filter (rel 10) ⊆ ({0,1,2,3} : Finset (Fin 11)) := by
    intro v hv
    have arc := (Finset.mem_filter.mp hv).2
    rcases target v (allowed10 v arc) with here | rfl | rfl | rfl | rfl
    · exact here
    · exact (n104 arc).elim
    · exact (n105 arc).elim
    · exact (n106 arc).elim
    · exact (n107 arc).elim
  have limit := Finset.card_le_card sub
  have small : ({0,1,2,3} : Finset (Fin 11)).card=4 := by decide
  omega

theorem eleven_canonical_impossible (B : Finset (Fin 11)) (canon : CanonicalTriple B)
    (rel : Fin 11 → Fin 11 → Prop) [DecidableRel rel]
    (oriented : ∀ u v, rel u v → ¬rel v u)
    (cycle : ∀ u, rel u (u+1))
    (noTri : ∀ u v w, rel u v → rel v w → rel w u → False)
    (rows : ∀ u∈Bᶜ, (Finset.univ.filter (fun v => eligible 6 u v ∧ ¬rel u v)).card≤2)
    (allowed : ∀ u∉B, ∀ v, rel u v → eligible 6 u v)
    (many : ∀ u∉B, 6≤(Finset.univ.filter (rel u)).card) : False := by
  rcases canon with e | e | e | e <;> subst B
  · exact consecutive_three rel oriented cycle noTri rows (allowed 10 (by decide)) (many 10 (by decide))
  · exact nonconsecutive_three (by decide) (by decide) rel oriented rows cycle noTri 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact nonconsecutive_three (by decide) (by decide) rel oriented rows cycle noTri 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact nonconsecutive_three (by decide) (by decide) rel oriented rows cycle noTri 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end OMA.ThomasseGirthMinusTwo

/-! ## MinusTwo -/

namespace OMA.ThomasseGirthMinusTwo
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne

theorem triangle_of_arcs {V : Type} {G : Digraph V} (oriented : IsOriented G)
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : HasCycle G 2 := by
  have nab : a≠b := fun e => by subst b; exact oriented _ _ ab ab
  have nbc : b≠c := fun e => by subst c; exact oriented _ _ bc bc
  have nac : a≠c := fun e => by subst c; exact oriented _ _ ca ca
  let p : ℕ → V := fun i => if i=0 then a else if i=1 then b else c
  refine ⟨p,⟨?_,?_⟩,by simpa [p] using ca⟩
  · intro i j hi hj eq
    interval_cases i <;> interval_cases j <;> simp_all [p,ne_comm]
  · intro i hi
    interval_cases i
    · simpa [p] using ab
    · simpa [p] using bc

theorem rotated_exit_indices {V : Type} (G : Digraph V) {n : ℕ} [NeZero n]
    (p : Fin n → V) (a : Fin n) :
    exitIndices G (fun i => p (i+a)) = rotateIndices (exitIndices G p) a := by
  have ranges : Set.range (fun i => p (i+a)) = Set.range p := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i+a,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i-a,by simp⟩
  ext z
  rw [rotated_mem, mem_exitIndices, mem_exitIndices, ranges]

theorem no_odd_boundary_minus_two {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {n k : ℕ} [NeZero n] (hk : 6≤k) (len : n=2*k-1)
    (oriented : IsOriented G) (degree : ∀ v, k≤outdegree G v)
    (girth : ∀ r, r+1<k-2 → ¬HasCycle G r)
    (noPath : ¬HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    (p : Fin n → V) (inj : Function.Injective p)
    (cycle : ∀ i, G.Adj (p i) (p (i+1))) : False := by
  classical
  let B := exitIndices G p
  let R : Fin n→Fin n→Prop := fun u v => G.Adj (p u) (p v)
  have rows : ∀ u∈Bᶜ, (Finset.univ.filter (fun v => eligible k u v ∧ ¬R u v)).card≤2 :=
    nonexit_row_omissions G hk len oriented degree girth p inj cycle
  have ro : ∀ u v, R u v → ¬R v u := fun u v => oriented (p u) (p v)
  have budget := clash_budget hk len B R ro rows
  obtain ⟨eqK,eqN,cB,atMost⟩ := link_clash_card hk len B
    (exit_link_row G hk len oriented degree girth noPath connected inj cycle) budget
  subst n
  subst k
  -- `len` became the constant equality 11 = 2*6 - 1, so its old occurrence is harmless.
  obtain ⟨a,ha⟩ := triple_rotate (exitIndices G p) cB atMost
  let q : Fin 11 → V := fun i => p (i+a)
  have iq : Function.Injective q := fun _ _ e => add_right_cancel (inj e)
  have cq (i : Fin 11) : G.Adj (q i) (q (i+1)) := by
    have e : i+1+a=i+a+1 := by abel
    simpa only [q,e] using cycle (i+a)
  have ce : CanonicalTriple (exitIndices G q) := by
    rw [show exitIndices G q = _ from rotated_exit_indices G p a]
    exact ha
  let J : Fin 11 → Fin 11 → Prop := fun u v => G.Adj (q u) (q v)
  apply eleven_canonical_impossible (exitIndices G q) ce J
  · exact fun u v => oriented (q u) (q v)
  · exact cq
  · intro u v w uv vw wu
    exact girth 2 (by omega) (triangle_of_arcs oriented uv vw wu)
  · exact nonexit_row_omissions G (by decide) (by decide) oriented degree girth q iq cq
  · intro u _ v uv
    obtain ⟨lo,hi⟩ := chord_distance_general G oriented girth q iq cq u v uv
    exact ⟨lo,by omega⟩
  · intro u hu
    exact card_outneighbors_on_index G q _ (degree _) (no_exit_means_inside hu)

theorem boundary_minus_two_connected {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 6≤k) (oriented : IsOriented G)
    (degree : ∀ v, k≤outdegree G v) (girth : ∀ r, r+1<k-2 → ¬HasCycle G r)
    (connected : ForwardConnected G) : HasDirectedPathOfLength G (2*k) := by
  by_contra noPath
  obtain ⟨r,len,cc⟩ := circumference_minus_two G hk oriented degree girth noPath connected
  obtain ⟨p,ip,arcs⟩ := cycle_as_fin G cc
  exact no_odd_boundary_minus_two G hk len oriented degree girth noPath connected p ip arcs

/-- The exact two-path-degree bound holds in any finite oriented graph of directed girth ≥ k−2 and k≥6. -/
theorem boundary_minus_two {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 6 ≤ k) (oriented : IsOriented G)
    (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-2 → ¬ HasCycle G r) :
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
  have hGirth (r : ℕ) (hr : r+1 < k-2) : ¬ HasCycle H r := by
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
  obtain ⟨p, hInj, path⟩ := boundary_minus_two_connected H hk hOr hDegree hGirth hConnected
  exact ⟨fun i => (p i).val, fun _ _ e => hInj (Subtype.ext e), path⟩

end OMA.ThomasseGirthMinusTwo

namespace OMA.ThomasseGirthMinusOne
open OMA.ThomasseGirthBoundary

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

end OMA.ThomasseGirthMinusOne

namespace OMA.ThomasseGirthMinusOne
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary

theorem cycleAfterOutside {V : Type} {G : Digraph V} {n : ℕ} [NeZero n]
    {p : Fin n → V} (inj : Function.Injective p)
    (cycleArcs : ∀ i, G.Adj (p i) (p (i+1))) {start : Fin n}
    {x y : V} (outX : x ∉ Set.range p) (outY : y ∉ Set.range p) (ne : y ≠ x)
    (xy : G.Adj x y) (into : G.Adj y (p start)) :
    SimplePath G (n+1) (prependVertex (prependVertex (fun i => p (start+cycleIndex i)) y) x) := by
  have f := enter_cycle inj cycleArcs start y outY into
  exact prependVertex_path f (fun i _ => prepend_outside_fresh outX ne i)
    (by simpa [prependVertex] using xy)
end OMA.ThomasseGirthMinusOne

/-! ## BreakThree -/

namespace OMA.ThomasseGirthMinusThree
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne
open OMA.ThomasseGirthMinusTwo

theorem max_break_bounds {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 8 ≤ k) (oriented : IsOriented G)
    (degree : ∀ u, k ≤ outdegree G u)
    (girth : ∀ r, r+1 < k-3 → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (b : MaxBreak G) :
    1 ≤ b.a ∧ b.a ≤ 4 ∧ 2*k-4 ≤ b.order ∧ b.order ≤ 2*k-1 := by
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
    [DecidableRel G.Adj] {k : ℕ} (hk : 8 ≤ k) (degree : ∀ u, k ≤ outdegree G u)
    (girth : ∀ r, r+1 < k-3 → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    (b : MaxBreak G) (a0 : 1 ≤ b.a) (big : 2*k-4 ≤ b.order) :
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


end OMA.ThomasseGirthMinusThree

/-! ## RowThree -/

namespace OMA.ThomasseGirthMinusThree
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne
open OMA.ThomasseGirthMinusTwo

abbrev link {n : ℕ} (k : ℕ) (b a : Fin n) : Prop :=
  1 ≤ (b-a).val ∧ (b-a).val ≤ k-5

theorem link_oriented {k n : ℕ} [NeZero n] (len : n=2*k-1) :
    ∀ a b : Fin n, link k a b → ¬ link k b a := by
  intro a b ab ba
  exact nearBack_oriented len a b ⟨ab.1,by have := ab.2; omega⟩
    ⟨ba.1,by have := ba.2; omega⟩

theorem exit_link_row {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {k n : ℕ} [NeZero n] (hk : 8 ≤ k) (len : n=2*k-1)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-3 → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    {p : Fin n → V} (inj : Function.Injective p)
    (cyc : ∀ i, G.Adj (p i) (p (i+1))) (b : Fin n) (hb : b ∈ exitIndices G p) :
    (exitIndices G p).card ≤ ((exitIndices G p).filter (link k b)).card+4 := by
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
  let I := Finset.univ.filter (fun j : Fin n => (b-j).val < k-5)
  let bad := B.filter (fun j => j ≠ b ∧ ¬ link k b j)
  let shift : Fin n → Fin n := (·+1)
  have shiftInj : Function.Injective shift := fun _ _ h => add_right_cancel h
  have iCard : I.card = k-5 := short_back_card (by omega) b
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
    change (b-(z+1)).val < k-5 at front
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
  have atMostThree : bad.card ≤ 3 := by omega
  let good := B.filter (link k b)
  have sub : B ⊆ (good∪bad)∪{b} := by
    intro j hj
    by_cases same : j=b
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr same)
    · apply Finset.mem_union_left
      by_cases close : link k b j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,close⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,same,close⟩)
  have upper := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hbnd := Finset.card_union_le good bad
  rw [Finset.card_singleton] at upper
  change B.card ≤ good.card+4
  omega

theorem nonexit_row_omissions {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {n k : ℕ} [NeZero n] (hk : 8 ≤ k) (len : n=2*k-1)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-3 → ¬ HasCycle G r)
    (p : Fin n → V) (inj : Function.Injective p)
    (cyc : ∀ i, G.Adj (p i) (p (i+1)))
    (u : Fin n) (hu : u ∈ (exitIndices G p)ᶜ) :
    (Finset.univ.filter (fun v : Fin n =>
      (1 ≤ (v-u).val ∧ (v-u).val ≤ k+3) ∧ ¬ G.Adj (p u) (p v)  )).card ≤ 3 := by
  classical
  let A := Finset.univ.filter (fun v : Fin n => 1 ≤ (v-u).val ∧ (v-u).val ≤ k+3)
  let N := Finset.univ.filter (fun v : Fin n => G.Adj (p u) (p v))
  have card := forward_interval_card (n:=n) (lo:=1) (hi:=k+3) (by omega) u
  have lower : k ≤ N.card := card_outneighbors_on_index G p (p u) (degree _)
    (no_exit_means_inside (Finset.mem_compl.mp hu))
  have sub : N ⊆ A := by
    intro v hv
    have b := chord_distance_general G oriented girth p inj cyc u v (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨b.1,by have := b.2; omega⟩⟩
  have e : Finset.univ.filter (fun v : Fin n =>
      (1 ≤ (v-u).val ∧ (v-u).val ≤ k+3) ∧ ¬ G.Adj (p u) (p v)) = A \ N := by
    ext v
    simp [A,N]
  rw [e,Finset.card_sdiff_of_subset sub]
  change A.card = k+3+1-1 at card
  omega


theorem link_row_bound {n k : ℕ} [NeZero n] (len : n=2*k-1)
    (B : Finset (Fin n)) (row : ∀ u ∈ B, B.card ≤ (B.filter (link k u)).card+4) :
    B.card ≤ 7 := by
  have hs := oriented_sum_bound B (link k) (link_oriented len)
  have hr := Finset.sum_le_sum (s:=B) row
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hr
  by_contra! large
  have := Nat.mul_lt_mul_of_pos_left large (show 0 < B.card by omega)
  omega


end OMA.ThomasseGirthMinusThree

/-! ## SmallHelpers -/

namespace OMA.ThomasseGirthMinusThree
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne
open OMA.ThomasseGirthMinusTwo

theorem cycleIndex_two {n : ℕ} [NeZero n] : cycleIndex (n:=n) 2=2 := Fin.ext rfl
theorem cycleIndex_three {n : ℕ} [NeZero n] : cycleIndex (n:=n) 3=3 := Fin.ext rfl

theorem small_cycle_ne {n : ℕ} [NeZero n] {a b : ℕ} (ha : a<n) (hb : b<n)
    (ne : a≠b) : cycleIndex (n:=n) a ≠ cycleIndex b := fun eq => ne (by
    simpa only [cycleIndex_val ha,cycleIndex_val hb] using congrArg Fin.val eq)

theorem two_add_one_fin {n : ℕ} [NeZero n] : (2 : Fin n)+1=3 := by
  have t := cycleIndex_succ (n:=n) 2
  change cycleIndex (n:=n) 3=cycleIndex 2+1 at t
  simpa only [cycleIndex_three,cycleIndex_two] using t.symm

theorem shortest_two_outer_step {V : Type} {G : Digraph V} {n : ℕ} [NeZero n]
    (big : 5≤n) (shortest : ∀ r, r+1<n → ¬HasCycle G r)
    {p : Fin n → V} (inj : Function.Injective p) (arcs : ∀ i, G.Adj (p i) (p (i+1)))
    {x y : V} (ox : x∉Set.range p) (oy : y∉Set.range p) (different : y≠x)
    {a b : Fin n} (leave : G.Adj (p a) x) (middle : G.Adj x y) (enter : G.Adj y (p b)) :
    1≤(b-a).val ∧ (b-a).val≤3 := by
  let d := (a-b).val
  have db : d<n := (a-b).isLt
  let f := prependVertex (prependVertex (fun i => p (b+cycleIndex i)) y) x
  have hf : SimplePath G (n+1) f := cycleAfterOutside inj arcs ox oy different middle enter
  have f0 : f 0=x := by simp [f,prependVertex]
  have fEnd : f (d+2)=p a := by
    simp [f,prependVertex,d,cycle_displacement]
  have cycle : HasCycle G (d+2) := ⟨f,simple_truncated hf (by omega),by simpa [f0,fEnd] using leave⟩
  have bound : n≤d+3 := by by_contra! h; exact shortest _ h cycle
  have ne : a≠b := fun e => by
    have dz : d=0 := by simp [d,e]
    omega
  have rev := opposite_distances ne
  have hnzero : (b-a).val≠0 := fun h =>
    ne (sub_eq_zero.mp (Fin.ext (by simpa using h))).symm
  omega

def pred3 {n : ℕ} [NeZero n] (b : Fin n) : Finset (Fin n) := {b-1,b-2,b-3}

theorem mem_pred3_of_dist {n : ℕ} [NeZero n] {a b : Fin n}
    (lo : 1≤(b-a).val) (hi : (b-a).val≤3) : a∈pred3 b := by
  have e' : b-cycleIndex (b-a).val=a := by rw [cycle_displacement,sub_sub_cancel]
  rcases (show (b-a).val=1 ∨ (b-a).val=2 ∨ (b-a).val=3 by omega) with h|h|h
  all_goals rw [h] at e'
  · exact Finset.mem_insert.mpr (Or.inl (by simpa only [cycleIndex_one] using e'.symm))
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inl (by simpa only [cycleIndex_two] using e'.symm))))
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_singleton.mpr (by simpa only [cycleIndex_three] using e'.symm)))))

theorem pred3_last {n : ℕ} [NeZero n] {b a : Fin n}
    (hm : a∈pred3 b) (notNext : a+1∉pred3 b) : a=b-1 := by
  simp only [pred3,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with e | e | e
  · exact e
  · exfalso
    apply notNext
    have e' : a+1=b-1 := by rw [e,← one_add_one_fin]; abel
    simp [e',pred3]
  · exfalso
    apply notNext
    have e' : a+1=b-2 := by rw [e,← two_add_one_fin]; abel
    simp [e',pred3]

theorem pred3_ne_self {n : ℕ} [NeZero n] (big : 5≤n) (b : Fin n) : b∉pred3 b := by
  intro e
  simp only [pred3,Finset.mem_insert,Finset.mem_singleton] at e
  rcases e with e1|e2|e3
  · exact small_cycle_ne (n:=n) (a:=1) (b:=0) (by omega) (by omega) (by decide)
      (by simpa only [cycleIndex_one,cycleIndex_zero] using sub_eq_self.mp e1.symm)
  · exact small_cycle_ne (n:=n) (a:=2) (b:=0) (by omega) (by omega) (by decide)
      (by simpa only [cycleIndex_two,cycleIndex_zero] using sub_eq_self.mp e2.symm)
  · exact small_cycle_ne (n:=n) (a:=3) (b:=0) (by omega) (by omega) (by decide)
      (by simpa only [cycleIndex_three,cycleIndex_zero] using sub_eq_self.mp e3.symm)

theorem pred3_inj {n : ℕ} [NeZero n] (big : 5≤n) :
    Function.Injective (pred3 (n:=n)) := by
  intro a b e
  have m : a-1∈pred3 a := by simp [pred3]
  have nm : a-1+1∉pred3 a := by simpa using pred3_ne_self big a
  rw [e] at m nm
  exact sub_left_inj.mp (pred3_last m nm)

theorem pred3_card_le {n : ℕ} [NeZero n] (a : Fin n) : (pred3 a).card≤3 := by
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)

theorem pred3_inter_le {n : ℕ} [NeZero n] (big : 5≤n) {a b : Fin n} (ne : a≠b) :
    (pred3 a ∩ pred3 b).card≤2 := by
  by_contra! h
  have l := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁:=pred3 a) (s₂:=pred3 b))
    ((pred3_card_le a).trans h)
  have r := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁:=pred3 a) (s₂:=pred3 b))
    ((pred3_card_le b).trans h)
  exact ne (pred3_inj big (l.symm.trans r))

theorem pred3_consecutive_inter {n : ℕ} [NeZero n] (big : 5≤n) (a : Fin n) :
    pred3 (a+1) ∩ pred3 (a+2) = {a-1,a} := by
  have one : (1:Fin n)≠0 := by
    simpa only [cycleIndex_one,cycleIndex_zero] using
      small_cycle_ne (n:=n) (a:=1) (b:=0) (by omega) (by omega) (by decide)
  have ne : a+1≠a+2 := fun e => by
    have h : (a+1)+0=(a+1)+1 := by simpa only [add_zero,add_assoc,one_add_one_fin] using e
    exact one (add_left_cancel h).symm
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    have e1 : a-1=a+1-2 := by rw [← one_add_one_fin]; abel
    have e2 : a-1=a+2-3 := by rw [← two_add_one_fin]; abel
    have e3 : a=a+2-2 := by abel
    have e4 : a=a+1-1 := by abel
    rcases hv with rfl|rfl
    · exact Finset.mem_inter.mpr ⟨Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl e1))),
        Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr e2))))⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_insert.mpr (Or.inl e4),
        Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl e3)))⟩
  · have na : a-1≠a := fun e => one (sub_eq_self.mp e)
    simpa [Finset.card_insert_of_notMem,na] using pred3_inter_le big ne

theorem induced_has_sink {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (U : Finset V) (nonempty : U.Nonempty)
    (acyclic : ∀ r, r+1≤U.card → ¬HasCycle G r) :
    ∃ x∈U, (U.filter (G.Adj x)).card=0 := by
  classical
  by_contra! h
  let W := {x // x∈U}
  let H : Digraph W := ⟨fun x y => G.Adj x.val y.val⟩
  obtain ⟨x,hx⟩ := nonempty
  have : Nonempty W := ⟨⟨x,hx⟩⟩
  have positive (u : W) : 0<outdegree H u := by
    rw [← to_induced_outdegree G U u]
    have := h u.val u.property
    omega
  obtain ⟨r,p,path,edge⟩ := some_cycle H positive
  have cap := path_order_le path
  have cw : Fintype.card W=U.card := by simp [W]
  exact acyclic r (by omega) ⟨fun i => (p i).val,
    ⟨fun i j hi hj e => path.1 i j hi hj (Subtype.ext e),path.2⟩,edge⟩

end OMA.ThomasseGirthMinusThree

/-! ## SmallThree -/

namespace OMA.ThomasseGirthMinusThree
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne
open OMA.ThomasseGirthMinusTwo

theorem small_set_three {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {g : ℕ} (big : 5≤g) (size : Fintype.card V≤g+3)
    (ori : IsOriented G) (girth : ∀ r, r+1<g → ¬HasCycle G r) :
    ∃ x, outdegree G x≤1 := by
  classical
  by_contra! h
  have deg (x : V) : 2≤outdegree G x := by have := h x; omega
  have ex := some_cycle G (fun x => by have := deg x; omega)
  let r := Nat.find ex
  have cyc : HasCycle G r := Nat.find_spec ex
  let n := r+1
  have nlo : g≤n := by by_contra! sm; exact girth r sm cyc
  have sh (t : ℕ) (ht : t+1<n) : ¬HasCycle G t := Nat.find_min ex (by dsimp [n] at ht; omega)
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p,ip,ap⟩ := cycle_as_fin G cyc
  let C := Finset.univ.image p
  let U := Cᶜ
  let N (x : V) := U.filter (G.Adj x)
  let O (x : V) := Finset.univ.filter (fun i : Fin n => G.Adj x (p i))
  let I (x : V) := Finset.univ.filter (fun i : Fin n => G.Adj (p i) x)
  have Cc : C.card=n := by simp [C,Finset.card_image_of_injective _ ip,n]
  have total : C.card+U.card=Fintype.card V := by simp [U]
  have Uc : U.card≤3 := by omega
  have memC (x : V) : x∈C ↔ x∈Set.range p := by simp [C]
  have memU (x : V) : x∈U ↔ x∉Set.range p := by simp [U,memC]
  have partition (x : V) : 2≤(N x).card+(O x).card := by
    have eq : Finset.univ.filter (G.Adj x) = N x ∪ (O x).image p := by
      ext v
      by_cases hv : v∈C
      · obtain ⟨i,rfl⟩ := (memC v).1 hv
        have notU : p i∉U := fun hu => Finset.mem_compl.mp hu hv
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,N,notU,false_and,
          false_or,Finset.mem_image,O]
        constructor
        · exact fun arc => ⟨i,arc,rfl⟩
        · rintro ⟨j,arc,e⟩
          simpa only [ip e] using arc
      · have iv : v∈U := Finset.mem_compl.mpr hv
        have no : v ∉ (O x).image p := by
          intro hh
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
          exact hv ((memC _).2 ⟨i,rfl⟩)
        simp [N,iv,no]
    have bound := Finset.card_union_le (N x) ((O x).image p)
    have e := deg x
    unfold outdegree at e
    rw [eq] at e
    rw [Finset.card_image_of_injective _ ip] at bound
    omega
  have cycleExit (i : Fin n) : 1≤(N (p i)).card := by
    have sub : O (p i) ⊆ {i+1} := by
      intro j hj
      obtain ⟨lo,hi⟩ := chord_distance_general G ori sh p ip ap i j (Finset.mem_filter.mp hj).2
      have v : (j-i).val=1 := by omega
      have e : j-i=1 := by
        have e := cycle_displacement (j-i)
        simpa only [v,cycleIndex_one] using e.symm
      apply Finset.mem_singleton.mpr
      calc
        j=i+(j-i) := by abel
        _=i+1 := by rw [e]
    have bound := Finset.card_le_card sub
    rw [Finset.card_singleton] at bound
    have := partition (p i)
    omega
  have Une : U.Nonempty := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (cycleExit 0)
    exact ⟨x,(Finset.mem_filter.mp hx).1⟩
  obtain ⟨z,zU,zsink⟩ := induced_has_sink G U Une (fun r hr => sh r (by omega))
  have outCap (x : V) (xu : x∈U) : N x ⊆ U.erase x := by
    intro y hy
    obtain ⟨hyU,e⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_erase.mpr ⟨fun t => by subst y; exact ori _ _ e e, hyU⟩
  have outCap2 (x : V) (xu : x∈U) : (N x).card≤2 := by
    have a := Finset.card_le_card (outCap x xu)
    have b := Finset.card_erase_add_one xu
    omega
  have sinkTargets (x : V) (xu : x∈U) (sink : (N x).card=0) {a : Fin n}
      (inA : a∈I x) : O x = {a+1,a+2} := by
    have d := partition x
    apply Finset.eq_of_subset_of_card_le _ (Finset.card_le_two.trans (show 2≤(O x).card by omega))
    intro b hb
    obtain ⟨lo,hi⟩ := shortest_one_outer_step ori sh ip ap ((memU x).1 xu)
      (Finset.mem_filter.mp inA).2 (Finset.mem_filter.mp hb).2
    simpa using within_two_successors lo hi
  have sinkBound (x : V) (xu : x∈U) (sink : (N x).card=0) : (I x).card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact two_succ_pair_unique (by omega) ((sinkTargets x xu sink ha).symm.trans (sinkTargets x xu sink hb))
  have through {x y : V} (xu : x∈U) (yu : y∈U) (xy : G.Adj x y) {b : Fin n}
      (ret : b∈O y) : I x ⊆ pred3 b := by
    intro a ha
    have different : y≠x := fun e => by subst y; exact ori _ _ xy xy
    obtain ⟨lo,hi⟩ := shortest_two_outer_step (by omega) sh ip ap
      ((memU x).1 xu) ((memU y).1 yu) different
      (Finset.mem_filter.mp ha).2 xy (Finset.mem_filter.mp ret).2
    exact mem_pred3_of_dist lo hi
  have inCap (x : V) (xu : x∈U) : (I x).card≤2 := by
    by_cases sink : (N x).card=0
    · exact (sinkBound x xu sink).trans (by omega)
    by_cases pos : 0<(O x).card
    · obtain ⟨b,hb⟩ := Finset.card_pos.mp pos
      have sub : I x ⊆ {b-1,b-2} := by
        intro a ha
        obtain ⟨lo,hi⟩ := shortest_one_outer_step ori sh ip ap ((memU x).1 xu)
          (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        simpa using within_two_predecessors lo hi
      exact (Finset.card_le_card sub).trans Finset.card_le_two
    · have nx := partition x
      have cardX := outCap2 x xu
      have zNe : z≠x := by intro eq; subst z; exact sink zsink
      have full : N x=U.erase x := Finset.eq_of_subset_of_card_le (outCap x xu) (by
        have ee := Finset.card_erase_add_one xu
        omega)
      have hmem : z∈N x := by rw [full]; exact Finset.mem_erase.mpr ⟨zNe,zU⟩
      have xz : G.Adj x z := (Finset.mem_filter.mp hmem).2
      have nz := partition z
      have zeroZ : (N z).card=0 := zsink
      obtain ⟨D,sub,ct⟩ := Finset.exists_subset_card_eq (s:=O z) (n:=2) (by omega)
      obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp ct
      have oa : a∈O z := sub (by simp [eq])
      have ob : b∈O z := sub (by simp [eq])
      have both : I x ⊆ pred3 a ∩ pred3 b := fun _ i =>
        Finset.mem_inter.mpr ⟨through xu zU xz oa i,through xu zU xz ob i⟩
      exact (Finset.card_le_card both).trans (pred3_inter_le (by omega) ne)
  let P := ∑ x∈U, (I x).card
  let Q := ∑ i : Fin n, (N (p i)).card
  have eqPQ : P=Q := by
    simp only [P,Q,I,N,Finset.card_filter]
    exact Finset.sum_comm
  have loQ : n≤Q := by
    have s := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin n))) (fun i _ => cycleExit i)
    simpa using s
  have eraseZ : (U.erase z).card+1=U.card := Finset.card_erase_add_one zU
  have zLe := sinkBound z zU zsink
  have pz : (∑ x∈U.erase z, (I x).card)+(I z).card=P := Finset.sum_erase_add U _ zU
  have rest : (∑ x∈U.erase z, (I x).card) ≤ (U.erase z).card*2 := by
    have h' := Finset.sum_le_sum (s:=U.erase z) (fun x xU => inCap x (Finset.mem_erase.mp xU).2)
    simpa [Nat.mul_comm] using h'
  have Uexact : U.card=3 := by omega
  have nExact : n=5 := by omega
  have pExact : P=5 := by omega
  have zExact : (I z).card=1 := by omega
  have inExact (x : V) (xU : x∈U) (xNe : x≠z) : (I x).card=2 := by
    have xin : x∈U.erase z := Finset.mem_erase.mpr ⟨xNe,xU⟩
    have plus := Finset.sum_erase_add (U.erase z) (fun t => (I t).card) xin
    have c := Finset.card_erase_add_one xin
    have bound : (∑ t∈(U.erase z).erase x, (I t).card) ≤ ((U.erase z).erase x).card*2 := by
      have h' := Finset.sum_le_sum (s:=(U.erase z).erase x) (fun t ht => inCap t
        (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2)
      simpa [Nat.mul_comm] using h'
    have i := inCap x xU
    omega
  have posRest : (U.erase z).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,xmem,xsink⟩ := induced_has_sink G (U.erase z) posRest (fun r hr => sh r (by omega))
  obtain ⟨xNe,xU⟩ := Finset.mem_erase.mp xmem
  have xz : G.Adj x z := by
    by_contra! no
    have unchanging : N x=(U.erase z).filter (G.Adj x) := by
      ext v
      simp only [N,Finset.mem_filter,Finset.mem_erase]
      constructor
      · rintro ⟨vU,vA⟩
        exact ⟨⟨fun e => by subst v; exact no vA,vU⟩,vA⟩
      · exact fun h => ⟨h.1.2,h.2⟩
    have s := sinkBound x xU (by rwa [unchanging])
    have e := inExact x xU xNe
    omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<(I z).card by omega)
  have t := sinkTargets z zU zsink ha
  have sa : a+1∈O z := by simp [t]
  have sb : a+2∈O z := by simp [t]
  have sub : I x ⊆ pred3 (a+1) ∩ pred3 (a+2) := fun _ i =>
    Finset.mem_inter.mpr ⟨through xU zU xz sa i,through xU zU xz sb i⟩
  rw [pred3_consecutive_inter (by omega)] at sub
  have eu : I x = {a-1,a} := Finset.eq_of_subset_of_card_le sub
    (Finset.card_le_two.trans_eq (inExact x xU xNe).symm)
  have ax : a∈I x := by simp [eu]
  have two : ({x,z} : Finset V) ⊆ N (p a) := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨xU,(Finset.mem_filter.mp ax).2⟩
    · exact Finset.mem_filter.mpr ⟨zU,(Finset.mem_filter.mp ha).2⟩
  have twoN : 2≤(N (p a)).card := by
    have e := Finset.card_le_card two
    simpa [Finset.card_insert_of_notMem,xNe] using e
  have qa := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (fun i => (N (p i)).card)
    (Finset.mem_univ a)
  have many : (∑ i∈(Finset.univ : Finset (Fin n)).erase a, (N (p i)).card) ≥ n-1 := by
    have e := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin n)).erase a) (fun i _ => cycleExit i)
    simpa using e
  change _+_=Q at qa
  omega

end OMA.ThomasseGirthMinusThree

/-! ## CircThree -/

namespace OMA.ThomasseGirthMinusThree

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne
open OMA.ThomasseGirthMinusTwo

theorem circumference_minus_three {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 8 ≤ k)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-3 → ¬ HasCycle G r)
    (noPath : ¬ HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G) :
    ∃ r, r+1=2*k-1 ∧ HasCycle G r := by
  classical
  obtain ⟨b⟩ := max_break_exists G (by omega) degree noPath
  obtain ⟨apos,amax,clow,chigh⟩ := max_break_bounds G hk oriented degree girth noPath b
  have wClosed := b.prefix_endpoint_only_cycle girth (by omega)
    (prefix_endpoint_stays G hk degree girth noPath connected b apos clow)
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
  have hGirth (r : ℕ) (hr : r+1 < k-3) : ¬ HasCycle H r := by
    rintro ⟨q,p,e⟩
    exact girth r hr ⟨fun i => (q i).val,
      ⟨fun i j hi hj same => p.1 i j hi hj (Subtype.ext same),p.2⟩,e⟩
  obtain ⟨s,hs⟩ := small_set_three H (g:=k-3) (by omega) (by omega) ho hGirth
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

end OMA.ThomasseGirthMinusThree

/-! ## ReturnThree -/

namespace OMA.ThomasseGirthMinusThree
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne
open OMA.ThomasseGirthMinusTwo

abbrev longStep {n : ℕ} (k : ℕ) (u v : Fin n) : Prop :=
  5≤(v-u).val ∧ (v-u).val≤k+3

theorem long_return_forbidden {V : Type} {n k t : ℕ} [NeZero n] (G : Digraph V)
    (hk : 8≤k) (len : n=2*k-1)
    (girth : ∀ r, r+1<k-3 → ¬HasCycle G r)
    {p : Fin n → V} (ip : Function.Injective p) (ap : ∀ i, G.Adj (p i) (p (i+1)))
    {s v : Fin n} (hv : longStep k s v) (arc : G.Adj (p s) (p v))
    (ht : t≤k-6) : ¬G.Adj (p v) (p (v+cycleIndex (n-(v-s).val-t))) := by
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

theorem long_incoming_limit {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {n k : ℕ} [NeZero n] (hk : 8≤k) (len : n=2*k-1)
    (ori : IsOriented G) (degree : ∀ v, k≤outdegree G v)
    (girth : ∀ r, r+1<k-3 → ¬HasCycle G r)
    {p : Fin n → V} (ip : Function.Injective p) (ap : ∀ i, G.Adj (p i) (p (i+1)))
    {v : Fin n} (vA : v∈(exitIndices G p)ᶜ) :
    (Finset.univ.filter (fun s : Fin n => longStep k s v ∧ G.Adj (p s) (p v))).card
      ≤ if k=8 then 1 else 0 := by
  classical
  let M := (Finset.Icc 1 (k+3)).filter (fun d => ¬G.Adj (p v) (p (v+cycleIndex d)))
  let f := fun d : ℕ => v+cycleIndex (n:=n) d
  have up : M.card≤3 := by
    let I := Finset.univ.filter (fun u : Fin n =>
      (1≤(u-v).val ∧ (u-v).val≤k+3) ∧ ¬G.Adj (p v) (p u))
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
  have forb {s : Fin n} (hs : longStep k s v ∧ G.Adj (p s) (p v)) (t : ℕ)
      (ht : t≤k-6) (lo : 1≤n-(v-s).val-t) (hi : n-(v-s).val-t≤k+3) :
      n-(v-s).val-t ∈ M :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi⟩,
      long_return_forbidden G hk len girth ip ap hs.1 hs.2 ht⟩
  by_cases k8 : k=8
  · rw [if_pos k8]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have interval {s : Fin n} (sIn : longStep k s v ∧ G.Adj (p s) (p v)) :
        Finset.Icc (n-(v-s).val-2) (n-(v-s).val) = M := by
      have ld := sIn.1.1
      have ud := sIn.1.2
      apply Finset.eq_of_subset_of_card_le _ _
      · intro o ho
        obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp ho
        have ee : n-(v-s).val-(n-(v-s).val-o)=o := by omega
        have h' := forb sIn (n-(v-s).val-o) (by omega) (by omega) (by omega)
        rwa [ee] at h'
      · rw [Nat.card_Icc,show n-(v-s).val+1-(n-(v-s).val-2)=3 by omega]
        exact up
    have eq := (interval (Finset.mem_filter.mp hx).2).trans (interval (Finset.mem_filter.mp hy).2).symm
    have me (s : Fin n) : n-(v-s).val ∈ Finset.Icc (n-(v-s).val-2) (n-(v-s).val) :=
      Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have e1 := me x
    rw [eq] at e1
    have e2 := me y
    rw [← eq] at e2
    have l := (Finset.mem_Icc.mp e1).2
    have r := (Finset.mem_Icc.mp e2).2
    have xx := (v-x).isLt
    have yy := (v-y).isLt
    exact sub_right_inj.mp (show v-x=v-y from Fin.ext (by omega))
  · rw [if_neg k8]
    by_contra! nonempty
    obtain ⟨s,hs⟩ := Finset.card_pos.mp nonempty
    obtain ⟨ld,ud⟩ := (Finset.mem_filter.mp hs).2.1
    let a := n-(v-s).val-(k-6)
    have inc : Finset.Icc a (a+3) ⊆ M := by
      intro t ht
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp ht
      have e : n-(v-s).val-(n-(v-s).val-t)=t := by dsimp [a] at lo hi; omega
      have ft := forb (Finset.mem_filter.mp hs).2 (n-(v-s).val-t)
        (by dsimp [a] at lo hi; omega) (by dsimp [a] at lo hi; omega) (by dsimp [a] at lo hi; omega)
      rwa [e] at ft
    have c := Finset.card_le_card inc
    rw [Nat.card_Icc] at c
    omega

end OMA.ThomasseGirthMinusThree

/-! ## LinkThree -/

namespace OMA.ThomasseGirthMinusThree
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne
open OMA.ThomasseGirthMinusTwo

theorem five_dist_mod {n : ℕ} [NeZero n] (a b c d e : Fin n) :
    ((a-b).val+(b-c).val+(c-d).val+(d-e).val+(e-a).val)%n=0 := by
  have h : cycleIndex ((a-b).val+(b-c).val+(c-d).val+(d-e).val+(e-a).val) = (0:Fin n) := by
    rw [cycleIndex_add,cycleIndex_add,cycleIndex_add,two_dist_cast,cycle_displacement,
      cycle_displacement,cycle_displacement]
    abel
  exact congrArg Fin.val h

theorem link_small_girth {n k : ℕ} [NeZero n] (hk : 8≤k) (up : k≤9) (len : n=2*k-1)
    (B : Finset (Fin n))
    {r : ℕ} (short : r+1<5)
    (cyc : HasCycle (⟨fun (u v : {x // x∈B}) => link k u.val v.val⟩ : Digraph {x // x∈B}) r) :
    False := by
  let H : Digraph {x // x∈B} := ⟨fun u v => link k u.val v.val⟩
  have ori : IsOriented H := fun u v => link_oriented len u.val v.val
  by_cases tiny : r+1<3
  · exact no_cycle_shorter_than_three ori r tiny cyc
  have rs : r=2 ∨ r=3 := by omega
  obtain ⟨p,hp,cl⟩ := cyc
  rcases rs with rs | rs
  · subst r
    have a : link k (p 0).val (p 1).val := hp.2 0 (by omega)
    have b : link k (p 1).val (p 2).val := hp.2 1 (by omega)
    have c : link k (p 2).val (p 0).val := cl
    exact OMA.ThomasseGirthMinusTwo.link_no_triangle len (by omega) ⟨a.1,by have := a.2; omega⟩
      ⟨b.1,by have := b.2; omega⟩ ⟨c.1,by have := c.2; omega⟩
  · subst r
    have a : link k (p 0).val (p 1).val := hp.2 0 (by omega)
    have b : link k (p 1).val (p 2).val := hp.2 1 (by omega)
    have c : link k (p 2).val (p 3).val := hp.2 2 (by omega)
    have d : link k (p 3).val (p 0).val := cl
    have mod := four_dist_mod (p 0).val (p 1).val (p 2).val (p 3).val
    obtain ⟨a1,a2⟩ := a
    obtain ⟨b1,b2⟩ := b
    obtain ⟨c1,c2⟩ := c
    obtain ⟨d1,d2⟩ := d
    rw [Nat.mod_eq_of_lt (by omega)] at mod
    omega

theorem link_bound_for_eight_nine {n k : ℕ} [NeZero n] (hk : 8≤k) (up : k≤9) (len : n=2*k-1)
    (B : Finset (Fin n)) (row : ∀ b∈B, B.card≤(B.filter (link k b)).card+4) :
    B.card≤5 := by
  classical
  have cap := link_row_bound len B row
  by_contra! large
  let W := {v // v∈B}
  let H : Digraph W := ⟨fun u v => link k u.val v.val⟩
  let K : Digraph (Fin n) := ⟨link k⟩
  have C : Fintype.card W=B.card := by simp [W]
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have ori : IsOriented H := fun u v => link_oriented len u.val v.val
  obtain ⟨x,hx⟩ := small_set_three H (g:=5) (by omega) (by omega) ori
    (fun r hr => link_small_girth hk up len B hr)
  rw [← to_induced_outdegree K B x] at hx
  have bd := row x.val x.property
  change (B.filter (link k x.val)).card≤1 at hx
  omega

theorem spaced_five {B : Finset (Fin 15)} (Bc : B.card=5)
    (row : ∀ b∈B, B.card≤(B.filter (link 8 b)).card+4) :
    ∀ u∈B, u-6∈B ∧ u-9∈B := by
  classical
  let W := {v // v∈B}
  let H : Digraph W := ⟨fun u v => link 8 u.val v.val⟩
  let K : Digraph (Fin 15) := ⟨link 8⟩
  have C : Fintype.card W=5 := by simpa [W] using Bc
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have degree (x : W) : 0<outdegree H x := by
    rw [← to_induced_outdegree K B x]
    have bd := row x.val x.property
    change 0<(B.filter (link 8 x.val)).card
    omega
  obtain ⟨r,cyc⟩ := some_cycle H degree
  have up := path_order_le cyc.choose_spec.1
  have lo : 5≤r+1 := by
    by_contra! sm
    exact link_small_girth (k:=8) (n:=15) (by decide) (by decide) (by decide) B sm cyc
  have er : r=4 := by omega
  subst r
  obtain ⟨p,ip,ap⟩ := cycle_as_fin H cyc
  let f : Fin 5 → Fin 15 := fun i => (p i).val
  have inB (i : Fin 5) : f i∈B := (p i).property
  have L (i : Fin 5) : link 8 (f i) (f (i+1)) := ap i
  have step (i : Fin 5) : (f i-f (i+1)).val=3 := by
    have a := L 0
    have b := L 1
    have c := L 2
    have d := L 3
    have e := L 4
    change link 8 (f 0) (f 1) at a
    change link 8 (f 1) (f 2) at b
    change link 8 (f 2) (f 3) at c
    change link 8 (f 3) (f 4) at d
    change link 8 (f 4) (f 0) at e
    have m := five_dist_mod (f 0) (f 1) (f 2) (f 3) (f 4)
    obtain ⟨a1,a2⟩ := a
    obtain ⟨b1,b2⟩ := b
    obtain ⟨c1,c2⟩ := c
    obtain ⟨d1,d2⟩ := d
    obtain ⟨e1,e2⟩ := e
    fin_cases i
    · change (f 0-f 1).val=3; omega
    · change (f 1-f 2).val=3; omega
    · change (f 2-f 3).val=3; omega
    · change (f 3-f 4).val=3; omega
    · change (f 4-f 0).val=3; omega
  have step3 (i : Fin 5) : f (i+1)=f i-3 := by
    have e : f i-f (i+1)=3 := by apply Fin.ext; exact step i
    rw [← e,sub_sub_cancel]
  have same : (Finset.univ.image f) = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact inB i
    · rw [Finset.card_image_of_injective _ (fun _ _ e => ip (Subtype.ext e)),Finset.card_univ,Fintype.card_fin,Bc]
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (same.symm ▸ hx)
  have two : f (i+1+1)=f i-6 := by
    rw [step3 (i+1),step3 i,← show (3:Fin 15)+3=6 by decide]
    abel
  have three : f (i+1+1+1)=f i-9 := by
    rw [step3 (i+1+1),two,← show (6:Fin 15)+3=9 by decide]
    abel
  exact ⟨two ▸ inB _,three ▸ inB _⟩

end OMA.ThomasseGirthMinusThree

/-! ## LongCounts -/

namespace OMA.ThomasseGirthMinusThree
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne
open OMA.ThomasseGirthMinusTwo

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

theorem long_outgoing_min {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {n k : ℕ} [NeZero n] (hk : 8≤k) (len : n=2*k-1)
    (ori : IsOriented G) (degree : ∀ x, k≤outdegree G x)
    (girth : ∀ r, r+1<k-3 → ¬HasCycle G r)
    {p : Fin n → V} (ip : Function.Injective p) (ap : ∀ i, G.Adj (p i) (p (i+1)))
    {u : Fin n} (uA : u∈(exitIndices G p)ᶜ) :
    k-4≤(Finset.univ.filter (fun v : Fin n => longStep k u v ∧ G.Adj (p u) (p v))).card := by
  classical
  let N := Finset.univ.filter (fun v : Fin n => G.Adj (p u) (p v))
  let S := Finset.univ.filter (fun v : Fin n => 1≤(v-u).val ∧ (v-u).val≤4)
  let L := Finset.univ.filter (fun v : Fin n => longStep k u v ∧ G.Adj (p u) (p v))
  have sub : N ⊆ S∪L := by
    intro v vn
    have arc := (Finset.mem_filter.mp vn).2
    obtain ⟨lo,hi⟩ := chord_distance_general G ori girth p ip ap u v arc
    by_cases o : (v-u).val≤4
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo,o⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨by omega,by omega⟩,arc⟩)
  have cardS : S.card=4 := forward_interval_card (by omega) u
  have cardN : k≤N.card := card_outneighbors_on_index G p _ (degree _) (no_exit_means_inside (Finset.mem_compl.mp uA))
  have ct := (cardN.trans (Finset.card_le_card sub)).trans (Finset.card_union_le _ _)
  change k-4≤L.card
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

theorem long_b_cap8 (B : Finset (Fin 15)) (size : B.card=5)
    (R : Fin 15 → Fin 15 → Prop) [DecidableRel R]
    (isLong : ∀ u v, R u v → longStep 8 u v)
    (row : ∀ b∈B, B.card≤(B.filter (link 8 b)).card+4) :
    ∀ b∈B, ((Bᶜ).filter (fun u => R u b)).card≤5 := by
  classical
  intro b bB
  let F := Finset.univ.filter (fun u : Fin 15 => longStep 8 u b)
  have Fcard : F.card=7 := backward_interval_card (by decide) b
  obtain ⟨b6,b9⟩ := spaced_five size row b bB
  let S : Finset (Fin 15) := {b-6,b-9}
  have distinct : b-6≠b-9 := fun e =>
    (show (6:Fin 15)≠9 by decide) (sub_right_inj.mp e)
  have Scard : S.card=2 := by simp [S,Finset.card_insert_of_notMem,distinct]
  have sF : S⊆F := by
    intro u hu
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold longStep; rw [show b-(b-6)=6 by abel]; decide⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold longStep; rw [show b-(b-9)=9 by abel]; decide⟩
  have sB : S⊆B := by intro t tt; simp only [S,Finset.mem_insert,Finset.mem_singleton] at tt; rcases tt with rfl|rfl <;> assumption
  have sub : ((Bᶜ).filter (fun u => R u b))⊆F\S := by
    intro u hu
    obtain ⟨uA,e⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,isLong _ _ e⟩,
      fun hu => (Finset.mem_compl.mp uA) (sB hu)⟩
  have bd := Finset.card_le_card sub
  rwa [Finset.card_sdiff_of_subset sF,Fcard,Scard] at bd

theorem no_odd_boundary_minus_three {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {n k : ℕ} [NeZero n] (hk : 8≤k) (len : n=2*k-1)
    (ori : IsOriented G) (degree : ∀ v, k≤outdegree G v)
    (girth : ∀ r, r+1<k-3 → ¬HasCycle G r)
    (noPath : ¬HasDirectedPathOfLength G (2*k)) (connected : ForwardConnected G)
    (p : Fin n → V) (ip : Function.Injective p) (ap : ∀ i, G.Adj (p i) (p (i+1))) : False := by
  classical
  let B := exitIndices G p
  let A := Bᶜ
  let R : Fin n→Fin n→Prop := fun u v => longStep k u v ∧ G.Adj (p u) (p v)
  have lnk : ∀ b∈B, B.card≤(B.filter (link k b)).card+4 :=
    exit_link_row G hk len ori degree girth noPath connected ip ap
  have B7 := link_row_bound len B lnk
  have balance : A.card+B.card=n := by simp [A,add_comm]
  have out : ∀ a∈A, k-4≤(Finset.univ.filter (R a)).card := fun _ h =>
    long_outgoing_min G hk len ori degree girth ip ap h
  have inboundA : ∀ a∈A, (A.filter (fun u => R u a)).card≤(if k=8 then 1 else 0) := by
    intro a ha
    have sub : A.filter (fun u => R u a) ⊆ Finset.univ.filter (fun u => R u a) := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2⟩
    exact (Finset.card_le_card sub).trans (long_incoming_limit G hk len ori degree girth ip ap ha)
  have inboundB : ∀ b∈B, (A.filter (fun u => R u b)).card≤k-1 := by
    intro b _
    have sub : A.filter (fun u => R u b) ⊆ Finset.univ.filter (fun u => longStep k u b) := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.1⟩
    have ct := Finset.card_le_card sub
    have cap := backward_interval_card (lo:=5) (hi:=k+3) (by omega) b
    have e : k+3+1-5=k-1 := by omega
    exact ct.trans_eq (cap.trans e)
  have cnt := two_row_doublecount B R out inboundA inboundB
  change A.card*(k-4)≤A.card*(if k=8 then 1 else 0)+B.card*(k-1) at cnt
  by_cases k8 : k=8
  · have Bfive := link_bound_for_eight_nine hk (by omega) len B lnk
    have n15 : n=15 := by omega
    subst k
    subst n
    have count8 : A.card*4≤A.card+B.card*7 := by simpa using cnt
    have eq : B.card=5 := by omega
    have bc : ∀ b∈B, (A.filter (fun u => R u b)).card≤5 := long_b_cap8 B eq R (fun _ _ h=>h.1) lnk
    have ca (a : Fin 15) (ha : a∈Bᶜ) : ((Bᶜ).filter (fun u => R u a)).card≤1 := by
      have ha' := inboundA a ha
      simpa using ha'
    have small := two_row_doublecount (lo:=4) (aCap:=1) (bCap:=5) B R out ca bc
    change A.card*4≤A.card*1+B.card*5 at small
    omega
  · simp only [if_neg k8, Nat.mul_zero,zero_add] at cnt
    by_cases k9 : k=9
    · have Bfive := link_bound_for_eight_nine hk (by omega) len B lnk
      subst k
      omega
    · have ge : 10≤k := by omega
      have left : 2*(k-4)*(k-4)≤A.card*(k-4) :=
        Nat.mul_le_mul_right _ (by omega)
      have right : B.card*(k-1)≤7*(k-1) := Nat.mul_le_mul_right _ B7
      have im := (left.trans cnt).trans right
      let t := k-10
      have e1 : k-4=6+t := by dsimp [t]; omega
      have e2 : k-1=9+t := by dsimp [t]; omega
      rw [e1,e2] at im
      nlinarith

end OMA.ThomasseGirthMinusThree

/-! ## MinusThree -/

namespace OMA.ThomasseGirthMinusThree
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary
open OMA.ThomasseGirthMinusOne
open OMA.ThomasseGirthMinusTwo

theorem boundary_minus_three_connected {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 8≤k) (oriented : IsOriented G)
    (degree : ∀ v, k≤outdegree G v) (girth : ∀ r, r+1<k-3 → ¬HasCycle G r)
    (connected : ForwardConnected G) : HasDirectedPathOfLength G (2*k) := by
  by_contra noPath
  obtain ⟨r,len,cc⟩ := circumference_minus_three G hk oriented degree girth noPath connected
  obtain ⟨p,ip,arcs⟩ := cycle_as_fin G cc
  exact no_odd_boundary_minus_three G hk len oriented degree girth noPath connected p ip arcs

/-- The exact two-path-degree bound holds in any finite oriented graph of directed girth ≥ k−3 and k≥8. -/
theorem boundary_minus_three {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 8 ≤ k) (oriented : IsOriented G)
    (degree : ∀ v, k ≤ outdegree G v)
    (girth : ∀ r, r+1 < k-3 → ¬ HasCycle G r) :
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
  have hGirth (r : ℕ) (hr : r+1 < k-3) : ¬ HasCycle H r := by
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
  obtain ⟨p, hInj, path⟩ := boundary_minus_three_connected H hk hOr hDegree hGirth hConnected
  exact ⟨fun i => (p i).val, fun _ _ e => hInj (Subtype.ext e), path⟩

end OMA.ThomasseGirthMinusThree

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
open OMA.ThomasseGirthBoundary

/-- At the exact girth-k−3 boundary the broader high-girth theorem applies. -/
theorem OMA.solution : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ k oriented _nonTournament degree _hk _upper _low big noShort
  apply OMA.ThomasseGirthMinusThree.boundary_minus_three G big oriented degree
  intro r hr cycle
  obtain ⟨q, path, close⟩ := cycle
  exact noShort ⟨r, hr, q, path.1, path.2, close⟩
