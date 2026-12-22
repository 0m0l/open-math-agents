import OMAReductions.R_oeis_a328078_R1_H3_R1

namespace A328078Euler

open OMA.S_oeis_a328078

/-- A fresh prefix crossing cannot change the pen state if there is no wall. -/
theorem penDown_eq_of_gap (wall : ℕ → Bool) {a b : ℕ} (hab : a ≤ b)
    (gap : ∀ i, a < i → i ≤ b → wall i = false) :
    penDown wall a = penDown wall b := by
  have eq :
      ((Finset.Icc 1 a).filter (fun i => wall i = true)) =
      ((Finset.Icc 1 b).filter (fun i => wall i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨low, high⟩, on⟩
      exact ⟨⟨low, high.trans hab⟩, on⟩
    · rintro ⟨⟨low, high⟩, on⟩
      refine ⟨⟨low, ?_⟩, on⟩
      by_contra h
      rw [gap i (Nat.lt_of_not_ge h) high] at on
      cases on
  unfold penDown
  rw [eq]

/-- Every pen-down segment is joined by pen-down edges to the last crossed wall
or to the starting boundary if no wall has been crossed. -/
theorem penDown_run (wall : ℕ → Bool) {b : ℕ} (down : penDown wall b = true) :
    ∃ a ≤ b, (a = 0 ∨ wall a = true) ∧
      ∀ i, a ≤ i → i ≤ b → penDown wall i = true := by
  let crossed := insert 0 ((Finset.Icc 1 b).filter (fun i => wall i = true))
  have ne : crossed.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let a := crossed.max' ne
  have a_mem : a ∈ crossed := Finset.max'_mem _ _
  have bound : a ≤ b := by
    rcases Finset.mem_insert.mp a_mem with h | h
    · simp [h]
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
  have start : a = 0 ∨ wall a = true := by
    rcases Finset.mem_insert.mp a_mem with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_filter.mp h).2
  refine ⟨a, bound, start, fun i hia hib => ?_⟩
  rw [penDown_eq_of_gap wall hib ?_, down]
  intro j hij hjb
  cases h : wall j with
  | false => rfl
  | true =>
    have j_mem : j ∈ crossed := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjb⟩, h⟩)
    have hja : j ≤ a := Finset.le_max' _ _ j_mem
    omega

/-- Every new vertical segment lies in an uninterrupted run starting on an
older horizontal wall, with the bottom boundary as the default. -/
theorem vertical_weave_run {s d x y : ℕ} (g : Grid)
    (drawn : (weave s d true g).vertical x y = true)
    (new : g.vertical x y = false) :
    x < s ∧ ∃ a ≤ y, (a = 0 ∨ g.horizontal x a = true) ∧
      ∀ i, a ≤ i → i ≤ y → (weave s d true g).vertical x i = true := by
  simp only [weave, if_true, new, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at drawn
  obtain ⟨⟨interior, below⟩, down⟩ := drawn
  obtain ⟨a, ha, start, run⟩ := penDown_run (g.horizontal x) down
  refine ⟨interior.2.1, a, ha, start, fun i hia hiy => ?_⟩
  simp only [weave, if_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨⟨interior, hiy.trans_lt below⟩, run i hia hiy⟩

/-- Every new horizontal segment lies in an uninterrupted run starting on an
older vertical wall, with the left boundary as the default. -/
theorem horizontal_weave_run {s d x y : ℕ} (g : Grid)
    (drawn : (weave s d false g).horizontal x y = true)
    (new : g.horizontal x y = false) :
    y < s ∧ ∃ a ≤ x, (a = 0 ∨ g.vertical a y = true) ∧
      ∀ i, a ≤ i → i ≤ x → (weave s d false g).horizontal i y = true := by
  simp only [weave, Bool.false_eq_true, if_false, new, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at drawn
  obtain ⟨⟨interior, below⟩, down⟩ := drawn
  obtain ⟨a, ha, start, run⟩ := penDown_run (fun i => g.vertical i y) down
  refine ⟨interior.2.1, a, ha, start, fun i hia hix => ?_⟩
  simp only [weave, Bool.false_eq_true, if_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact Or.inr ⟨⟨interior, hix.trans_lt below⟩, run i hia hix⟩

/-- Two lattice vertices are joined exactly along drawn unit segments. -/
def wallGraph (g : Grid) : SimpleGraph (ℕ × ℕ) :=
  SimpleGraph.fromRel fun u v =>
    (v = (u.1, u.2 + 1) ∧ g.vertical u.1 u.2 = true) ∨
    (v = (u.1 + 1, u.2) ∧ g.horizontal u.1 u.2 = true)

theorem vertical_adj (g : Grid) {x y : ℕ} (h : g.vertical x y = true) :
    (wallGraph g).Adj (x, y) (x, y + 1) := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  exact ⟨by simp, Or.inl (Or.inl ⟨rfl, h⟩)⟩

theorem horizontal_adj (g : Grid) {x y : ℕ} (h : g.horizontal x y = true) :
    (wallGraph g).Adj (x, y) (x + 1, y) := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  exact ⟨by simp, Or.inl (Or.inr ⟨rfl, h⟩)⟩

/-- A consecutive chain of adjacent vertices gives a graph walk. -/
private theorem reachable_of_run {V : Type} (G : SimpleGraph V)
    (point : ℕ → V) {a b : ℕ} (hab : a ≤ b)
    (run : ∀ i, a ≤ i → i < b → G.Adj (point i) (point (i+1))) :
    G.Reachable (point a) (point b) := by
  induction b, hab using Nat.le_induction with
  | base => exact SimpleGraph.Reachable.rfl
  | succ b hab ih =>
    exact (ih (fun i hai hib => run i hai (by omega))).trans
      (run b hab (by omega)).reachable

/-- Every new vertical edge is joined in the augmented graph to its start. -/
theorem vertical_weave_reachable {s d x y : ℕ} (g : Grid)
    (drawn : (weave s d true g).vertical x y = true)
    (new : g.vertical x y = false) :
    x < s ∧ ∃ a ≤ y, (a = 0 ∨ g.horizontal x a = true) ∧
      (wallGraph (weave s d true g)).Reachable (x, a) (x, y + 1) := by
  obtain ⟨bound, a, ha, start, run⟩ := vertical_weave_run g drawn new
  exact ⟨bound, a, ha, start, reachable_of_run _ (fun i => (x,i)) (by omega)
    (fun i hai hiy => vertical_adj _ (run i hai (by omega)))⟩

/-- Every new horizontal edge is joined in the augmented graph to its start. -/
theorem horizontal_weave_reachable {s d x y : ℕ} (g : Grid)
    (drawn : (weave s d false g).horizontal x y = true)
    (new : g.horizontal x y = false) :
    y < s ∧ ∃ a ≤ x, (a = 0 ∨ g.vertical a y = true) ∧
      (wallGraph (weave s d false g)).Reachable (a, y) (x + 1, y) := by
  obtain ⟨bound, a, ha, start, run⟩ := horizontal_weave_run g drawn new
  exact ⟨bound, a, ha, start, reachable_of_run _ (fun i => (i,y)) (by omega)
    (fun i hai hix => horizontal_adj _ (run i hai (by omega)))⟩

theorem weave_keeps_vertical (g : Grid) {s d x y : ℕ} (upright : Bool)
    (h : g.vertical x y = true) : (weave s d upright g).vertical x y = true := by
  cases upright <;> simp [weave, h]

theorem weave_keeps_horizontal (g : Grid) {s d x y : ℕ} (upright : Bool)
    (h : g.horizontal x y = true) : (weave s d upright g).horizontal x y = true := by
  cases upright <;> simp [weave, h]

theorem wallGraph_le_weave (g : Grid) (s d : ℕ) (upright : Bool) :
    wallGraph g ≤ wallGraph (weave s d upright g) := by
  intro u v h
  have preserve (a b : ℕ × ℕ) :
      ((b = (a.1, a.2 + 1) ∧ g.vertical a.1 a.2 = true) ∨
       (b = (a.1 + 1, a.2) ∧ g.horizontal a.1 a.2 = true)) →
       (wallGraph (weave s d upright g)).Adj a b := by
    rintro (⟨rfl, wall⟩ | ⟨rfl, wall⟩)
    · exact vertical_adj _ (weave_keeps_vertical g upright wall)
    · exact horizontal_adj _ (weave_keeps_horizontal g upright wall)
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, forward | reverse⟩
  · exact preserve u v forward
  · exact (preserve v u reverse).symm

/-- All four boundary sides are reachable from the bottom-left corner. -/
theorem boundary_vertical_start {s x y : ℕ} (h : (boundary s).vertical x y = true) :
    (wallGraph (boundary s)).Reachable (0,0) (x,y) := by
  have hx : x = 0 ∨ x = s := (by simpa [boundary] using h : (x = 0 ∨ x = s) ∧ y < s).1
  have hy : y < s := (by simpa [boundary] using h : (x = 0 ∨ x = s) ∧ y < s).2
  have bottom : (wallGraph (boundary s)).Reachable (0,0) (x,0) :=
    reachable_of_run _ (fun i => (i,0)) (Nat.zero_le x)
      (fun i _ hi => horizontal_adj _ (by simp [boundary]; omega))
  exact bottom.trans (reachable_of_run _ (fun i => (x,i)) (Nat.zero_le y)
    (fun i _ hi => vertical_adj _ (by simp [boundary, hx]; omega)))

theorem boundary_horizontal_start {s x y : ℕ} (h : (boundary s).horizontal x y = true) :
    (wallGraph (boundary s)).Reachable (0,0) (x,y) := by
  have hy : y = 0 ∨ y = s := (by simpa [boundary] using h : (y = 0 ∨ y = s) ∧ x < s).1
  have hx : x < s := (by simpa [boundary] using h : (y = 0 ∨ y = s) ∧ x < s).2
  have left : (wallGraph (boundary s)).Reachable (0,0) (0,y) :=
    reachable_of_run _ (fun i => (0,i)) (Nat.zero_le y)
      (fun i _ hi => vertical_adj _ (by simp [boundary]; omega))
  exact left.trans (reachable_of_run _ (fun i => (i,y)) (Nat.zero_le x)
    (fun i _ hi => horizontal_adj _ (by simp [boundary, hy]; omega)))

/-- Every drawn segment starts at a vertex reachable from the bottom-left corner. -/
def Rooted (g : Grid) : Prop :=
  (∀ x y, g.vertical x y = true → (wallGraph g).Reachable (0,0) (x,y)) ∧
  (∀ x y, g.horizontal x y = true → (wallGraph g).Reachable (0,0) (x,y))

theorem weave_rooted (g : Grid) (s d : ℕ) (upright : Bool)
    (bottom : ∀ x < s, g.horizontal x 0 = true)
    (left : ∀ y < s, g.vertical 0 y = true) (rooted : Rooted g) :
    Rooted (weave s d upright g) := by
  have preserve := wallGraph_le_weave g s d upright
  cases upright with
  | false =>
    refine ⟨fun x y h => (rooted.1 x y h).mono preserve, fun x y h => ?_⟩
    cases old : g.horizontal x y with
    | true => exact (rooted.2 x y old).mono preserve
    | false =>
      obtain ⟨bound, a, _, start, reaches⟩ := horizontal_weave_reachable g h old
      have atStart : (wallGraph g).Reachable (0,0) (a,y) := by
        rcases start with rfl | wall
        · exact rooted.1 0 y (left y bound)
        · exact rooted.1 a y wall
      exact ((atStart.mono preserve).trans reaches).trans (horizontal_adj _ h).reachable.symm
  | true =>
    refine ⟨fun x y h => ?_, fun x y h => (rooted.2 x y h).mono preserve⟩
    cases old : g.vertical x y with
    | true => exact (rooted.1 x y old).mono preserve
    | false =>
      obtain ⟨bound, a, _, start, reaches⟩ := vertical_weave_reachable g h old
      have atStart : (wallGraph g).Reachable (0,0) (x,a) := by
        rcases start with rfl | wall
        · exact rooted.2 x 0 (bottom x bound)
        · exact rooted.2 x a wall
      exact ((atStart.mono preserve).trans reaches).trans (vertical_adj _ h).reachable.symm

/-- Keeping the final lattice fixed, every pass preserves the boundary and
joins every drawn segment to its bottom-left corner. -/
theorem passes_rooted (s k : ℕ) :
    (∀ x < s, (passes s k).horizontal x 0 = true) ∧
    (∀ y < s, (passes s k).vertical 0 y = true) ∧ Rooted (passes s k) := by
  induction k with
  | zero =>
    exact ⟨fun x hx => by simp [passes, boundary, hx],
      fun y hy => by simp [passes, boundary, hy],
      fun _ _ h => boundary_vertical_start h,
      fun _ _ h => boundary_horizontal_start h⟩
  | succ k ih =>
    rw [passes]
    exact ⟨fun x hx => weave_keeps_horizontal _ _ (ih.1 x hx),
      fun y hy => weave_keeps_vertical _ _ (ih.2.1 y hy),
      weave_rooted _ _ _ _ ih.1 ih.2.1 ih.2.2⟩

theorem grid_rooted (n : ℕ) : Rooted (grid n) :=
  (passes_rooted (side n) n).2.2

theorem passes_keeps_vertical_boundary (s k : ℕ) {x y : ℕ}
    (h : (boundary s).vertical x y = true) : (passes s k).vertical x y = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [passes]
    exact weave_keeps_vertical _ _ ih

theorem passes_keeps_horizontal_boundary (s k : ℕ) {x y : ℕ}
    (h : (boundary s).horizontal x y = true) : (passes s k).horizontal x y = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [passes]
    exact weave_keeps_horizontal _ _ ih

/-- All segment endpoints lie in the square lattice, including its boundary. -/
def WallsInSquare (s : ℕ) (g : Grid) : Prop :=
  (∀ x y, g.vertical x y = true → x ≤ s ∧ y < s) ∧
  (∀ x y, g.horizontal x y = true → x < s ∧ y ≤ s)

theorem weave_wallsInSquare (g : Grid) (s d : ℕ) (upright : Bool)
    (bounds : WallsInSquare s g) : WallsInSquare s (weave s d upright g) := by
  cases upright with
  | false =>
    refine ⟨bounds.1, fun x y drawn => ?_⟩
    simp only [weave, Bool.false_eq_true, if_false, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at drawn
    rcases drawn with old | ⟨⟨⟨_, hy, _⟩, hx⟩, _⟩
    · exact bounds.2 x y old
    · exact ⟨hx, hy.le⟩
  | true =>
    refine ⟨fun x y drawn => ?_, bounds.2⟩
    simp only [weave, if_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at drawn
    rcases drawn with old | ⟨⟨⟨_, hx, _⟩, hy⟩, _⟩
    · exact bounds.1 x y old
    · exact ⟨hx.le, hy⟩

theorem passes_wallsInSquare (s k : ℕ) : WallsInSquare s (passes s k) := by
  induction k with
  | zero =>
    constructor <;> intro x y h <;> simp [passes, boundary] at h <;> omega
  | succ k ih =>
    rw [passes]
    exact weave_wallsInSquare _ _ _ _ ih

theorem grid_wallsInSquare (n : ℕ) : WallsInSquare (side n) (grid n) :=
  passes_wallsInSquare (side n) n


/-- Orient the walls upwards and to the right, and retain only unit
segments inside the square. -/
abbrev VerticalWall (s : ℕ) (g : Grid) :=
  {p : Fin (s+1) × Fin s // g.vertical p.1 p.2 = true}

abbrev HorizontalWall (s : ℕ) (g : Grid) :=
  {p : Fin s × Fin (s+1) // g.horizontal p.1 p.2 = true}

abbrev WallEdge (s : ℕ) (g : Grid) := VerticalWall s g ⊕ HorizontalWall s g

def wallStart {s : ℕ} {g : Grid} : WallEdge s g → ℕ × ℕ
  | .inl e => (e.val.1, e.val.2)
  | .inr e => (e.val.1, e.val.2)

def wallEnd {s : ℕ} {g : Grid} : WallEdge s g → ℕ × ℕ
  | .inl e => (e.val.1, e.val.2.val + 1)
  | .inr e => (e.val.1.val + 1, e.val.2)

/-- The finite incidence matrix only needs vertices incident to a wall. -/
def activeVertices (s : ℕ) (g : Grid) : Finset (ℕ × ℕ) :=
  (Finset.univ.image (wallStart (s := s) (g := g))) ∪
  (Finset.univ.image (wallEnd (s := s) (g := g)))

def activeStart {s : ℕ} {g : Grid} (e : WallEdge s g) : ↥(activeVertices s g) :=
  ⟨wallStart e, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩

def activeEnd {s : ℕ} {g : Grid} (e : WallEdge s g) : ↥(activeVertices s g) :=
  ⟨wallEnd e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩

theorem wall_edge_adj {s : ℕ} {g : Grid} (e : WallEdge s g) :
    (wallGraph g).Adj (wallStart e) (wallEnd e) := by
  cases e with
  | inl edge => exact vertical_adj g edge.property
  | inr edge => exact horizontal_adj g edge.property

theorem wall_adj_of_inSquare {s : ℕ} {g : Grid} (bounds : WallsInSquare s g)
    {u v : ℕ × ℕ} (adj : (wallGraph g).Adj u v) :
    ∃ e : WallEdge s g, (wallStart e = u ∧ wallEnd e = v) ∨
      (wallStart e = v ∧ wallEnd e = u) := by
  have oriented (a b : ℕ × ℕ) :
      ((b = (a.1, a.2 + 1) ∧ g.vertical a.1 a.2 = true) ∨
       (b = (a.1 + 1, a.2) ∧ g.horizontal a.1 a.2 = true)) →
       ∃ e : WallEdge s g, wallStart e = a ∧ wallEnd e = b := by
    rintro (⟨rfl, wall⟩ | ⟨rfl, wall⟩)
    · obtain ⟨hx, hy⟩ := bounds.1 _ _ wall
      exact ⟨.inl ⟨(⟨a.1, by omega⟩, ⟨a.2, hy⟩), wall⟩, rfl, rfl⟩
    · obtain ⟨hx, hy⟩ := bounds.2 _ _ wall
      exact ⟨.inr ⟨(⟨a.1, hx⟩, ⟨a.2, by omega⟩), wall⟩, rfl, rfl⟩
  rcases (SimpleGraph.fromRel_adj _ _ _).mp adj with ⟨_, forward | reverse⟩
  · obtain ⟨e, he⟩ := oriented u v forward
    exact ⟨e, Or.inl he⟩
  · obtain ⟨e, he⟩ := oriented v u reverse
    exact ⟨e, Or.inr he⟩

section Incidence

variable {V E : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

/-- The oriented incidence map sends each edge coefficient to opposite
contributions at its two endpoints. -/
def incidence (source target : E → V) : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  ∑ e, (LinearMap.proj e).smulRight (Pi.single (target e) 1 - Pi.single (source e) 1)

def vertexSum : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ v, LinearMap.proj v

omit [Fintype V] in
theorem incidence_single (source target : E → V) (e : E) :
    incidence source target (Pi.single e 1) =
      Pi.single (target e) 1 - Pi.single (source e) 1 := by
  simp [incidence, LinearMap.sum_apply, LinearMap.smulRight_apply, Pi.single_apply]

omit [DecidableEq E] in
theorem vertexSum_incidence (source target : E → V) (weight : E → ZMod 2) :
    vertexSum (incidence source target weight) = 0 := by
  rw [incidence, LinearMap.sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro e _
  simp [vertexSum, LinearMap.sum_apply, LinearMap.smulRight_apply, Pi.single_apply,
    Finset.sum_sub_distrib]

/-- The edge relation includes both directions through `fromRel`. -/
def incidenceGraph (source target : E → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => ∃ e, source e = a ∧ target e = b

omit [Fintype V] in
theorem endpoint_difference_mem_range (source target : E → V) {a b : V}
    (walk : (incidenceGraph source target).Reachable a b) :
    Pi.single b (1 : ZMod 2) - Pi.single a 1 ∈ LinearMap.range (incidence source target) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at walk
  induction walk with
  | refl => simp
  | @tail b c _ adj ih =>
    have step : Pi.single c (1 : ZMod 2) - Pi.single b 1 ∈
        LinearMap.range (incidence source target) := by
      rcases (SimpleGraph.fromRel_adj _ _ _).mp adj with ⟨_, ⟨e, he₁, he₂⟩ | ⟨e, he₁, he₂⟩⟩
      · exact ⟨Pi.single e 1, by rw [incidence_single, he₁, he₂]⟩
      · exact ⟨-Pi.single e 1, by rw [map_neg, incidence_single, he₁, he₂, neg_sub]⟩
    convert (LinearMap.range (incidence source target)).add_mem step ih using 1
    abel

/-- In a rooted connected graph, any loading with total zero can be
assembled from paths leading from the root to individual vertices. -/
theorem incidence_range_eq_ker (source target : E → V) (root : V)
    (connected : ∀ v, (incidenceGraph source target).Reachable root v) :
    LinearMap.range (incidence source target) = (vertexSum (V := V)).ker := by
  apply le_antisymm
  · rintro _ ⟨weight, rfl⟩
    exact LinearMap.mem_ker.mpr (vertexSum_incidence source target weight)
  · intro w hw
    have total : ∑ v, w v = 0 := by
      simpa [vertexSum, LinearMap.sum_apply] using LinearMap.mem_ker.mp hw
    have indicators : (∑ v, w v • Pi.single v (1 : ZMod 2)) = w := by
      ext v
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    have expand :
        (∑ v, w v • (Pi.single v (1 : ZMod 2) - Pi.single root 1)) = w := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [total, zero_smul, sub_zero, indicators]
    rw [← expand]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _
      (endpoint_difference_mem_range source target (connected v))

/-- The nullity of a connected graph's incidence map is its edge count
minus its vertex count plus one, expressed without truncated subtraction. -/
theorem incidence_nullity (source target : E → V) (root : V)
    (connected : ∀ v, (incidenceGraph source target).Reachable root v) :
    Module.finrank (ZMod 2) (incidence source target).ker + Fintype.card V =
      Fintype.card E + 1 := by
  have onto : Function.Surjective (vertexSum (V := V)) :=
    fun z => ⟨Pi.single root z, by simp [vertexSum, LinearMap.sum_apply, Pi.single_apply]⟩
  have rank : Module.finrank (ZMod 2) (vertexSum (V := V)).range = 1 := by
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_self]
  have sumRank := (vertexSum (V := V)).finrank_range_add_finrank_ker
  have edgeRank := (incidence source target).finrank_range_add_finrank_ker
  rw [rank, Module.finrank_fintype_fun_eq_card] at sumRank
  rw [incidence_range_eq_ker source target root connected, Module.finrank_fintype_fun_eq_card]
    at edgeRank
  omega


end Incidence

/-- Adjacency of the finite wall graph agrees with adjacency in the lattice. -/
theorem active_adj_of_wall_adj {s : ℕ} {g : Grid} (bounds : WallsInSquare s g)
    {u v : ↥(activeVertices s g)} (adj : (wallGraph g).Adj u.val v.val) :
    (incidenceGraph activeStart activeEnd).Adj u v := by
  obtain ⟨e, he | he⟩ := wall_adj_of_inSquare bounds adj
  · exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun eq => adj.ne (congrArg Subtype.val eq),
        Or.inl ⟨e, Subtype.ext he.1, Subtype.ext he.2⟩⟩
  · exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun eq => adj.ne (congrArg Subtype.val eq),
        Or.inr ⟨e, Subtype.ext he.1, Subtype.ext he.2⟩⟩

/-- A wall walk between active vertices lifts to the finite incidence graph. -/
theorem active_reachable_of_wall {s : ℕ} {g : Grid} (bounds : WallsInSquare s g)
    {u v : ↥(activeVertices s g)} (path : (wallGraph g).Reachable u.val v.val) :
    (incidenceGraph activeStart activeEnd).Reachable u v := by
  have lift {b : ℕ × ℕ} (walk : Relation.ReflTransGen (wallGraph g).Adj u.val b) :
      ∀ hb : b ∈ activeVertices s g,
        (incidenceGraph activeStart activeEnd).Reachable u ⟨b,hb⟩ := by
    induction walk with
    | refl => intro _; exact SimpleGraph.Reachable.rfl
    | @tail a b _ step ih =>
      intro hb
      have ha : a ∈ activeVertices s g := by
        obtain ⟨e, he | he⟩ := wall_adj_of_inSquare bounds step
        · exact he.1 ▸ (activeStart e).property
        · exact he.2 ▸ (activeEnd e).property
      exact (ih ha).trans
        (active_adj_of_wall_adj bounds (u := ⟨a,ha⟩) (v := ⟨b,hb⟩) step).reachable
  exact lift ((SimpleGraph.reachable_iff_reflTransGen _ _).mp path) v.property

/-- The active vertices of the Conant grid form one finite component. -/
theorem grid_incidence_connected (n : ℕ) :
    ∃ root : ↥(activeVertices (side n) (grid n)),
      ∀ v, (incidenceGraph activeStart activeEnd).Reachable root v := by
  have positive : 0 < side n := by simp [side]
  let e : WallEdge (side n) (grid n) :=
    .inr ⟨(⟨0,positive⟩,⟨0,by omega⟩), (passes_rooted (side n) n).1 0 positive⟩
  refine ⟨activeStart e, fun v => active_reachable_of_wall (grid_wallsInSquare n) ?_⟩
  change (wallGraph (grid n)).Reachable (0,0) v.val
  have fromRoot (edge : WallEdge (side n) (grid n)) :
      (wallGraph (grid n)).Reachable (0,0) (wallStart edge) := by
    cases edge with
    | inl edge => exact (grid_rooted n).1 _ _ edge.property
    | inr edge => exact (grid_rooted n).2 _ _ edge.property
  rcases Finset.mem_union.mp v.property with start | finish
  · obtain ⟨edge, _, he⟩ := Finset.mem_image.mp start
    exact he ▸ fromRoot edge
  · obtain ⟨edge, _, he⟩ := Finset.mem_image.mp finish
    exact he ▸ (fromRoot edge).trans (wall_edge_adj edge).reachable

theorem grid_incidence_nullity (n : ℕ) :
    Module.finrank (ZMod 2)
      (incidence (activeStart (s := side n) (g := grid n)) activeEnd).ker +
      (activeVertices (side n) (grid n)).card =
    Fintype.card (WallEdge (side n) (grid n)) + 1 := by
  obtain ⟨root, connected⟩ := grid_incidence_connected n
  simpa using incidence_nullity activeStart activeEnd root connected


/-- An active vertex is precisely one of the four possible endpoints counted
by the wall-vertex predicate of the reduction. -/
theorem mem_activeVertices {s : ℕ} {g : Grid} (bounds : WallsInSquare s g)
    {x y : ℕ} :
    (x,y) ∈ activeVertices s g ↔
      g.vertical x y = true ∨ (0 < y ∧ g.vertical x (y-1) = true) ∨
      g.horizontal x y = true ∨ (0 < x ∧ g.horizontal (x-1) y = true) := by
  constructor
  · intro mem
    rcases Finset.mem_union.mp mem with start | finish
    · obtain ⟨edge, _, he⟩ := Finset.mem_image.mp start
      cases edge with
      | inl e =>
        simp only [wallStart, Prod.mk.injEq] at he
        rw [← he.1, ← he.2]
        exact Or.inl e.property
      | inr e =>
        simp only [wallStart, Prod.mk.injEq] at he
        rw [← he.1, ← he.2]
        exact Or.inr (Or.inr (Or.inl e.property))
    · obtain ⟨edge, _, he⟩ := Finset.mem_image.mp finish
      cases edge with
      | inl e =>
        simp only [wallEnd, Prod.mk.injEq] at he
        rw [← he.1, ← he.2]
        exact Or.inr (Or.inl ⟨by omega, by simpa using e.property⟩)
      | inr e =>
        simp only [wallEnd, Prod.mk.injEq] at he
        rw [← he.1, ← he.2]
        exact Or.inr (Or.inr (Or.inr ⟨by omega, by simpa using e.property⟩))
  · rintro (v | ⟨hy, v⟩ | h | ⟨hx, h⟩)
    · obtain ⟨hx, hy⟩ := bounds.1 _ _ v
      let e : WallEdge s g := .inl ⟨(⟨x, by omega⟩, ⟨y, hy⟩), v⟩
      exact (activeStart e).property
    · obtain ⟨hx, below⟩ := bounds.1 _ _ v
      let e : WallEdge s g := .inl ⟨(⟨x, by omega⟩, ⟨y-1, below⟩), v⟩
      have eq : wallEnd e = (x,y) := by simp [e, wallEnd, Nat.sub_add_cancel (by omega : 1 ≤ y)]
      exact eq ▸ (activeEnd e).property
    · obtain ⟨hx, hy⟩ := bounds.2 _ _ h
      let e : WallEdge s g := .inr ⟨(⟨x, hx⟩, ⟨y, by omega⟩), h⟩
      exact (activeStart e).property
    · obtain ⟨before, hy⟩ := bounds.2 _ _ h
      let e : WallEdge s g := .inr ⟨(⟨x-1,before⟩, ⟨y, by omega⟩), h⟩
      have eq : wallEnd e = (x,y) := by simp [e, wallEnd, Nat.sub_add_cancel (by omega : 1 ≤ x)]
      exact eq ▸ (activeEnd e).property

section GridPotential

variable {A : Type} [AddCommGroup A]

/-- Integrate vertical edge labels from the left exterior. -/
def cellPotential (vertical : ℕ → ℕ → A) (x y : ℕ) : A :=
  ∑ i ∈ Finset.range x, vertical i y

theorem cellPotential_step_x (vertical : ℕ → ℕ → A) (x y : ℕ) :
    cellPotential vertical (x+1) y - cellPotential vertical x y = vertical x y := by
  simp [cellPotential, Finset.sum_range_succ]

/-- The vertex equations telescope to recover the horizontal edge label.
The shift by one puts the exterior at row and column zero. -/
theorem cellPotential_step_y (vertical horizontal : ℕ → ℕ → A)
    (left : ∀ y, horizontal 0 y = 0)
    (vertex : ∀ x y, vertical x (y+1) - vertical x y =
      horizontal (x+1) y - horizontal x y) (x y : ℕ) :
    cellPotential vertical x (y+1) - cellPotential vertical x y = horizontal x y := by
  induction x with
  | zero => simp [cellPotential, left]
  | succ x ih =>
    calc
      _ = (cellPotential vertical x (y+1) - cellPotential vertical x y) +
          (vertical x (y+1) - vertical x y) := by
            simp only [cellPotential, Finset.sum_range_succ]
            abel
      _ = _ := by rw [ih, vertex]; abel

/-- At the right exterior the integrated potential stays zero from row to row. -/
theorem cellPotential_right_zero (vertical horizontal : ℕ → ℕ → A) (width : ℕ)
    (left : ∀ y, horizontal 0 y = 0) (right : ∀ y, horizontal width y = 0)
    (bottom : ∀ x, vertical x 0 = 0)
    (vertex : ∀ x y, vertical x (y+1) - vertical x y =
      horizontal (x+1) y - horizontal x y) (y : ℕ) :
    cellPotential vertical width y = 0 := by
  induction y with
  | zero => simp [cellPotential, bottom]
  | succ y ih =>
    have step := cellPotential_step_y vertical horizontal left vertex width y
    rwa [ih, sub_zero, right] at step


end GridPotential

section WallLabels

private def endpointLoad {E V : Type} [Fintype E] [DecidableEq V]
    (endpoint : E → V) (w : E → ZMod 2) (p : V) : ZMod 2 :=
  ∑ e, if endpoint e = p then w e else 0

def verticalLabel {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2) (x y : ℕ) : ZMod 2 :=
  endpointLoad (fun e : VerticalWall s g => ((e.val.1 : ℕ), e.val.2.val + 1))
    (fun e => w (.inl e)) (x,y)

def horizontalLabel {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2) (x y : ℕ) : ZMod 2 :=
  endpointLoad (fun e : HorizontalWall s g => (e.val.1.val + 1, (e.val.2 : ℕ)))
    (fun e => w (.inr e)) (x,y)

theorem verticalLabel_bottom {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2) (x : ℕ) :
    verticalLabel w x 0 = 0 := by
  simp [verticalLabel, endpointLoad, Prod.mk.injEq]

theorem horizontalLabel_left {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2) (y : ℕ) :
    horizontalLabel w 0 y = 0 := by
  simp [horizontalLabel, endpointLoad, Prod.mk.injEq]

private theorem incidence_eq_load {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2)
    (p : ↥(activeVertices s g)) :
    incidence activeStart activeEnd w p =
      endpointLoad wallEnd w p.val - endpointLoad wallStart w p.val := by
  simp only [incidence, LinearMap.sum_apply, LinearMap.smulRight_apply, Finset.sum_apply,
    Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, endpointLoad, Subtype.ext_iff, activeStart, activeEnd,
    LinearMap.proj_apply, eq_comm]

/-- At each active vertex the incidence map is the difference of incoming
and outgoing labels in the two directions. -/
theorem incidence_at {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2)
    (p : ↥(activeVertices s g)) :
    incidence activeStart activeEnd w p =
      verticalLabel w p.val.1 p.val.2 - verticalLabel w p.val.1 (p.val.2 + 1) +
      (horizontalLabel w p.val.1 p.val.2 - horizontalLabel w (p.val.1 + 1) p.val.2) := by
  rcases p with ⟨⟨x,y⟩,hp⟩
  rw [incidence_eq_load]
  simp only [endpointLoad, Fintype.sum_sum_type, wallStart, wallEnd,
    verticalLabel, horizontalLabel, Prod.mk.injEq, Nat.add_right_cancel_iff]
  abel

/-- Evaluating a vertical label at a drawn segment recovers its coefficient. -/
theorem verticalLabel_at {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2)
    (e : VerticalWall s g) :
    verticalLabel w e.val.1.val (e.val.2.val+1) = w (.inl e) := by
  unfold verticalLabel endpointLoad
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ different
    apply if_neg
    intro eq
    apply different
    obtain ⟨hx,hy⟩ : f.val.1.val = e.val.1.val ∧ f.val.2.val = e.val.2.val := by simpa using eq
    exact Subtype.ext (Prod.ext (Fin.ext hx) (Fin.ext hy))
  · simp

theorem horizontalLabel_at {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2)
    (e : HorizontalWall s g) :
    horizontalLabel w (e.val.1.val+1) e.val.2.val = w (.inr e) := by
  unfold horizontalLabel endpointLoad
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ different
    apply if_neg
    intro eq
    apply different
    obtain ⟨hx,hy⟩ : f.val.1.val = e.val.1.val ∧ f.val.2.val = e.val.2.val := by simpa using eq
    exact Subtype.ext (Prod.ext (Fin.ext hx) (Fin.ext hy))
  · simp

theorem verticalLabel_gap {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2)
    {x y : ℕ} (gap : g.vertical x y = false) : verticalLabel w x (y+1) = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  split
  next eq =>
    obtain ⟨hx, hy⟩ : (e.val.1 : ℕ) = x ∧ (e.val.2 : ℕ) = y := by simpa using eq
    have wall := e.property
    rw [hx, hy, gap] at wall
    cases wall
  next => rfl

theorem horizontalLabel_gap {s : ℕ} {g : Grid} (w : WallEdge s g → ZMod 2)
    {x y : ℕ} (gap : g.horizontal x y = false) : horizontalLabel w (x+1) y = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  split
  next eq =>
    obtain ⟨hx, hy⟩ : (e.val.1 : ℕ) = x ∧ (e.val.2 : ℕ) = y := by simpa using eq
    have wall := e.property
    rw [hx, hy, gap] at wall
    cases wall
  next => rfl

/-- A kernel element obeys the signed vertex equation on the entire lattice.
Outside the active vertices every incident label is zero. -/
theorem kernel_vertex_equation {s : ℕ} {g : Grid} (bounds : WallsInSquare s g)
    (w : (incidence (activeStart (s := s) (g := g)) activeEnd).ker) (x y : ℕ) :
    verticalLabel w.val x (y+1) - verticalLabel w.val x y =
      (-horizontalLabel w.val (x+1) y) - (-horizontalLabel w.val x y) := by
  by_cases active : (x,y) ∈ activeVertices s g
  · have eq := congrFun (LinearMap.mem_ker.mp w.property) (⟨(x,y), active⟩ : ↥(activeVertices s g))
    rw [incidence_at] at eq
    change verticalLabel w.val x y - verticalLabel w.val x (y+1) +
      (horizontalLabel w.val x y - horizontalLabel w.val (x+1) y) = 0 at eq
    linear_combination -eq
  · have noWall := mt (mem_activeVertices bounds).mpr active
    push Not at noWall
    obtain ⟨vout, vin, hout, hin⟩ := noWall
    have prevV : verticalLabel w.val x y = 0 := by
      cases y with
      | zero => exact verticalLabel_bottom _ _
      | succ y => exact verticalLabel_gap _ (Bool.eq_false_iff.mpr (vin (by omega)))
    have prevH : horizontalLabel w.val x y = 0 := by
      cases x with
      | zero => exact horizontalLabel_left _ _
      | succ x => exact horizontalLabel_gap _ (Bool.eq_false_iff.mpr (hin (by omega)))
    rw [prevV, prevH, verticalLabel_gap _ (Bool.eq_false_iff.mpr vout),
      horizontalLabel_gap _ (Bool.eq_false_iff.mpr hout)]
    simp


end WallLabels

section CellComponents

variable {V : Type} (G : SimpleGraph V)

/-- Potentials are constant across each edge of the cell graph. -/
def EdgeConstants : Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {f | ∀ u v, G.Adj u v → f u = f v}
  zero_mem' := fun _ _ _ => rfl
  add_mem' hf hg := fun u v h => congrArg₂ (· + ·) (hf u v h) (hg u v h)
  smul_mem' r _ hf := fun u v h => congrArg (r • ·) (hf u v h)

theorem edgeConstant_eq_of_reachable (f : EdgeConstants G) {u v : V}
    (walk : G.Reachable u v) : f.val u = f.val v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at walk
  induction walk with
  | refl => rfl
  | tail _ step ih => exact ih.trans (f.property _ _ step)

/-- Gap-constant potentials are the functions on connected components. -/
def componentEquiv : (G.ConnectedComponent → ZMod 2) ≃ₗ[ZMod 2] EdgeConstants G where
  toFun f := ⟨f ∘ G.connectedComponentMk,
    fun _ _ adj => congrArg f (SimpleGraph.ConnectedComponent.sound adj.reachable)⟩
  invFun f := SimpleGraph.ConnectedComponent.lift f.val
    (fun _ _ walk _ => edgeConstant_eq_of_reachable G f walk.reachable)
  left_inv f := by
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind
    rfl
  right_inv f := by
    apply Subtype.ext
    funext v
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cellConstants_finrank (n : ℕ) :
    Module.finrank (ZMod 2) (EdgeConstants (cells n)) = a n := by
  classical
  rw [← (componentEquiv (cells n)).finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact (Nat.card_eq_fintype_card).symm


end CellComponents

abbrev GridKernel (n : ℕ) :=
  (incidence (activeStart (s := side n) (g := grid n)) activeEnd).ker

/-- An even edge assignment extends uniquely to a potential by integrating
along each row from the left exterior. -/
def kernelPotential {n : ℕ} (w : GridKernel n) (x y : ℕ) : ZMod 2 :=
  cellPotential (verticalLabel w.val) x y

theorem kernelPotential_step_x {n : ℕ} (w : GridKernel n) (x y : ℕ) :
    kernelPotential w (x+1) y - kernelPotential w x y = verticalLabel w.val x y :=
  cellPotential_step_x _ _ _

theorem kernelPotential_step_y {n : ℕ} (w : GridKernel n) (x y : ℕ) :
    kernelPotential w x (y+1) - kernelPotential w x y = -horizontalLabel w.val x y := by
  apply cellPotential_step_y _ (fun x y => -horizontalLabel w.val x y)
  · intro j
    simp [horizontalLabel_left]
  · exact kernel_vertex_equation (grid_wallsInSquare n) w

theorem kernelPotential_zero_left {n : ℕ} (w : GridKernel n) (y : ℕ) :
    kernelPotential w 0 y = 0 := by
  simp [kernelPotential, cellPotential]

theorem kernelPotential_zero_bottom {n : ℕ} (w : GridKernel n) (x : ℕ) :
    kernelPotential w x 0 = 0 := by
  simp [kernelPotential, cellPotential, verticalLabel_bottom]

theorem kernelPotential_zero_top {n : ℕ} (w : GridKernel n) (x : ℕ) :
    kernelPotential w x (side n + 1) = 0 := by
  unfold kernelPotential cellPotential
  apply Finset.sum_eq_zero
  intro i _
  apply verticalLabel_gap
  rw [Bool.eq_false_iff]
  exact fun drawn => (lt_irrefl _ ((grid_wallsInSquare n).1 _ _ drawn).2)

theorem kernelPotential_zero_right {n : ℕ} (w : GridKernel n) (y : ℕ) :
    kernelPotential w (side n + 1) y = 0 := by
  apply cellPotential_right_zero (verticalLabel w.val) (fun x y => -horizontalLabel w.val x y)
  · intro j
    simp [horizontalLabel_left]
  · intro j
    rw [horizontalLabel_gap, neg_zero]
    rw [Bool.eq_false_iff]
    exact fun drawn => (lt_irrefl _ ((grid_wallsInSquare n).2 _ _ drawn).1)
  · exact verticalLabel_bottom _
  · exact kernel_vertex_equation (grid_wallsInSquare n) w

/-- The integrated values agree across every gap, so they descend to
functions on the connected components of the cell graph. -/
def kernelCells (n : ℕ) (w : GridKernel n) : EdgeConstants (cells n) := by
  refine ⟨fun p => kernelPotential w (p.1.val+1) (p.2.val+1), ?_⟩
  have oriented (a b : Fin (side n) × Fin (side n)) :
      ((b.1.val = a.1.val+1 ∧ b.2 = a.2 ∧ (grid n).vertical b.1 b.2 = false) ∨
       (b.2.val = a.2.val+1 ∧ b.1 = a.1 ∧ (grid n).horizontal b.1 b.2 = false)) →
      kernelPotential w (a.1.val+1) (a.2.val+1) =
        kernelPotential w (b.1.val+1) (b.2.val+1) := by
    rintro (⟨hx, hy, gap⟩ | ⟨hy, hx, gap⟩)
    · have step := kernelPotential_step_x w b.1.val (b.2.val+1)
      rw [verticalLabel_gap _ gap] at step
      simpa only [hx,hy] using (sub_eq_zero.mp step).symm
    · have step := kernelPotential_step_y w (b.1.val+1) b.2.val
      rw [horizontalLabel_gap _ gap, neg_zero] at step
      simpa only [hx,hy] using (sub_eq_zero.mp step).symm
  intro a b adj
  rcases (SimpleGraph.fromRel_adj _ _ _).mp adj with ⟨_, forward | reverse⟩
  · exact oriented a b forward
  · exact (oriented b a reverse).symm

theorem kernelCells_injective (n : ℕ) : Function.Injective (kernelCells n) := by
  intro u v eq
  have potential (x y : ℕ) (hx : x ≤ side n + 1) (hy : y ≤ side n + 1) :
      kernelPotential u x y = kernelPotential v x y := by
    by_cases xl : x = 0
    · simp [xl, kernelPotential_zero_left]
    by_cases xr : x = side n + 1
    · simp [xr, kernelPotential_zero_right]
    by_cases yb : y = 0
    · simp [yb, kernelPotential_zero_bottom]
    by_cases yt : y = side n + 1
    · simp [yt, kernelPotential_zero_top]
    let p : Fin (side n) × Fin (side n) :=
      (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩)
    have h := congrArg (fun f : EdgeConstants (cells n) => f.val p) eq
    change kernelPotential u ((x-1)+1) ((y-1)+1) =
      kernelPotential v ((x-1)+1) ((y-1)+1) at h
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ x), Nat.sub_add_cancel (by omega : 1 ≤ y)] using h
  apply Subtype.ext
  funext e
  cases e with
  | inl e =>
    have hu := kernelPotential_step_x u e.val.1.val (e.val.2.val+1)
    have hv := kernelPotential_step_x v e.val.1.val (e.val.2.val+1)
    rw [verticalLabel_at] at hu hv
    rw [← hu, ← hv, potential, potential] <;>
      have := e.val.1.isLt <;> have := e.val.2.isLt <;> omega
  | inr e =>
    have hu := kernelPotential_step_y u (e.val.1.val+1) e.val.2.val
    have hv := kernelPotential_step_y v (e.val.1.val+1) e.val.2.val
    rw [horizontalLabel_at] at hu hv
    apply neg_injective
    change -u.val (.inr e) = -v.val (.inr e)
    rw [← hu, ← hv, potential, potential] <;>
      have := e.val.1.isLt <;> have := e.val.2.isLt <;> omega


/-- Extend values on the cells by zero on the exterior. The cell at
lattice coordinates `(x,y)` is accessed at `(x+1,y+1)`. -/
def extendCells {s : ℕ} (f : Fin s × Fin s → ZMod 2) : ℕ → ℕ → ZMod 2
  | x+1,y+1 => if hx : x < s then if hy : y < s then f (⟨x,hx⟩,⟨y,hy⟩) else 0 else 0
  | _,_ => 0

def verticalDifference {s : ℕ} (f : Fin s × Fin s → ZMod 2) (x y : ℕ) : ZMod 2 :=
  extendCells f (x+1) (y+1) - extendCells f x (y+1)

def horizontalDifference {s : ℕ} (f : Fin s × Fin s → ZMod 2) (x y : ℕ) : ZMod 2 :=
  extendCells f (x+1) y - extendCells f (x+1) (y+1)

theorem verticalDifference_gap {n x y : ℕ} (f : EdgeConstants (cells n))
    (gap : (grid n).vertical x y = false) :
    verticalDifference f.val x y = 0 := by
  by_cases hy : y < side n
  · by_cases hx : x ≤ side n
    swap
    · cases x with
      | zero => omega
      | succ i =>
        have hi : ¬ i < side n := by omega
        have hj : ¬ i+1 < side n := by omega
        simp [verticalDifference, extendCells, hi, hj]
    have notBoundary (h : x = 0 ∨ x = side n) : False := by
      have drawn := passes_keeps_vertical_boundary (side n) n
        (show (boundary (side n)).vertical x y = true by simp [boundary,h,hy])
      change (grid n).vertical x y = true at drawn
      simp [gap] at drawn
    have xpos : 0 < x := Nat.pos_of_ne_zero (fun h => notBoundary (Or.inl h))
    have xlt : x < side n := lt_of_le_of_ne hx (fun h => notBoundary (Or.inr h))
    obtain ⟨i,rfl⟩ : ∃ i, x = i+1 := ⟨x-1, by omega⟩
    have hi : i < side n := by omega
    let a : Fin (side n) × Fin (side n) := (⟨i,hi⟩,⟨y,hy⟩)
    let b : Fin (side n) × Fin (side n) := (⟨i+1,xlt⟩,⟨y,hy⟩)
    have different : a ≠ b := by
      intro eq
      have h := congrArg (fun p : Fin (side n) × Fin (side n) => p.1.val) eq
      simp [a,b] at h
    have adj : (cells n).Adj a b := (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨different, Or.inl (Or.inl ⟨rfl,rfl,gap⟩)⟩
    simpa [verticalDifference, extendCells, hi, xlt, hy, a, b] using
      sub_eq_zero.mpr (f.property a b adj).symm
  · cases x <;> simp [verticalDifference, extendCells, hy]

theorem horizontalDifference_gap {n x y : ℕ} (f : EdgeConstants (cells n))
    (gap : (grid n).horizontal x y = false) :
    horizontalDifference f.val x y = 0 := by
  by_cases hx : x < side n
  · by_cases hy : y ≤ side n
    swap
    · cases y with
      | zero => omega
      | succ i =>
        have hi : ¬ i < side n := by omega
        have hj : ¬ i+1 < side n := by omega
        simp [horizontalDifference, extendCells, hi, hj]
    have notBoundary (h : y = 0 ∨ y = side n) : False := by
      have drawn := passes_keeps_horizontal_boundary (side n) n
        (show (boundary (side n)).horizontal x y = true by simp [boundary,h,hx])
      change (grid n).horizontal x y = true at drawn
      simp [gap] at drawn
    have ypos : 0 < y := Nat.pos_of_ne_zero (fun h => notBoundary (Or.inl h))
    have ylt : y < side n := lt_of_le_of_ne hy (fun h => notBoundary (Or.inr h))
    obtain ⟨i,rfl⟩ : ∃ i, y = i+1 := ⟨y-1, by omega⟩
    have hi : i < side n := by omega
    let a : Fin (side n) × Fin (side n) := (⟨x,hx⟩,⟨i,hi⟩)
    let b : Fin (side n) × Fin (side n) := (⟨x,hx⟩,⟨i+1,ylt⟩)
    have different : a ≠ b := by
      intro eq
      have h := congrArg (fun p : Fin (side n) × Fin (side n) => p.2.val) eq
      simp [a,b] at h
    have adj : (cells n).Adj a b := (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨different, Or.inl (Or.inr ⟨rfl,rfl,gap⟩)⟩
    simpa [horizontalDifference, extendCells, hi, ylt, hx, a, b] using
      sub_eq_zero.mpr (f.property a b adj)
  · cases y <;> simp [horizontalDifference, extendCells, hx]

private def gradient {n : ℕ} (f : EdgeConstants (cells n)) :
    WallEdge (side n) (grid n) → ZMod 2
  | .inl e => verticalDifference f.val e.val.1.val e.val.2.val
  | .inr e => horizontalDifference f.val e.val.1.val e.val.2.val

private theorem gradient_vertical {n : ℕ} (f : EdgeConstants (cells n)) (x y : ℕ) :
    verticalLabel (gradient f) x y = extendCells f.val (x+1) y - extendCells f.val x y := by
  cases y with
  | zero => simp [verticalLabel_bottom, extendCells]
  | succ y =>
    change verticalLabel (gradient f) x (y+1) = verticalDifference f.val x y
    cases drawn : (grid n).vertical x y with
    | false => rw [verticalLabel_gap _ drawn, verticalDifference_gap f drawn]
    | true =>
      obtain ⟨hx,hy⟩ := (grid_wallsInSquare n).1 _ _ drawn
      let e : VerticalWall (side n) (grid n) := ⟨(⟨x,by omega⟩,⟨y,hy⟩),drawn⟩
      exact verticalLabel_at (gradient f) e

private theorem gradient_horizontal {n : ℕ} (f : EdgeConstants (cells n)) (x y : ℕ) :
    horizontalLabel (gradient f) x y = extendCells f.val x y - extendCells f.val x (y+1) := by
  cases x with
  | zero => simp [horizontalLabel_left, extendCells]
  | succ x =>
    change horizontalLabel (gradient f) (x+1) y = horizontalDifference f.val x y
    cases drawn : (grid n).horizontal x y with
    | false => rw [horizontalLabel_gap _ drawn, horizontalDifference_gap f drawn]
    | true =>
      obtain ⟨hx,hy⟩ := (grid_wallsInSquare n).2 _ _ drawn
      let e : HorizontalWall (side n) (grid n) := ⟨(⟨x,hx⟩,⟨y,by omega⟩),drawn⟩
      exact horizontalLabel_at (gradient f) e

/-- Differences of cell potentials satisfy the vertex equations. -/
def cellsKernel (n : ℕ) (f : EdgeConstants (cells n)) : GridKernel n := by
  refine ⟨gradient f, LinearMap.mem_ker.mpr ?_⟩
  funext p
  rw [incidence_at, gradient_vertical, gradient_vertical, gradient_horizontal, gradient_horizontal]
  change _ = (0 : ZMod 2)
  abel

theorem kernelCells_surjective (n : ℕ) : Function.Surjective (kernelCells n) := by
  intro f
  refine ⟨cellsKernel n f, ?_⟩
  have recover (x y : ℕ) :
      kernelPotential (cellsKernel n f) x y = extendCells f.val x y := by
    induction x with
    | zero => simp [kernelPotential_zero_left, extendCells]
    | succ x ih =>
      have step := kernelPotential_step_x (cellsKernel n f) x y
      change _ = verticalLabel (gradient f) x y at step
      rw [ih, gradient_vertical] at step
      exact sub_left_inj.mp step
  apply Subtype.ext
  funext p
  change kernelPotential (cellsKernel n f) (p.1.val+1) (p.2.val+1) = f.val p
  rw [recover]
  simp [extendCells, p.1.isLt, p.2.isLt]


theorem gridKernel_finrank (n : ℕ) :
    Module.finrank (ZMod 2) (GridKernel n) = a n := by
  classical
  have eq := Fintype.card_congr (Equiv.ofBijective (kernelCells n)
    ⟨kernelCells_injective n, kernelCells_surjective n⟩)
  have left : Fintype.card (GridKernel n) = 2 ^ Module.finrank (ZMod 2) (GridKernel n) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have right : Fintype.card (EdgeConstants (cells n)) = 2 ^ a n := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, cellConstants_finrank]
  rw [left, right] at eq
  exact (Nat.pow_right_injective (by decide : 1 < 2)) eq

private theorem card_grid_filter (m n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    Fintype.card {p : Fin m × Fin n // P (p.1.val,p.2.val)} =
      ((Finset.range m ×ˢ Finset.range n).filter P).card := by
  let e : {p : Fin m × Fin n // P (p.1.val,p.2.val)} ≃
      ↥((Finset.range m ×ˢ Finset.range n).filter P) := {
    toFun p := ⟨(p.val.1.val,p.val.2.val), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr p.val.1.isLt,
        Finset.mem_range.mpr p.val.2.isLt⟩, p.property⟩⟩
    invFun p :=
      let bounds := Finset.mem_product.mp (Finset.mem_filter.mp p.property).1
      ⟨(⟨p.val.1,Finset.mem_range.mp bounds.1⟩,⟨p.val.2,Finset.mem_range.mp bounds.2⟩),
        (Finset.mem_filter.mp p.property).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  simpa using Fintype.card_congr e

theorem gridEuler : OMA.R_oeis_a328078_R1_H3_R1.H1 := by
  intro n
  have size := grid_incidence_nullity n
  rw [gridKernel_finrank, Fintype.card_sum,
    card_grid_filter (side n + 1) (side n) (fun p => (grid n).vertical p.1 p.2 = true),
    card_grid_filter (side n) (side n + 1) (fun p => (grid n).horizontal p.1 p.2 = true)] at size
  have vertices :
      activeVertices (side n) (grid n) =
        ((Finset.range (side n + 1) ×ˢ Finset.range (side n + 1)).filter
          (fun p => (grid n).vertical p.1 p.2 = true ∨
            (0 < p.2 ∧ (grid n).vertical p.1 (p.2 - 1) = true) ∨
            (grid n).horizontal p.1 p.2 = true ∨
            (0 < p.1 ∧ (grid n).horizontal (p.1 - 1) p.2 = true))) := by
    ext ⟨x,y⟩
    rw [mem_activeVertices (grid_wallsInSquare n), Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_range]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    rcases h with v | ⟨hy,v⟩ | h | ⟨hx,h⟩
    · have b := (grid_wallsInSquare n).1 _ _ v
      omega
    · have b := (grid_wallsInSquare n).1 _ _ v
      omega
    · have b := (grid_wallsInSquare n).2 _ _ h
      omega
    · have b := (grid_wallsInSquare n).2 _ _ h
      omega
  rw [vertices] at size
  dsimp only
  omega


end A328078Euler

theorem OMA.solution : OMA.R_oeis_a328078_R1_H3_R1.H1 := A328078Euler.gridEuler
