import OMAReductions.R_erdos_1212_R1_H1_R1
import Mathlib

/-!
# Step erdos-1212.R1.H1.R1.H3: gluing corridor crossings

Fix `α` whose corridors have the crossings at all large dyadic scales. At scale `N`, squares
of side `~ N ρ_N` centred on the ray at heights `N, N + s, …, 2N` have left-right crossings,
and the bridge rectangles between consecutive squares have bottom-top crossings; a crossing
flux argument makes each bridge crossing meet both square crossings, which joins them into one
walk of good points. A bridge rectangle between the last square at scale `N` and the first
at scale `2N` joins consecutive scales. The resulting chain of walks goes to infinity, and the
component of its first point is infinite. Ported and restructured from Alex Chengyu Li,
Infinite paths in the composite-restricted visible lattice (2026),
doi:10.5281/zenodo.22448686, Lean code Apache-2.0.
-/

section Target
namespace E1212GlueK
structure LatticePoint where
  x : Nat
  y : Nat
deriving DecidableEq, Repr
def Composite (n : Nat) : Prop :=
  ∃ a b : Nat, 1 < a ∧ 1 < b ∧ n = a * b
def Visible (p : LatticePoint) : Prop :=
  Nat.gcd p.x p.y = 1
def SafePoint (p : LatticePoint) : Prop :=
  1 < p.x ∧ 1 < p.y ∧ Visible p ∧ (Composite p.x ∨ Composite p.y)
def Adjacent (p q : LatticePoint) : Prop :=
  (q.x = p.x + 1 ∧ q.y = p.y) ∨
  (p.x = q.x + 1 ∧ q.y = p.y) ∨
  (q.y = p.y + 1 ∧ q.x = p.x) ∨
  (p.y = q.y + 1 ∧ q.x = p.x)
def GoesToInfinity (P : Nat → LatticePoint) : Prop :=
  ∀ B : Nat, ∃ t : Nat, B ≤ (P t).x ∨ B ≤ (P t).y
def SafeInfinitePath (P : Nat → LatticePoint) : Prop :=
  (∀ t : Nat, SafePoint (P t)) ∧
  (∀ t : Nat, Adjacent (P t) (P (t + 1))) ∧
  GoesToInfinity P
def Erdos1212FullClose : Prop :=
  ∃ P : Nat → LatticePoint, SafeInfinitePath P
end E1212GlueK
end Target

section AlgebraicCorridorSupport
namespace E1212GlueK
noncomputable section
theorem safePoint_of_composite_coprime {v y : Nat}
    (hv : 1 < v) (hy : 1 < y) (hcomp : Composite v)
    (hcop : Nat.Coprime v y) :
    SafePoint {x := v, y := y} := by
  exact ⟨hv, hy, hcop, Or.inl hcomp⟩
theorem corridor_coprime_of_state_avoids
    {Q : Finset Nat} {v y : Nat}
    (havoid : ∀ q ∈ Q, ¬ q ∣ v)
    (hstate : ∀ p, p.Prime → p ∣ y → p ∈ Q) :
    Nat.Coprime v y := by
  rw [← not_not (a := v.Coprime y), Nat.Prime.not_coprime_iff_dvd]
  push Not
  intro p hp hpv hpy
  exact havoid p (hstate p hp hpy) hpv
theorem safePoint_on_composite_support_column
    {Q : Finset Nat} {v lower B y : Nat}
    (hv : 1 < v) (hcomp : Composite v)
    (havoid : ∀ q ∈ Q, ¬ q ∣ v)
    (hlower : 1 < lower)
    (hyband : lower ≤ y ∧ y < lower + B)
    (hstate : ∀ p, p.Prime → p ∣ y → p ∈ Q) :
    SafePoint {x := v, y := y} := by
  apply safePoint_of_composite_coprime hv (by omega) hcomp
  exact corridor_coprime_of_state_avoids havoid hstate
theorem safe_segment_on_composite_support_column
    {Q : Finset Nat} {v lower B length : Nat}
    (hv : 1 < v) (hcomp : Composite v)
    (havoid : ∀ q ∈ Q, ¬ q ∣ v)
    (hlower : 1 < lower)
    (hstate : ∀ y, lower ≤ y → y < lower + B →
      ∀ p, p.Prime → p ∣ y → p ∈ Q)
    (hsegment : length < B) :
    ∀ i, i ≤ length →
      SafePoint {x := v, y := lower + i} := by
  intro i hi
  have hiB : i < B := lt_of_le_of_lt hi hsegment
  apply safePoint_on_composite_support_column hv hcomp havoid hlower
  · have hiB : i < B := lt_of_le_of_lt hi hsegment
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hiB _⟩
  · exact hstate (lower + i) (Nat.le_add_right _ _) (Nat.add_lt_add_left hiB _)
end
end E1212GlueK
end AlgebraicCorridorSupport

section PathExtraction
namespace E1212GlueK
theorem LatticePoint.ext {p q : LatticePoint}
    (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p
  cases q
  simp_all
theorem LatticePoint.ext_iff {p q : LatticePoint} : p = q ↔ p.x = q.x ∧ p.y = q.y :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => LatticePoint.ext h.1 h.2⟩
theorem fullClose_of_finite_simple_prefix_system
    {Prefix : Nat -> Type*}
    [Finite (Prefix 0)] [forall n, Nonempty (Prefix n)]
    (project : {i j : Nat} -> i <= j -> Prefix j -> Prefix i)
    (project_refl : forall {i} (pfx : Prefix i),
      project (Nat.le_refl i) pfx = pfx)
    (project_trans : forall {i j k} (hij : i <= j) (hjk : j <= k)
      (pfx : Prefix k),
      project hij (project hjk pfx) = project (hij.trans hjk) pfx)
    (finite_fibres : forall i (pfx : Prefix i),
      Set.Finite {longer : Prefix (i + 1) |
        project (Nat.le_add_right i 1) longer = pfx})
    (point : forall n, Prefix n -> Nat -> LatticePoint)
    (point_project : forall {i j} (hij : i <= j) (pfx : Prefix j)
      (t : Nat), t <= i ->
      point i (project hij pfx) t = point j pfx t)
    (safe : forall n (pfx : Prefix n) (t : Nat), t <= n ->
      SafePoint (point n pfx t))
    (adjacent : forall n (pfx : Prefix n) (t : Nat), t < n ->
      Adjacent (point n pfx t) (point n pfx (t + 1)))
    (simple : forall n (pfx : Prefix n) (s t : Nat),
      s <= n -> t <= n -> s ≠ t ->
      point n pfx s ≠ point n pfx t) :
    Erdos1212FullClose := by
  let projection : {i j : Nat} -> i <= j -> Prefix j -> Prefix i :=
    fun hij pfx => project hij pfx
  have projection_refl : forall {i} (pfx : Prefix i),
      projection (by rfl) pfx = pfx := by
    intro i pfx
    simpa [projection] using project_refl pfx
  have projection_trans : forall {i j k} (hij : i <= j) (hjk : j <= k)
      (pfx : Prefix k),
      projection hij (projection hjk pfx) =
        projection (hij.trans hjk) pfx := by
    intro i j k hij hjk pfx
    simpa [projection] using project_trans hij hjk pfx
  have projection_finite : forall i (pfx : Prefix i),
      Set.Finite {longer : Prefix (i + 1) |
        projection (Nat.le_add_right i 1) longer = pfx} := by
    intro i pfx
    simpa [projection] using finite_fibres i pfx
  have hsections : exists chosen : (i : Nat) -> Prefix i,
      forall {i j} (hij : i <= j),
        projection hij (chosen j) = chosen i := by
    apply exists_seq_forall_proj_of_forall_finite projection
    · intro i pfx
      exact projection_refl pfx
    · intro i j k hij hjk pfx
      exact projection_trans hij hjk pfx
    · intro i pfx
      exact projection_finite i pfx
  obtain ⟨chosen, coherent⟩ := hsections
  let path : Nat -> LatticePoint := fun t => point t (chosen t) t
  have path_eq_later (i j : Nat) (hij : i <= j) :
      path i = point j (chosen j) i := by
    have hpoint := point_project hij (chosen j) i (Nat.le_refl i)
    have hcoherent : project hij (chosen j) = chosen i := by
      simpa [projection] using coherent hij
    rw [hcoherent] at hpoint
    simpa [path] using hpoint
  have path_safe : forall t, SafePoint (path t) := by
    intro t
    exact safe t (chosen t) t (Nat.le_refl t)
  have path_adjacent : forall t, Adjacent (path t) (path (t + 1)) := by
    intro t
    have hstep := adjacent (t + 1) (chosen (t + 1)) t (by omega)
    rw [path_eq_later t (t + 1) (by omega)]
    simpa [path] using hstep
  have path_injective : Function.Injective path := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hdistinct := simple j (chosen j) i j
        (Nat.le_of_lt hlt) (Nat.le_refl j) hne
      exact hdistinct <| by
        rw [← path_eq_later i j (Nat.le_of_lt hlt)]
        simpa [path] using hij
    · have hji : j ≠ i := fun h => hne h.symm
      have hdistinct := simple i (chosen i) j i
        (Nat.le_of_lt hgt) (Nat.le_refl i) hji
      exact hdistinct <| by
        rw [← path_eq_later j i (Nat.le_of_lt hgt)]
        simpa [path] using hij.symm
  have path_escape : GoesToInfinity path := by
    intro bound
    by_contra hbounded
    push Not at hbounded
    let intoBox : Fin (bound * bound + 1) -> Fin bound × Fin bound :=
      fun t =>
        (⟨(path t.val).x, (hbounded t.val).1⟩,
          ⟨(path t.val).y, (hbounded t.val).2⟩)
    have intoBox_injective : Function.Injective intoBox := by
      intro left right heq
      apply Fin.ext
      apply path_injective
      exact LatticePoint.ext
        (congr_arg (fun value => value.1.val) heq)
        (congr_arg (fun value => value.2.val) heq)
    have hcard := Fintype.card_le_of_injective intoBox intoBox_injective
    simp only [Fintype.card_fin, Fintype.card_prod] at hcard
    omega
  exact ⟨path, path_safe, path_adjacent, path_escape⟩
end E1212GlueK
end PathExtraction

section E1212Star
namespace E1212GlueK
def StarAdjacent (left right : LatticePoint) : Prop :=
  left ≠ right ∧
  left.x ≤ right.x + 1 ∧ right.x ≤ left.x + 1 ∧
  left.y ≤ right.y + 1 ∧ right.y ≤ left.y + 1
theorem starAdjacent_symm {left right : LatticePoint} :
    StarAdjacent left right → StarAdjacent right left := by
  rintro ⟨hne, hxl, hxr, hyl, hyr⟩
  exact ⟨hne.symm, hxr, hxl, hyr, hyl⟩
theorem starAdjacent_irrefl (point : LatticePoint) :
    ¬ StarAdjacent point point := by
  intro h
  exact h.1 rfl
abbrev starLatticeGraph : SimpleGraph LatticePoint where
  Adj := StarAdjacent
  symm := ⟨fun _ _ h ↦ starAdjacent_symm h⟩
  loopless := ⟨starAdjacent_irrefl⟩
@[simp] theorem starLatticeGraph_adj {p q : LatticePoint} :
    starLatticeGraph.Adj p q ↔ StarAdjacent p q :=
  Iff.rfl
theorem starAdjacent_x_le_succ {left right : LatticePoint}
    (hadjacent : StarAdjacent left right) :
    right.x ≤ left.x + 1 :=
  hadjacent.2.2.1
theorem starAdjacent_y_le_succ {left right : LatticePoint}
    (hadjacent : StarAdjacent left right) :
    right.y ≤ left.y + 1 :=
  hadjacent.2.2.2.2
theorem starWalk_hits_x_of_crosses_above
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {width : Nat}
    (hstart : start.x < width)
    (hfinish : width ≤ finish.x) :
    ∃ index ≤ walk.length, (walk.getVert index).x = width := by
  have hexists :
      ∃ index, index ≤ walk.length ∧ width ≤ (walk.getVert index).x :=
    ⟨walk.length, Nat.le_refl _, by simpa using hfinish⟩
  let first := Nat.find hexists
  have hfirst := Nat.find_spec hexists
  have hfirstPositive : 0 < first := by
    by_contra hnot
    have hzero : first = 0 := by omega
    have hle : width ≤ start.x := by
      simpa [first, hzero] using hfirst.2
    omega
  have hpreviousNot : ¬ width ≤ (walk.getVert (first - 1)).x := by
    intro hprevious
    exact (Nat.find_min hexists (by simpa [first] using hfirstPositive))
      ⟨by omega, hprevious⟩
  have hadjacent :
      StarAdjacent (walk.getVert (first - 1)) (walk.getVert first) := by
    have hindex : first - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : first - 1 + 1 = first := by omega
    rw [hsucc] at hstep
    exact hstep
  refine ⟨first, hfirst.1, ?_⟩
  have hcurrent : width ≤ (walk.getVert first).x := by
    simpa [first] using hfirst.2
  have hstep := starAdjacent_x_le_succ hadjacent
  omega
theorem starWalk_hits_x_of_crosses_below
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {width : Nat}
    (hstart : width < start.x)
    (hfinish : finish.x ≤ width) :
    ∃ index ≤ walk.length, (walk.getVert index).x = width := by
  have hexists :
      ∃ index, index ≤ walk.length ∧ (walk.getVert index).x ≤ width :=
    ⟨walk.length, Nat.le_refl _, by simpa using hfinish⟩
  let first := Nat.find hexists
  have hfirst := Nat.find_spec hexists
  have hfirstPositive : 0 < first := by
    by_contra hnot
    have hzero : first = 0 := by omega
    have hle : start.x ≤ width := by
      simpa [first, hzero] using hfirst.2
    omega
  have hpreviousNot : ¬ (walk.getVert (first - 1)).x ≤ width := by
    intro hprevious
    exact (Nat.find_min hexists (by simpa [first] using hfirstPositive))
      ⟨by omega, hprevious⟩
  have hadjacent :
      StarAdjacent (walk.getVert (first - 1)) (walk.getVert first) := by
    have hindex : first - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : first - 1 + 1 = first := by omega
    rw [hsucc] at hstep
    exact hstep
  refine ⟨first, hfirst.1, ?_⟩
  have hcurrent : (walk.getVert first).x ≤ width := by
    simpa [first] using hfirst.2
  have hstep := starAdjacent_x_le_succ (starAdjacent_symm hadjacent)
  omega
theorem starWalk_hits_y_of_crosses_above
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {height : Nat}
    (hstart : start.y < height)
    (hfinish : height ≤ finish.y) :
    ∃ index ≤ walk.length, (walk.getVert index).y = height := by
  have hexists :
      ∃ index, index ≤ walk.length ∧ height ≤ (walk.getVert index).y :=
    ⟨walk.length, Nat.le_refl _, by simpa using hfinish⟩
  let first := Nat.find hexists
  have hfirst := Nat.find_spec hexists
  have hfirstPositive : 0 < first := by
    by_contra hnot
    have hzero : first = 0 := by omega
    have hle : height ≤ start.y := by
      simpa [first, hzero] using hfirst.2
    omega
  have hpreviousNot : ¬ height ≤ (walk.getVert (first - 1)).y := by
    intro hprevious
    exact (Nat.find_min hexists (by simpa [first] using hfirstPositive))
      ⟨by omega, hprevious⟩
  have hadjacent :
      StarAdjacent (walk.getVert (first - 1)) (walk.getVert first) := by
    have hindex : first - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : first - 1 + 1 = first := by omega
    rw [hsucc] at hstep
    exact hstep
  refine ⟨first, hfirst.1, ?_⟩
  have hcurrent : height ≤ (walk.getVert first).y := by
    simpa [first] using hfirst.2
  have hstep := starAdjacent_y_le_succ hadjacent
  omega
theorem starWalk_hits_y_of_crosses_below
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {height : Nat}
    (hstart : height < start.y)
    (hfinish : finish.y ≤ height) :
    ∃ index ≤ walk.length, (walk.getVert index).y = height := by
  have hexists :
      ∃ index, index ≤ walk.length ∧ (walk.getVert index).y ≤ height :=
    ⟨walk.length, Nat.le_refl _, by simpa using hfinish⟩
  let first := Nat.find hexists
  have hfirst := Nat.find_spec hexists
  have hfirstPositive : 0 < first := by
    by_contra hnot
    have hzero : first = 0 := by omega
    have hle : start.y ≤ height := by
      simpa [first, hzero] using hfirst.2
    omega
  have hpreviousNot : ¬ (walk.getVert (first - 1)).y ≤ height := by
    intro hprevious
    exact (Nat.find_min hexists (by simpa [first] using hfirstPositive))
      ⟨by omega, hprevious⟩
  have hadjacent :
      StarAdjacent (walk.getVert (first - 1)) (walk.getVert first) := by
    have hindex : first - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : first - 1 + 1 = first := by omega
    rw [hsucc] at hstep
    exact hstep
  refine ⟨first, hfirst.1, ?_⟩
  have hcurrent : (walk.getVert first).y ≤ height := by
    simpa [first] using hfirst.2
  have hstep := starAdjacent_y_le_succ (starAdjacent_symm hadjacent)
  omega
end E1212GlueK
end E1212Star

section AlgebraicCorridorLocalizedCrossing
namespace E1212GlueK
noncomputable section
def CorridorBad (p : LatticePoint) : Prop := ¬ SafePoint p
def CorridorBandPoint (lower B : Nat) (p : LatticePoint) : Prop :=
  lower ≤ p.y ∧ p.y < lower + B
theorem corridor_bad_walk_hit_west_contradiction
    {lower B west : Nat}
    (safeWest : ∀ y, CorridorBandPoint lower B {x := west, y := y} →
      SafePoint {x := west, y := y})
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hstart : west < start.x) (hfinish : finish.x ≤ west)
    (hband : ∀ p, p ∈ walk.support → CorridorBandPoint lower B p)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) : False := by
  obtain ⟨index, hindex, hhit⟩ := starWalk_hits_x_of_crosses_below walk hstart hfinish
  have hmem := walk.getVert_mem_support index
  have hbandHit := hband _ hmem
  have hsafe := safeWest (walk.getVert index).y (by
    exact ⟨hhit ▸ hbandHit.1, hhit ▸ hbandHit.2⟩)
  have hbadHit := hbad _ hmem
  have heq : walk.getVert index = {x := west, y := (walk.getVert index).y} :=
    LatticePoint.ext hhit rfl
  rw [heq] at hbadHit
  exact hbadHit hsafe
theorem corridor_bad_walk_hit_east_contradiction
    {lower B east : Nat}
    (safeEast : ∀ y, CorridorBandPoint lower B {x := east, y := y} →
      SafePoint {x := east, y := y})
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hstart : start.x < east) (hfinish : east ≤ finish.x)
    (hband : ∀ p, p ∈ walk.support → CorridorBandPoint lower B p)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) : False := by
  obtain ⟨index, hindex, hhit⟩ := starWalk_hits_x_of_crosses_above walk hstart hfinish
  have hmem := walk.getVert_mem_support index
  have hbandHit := hband _ hmem
  have hsafe := safeEast (walk.getVert index).y (by
    exact ⟨hhit ▸ hbandHit.1, hhit ▸ hbandHit.2⟩)
  have hbadHit := hbad _ hmem
  have heq : walk.getVert index = {x := east, y := (walk.getVert index).y} :=
    LatticePoint.ext hhit rfl
  rw [heq] at hbadHit
  exact hbadHit hsafe
theorem corridor_bad_walk_horizontal_span
    {lower B west east : Nat}
    (safeWest : ∀ y, CorridorBandPoint lower B {x := west, y := y} →
      SafePoint {x := west, y := y})
    (safeEast : ∀ y, CorridorBandPoint lower B {x := east, y := y} →
      SafePoint {x := east, y := y})
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hstartWest : west < start.x) (hstartEast : start.x < east)
    (hwestEast : west < east)
    (hband : ∀ p, p ∈ walk.support → CorridorBandPoint lower B p)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) :
    ∀ i, i ≤ walk.length → west < (walk.getVert i).x ∧
      (walk.getVert i).x < east := by
  intro i hi
  have hmem := walk.getVert_mem_support i
  constructor
  · by_contra hnot
    have hle : (walk.getVert i).x ≤ west := by omega
    have hmem := walk.getVert_mem_support i
    exact corridor_bad_walk_hit_west_contradiction safeWest
      (walk.takeUntil (walk.getVert i) hmem) hstartWest hle
      (fun p hp => hband p ((walk.support_takeUntil_subset hmem) hp))
      (fun p hp => hbad p ((walk.support_takeUntil_subset hmem) hp))
  · by_contra hnot
    have hge : east ≤ (walk.getVert i).x := by omega
    have hmem := walk.getVert_mem_support i
    exact corridor_bad_walk_hit_east_contradiction safeEast
      (walk.takeUntil (walk.getVert i) hmem) hstartEast hge
      (fun p hp => hband p ((walk.support_takeUntil_subset hmem) hp))
      (fun p hp => hbad p ((walk.support_takeUntil_subset hmem) hp))
theorem corridor_bad_walk_offset_bound_general
    {lower bandWidth west east horizontalGap : Nat}
    (safeWest : ∀ y, CorridorBandPoint lower bandWidth {x := west, y := y} →
      SafePoint {x := west, y := y})
    (safeEast : ∀ y, CorridorBandPoint lower bandWidth {x := east, y := y} →
      SafePoint {x := east, y := y})
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hstartWest : west < start.x) (hstartEast : start.x < east)
    (hwestEast : west < east)
    (hband : ∀ p, p ∈ walk.support → CorridorBandPoint lower bandWidth p)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p)
    (hwestNear : start.x ≤ west + horizontalGap)
    (heastNear : east ≤ start.x + horizontalGap) :
    ∀ i, i ≤ walk.length →
      Nat.dist (walk.getVert i).x start.x ≤ 2 * horizontalGap := by
  intro i hi
  obtain ⟨hwest, heast⟩ := corridor_bad_walk_horizontal_span
    safeWest safeEast walk hstartWest hstartEast hwestEast hband hbad i hi
  rcases le_total (walk.getVert i).x start.x with hle | hge
  · rw [Nat.dist_eq_sub_of_le hle]
    have : (walk.getVert i).x ≥ west + 1 := by omega
    omega
  · rw [Nat.dist_eq_sub_of_le_right hge]
    have : (walk.getVert i).x ≤ east - 1 := by omega
    omega
theorem corridor_bad_walk_offset_bound
    {lower B west east : Nat}
    (safeWest : ∀ y, CorridorBandPoint lower B {x := west, y := y} →
      SafePoint {x := west, y := y})
    (safeEast : ∀ y, CorridorBandPoint lower B {x := east, y := y} →
      SafePoint {x := east, y := y})
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hstartWest : west < start.x) (hstartEast : start.x < east)
    (hwestEast : west < east)
    (hband : ∀ p, p ∈ walk.support → CorridorBandPoint lower B p)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p)
    (hwestNear : start.x ≤ west + B) (heastNear : east ≤ start.x + B) :
    ∀ i, i ≤ walk.length →
      Nat.dist (walk.getVert i).x start.x ≤ 2 * B := by
  intro i hi
  obtain ⟨hwest, heast⟩ := corridor_bad_walk_horizontal_span
    safeWest safeEast walk hstartWest hstartEast hwestEast hband hbad i hi
  rcases le_total (walk.getVert i).x start.x with hle | hge
  · rw [Nat.dist_eq_sub_of_le hle]
    have : (walk.getVert i).x ≥ west + 1 := by omega
    omega
  · rw [Nat.dist_eq_sub_of_le_right hge]
    have : (walk.getVert i).x ≤ east - 1 := by omega
    omega
theorem corridor_bad_walk_support_offset_bound
    {lower bandWidth west east horizontalGap : Nat}
    (safeWest : ∀ y, CorridorBandPoint lower bandWidth {x := west, y := y} →
      SafePoint {x := west, y := y})
    (safeEast : ∀ y, CorridorBandPoint lower bandWidth {x := east, y := y} →
      SafePoint {x := east, y := y})
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hstartWest : west < start.x) (hstartEast : start.x < east)
    (hwestEast : west < east)
    (hband : ∀ p, p ∈ walk.support → CorridorBandPoint lower bandWidth p)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p)
    (hwestNear : start.x ≤ west + horizontalGap)
    (heastNear : east ≤ start.x + horizontalGap) :
    ∀ p, p ∈ walk.support → Nat.dist p.x start.x ≤ 2 * horizontalGap := by
  intro p hp
  obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.mp hp
  have hklen : k ≤ walk.length := by
    have hklt : k < walk.support.length := hk
    simpa [SimpleGraph.Walk.length_support] using hklt
  have hget : walk.getVert k = p := by
    rw [walk.getVert_eq_support_getElem hklen]
    exact hkp
  rw [← hget]
  exact corridor_bad_walk_offset_bound_general safeWest safeEast walk hstartWest
    hstartEast hwestEast hband hbad hwestNear heastNear k hklen
theorem corridor_bad_walk_support_band_distance
    {lower B : Nat} {start finish p : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    (hband : ∀ q, q ∈ walk.support → CorridorBandPoint lower B q)
    (hp : p ∈ walk.support) :
    Nat.dist p.y start.y ≤ B := by
  have hpBand := hband p hp
  have hstartBand := hband start (by simp)
  rcases hpBand with ⟨hpLower, hpUpper⟩
  rcases hstartBand with ⟨hstartLower, hstartUpper⟩
  rcases le_total p.y start.y with hle | hge
  · rw [Nat.dist_eq_sub_of_le hle]
    omega
  · rw [Nat.dist_eq_sub_of_le_right hge]
    omega
theorem corridor_bad_walk_support_span
    {lower bandWidth west east horizontalGap : Nat}
    (safeWest : ∀ y,
      CorridorBandPoint lower bandWidth {x := west, y := y} →
        SafePoint {x := west, y := y})
    (safeEast : ∀ y,
      CorridorBandPoint lower bandWidth {x := east, y := y} →
        SafePoint {x := east, y := y})
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hstartWest : west < start.x) (hstartEast : start.x < east)
    (hwestEast : west < east)
    (hband : ∀ p, p ∈ walk.support → CorridorBandPoint lower bandWidth p)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p)
    (hwestNear : start.x ≤ west + horizontalGap)
    (heastNear : east ≤ start.x + horizontalGap)
    {p : LatticePoint} (hp : p ∈ walk.support) :
    Nat.dist p.x start.x ≤ 2 * horizontalGap ∧
      Nat.dist p.y start.y ≤ bandWidth := by
  constructor
  · exact corridor_bad_walk_support_offset_bound safeWest safeEast walk
      hstartWest hstartEast hwestEast hband hbad hwestNear heastNear p hp
  · exact corridor_bad_walk_support_band_distance walk hband hp
end
end E1212GlueK
end AlgebraicCorridorLocalizedCrossing

section FinitePrefixCertificate
namespace E1212GlueK
inductive GridDirection where
  | east
  | west
  | north
  | south
deriving DecidableEq
instance : Fintype GridDirection :=
  ⟨{.east, .west, .north, .south}, fun d => by cases d <;> simp⟩
def gridStep (p : LatticePoint) : GridDirection -> LatticePoint
  | .east => ⟨p.x + 1, p.y⟩
  | .west => ⟨p.x - 1, p.y⟩
  | .north => ⟨p.x, p.y + 1⟩
  | .south => ⟨p.x, p.y - 1⟩
theorem adjacent_gridStep (p : LatticePoint) (direction : GridDirection)
    (hp : SafePoint p) : Adjacent p (gridStep p direction) := by
  rcases hp with ⟨hx, hy, _⟩
  cases direction <;> simp [gridStep, Adjacent] <;> omega
def codedPoint (start : LatticePoint) {n : Nat}
    (code : Fin n -> GridDirection) : Nat -> LatticePoint
  | 0 => start
  | t + 1 =>
      if h : t < n then
        gridStep (codedPoint start code t) (code ⟨t, h⟩)
      else
        codedPoint start code t
theorem codedPoint_succ (start : LatticePoint) {n : Nat}
    (code : Fin n -> GridDirection) {t : Nat} (ht : t < n) :
    codedPoint start code (t + 1) =
      gridStep (codedPoint start code t) (code ⟨t, ht⟩) := by
  simp [codedPoint, ht]
def restrictCode {i j : Nat} (hij : i <= j)
    (code : Fin j -> GridDirection) : Fin i -> GridDirection :=
  fun t => code ⟨t.val, lt_of_lt_of_le t.isLt hij⟩
theorem codedPoint_restrict (start : LatticePoint) {i j : Nat}
    (hij : i <= j) (code : Fin j -> GridDirection) (t : Nat)
    (ht : t <= i) :
    codedPoint start (restrictCode hij code) t = codedPoint start code t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hti : t < i := by omega
      have htj : t < j := lt_of_lt_of_le hti hij
      rw [codedPoint_succ _ _ hti, codedPoint_succ _ _ htj, ih (by omega)]
      rfl
theorem codedPoint_x_le (start : LatticePoint) {n : Nat}
    (code : Fin n -> GridDirection) (t : Nat) :
    (codedPoint start code t).x <= start.x + t := by
  induction t with
  | zero => simp [codedPoint]
  | succ t ih =>
      by_cases ht : t < n
      · rw [codedPoint_succ start code ht]
        cases code ⟨t, ht⟩ <;> simp [gridStep] <;> omega
      · simp [codedPoint, ht]
        omega
theorem codedPoint_y_le (start : LatticePoint) {n : Nat}
    (code : Fin n -> GridDirection) (t : Nat) :
    (codedPoint start code t).y <= start.y + t := by
  induction t with
  | zero => simp [codedPoint]
  | succ t ih =>
      by_cases ht : t < n
      · rw [codedPoint_succ start code ht]
        cases code ⟨t, ht⟩ <;> simp [gridStep] <;> omega
      · simp [codedPoint, ht]
        omega
def SimpleSafeCode (start : LatticePoint) {n : Nat}
    (code : Fin n -> GridDirection) : Prop :=
  (forall t, t <= n -> SafePoint (codedPoint start code t)) /\
  (forall s t, s <= n -> t <= n -> s ≠ t ->
    codedPoint start code s ≠ codedPoint start code t)
theorem simpleSafeCode_restrict (start : LatticePoint) {i j : Nat}
    (hij : i <= j) (code : Fin j -> GridDirection)
    (hcode : SimpleSafeCode start code) :
    SimpleSafeCode start (restrictCode hij code) := by
  constructor
  · intro t ht
    rw [codedPoint_restrict start hij code t ht]
    exact hcode.1 t (le_trans ht hij)
  · intro s t hs ht hst heq
    apply hcode.2 s t (le_trans hs hij) (le_trans ht hij) hst
    rw [← codedPoint_restrict start hij code s hs,
      ← codedPoint_restrict start hij code t ht]
    exact heq
def SimpleSafePrefix (start : LatticePoint) (n : Nat) :=
  {code : Fin n -> GridDirection // SimpleSafeCode start code}
def simpleSafePrefixProject (start : LatticePoint) {i j : Nat}
    (hij : i <= j) (pfx : SimpleSafePrefix start j) :
    SimpleSafePrefix start i :=
  ⟨restrictCode hij pfx.val,
    simpleSafeCode_restrict start hij pfx.val pfx.property⟩
theorem simpleSafePrefixProject_refl (start : LatticePoint) {i : Nat}
    (pfx : SimpleSafePrefix start i) :
    simpleSafePrefixProject start (Nat.le_refl i) pfx = pfx := by
  apply Subtype.ext
  funext t
  rfl
theorem simpleSafePrefixProject_trans (start : LatticePoint)
    {i j k : Nat} (hij : i <= j) (hjk : j <= k)
    (pfx : SimpleSafePrefix start k) :
    simpleSafePrefixProject start hij
        (simpleSafePrefixProject start hjk pfx) =
      simpleSafePrefixProject start (hij.trans hjk) pfx := by
  apply Subtype.ext
  funext t
  rfl
theorem fullClose_of_arbitrarily_long_simple_safe_codes
    (start : LatticePoint)
    (arbitrarilyLong : forall n, exists code : Fin n -> GridDirection,
      SimpleSafeCode start code) :
    Erdos1212FullClose := by
  classical
  let Prefix : Nat -> Type := SimpleSafePrefix start
  letI prefixNonempty : forall n, Nonempty (Prefix n) := fun n =>
    ⟨⟨(arbitrarilyLong n).choose, (arbitrarilyLong n).choose_spec⟩⟩
  letI prefixFinite : forall n, Finite (Prefix n) := fun n =>
    Finite.of_injective Subtype.val Subtype.val_injective
  apply fullClose_of_finite_simple_prefix_system
    (Prefix := Prefix)
    (project := fun hij pfx => simpleSafePrefixProject start hij pfx)
    (point := fun _ pfx t => codedPoint start pfx.val t)
  · intro i pfx
    exact simpleSafePrefixProject_refl start pfx
  · intro i j k hij hjk pfx
    exact simpleSafePrefixProject_trans start hij hjk pfx
  · intro i pfx
    exact Set.toFinite _
  · intro i j hij pfx t ht
    exact codedPoint_restrict start hij pfx.val t ht
  · intro n pfx t ht
    exact pfx.property.1 t ht
  · intro n pfx t ht
    rw [codedPoint_succ start pfx.val ht]
    exact adjacent_gridStep (codedPoint start pfx.val t) (pfx.val ⟨t, ht⟩)
      (pfx.property.1 t (Nat.le_of_lt ht))
  · intro n pfx s t hs ht hst
    exact pfx.property.2 s t hs ht hst
theorem fullClose_of_arbitrarily_far_simple_safe_codes
    (start : LatticePoint)
    (arbitrarilyFar : forall bound, exists n,
      exists code : Fin n -> GridDirection,
        SimpleSafeCode start code /\
        (bound <= (codedPoint start code n).x \/
          bound <= (codedPoint start code n).y)) :
    Erdos1212FullClose := by
  apply fullClose_of_arbitrarily_long_simple_safe_codes start
  intro depth
  obtain ⟨n, code, hcode, hfar⟩ :=
    arbitrarilyFar (max start.x start.y + depth)
  have hdepth : depth <= n := by
    rcases hfar with hx | hy
    · have hupper := codedPoint_x_le start code n
      have hstart : start.x <= max start.x start.y := le_max_left _ _
      omega
    · have hupper := codedPoint_y_le start code n
      have hstart : start.y <= max start.x start.y := le_max_right _ _
      omega
  exact ⟨restrictCode hdepth code,
    simpleSafeCode_restrict start hdepth code hcode⟩
end E1212GlueK
end FinitePrefixCertificate

section FiniteReachability
namespace E1212GlueK
theorem adjacent_symm {p q : LatticePoint} : Adjacent p q -> Adjacent q p := by
  intro h
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl ⟨h.1, h.2.symm⟩)
  · exact Or.inl ⟨h.1, h.2.symm⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.symm⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.symm⟩))
theorem adjacent_irrefl (p : LatticePoint) : ¬ Adjacent p p := by
  intro h
  rcases h with h | h | h | h <;> omega
abbrev latticeGraph : SimpleGraph LatticePoint where
  Adj := Adjacent
  symm := ⟨fun _ _ h => adjacent_symm h⟩
  loopless := { irrefl := fun p => adjacent_irrefl p }
@[simp] theorem latticeGraph_adj {p q : LatticePoint} : latticeGraph.Adj p q ↔ Adjacent p q :=
  Iff.rfl
theorem exists_gridDirection_of_adjacent {p q : LatticePoint}
    (h : Adjacent p q) : exists direction, gridStep p direction = q := by
  rcases h with h | h | h | h
  · refine ⟨.east, ?_⟩
    exact LatticePoint.ext (by simpa [gridStep] using h.1.symm)
      (by simpa [gridStep] using h.2.symm)
  · refine ⟨.west, ?_⟩
    apply LatticePoint.ext
    · simp [gridStep]
      omega
    · simpa [gridStep] using h.2.symm
  · refine ⟨.north, ?_⟩
    exact LatticePoint.ext (by simpa [gridStep] using h.2.symm)
      (by simpa [gridStep] using h.1.symm)
  · refine ⟨.south, ?_⟩
    apply LatticePoint.ext
    · simpa [gridStep] using h.2.symm
    · simp [gridStep]
      omega
noncomputable def gridDirectionOfAdjacent {p q : LatticePoint}
    (h : Adjacent p q) : GridDirection :=
  (exists_gridDirection_of_adjacent h).choose
theorem gridDirectionOfAdjacent_spec {p q : LatticePoint}
    (h : Adjacent p q) :
    gridStep p (gridDirectionOfAdjacent h) = q :=
  (exists_gridDirection_of_adjacent h).choose_spec
noncomputable def walkCode {start finish : LatticePoint}
    (walk : latticeGraph.Walk start finish) :
    Fin walk.length -> GridDirection :=
  fun t => gridDirectionOfAdjacent (walk.adj_getVert_succ t.isLt)
theorem codedPoint_walkCode {start finish : LatticePoint}
    (walk : latticeGraph.Walk start finish) (t : Nat)
    (ht : t <= walk.length) :
    codedPoint start (walkCode walk) t = walk.getVert t := by
  induction t with
  | zero => simp [codedPoint]
  | succ t ih =>
      have hstep : t < walk.length := by omega
      rw [codedPoint_succ start (walkCode walk) hstep, ih (by omega)]
      exact gridDirectionOfAdjacent_spec (walk.adj_getVert_succ hstep)
def ArbitrarilyFarSafeReachable (start : LatticePoint) : Prop :=
  forall bound, exists finish : LatticePoint,
    (bound <= finish.x \/ bound <= finish.y) /\
    exists walk : latticeGraph.Walk start finish,
      forall p, p ∈ walk.support -> SafePoint p
theorem fullClose_of_arbitrarily_far_safe_reachable
    (start : LatticePoint) (hreached : ArbitrarilyFarSafeReachable start) :
    Erdos1212FullClose := by
  apply fullClose_of_arbitrarily_far_simple_safe_codes start
  intro bound
  obtain ⟨finish, hfar, walk, hwalkSafe⟩ := hreached bound
  let path : latticeGraph.Walk start finish := walk.toPath
  have pathIsPath : path.IsPath := by
    exact walk.toPath.property
  have pathSupport : path.support ⊆ walk.support := by
    exact walk.support_toPath_subset
  let code : Fin path.length -> GridDirection := walkCode path
  refine ⟨path.length, code, ?_, ?_⟩
  · constructor
    · intro t ht
      rw [show codedPoint start code t = path.getVert t by
        exact codedPoint_walkCode path t ht]
      exact hwalkSafe _ (pathSupport (path.getVert_mem_support t))
    · intro s t hs ht hst heq
      apply hst
      apply pathIsPath.getVert_injOn hs ht
      rw [← codedPoint_walkCode path s hs,
        ← codedPoint_walkCode path t ht]
      exact heq
  · simpa [code, path, codedPoint_walkCode path path.length (Nat.le_refl _)]
      using hfar
end E1212GlueK
end FiniteReachability

section AlgebraicCorridorRectangleReachability
namespace E1212GlueK
noncomputable section
structure CorridorRectangle where
  left : ℕ
  right : ℕ
  bottom : ℕ
  top : ℕ
  horizontal : left ≤ right
  vertical : bottom ≤ top
def CorridorRectangle.Contains (R : CorridorRectangle) (p : LatticePoint) : Prop :=
  R.left ≤ p.x ∧ p.x ≤ R.right ∧ R.bottom ≤ p.y ∧ p.y ≤ R.top
def CorridorRectangle.LeftReachable (R : CorridorRectangle) (p : LatticePoint) : Prop :=
  ∃ a : LatticePoint, a.x = R.left ∧
    ∃ w : latticeGraph.Walk a p,
      ∀ v ∈ w.support, R.Contains v ∧ SafePoint v
theorem CorridorRectangle.leftReachable_mem {R : CorridorRectangle} {p : LatticePoint}
    (hp : R.LeftReachable p) : R.Contains p ∧ SafePoint p := by
  obtain ⟨a, ha, w, hw⟩ := hp
  exact hw p (by simpa using w.getVert_mem_support w.length)
theorem CorridorRectangle.leftReachable_of_left {R : CorridorRectangle} {p : LatticePoint}
    (hp : R.Contains p) (hs : SafePoint p) (hl : p.x = R.left) :
    R.LeftReachable p := by
  refine ⟨p, hl, .nil, ?_⟩
  intro v hv
  have heq : v = p := by simpa using hv
  subst v
  exact ⟨hp, hs⟩
theorem CorridorRectangle.leftReachable_step {R : CorridorRectangle} {p q : LatticePoint}
    (hp : R.LeftReachable p) (hpq : Adjacent p q)
    (hq : R.Contains q) (hs : SafePoint q) : R.LeftReachable q := by
  obtain ⟨a, ha, w, hw⟩ := hp
  refine ⟨a, ha, w.concat hpq, ?_⟩
  intro v hv
  rw [SimpleGraph.Walk.support_concat, List.mem_append] at hv
  rcases hv with hv | hv
  · exact hw v hv
  · have heq : v = q := by simpa using hv
    subst v
    exact ⟨hq, hs⟩
theorem CorridorRectangle.frontier_bad {R : CorridorRectangle} {p q : LatticePoint}
    (hp : R.LeftReachable p) (hpq : Adjacent p q)
    (hq : R.Contains q) (hnot : ¬R.LeftReachable q) : CorridorBad q := by
  intro hs
  exact hnot (R.leftReachable_step hp hpq hq hs)
def CorridorRectangle.SafeHorizontalCrossing (R : CorridorRectangle) : Prop :=
  ∃ a b : LatticePoint, a.x = R.left ∧ b.x = R.right ∧
    ∃ w : latticeGraph.Walk a b,
      ∀ v ∈ w.support, R.Contains v ∧ SafePoint v
theorem CorridorRectangle.safeHorizontalCrossing_iff (R : CorridorRectangle) :
    R.SafeHorizontalCrossing ↔ ∃ b : LatticePoint,
      b.x = R.right ∧ R.LeftReachable b := by
  constructor
  · rintro ⟨a, b, ha, hb, w, hw⟩
    exact ⟨b, hb, a, ha, w, hw⟩
  · rintro ⟨b, hb, a, ha, w, hw⟩
    exact ⟨a, b, ha, hb, w, hw⟩
theorem CorridorRectangle.leftReachable_finite (R : CorridorRectangle) :
    {p : LatticePoint | R.LeftReachable p}.Finite := by
  have hfinite : {p : LatticePoint | R.Contains p}.Finite := by
    let f : LatticePoint → ℕ × ℕ := fun p => (p.x, p.y)
    have hinj : Function.Injective f := by
      intro p q h
      exact LatticePoint.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    apply Set.Finite.of_finite_image (f := f) ?_ hinj.injOn
    apply (Set.toFinite (Set.Icc R.left R.right ×ˢ Set.Icc R.bottom R.top)).subset
    rintro v ⟨p, hp, rfl⟩
    exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩
  exact hfinite.subset (fun p hp => (R.leftReachable_mem hp).1)
end
end E1212GlueK
end AlgebraicCorridorRectangleReachability

section TransposeDefs
namespace E1212GlueK
noncomputable section
theorem walk_mem_support_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {a b : V} (w : G.Walk a b) {p : W} (hp : p ∈ (w.map f).support) :
    ∃ q ∈ w.support, f q = p := by
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hp
  exact hp
def corridorTranspose (p : LatticePoint) : LatticePoint := ⟨p.y, p.x⟩
@[simp] theorem corridorTranspose_twice (p : LatticePoint) :
    corridorTranspose (corridorTranspose p) = p := by cases p; rfl
theorem corridorTranspose_safe (p : LatticePoint) :
    SafePoint (corridorTranspose p) ↔ SafePoint p := by
  simp only [SafePoint, Visible, corridorTranspose, Nat.gcd_comm]
  tauto
theorem corridorTranspose_adjacent (p q : LatticePoint) :
    Adjacent (corridorTranspose p) (corridorTranspose q) ↔ Adjacent p q := by
  simp only [Adjacent, corridorTranspose]
  tauto
theorem corridorTranspose_starAdjacent (p q : LatticePoint) :
    StarAdjacent (corridorTranspose p) (corridorTranspose q) ↔ StarAdjacent p q := by
  simp [StarAdjacent, corridorTranspose, LatticePoint.ext_iff]
  tauto
def CorridorRectangle.transpose (R : CorridorRectangle) : CorridorRectangle :=
  ⟨R.bottom, R.top, R.left, R.right, R.vertical, R.horizontal⟩
@[simp] theorem CorridorRectangle.transpose_contains (R : CorridorRectangle) (p : LatticePoint) :
    R.transpose.Contains (corridorTranspose p) ↔ R.Contains p := by
  simp only [CorridorRectangle.Contains, CorridorRectangle.transpose, corridorTranspose]
  tauto
def corridorTransposeGraphHom : latticeGraph →g latticeGraph where
  toFun := corridorTranspose
  map_rel' := fun {p q} h => (corridorTranspose_adjacent p q).mpr h
def corridorTransposeStarGraphHom : starLatticeGraph →g starLatticeGraph where
  toFun := corridorTranspose
  map_rel' := fun {p q} h => (corridorTranspose_starAdjacent p q).mpr h
@[simp] theorem corridorTransposeGraphHom_apply (p : LatticePoint) :
    corridorTransposeGraphHom p = corridorTranspose p := rfl
@[simp] theorem corridorTransposeStarGraphHom_apply (p : LatticePoint) :
    corridorTransposeStarGraphHom p = corridorTranspose p := rfl
def CorridorRectangle.SafeVerticalCrossing (R : CorridorRectangle) : Prop :=
  ∃ a b : LatticePoint, a.y = R.bottom ∧ b.y = R.top ∧
    ∃ w : latticeGraph.Walk a b,
      ∀ v ∈ w.support, R.Contains v ∧ SafePoint v
theorem CorridorRectangle.safeVertical_of_transpose_horizontal (R : CorridorRectangle)
    (h : R.transpose.SafeHorizontalCrossing) : R.SafeVerticalCrossing := by
  obtain ⟨a, b, ha, hb, w, hw⟩ := h
  refine ⟨corridorTranspose a, corridorTranspose b, ha, hb,
    w.map corridorTransposeGraphHom, ?_⟩
  intro v hv
  obtain ⟨p, hp, hpv⟩ := walk_mem_support_map corridorTransposeGraphHom w hv
  rw [corridorTransposeGraphHom_apply] at hpv
  subst hpv
  have hs := hw p hp
  constructor
  · have h := (R.transpose_contains (corridorTranspose p)).mp
      (by simpa using hs.1)
    exact h
  · exact (corridorTranspose_safe p).mpr hs.2
end
end E1212GlueK
end TransposeDefs

section AlgebraicCorridorScaleGluing
namespace E1212GlueK
noncomputable section
structure CorridorSafeWalk (start finish : LatticePoint) where
  walk : latticeGraph.Walk start finish
  safe : ∀ p, p ∈ walk.support → SafePoint p
def corridorChainWalk
    (endpoint : ℕ → LatticePoint)
    (segment : ∀ n, CorridorSafeWalk (endpoint n) (endpoint (n + 1))) :
    ∀ n, latticeGraph.Walk (endpoint 0) (endpoint n)
  | 0 => SimpleGraph.Walk.nil
  | n + 1 => (corridorChainWalk endpoint segment n).append (segment n).walk
theorem corridorChainWalk_safe
    (endpoint : ℕ → LatticePoint)
    (segment : ∀ n, CorridorSafeWalk (endpoint n) (endpoint (n + 1)))
    (hroot : SafePoint (endpoint 0)) :
    ∀ n p, p ∈ (corridorChainWalk endpoint segment n).support →
      SafePoint p := by
  intro n
  induction n with
  | zero =>
      intro p hp
      have hp0 : p = endpoint 0 := by
        simpa [corridorChainWalk] using hp
      rw [hp0]
      exact hroot
  | succ n ih =>
      intro p hp
      rw [show corridorChainWalk endpoint segment (n + 1) =
        (corridorChainWalk endpoint segment n).append (segment n).walk by
        rfl, SimpleGraph.Walk.mem_support_append_iff] at hp
      rcases hp with hp | hp
      · exact ih p hp
      · exact (segment n).safe p hp
theorem arbitrarily_far_safe_reachable_of_corridor_chain
    (root : LatticePoint)
    (endpoint : ℕ → LatticePoint)
    (hzero : endpoint 0 = root)
    (segment : ∀ n, CorridorSafeWalk (endpoint n) (endpoint (n + 1)))
    (hroot : SafePoint root)
    (hfar : ∀ bound : ℕ,
      ∃ n, bound ≤ (endpoint n).x ∨ bound ≤ (endpoint n).y) :
    Erdos1212FullClose := by
  subst root
  apply fullClose_of_arbitrarily_far_safe_reachable (endpoint 0)
  intro bound
  obtain ⟨n, hn⟩ := hfar bound
  exact ⟨endpoint n, hn, corridorChainWalk endpoint segment n,
    corridorChainWalk_safe endpoint segment hroot n⟩
end
end E1212GlueK
end AlgebraicCorridorScaleGluing

section AlgebraicCorridorMonomials
namespace E1212GlueK
noncomputable section
open scoped BigOperators
def corridorMonomialExponents (d : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (Finset.range (d + 1)).biUnion fun n => (Finset.univ : Finset (Fin 2)).finsuppAntidiag n
theorem mem_corridorMonomialExponents {d : ℕ} {e : Fin 2 →₀ ℕ} :
    e ∈ corridorMonomialExponents d ↔ e.sum (fun _ n => n) ≤ d := by
  simp only [corridorMonomialExponents, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_finsuppAntidiag', Finset.subset_univ, and_true]
  constructor
  · rintro ⟨n, hn, he⟩
    omega
  · intro he
    exact ⟨e.sum (fun _ n => n), by omega, rfl⟩
theorem corridorMonomialExponents_card (d : ℕ) :
    (corridorMonomialExponents d).card = (d + 2).choose 2 := by
  have hdisjoint : (Finset.range (d + 1) : Set ℕ).PairwiseDisjoint
      (fun n => (Finset.univ : Finset (Fin 2)).finsuppAntidiag n) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro e hea heb
    exact hab ((Finset.mem_finsuppAntidiag.mp hea).1.symm.trans
      (Finset.mem_finsuppAntidiag.mp heb).1)
  calc
    (corridorMonomialExponents d).card =
        ∑ n ∈ Finset.range (d + 1), ((Finset.univ : Finset (Fin 2)).finsuppAntidiag n).card :=
      Finset.card_biUnion hdisjoint
    _ = ∑ n ∈ Finset.range (d + 1), (2 : ℕ).multichoose n := by
      apply Finset.sum_congr rfl
      intro n _
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_finsuppAntidiag_nat_eq_multichoose (s := (Finset.univ : Finset (Fin 2))) n
    _ = (d + 2).choose 2 := Nat.sum_range_multichoose d 2
def corridorInterpolationRowCount (d : ℕ) : ℕ := (d + 2).choose 2 - 1
theorem corridorInterpolationRowCount_succ (d : ℕ) :
    corridorInterpolationRowCount d + 1 = (d + 2).choose 2 := by
  have hpositive : 0 < (d + 2).choose 2 := Nat.choose_pos (by omega)
  unfold corridorInterpolationRowCount
  omega
theorem corridor_eval_monomial_abs_le {d : ℕ} {R : ℝ}
    (x : Fin 2 → ℤ) (e : Fin 2 →₀ ℕ)
    (hR : 1 ≤ R) (hx : ∀ i, |(x i : ℝ)| ≤ R)
    (he : e.sum (fun _ n => n) ≤ d) :
    |(MvPolynomial.eval x (MvPolynomial.monomial e (1 : ℤ)) : ℝ)| ≤ R ^ d := by
  rw [MvPolynomial.eval_monomial, one_mul]
  simp only [Finsupp.prod, Int.cast_prod, Int.cast_pow, Finset.abs_prod, abs_pow]
  calc
    (∏ i ∈ e.support, |(x i : ℝ)| ^ e i) ≤ ∏ i ∈ e.support, R ^ e i := by
      apply Finset.prod_le_prod
      · intro i _
        exact pow_nonneg (abs_nonneg _) _
      · intro i _
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = R ^ e.sum (fun _ n => n) := by
      rw [Finset.prod_pow_eq_pow_sum]
      rfl
    _ ≤ R ^ d := pow_le_pow_right₀ hR he
end
end E1212GlueK
end AlgebraicCorridorMonomials

section AlgebraicCorridorSparsePolynomial
namespace E1212GlueK
noncomputable section
open scoped BigOperators
def corridorPolynomialHeight (H : MvPolynomial (Fin 2) ℤ) : ℕ :=
  H.support.sup fun e => (MvPolynomial.coeff e H).natAbs
theorem corridorPolynomialHeight_le_of_coeff_bound
    (H : MvPolynomial (Fin 2) ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hcoeff : ∀ e, |((MvPolynomial.coeff e H : ℤ) : ℝ)| ≤ B) :
    (corridorPolynomialHeight H : ℝ) ≤ B := by
  have hsup (s : Finset (Fin 2 →₀ ℕ)) :
      ((s.sup (fun e => (MvPolynomial.coeff e H).natAbs) : ℕ) : ℝ) ≤ B := by
    induction s using Finset.induction_on with
    | empty => simpa using hB
    | @insert a s ha ih =>
      rw [Finset.sup_insert, Nat.cast_max]
      apply max_le
      · simpa only [Nat.cast_natAbs, Int.cast_abs] using hcoeff a
      · exact ih
  exact hsup H.support
def corridorSparsePolynomial {ι : Type*} [Fintype ι]
    (monomial : ι → (Fin 2 →₀ ℕ)) (weight : ι → ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ i, MvPolynomial.monomial (monomial i) (weight i)
theorem corridorSparsePolynomial_coeff_at {ι : Type*} [Fintype ι]
    (monomial : ι → (Fin 2 →₀ ℕ)) (weight : ι → ℤ)
    (hinj : Function.Injective monomial) (i : ι) :
    MvPolynomial.coeff (monomial i) (corridorSparsePolynomial monomial weight) = weight i := by
  classical
  simp [corridorSparsePolynomial, MvPolynomial.coeff_sum, hinj.eq_iff]
theorem corridorSparsePolynomial_coeff_off {ι : Type*} [Fintype ι]
    (monomial : ι → (Fin 2 →₀ ℕ)) (weight : ι → ℤ) (e : Fin 2 →₀ ℕ)
    (hoff : e ∉ Set.range monomial) :
    MvPolynomial.coeff e (corridorSparsePolynomial monomial weight) = 0 := by
  classical
  simp only [corridorSparsePolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  apply Finset.sum_eq_zero
  intro i _
  exact if_neg (fun heq => hoff ⟨i, heq⟩)
theorem corridorSparsePolynomial_ne_zero {ι : Type*} [Fintype ι]
    (monomial : ι → (Fin 2 →₀ ℕ)) (weight : ι → ℤ)
    (hinj : Function.Injective monomial) (hweight : weight ≠ 0) :
    corridorSparsePolynomial monomial weight ≠ 0 := by
  intro hzero
  apply hweight
  funext i
  have hi := (corridorSparsePolynomial_coeff_at monomial weight hinj i).symm
  rw [hzero, MvPolynomial.coeff_zero] at hi
  exact hi
theorem corridorSparsePolynomial_totalDegree_le {ι : Type*} [Fintype ι]
    (monomial : ι → (Fin 2 →₀ ℕ)) (weight : ι → ℤ) {d : ℕ}
    (hdegree : ∀ i, (monomial i).sum (fun _ n => n) ≤ d) :
    (corridorSparsePolynomial monomial weight).totalDegree ≤ d := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  exact (MvPolynomial.totalDegree_monomial_le (monomial i) (weight i)).trans (hdegree i)
theorem corridorSparsePolynomial_coeff_bound {ι : Type*} [Fintype ι]
    (monomial : ι → (Fin 2 →₀ ℕ)) (weight : ι → ℤ)
    (hinj : Function.Injective monomial) {B : ℝ} (hB : 0 ≤ B)
    (hweight : ∀ i, |(weight i : ℝ)| ≤ B) (e : Fin 2 →₀ ℕ) :
    |((MvPolynomial.coeff e (corridorSparsePolynomial monomial weight) : ℤ) : ℝ)| ≤ B := by
  by_cases he : e ∈ Set.range monomial
  · obtain ⟨i, rfl⟩ := he
    rw [corridorSparsePolynomial_coeff_at monomial weight hinj]
    exact hweight i
  · rw [corridorSparsePolynomial_coeff_off monomial weight e he]
    simpa using hB
theorem corridorSparsePolynomial_eval {ι : Type*} [Fintype ι]
    (monomial : ι → (Fin 2 →₀ ℕ)) (weight : ι → ℤ) (x : Fin 2 → ℤ) :
    MvPolynomial.eval x (corridorSparsePolynomial monomial weight) =
      ∑ i, weight i * MvPolynomial.eval x (MvPolynomial.monomial (monomial i) 1) := by
  simp only [corridorSparsePolynomial, map_sum, MvPolynomial.eval_monomial, one_mul]
end
end E1212GlueK
end AlgebraicCorridorSparsePolynomial

section AlgebraicCorridorScales
namespace E1212GlueK.CorridorScale
noncomputable section
open Filter
def ell (N : ℝ) : ℝ := Real.log N
def L (N : ℝ) : ℝ := Real.log (ell N)
def u (N : ℝ) : ℝ := 1000 * L N
def z (N : ℝ) : ℝ := N ^ (1 / u N)
def degree (N : ℝ) : ℕ := Nat.ceil (4 * u N)
def rows (N : ℝ) : ℕ := corridorInterpolationRowCount (degree N)
def band (N : ℝ) : ℕ := Nat.ceil (10000 * ell N ^ 2)
def supportGap (N : ℝ) : ℕ := Nat.ceil (Real.exp (L N ^ 2))
def radius (N : ℝ) : ℕ := 2 * supportGap N + band N
def height (N : ℝ) : ℕ := Nat.ceil (Real.exp (L N ^ 6))
def rho (N : ℝ) : ℝ := Real.exp (-ell N / (20000 * L N))
def coefficientBound (N : ℝ) : ℝ :=
  ((rows N).factorial : ℝ) * (radius N : ℝ) ^ (degree N * rows N)
def valueBound (N : ℝ) : ℝ :=
  ((rows N : ℝ) + 1) * coefficientBound N * (4 * N) ^ degree N
theorem ell_tendsto : Tendsto ell atTop atTop := Real.tendsto_log_atTop
theorem L_tendsto : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp ell_tendsto
theorem eventually_large_domain : ∀ᶠ N : ℝ in atTop, 1 < N ∧ 1 ≤ ell N ∧ 1 ≤ L N := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), ell_tendsto.eventually_ge_atTop 1,
    L_tendsto.eventually_ge_atTop 1] with N hN hell hL
  exact ⟨hN, hell, hL⟩
theorem exp_ell {N : ℝ} (hN : 0 < N) : Real.exp (ell N) = N := Real.exp_log hN
theorem exp_L {N : ℝ} (hell : 0 < ell N) : Real.exp (L N) = ell N := Real.exp_log hell
theorem z_pos {N : ℝ} (hN : 0 < N) (_hu : 0 < u N) : 0 < z N := Real.rpow_pos_of_pos hN _
theorem log_z {N : ℝ} (hN : 0 < N) (_hu : 0 < u N) : Real.log (z N) = ell N / u N := by
  rw [z, Real.log_rpow hN]
  simp only [ell, div_eq_mul_inv, one_mul, mul_comm]
theorem degree_lower (N : ℝ) : 4 * u N ≤ (degree N : ℝ) := Nat.le_ceil _
theorem degree_upper {N : ℝ} (hu : 0 ≤ u N) : (degree N : ℝ) ≤ 4 * u N + 1 :=
  (Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hu)).le
theorem degree_bounds {N : ℝ} (hL : 1 ≤ L N) :
    1 ≤ degree N ∧ (degree N : ℝ) ≤ 5000 * L N := by
  have hu : 0 < u N := by unfold u; linarith
  have hpos : 1 ≤ degree N := Nat.one_le_ceil_iff.mpr (mul_pos (by norm_num) hu)
  have hupper := degree_upper hu.le
  unfold u at hupper
  exact ⟨hpos, by linarith⟩
theorem rows_identity (N : ℝ) :
    2 * (rows N : ℝ) = (degree N : ℝ) ^ 2 + 3 * (degree N : ℝ) := by
  have hc := congrArg (fun n : ℕ => (n : ℝ)) (corridorInterpolationRowCount_succ (degree N))
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_choose_two, Nat.cast_ofNat] at hc
  unfold rows
  nlinarith
theorem rows_bounds {N : ℝ} (hL : 1 ≤ L N) :
    1 ≤ rows N ∧ (rows N : ℝ) ≤ 20000000 * L N ^ 2 := by
  obtain ⟨hd, hdUpper⟩ := degree_bounds hL
  have hdReal : (1 : ℝ) ≤ degree N := by exact_mod_cast hd
  have hidentity := rows_identity N
  have hdsq := pow_le_pow_left₀ (Nat.cast_nonneg (degree N)) hdUpper 2
  have hLsq : L N ≤ L N ^ 2 := by nlinarith
  have hrReal : (1 : ℝ) ≤ rows N := by nlinarith [sq_nonneg ((degree N : ℝ) - 1)]
  refine ⟨by exact_mod_cast hrReal, ?_⟩
  nlinarith
theorem rows_div_u_ge_twice_degree {N : ℝ} (hu : 0 < u N) :
    2 * (degree N : ℝ) ≤ (rows N : ℝ) / u N := by
  apply (le_div_iff₀ hu).mpr
  have hid := rows_identity N
  have hlow := degree_lower N
  have hd0 : (0 : ℝ) ≤ degree N := Nat.cast_nonneg _
  have hprod := mul_nonneg hd0 (sub_nonneg.mpr hlow)
  nlinarith
theorem eventually_C_mul_L_pow_lt_ell (C : ℝ) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, C * L N ^ k < ell N := by
  have ht := (Real.tendsto_exp_div_pow_atTop k).comp L_tendsto
  filter_upwards [ht.eventually_gt_atTop C, eventually_large_domain] with N h hdom
  change C < Real.exp (L N) / L N ^ k at h
  rw [exp_L (zero_lt_one.trans_le hdom.2.1)] at h
  exact (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le hdom.2.2) k)).mp h
theorem eventually_C_mul_ell_pow_lt_N (C : ℝ) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, C * ell N ^ k < N := by
  have ht := (Real.tendsto_exp_div_pow_atTop k).comp ell_tendsto
  filter_upwards [ht.eventually_gt_atTop C, eventually_large_domain] with N h hdom
  change C < Real.exp (ell N) / ell N ^ k at h
  rw [exp_ell (zero_lt_one.trans hdom.1)] at h
  exact (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le hdom.2.1) k)).mp h
end
end E1212GlueK.CorridorScale
end AlgebraicCorridorScales

section AlgebraicCorridorTarget
namespace E1212GlueK
open Filter MeasureTheory
def algebraicCorridorSlopeInterval : Set ℝ :=
  Set.Ioo (4 / 3 : ℝ) (5 / 3 : ℝ)
def AlgebraicCorridorRayAt (α : ℝ) : Prop :=
  ∃ P : ℕ → LatticePoint,
    Function.Injective P ∧
    (∀ n, SafePoint (P n)) ∧
    (∀ n, Adjacent (P n) (P (n + 1))) ∧
    Tendsto (fun n => (P n).x / ((P n).y : ℝ)) atTop (nhds α)
def AlgebraicCorridorPaperStatement : Prop :=
  ∀ᵐ α : ℝ ∂(volume.restrict algebraicCorridorSlopeInterval),
    AlgebraicCorridorRayAt α
theorem algebraicCorridorSlopeInterval_volume_pos :
    0 < volume algebraicCorridorSlopeInterval := by
  norm_num [algebraicCorridorSlopeInterval, Real.volume_Ioo]
end E1212GlueK
end AlgebraicCorridorTarget

section DirectionDefs
namespace E1212GlueK.CorridorScale
noncomputable section
def dyadicScale (j : ℕ) : ℝ := (2 : ℝ) ^ j
def directionCorridor (N α : ℝ) (p : LatticePoint) : Prop :=
  N / 2 ≤ (p.x : ℝ) ∧ (p.x : ℝ) ≤ 4 * N ∧
  N / 2 ≤ (p.y : ℝ) ∧ (p.y : ℝ) ≤ 4 * N ∧
  |(p.x : ℝ) / (p.y : ℝ) - α| ≤ rho N
def DirectionAvoidance (N α : ℝ) : Prop :=
  ∀ p : LatticePoint, directionCorridor N α p →
    ∀ F : MvPolynomial (Fin 2) ℤ, F ≠ 0 →
      F.totalDegree ≤ degree N → corridorPolynomialHeight F ≤ height N →
      MvPolynomial.eval ![(p.x : ℤ), (p.y : ℤ)] F ≠ 0
end
end E1212GlueK.CorridorScale
end DirectionDefs

section AlgebraicCorridorBridgeWalk
namespace E1212GlueK
noncomputable section
theorem walk_between_support_vertices
    {G : SimpleGraph LatticePoint} {a b p q : LatticePoint}
    (w : G.Walk a b) (hp : p ∈ w.support) (hq : q ∈ w.support) :
    ∃ v : G.Walk p q, v.support ⊆ w.support := by
  classical
  let u := w.takeUntil p hp
  let v := w.takeUntil q hq
  refine ⟨u.reverse.append v, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · have hzu : z ∈ u.support := by simpa using hz
    exact (w.isSubwalk_takeUntil hp).support_subset hzu
  · exact (w.isSubwalk_takeUntil hq).support_subset hz
theorem corridor_three_walk_bridge
    {a b c d e f p q : LatticePoint}
    (left : latticeGraph.Walk a b) (bridge : latticeGraph.Walk c d)
    (right : latticeGraph.Walk e f)
    (hpLeft : p ∈ left.support) (hpBridge : p ∈ bridge.support)
    (hqBridge : q ∈ bridge.support) (hqRight : q ∈ right.support) :
    ∃ joined : latticeGraph.Walk a f,
      ∀ z ∈ joined.support,
        z ∈ left.support ∨ z ∈ bridge.support ∨ z ∈ right.support := by
  classical
  obtain ⟨middle, hmiddle⟩ := walk_between_support_vertices bridge hpBridge hqBridge
  obtain ⟨last, hlast⟩ := walk_between_support_vertices right hqRight right.end_mem_support
  let first := left.takeUntil p hpLeft
  refine ⟨(first.append middle).append last, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · rw [SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · exact Or.inl ((left.isSubwalk_takeUntil hpLeft).support_subset hz)
    · exact Or.inr (Or.inl (hmiddle hz))
  · exact Or.inr (Or.inr (hlast hz))
theorem corridor_safe_three_walk_bridge
    {a b c d e f p q : LatticePoint}
    (left : CorridorSafeWalk a b) (bridge : CorridorSafeWalk c d)
    (right : CorridorSafeWalk e f)
    (hpLeft : p ∈ left.walk.support) (hpBridge : p ∈ bridge.walk.support)
    (hqBridge : q ∈ bridge.walk.support) (hqRight : q ∈ right.walk.support) :
    ∃ joined : CorridorSafeWalk a f,
      ∀ z ∈ joined.walk.support,
        z ∈ left.walk.support ∨ z ∈ bridge.walk.support ∨ z ∈ right.walk.support := by
  obtain ⟨w, hw⟩ := corridor_three_walk_bridge left.walk bridge.walk right.walk
    hpLeft hpBridge hqBridge hqRight
  have hsafe : ∀ z ∈ w.support, SafePoint z := by
    intro z hz
    rcases hw z hz with hz | hz | hz
    · exact left.safe z hz
    · exact bridge.safe z hz
    · exact right.safe z hz
  exact ⟨⟨w, hsafe⟩, hw⟩
theorem corridor_three_walk_bridge_preserves
    {a b c d e f p q : LatticePoint} (P : LatticePoint → Prop)
    (left : CorridorSafeWalk a b) (bridge : CorridorSafeWalk c d)
    (right : CorridorSafeWalk e f)
    (hpLeft : p ∈ left.walk.support) (hpBridge : p ∈ bridge.walk.support)
    (hqBridge : q ∈ bridge.walk.support) (hqRight : q ∈ right.walk.support)
    (hleft : ∀ z ∈ left.walk.support, P z)
    (hbridge : ∀ z ∈ bridge.walk.support, P z)
    (hright : ∀ z ∈ right.walk.support, P z) :
    ∃ joined : CorridorSafeWalk a f, ∀ z ∈ joined.walk.support, P z := by
  obtain ⟨joined, hj⟩ := corridor_safe_three_walk_bridge left bridge right
    hpLeft hpBridge hqBridge hqRight
  refine ⟨joined, ?_⟩
  intro z hz
  rcases hj z hz with hz | hz | hz
  · exact hleft z hz
  · exact hbridge z hz
  · exact hright z hz
end
end E1212GlueK
end AlgebraicCorridorBridgeWalk

section AlgebraicCorridorCrossingFlux
namespace E1212GlueK
def corridorEdgeFlux (p a b : LatticePoint) : ℤ :=
  ((if p.y < a.y then 1 else 0) - (if p.y < b.y then 1 else 0)) *
    (if p.x < a.x then 1 else 0)
def corridorVertexFlux (p q a : LatticePoint) : ℤ :=
  ((if p.y < a.y then 1 else 0) - (if q.y < a.y then 1 else 0)) *
    (if p.x < a.x then 1 else 0)
theorem corridorEdgeFlux_move
    {p q a b : LatticePoint} (hpq : Adjacent p q) (hab : Adjacent a b)
    (hpa : p ≠ a) (hpb : p ≠ b) (hqa : q ≠ a) (hqb : q ≠ b) :
    corridorEdgeFlux p a b - corridorEdgeFlux q a b =
      corridorVertexFlux p q a - corridorVertexFlux p q b := by
  have hpa' : p.x ≠ a.x ∨ p.y ≠ a.y := by
    by_contra h
    push Not at h
    exact hpa (LatticePoint.ext h.1 h.2)
  have hpb' : p.x ≠ b.x ∨ p.y ≠ b.y := by
    by_contra h
    push Not at h
    exact hpb (LatticePoint.ext h.1 h.2)
  have hqa' : q.x ≠ a.x ∨ q.y ≠ a.y := by
    by_contra h
    push Not at h
    exact hqa (LatticePoint.ext h.1 h.2)
  have hqb' : q.x ≠ b.x ∨ q.y ≠ b.y := by
    by_contra h
    push Not at h
    exact hqb (LatticePoint.ext h.1 h.2)
  rcases hpq with hpq | hpq | hpq | hpq <;>
    rcases hab with hab | hab | hab | hab <;>
    unfold corridorEdgeFlux corridorVertexFlux <;>
    simp only [hpq.1, hpq.2, hab.1, hab.2, sub_self, zero_mul, sub_zero] <;>
    split_ifs <;> omega
def corridorWalkFlux (p : LatticePoint) {a b : LatticePoint} :
    latticeGraph.Walk a b → ℤ
  | .nil => 0
  | @SimpleGraph.Walk.cons _ _ a c b h w =>
      corridorEdgeFlux p a c + corridorWalkFlux p w
theorem corridorWalkFlux_move {p q a b : LatticePoint}
    (hpq : Adjacent p q) (w : latticeGraph.Walk a b)
    (hp : p ∉ w.support) (hq : q ∉ w.support) :
    corridorWalkFlux p w - corridorWalkFlux q w =
      corridorVertexFlux p q a - corridorVertexFlux p q b := by
  induction w with
  | nil => simp [corridorWalkFlux]
  | @cons a c b h w ih =>
    have hpa : p ≠ a := by intro heq; subst p; exact hp (by simp)
    have hqa : q ≠ a := by intro heq; subst q; exact hq (by simp)
    have hpw : p ∉ w.support := fun hh => hp (by simp [hh])
    have hqw : q ∉ w.support := fun hh => hq (by simp [hh])
    have hpc : p ≠ c := by
      intro heq
      subst p
      exact hpw w.start_mem_support
    have hqc : q ≠ c := by
      intro heq
      subst q
      exact hqw w.start_mem_support
    have hedge := corridorEdgeFlux_move hpq h hpa hpc hqa hqc
    have htail := ih hpw hqw
    simp only [corridorWalkFlux]
    omega
end E1212GlueK
end AlgebraicCorridorCrossingFlux

section AlgebraicCorridorPathSeparation
namespace E1212GlueK
def corridorSeparationIndex {a b : LatticePoint} (w : latticeGraph.Walk a b)
    (p : LatticePoint) : ℤ := corridorWalkFlux p w + (if p.y < b.y then 1 else 0)
theorem corridorSeparationIndex_step {a b p q : LatticePoint}
    (w : latticeGraph.Walk a b) (hadj : Adjacent p q)
    (hp : p ∉ w.support) (hq : q ∉ w.support)
    (hleft : a.x ≤ p.x) (hright : p.x < b.x) :
    corridorSeparationIndex w p = corridorSeparationIndex w q := by
  have h := corridorWalkFlux_move hadj w hp hq
  have hl : ¬p.x < a.x := by omega
  simp only [corridorVertexFlux, if_neg hl, if_pos hright, mul_zero, mul_one] at h
  unfold corridorSeparationIndex
  omega
theorem corridorSeparationIndex_along_walk {a b c d : LatticePoint}
    (w : latticeGraph.Walk a b) (v : latticeGraph.Walk c d)
    (hdisjoint : ∀ p ∈ v.support, p ∉ w.support)
    (hx : ∀ p ∈ v.support, a.x ≤ p.x ∧ p.x < b.x) :
    corridorSeparationIndex w c = corridorSeparationIndex w d := by
  induction v with
  | nil => rfl
  | @cons c e d h v ih =>
    have hstart := hx c (by simp)
    have hstep := corridorSeparationIndex_step w h
      (hdisjoint c (by simp))
      (hdisjoint e (by simp [v.start_mem_support])) hstart.1 hstart.2
    exact hstep.trans (ih (fun p hp => hdisjoint p (by simp [hp]))
      (fun p hp => hx p (by simp [hp])))
theorem corridorWalkFlux_zero_below {a b : LatticePoint} (w : latticeGraph.Walk a b)
    (p : LatticePoint) (hy : ∀ v ∈ w.support, p.y < v.y) : corridorWalkFlux p w = 0 := by
  induction w with
  | nil => rfl
  | @cons a c b h w ih =>
    have ha := hy a (by simp)
    have hc := hy c (by simp [w.start_mem_support])
    simp only [corridorWalkFlux, corridorEdgeFlux, if_pos ha, if_pos hc,
      sub_self, zero_mul, zero_add]
    exact ih (fun v hv => hy v (by simp [hv]))
theorem corridorWalkFlux_zero_above {a b : LatticePoint} (w : latticeGraph.Walk a b)
    (p : LatticePoint) (hy : ∀ v ∈ w.support, v.y ≤ p.y) : corridorWalkFlux p w = 0 := by
  induction w with
  | nil => rfl
  | @cons a c b h w ih =>
    have ha : ¬p.y < a.y := not_lt.mpr (hy a (by simp))
    have hc : ¬p.y < c.y := not_lt.mpr (hy c (by simp [w.start_mem_support]))
    simp only [corridorWalkFlux, corridorEdgeFlux, if_neg ha, if_neg hc,
      sub_self, zero_mul, zero_add]
    exact ih (fun v hv => hy v (by simp [hv]))
theorem corridor_extended_paths_intersect {a b c d : LatticePoint}
    (w : latticeGraph.Walk a b) (v : latticeGraph.Walk c d)
    (hx : ∀ p ∈ v.support, a.x ≤ p.x ∧ p.x < b.x)
    (hbottom : ∀ p ∈ w.support, c.y < p.y)
    (htop : ∀ p ∈ w.support, p.y ≤ d.y) :
    ∃ p, p ∈ w.support ∧ p ∈ v.support := by
  by_contra hnot
  have hdisjoint : ∀ p ∈ v.support, p ∉ w.support := by
    intro p hp hw
    exact hnot ⟨p, hw, hp⟩
  have h := corridorSeparationIndex_along_walk w v hdisjoint hx
  have hc := hbottom b w.end_mem_support
  have hd : ¬d.y < b.y := not_lt.mpr (htop b w.end_mem_support)
  rw [corridorSeparationIndex, corridorSeparationIndex,
    corridorWalkFlux_zero_below w c hbottom,
    corridorWalkFlux_zero_above w d htop, if_pos hc, if_neg hd] at h
  norm_num at h
theorem CorridorRectangle.horizontal_vertical_walks_intersect
    (R : CorridorRectangle) (hb : 0 < R.bottom)
    {a b c d : LatticePoint} (w : latticeGraph.Walk a b) (v : latticeGraph.Walk c d)
    (ha : a.x = R.left) (hbe : b.x = R.right)
    (hc : c.y = R.bottom) (hd : d.y = R.top)
    (hw : ∀ p ∈ w.support, R.Contains p)
    (hv : ∀ p ∈ v.support, R.Contains p) :
    ∃ p, p ∈ w.support ∧ p ∈ v.support := by
  let b' : LatticePoint := ⟨b.x + 1, b.y⟩
  let c' : LatticePoint := ⟨c.x, c.y - 1⟩
  have hbb : Adjacent b b' := Or.inl ⟨rfl, rfl⟩
  have hcc : Adjacent c' c := by
    apply Or.inr ∘ Or.inr ∘ Or.inl
    exact ⟨by dsimp [c']; omega, rfl⟩
  let w' := w.concat hbb
  let v' := SimpleGraph.Walk.cons hcc v
  have hwMem : ∀ p ∈ w'.support, p ∈ w.support ∨ p = b' := by
    intro p hp
    simpa [w', SimpleGraph.Walk.support_concat] using hp
  have hvMem : ∀ p ∈ v'.support, p = c' ∨ p ∈ v.support := by
    intro p hp
    simpa [v'] using hp
  have hcx := hv c v.start_mem_support
  have hby := hw b w.end_mem_support
  have hx : ∀ p ∈ v'.support, a.x ≤ p.x ∧ p.x < b'.x := by
    intro p hp
    rcases hvMem p hp with rfl | hp
    · dsimp [c', b']
      rw [ha, hbe]
      exact ⟨hcx.1, by have h := hcx.2.1; omega⟩
    · have h := hv p hp
      dsimp [b']
      rw [ha, hbe]
      exact ⟨h.1, by have hh := h.2.1; omega⟩
  have hlo : ∀ p ∈ w'.support, c'.y < p.y := by
    intro p hp
    rcases hwMem p hp with hp | rfl
    · have h := (hw p hp).2.2.1
      dsimp [c']
      omega
    · dsimp [c', b']
      have h := hby.2.2.1
      omega
  have hhi : ∀ p ∈ w'.support, p.y ≤ d.y := by
    intro p hp
    rw [hd]
    rcases hwMem p hp with hp | rfl
    · exact (hw p hp).2.2.2
    · exact hby.2.2.2
  obtain ⟨p, hpw, hpv⟩ := corridor_extended_paths_intersect w' v' hx hlo hhi
  have hpne : p ≠ c' := by
    intro h
    have hh := hlo p hpw
    rw [h] at hh
    omega
  have hpvOrig : p ∈ v.support := (hvMem p hpv).resolve_left hpne
  have hpneB : p ≠ b' := by
    intro h
    have hh := (hv p hpvOrig).2.1
    rw [h] at hh
    dsimp [b'] at hh
    omega
  exact ⟨p, (hwMem p hpw).resolve_right hpneB, hpvOrig⟩
end E1212GlueK
end AlgebraicCorridorPathSeparation

section AlgebraicCorridorAngularScales
namespace E1212GlueK.CorridorScale
noncomputable section
open Filter
theorem decay_exponent_tendsto :
    Tendsto (fun N : ℝ => ell N / (20000 * L N)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  filter_upwards [eventually_large_domain,
    eventually_C_mul_L_pow_lt_ell (C * 20000) 1] with N hdom hbound
  have hL : 0 < L N := zero_lt_one.trans_le hdom.2.2
  apply (le_div_iff₀ (mul_pos (by norm_num) hL)).mpr
  simpa only [pow_one, mul_assoc] using hbound.le
theorem rho_tendsto_zero : Tendsto rho atTop (nhds 0) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp decay_exponent_tendsto)
  change Tendsto (fun N : ℝ => Real.exp (-ell N / (20000 * L N))) atTop (nhds 0)
  simpa only [Function.comp_def, neg_div] using h
theorem eventually_root_error_le_rho_sq :
    ∀ᶠ N : ℝ in atTop, N ^ ((-1 : ℝ) / (2 * (degree N : ℝ))) ≤ rho N ^ 2 := by
  filter_upwards [eventually_large_domain] with N hdom
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hL : 0 < L N := zero_lt_one.trans_le hdom.2.2
  have hd : 0 < (degree N : ℝ) := by
    exact_mod_cast (show 0 < degree N from (degree_bounds hdom.2.2).1)
  have hden : 2 * (degree N : ℝ) ≤ 10000 * L N := by
    linarith [(degree_bounds hdom.2.2).2]
  have hcompare : ell N / (10000 * L N) ≤ ell N / (2 * (degree N : ℝ)) :=
    div_le_div_of_nonneg_left (zero_le_one.trans hdom.2.1)
      (mul_pos (by norm_num) hd) hden
  rw [Real.rpow_def_of_pos hN, rho, pow_two, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change ell N * ((-1 : ℝ) / (2 * (degree N : ℝ))) ≤
    -ell N / (20000 * L N) + -ell N / (20000 * L N)
  have e1 : ell N * ((-1 : ℝ) / (2 * (degree N : ℝ))) = -(ell N / (2 * (degree N : ℝ))) := by
    ring
  have e2 : -ell N / (20000 * L N) + -ell N / (20000 * L N) = -(ell N / (10000 * L N)) := by
    ring
  rw [e1, e2]
  exact neg_le_neg hcompare
end
end E1212GlueK.CorridorScale
end AlgebraicCorridorAngularScales

section AlgebraicCorridorSquareScale
namespace E1212GlueK.CorridorScale
noncomputable section
open Filter
def squareHalfSide (N : ℝ) : ℕ := ⌊N * rho N / 100⌋₊
def squareStep (N : ℝ) : ℕ := squareHalfSide N / 10
theorem eventually_corridor_width_ge_exp :
    ∀ᶠ N : ℝ in atTop, Real.exp (19 * ell N / 20) ≤ N * rho N := by
  filter_upwards [eventually_large_domain] with N hdom
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hL : 0 < L N := zero_lt_one.trans_le hdom.2.2
  have hell : 0 ≤ ell N := zero_le_one.trans hdom.2.1
  have hsmall : ell N / (20000 * L N) ≤ ell N / 20 := by
    apply div_le_div_of_nonneg_left hell (by norm_num)
    linarith [hdom.2.2]
  change Real.exp (19 * ell N / 20) ≤ N * Real.exp (-ell N / (20000 * L N))
  conv_rhs => lhs; rw [← exp_ell hN]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [neg_div]
  linarith
theorem eventually_C_mul_nineTenths_lt_width (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, C * N ^ (9 / 10 : ℝ) < N * rho N := by
  have ht : Tendsto (fun N : ℝ => Real.exp (ell N / 20)) atTop atTop := by
    apply Real.tendsto_exp_atTop.comp
    simpa [div_eq_mul_inv, mul_comm] using
      ell_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 20)
  filter_upwards [eventually_large_domain, eventually_corridor_width_ge_exp,
    ht.eventually_gt_atTop C] with N hdom hwidth hC
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hpow : 0 < N ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hN _
  calc
    C * N ^ (9 / 10 : ℝ) < Real.exp (ell N / 20) * N ^ (9 / 10 : ℝ) :=
      mul_lt_mul_of_pos_right hC hpow
    _ = Real.exp (19 * ell N / 20) := by
      rw [Real.rpow_def_of_pos hN, ← Real.exp_add]
      congr 1
      unfold ell
      ring
    _ ≤ N * rho N := hwidth
theorem eventually_C_mul_nineTenths_lt_squareHalfSide (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, C * N ^ (9 / 10 : ℝ) < (squareHalfSide N : ℝ) := by
  filter_upwards [eventually_large_domain,
    eventually_C_mul_nineTenths_lt_width (100 * (C + 1))]
    with N hdom hw
  have hpow : (1 : ℝ) ≤ N ^ (9 / 10 : ℝ) :=
    Real.one_le_rpow hdom.1.le (by norm_num)
  have hfloor := Nat.lt_floor_add_one (N * rho N / 100)
  change N * rho N / 100 < (squareHalfSide N : ℝ) + 1 at hfloor
  nlinarith
theorem squareHalfSide_div_nineTenths_tendsto :
    Tendsto (fun N : ℝ => (squareHalfSide N : ℝ) / N ^ (9 / 10 : ℝ))
      atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  filter_upwards [eventually_large_domain,
    eventually_C_mul_nineTenths_lt_squareHalfSide C] with N hdom h
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hdom.1) _)).mpr
  exact h.le
theorem eventually_squareHalfSide_bounds :
    ∀ᶠ N : ℝ in atTop,
      10 ≤ squareHalfSide N ∧ (squareHalfSide N : ℝ) ≤ N / 100 ∧
      0 < squareStep N := by
  have hrho := rho_tendsto_zero.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [eventually_large_domain, hrho,
    eventually_C_mul_nineTenths_lt_squareHalfSide 10] with N hdom hrho hlarge
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hpow : (1 : ℝ) ≤ N ^ (9 / 10 : ℝ) :=
    Real.one_le_rpow hdom.1.le (by norm_num)
  have hten : 10 ≤ squareHalfSide N := by
    have hreal : (10 : ℝ) ≤ squareHalfSide N := by nlinarith
    exact_mod_cast hreal
  have hrpos : 0 < rho N := Real.exp_pos _
  have hfloor : (squareHalfSide N : ℝ) ≤ N * rho N / 100 :=
    Nat.floor_le (by positivity)
  refine ⟨hten, ?_, Nat.div_pos hten (by norm_num)⟩
  have hmul := mul_le_mul_of_nonneg_left hrho.le hN.le
  nlinarith
theorem dyadic_squareHalfSide_div_nineTenths_tendsto :
    Tendsto (fun j : ℕ => (squareHalfSide (dyadicScale j) : ℝ) /
      (dyadicScale j) ^ (9 / 10 : ℝ)) atTop atTop :=
  squareHalfSide_div_nineTenths_tendsto.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
end
end E1212GlueK.CorridorScale
end AlgebraicCorridorSquareScale

section AlgebraicCorridorSquareGeometry
namespace E1212GlueK.CorridorScale
noncomputable section
def squareCenter (α : ℝ) (t : ℕ) : ℕ := ⌊α * t⌋₊
def corridorSquare (N α : ℝ) (t : ℕ) : CorridorRectangle where
  left := squareCenter α t - squareHalfSide N
  right := squareCenter α t + squareHalfSide N
  bottom := t - squareHalfSide N
  top := t + squareHalfSide N
  horizontal := by omega
  vertical := by omega
theorem square_center_error {α : ℝ} (hα : 0 ≤ α) (t : ℕ) :
    |(squareCenter α t : ℝ) - α * t| ≤ 1 := by
  have hfloor := Nat.floor_le (show 0 ≤ α * t by positivity)
  have hlt := Nat.lt_floor_add_one (α * t)
  change (squareCenter α t : ℝ) ≤ α * t at hfloor
  change α * t < (squareCenter α t : ℝ) + 1 at hlt
  rw [abs_le]
  constructor <;> linarith
theorem corridorSquare_coordinate_errors {N α : ℝ} {t : ℕ} {p : LatticePoint}
    (hp : (corridorSquare N α t).Contains p) :
    |(p.x : ℝ) - (squareCenter α t : ℝ)| ≤ squareHalfSide N ∧
      |(p.y : ℝ) - (t : ℝ)| ≤ squareHalfSide N := by
  have hxn : squareCenter α t ≤ p.x + squareHalfSide N := by
    have h := hp.1
    change squareCenter α t - squareHalfSide N ≤ p.x at h
    omega
  have hyn : t ≤ p.y + squareHalfSide N := by
    have h := hp.2.2.1
    change t - squareHalfSide N ≤ p.y at h
    omega
  have hxUpper : p.x ≤ squareCenter α t + squareHalfSide N := hp.2.1
  have hyUpper : p.y ≤ t + squareHalfSide N := hp.2.2.2
  have hxr : (squareCenter α t : ℝ) ≤ (p.x : ℝ) + squareHalfSide N := by exact_mod_cast hxn
  have hyr : (t : ℝ) ≤ (p.y : ℝ) + squareHalfSide N := by exact_mod_cast hyn
  have hxu : (p.x : ℝ) ≤ (squareCenter α t : ℝ) + squareHalfSide N := by exact_mod_cast hxUpper
  have hyu : (p.y : ℝ) ≤ (t : ℝ) + squareHalfSide N := by exact_mod_cast hyUpper
  constructor <;> rw [abs_le] <;> constructor <;> linarith
theorem corridorSquare_linear_error {N α : ℝ} (hα : 0 ≤ α) {t : ℕ} {p : LatticePoint}
    (hp : (corridorSquare N α t).Contains p) :
    |(p.x : ℝ) - α * p.y| ≤ 1 + (1 + α) * (squareHalfSide N : ℝ) := by
  obtain ⟨hx, hy⟩ := corridorSquare_coordinate_errors hp
  have hc := square_center_error hα t
  have htri := abs_add_le ((p.x : ℝ) - squareCenter α t)
    ((squareCenter α t : ℝ) - α * t)
  have htri' := abs_add_le
    (((p.x : ℝ) - squareCenter α t) + ((squareCenter α t : ℝ) - α * t))
    (α * ((t : ℝ) - p.y))
  have hscaled : |α * ((t : ℝ) - p.y)| ≤ α * (squareHalfSide N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hα, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hy hα
  have heq : ((p.x : ℝ) - squareCenter α t) +
      ((squareCenter α t : ℝ) - α * t) + α * ((t : ℝ) - p.y) =
      (p.x : ℝ) - α * p.y := by ring
  rw [heq] at htri'
  nlinarith
theorem eventually_corridorSquare_contained :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      ∀ t : ℕ, N ≤ (t : ℝ) → (t : ℝ) ≤ 2 * N →
      ∀ p : LatticePoint, (corridorSquare N α t).Contains p →
        directionCorridor N α p ∧
        |(p.x : ℝ) / (p.y : ℝ) - α| ≤ rho N / 10 := by
  filter_upwards [eventually_large_domain, eventually_squareHalfSide_bounds]
    with N hdom hside
  intro α hα t ht htu p hp
  have hαlow : (4 / 3 : ℝ) < α := hα.1
  have hαup : α < (5 / 3 : ℝ) := hα.2
  have hαpos : 0 ≤ α := by linarith
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hr : 0 < rho N := Real.exp_pos _
  have hh10 : (10 : ℝ) ≤ squareHalfSide N := by exact_mod_cast hside.1
  have hhN := hside.2.1
  have hhwidth : (squareHalfSide N : ℝ) ≤ N * rho N / 100 :=
    Nat.floor_le (by positivity)
  obtain ⟨hx, hy⟩ := corridorSquare_coordinate_errors hp
  have hc := square_center_error hαpos t
  rw [abs_le] at hx hy hc
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hcenterLow := mul_le_mul_of_nonneg_right hαlow.le ht0
  have hcenterUp := mul_le_mul_of_nonneg_right hαup.le ht0
  have hpxLow : N / 2 ≤ (p.x : ℝ) := by linarith
  have hpxUp : (p.x : ℝ) ≤ 4 * N := by linarith
  have hpyLow : N / 2 ≤ (p.y : ℝ) := by linarith
  have hpyUp : (p.y : ℝ) ≤ 4 * N := by linarith
  have hyPos : (0 : ℝ) < p.y := by linarith
  have hlinear := corridorSquare_linear_error hαpos hp
  have hlin3 : |(p.x : ℝ) - α * p.y| ≤ 3 * (squareHalfSide N : ℝ) := by
    nlinarith
  have hratio : |(p.x : ℝ) / (p.y : ℝ) - α| ≤ rho N / 10 := by
    rw [show (p.x : ℝ) / (p.y : ℝ) - α =
      ((p.x : ℝ) - α * p.y) / p.y by field_simp,
      abs_div, abs_of_pos hyPos]
    apply (div_le_iff₀ hyPos).mpr
    have hyscale : N / 2 ≤ (p.y : ℝ) := hpyLow
    have hprod := mul_le_mul_of_nonneg_left hyscale hr.le
    nlinarith
  exact ⟨⟨hpxLow, hpxUp, hpyLow, hpyUp, hratio.trans (by linarith)⟩, hratio⟩
end
end E1212GlueK.CorridorScale
end AlgebraicCorridorSquareGeometry

section AlgebraicCorridorSquareOverlap
namespace E1212GlueK.CorridorScale
noncomputable section
theorem squareCenter_mono {α : ℝ} (hα : 0 ≤ α) {t u : ℕ} (htu : t ≤ u) :
    squareCenter α t ≤ squareCenter α u := by
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast htu) hα
theorem adjacent_squareCenter_displacement {N α : ℝ}
    (hα : α ∈ algebraicCorridorSlopeInterval) {t u : ℕ}
    (htu : t ≤ u) (hstep : u - t ≤ squareStep N) (hh : 12 ≤ squareHalfSide N) :
    ((squareCenter α u - squareCenter α t : ℕ) : ℝ) ≤
      (squareHalfSide N : ℝ) / 4 := by
  have hα0 : 0 ≤ α := by have h := hα.1; change 4 / 3 < α at h; linarith
  have hαup : α ≤ 5 / 3 := hα.2.le
  have hmono := squareCenter_mono hα0 htu
  have hfloorU : (squareCenter α u : ℝ) ≤ α * u :=
    Nat.floor_le (by positivity)
  have hfloorT : α * t < (squareCenter α t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsteps : 10 * squareStep N ≤ squareHalfSide N := by
    exact Nat.mul_div_le _ _
  have hdiff : (u : ℝ) - t ≤ (squareHalfSide N : ℝ) / 10 := by
    have hn : 10 * (u - t) ≤ squareHalfSide N :=
      (Nat.mul_le_mul_left 10 hstep).trans hsteps
    have hr : 10 * ((u : ℝ) - t) ≤ (squareHalfSide N : ℝ) := by
      exact_mod_cast hn
    linarith
  have htR : (t : ℝ) ≤ u := by exact_mod_cast htu
  have hhR : (12 : ℝ) ≤ squareHalfSide N := by exact_mod_cast hh
  have hmul := mul_le_mul_of_nonneg_right hαup (sub_nonneg.mpr htR)
  rw [Nat.cast_sub hmono]
  nlinarith
theorem adjacent_square_horizontal_overlap {N α : ℝ}
    (hα : α ∈ algebraicCorridorSlopeInterval) {t u : ℕ}
    (htu : t ≤ u) (hstep : u - t ≤ squareStep N) (hh : 12 ≤ squareHalfSide N)
    (htCenter : squareHalfSide N ≤ squareCenter α t) :
    (corridorSquare N α u).left ≤ (corridorSquare N α t).right ∧
      7 * (squareHalfSide N : ℝ) / 4 ≤
        ((corridorSquare N α t).right : ℝ) - (corridorSquare N α u).left := by
  have hα0 : 0 ≤ α := by have h := hα.1; change 4 / 3 < α at h; linarith
  have hmono := squareCenter_mono hα0 htu
  have huCenter : squareHalfSide N ≤ squareCenter α u := htCenter.trans hmono
  have hdelta := adjacent_squareCenter_displacement hα htu hstep hh
  rw [Nat.cast_sub hmono] at hdelta
  have hgap : 7 * (squareHalfSide N : ℝ) / 4 ≤
      ((corridorSquare N α t).right : ℝ) - (corridorSquare N α u).left := by
    change 7 * (squareHalfSide N : ℝ) / 4 ≤
      ((squareCenter α t + squareHalfSide N : ℕ) : ℝ) -
        ((squareCenter α u - squareHalfSide N : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_sub huCenter]
    linarith
  refine ⟨?_, hgap⟩
  have hhNonneg : (0 : ℝ) ≤ squareHalfSide N := by positivity
  have hr : ((corridorSquare N α u).left : ℝ) ≤ (corridorSquare N α t).right := by
    linarith
  exact_mod_cast hr
def adjacentSquareBridge (N α : ℝ) (t u : ℕ)
    (htu : t ≤ u)
    (hoverlap : (corridorSquare N α u).left ≤ (corridorSquare N α t).right) :
    CorridorRectangle where
  left := (corridorSquare N α u).left
  right := (corridorSquare N α t).right
  bottom := (corridorSquare N α t).bottom
  top := (corridorSquare N α u).top
  horizontal := hoverlap
  vertical := by dsimp [corridorSquare]; omega
theorem adjacentSquareBridge_vertical_span {N α : ℝ} {t u : ℕ}
    (htu : t ≤ u)
    (hoverlap : (corridorSquare N α u).left ≤ (corridorSquare N α t).right)
    (hstep : u - t ≤ squareStep N) (ht : squareHalfSide N ≤ t) :
    ((adjacentSquareBridge N α t u htu hoverlap).top : ℝ) -
        (adjacentSquareBridge N α t u htu hoverlap).bottom ≤
      21 * (squareHalfSide N : ℝ) / 10 := by
  have hsteps : 10 * squareStep N ≤ squareHalfSide N := Nat.mul_div_le _ _
  have hn : 10 * (u - t) ≤ squareHalfSide N :=
    (Nat.mul_le_mul_left 10 hstep).trans hsteps
  have hr : 10 * ((u : ℝ) - t) ≤ (squareHalfSide N : ℝ) := by exact_mod_cast hn
  change ((u + squareHalfSide N : ℕ) : ℝ) -
    ((t - squareHalfSide N : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add, Nat.cast_sub ht]
  linarith
end
end E1212GlueK.CorridorScale
end AlgebraicCorridorSquareOverlap

section AlgebraicCorridorBridgeGeometry
namespace E1212GlueK.CorridorScale
noncomputable section
theorem adjacentSquareBridge_errors {N α : ℝ} (hα : 0 ≤ α) {t u : ℕ}
    (htu : t ≤ u)
    (hoverlap : (corridorSquare N α u).left ≤ (corridorSquare N α t).right)
    (hstep : u - t ≤ squareStep N) {p : LatticePoint}
    (hp : (adjacentSquareBridge N α t u htu hoverlap).Contains p) :
    |(p.x : ℝ) - (squareCenter α t : ℝ)| ≤ 5 * (squareHalfSide N : ℝ) / 4 ∧
      |(p.y : ℝ) - (t : ℝ)| ≤ 5 * (squareHalfSide N : ℝ) / 4 := by
  have hm := squareCenter_mono hα htu
  have hxl : squareCenter α u - squareHalfSide N ≤ p.x := hp.1
  have hxu : p.x ≤ squareCenter α t + squareHalfSide N := hp.2.1
  have hyl : t - squareHalfSide N ≤ p.y := hp.2.2.1
  have hyu : p.y ≤ u + squareHalfSide N := hp.2.2.2
  have hsteps : 10 * (u - t) ≤ squareHalfSide N :=
    (Nat.mul_le_mul_left 10 hstep).trans (Nat.mul_div_le _ _)
  have hxn : squareCenter α t ≤ p.x + squareHalfSide N := by omega
  have hyn : t ≤ p.y + squareHalfSide N := by omega
  have hxr : (squareCenter α t : ℝ) ≤ (p.x : ℝ) + squareHalfSide N := by exact_mod_cast hxn
  have hyr : (t : ℝ) ≤ (p.y : ℝ) + squareHalfSide N := by exact_mod_cast hyn
  have hxur : (p.x : ℝ) ≤ (squareCenter α t : ℝ) + squareHalfSide N := by exact_mod_cast hxu
  have hyur : (p.y : ℝ) ≤ (u : ℝ) + squareHalfSide N := by exact_mod_cast hyu
  have hsr : 10 * ((u : ℝ) - t) ≤ (squareHalfSide N : ℝ) := by exact_mod_cast hsteps
  have hh : (0 : ℝ) ≤ squareHalfSide N := by positivity
  constructor <;> rw [abs_le] <;> constructor <;> linarith
theorem eventually_expanded_square_errors_contained :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      ∀ t : ℕ, N ≤ (t : ℝ) → (t : ℝ) ≤ 2 * N →
      ∀ p : LatticePoint,
        |(p.x : ℝ) - (squareCenter α t : ℝ)| ≤ 5 * (squareHalfSide N : ℝ) / 4 →
        |(p.y : ℝ) - (t : ℝ)| ≤ 5 * (squareHalfSide N : ℝ) / 4 →
        directionCorridor N α p := by
  filter_upwards [eventually_large_domain, eventually_squareHalfSide_bounds]
    with N hdom hside
  intro α hα t ht htu p hx hy
  have hαlow : (4 / 3 : ℝ) < α := hα.1
  have hαup : α < (5 / 3 : ℝ) := hα.2
  have hαpos : 0 ≤ α := by linarith
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hr : 0 < rho N := Real.exp_pos _
  have hh10 : (10 : ℝ) ≤ squareHalfSide N := by exact_mod_cast hside.1
  have hhN := hside.2.1
  have hhwidth : (squareHalfSide N : ℝ) ≤ N * rho N / 100 := Nat.floor_le (by positivity)
  have hc := square_center_error hαpos t
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hl := mul_le_mul_of_nonneg_right hαlow.le ht0
  have hu := mul_le_mul_of_nonneg_right hαup.le ht0
  have hxb := abs_le.mp hx
  have hyb := abs_le.mp hy
  have hcb := abs_le.mp hc
  have hpxLow : N / 2 ≤ (p.x : ℝ) := by linarith
  have hpxUp : (p.x : ℝ) ≤ 4 * N := by linarith
  have hpyLow : N / 2 ≤ (p.y : ℝ) := by linarith
  have hpyUp : (p.y : ℝ) ≤ 4 * N := by linarith
  have hyPos : (0 : ℝ) < p.y := by linarith
  have hlinear : |(p.x : ℝ) - α * p.y| ≤ 4 * (squareHalfSide N : ℝ) := by
    have ha := abs_add_le ((p.x : ℝ) - squareCenter α t) ((squareCenter α t : ℝ) - α * t)
    have hb := abs_add_le (((p.x : ℝ) - squareCenter α t) + ((squareCenter α t : ℝ) - α * t))
      (α * ((t : ℝ) - p.y))
    have hs : |α * ((t : ℝ) - p.y)| ≤ α * (5 * (squareHalfSide N : ℝ) / 4) := by
      rw [abs_mul, abs_of_nonneg hαpos, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hy hαpos
    rw [show ((p.x : ℝ) - squareCenter α t) + ((squareCenter α t : ℝ) - α * t) +
      α * ((t : ℝ) - p.y) = (p.x : ℝ) - α * p.y by ring] at hb
    nlinarith
  refine ⟨hpxLow, hpxUp, hpyLow, hpyUp, ?_⟩
  rw [show (p.x : ℝ) / (p.y : ℝ) - α = ((p.x : ℝ) - α * p.y) / p.y by field_simp,
    abs_div, abs_of_pos hyPos]
  apply (div_le_iff₀ hyPos).mpr
  have hs := mul_le_mul_of_nonneg_left hpyLow hr.le
  nlinarith
theorem eventually_adjacentSquareBridge_contained :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      ∀ t u : ℕ, N ≤ (t : ℝ) → (t : ℝ) ≤ 2 * N →
      ∀ htu : t ≤ u,
      ∀ hoverlap : (corridorSquare N α u).left ≤ (corridorSquare N α t).right,
      u - t ≤ squareStep N →
      ∀ p, (adjacentSquareBridge N α t u htu hoverlap).Contains p → directionCorridor N α p := by
  filter_upwards [eventually_expanded_square_errors_contained] with N h
  intro α hα t u ht htuMax htu hoverlap hstep p hp
  have hα0 : 0 ≤ α := by have hh := hα.1; change 4 / 3 < α at hh; linarith
  obtain ⟨hx, hy⟩ := adjacentSquareBridge_errors hα0 htu hoverlap hstep hp
  exact h α hα t ht htuMax p hx hy
end
end E1212GlueK.CorridorScale
end AlgebraicCorridorBridgeGeometry

section CrossingDefs
namespace E1212GlueK.CorridorScale
noncomputable section
def CrossingProperty (N α : ℝ) : Prop :=
  ∀ R : CorridorRectangle, (∀ p, R.Contains p → directionCorridor N α p) →
    (R.bottom < R.top → N ^ (9 / 10 : ℝ) ≤ ((R.top - R.bottom + 1 : ℕ) : ℝ) →
      R.SafeHorizontalCrossing) ∧
    (R.left < R.right → N ^ (9 / 10 : ℝ) ≤ ((R.right - R.left + 1 : ℕ) : ℝ) →
      R.SafeVerticalCrossing)
end
end E1212GlueK.CorridorScale
end CrossingDefs

section AlgebraicCorridorCrossingProduction
namespace E1212GlueK
noncomputable section
open CorridorScale
namespace CorridorScale
theorem eventually_corridorSquare_safe_horizontal :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      CrossingProperty N α → ∀ t : ℕ, N ≤ (t : ℝ) → (t : ℝ) ≤ 2 * N →
        (corridorSquare N α t).SafeHorizontalCrossing := by
  filter_upwards [eventually_corridorSquare_contained, eventually_squareHalfSide_bounds,
    eventually_C_mul_nineTenths_lt_squareHalfSide 1] with N hcont hside hsize
  intro α hα hcross t ht htu
  apply (hcross (corridorSquare N α t)
    (fun p hp => (hcont α hα t ht htu p hp).1)).1
  · dsimp [corridorSquare]
    have hh := hside.1
    omega
  · have hn : squareHalfSide N ≤
        (corridorSquare N α t).top - (corridorSquare N α t).bottom + 1 := by
      dsimp [corridorSquare]
      omega
    have hr : (squareHalfSide N : ℝ) ≤
        (( (corridorSquare N α t).top - (corridorSquare N α t).bottom + 1 : ℕ) : ℝ) :=
      by exact_mod_cast hn
    linarith
theorem eventually_adjacentSquareBridge_safe_vertical :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      CrossingProperty N α → ∀ t u : ℕ,
      N ≤ (t : ℝ) → (t : ℝ) ≤ 2 * N →
      ∀ htu : t ≤ u,
      ∀ hoverlap : (corridorSquare N α u).left ≤ (corridorSquare N α t).right,
      u - t ≤ squareStep N → squareHalfSide N ≤ squareCenter α t →
      (adjacentSquareBridge N α t u htu hoverlap).SafeVerticalCrossing := by
  filter_upwards [eventually_adjacentSquareBridge_contained, eventually_large_domain,
    eventually_C_mul_nineTenths_lt_squareHalfSide 12] with N hcont hdom hsize
  intro α hα hcross t u ht htuN htu hoverlap hstep hcenter
  have hpow : (1 : ℝ) ≤ N ^ (9 / 10 : ℝ) :=
    Real.one_le_rpow hdom.1.le (by norm_num)
  have hhR : (12 : ℝ) ≤ squareHalfSide N := by nlinarith
  have hh : 12 ≤ squareHalfSide N := by exact_mod_cast hhR
  have hgap := (adjacent_square_horizontal_overlap hα htu hstep hh hcenter).2
  have hwidthR : ((corridorSquare N α u).left : ℝ) <
      (corridorSquare N α t).right := by linarith
  have hwidth : (corridorSquare N α u).left < (corridorSquare N α t).right :=
    by exact_mod_cast hwidthR
  apply (hcross (adjacentSquareBridge N α t u htu hoverlap)
    (hcont α hα t u ht htuN htu hoverlap hstep)).2 hwidth
  change N ^ (9 / 10 : ℝ) ≤
    (((corridorSquare N α t).right - (corridorSquare N α u).left + 1 : ℕ) : ℝ)
  rw [Nat.cast_add, Nat.cast_sub hoverlap, Nat.cast_one]
  nlinarith
end CorridorScale
end
end E1212GlueK
end AlgebraicCorridorCrossingProduction

section AlgebraicCorridorRoughBand
namespace E1212GlueK
def CorridorRough (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z < (p : ℝ)
theorem corridorRough_coprime_of_dist_lt {z : ℝ} {a b : ℕ}
    (ha : CorridorRough z a) (hab : a ≠ b)
    (hdist : (Nat.dist a b : ℝ) < z) : a.Coprime b := by
  by_contra hcoprime
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcoprime
  have hpd : p ∣ Nat.dist a b := by
    unfold Nat.dist
    exact dvd_add (Nat.dvd_sub hpa hpb) (Nat.dvd_sub hpb hpa)
  have hpdist : (p : ℝ) ≤ (Nat.dist a b : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.dist_pos_of_ne hab) hpd
  exact (not_lt_of_ge (hpdist.trans hdist.le)) (ha p hp hpa)
theorem corridorRough_coprime_of_mem_block {z : ℝ} {lower B a b : ℕ}
    (ha : CorridorRough z a) (hab : a ≠ b)
    (haL : lower ≤ a) (haU : a < lower + B)
    (hbL : lower ≤ b) (hbU : b < lower + B)
    (hB : (B : ℝ) < z) : a.Coprime b := by
  apply corridorRough_coprime_of_dist_lt ha hab
  have hdist : Nat.dist a b < B := by
    rcases le_total a b with hab' | hba'
    · rw [Nat.dist_eq_sub_of_le hab']
      omega
    · rw [Nat.dist_eq_sub_of_le_right hba']
      omega
  exact (by exact_mod_cast hdist : (Nat.dist a b : ℝ) < (B : ℝ)).trans hB
theorem corridorRough_rows_pairwise_coprime {ι : Type*} {z : ℝ} {lower B : ℕ}
    (row : ι → ℕ) (hrow : Function.Injective row)
    (hrough : ∀ i, CorridorRough z (row i))
    (hband : ∀ i, lower ≤ row i ∧ row i < lower + B)
    (hB : (B : ℝ) < z) : Pairwise (fun i j => (row i).Coprime (row j)) := by
  intro i j hij
  exact corridorRough_coprime_of_mem_block (hrough i)
    (fun heq => hij (hrow heq)) (hband i).1 (hband i).2
    (hband j).1 (hband j).2 hB
theorem corridorRough_selected_primes_injective {ι : Type*} {z : ℝ} {lower B : ℕ}
    (row prime : ι → ℕ) (hrow : Function.Injective row)
    (hrough : ∀ i, CorridorRough z (row i))
    (hband : ∀ i, lower ≤ row i ∧ row i < lower + B)
    (hB : (B : ℝ) < z)
    (hprime : ∀ i, (prime i).Prime) (hdiv : ∀ i, prime i ∣ row i) :
    Function.Injective prime := by
  intro i j heq
  by_contra hij
  have hcoprime := corridorRough_rows_pairwise_coprime row hrow hrough hband hB hij
  have hdj : prime i ∣ row j := by simpa only [heq] using hdiv j
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨prime i, hprime i, hdiv i, hdj⟩) hcoprime
end E1212GlueK
end AlgebraicCorridorRoughBand

section AlgebraicCorridorLocalizedWitness
namespace E1212GlueK
noncomputable section
theorem exists_large_common_prime_of_bad_composite_row
    {z : ℝ} {x y : Nat} (hx : 1 < x) (hy : 1 < y)
    (hrowComposite : Composite y) (hrough : CorridorRough z y)
    (hbad : CorridorBad {x := x, y := y}) :
    ∃ q : Nat, q.Prime ∧ z < (q : ℝ) ∧ q ∣ x ∧ q ∣ y := by
  have hnotVisible : ¬ Visible {x := x, y := y} := by
    intro hvis
    apply hbad
    exact ⟨hx, hy, hvis, Or.inr hrowComposite⟩
  rw [Visible] at hnotVisible
  obtain ⟨q, hq, hqx, hqy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnotVisible
  exact ⟨q, hq, hrough q hq hqy, hqx, hqy⟩
theorem corridor_bad_walk_selected_rows
    {ι : Type*} {z : ℝ} {lower B : Nat}
    (row : ι → Nat) (hrow : Function.Injective row)
    (hrough : ∀ i, CorridorRough z (row i))
    (hband : ∀ i, lower ≤ row i ∧ row i < lower + B)
    (hB : (B : ℝ) < z)
    (hrowComposite : ∀ i, Composite (row i))
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hcrossBelow : ∀ i, start.y < row i)
    (hcrossAbove : ∀ i, row i ≤ finish.y)
    (hcoordinate : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) :
    ∃ point : ι → LatticePoint, ∃ q : ι → Nat,
      (∀ i, point i ∈ walk.support) ∧
      (∀ i, (point i).y = row i) ∧
      (∀ i, (q i).Prime) ∧
      (∀ i, z < (q i : ℝ)) ∧
      (∀ i, (q i) ∣ (point i).x ∧ (q i) ∣ (point i).y) ∧
      Function.Injective q := by
  classical
  choose index hindex hrowhit using fun i =>
    starWalk_hits_y_of_crosses_above walk (hcrossBelow i) (hcrossAbove i)
  choose q hqprime hqrough hqx hqy using fun i =>
    let hhit := hrowhit i
    have hcomp : Composite (walk.getVert (index i)).y := by
      simpa [hhit] using hrowComposite i
    have hroughPoint : CorridorRough z (walk.getVert (index i)).y := by
      simpa [hhit] using hrough i
    exists_large_common_prime_of_bad_composite_row
      (hcoordinate _ (walk.getVert_mem_support (index i))).1
      (hcoordinate _ (walk.getVert_mem_support (index i))).2
      hcomp hroughPoint
      (hbad _ (walk.getVert_mem_support (index i)))
  let point : ι → LatticePoint := fun i => walk.getVert (index i)
  have hpointmem : ∀ i, point i ∈ walk.support := by
    intro i
    exact walk.getVert_mem_support (index i)
  have hpointrow : ∀ i, (point i).y = row i := by
    intro i
    exact hrowhit i
  have hqinjective : Function.Injective q := by
    exact corridorRough_selected_primes_injective row q hrow hrough hband hB
      hqprime (fun i => by simpa only [point, hrowhit i] using hqy i)
  refine ⟨point, q, hpointmem, hpointrow, hqprime, hqrough, ?_, hqinjective⟩
  intro i
  exact ⟨hqx i, hqy i⟩
theorem corridor_bad_walk_selected_rows_closed
    {ι : Type*} {z : ℝ} {lower B : Nat}
    (row : ι → Nat) (hrow : Function.Injective row)
    (hrough : ∀ i, CorridorRough z (row i))
    (hband : ∀ i, lower ≤ row i ∧ row i < lower + B)
    (hB : (B : ℝ) < z)
    (hrowComposite : ∀ i, Composite (row i))
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hcrossBelow : ∀ i, start.y ≤ row i)
    (hcrossAbove : ∀ i, row i ≤ finish.y)
    (hcoordinate : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) :
    ∃ point : ι → LatticePoint, ∃ q : ι → Nat,
      (∀ i, point i ∈ walk.support) ∧
      (∀ i, (point i).y = row i) ∧
      (∀ i, (q i).Prime) ∧
      (∀ i, z < (q i : ℝ)) ∧
      (∀ i, (q i) ∣ (point i).x ∧ (q i) ∣ (point i).y) ∧
      Function.Injective q := by
  classical
  have hexistsIndex : ∀ i, ∃ index ≤ walk.length,
      (walk.getVert index).y = row i := by
    intro i
    rcases eq_or_lt_of_le (hcrossBelow i) with heq | hlt
    · exact ⟨0, Nat.zero_le _, by simpa [heq]⟩
    · exact starWalk_hits_y_of_crosses_above walk hlt (hcrossAbove i)
  choose index hindex hrowhit using hexistsIndex
  choose q hqprime hqrough hqx hqy using fun i =>
    let hhit := hrowhit i
    have hcomp : Composite (walk.getVert (index i)).y := by
      simpa [hhit] using hrowComposite i
    have hroughPoint : CorridorRough z (walk.getVert (index i)).y := by
      simpa [hhit] using hrough i
    exists_large_common_prime_of_bad_composite_row
      (hcoordinate _ (walk.getVert_mem_support (index i))).1
      (hcoordinate _ (walk.getVert_mem_support (index i))).2
      hcomp hroughPoint
      (hbad _ (walk.getVert_mem_support (index i)))
  let point : ι → LatticePoint := fun i => walk.getVert (index i)
  have hpointmem : ∀ i, point i ∈ walk.support := by
    intro i
    exact walk.getVert_mem_support (index i)
  have hpointrow : ∀ i, (point i).y = row i := by
    intro i
    exact hrowhit i
  have hqinjective : Function.Injective q := by
    exact corridorRough_selected_primes_injective row q hrow hrough hband hB
      hqprime (fun i => by simpa only [point, hrowhit i] using hqy i)
  refine ⟨point, q, hpointmem, hpointrow, hqprime, hqrough, ?_, hqinjective⟩
  intro i
  exact ⟨hqx i, hqy i⟩
end
end E1212GlueK
end AlgebraicCorridorLocalizedWitness

section AlgebraicCorridorWalkInterval
namespace E1212GlueK
noncomputable section
def corridorWalkInterval
    {V : Type*} {G : SimpleGraph V} {start finish : V}
    (walk : G.Walk start finish) (i j : ℕ) (hij : i ≤ j) :
    G.Walk (walk.getVert i) (walk.getVert j) :=
  ((walk.drop i).take (j - i)).copy rfl (by
    rw [SimpleGraph.Walk.drop_getVert]
    congr
    omega)
theorem corridorWalkInterval_isSubwalk
    {V : Type*} {G : SimpleGraph V} {start finish : V}
    (walk : G.Walk start finish) (i j : ℕ) (hij : i ≤ j) :
    (corridorWalkInterval walk i j hij).IsSubwalk walk := by
  have htake : ((walk.drop i).take (j - i)).IsSubwalk (walk.drop i) :=
    SimpleGraph.Walk.isSubwalk_take _ _
  have hdrop : (walk.drop i).IsSubwalk walk :=
    SimpleGraph.Walk.isSubwalk_drop _ _
  have hsub := htake.trans hdrop
  unfold corridorWalkInterval
  exact hsub.copy rfl (by
    rw [SimpleGraph.Walk.drop_getVert]
    congr
    omega) rfl rfl
theorem corridorWalkInterval_support_subset
    {V : Type*} {G : SimpleGraph V} {start finish : V}
    (walk : G.Walk start finish) (i j : ℕ) (hij : i ≤ j) :
    (corridorWalkInterval walk i j hij).support ⊆ walk.support :=
  (corridorWalkInterval_isSubwalk walk i j hij).support_subset
theorem corridor_bad_walk_interval
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {i j lower B : ℕ} (hij : i ≤ j)
    (hband : ∀ k, i ≤ k → k ≤ j →
      CorridorBandPoint lower B (walk.getVert k))
    (hcoordinate : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) :
    ∃ subwalk : starLatticeGraph.Walk (walk.getVert i) (walk.getVert j),
      (∀ p, p ∈ subwalk.support → CorridorBandPoint lower B p) ∧
      (∀ p, p ∈ subwalk.support → 1 < p.x ∧ 1 < p.y) ∧
      (∀ p, p ∈ subwalk.support → CorridorBad p) := by
  let subwalk := corridorWalkInterval walk i j hij
  refine ⟨subwalk, ?_, ?_, ?_⟩
  · intro p hp
    have hpOriginal : p ∈ walk.support :=
      corridorWalkInterval_support_subset walk i j hij hp
    obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
    have hklen : k ≤ subwalk.length := by
      have hklt : k < subwalk.support.length := hk
      simpa [SimpleGraph.Walk.length_support] using hklt
    have hki : i ≤ i + k := Nat.le_add_right _ _
    have hkj : i + k ≤ j := by
      dsimp [subwalk, corridorWalkInterval] at hklen
      simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length] at hklen
      omega
    have hsubGet : subwalk.getVert k = p := by
      rw [subwalk.getVert_eq_support_getElem hklen]
      exact hpk
    have hintervalGet : subwalk.getVert k = walk.getVert (i + k) := by
      dsimp [subwalk, corridorWalkInterval]
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
        SimpleGraph.Walk.drop_getVert]
      congr
      omega
    have hget : p = walk.getVert (i + k) := hsubGet.symm.trans hintervalGet
    rw [hget]
    exact hband (i + k) hki hkj
  · intro p hp
    exact hcoordinate p (corridorWalkInterval_support_subset walk i j hij hp)
  · intro p hp
    exact hbad p (corridorWalkInterval_support_subset walk i j hij hp)
theorem exists_corridor_bad_band_subwalk
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {lower B : ℕ} (hB : 2 ≤ B)
    (hstartBelow : start.y ≤ lower)
    (hfinishAbove : lower + B - 1 ≤ finish.y)
    (hcoordinate : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) :
    ∃ bandStart bandFinish : LatticePoint,
      ∃ subwalk : starLatticeGraph.Walk bandStart bandFinish,
        bandStart.y = lower ∧ bandFinish.y = lower + B - 1 ∧
        bandStart ∈ walk.support ∧
        (∀ p, p ∈ subwalk.support → CorridorBandPoint lower B p) ∧
        (∀ p, p ∈ subwalk.support → 1 < p.x ∧ 1 < p.y) ∧
        (∀ p, p ∈ subwalk.support → CorridorBad p) := by
  let upper := lower + B - 1
  have hlowerUpper : lower < upper := by
    dsimp [upper]
    omega
  have hexistsUpper :
      ∃ k, k ≤ walk.length ∧ upper ≤ (walk.getVert k).y := by
    refine ⟨walk.length, Nat.le_refl _, ?_⟩
    simpa [upper] using hfinishAbove
  let j := Nat.find hexistsUpper
  have hj := Nat.find_spec hexistsUpper
  have hjpos : 0 < j := by
    by_contra hnot
    have hjzero : j = 0 := by omega
    have huStart : upper ≤ start.y := by
      simpa [j, hjzero] using hj.2
    omega
  have hbeforeUpper : ∀ k, k < j → (walk.getVert k).y < upper := by
    intro k hkj
    have hklen : k ≤ walk.length := le_trans (Nat.le_of_lt hkj) hj.1
    have hnot := Nat.find_min hexistsUpper hkj
    push Not at hnot
    exact hnot hklen
  have hadjUpper :
      StarAdjacent (walk.getVert (j - 1)) (walk.getVert j) := by
    have hindex : j - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : j - 1 + 1 = j := by omega
    rw [hsucc] at hstep
    exact hstep
  have hjUpper : (walk.getVert j).y = upper := by
    have hprev := hbeforeUpper (j - 1) (by omega)
    have hstep := starAdjacent_y_le_succ hadjUpper
    have hjge : upper ≤ (walk.getVert j).y := by
      simpa [j] using hj.2
    omega
  let lowerHit : ℕ → Prop := fun k => (walk.getVert k).y ≤ lower
  let i := Nat.findGreatest lowerHit j
  have hzeroLower : lowerHit 0 := by
    dsimp [lowerHit]
    simpa using hstartBelow
  have hiLower : lowerHit i :=
    Nat.findGreatest_spec (P := lowerHit) (Nat.zero_le j) hzeroLower
  have hij : i ≤ j := Nat.findGreatest_le j
  have hiltj : i < j := by
    by_contra hnot
    have hijEq : i = j := by omega
    dsimp [lowerHit] at hiLower
    rw [hijEq, hjUpper] at hiLower
    omega
  have hadjLower :
      StarAdjacent (walk.getVert i) (walk.getVert (i + 1)) := by
    have hindex : i < walk.length := lt_of_lt_of_le hiltj hj.1
    exact walk.adj_getVert_succ hindex
  have hafterLower : lower < (walk.getVert (i + 1)).y := by
    have hnot := Nat.findGreatest_is_greatest (P := lowerHit)
      (show i < i + 1 by omega) (show i + 1 ≤ j by omega)
    dsimp [lowerHit] at hnot
    omega
  have hiEq : (walk.getVert i).y = lower := by
    dsimp [lowerHit] at hiLower
    have hstep := starAdjacent_y_le_succ hadjLower
    omega
  have hband : ∀ k, i ≤ k → k ≤ j →
      CorridorBandPoint lower B (walk.getVert k) := by
    intro k hik hkj
    constructor
    · rcases eq_or_lt_of_le hik with rfl | hiklt
      · exact hiEq.ge
      · have hnot := Nat.findGreatest_is_greatest (P := lowerHit) hiklt hkj
        dsimp [lowerHit] at hnot
        omega
    · rcases eq_or_lt_of_le hkj with rfl | hkjlt
      · rw [hjUpper]
        dsimp [upper]
        omega
      · have hkUpper := hbeforeUpper k hkjlt
        dsimp [upper] at hkUpper
        omega
  obtain ⟨subwalk, hsubBand, hsubCoordinate, hsubBad⟩ :=
    corridor_bad_walk_interval walk hij hband hcoordinate hbad
  exact ⟨walk.getVert i, walk.getVert j, subwalk,
    hiEq, by simpa [upper] using hjUpper, walk.getVert_mem_support i,
    hsubBand, hsubCoordinate, hsubBad⟩
theorem corridor_bad_crossing_selected_rows
    {ι : Type*} {z : ℝ} {lower B : ℕ}
    (row : ι → ℕ) (hrow : Function.Injective row)
    (hrough : ∀ i, CorridorRough z (row i))
    (hrowBand : ∀ i, lower ≤ row i ∧ row i < lower + B)
    (hBz : (B : ℝ) < z)
    (hrowComposite : ∀ i, Composite (row i))
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    (hB : 2 ≤ B)
    (hstartBelow : start.y ≤ lower)
    (hfinishAbove : lower + B - 1 ≤ finish.y)
    (hcoordinate : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) :
    ∃ bandStart bandFinish : LatticePoint,
      ∃ subwalk : starLatticeGraph.Walk bandStart bandFinish,
        bandStart.y = lower ∧ bandFinish.y = lower + B - 1 ∧
        bandStart ∈ walk.support ∧
        ∃ point : ι → LatticePoint, ∃ q : ι → ℕ,
          (∀ i, point i ∈ subwalk.support) ∧
          (∀ i, (point i).y = row i) ∧
          (∀ i, (q i).Prime) ∧
          (∀ i, z < (q i : ℝ)) ∧
          (∀ i, (q i) ∣ (point i).x ∧ (q i) ∣ (point i).y) ∧
          Function.Injective q := by
  obtain ⟨bandStart, bandFinish, subwalk,
      hstartRow, hfinishRow, hstartMem, hsubBand, hsubCoordinate, hsubBad⟩ :=
    exists_corridor_bad_band_subwalk walk hB hstartBelow hfinishAbove
      hcoordinate hbad
  have hcrossBelow : ∀ i, bandStart.y ≤ row i := by
    intro i
    rw [hstartRow]
    exact (hrowBand i).1
  have hcrossAbove : ∀ i, row i ≤ bandFinish.y := by
    intro i
    rw [hfinishRow]
    have hiUpper := (hrowBand i).2
    omega
  obtain ⟨point, q, hpointMem, hpointRow, hqPrime, hqLarge, hqDiv, hqInj⟩ :=
    corridor_bad_walk_selected_rows_closed row hrow hrough hrowBand hBz
      hrowComposite subwalk hcrossBelow hcrossAbove hsubCoordinate hsubBad
  exact ⟨bandStart, bandFinish, subwalk, hstartRow, hfinishRow, hstartMem,
    point, q, hpointMem, hpointRow, hqPrime, hqLarge, hqDiv, hqInj⟩
theorem corridor_bad_crossing_localized_rows
    {ι : Type*} {z : ℝ} {lower B D xLower : ℕ}
    (row : ι → ℕ) (hrow : Function.Injective row)
    (hrough : ∀ i, CorridorRough z (row i))
    (hrowBand : ∀ i, lower ≤ row i ∧ row i < lower + B)
    (hBz : (B : ℝ) < z)
    (hrowComposite : ∀ i, Composite (row i))
    (hsupports : ∀ x : ℕ, xLower ≤ x → ∃ west east : ℕ,
      west < x ∧ x < east ∧ west < east ∧
      x ≤ west + D ∧ east ≤ x + D ∧
      (∀ y, CorridorBandPoint lower B {x := west, y := y} →
        SafePoint {x := west, y := y}) ∧
      (∀ y, CorridorBandPoint lower B {x := east, y := y} →
        SafePoint {x := east, y := y}))
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    (hB : 2 ≤ B)
    (hstartBelow : start.y ≤ lower)
    (hfinishAbove : lower + B - 1 ≤ finish.y)
    (hcoordinate : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y)
    (hwalkXLower : ∀ p, p ∈ walk.support → xLower ≤ p.x)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) :
    ∃ base : LatticePoint, ∃ point : ι → LatticePoint, ∃ q : ι → ℕ,
      base ∈ walk.support ∧
      (∀ i, Nat.dist (point i).x base.x ≤ 2 * D ∧
        Nat.dist (point i).y base.y ≤ B) ∧
      (∀ i, (point i).y = row i) ∧
      (∀ i, (q i).Prime) ∧
      (∀ i, z < (q i : ℝ)) ∧
      (∀ i, (q i) ∣ (point i).x ∧ (q i) ∣ (point i).y) ∧
      Function.Injective q := by
  obtain ⟨base, bandFinish, subwalk,
      hbaseRow, hfinishRow, hbaseMem, hsubBand, hsubCoordinate, hsubBad⟩ :=
    exists_corridor_bad_band_subwalk walk hB hstartBelow hfinishAbove
      hcoordinate hbad
  obtain ⟨west, east, hwest, heast, hwestEast,
      hwestNear, heastNear, safeWest, safeEast⟩ :=
    hsupports base.x (hwalkXLower base hbaseMem)
  have hcrossBelow : ∀ i, base.y ≤ row i := by
    intro i
    rw [hbaseRow]
    exact (hrowBand i).1
  have hcrossAbove : ∀ i, row i ≤ bandFinish.y := by
    intro i
    rw [hfinishRow]
    have hiUpper := (hrowBand i).2
    omega
  obtain ⟨point, q, hpointMem, hpointRow, hqPrime, hqLarge, hqDiv, hqInj⟩ :=
    corridor_bad_walk_selected_rows_closed row hrow hrough hrowBand hBz
      hrowComposite subwalk hcrossBelow hcrossAbove hsubCoordinate hsubBad
  have hspan : ∀ i, Nat.dist (point i).x base.x ≤ 2 * D ∧
      Nat.dist (point i).y base.y ≤ B := by
    intro i
    exact corridor_bad_walk_support_span safeWest safeEast subwalk hwest
      heast hwestEast hsubBand hsubBad hwestNear heastNear (hpointMem i)
  exact ⟨base, point, q, hbaseMem, hspan, hpointRow,
    hqPrime, hqLarge, hqDiv, hqInj⟩
end
end E1212GlueK
end AlgebraicCorridorWalkInterval

section AlgebraicCorridorCrossingRestriction
namespace E1212GlueK
noncomputable section
theorem corridor_nn_y_le_succ {p q : LatticePoint} (h : Adjacent p q) :
    q.y ≤ p.y + 1 := by
  rcases h with h | h | h | h <;> omega
theorem corridor_nn_walk_interval_band
    {start finish : LatticePoint}
    (walk : latticeGraph.Walk start finish)
    {i j lower B : ℕ} (hij : i ≤ j)
    (hband : ∀ k, i ≤ k → k ≤ j →
      CorridorBandPoint lower B (walk.getVert k)) :
    ∃ subwalk : latticeGraph.Walk (walk.getVert i) (walk.getVert j),
      (∀ p, p ∈ subwalk.support → CorridorBandPoint lower B p) ∧
      subwalk.support ⊆ walk.support := by
  let subwalk := corridorWalkInterval walk i j hij
  refine ⟨subwalk, ?_, corridorWalkInterval_support_subset walk i j hij⟩
  · intro p hp
    have hpOriginal : p ∈ walk.support :=
      corridorWalkInterval_support_subset walk i j hij hp
    obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
    have hklen : k ≤ subwalk.length := by
      have hklt : k < subwalk.support.length := hk
      simpa [SimpleGraph.Walk.length_support] using hklt
    have hki : i ≤ i + k := Nat.le_add_right _ _
    have hkj : i + k ≤ j := by
      dsimp [subwalk, corridorWalkInterval] at hklen
      simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length] at hklen
      omega
    have hsubGet : subwalk.getVert k = p := by
      rw [subwalk.getVert_eq_support_getElem hklen]
      exact hpk
    have hintervalGet : subwalk.getVert k = walk.getVert (i + k) := by
      dsimp [subwalk, corridorWalkInterval]
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
        SimpleGraph.Walk.drop_getVert]
      congr
      omega
    have hget : p = walk.getVert (i + k) := hsubGet.symm.trans hintervalGet
    rw [hget]
    exact hband (i + k) hki hkj
theorem exists_corridor_nn_band_subwalk
    {start finish : LatticePoint}
    (walk : latticeGraph.Walk start finish)
    {lower B : ℕ} (hB : 2 ≤ B)
    (hstartBelow : start.y ≤ lower)
    (hfinishAbove : lower + B - 1 ≤ finish.y) :
    ∃ bandStart bandFinish : LatticePoint,
      ∃ subwalk : latticeGraph.Walk bandStart bandFinish,
        bandStart.y = lower ∧ bandFinish.y = lower + B - 1 ∧
        bandStart ∈ walk.support ∧
        (∀ p, p ∈ subwalk.support → CorridorBandPoint lower B p) ∧
        subwalk.support ⊆ walk.support := by
  let upper := lower + B - 1
  have hlowerUpper : lower < upper := by
    dsimp [upper]
    omega
  have hexistsUpper :
      ∃ k, k ≤ walk.length ∧ upper ≤ (walk.getVert k).y := by
    refine ⟨walk.length, Nat.le_refl _, ?_⟩
    simpa [upper] using hfinishAbove
  let j := Nat.find hexistsUpper
  have hj := Nat.find_spec hexistsUpper
  have hjpos : 0 < j := by
    by_contra hnot
    have hjzero : j = 0 := by omega
    have huStart : upper ≤ start.y := by
      simpa [j, hjzero] using hj.2
    omega
  have hbeforeUpper : ∀ k, k < j → (walk.getVert k).y < upper := by
    intro k hkj
    have hklen : k ≤ walk.length := le_trans (Nat.le_of_lt hkj) hj.1
    have hnot := Nat.find_min hexistsUpper hkj
    push Not at hnot
    exact hnot hklen
  have hadjUpper :
      Adjacent (walk.getVert (j - 1)) (walk.getVert j) := by
    have hindex : j - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : j - 1 + 1 = j := by omega
    rw [hsucc] at hstep
    exact hstep
  have hjUpper : (walk.getVert j).y = upper := by
    have hprev := hbeforeUpper (j - 1) (by omega)
    have hstep := corridor_nn_y_le_succ hadjUpper
    have hjge : upper ≤ (walk.getVert j).y := by
      simpa [j] using hj.2
    omega
  let lowerHit : ℕ → Prop := fun k => (walk.getVert k).y ≤ lower
  let i := Nat.findGreatest lowerHit j
  have hzeroLower : lowerHit 0 := by
    dsimp [lowerHit]
    simpa using hstartBelow
  have hiLower : lowerHit i :=
    Nat.findGreatest_spec (P := lowerHit) (Nat.zero_le j) hzeroLower
  have hij : i ≤ j := Nat.findGreatest_le j
  have hiltj : i < j := by
    by_contra hnot
    have hijEq : i = j := by omega
    dsimp [lowerHit] at hiLower
    rw [hijEq, hjUpper] at hiLower
    omega
  have hadjLower :
      Adjacent (walk.getVert i) (walk.getVert (i + 1)) := by
    have hindex : i < walk.length := lt_of_lt_of_le hiltj hj.1
    exact walk.adj_getVert_succ hindex
  have hafterLower : lower < (walk.getVert (i + 1)).y := by
    have hnot := Nat.findGreatest_is_greatest (P := lowerHit)
      (show i < i + 1 by omega) (show i + 1 ≤ j by omega)
    dsimp [lowerHit] at hnot
    omega
  have hiEq : (walk.getVert i).y = lower := by
    dsimp [lowerHit] at hiLower
    have hstep := corridor_nn_y_le_succ hadjLower
    omega
  have hband : ∀ k, i ≤ k → k ≤ j →
      CorridorBandPoint lower B (walk.getVert k) := by
    intro k hik hkj
    constructor
    · rcases eq_or_lt_of_le hik with rfl | hiklt
      · exact hiEq.ge
      · have hnot := Nat.findGreatest_is_greatest (P := lowerHit) hiklt hkj
        dsimp [lowerHit] at hnot
        omega
    · rcases eq_or_lt_of_le hkj with rfl | hkjlt
      · rw [hjUpper]
        dsimp [upper]
        omega
      · have hkUpper := hbeforeUpper k hkjlt
        dsimp [upper] at hkUpper
        omega
  obtain ⟨subwalk, hsubBand, hsubSupport⟩ :=
    corridor_nn_walk_interval_band walk hij hband
  exact ⟨walk.getVert i, walk.getVert j, subwalk,
    hiEq, by simpa [upper] using hjUpper, walk.getVert_mem_support i,
    hsubBand, hsubSupport⟩
theorem corridor_nn_restrict_y {a b : LatticePoint}
    (w : latticeGraph.Walk a b) {lo hi : ℕ}
    (hlt : lo < hi) (ha : a.y ≤ lo) (hb : hi ≤ b.y) :
    ∃ c d, ∃ v : latticeGraph.Walk c d,
      c.y = lo ∧ d.y = hi ∧
      (∀ p ∈ v.support, lo ≤ p.y ∧ p.y ≤ hi) ∧ v.support ⊆ w.support := by
  obtain ⟨c, d, v, hc, hd, _, hv, hsub⟩ :=
    exists_corridor_nn_band_subwalk w (lower := lo) (B := hi - lo + 1)
      (by omega) ha (by omega)
  refine ⟨c, d, v, hc, by omega, ?_, hsub⟩
  intro p hp
  have h := hv p hp
  rcases h with ⟨hlo, hhi⟩
  exact ⟨hlo, by omega⟩
theorem corridor_nn_restrict_x {a b : LatticePoint}
    (w : latticeGraph.Walk a b) {lo hi : ℕ}
    (hlt : lo < hi) (ha : a.x ≤ lo) (hb : hi ≤ b.x) :
    ∃ c d, ∃ v : latticeGraph.Walk c d,
      c.x = lo ∧ d.x = hi ∧
      (∀ p ∈ v.support, lo ≤ p.x ∧ p.x ≤ hi) ∧ v.support ⊆ w.support := by
  obtain ⟨c, d, v, hc, hd, hv, hsub⟩ :=
    corridor_nn_restrict_y (w.map corridorTransposeGraphHom) hlt ha hb
  refine ⟨corridorTranspose c, corridorTranspose d,
    v.map corridorTransposeGraphHom, hc, hd, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, hqp⟩ := walk_mem_support_map corridorTransposeGraphHom v hp
    rw [corridorTransposeGraphHom_apply] at hqp
    subst hqp
    exact hv q hq
  · intro p hp
    obtain ⟨q, hq, hqp⟩ := walk_mem_support_map corridorTransposeGraphHom v hp
    rw [corridorTransposeGraphHom_apply] at hqp
    subst hqp
    have h := hsub hq
    obtain ⟨r, hr, heq⟩ := walk_mem_support_map corridorTransposeGraphHom w h
    rw [corridorTransposeGraphHom_apply] at heq
    rw [← heq, corridorTranspose_twice]
    exact hr
end
end E1212GlueK
end AlgebraicCorridorCrossingRestriction

section AlgebraicCorridorBridgeIntersection
namespace E1212GlueK
noncomputable section
theorem CorridorRectangle.bridge_crossing_intersects (Q T : CorridorRectangle)
    (hbottom : 0 < Q.bottom) (hheight : Q.bottom < Q.top)
    (hwidth : T.left < T.right)
    (hleft : Q.left ≤ T.left) (hright : T.right ≤ Q.right)
    (hlow : T.bottom ≤ Q.bottom) (hhigh : Q.top ≤ T.top)
    {a b c d : LatticePoint} (w : latticeGraph.Walk a b)
    (v : latticeGraph.Walk c d)
    (ha : a.x = Q.left) (hb : b.x = Q.right)
    (hc : c.y = T.bottom) (hd : d.y = T.top)
    (hw : ∀ p ∈ w.support, Q.Contains p)
    (hv : ∀ p ∈ v.support, T.Contains p) :
    ∃ p, p ∈ w.support ∧ p ∈ v.support := by
  obtain ⟨a', b', w', ha', hb', hw', hws⟩ :=
    corridor_nn_restrict_x w hwidth (by omega) (by omega)
  obtain ⟨c', d', v', hc', hd', hv', hvs⟩ :=
    corridor_nn_restrict_y v hheight (by omega) (by omega)
  let R : CorridorRectangle :=
    ⟨T.left, T.right, Q.bottom, Q.top, T.horizontal, Q.vertical⟩
  have hwR : ∀ p ∈ w'.support, R.Contains p := by
    intro p hp
    exact ⟨(hw' p hp).1, (hw' p hp).2,
      (hw p (hws hp)).2.2.1, (hw p (hws hp)).2.2.2⟩
  have hvR : ∀ p ∈ v'.support, R.Contains p := by
    intro p hp
    exact ⟨(hv p (hvs hp)).1, (hv p (hvs hp)).2.1,
      (hv' p hp).1, (hv' p hp).2⟩
  obtain ⟨p, hpw, hpv⟩ := R.horizontal_vertical_walks_intersect
    hbottom w' v' ha' hb' hc' hd' hwR hvR
  exact ⟨p, hws hpw, hvs hpv⟩
end
end E1212GlueK
end AlgebraicCorridorBridgeIntersection

section AlgebraicCorridorAdjacentConnection
namespace E1212GlueK.CorridorScale
noncomputable section
theorem adjacentSquareBridge_connects {N α : ℝ} (hα : 0 ≤ α) {t u : ℕ}
    (htu : t ≤ u)
    (hoverlap : (corridorSquare N α u).left ≤ (corridorSquare N α t).right)
    (hwidth : (corridorSquare N α u).left < (corridorSquare N α t).right)
    (hh : 0 < squareHalfSide N) (ht : squareHalfSide N < t)
    {a b c d e f : LatticePoint}
    (left : CorridorSafeWalk a b) (bridge : CorridorSafeWalk c d)
    (right : CorridorSafeWalk e f)
    (ha : a.x = (corridorSquare N α t).left)
    (hb : b.x = (corridorSquare N α t).right)
    (he : e.x = (corridorSquare N α u).left)
    (hf : f.x = (corridorSquare N α u).right)
    (hc : c.y = (adjacentSquareBridge N α t u htu hoverlap).bottom)
    (hd : d.y = (adjacentSquareBridge N α t u htu hoverlap).top)
    (hl : ∀ p ∈ left.walk.support, (corridorSquare N α t).Contains p)
    (hm : ∀ p ∈ bridge.walk.support,
      (adjacentSquareBridge N α t u htu hoverlap).Contains p)
    (hr : ∀ p ∈ right.walk.support, (corridorSquare N α u).Contains p) :
    ∃ joined : CorridorSafeWalk a f, ∀ p ∈ joined.walk.support,
      p ∈ left.walk.support ∨ p ∈ bridge.walk.support ∨ p ∈ right.walk.support := by
  have hmono := squareCenter_mono hα htu
  obtain ⟨p, hpl, hpm⟩ := (corridorSquare N α t).bridge_crossing_intersects
    (adjacentSquareBridge N α t u htu hoverlap)
    (by dsimp [corridorSquare]; omega)
    (by dsimp [corridorSquare]; omega) hwidth
    (by dsimp [corridorSquare, adjacentSquareBridge]; omega) (by rfl)
    (by rfl) (by dsimp [corridorSquare, adjacentSquareBridge]; omega)
    left.walk bridge.walk ha hb hc hd hl hm
  obtain ⟨q, hqr, hqm⟩ := (corridorSquare N α u).bridge_crossing_intersects
    (adjacentSquareBridge N α t u htu hoverlap)
    (by dsimp [corridorSquare]; omega)
    (by dsimp [corridorSquare]; omega) hwidth
    (by rfl) (by dsimp [corridorSquare, adjacentSquareBridge]; omega)
    (by dsimp [corridorSquare, adjacentSquareBridge]; omega) (by rfl)
    right.walk bridge.walk he hf hc hd hr hm
  exact corridor_safe_three_walk_bridge left bridge right hpl hpm hqm hqr
end
end E1212GlueK.CorridorScale
end AlgebraicCorridorAdjacentConnection

section AlgebraicCorridorAdjacentProduction
namespace E1212GlueK.CorridorScale
noncomputable section
theorem eventually_square_geometry_inputs :
    ∀ᶠ N : ℝ in Filter.atTop, 12 ≤ squareHalfSide N ∧
      ∀ α ∈ algebraicCorridorSlopeInterval, ∀ t : ℕ, N ≤ (t : ℝ) →
        squareHalfSide N < t ∧ squareHalfSide N ≤ squareCenter α t := by
  filter_upwards [eventually_large_domain, eventually_squareHalfSide_bounds,
    eventually_C_mul_nineTenths_lt_squareHalfSide 12] with N hdom hside hlarge
  have hpow : (1 : ℝ) ≤ N ^ (9 / 10 : ℝ) :=
    Real.one_le_rpow hdom.1.le (by norm_num)
  have hh : 12 ≤ squareHalfSide N := by
    have hr : (12 : ℝ) ≤ squareHalfSide N := by nlinarith
    exact_mod_cast hr
  refine ⟨hh, ?_⟩
  intro α hα t ht
  have hhtR : (squareHalfSide N : ℝ) < t := by
    have h := hside.2.1
    linarith [hdom.1]
  have hht : squareHalfSide N < t := by exact_mod_cast hhtR
  have hαone : (1 : ℝ) ≤ α := by
    have h : (4 / 3 : ℝ) < α := hα.1
    linarith
  have htc : t ≤ squareCenter α t := Nat.le_floor (by
    have h := mul_le_mul_of_nonneg_right hαone (show (0 : ℝ) ≤ t by positivity)
    simpa using h)
  exact ⟨hht, hht.le.trans htc⟩
theorem eventually_adjacent_crossings_connected :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      CrossingProperty N α → ∀ t u : ℕ,
      N ≤ (t : ℝ) → (u : ℝ) ≤ 2 * N → t ≤ u → u - t ≤ squareStep N →
      ∀ {a b e f : LatticePoint} (left : CorridorSafeWalk a b)
        (right : CorridorSafeWalk e f),
      a.x = (corridorSquare N α t).left → b.x = (corridorSquare N α t).right →
      e.x = (corridorSquare N α u).left → f.x = (corridorSquare N α u).right →
      (∀ p ∈ left.walk.support, (corridorSquare N α t).Contains p) →
      (∀ p ∈ right.walk.support, (corridorSquare N α u).Contains p) →
      ∃ joined : CorridorSafeWalk a f,
        ∀ p ∈ joined.walk.support, directionCorridor N α p := by
  filter_upwards [eventually_square_geometry_inputs,
    eventually_adjacentSquareBridge_safe_vertical, eventually_corridorSquare_contained,
    eventually_adjacentSquareBridge_contained] with N hgeom hvert hsquare hbridge
  intro α hα havoid t u ht hu htu hstep a b e f left right ha hb he hf hl hr
  have htuR : (t : ℝ) ≤ u := by exact_mod_cast htu
  have htMax : (t : ℝ) ≤ 2 * N := htuR.trans hu
  have huMin : N ≤ (u : ℝ) := ht.trans htuR
  obtain ⟨hht, hcenter⟩ := hgeom.2 α hα t ht
  obtain ⟨hoverlap, hgap⟩ :=
    adjacent_square_horizontal_overlap hα htu hstep hgeom.1 hcenter
  have hhR : (12 : ℝ) ≤ squareHalfSide N := by exact_mod_cast hgeom.1
  have hwidth : (corridorSquare N α u).left < (corridorSquare N α t).right := by
    have hR : ((corridorSquare N α u).left : ℝ) <
        (corridorSquare N α t).right := by linarith
    exact_mod_cast hR
  obtain ⟨c, d, hc, hd, w, hw⟩ :=
    hvert α hα havoid t u ht htMax htu hoverlap hstep hcenter
  let bridge : CorridorSafeWalk c d := ⟨w, fun p hp => (hw p hp).2⟩
  have hα0 : 0 ≤ α := by
    have h : (4 / 3 : ℝ) < α := hα.1
    linarith
  obtain ⟨joined, hj⟩ := adjacentSquareBridge_connects hα0 htu hoverlap hwidth
    (by omega) hht left bridge right ha hb he hf hc hd hl
      (fun p hp => (hw p hp).1) hr
  refine ⟨joined, ?_⟩
  intro p hp
  rcases hj p hp with hp | hp | hp
  · exact (hsquare α hα t ht htMax p (hl p hp)).1
  · exact hbridge α hα t u ht htMax htu hoverlap hstep p (hw p hp).1
  · exact (hsquare α hα u huMin hu p (hr p hp)).1
end
end E1212GlueK.CorridorScale
end AlgebraicCorridorAdjacentProduction

section AlgebraicCorridorHeightGrid
namespace E1212GlueK.CorridorScale
def heightGridLast (N s : ℕ) : ℕ := N / s + if N % s = 0 then 0 else 1
def heightGrid (N s i : ℕ) : ℕ := min (N + i * s) (2 * N)
theorem heightGrid_bounds (N s i : ℕ) :
    N ≤ heightGrid N s i ∧ heightGrid N s i ≤ 2 * N := by
  dsimp [heightGrid]
  omega
@[simp] theorem heightGrid_zero (N s : ℕ) : heightGrid N s 0 = N := by
  simp [heightGrid]
  omega
theorem heightGrid_step (N s i : ℕ) :
    heightGrid N s i ≤ heightGrid N s (i + 1) ∧
      heightGrid N s (i + 1) - heightGrid N s i ≤ s := by
  simp only [heightGrid, Nat.add_mul, Nat.one_mul]
  omega
theorem heightGrid_last (N s : ℕ) (hs : 0 < s) :
    heightGrid N s (heightGridLast N s) = 2 * N := by
  have hmod := Nat.mod_lt N hs
  have hdiv := Nat.mod_add_div N s
  have hprod : N ≤ heightGridLast N s * s := by
    unfold heightGridLast
    split_ifs with h
    · simp only [Nat.add_zero]
      nlinarith
    · simp only [Nat.add_mul, Nat.one_mul]
      nlinarith
  dsimp [heightGrid]
  omega
theorem heightGrid_before_last (N s i : ℕ) (hi : i < heightGridLast N s) :
    heightGrid N s i = N + i * s ∧ N + i * s < 2 * N := by
  have hdiv := Nat.mod_add_div N s
  have hprod : i * s < N := by
    unfold heightGridLast at hi
    split_ifs at hi with h
    · have hi' : i + 1 ≤ N / s := by omega
      have hmul := Nat.mul_le_mul_right s hi'
      have hs : 0 < s := by
        by_contra hn
        have hz : s = 0 := by omega
        simp [hz] at hi
      simp only [Nat.add_mul, Nat.one_mul] at hmul
      nlinarith
    · have hi' : i ≤ N / s := by omega
      have hmul := Nat.mul_le_mul_right s hi'
      have hmod : 0 < N % s := by omega
      nlinarith
  constructor
  · exact min_eq_left (by omega)
  · omega
end E1212GlueK.CorridorScale
end AlgebraicCorridorHeightGrid

section AlgebraicCorridorFiniteChain
namespace E1212GlueK
noncomputable section
theorem corridor_finite_crossing_chain (P : LatticePoint → Prop)
    (a b : ℕ → LatticePoint) (crossing : ∀ i, CorridorSafeWalk (a i) (b i))
    (hc : ∀ i p, p ∈ (crossing i).walk.support → P p)
    (hlink : ∀ i, ∃ v : CorridorSafeWalk (a i) (b (i + 1)),
      ∀ p ∈ v.walk.support, P p) :
    ∀ n, ∃ v : CorridorSafeWalk (b 0) (b n), ∀ p ∈ v.walk.support, P p := by
  intro n
  induction n with
  | zero =>
      refine ⟨⟨SimpleGraph.Walk.nil, ?_⟩, ?_⟩
      · intro p hp
        have he : p = b 0 := by simpa using hp
        subst p
        exact (crossing 0).safe _ (crossing 0).walk.end_mem_support
      · intro p hp
        have he : p = b 0 := by simpa using hp
        subst p
        exact hc 0 _ (crossing 0).walk.end_mem_support
  | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨link, hlink⟩ := hlink n
      let w := (v.walk.append (crossing n).walk.reverse).append link.walk
      have hmem : ∀ p ∈ w.support,
          p ∈ v.walk.support ∨ p ∈ (crossing n).walk.support ∨ p ∈ link.walk.support := by
        intro p hp
        simp only [w, SimpleGraph.Walk.mem_support_append_iff,
          SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp
        tauto
      have hsafe : ∀ p ∈ w.support, SafePoint p := by
        intro p hp
        rcases hmem p hp with hp | hp | hp
        · exact v.safe p hp
        · exact (crossing n).safe p hp
        · exact link.safe p hp
      refine ⟨⟨w, hsafe⟩, ?_⟩
      intro p hp
      rcases hmem p hp with hp | hp | hp
      · exact hv p hp
      · exact hc n p hp
      · exact hlink p hp
namespace CorridorScale
theorem eventually_heightGrid_crossings_connected :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      CrossingProperty N α → ∀ M : ℕ, (M : ℝ) = N →
      ∀ (a b : ℕ → LatticePoint) (crossing : ∀ i, CorridorSafeWalk (a i) (b i)),
      (∀ i, (a i).x = (corridorSquare N α (heightGrid M (squareStep N) i)).left) →
      (∀ i, (b i).x = (corridorSquare N α (heightGrid M (squareStep N) i)).right) →
      (∀ i p, p ∈ (crossing i).walk.support →
        (corridorSquare N α (heightGrid M (squareStep N) i)).Contains p) →
      ∀ n, ∃ v : CorridorSafeWalk (b 0) (b n),
        ∀ p ∈ v.walk.support, directionCorridor N α p := by
  filter_upwards [eventually_adjacent_crossings_connected,
    eventually_corridorSquare_contained] with N hconnect hcont
  intro α hα havoid M hM a b crossing ha hb hc
  have hlow (i : ℕ) : N ≤ (heightGrid M (squareStep N) i : ℝ) := by
    conv_lhs => rw [← hM]
    exact_mod_cast (heightGrid_bounds M (squareStep N) i).1
  have hhigh (i : ℕ) : (heightGrid M (squareStep N) i : ℝ) ≤ 2 * N := by
    conv_rhs => rw [← hM]
    exact_mod_cast (heightGrid_bounds M (squareStep N) i).2
  apply corridor_finite_crossing_chain (directionCorridor N α) a b crossing
  · intro i p hp
    exact (hcont α hα _ (hlow i) (hhigh i) p (hc i p hp)).1
  · intro i
    obtain ⟨hmono, hstep⟩ := heightGrid_step M (squareStep N) i
    exact hconnect α hα havoid _ _ (hlow i) (hhigh (i + 1)) hmono hstep
      (crossing i) (crossing (i + 1)) (ha i) (hb i) (ha (i + 1)) (hb (i + 1))
      (hc i) (hc (i + 1))
theorem eventually_heightGrid_safe_chain :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      CrossingProperty N α → ∀ M : ℕ, (M : ℝ) = N →
      ∃ (a b : ℕ → LatticePoint) (crossing : ∀ i, CorridorSafeWalk (a i) (b i)),
      (∀ i, (a i).x = (corridorSquare N α (heightGrid M (squareStep N) i)).left) ∧
      (∀ i, (b i).x = (corridorSquare N α (heightGrid M (squareStep N) i)).right) ∧
      (∀ i p, p ∈ (crossing i).walk.support →
        (corridorSquare N α (heightGrid M (squareStep N) i)).Contains p) ∧
      ∀ n, ∃ v : CorridorSafeWalk (b 0) (b n),
        ∀ p ∈ v.walk.support, directionCorridor N α p := by
  filter_upwards [eventually_heightGrid_crossings_connected,
    eventually_corridorSquare_safe_horizontal] with N hchain hprod
  intro α hα havoid M hM
  have hex (i : ℕ) :
      (corridorSquare N α (heightGrid M (squareStep N) i)).SafeHorizontalCrossing := by
    apply hprod α hα havoid
    · conv_lhs => rw [← hM]
      exact_mod_cast (heightGrid_bounds M (squareStep N) i).1
    · conv_rhs => rw [← hM]
      exact_mod_cast (heightGrid_bounds M (squareStep N) i).2
  choose a b ha hb w hw using hex
  let crossing (i : ℕ) : CorridorSafeWalk (a i) (b i) :=
    ⟨w i, fun p hp => (hw i p hp).2⟩
  have hc : ∀ i p, p ∈ (crossing i).walk.support →
      (corridorSquare N α (heightGrid M (squareStep N) i)).Contains p :=
    fun i p hp => (hw i p hp).1
  exact ⟨a, b, crossing, ha, hb, hc,
    hchain α hα havoid M hM a b crossing ha hb hc⟩
end CorridorScale
end
end E1212GlueK
end AlgebraicCorridorFiniteChain

section AlgebraicCorridorDyadicComparison
namespace E1212GlueK.CorridorScale
noncomputable section
open Filter Set
def corridorLogPenalty (t : ℝ) : ℝ := t / (20000 * Real.log t)
theorem corridorLogPenalty_hasDerivAt {t : ℝ} (ht : 0 < t)
    (hlog : 0 < Real.log t) :
    HasDerivAt corridorLogPenalty
      ((Real.log t - 1) / (20000 * (Real.log t) ^ 2)) t := by
  have h := (hasDerivAt_id t).div ((Real.hasDerivAt_log ht.ne').const_mul 20000)
    (show 20000 * Real.log t ≠ 0 by positivity)
  have hf : corridorLogPenalty = (id / fun y => 20000 * Real.log y) := by
    funext y
    simp [corridorLogPenalty]
  rw [hf]
  refine h.congr_deriv ?_
  have ht0 : t ≠ 0 := ht.ne'
  have hl0 : Real.log t ≠ 0 := hlog.ne'
  simp only [id]
  field_simp
theorem corridorLogPenalty_derivative_bounds {t : ℝ} (hlog : 2 ≤ Real.log t) :
    0 < (Real.log t - 1) / (20000 * (Real.log t) ^ 2) ∧
      (Real.log t - 1) / (20000 * (Real.log t) ^ 2) < 1 / 2 := by
  have hden : 0 < 20000 * (Real.log t) ^ 2 := by positivity
  constructor
  · exact div_pos (by linarith) hden
  · apply (div_lt_iff₀ hden).mpr
    nlinarith [sq_nonneg (Real.log t - 1)]
theorem corridorLogPenalty_increment {a b : ℝ}
    (ha : Real.exp 2 ≤ a) (hab : a < b) :
    0 < corridorLogPenalty b - corridorLogPenalty a ∧
      corridorLogPenalty b - corridorLogPenalty a < (b - a) / 2 := by
  have hpoint (x : ℝ) (hx : a ≤ x) : 0 < x ∧ 2 ≤ Real.log x := by
    have hp : 0 < x := (Real.exp_pos 2).trans_le (ha.trans hx)
    refine ⟨hp, ?_⟩
    have h := Real.log_le_log (Real.exp_pos 2) (ha.trans hx)
    simpa using h
  have hderiv (x : ℝ) (hx : a ≤ x) :=
    corridorLogPenalty_hasDerivAt (hpoint x hx).1 (by linarith [(hpoint x hx).2])
  have hcont : ContinuousOn corridorLogPenalty (Icc a b) :=
    fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope corridorLogPenalty
    (fun t => (Real.log t - 1) / (20000 * (Real.log t) ^ 2)) hab hcont
    (fun x hx => hderiv x hx.1.le)
  have hbds := corridorLogPenalty_derivative_bounds (hpoint c hc.1.le).2
  rw [heq] at hbds
  have hd : 0 < b - a := sub_pos.mpr hab
  exact ⟨by have h := (lt_div_iff₀ hd).mp hbds.1; linarith,
    by have h := (div_lt_iff₀ hd).mp hbds.2; linarith⟩
theorem corridor_width_eq_exp {N : ℝ} (hN : 0 < N) :
    N * rho N = Real.exp (ell N - corridorLogPenalty (ell N)) := by
  rw [Real.exp_sub, exp_ell hN]
  simp only [rho, corridorLogPenalty, L, Real.exp_neg, div_eq_mul_inv, neg_mul]
theorem eventually_dyadic_corridor_width_ratio :
    ∀ᶠ N : ℝ in atTop,
      Real.sqrt 2 < (2 * N * rho (2 * N)) / (N * rho N) ∧
      (2 * N * rho (2 * N)) / (N * rho N) < 2 := by
  filter_upwards [eventually_large_domain,
    ell_tendsto.eventually_ge_atTop (Real.exp 2)] with N hdom hell
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hell2 : ell (2 * N) = Real.log 2 + ell N := by
    exact Real.log_mul (by norm_num) hN.ne'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinc := corridorLogPenalty_increment hell (show ell N < ell (2 * N) by
    rw [hell2]; linarith)
  rw [corridor_width_eq_exp (by positivity : 0 < 2 * N),
    corridor_width_eq_exp hN, ← Real.exp_sub]
  constructor
  · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_lt_exp.mpr
    rw [hell2] at hinc ⊢
    linarith
  · conv_rhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_lt_exp.mpr
    rw [hell2] at hinc ⊢
    linarith
theorem eventually_dyadic_squareHalfSide_comparison :
    ∀ᶠ N : ℝ in atTop,
      squareHalfSide N ≤ squareHalfSide (2 * N) ∧
      squareHalfSide (2 * N) ≤ 3 * squareHalfSide N := by
  filter_upwards [eventually_dyadic_corridor_width_ratio,
    eventually_squareHalfSide_bounds, eventually_large_domain] with N hratio hside hdom
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hw : 0 < N * rho N := mul_pos hN (Real.exp_pos _)
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hlo := (lt_div_iff₀ hw).mp (hsqrt.trans hratio.1)
  have hhi := (div_lt_iff₀ hw).mp hratio.2
  constructor
  · apply Nat.floor_mono
    linarith
  · have hf : (squareHalfSide (2 * N) : ℝ) ≤ 2 * N * rho (2 * N) / 100 :=
      Nat.floor_le (by have hr : 0 < rho (2 * N) := Real.exp_pos _; positivity)
    have hf' : N * rho N / 100 < (squareHalfSide N : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hh : (10 : ℝ) ≤ squareHalfSide N := by exact_mod_cast hside.1
    have hr : (squareHalfSide (2 * N) : ℝ) ≤ 3 * (squareHalfSide N : ℝ) :=
      by nlinarith
    exact_mod_cast hr
theorem eventually_dyadic_bridge_width :
    ∀ᶠ N : ℝ in atTop,
      (2 * N) ^ (9 / 10 : ℝ) < 2 * (squareHalfSide N : ℝ) + 1 := by
  filter_upwards [eventually_large_domain,
    eventually_C_mul_nineTenths_lt_squareHalfSide 2] with N hdom hsize
  have hN : 0 ≤ N := (zero_lt_one.trans hdom.1).le
  have htwo : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (9 / 10 : ℝ) ≤ 1)
    simpa using h
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hN]
  have h := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hN (9 / 10 : ℝ))
  have hh : (0 : ℝ) ≤ squareHalfSide N := by positivity
  linarith
end
end E1212GlueK.CorridorScale
end AlgebraicCorridorDyadicComparison

section AlgebraicCorridorCrossScaleBridge
namespace E1212GlueK.CorridorScale
noncomputable section
open Filter
def crossScaleBridge (N α : ℝ) (t : ℕ) : CorridorRectangle where
  left := (corridorSquare N α t).left
  right := (corridorSquare N α t).right
  bottom := (corridorSquare (2 * N) α t).bottom
  top := (corridorSquare (2 * N) α t).top
  horizontal := (corridorSquare N α t).horizontal
  vertical := (corridorSquare (2 * N) α t).vertical
theorem crossScaleBridge_subset_large {N α : ℝ} {t : ℕ}
    (hh : squareHalfSide N ≤ squareHalfSide (2 * N)) {p : LatticePoint}
    (hp : (crossScaleBridge N α t).Contains p) :
    (corridorSquare (2 * N) α t).Contains p := by
  rcases hp with ⟨hl, hr, hb, ht⟩
  dsimp [CorridorRectangle.Contains, crossScaleBridge, corridorSquare] at hl hr hb ht ⊢
  exact ⟨by omega, by omega, hb, ht⟩
theorem eventually_crossScaleBridge_safe_vertical :
    ∀ᶠ N : ℝ in atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      CrossingProperty (2 * N) α → ∀ t : ℕ, (t : ℝ) = 2 * N →
        (crossScaleBridge N α t).SafeVerticalCrossing := by
  have hdouble : Tendsto (fun N : ℝ => 2 * N) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_dyadic_squareHalfSide_comparison,
    eventually_dyadic_bridge_width, eventually_squareHalfSide_bounds,
    hdouble.eventually eventually_square_geometry_inputs,
    hdouble.eventually eventually_corridorSquare_contained,
    eventually_large_domain] with N hcomp hwidth hside hgeom hcont hdom
  intro α hα havoid t ht
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hcenter : squareHalfSide N ≤ squareCenter α t :=
    hcomp.1.trans (hgeom.2 α hα t ht.ge).2
  have hc : ∀ p, (crossScaleBridge N α t).Contains p → directionCorridor (2 * N) α p := by
    intro p hp
    exact (hcont α hα t ht.ge (by linarith) p
      (crossScaleBridge_subset_large hcomp.1 hp)).1
  apply (havoid (crossScaleBridge N α t) hc).2
  · dsimp [crossScaleBridge, corridorSquare]
    have hh := hside.1
    omega
  · have heq : (crossScaleBridge N α t).right - (crossScaleBridge N α t).left + 1 =
        2 * squareHalfSide N + 1 := by
      dsimp [crossScaleBridge, corridorSquare]
      omega
    rw [heq]
    exact_mod_cast hwidth.le
end
end E1212GlueK.CorridorScale
end AlgebraicCorridorCrossScaleBridge

section AlgebraicCorridorCrossScaleConnection
namespace E1212GlueK.CorridorScale
noncomputable section
open Filter
theorem corridorSquare_subset_double {N α : ℝ} {t : ℕ}
    (hh : squareHalfSide N ≤ squareHalfSide (2 * N)) {p : LatticePoint}
    (hp : (corridorSquare N α t).Contains p) :
    (corridorSquare (2 * N) α t).Contains p := by
  rcases hp with ⟨hl, hr, hb, ht⟩
  dsimp [CorridorRectangle.Contains, corridorSquare] at hl hr hb ht ⊢
  exact ⟨by omega, by omega, by omega, by omega⟩
theorem crossScaleBridge_connects {N α : ℝ} {t : ℕ}
    (hh : 0 < squareHalfSide N)
    (hmono : squareHalfSide N ≤ squareHalfSide (2 * N))
    (ht : squareHalfSide (2 * N) < t)
    {a b c d e f : LatticePoint}
    (left : CorridorSafeWalk a b) (bridge : CorridorSafeWalk c d)
    (right : CorridorSafeWalk e f)
    (ha : a.x = (corridorSquare N α t).left)
    (hb : b.x = (corridorSquare N α t).right)
    (he : e.x = (corridorSquare (2 * N) α t).left)
    (hf : f.x = (corridorSquare (2 * N) α t).right)
    (hc : c.y = (crossScaleBridge N α t).bottom)
    (hd : d.y = (crossScaleBridge N α t).top)
    (hl : ∀ p ∈ left.walk.support, (corridorSquare N α t).Contains p)
    (hm : ∀ p ∈ bridge.walk.support, (crossScaleBridge N α t).Contains p)
    (hr : ∀ p ∈ right.walk.support, (corridorSquare (2 * N) α t).Contains p) :
    ∃ joined : CorridorSafeWalk a f, ∀ p ∈ joined.walk.support,
      p ∈ left.walk.support ∨ p ∈ bridge.walk.support ∨ p ∈ right.walk.support := by
  have hwidth : (crossScaleBridge N α t).left < (crossScaleBridge N α t).right := by
    dsimp [crossScaleBridge, corridorSquare]
    omega
  obtain ⟨p, hpl, hpm⟩ := (corridorSquare N α t).bridge_crossing_intersects
    (crossScaleBridge N α t)
    (by dsimp [corridorSquare]; omega) (by dsimp [corridorSquare]; omega)
    hwidth (by rfl) (by rfl)
    (by dsimp [crossScaleBridge, corridorSquare]; omega)
    (by dsimp [crossScaleBridge, corridorSquare]; omega)
    left.walk bridge.walk ha hb hc hd hl hm
  obtain ⟨q, hqr, hqm⟩ := (corridorSquare (2 * N) α t).bridge_crossing_intersects
    (crossScaleBridge N α t)
    (by dsimp [corridorSquare]; omega) (by dsimp [corridorSquare]; omega)
    hwidth
    (by dsimp [crossScaleBridge, corridorSquare]; omega)
    (by dsimp [crossScaleBridge, corridorSquare]; omega) (by rfl) (by rfl)
    right.walk bridge.walk he hf hc hd hr hm
  exact corridor_safe_three_walk_bridge left bridge right hpl hpm hqm hqr
theorem eventually_crossScale_crossings_connected :
    ∀ᶠ N : ℝ in atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      CrossingProperty (2 * N) α → ∀ t : ℕ, (t : ℝ) = 2 * N →
      ∀ {a b e f : LatticePoint} (left : CorridorSafeWalk a b)
        (right : CorridorSafeWalk e f),
      a.x = (corridorSquare N α t).left → b.x = (corridorSquare N α t).right →
      e.x = (corridorSquare (2 * N) α t).left → f.x = (corridorSquare (2 * N) α t).right →
      (∀ p ∈ left.walk.support, (corridorSquare N α t).Contains p) →
      (∀ p ∈ right.walk.support, (corridorSquare (2 * N) α t).Contains p) →
      ∃ joined : CorridorSafeWalk a f,
        ∀ p ∈ joined.walk.support, directionCorridor (2 * N) α p := by
  have hdouble : Tendsto (fun N : ℝ => 2 * N) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_crossScaleBridge_safe_vertical,
    eventually_dyadic_squareHalfSide_comparison, eventually_squareHalfSide_bounds,
    hdouble.eventually eventually_square_geometry_inputs,
    hdouble.eventually eventually_corridorSquare_contained,
    eventually_large_domain] with N hprod hcomp hside hgeom hcont hdom
  intro α hα havoid t ht a b e f left right ha hb he hf hl hr
  obtain ⟨c, d, hc, hd, w, hw⟩ := hprod α hα havoid t ht
  let bridge : CorridorSafeWalk c d := ⟨w, fun p hp => (hw p hp).2⟩
  have hhalf : squareHalfSide (2 * N) < t := (hgeom.2 α hα t ht.ge).1
  have hh : 0 < squareHalfSide N := by have h := hside.1; omega
  obtain ⟨joined, hj⟩ := crossScaleBridge_connects hh hcomp.1 hhalf
    left bridge right ha hb he hf hc hd hl (fun p hp => (hw p hp).1) hr
  refine ⟨joined, ?_⟩
  intro p hp
  apply (hcont α hα t ht.ge (by linarith [hdom.1]) p ?_).1
  rcases hj p hp with hp | hp | hp
  · exact corridorSquare_subset_double hcomp.1 (hl p hp)
  · exact crossScaleBridge_subset_large hcomp.1 (hw p hp).1
  · exact hr p hp
end
end E1212GlueK.CorridorScale
end AlgebraicCorridorCrossScaleConnection

section AlgebraicCorridorScalePiece
namespace E1212GlueK.CorridorScale
noncomputable section
open Filter
structure CorridorScalePiece (N α : ℝ) (M : ℕ) where
  firstLeft : LatticePoint
  firstRight : LatticePoint
  lastLeft : LatticePoint
  lastRight : LatticePoint
  first : CorridorSafeWalk firstLeft firstRight
  last : CorridorSafeWalk lastLeft lastRight
  first_left : firstLeft.x = (corridorSquare N α M).left
  first_right : firstRight.x = (corridorSquare N α M).right
  last_left : lastLeft.x = (corridorSquare N α (2 * M)).left
  last_right : lastRight.x = (corridorSquare N α (2 * M)).right
  first_contains : ∀ p ∈ first.walk.support, (corridorSquare N α M).Contains p
  last_contains : ∀ p ∈ last.walk.support, (corridorSquare N α (2 * M)).Contains p
  spine : CorridorSafeWalk firstRight lastRight
  spine_corridor : ∀ p ∈ spine.walk.support, directionCorridor N α p
theorem eventually_scalePiece_exists :
    ∀ᶠ N : ℝ in atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      CrossingProperty N α → ∀ M : ℕ, (M : ℝ) = N →
        Nonempty (CorridorScalePiece N α M) := by
  filter_upwards [eventually_heightGrid_safe_chain, eventually_squareHalfSide_bounds]
    with N hchain hside
  intro α hα havoid M hM
  obtain ⟨a, b, crossing, ha, hb, hc, hpaths⟩ := hchain α hα havoid M hM
  let k := heightGridLast M (squareStep N)
  have hk : heightGrid M (squareStep N) k = 2 * M :=
    heightGrid_last M (squareStep N) hside.2.2
  obtain ⟨path, hp⟩ := hpaths k
  exact ⟨{
    firstLeft := a 0
    firstRight := b 0
    lastLeft := a k
    lastRight := b k
    first := crossing 0
    last := crossing k
    first_left := by simpa using ha 0
    first_right := by simpa using hb 0
    last_left := by simpa only [hk] using ha k
    last_right := by simpa only [hk] using hb k
    first_contains := by simpa using hc 0
    last_contains := by simpa only [hk] using hc k
    spine := path
    spine_corridor := hp }⟩
theorem eventually_scalePieces_connect :
    ∀ᶠ N : ℝ in atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      CrossingProperty (2 * N) α → ∀ M : ℕ, (M : ℝ) = N →
      ∀ (small : CorridorScalePiece N α M) (large : CorridorScalePiece (2 * N) α (2 * M)),
      ∃ v : CorridorSafeWalk small.firstRight large.firstRight,
        ∀ p ∈ v.walk.support, directionCorridor N α p ∨ directionCorridor (2 * N) α p := by
  filter_upwards [eventually_crossScale_crossings_connected,
    eventually_corridorSquare_contained, eventually_large_domain] with N hconnect hcont hdom
  intro α hα havoid M hM small large
  have ht : ((2 * M : ℕ) : ℝ) = 2 * N := by simp [hM]
  obtain ⟨bridge, hb⟩ := hconnect α hα havoid (2 * M) ht small.last large.first
    small.last_left small.last_right large.first_left large.first_right
    small.last_contains large.first_contains
  let w := (small.spine.walk.append small.last.walk.reverse).append bridge.walk
  have hmem : ∀ p ∈ w.support,
      p ∈ small.spine.walk.support ∨ p ∈ small.last.walk.support ∨ p ∈ bridge.walk.support := by
    intro p hp
    simp only [w, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp
    tauto
  have hsafe : ∀ p ∈ w.support, SafePoint p := by
    intro p hp
    rcases hmem p hp with hp | hp | hp
    · exact small.spine.safe p hp
    · exact small.last.safe p hp
    · exact bridge.safe p hp
  refine ⟨⟨w, hsafe⟩, ?_⟩
  intro p hp
  rcases hmem p hp with hp | hp | hp
  · exact Or.inl (small.spine_corridor p hp)
  · exact Or.inl ((hcont α hα (2 * M) (by linarith [hdom.1]) ht.le p
      (small.last_contains p hp)).1)
  · exact Or.inr (hb p hp)
end
end E1212GlueK.CorridorScale
end AlgebraicCorridorScalePiece

section AlgebraicCorridorDyadicChain
namespace E1212GlueK.CorridorScale
noncomputable section
open Filter
theorem eventually_scalePieces_connect_next :
    ∀ᶠ N : ℝ in atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      ∀ N' : ℝ, N' = 2 * N → CrossingProperty N' α →
      ∀ M M' : ℕ, (M : ℝ) = N → M' = 2 * M →
      ∀ (small : CorridorScalePiece N α M) (large : CorridorScalePiece N' α M'),
      ∃ v : CorridorSafeWalk small.firstRight large.firstRight,
        ∀ p ∈ v.walk.support, directionCorridor N α p ∨ directionCorridor N' α p := by
  filter_upwards [eventually_scalePieces_connect] with N h
  intro α hα N' hN' havoid M M' hM hM' small large
  subst N'
  subst M'
  exact h α hα havoid M hM small large
structure CorridorDyadicChain (α : ℝ) where
  base : ℕ
  endpoint : ℕ → LatticePoint
  segment : ∀ n, CorridorSafeWalk (endpoint n) (endpoint (n + 1))
  segment_corridor : ∀ n p, p ∈ (segment n).walk.support →
    directionCorridor (dyadicScale (base + n)) α p ∨
    directionCorridor (dyadicScale (base + (n + 1))) α p
  endpoint_lower : ∀ n, dyadicScale (base + n) ≤ ((endpoint n).x : ℝ)
theorem exists_corridorDyadicChain {α : ℝ}
    (hα : α ∈ algebraicCorridorSlopeInterval)
    (havoid : ∀ᶠ j : ℕ in atTop, CrossingProperty (dyadicScale j) α) :
    Nonempty (CorridorDyadicChain α) := by
  have hdyadic : Tendsto dyadicScale atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    ((hdyadic.eventually eventually_scalePiece_exists).and
      ((hdyadic.eventually eventually_scalePieces_connect_next).and havoid))
  have hcast (n : ℕ) : ((2 ^ (J + n) : ℕ) : ℝ) = dyadicScale (J + n) := by
    simp [dyadicScale]
  let piece (n : ℕ) : CorridorScalePiece (dyadicScale (J + n)) α (2 ^ (J + n)) :=
    Classical.choice ((hJ (J + n) (by omega)).1 α hα
      (hJ (J + n) (by omega)).2.2 (2 ^ (J + n)) (hcast n))
  have hnextR (n : ℕ) : dyadicScale (J + (n + 1)) = 2 * dyadicScale (J + n) := by
    simp only [dyadicScale, ← Nat.add_assoc, pow_succ]
    ring
  have hnextN (n : ℕ) : (2 : ℕ) ^ (J + (n + 1)) = 2 * 2 ^ (J + n) := by
    simp only [← Nat.add_assoc, pow_succ]
    omega
  have hsegments (n : ℕ) :
      ∃ v : CorridorSafeWalk (piece n).firstRight (piece (n + 1)).firstRight,
      ∀ p ∈ v.walk.support,
        directionCorridor (dyadicScale (J + n)) α p ∨
        directionCorridor (dyadicScale (J + (n + 1))) α p := by
    exact (hJ (J + n) (by omega)).2.1 α hα _ (hnextR n)
      (hJ (J + (n + 1)) (by omega)).2.2 _ _ (hcast n) (hnextN n)
      (piece n) (piece (n + 1))
  choose segment hsegment using hsegments
  refine ⟨⟨J, fun n => (piece n).firstRight, segment, hsegment, ?_⟩⟩
  intro n
  have hαone : (1 : ℝ) ≤ α := by
    have h : (4 / 3 : ℝ) < α := hα.1
    linarith
  have hc : 2 ^ (J + n) ≤ squareCenter α (2 ^ (J + n)) := Nat.le_floor (by
    have h := mul_le_mul_of_nonneg_right hαone
      (show (0 : ℝ) ≤ ((2 ^ (J + n) : ℕ) : ℝ) by positivity)
    simpa using h)
  rw [(piece n).first_right]
  change dyadicScale (J + n) ≤
    ((squareCenter α (2 ^ (J + n)) + squareHalfSide (dyadicScale (J + n)) : ℕ) : ℝ)
  rw [← hcast n]
  exact_mod_cast hc.trans (Nat.le_add_right _ _)
end
end E1212GlueK.CorridorScale
end AlgebraicCorridorDyadicChain

section AlgebraicCorridorOriginalClose
namespace E1212GlueK.CorridorScale
noncomputable section
open Filter MeasureTheory
theorem CorridorDyadicChain.scale_tendsto {α : ℝ} (chain : CorridorDyadicChain α) :
    Tendsto (fun n => dyadicScale (chain.base + n)) atTop atTop := by
  have hshift : Tendsto (fun n : ℕ => chain.base + n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b, fun n hn => by omega⟩
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hshift
theorem CorridorDyadicChain.original_close {α : ℝ} (chain : CorridorDyadicChain α) :
    Erdos1212FullClose := by
  apply arbitrarily_far_safe_reachable_of_corridor_chain (chain.endpoint 0)
    chain.endpoint rfl chain.segment
  · exact (chain.segment 0).safe _ (chain.segment 0).walk.start_mem_support
  · intro bound
    obtain ⟨n, hn⟩ := (chain.scale_tendsto.eventually_ge_atTop (bound : ℝ)).exists
    refine ⟨n, Or.inl ?_⟩
    exact_mod_cast hn.trans (chain.endpoint_lower n)
theorem erdos1212_fullClose_of_crossings {α : ℝ} (hα : α ∈ algebraicCorridorSlopeInterval)
    (hcross : ∀ᶠ j : ℕ in atTop, CrossingProperty (dyadicScale j) α) :
    Erdos1212FullClose :=
  (exists_corridorDyadicChain hα hcross).some.original_close
end
end E1212GlueK.CorridorScale
end AlgebraicCorridorOriginalClose

section E1212Glue
namespace E1212GlueK
theorem composite_of_not_prime {n : ℕ} (h1 : 1 < n) (hp : ¬ n.Prime) : Composite n := by
  refine ⟨n.minFac, n / n.minFac, (Nat.minFac_prime (by omega)).one_lt, ?_,
    (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm⟩
  have hlt : n.minFac < n := (Nat.not_prime_iff_minFac_lt (by omega)).mp hp
  by_contra h
  push_neg at h
  have h1' := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have h2 : n.minFac * (n / n.minFac) ≤ n.minFac * 1 := Nat.mul_le_mul_left _ h
  omega
theorem not_prime_of_composite' {n : ℕ} (h : Composite n) : ¬ n.Prime := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact Nat.not_prime_mul (by omega) (by omega)
theorem safe_iff_good (p : LatticePoint) : SafePoint p ↔
    (Nat.gcd p.x p.y = 1 ∧ 1 < min p.x p.y ∧ (¬ p.x.Prime ∨ ¬ p.y.Prime)) := by
  constructor
  · rintro ⟨hx, hy, hv, hc⟩
    refine ⟨hv, lt_min hx hy, ?_⟩
    rcases hc with hc | hc
    · exact Or.inl (not_prime_of_composite' hc)
    · exact Or.inr (not_prime_of_composite' hc)
  · rintro ⟨hv, hm, hc⟩
    have hx : 1 < p.x := (lt_min_iff.mp hm).1
    have hy : 1 < p.y := (lt_min_iff.mp hm).2
    refine ⟨hx, hy, hv, ?_⟩
    rcases hc with hc | hc
    · exact Or.inl (composite_of_not_prime hx hc)
    · exact Or.inr (composite_of_not_prime hy hc)
def G4 : SimpleGraph (ℕ × ℕ) := SimpleGraph.fromRel fun p q : ℕ × ℕ =>
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))
def toG4 : latticeGraph →g G4 where
  toFun p := (p.x, p.y)
  map_rel' := by
    intro p q h
    change Adjacent p q at h
    unfold Adjacent at h
    simp only [G4, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq]
    omega
def ofG4 : G4 →g latticeGraph where
  toFun p := ⟨p.1, p.2⟩
  map_rel' := by
    intro p q h
    simp only [G4, SimpleGraph.fromRel_adj, ne_eq, Prod.ext_iff] at h
    change Adjacent _ _
    unfold Adjacent
    dsimp only
    omega
@[simp] theorem toG4_apply (p : LatticePoint) : toG4 p = (p.x, p.y) := rfl
@[simp] theorem ofG4_apply (p : ℕ × ℕ) : ofG4 p = ⟨p.1, p.2⟩ := rfl
theorem mem_support_map_toG4 {a b : LatticePoint} (w : latticeGraph.Walk a b) (p : ℕ × ℕ)
    (hp : p ∈ (w.map toG4).support) : ∃ q ∈ w.support, (q.x, q.y) = p := by
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hp
  exact hp
theorem mem_support_map_ofG4 {a b : ℕ × ℕ} (w : G4.Walk a b) (p : LatticePoint)
    (hp : p ∈ (w.map ofG4).support) : ∃ q ∈ w.support, (⟨q.1, q.2⟩ : LatticePoint) = p := by
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hp
  exact hp
theorem horizontal_to_G4 (R : CorridorRectangle) (h : R.SafeHorizontalCrossing) :
    ∃ (u v : ℕ × ℕ) (w : G4.Walk u v), u.1 = R.left ∧ v.1 = R.right ∧ ∀ p ∈ w.support,
      (R.left ≤ p.1 ∧ p.1 ≤ R.right ∧ R.bottom ≤ p.2 ∧ p.2 ≤ R.top) ∧
      (Nat.gcd p.1 p.2 = 1 ∧ 1 < min p.1 p.2 ∧ (¬ p.1.Prime ∨ ¬ p.2.Prime)) := by
  obtain ⟨a, c, ha, hc, w, hw⟩ := h
  refine ⟨toG4 a, toG4 c, w.map toG4, ha, hc, ?_⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_support_map_toG4 w p hp
  obtain ⟨hr, hs⟩ := hw q hq
  exact ⟨hr, (safe_iff_good q).mp hs⟩
theorem horizontal_of_G4 (R : CorridorRectangle)
    (h : ∃ (u v : ℕ × ℕ) (w : G4.Walk u v), u.1 = R.left ∧ v.1 = R.right ∧ ∀ p ∈ w.support,
      (R.left ≤ p.1 ∧ p.1 ≤ R.right ∧ R.bottom ≤ p.2 ∧ p.2 ≤ R.top) ∧
      (Nat.gcd p.1 p.2 = 1 ∧ 1 < min p.1 p.2 ∧ (¬ p.1.Prime ∨ ¬ p.2.Prime))) :
    R.SafeHorizontalCrossing := by
  obtain ⟨u, v, w, hu, hv, hw⟩ := h
  refine ⟨ofG4 u, ofG4 v, hu, hv, w.map ofG4, ?_⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_support_map_ofG4 w p hp
  obtain ⟨hr, hg⟩ := hw q hq
  exact ⟨hr, (safe_iff_good _).mpr hg⟩
end E1212GlueK
end E1212Glue

section E1212GlueV
namespace E1212GlueK
theorem vertical_to_G4 (R : CorridorRectangle) (h : R.SafeVerticalCrossing) :
    ∃ (u v : ℕ × ℕ) (w : G4.Walk u v), u.2 = R.bottom ∧ v.2 = R.top ∧ ∀ p ∈ w.support,
      (R.left ≤ p.1 ∧ p.1 ≤ R.right ∧ R.bottom ≤ p.2 ∧ p.2 ≤ R.top) ∧
      (Nat.gcd p.1 p.2 = 1 ∧ 1 < min p.1 p.2 ∧ (¬ p.1.Prime ∨ ¬ p.2.Prime)) := by
  obtain ⟨a, c, ha, hc, w, hw⟩ := h
  refine ⟨toG4 a, toG4 c, w.map toG4, ha, hc, ?_⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_support_map_toG4 w p hp
  obtain ⟨hr, hs⟩ := hw q hq
  exact ⟨hr, (safe_iff_good q).mp hs⟩
theorem vertical_of_G4 (R : CorridorRectangle)
    (h : ∃ (u v : ℕ × ℕ) (w : G4.Walk u v), u.2 = R.bottom ∧ v.2 = R.top ∧ ∀ p ∈ w.support,
      (R.left ≤ p.1 ∧ p.1 ≤ R.right ∧ R.bottom ≤ p.2 ∧ p.2 ≤ R.top) ∧
      (Nat.gcd p.1 p.2 = 1 ∧ 1 < min p.1 p.2 ∧ (¬ p.1.Prime ∨ ¬ p.2.Prime))) :
    R.SafeVerticalCrossing := by
  obtain ⟨u, v, w, hu, hv, hw⟩ := h
  refine ⟨ofG4 u, ofG4 v, hu, hv, w.map ofG4, ?_⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_support_map_ofG4 w p hp
  obtain ⟨hr, hg⟩ := hw q hq
  exact ⟨hr, (safe_iff_good _).mpr hg⟩
end E1212GlueK
end E1212GlueV

section MainFinal
namespace E1212GlueK.E1212Final
open E1212GlueK
theorem not_prime_of_composite {n : ℕ} (h : Composite n) : ¬ n.Prime := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact Nat.not_prime_mul (by omega) (by omega)
theorem good_of_safe {p : LatticePoint} (h : SafePoint p) :
    Nat.gcd p.x p.y = 1 ∧ 1 < min p.x p.y ∧ (¬ p.x.Prime ∨ ¬ p.y.Prime) := by
  obtain ⟨hx, hy, hv, hc⟩ := h
  refine ⟨hv, lt_min hx hy, ?_⟩
  rcases hc with hc | hc
  · exact Or.inl (not_prime_of_composite hc)
  · exact Or.inr (not_prime_of_composite hc)
theorem adj_of_adjacent {p q : LatticePoint} (h : Adjacent p q) :
    ((p.x, p.y).1 = (q.x, q.y).1 ∧
        ((p.x, p.y).2 + 1 = (q.x, q.y).2 ∨ (q.x, q.y).2 + 1 = (p.x, p.y).2)) ∨
      ((p.x, p.y).2 = (q.x, q.y).2 ∧
        ((p.x, p.y).1 + 1 = (q.x, q.y).1 ∨ (q.x, q.y).1 + 1 = (p.x, p.y).1)) := by
  dsimp only
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2.symm, Or.inl h1.symm⟩
  · exact Or.inr ⟨h2.symm, Or.inr h1.symm⟩
  · exact Or.inl ⟨h2.symm, Or.inl h1.symm⟩
  · exact Or.inl ⟨h2.symm, Or.inr h1.symm⟩
theorem infinite_component_of_fullClose (h : Erdos1212FullClose) :
    ∃ v : ℕ × ℕ,
      (Nat.gcd v.1 v.2 = 1 ∧ 1 < min v.1 v.2 ∧ (¬ v.1.Prime ∨ ¬ v.2.Prime)) ∧
      Set.Infinite {w : ℕ × ℕ | Relation.ReflTransGen
        (fun a b : ℕ × ℕ =>
          (Nat.gcd a.1 a.2 = 1 ∧ 1 < min a.1 a.2 ∧ (¬ a.1.Prime ∨ ¬ a.2.Prime)) ∧
          (Nat.gcd b.1 b.2 = 1 ∧ 1 < min b.1 b.2 ∧ (¬ b.1.Prime ∨ ¬ b.2.Prime)) ∧
          ((a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
            (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)))) v w} := by
  obtain ⟨P, hsafe, hadj, hfar⟩ := h
  refine ⟨((P 0).x, (P 0).y), good_of_safe (hsafe 0), ?_⟩
  have hmem : ∀ t, Relation.ReflTransGen
      (fun a b : ℕ × ℕ =>
        (Nat.gcd a.1 a.2 = 1 ∧ 1 < min a.1 a.2 ∧ (¬ a.1.Prime ∨ ¬ a.2.Prime)) ∧
        (Nat.gcd b.1 b.2 = 1 ∧ 1 < min b.1 b.2 ∧ (¬ b.1.Prime ∨ ¬ b.2.Prime)) ∧
        ((a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
          (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))))
      ((P 0).x, (P 0).y) ((P t).x, (P t).y) := by
    intro t
    induction t with
    | zero => exact Relation.ReflTransGen.refl
    | succ t ih =>
      exact ih.tail ⟨good_of_safe (hsafe t), good_of_safe (hsafe (t + 1)),
        adj_of_adjacent (hadj t)⟩
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨t, ht⟩ := hfar (max M.1 M.2 + 1)
  have hle : ((P t).x, (P t).y) ≤ M := hM (hmem t)
  have hx : (P t).x ≤ M.1 := hle.1
  have hy : (P t).y ≤ M.2 := hle.2
  rcases ht with ht | ht <;> omega
end E1212GlueK.E1212Final
end MainFinal

section E1212ProofGlue
namespace E1212GlueK
open Filter CorridorScale
theorem h3_proof : OMA.R_erdos_1212_R1_H1_R1.H3 := by
  intro α hα h
  apply E1212Final.infinite_component_of_fullClose
  apply erdos1212_fullClose_of_crossings hα
  filter_upwards [h] with j hj
  intro R hcorr
  obtain ⟨hh, hv⟩ := hj R.left R.right R.bottom R.top R.horizontal R.vertical
    (fun x y h1 h2 h3 h4 => hcorr ⟨x, y⟩ ⟨h1, h2, h3, h4⟩)
  exact ⟨fun hlt hs => horizontal_of_G4 R (hh hlt hs),
    fun hlt hs => vertical_of_G4 R (hv hlt hs)⟩
end E1212GlueK
end E1212ProofGlue


theorem OMA.solution : OMA.R_erdos_1212_R1_H1_R1.H3 := E1212GlueK.h3_proof

