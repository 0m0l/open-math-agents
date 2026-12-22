import OMAReductions.R_erdos_1212_R1_H1_R1
import Mathlib

/-!
# Step erdos-1212.R1.H1.R1.H1: horizontal crossings of corridor rectangles

Let `α` avoid small polynomials at the dyadic scale `N`, and let `R` be a corridor rectangle
of height at least `N^{9/10}` with no left-right crossing by good points. By planar duality
(boundary trace of the finite component reachable from the left side) a king-move path of bad
points crosses `R` from bottom to top. Inside a band of `~ (log N)^2` consecutive rows it
meets `C(d+2,2)-1` rough composite rows (a sieve count, our elementary Mertens bounds), and
near each crossing point there are composite support columns coprime to the band (our own
two-sided Bonferroni sieve). The bad points at the rows lie near the corridor ray, and
interpolation through them (a maximal minor of the monomial matrix) gives a nonzero integer
polynomial of degree `≤ ⌈4000 L⌉` and height `≤ ⌈exp L^6⌉` vanishing at a corridor point,
contradicting the avoidance. Ported and restructured from Alex Chengyu Li, Infinite paths in
the composite-restricted visible lattice (2026), doi:10.5281/zenodo.22448686, Lean code
Apache-2.0; the support columns and the prime bounds are our own.
-/

section Target
namespace E1212CrossK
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
end E1212CrossK
end Target

section AlgebraicCorridorSupport
namespace E1212CrossK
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
end E1212CrossK
end AlgebraicCorridorSupport

section PathExtraction
namespace E1212CrossK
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
end E1212CrossK
end PathExtraction

section E1212Star
namespace E1212CrossK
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
end E1212CrossK
end E1212Star

section AlgebraicCorridorLocalizedCrossing
namespace E1212CrossK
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
end E1212CrossK
end AlgebraicCorridorLocalizedCrossing

section FinitePrefixCertificate
namespace E1212CrossK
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
end E1212CrossK
end FinitePrefixCertificate

section FiniteReachability
namespace E1212CrossK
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
end E1212CrossK
end FiniteReachability

section AlgebraicCorridorRectangleReachability
namespace E1212CrossK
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
end E1212CrossK
end AlgebraicCorridorRectangleReachability

section ConcreteSafeGraph
namespace E1212CrossK
def InteriorVisible (p : LatticePoint) : Prop :=
  1 < p.x ∧ 1 < p.y ∧ Visible p
def PrimePair (p : LatticePoint) : Prop :=
  Nat.Prime p.x ∧ Nat.Prime p.y
theorem composite_iff_not_prime_of_one_lt {n : Nat} (hn : 1 < n) :
    Composite n ↔ ¬ Nat.Prime n := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact Nat.not_prime_mul (by omega) (by omega)
  · intro hnprime
    obtain ⟨a, b, ha, hb, hab⟩ :=
      (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hnprime
    refine ⟨a, b, ?_, ?_, hab.symm⟩ <;> nlinarith
theorem safePoint_iff_interiorVisible_not_primePair (p : LatticePoint) :
    SafePoint p ↔ InteriorVisible p ∧ ¬ PrimePair p := by
  constructor
  · rintro ⟨hx, hy, hvis, hcomposite⟩
    refine ⟨⟨hx, hy, hvis⟩, ?_⟩
    rintro ⟨hpx, hpy⟩
    rcases hcomposite with hxcomp | hycomp
    · exact (composite_iff_not_prime_of_one_lt hx).mp hxcomp hpx
    · exact (composite_iff_not_prime_of_one_lt hy).mp hycomp hpy
  · rintro ⟨⟨hx, hy, hvis⟩, hnprimePair⟩
    refine ⟨hx, hy, hvis, ?_⟩
    by_cases hpx : Nat.Prime p.x
    · right
      apply (composite_iff_not_prime_of_one_lt hy).mpr
      intro hpy
      exact hnprimePair ⟨hpx, hpy⟩
    · left
      exact (composite_iff_not_prime_of_one_lt hx).mpr hpx
def ArbitrarilyFarInteriorVisibleReachable (start : LatticePoint) : Prop :=
  ∀ bound, ∃ finish : LatticePoint,
    (bound ≤ finish.x ∨ bound ≤ finish.y) ∧
    ∃ walk : latticeGraph.Walk start finish,
      ∀ p, p ∈ walk.support → InteriorVisible p
theorem exists_primePair_on_fullVisible_escape
    (start : LatticePoint)
    (hvisible : ArbitrarilyFarInteriorVisibleReachable start)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    ∃ bound finish,
      (bound ≤ finish.x ∨ bound ≤ finish.y) ∧
      ∃ walk : latticeGraph.Walk start finish,
        walk.IsPath ∧
        (∀ p, p ∈ walk.support → InteriorVisible p) ∧
        ∃ p, p ∈ walk.support ∧ PrimePair p := by
  classical
  rw [ArbitrarilyFarSafeReachable] at hbounded
  push Not at hbounded
  obtain ⟨bound, hbound⟩ := hbounded
  obtain ⟨finish, hfar, rawWalk, hrawVisible⟩ := hvisible bound
  let walk : latticeGraph.Walk start finish := rawWalk.toPath
  have hwalkPath : walk.IsPath := rawWalk.toPath.property
  have hwalkSupport : walk.support ⊆ rawWalk.support :=
    rawWalk.support_toPath_subset
  have hwalkVisible : ∀ p, p ∈ walk.support → InteriorVisible p := by
    intro p hp
    exact hrawVisible p (hwalkSupport hp)
  refine ⟨bound, finish, hfar, walk, hwalkPath, hwalkVisible, ?_⟩
  obtain ⟨p, hp, hpUnsafe⟩ := hbound finish hfar walk
  refine ⟨p, hp, ?_⟩
  by_contra hpNotPrimePair
  exact hpUnsafe <|
    (safePoint_iff_interiorVisible_not_primePair p).mpr
      ⟨hwalkVisible p hp, hpNotPrimePair⟩
theorem exists_first_primePair_on_fullVisible_escape
    (start : LatticePoint)
    (hvisible : ArbitrarilyFarInteriorVisibleReachable start)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    ∃ bound finish,
      (bound ≤ finish.x ∨ bound ≤ finish.y) ∧
      ∃ walk : latticeGraph.Walk start finish,
        walk.IsPath ∧
        ∃ first,
          first ≤ walk.length ∧
          PrimePair (walk.getVert first) ∧
          ∀ s < first, SafePoint (walk.getVert s) := by
  classical
  obtain ⟨bound, finish, hfar, walk, hwalkPath,
      hwalkVisible, p, hp, hpPrimePair⟩ :=
    exists_primePair_on_fullVisible_escape start hvisible hbounded
  have hpUnsafe : ¬ SafePoint p := by
    intro hpSafe
    exact (safePoint_iff_interiorVisible_not_primePair p).mp hpSafe |>.2 hpPrimePair
  obtain ⟨index, hindexPoint, hindexLength⟩ :=
    SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hp
  have hexists :
      ∃ index, index ≤ walk.length ∧ ¬ SafePoint (walk.getVert index) :=
    ⟨index, hindexLength, hindexPoint.symm ▸ hpUnsafe⟩
  let first := Nat.find hexists
  have hfirst := Nat.find_spec hexists
  refine ⟨bound, finish, hfar, walk, hwalkPath, first, hfirst.1, ?_, ?_⟩
  · have hfirstVisible : InteriorVisible (walk.getVert first) := by
      exact hwalkVisible _ (walk.getVert_mem_support first)
    by_contra hnotPrimePair
    exact hfirst.2 <|
      (safePoint_iff_interiorVisible_not_primePair _).mpr
        ⟨hfirstVisible, hnotPrimePair⟩
  · intro s hs
    by_contra hsUnsafe
    have hsLength : s ≤ walk.length := hs.le.trans hfirst.1
    exact Nat.find_min hexists hs ⟨hsLength, hsUnsafe⟩
end E1212CrossK
end ConcreteSafeGraph

section ConcreteComponentBoundary
namespace E1212CrossK
def SafeReachableFrom (start finish : LatticePoint) : Prop :=
  ∃ walk : latticeGraph.Walk start finish,
    ∀ p, p ∈ walk.support → SafePoint p
def safeComponent (start : LatticePoint) : Set LatticePoint :=
  {finish | SafeReachableFrom start finish}
def safeComponentFrontier (start : LatticePoint) : Set LatticePoint :=
  {q | q ∉ safeComponent start ∧
    ∃ p ∈ safeComponent start, Adjacent p q}
def latticeBox (bound : Nat) : Finset LatticePoint :=
  ((Finset.range bound) ×ˢ (Finset.range bound)).image
    (fun coordinates ↦
      ({ x := coordinates.1, y := coordinates.2 } : LatticePoint))
@[simp] theorem mem_latticeBox {bound : Nat} {p : LatticePoint} :
    p ∈ latticeBox bound ↔ p.x < bound ∧ p.y < bound := by
  constructor
  · intro hp
    simp only [latticeBox, Finset.mem_image, Finset.mem_product,
      Finset.mem_range] at hp
    obtain ⟨coordinates, ⟨hx, hy⟩, hcoordinates⟩ := hp
    have hpairs : (coordinates.1, coordinates.2) = (p.x, p.y) := by
      exact congrArg (fun q : LatticePoint ↦ (q.x, q.y)) hcoordinates
    have hxEq : coordinates.1 = p.x := congrArg Prod.fst hpairs
    have hyEq : coordinates.2 = p.y := congrArg Prod.snd hpairs
    exact ⟨hxEq ▸ hx, hyEq ▸ hy⟩
  · rintro ⟨hx, hy⟩
    simp only [latticeBox, Finset.mem_image, Finset.mem_product,
      Finset.mem_range]
    exact ⟨(p.x, p.y), ⟨hx, hy⟩, rfl⟩
theorem safeComponent_finite_of_not_arbitrarilyFar
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    (safeComponent start).Finite := by
  classical
  rw [ArbitrarilyFarSafeReachable] at hbounded
  push Not at hbounded
  obtain ⟨bound, hbound⟩ := hbounded
  refine (latticeBox bound).finite_toSet.subset ?_
  intro finish hfinish
  obtain ⟨walk, hwalkSafe⟩ := hfinish
  have hnotFar : ¬ (bound ≤ finish.x ∨ bound ≤ finish.y) := by
    intro hfar
    obtain ⟨p, hp, hpUnsafe⟩ := hbound finish hfar walk
    exact hpUnsafe (hwalkSafe p hp)
  have hx : finish.x < bound := by
    exact Nat.lt_of_not_ge (fun hx ↦ hnotFar (Or.inl hx))
  have hy : finish.y < bound := by
    exact Nat.lt_of_not_ge (fun hy ↦ hnotFar (Or.inr hy))
  simpa using And.intro hx hy
theorem safePoint_of_mem_safeComponent
    {start finish : LatticePoint} (hfinish : finish ∈ safeComponent start) :
    SafePoint finish := by
  obtain ⟨walk, hwalkSafe⟩ := hfinish
  have hfinishSupport : finish ∈ walk.support := by
    simpa using walk.getVert_mem_support walk.length
  exact hwalkSafe finish hfinishSupport
noncomputable def finiteSafeComponent
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) : Finset LatticePoint :=
  (safeComponent_finite_of_not_arbitrarilyFar start hbounded).toFinset
@[simp] theorem mem_finiteSafeComponent
    {start finish : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start} :
    finish ∈ finiteSafeComponent start hbounded ↔
      finish ∈ safeComponent start := by
  simp [finiteSafeComponent]
def gridNeighbours (p : LatticePoint) : Finset LatticePoint :=
  Finset.univ.image (gridStep p)
noncomputable def finiteSafeComponentFrontier
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) : Finset LatticePoint :=
  let component := finiteSafeComponent start hbounded
  (component.biUnion gridNeighbours).filter fun q ↦ q ∉ component
@[simp] theorem mem_gridNeighbours_of_safe {p q : LatticePoint}
    (hp : SafePoint p) :
    q ∈ gridNeighbours p ↔ Adjacent p q := by
  constructor
  · intro hq
    simp only [gridNeighbours, Finset.mem_image, Finset.mem_univ, true_and] at hq
    obtain ⟨direction, hdirection⟩ := hq
    rw [← hdirection]
    exact adjacent_gridStep p direction hp
  · intro hpq
    obtain ⟨direction, hdirection⟩ := exists_gridDirection_of_adjacent hpq
    simp only [gridNeighbours, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨direction, hdirection⟩
@[simp] theorem mem_finiteSafeComponentFrontier
    {start q : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start} :
    q ∈ finiteSafeComponentFrontier start hbounded ↔
      q ∈ safeComponentFrontier start := by
  classical
  simp only [finiteSafeComponentFrontier, Finset.mem_filter,
    Finset.mem_biUnion, mem_finiteSafeComponent]
  constructor
  · rintro ⟨⟨p, hpComponent, hqNeighbour⟩, hqOutside⟩
    exact ⟨hqOutside, p, hpComponent,
      (mem_gridNeighbours_of_safe (safePoint_of_mem_safeComponent hpComponent)).mp
        hqNeighbour⟩
  · rintro ⟨hqOutside, p, hpComponent, hpq⟩
    exact ⟨⟨p, hpComponent,
      (mem_gridNeighbours_of_safe (safePoint_of_mem_safeComponent hpComponent)).mpr
        hpq⟩, hqOutside⟩
theorem safeComponentFrontier_not_safe
    {start q : LatticePoint} (hq : q ∈ safeComponentFrontier start) :
    ¬ SafePoint q := by
  rintro hqSafe
  rcases hq with ⟨hqOutside, p, hpComponent, hpq⟩
  obtain ⟨walk, hwalkSafe⟩ := hpComponent
  apply hqOutside
  refine ⟨walk.concat hpq, ?_⟩
  intro r hr
  rw [SimpleGraph.Walk.support_concat] at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact hwalkSafe r hr
  · have hrq : r = q := by simpa using hr
    simpa [hrq] using hqSafe
theorem primePair_of_mem_safeComponentFrontier_of_interiorVisible
    {start q : LatticePoint}
    (hq : q ∈ safeComponentFrontier start)
    (hvisible : InteriorVisible q) :
    PrimePair q := by
  by_contra hnotPrimePair
  exact safeComponentFrontier_not_safe hq <|
    (safePoint_iff_interiorVisible_not_primePair q).mpr
      ⟨hvisible, hnotPrimePair⟩
theorem primePair_not_mem_safeComponent
    {start q : LatticePoint} (hq : PrimePair q) :
    q ∉ safeComponent start := by
  rintro ⟨walk, hwalkSafe⟩
  have hqSupport : q ∈ walk.support := by
    simpa using walk.getVert_mem_support walk.length
  have hqSafe := hwalkSafe q hqSupport
  exact (safePoint_iff_interiorVisible_not_primePair q).mp hqSafe |>.2 hq
theorem exists_primePair_on_safeComponentFrontier
    (start : LatticePoint)
    (hstart : SafePoint start)
    (hvisible : ArbitrarilyFarInteriorVisibleReachable start)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    ∃ q, q ∈ safeComponentFrontier start ∧ PrimePair q := by
  classical
  obtain ⟨_bound, _finish, _hfar, walk, _hwalkPath, first,
      hfirstLength, hfirstPrime, hbeforeSafe⟩ :=
    exists_first_primePair_on_fullVisible_escape start hvisible hbounded
  have hfirstPositive : 0 < first := by
    by_contra hnotPositive
    have hfirstZero : first = 0 := by omega
    have hstartPrime : PrimePair start := by
      simpa [hfirstZero] using hfirstPrime
    exact (safePoint_iff_interiorVisible_not_primePair start).mp hstart |>.2
      hstartPrime
  let predecessor := walk.getVert (first - 1)
  let q := walk.getVert first
  have hpredecessorReachable : predecessor ∈ safeComponent start := by
    let initialWalk : latticeGraph.Walk start predecessor :=
      walk.take (first - 1)
    have hinitialSafe : ∀ p, p ∈ initialWalk.support → SafePoint p := by
      intro p hp
      obtain ⟨index, hindexPoint, hindexLength⟩ :=
        SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hp
      have hinitialLength : initialWalk.length = first - 1 := by
        simpa [initialWalk, SimpleGraph.Walk.take_length,
          Nat.min_eq_left (by omega : first - 1 ≤ walk.length)]
      have hindexBefore : index < first := by
        rw [hinitialLength] at hindexLength
        omega
      have hindexLe : index ≤ first - 1 := by omega
      have hindexPointOriginal : walk.getVert index = p := by
        rw [← hindexPoint]
        simp [initialWalk, SimpleGraph.Walk.take_getVert,
          Nat.min_eq_right hindexLe]
      rw [← hindexPointOriginal]
      exact hbeforeSafe index hindexBefore
    exact ⟨initialWalk, hinitialSafe⟩
  have hadjacent : Adjacent predecessor q := by
    have hindex : first - 1 < walk.length := by omega
    have hadj := walk.adj_getVert_succ hindex
    have hstep : first - 1 + 1 = first := by omega
    simpa [predecessor, q, hstep] using hadj
  refine ⟨q, ⟨?_, predecessor, hpredecessorReachable, hadjacent⟩, ?_⟩
  · exact primePair_not_mem_safeComponent hfirstPrime
  · exact hfirstPrime
end E1212CrossK
end ConcreteComponentBoundary

section FiniteComponentBoundaryTrace
namespace E1212CrossK
def gridDirectionCCW : GridDirection → GridDirection
  | .east => .north
  | .north => .west
  | .west => .south
  | .south => .east
def gridDirectionCW : GridDirection → GridDirection
  | .east => .south
  | .south => .west
  | .west => .north
  | .north => .east
def gridDirectionOpposite : GridDirection → GridDirection
  | .east => .west
  | .west => .east
  | .north => .south
  | .south => .north
@[simp] theorem gridDirectionCW_ccw (direction : GridDirection) :
    gridDirectionCW (gridDirectionCCW direction) = direction := by
  cases direction <;> rfl
@[simp] theorem gridDirectionCCW_cw (direction : GridDirection) :
    gridDirectionCCW (gridDirectionCW direction) = direction := by
  cases direction <;> rfl
@[simp] theorem gridDirectionOpposite_ccw (direction : GridDirection) :
    gridDirectionOpposite (gridDirectionCCW direction) =
      gridDirectionCW direction := by
  cases direction <;> rfl
noncomputable def finiteSafeBoundaryDarts
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    Finset (LatticePoint × GridDirection) :=
  ((finiteSafeComponent start hbounded) ×ˢ
      (Finset.univ : Finset GridDirection)).filter fun dart ↦
    gridStep dart.1 dart.2 ∉ finiteSafeComponent start hbounded
@[simp] theorem mem_finiteSafeBoundaryDarts
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {dart : LatticePoint × GridDirection} :
    dart ∈ finiteSafeBoundaryDarts start hbounded ↔
      dart.1 ∈ safeComponent start ∧
      gridStep dart.1 dart.2 ∉ safeComponent start := by
  classical
  simp [finiteSafeBoundaryDarts]
def boundaryForwardSide (dart : LatticePoint × GridDirection) :
    LatticePoint :=
  gridStep dart.1 (gridDirectionCCW dart.2)
def boundaryForwardDiagonal (dart : LatticePoint × GridDirection) :
    LatticePoint :=
  gridStep (gridStep dart.1 dart.2) (gridDirectionCCW dart.2)
def boundaryDartSuccessorRaw
    (component : Finset LatticePoint)
    (dart : LatticePoint × GridDirection) :
    LatticePoint × GridDirection :=
  if boundaryForwardDiagonal dart ∈ component then
    (boundaryForwardDiagonal dart, gridDirectionCW dart.2)
  else if boundaryForwardSide dart ∈ component then
    (boundaryForwardSide dart, dart.2)
  else
    (dart.1, gridDirectionCCW dart.2)
def boundaryBackwardSide (dart : LatticePoint × GridDirection) :
    LatticePoint :=
  gridStep dart.1 (gridDirectionCW dart.2)
def boundaryBackwardDiagonal (dart : LatticePoint × GridDirection) :
    LatticePoint :=
  gridStep (gridStep dart.1 dart.2) (gridDirectionCW dart.2)
def boundaryDartPredecessorRaw
    (component : Finset LatticePoint)
    (dart : LatticePoint × GridDirection) :
    LatticePoint × GridDirection :=
  if boundaryBackwardDiagonal dart ∈ component then
    (boundaryBackwardDiagonal dart, gridDirectionCCW dart.2)
  else if boundaryBackwardSide dart ∈ component then
    (boundaryBackwardSide dart, dart.2)
  else
    (dart.1, gridDirectionCW dart.2)
theorem boundaryForwardDiagonal_step_cw
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    gridStep
        (boundaryForwardDiagonal (cell, direction))
        (gridDirectionCW direction) =
      gridStep cell direction := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    apply LatticePoint.ext <;>
    simp [boundaryForwardDiagonal, gridDirectionCCW,
      gridDirectionCW, gridStep] <;> omega
theorem boundaryForwardSide_step_outward
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    gridStep (boundaryForwardSide (cell, direction)) direction =
      boundaryForwardDiagonal (cell, direction) := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    apply LatticePoint.ext <;>
    simp [boundaryForwardSide, boundaryForwardDiagonal,
      gridDirectionCCW, gridStep] <;> omega
theorem backwardDiagonal_after_concaveSuccessor
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    boundaryBackwardDiagonal
        (boundaryForwardDiagonal (cell, direction),
          gridDirectionCW direction) = cell := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    apply LatticePoint.ext <;>
    simp [boundaryBackwardDiagonal, boundaryForwardDiagonal,
      gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
theorem backwardDiagonal_after_straightSuccessor
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    boundaryBackwardDiagonal
        (boundaryForwardSide (cell, direction), direction) =
      gridStep cell direction := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    apply LatticePoint.ext <;>
    simp [boundaryBackwardDiagonal, boundaryForwardSide,
      gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
theorem backwardSide_after_straightSuccessor
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    boundaryBackwardSide
        (boundaryForwardSide (cell, direction), direction) = cell := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    apply LatticePoint.ext <;>
    simp [boundaryBackwardSide, boundaryForwardSide,
      gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
theorem backwardDiagonal_after_convexSuccessor
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    boundaryBackwardDiagonal (cell, gridDirectionCCW direction) =
      boundaryForwardDiagonal (cell, direction) := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    apply LatticePoint.ext <;>
    simp [boundaryBackwardDiagonal, boundaryForwardDiagonal,
      gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
theorem backwardSide_after_convexSuccessor
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    boundaryBackwardSide (cell, gridDirectionCCW direction) =
      gridStep cell direction := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    apply LatticePoint.ext <;>
    simp [boundaryBackwardSide, boundaryForwardSide,
      gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
theorem boundaryDartSuccessorRaw_mem
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {dart : LatticePoint × GridDirection}
    (hdart : dart ∈ finiteSafeBoundaryDarts start hbounded) :
    boundaryDartSuccessorRaw (finiteSafeComponent start hbounded) dart ∈
      finiteSafeBoundaryDarts start hbounded := by
  classical
  have hdata := mem_finiteSafeBoundaryDarts.mp hdart
  have hsafe := safePoint_of_mem_safeComponent hdata.1
  by_cases hdiagonal :
      boundaryForwardDiagonal dart ∈ finiteSafeComponent start hbounded
  · have hdiagonalComponent :
        boundaryForwardDiagonal dart ∈ safeComponent start :=
      mem_finiteSafeComponent.mp hdiagonal
    apply mem_finiteSafeBoundaryDarts.mpr
    refine ⟨?_, ?_⟩
    · simpa [boundaryDartSuccessorRaw, hdiagonal] using
        hdiagonalComponent
    · simpa [boundaryDartSuccessorRaw, hdiagonal,
        boundaryForwardDiagonal_step_cw hsafe] using hdata.2
  · by_cases hside :
        boundaryForwardSide dart ∈ finiteSafeComponent start hbounded
    · have hsideComponent :
          boundaryForwardSide dart ∈ safeComponent start :=
        mem_finiteSafeComponent.mp hside
      apply mem_finiteSafeBoundaryDarts.mpr
      refine ⟨?_, ?_⟩
      · simpa [boundaryDartSuccessorRaw, hdiagonal, hside] using
          hsideComponent
      · have hdiagonalOutside :
            boundaryForwardDiagonal dart ∉ safeComponent start := by
          simpa using hdiagonal
        simpa [boundaryDartSuccessorRaw, hdiagonal, hside,
          boundaryForwardSide_step_outward hsafe] using
            hdiagonalOutside
    · have hsideOutside :
          boundaryForwardSide dart ∉ safeComponent start := by
        simpa using hside
      have hsuccessor :
          boundaryDartSuccessorRaw
              (finiteSafeComponent start hbounded) dart =
            (dart.1, gridDirectionCCW dart.2) := by
        simp [boundaryDartSuccessorRaw, hdiagonal, hside]
      rw [hsuccessor]
      apply mem_finiteSafeBoundaryDarts.mpr
      refine ⟨?_, ?_⟩
      · exact hdata.1
      · simpa [boundaryForwardSide] using hsideOutside
theorem boundaryDartPredecessorRaw_successorRaw
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {dart : LatticePoint × GridDirection}
    (hdart : dart ∈ finiteSafeBoundaryDarts start hbounded) :
    boundaryDartPredecessorRaw (finiteSafeComponent start hbounded)
        (boundaryDartSuccessorRaw
          (finiteSafeComponent start hbounded) dart) = dart := by
  classical
  rcases dart with ⟨cell, direction⟩
  have hdata := mem_finiteSafeBoundaryDarts.mp hdart
  have hcell : cell ∈ finiteSafeComponent start hbounded :=
    mem_finiteSafeComponent.mpr hdata.1
  have houtside :
      gridStep cell direction ∉ finiteSafeComponent start hbounded := by
    simpa using hdata.2
  have hsafe := safePoint_of_mem_safeComponent hdata.1
  by_cases hdiagonal :
      boundaryForwardDiagonal (cell, direction) ∈
        finiteSafeComponent start hbounded
  · have hback := backwardDiagonal_after_concaveSuccessor
      (cell := cell) (direction := direction) hsafe
    simp [boundaryDartSuccessorRaw, hdiagonal,
      boundaryDartPredecessorRaw, hback, hcell]
  · by_cases hside :
        boundaryForwardSide (cell, direction) ∈
          finiteSafeComponent start hbounded
    · have hbackDiagonal :=
        backwardDiagonal_after_straightSuccessor
          (cell := cell) (direction := direction) hsafe
      have hbackSide := backwardSide_after_straightSuccessor
        (cell := cell) (direction := direction) hsafe
      simp [boundaryDartSuccessorRaw, hdiagonal, hside,
        boundaryDartPredecessorRaw, hbackDiagonal, hbackSide,
        houtside, hcell]
    · have hbackDiagonal :=
        backwardDiagonal_after_convexSuccessor
          (cell := cell) (direction := direction) hsafe
      have hbackSide := backwardSide_after_convexSuccessor
        (cell := cell) (direction := direction) hsafe
      simp [boundaryDartSuccessorRaw, hdiagonal, hside,
        boundaryDartPredecessorRaw, hbackDiagonal, hbackSide,
        houtside]
noncomputable def finiteSafeBoundaryDartSuccessor
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    {dart // dart ∈ finiteSafeBoundaryDarts start hbounded} →
      {dart // dart ∈ finiteSafeBoundaryDarts start hbounded} :=
  fun dart ↦
    ⟨boundaryDartSuccessorRaw
        (finiteSafeComponent start hbounded) dart.1,
      boundaryDartSuccessorRaw_mem dart.2⟩
theorem finiteSafeBoundaryDartSuccessor_injective
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    Function.Injective (finiteSafeBoundaryDartSuccessor start hbounded) := by
  intro left right heq
  apply Subtype.ext
  have hvalues := congrArg Subtype.val heq
  have hpred := congrArg
    (boundaryDartPredecessorRaw (finiteSafeComponent start hbounded))
    hvalues
  simpa [finiteSafeBoundaryDartSuccessor,
    boundaryDartPredecessorRaw_successorRaw left.2,
    boundaryDartPredecessorRaw_successorRaw right.2] using hpred
def boundaryDartOutside (dart : LatticePoint × GridDirection) :
    LatticePoint :=
  gridStep dart.1 dart.2
theorem boundaryDartOutside_mem_safeComponentFrontier
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {dart : LatticePoint × GridDirection}
    (hdart : dart ∈ finiteSafeBoundaryDarts start hbounded) :
    boundaryDartOutside dart ∈ safeComponentFrontier start := by
  have hdata := mem_finiteSafeBoundaryDarts.mp hdart
  have hsafe := safePoint_of_mem_safeComponent hdata.1
  exact ⟨hdata.2, dart.1, hdata.1,
    by simpa [boundaryDartOutside] using
      adjacent_gridStep dart.1 dart.2 hsafe⟩
def StarAdjacentOrEq (left right : LatticePoint) : Prop :=
  left = right ∨ StarAdjacent left right
theorem boundaryOutside_starAdjacent_forwardDiagonal
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    StarAdjacent (gridStep cell direction)
      (boundaryForwardDiagonal (cell, direction)) := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    simp [StarAdjacent, boundaryForwardDiagonal,
      gridDirectionCCW, gridStep] <;> omega
theorem boundaryOutside_starAdjacent_forwardSide
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    StarAdjacent (gridStep cell direction)
      (boundaryForwardSide (cell, direction)) := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    simp [StarAdjacent, boundaryForwardSide,
      gridDirectionCCW, gridStep] <;> omega
theorem boundaryDartOutside_successor_starAdjacentOrEq
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {dart : LatticePoint × GridDirection}
    (hdart : dart ∈ finiteSafeBoundaryDarts start hbounded) :
    StarAdjacentOrEq (boundaryDartOutside dart)
      (boundaryDartOutside
        (boundaryDartSuccessorRaw
          (finiteSafeComponent start hbounded) dart)) := by
  classical
  have hdata := mem_finiteSafeBoundaryDarts.mp hdart
  have hsafe := safePoint_of_mem_safeComponent hdata.1
  by_cases hdiagonal :
      boundaryForwardDiagonal dart ∈ finiteSafeComponent start hbounded
  · left
    simpa [boundaryDartOutside, boundaryDartSuccessorRaw, hdiagonal]
      using (boundaryForwardDiagonal_step_cw hsafe).symm
  · by_cases hside :
        boundaryForwardSide dart ∈ finiteSafeComponent start hbounded
    · right
      simpa [boundaryDartOutside, boundaryDartSuccessorRaw,
        hdiagonal, hside,
        boundaryForwardSide_step_outward hsafe] using
          boundaryOutside_starAdjacent_forwardDiagonal hsafe
    · right
      have hfs := boundaryOutside_starAdjacent_forwardSide (direction := dart.2) hsafe
      simp only [boundaryForwardSide] at hfs
      simpa [boundaryDartOutside, boundaryDartSuccessorRaw,
        hdiagonal, hside] using hfs
noncomputable def finiteSafeBoundaryDartOutside
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    (dart : {value // value ∈ finiteSafeBoundaryDarts start hbounded}) :
    LatticePoint :=
  boundaryDartOutside dart.1
theorem finiteSafeBoundaryDartOutside_successor_starAdjacentOrEq
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    (dart : {value // value ∈ finiteSafeBoundaryDarts start hbounded}) :
    StarAdjacentOrEq (finiteSafeBoundaryDartOutside dart)
      (finiteSafeBoundaryDartOutside
        (finiteSafeBoundaryDartSuccessor start hbounded dart)) := by
  simpa [finiteSafeBoundaryDartOutside,
    finiteSafeBoundaryDartSuccessor] using
      boundaryDartOutside_successor_starAdjacentOrEq dart.2
theorem exists_finiteSafeBoundaryOutsideOrbitWalk_with_length
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    (dart : {value // value ∈ finiteSafeBoundaryDarts start hbounded})
    (steps : Nat) :
    ∃ walk : starLatticeGraph.Walk
        (finiteSafeBoundaryDartOutside dart)
        (finiteSafeBoundaryDartOutside
          ((finiteSafeBoundaryDartSuccessor start hbounded)^[steps] dart)),
      walk.length ≤ steps ∧
      (∀ index, index ≤ steps →
        finiteSafeBoundaryDartOutside
            ((finiteSafeBoundaryDartSuccessor start hbounded)^[index] dart) ∈
          walk.support) ∧
      (∀ point ∈ walk.support,
        ∃ index ≤ steps,
          point = finiteSafeBoundaryDartOutside
            ((finiteSafeBoundaryDartSuccessor start hbounded)^[index] dart)) := by
  let successor := finiteSafeBoundaryDartSuccessor start hbounded
  induction steps with
  | zero =>
      refine ⟨SimpleGraph.Walk.nil, by simp, ?_, ?_⟩
      · intro index hindex
        have hzero : index = 0 := by omega
        subst index
        simp
      · intro point hpoint
        have hpointEq :
            point = finiteSafeBoundaryDartOutside dart := by
          simpa using hpoint
        exact ⟨0, le_refl _, by simpa using hpointEq⟩
  | succ steps ih =>
      obtain ⟨walk, hlength, hcover, horbit⟩ := ih
      let current := successor^[steps] dart
      let next := successor current
      have hiterate : successor^[steps + 1] dart = next := by
        simpa [current, next] using
          (Function.iterate_succ_apply' successor steps dart)
      rw [hiterate]
      have hnear : StarAdjacentOrEq
          (finiteSafeBoundaryDartOutside current)
          (finiteSafeBoundaryDartOutside next) := by
        simpa [successor, next] using
          finiteSafeBoundaryDartOutside_successor_starAdjacentOrEq current
      rcases hnear with hequal | hadjacent
      · let copied : starLatticeGraph.Walk
            (finiteSafeBoundaryDartOutside dart)
            (finiteSafeBoundaryDartOutside next) :=
          walk.copy rfl hequal
        refine ⟨copied, ?_, ?_, ?_⟩
        · simpa [copied] using hlength.trans (Nat.le_succ steps)
        · intro index hindex
          by_cases hprevious : index ≤ steps
          · simpa [copied] using hcover index hprevious
          · have hlast : index = steps + 1 := by omega
            subst index
            have hcurrentMem :
                finiteSafeBoundaryDartOutside current ∈ walk.support := by
              change finiteSafeBoundaryDartOutside
                (successor^[steps] dart) ∈ walk.support
              exact hcover steps (le_refl _)
            change finiteSafeBoundaryDartOutside
                (successor^[steps + 1] dart) ∈ copied.support
            rw [hiterate]
            rw [SimpleGraph.Walk.support_copy]
            rw [← hequal]
            exact hcurrentMem
        · intro point hpoint
          have hpointWalk : point ∈ walk.support := by
            simpa [copied] using hpoint
          obtain ⟨index, hindex, hpointEq⟩ := horbit point hpointWalk
          exact ⟨index, hindex.trans (Nat.le_succ _), hpointEq⟩
      · let extended : starLatticeGraph.Walk
            (finiteSafeBoundaryDartOutside dart)
            (finiteSafeBoundaryDartOutside next) :=
          walk.concat hadjacent
        refine ⟨extended, ?_, ?_, ?_⟩
        · simp only [extended, SimpleGraph.Walk.length_concat]
          omega
        · intro index hindex
          by_cases hprevious : index ≤ steps
          · apply walk.support_subset_support_concat hadjacent
            simpa [current] using hcover index hprevious
          · have hlast : index = steps + 1 := by omega
            subst index
            change finiteSafeBoundaryDartOutside
                (successor^[steps + 1] dart) ∈ extended.support
            rw [hiterate]
            simpa [extended] using
              extended.getVert_mem_support extended.length
        · intro point hpoint
          rw [show extended.support =
              walk.support ++ [finiteSafeBoundaryDartOutside next] by
            simp [extended]] at hpoint
          rcases List.mem_append.mp hpoint with hpointWalk | hpointLast
          · obtain ⟨index, hindex, hpointEq⟩ := horbit point hpointWalk
            exact ⟨index, hindex.trans (Nat.le_succ _), hpointEq⟩
          · have hpointEq : point = finiteSafeBoundaryDartOutside next := by
              simpa using hpointLast
            refine ⟨steps + 1, le_refl _, ?_⟩
            rw [hiterate]
            exact hpointEq
theorem exists_finiteSafeBoundaryOutsideOrbitWalk
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    (dart : {value // value ∈ finiteSafeBoundaryDarts start hbounded})
    (steps : Nat) :
    ∃ walk : starLatticeGraph.Walk
        (finiteSafeBoundaryDartOutside dart)
        (finiteSafeBoundaryDartOutside
          ((finiteSafeBoundaryDartSuccessor start hbounded)^[steps] dart)),
      (∀ index, index ≤ steps →
        finiteSafeBoundaryDartOutside
            ((finiteSafeBoundaryDartSuccessor start hbounded)^[index] dart) ∈
          walk.support) ∧
      (∀ point ∈ walk.support,
        ∃ index ≤ steps,
          point = finiteSafeBoundaryDartOutside
            ((finiteSafeBoundaryDartSuccessor start hbounded)^[index] dart)) := by
  obtain ⟨walk, _hlength, hcover, horbit⟩ :=
    exists_finiteSafeBoundaryOutsideOrbitWalk_with_length dart steps
  exact ⟨walk, hcover, horbit⟩
theorem exists_positive_iterate_eq_self_of_fintype_injective
    {α : Type*} [Fintype α]
    (f : α → α) (hinjective : Function.Injective f) (x : α) :
    ∃ period,
      0 < period ∧ period ≤ Fintype.card α ∧ f^[period] x = x := by
  let orbit : Fin (Fintype.card α + 1) → α :=
    fun index ↦ f^[index.val] x
  have hcard :
      Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
    simp
  obtain ⟨left, right, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt orbit hcard
  have hvalNe : left.val ≠ right.val := by
    intro hval
    exact hne (Fin.ext hval)
  rcases lt_or_gt_of_ne hvalNe with hleft | hright
  · let period := right.val - left.val
    have hperiodPositive : 0 < period := by
      dsimp [period]
      omega
    have hperiodBound : period ≤ Fintype.card α := by
      have hrightBound := right.isLt
      dsimp [period]
      omega
    have hreturn : f^[period] x = x := by
      apply Function.iterate_cancel hinjective
      dsimp [orbit] at heq
      exact heq.symm
    exact ⟨period, hperiodPositive, hperiodBound, hreturn⟩
  · let period := left.val - right.val
    have hperiodPositive : 0 < period := by
      dsimp [period]
      omega
    have hperiodBound : period ≤ Fintype.card α := by
      have hleftBound := left.isLt
      dsimp [period]
      omega
    have hreturn : f^[period] x = x := by
      apply Function.iterate_cancel hinjective
      dsimp [orbit] at heq
      exact heq
    exact ⟨period, hperiodPositive, hperiodBound, hreturn⟩
end E1212CrossK
end FiniteComponentBoundaryTrace

section AlgebraicCorridorRectangleBoundary
namespace E1212CrossK
noncomputable section
def CorridorRectangle.leftCells (R : CorridorRectangle) : Finset LatticePoint :=
  R.leftReachable_finite.toFinset
@[simp] theorem CorridorRectangle.mem_leftCells (R : CorridorRectangle) (p : LatticePoint) :
    p ∈ R.leftCells ↔ R.LeftReachable p := Set.Finite.mem_toFinset _
def CorridorRectangle.BoundaryDart (R : CorridorRectangle)
    (d : LatticePoint × GridDirection) : Prop :=
  d.1 ∈ R.leftCells ∧ gridStep d.1 d.2 ∉ R.leftCells
theorem CorridorRectangle.boundary_successor (R : CorridorRectangle)
    {d : LatticePoint × GridDirection} (hd : R.BoundaryDart d) :
    R.BoundaryDart (boundaryDartSuccessorRaw R.leftCells d) := by
  classical
  have hs := (R.leftReachable_mem ((R.mem_leftCells d.1).mp hd.1)).2
  by_cases hdiag : boundaryForwardDiagonal d ∈ R.leftCells
  · constructor
    · simpa [boundaryDartSuccessorRaw, hdiag] using hdiag
    · simpa [boundaryDartSuccessorRaw, hdiag,
        boundaryForwardDiagonal_step_cw hs] using hd.2
  · by_cases hside : boundaryForwardSide d ∈ R.leftCells
    · constructor
      · simpa [boundaryDartSuccessorRaw, hdiag, hside] using hside
      · simpa [boundaryDartSuccessorRaw, hdiag, hside,
          boundaryForwardSide_step_outward hs] using hdiag
    · constructor
      · simpa [boundaryDartSuccessorRaw, hdiag, hside] using hd.1
      · simp only [boundaryDartSuccessorRaw, if_neg hdiag, if_neg hside]
        exact hside
theorem CorridorRectangle.boundary_predecessor_successor (R : CorridorRectangle)
    {d : LatticePoint × GridDirection} (hd : R.BoundaryDart d) :
    boundaryDartPredecessorRaw R.leftCells
      (boundaryDartSuccessorRaw R.leftCells d) = d := by
  classical
  rcases d with ⟨cell, direction⟩
  have hs := (R.leftReachable_mem ((R.mem_leftCells cell).mp hd.1)).2
  have hcell := hd.1
  have hout := hd.2
  by_cases hdiag : boundaryForwardDiagonal (cell, direction) ∈ R.leftCells
  · have hb := backwardDiagonal_after_concaveSuccessor
      (cell := cell) (direction := direction) hs
    simp [boundaryDartSuccessorRaw, hdiag, boundaryDartPredecessorRaw, hb, hcell]
  · by_cases hside : boundaryForwardSide (cell, direction) ∈ R.leftCells
    · have hb := backwardDiagonal_after_straightSuccessor
        (cell := cell) (direction := direction) hs
      have hc := backwardSide_after_straightSuccessor
        (cell := cell) (direction := direction) hs
      simp [boundaryDartSuccessorRaw, hdiag, hside,
        boundaryDartPredecessorRaw, hb, hc, hout, hcell]
    · have hb := backwardDiagonal_after_convexSuccessor
        (cell := cell) (direction := direction) hs
      have hc := backwardSide_after_convexSuccessor
        (cell := cell) (direction := direction) hs
      simp [boundaryDartSuccessorRaw, hdiag, hside,
        boundaryDartPredecessorRaw, hb, hc, hout]
theorem CorridorRectangle.boundary_outside_step (R : CorridorRectangle)
    {d : LatticePoint × GridDirection} (hd : R.BoundaryDart d) :
    StarAdjacentOrEq (boundaryDartOutside d)
      (boundaryDartOutside (boundaryDartSuccessorRaw R.leftCells d)) := by
  classical
  have hs := (R.leftReachable_mem ((R.mem_leftCells d.1).mp hd.1)).2
  by_cases hdiag : boundaryForwardDiagonal d ∈ R.leftCells
  · left
    simpa [boundaryDartOutside, boundaryDartSuccessorRaw, hdiag]
      using (boundaryForwardDiagonal_step_cw hs).symm
  · by_cases hside : boundaryForwardSide d ∈ R.leftCells
    · right
      simpa [boundaryDartOutside, boundaryDartSuccessorRaw, hdiag, hside,
        boundaryForwardSide_step_outward hs] using
        boundaryOutside_starAdjacent_forwardDiagonal hs
    · right
      have hfs := boundaryOutside_starAdjacent_forwardSide (direction := d.2) hs
      simp only [boundaryForwardSide] at hfs
      simpa [boundaryDartOutside, boundaryDartSuccessorRaw, hdiag, hside] using hfs
end
end E1212CrossK
end AlgebraicCorridorRectangleBoundary

section AlgebraicCorridorAuxiliarySide
namespace E1212CrossK
noncomputable section
def CorridorRectangle.AuxiliaryLeft (R : CorridorRectangle) (p : LatticePoint) : Prop :=
  p.x + 1 = R.left ∧ R.bottom ≤ p.y ∧ p.y ≤ R.top
def CorridorRectangle.AugmentedLeft (R : CorridorRectangle) (p : LatticePoint) : Prop :=
  R.AuxiliaryLeft p ∨ R.LeftReachable p
theorem CorridorRectangle.auxiliaryLeft_outside {R : CorridorRectangle} {p : LatticePoint}
    (hp : R.AuxiliaryLeft p) : ¬R.Contains p := by
  intro h
  have hx := hp.1
  have hl := h.1
  omega
theorem CorridorRectangle.augmentedLeft_inside_iff {R : CorridorRectangle} {p : LatticePoint}
    (hp : R.Contains p) : R.AugmentedLeft p ↔ R.LeftReachable p := by
  constructor
  · rintro (ha | hr)
    · exact False.elim (R.auxiliaryLeft_outside ha hp)
    · exact hr
  · exact Or.inr
theorem CorridorRectangle.auxiliary_adjacent_inside_left
    {R : CorridorRectangle} {p q : LatticePoint}
    (hp : R.AuxiliaryLeft p) (hq : R.Contains q) (hadj : Adjacent p q) :
    q.x = R.left := by
  have hx := hp.1
  have hqx := hq.1
  rcases hadj with h | h | h | h <;> omega
theorem CorridorRectangle.augmented_frontier_bad
    {R : CorridorRectangle} {p q : LatticePoint}
    (hp : R.AugmentedLeft p) (hq : R.Contains q)
    (hadj : Adjacent p q) (hnot : ¬R.AugmentedLeft q) : CorridorBad q := by
  intro hs
  apply hnot
  right
  rcases hp with hp | hp
  · exact R.leftReachable_of_left hq hs
      (R.auxiliary_adjacent_inside_left hp hq hadj)
  · exact R.leftReachable_step hp hadj hq hs
theorem CorridorRectangle.augmentedLeft_finite (R : CorridorRectangle) :
    {p : LatticePoint | R.AugmentedLeft p}.Finite := by
  have haux : {p : LatticePoint | R.AuxiliaryLeft p}.Finite := by
    have hs := (Set.toFinite (Set.Icc R.bottom R.top)).image
      (fun y => (⟨R.left - 1, y⟩ : LatticePoint))
    apply hs.subset
    intro p hp
    refine ⟨p.y, ⟨hp.2.1, hp.2.2⟩, ?_⟩
    apply LatticePoint.ext
    · have hx := hp.1
      dsimp
      omega
    · rfl
  exact haux.union R.leftReachable_finite
theorem CorridorRectangle.augmentedLeft_nonempty (R : CorridorRectangle)
    (hl : 0 < R.left) : {p : LatticePoint | R.AugmentedLeft p}.Nonempty := by
  refine ⟨⟨R.left - 1, R.bottom⟩, Or.inl ?_⟩
  exact ⟨by dsimp; omega, le_rfl, R.vertical⟩
theorem CorridorRectangle.augmentedLeft_misses_right
    {R : CorridorRectangle} (hno : ¬R.SafeHorizontalCrossing)
    {p : LatticePoint} (hp : R.AugmentedLeft p) : p.x ≠ R.right := by
  intro hx
  rcases hp with ha | hr
  · have hleft := ha.1
    have hwidth := R.horizontal
    omega
  · exact hno ((R.safeHorizontalCrossing_iff).mpr ⟨p, hx, hr⟩)
theorem CorridorRectangle.auxiliary_vertical_walk (R : CorridorRectangle)
    (hl : 0 < R.left) (k : ℕ) (hk : R.bottom + k ≤ R.top) :
    ∃ w : latticeGraph.Walk
      ⟨R.left - 1, R.bottom⟩ ⟨R.left - 1, R.bottom + k⟩,
      ∀ p ∈ w.support, R.AuxiliaryLeft p := by
  induction k with
  | zero =>
    refine ⟨.nil, ?_⟩
    intro p hp
    have heq : p = ⟨R.left - 1, R.bottom⟩ := by simpa using hp
    subst p
    exact ⟨by dsimp; omega, le_rfl, R.vertical⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    have hadj : Adjacent
        ⟨R.left - 1, R.bottom + k⟩ ⟨R.left - 1, R.bottom + (k + 1)⟩ := by
      exact Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, rfl⟩))
    refine ⟨w.concat hadj, ?_⟩
    intro p hp
    rw [SimpleGraph.Walk.support_concat, List.mem_append] at hp
    rcases hp with hp | hp
    · exact hw p hp
    · have heq : p = ⟨R.left - 1, R.bottom + (k + 1)⟩ := by simpa using hp
      subst p
      exact ⟨by dsimp; omega, by dsimp; omega, hk⟩
theorem CorridorRectangle.augmented_root_walk (R : CorridorRectangle)
    (hl : 0 < R.left) {p : LatticePoint} (hp : R.AugmentedLeft p) :
    ∃ w : latticeGraph.Walk ⟨R.left - 1, R.bottom⟩ p,
      ∀ v ∈ w.support, R.AugmentedLeft v := by
  classical
  have hauxWalk : ∀ a : LatticePoint, R.AuxiliaryLeft a →
      ∃ w : latticeGraph.Walk ⟨R.left - 1, R.bottom⟩ a,
        ∀ v ∈ w.support, R.AugmentedLeft v := by
    intro a ha
    obtain ⟨w, hw⟩ := R.auxiliary_vertical_walk hl (a.y - R.bottom) (by
      have hb := ha.2.1
      have ht := ha.2.2
      omega)
    have heq : (⟨R.left - 1, R.bottom + (a.y - R.bottom)⟩ : LatticePoint) = a := by
      apply LatticePoint.ext <;> dsimp
      · have hx := ha.1
        omega
      · have hy := ha.2.1
        omega
    refine ⟨w.copy rfl heq, ?_⟩
    intro v hv
    exact Or.inl (hw v (by simpa using hv))
  rcases hp with hp | ⟨a, ha, w, hw⟩
  · exact hauxWalk p hp
  · have haMem := (hw a w.start_mem_support).1
    let b : LatticePoint := ⟨R.left - 1, a.y⟩
    have hb : R.AuxiliaryLeft b :=
      ⟨by dsimp [b]; omega, haMem.2.2.1, haMem.2.2.2⟩
    obtain ⟨u, hu⟩ := hauxWalk b hb
    have hba : Adjacent b a := by
      left
      constructor
      · dsimp [b]
        omega
      · rfl
    refine ⟨(u.concat hba).append w, ?_⟩
    intro v hv
    rw [SimpleGraph.Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · rw [SimpleGraph.Walk.support_concat, List.mem_append] at hv
      rcases hv with hv | hv
      · exact hu v hv
      · have heq : v = a := by simpa using hv
        subst v
        exact Or.inr (R.leftReachable_of_left haMem (hw a w.start_mem_support).2 ha)
    · right
      refine ⟨a, ha, w.takeUntil v hv, ?_⟩
      intro z hz
      exact hw z ((w.isSubwalk_takeUntil hv).support_subset hz)
end
end E1212CrossK
end AlgebraicCorridorAuxiliarySide

section AlgebraicCorridorAugmentedBoundary
namespace E1212CrossK
noncomputable section
def CorridorRectangle.augmentedCells (R : CorridorRectangle) : Finset LatticePoint :=
  R.augmentedLeft_finite.toFinset
@[simp] theorem CorridorRectangle.mem_augmentedCells (R : CorridorRectangle) (p : LatticePoint) :
    p ∈ R.augmentedCells ↔ R.AugmentedLeft p := Set.Finite.mem_toFinset _
def CorridorRectangle.AugmentedDart (R : CorridorRectangle)
    (d : LatticePoint × GridDirection) : Prop :=
  d.1 ∈ R.augmentedCells ∧ gridStep d.1 d.2 ∉ R.augmentedCells
theorem CorridorRectangle.augmented_coords {R : CorridorRectangle}
    (hl : 2 < R.left) (hb : 1 < R.bottom) {p : LatticePoint}
    (hp : R.AugmentedLeft p) : 1 < p.x ∧ 1 < p.y := by
  rcases hp with hp | hp
  · have hx := hp.1
    have hy := hp.2.1
    constructor <;> omega
  · have h := (R.leftReachable_mem hp).1
    constructor
    · have hx := h.1
      omega
    · have hy := h.2.2.1
      omega
theorem CorridorRectangle.augmented_boundary_successor (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d) :
    R.AugmentedDart (boundaryDartSuccessorRaw R.augmentedCells d) := by
  classical
  have hpos := R.augmented_coords hl hb ((R.mem_augmentedCells d.1).mp hd.1)
  have hdiagEq : gridStep (boundaryForwardDiagonal d) (gridDirectionCW d.2) =
      gridStep d.1 d.2 := by
    rcases d with ⟨p, dir⟩
    rcases hpos with ⟨hx, hy⟩
    change 1 < p.x at hx
    change 1 < p.y at hy
    cases dir <;> apply LatticePoint.ext <;>
      simp [boundaryForwardDiagonal, gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
  have hsideEq : gridStep (boundaryForwardSide d) d.2 = boundaryForwardDiagonal d := by
    rcases d with ⟨p, dir⟩
    rcases hpos with ⟨hx, hy⟩
    change 1 < p.x at hx
    change 1 < p.y at hy
    cases dir <;> apply LatticePoint.ext <;>
      simp [boundaryForwardSide, boundaryForwardDiagonal, gridDirectionCCW, gridStep] <;> omega
  by_cases hdiag : boundaryForwardDiagonal d ∈ R.augmentedCells
  · constructor
    · simpa only [boundaryDartSuccessorRaw, if_pos hdiag] using hdiag
    · simpa only [boundaryDartSuccessorRaw, if_pos hdiag, hdiagEq] using hd.2
  · by_cases hside : boundaryForwardSide d ∈ R.augmentedCells
    · constructor
      · simpa only [boundaryDartSuccessorRaw, if_neg hdiag, if_pos hside] using hside
      · simpa only [boundaryDartSuccessorRaw, if_neg hdiag, if_pos hside, hsideEq] using hdiag
    · constructor
      · simpa only [boundaryDartSuccessorRaw, if_neg hdiag, if_neg hside] using hd.1
      · simp only [boundaryDartSuccessorRaw, if_neg hdiag, if_neg hside]
        exact hside
theorem CorridorRectangle.augmented_boundary_outside_bad (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d)
    (hin : R.Contains (boundaryDartOutside d)) : CorridorBad (boundaryDartOutside d) := by
  have hp := (R.mem_augmentedCells d.1).mp hd.1
  have hpos := R.augmented_coords hl hb hp
  have hadj : Adjacent d.1 (boundaryDartOutside d) := by
    rcases d with ⟨p, dir⟩
    rcases hpos with ⟨hx, hy⟩
    change 1 < p.x at hx
    change 1 < p.y at hy
    cases dir <;> simp [boundaryDartOutside, gridStep, Adjacent] <;> omega
  exact R.augmented_frontier_bad hp hin hadj
    (fun h => hd.2 ((R.mem_augmentedCells _).mpr h))
theorem CorridorRectangle.augmented_boundary_outside_step (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d) :
    StarAdjacentOrEq (boundaryDartOutside d)
      (boundaryDartOutside (boundaryDartSuccessorRaw R.augmentedCells d)) := by
  classical
  have hpos := R.augmented_coords hl hb ((R.mem_augmentedCells d.1).mp hd.1)
  rcases d with ⟨p, dir⟩
  rcases hpos with ⟨hx, hy⟩
  change 1 < p.x at hx
  change 1 < p.y at hy
  by_cases hdiag : boundaryForwardDiagonal (p, dir) ∈ R.augmentedCells
  · left
    simp only [boundaryDartSuccessorRaw, if_pos hdiag]
    cases dir <;> apply LatticePoint.ext <;>
      simp [boundaryDartOutside, boundaryForwardDiagonal,
        gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
  · by_cases hside : boundaryForwardSide (p, dir) ∈ R.augmentedCells
    · right
      simp only [boundaryDartSuccessorRaw, if_neg hdiag, if_pos hside]
      cases dir <;>
        simp [boundaryDartOutside, boundaryForwardSide, gridDirectionCCW,
          gridStep, StarAdjacent] <;> omega
    · right
      simp only [boundaryDartSuccessorRaw, if_neg hdiag, if_neg hside]
      cases dir <;>
        simp [boundaryDartOutside, gridDirectionCCW, gridStep, StarAdjacent] <;> omega
theorem CorridorRectangle.augmented_predecessor_successor (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d) :
    boundaryDartPredecessorRaw R.augmentedCells
      (boundaryDartSuccessorRaw R.augmentedCells d) = d := by
  classical
  have hpos := R.augmented_coords hl hb ((R.mem_augmentedCells d.1).mp hd.1)
  rcases d with ⟨p, dir⟩
  rcases hpos with ⟨hx, hy⟩
  change 1 < p.x at hx
  change 1 < p.y at hy
  have hcell := hd.1
  have hout := hd.2
  by_cases hdiag : boundaryForwardDiagonal (p, dir) ∈ R.augmentedCells
  · have heq : boundaryBackwardDiagonal
        (boundaryForwardDiagonal (p, dir), gridDirectionCW dir) = p := by
      cases dir <;> apply LatticePoint.ext <;>
        simp [boundaryBackwardDiagonal, boundaryForwardDiagonal,
          gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
    simp [boundaryDartSuccessorRaw, hdiag, boundaryDartPredecessorRaw, heq, hcell]
  · by_cases hside : boundaryForwardSide (p, dir) ∈ R.augmentedCells
    · have hdg : boundaryBackwardDiagonal (boundaryForwardSide (p, dir), dir) =
          gridStep p dir := by
        cases dir <;> apply LatticePoint.ext <;>
          simp [boundaryBackwardDiagonal, boundaryForwardSide,
            gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
      have hsd : boundaryBackwardSide (boundaryForwardSide (p, dir), dir) = p := by
        cases dir <;> apply LatticePoint.ext <;>
          simp [boundaryBackwardSide, boundaryForwardSide,
            gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
      simp [boundaryDartSuccessorRaw, hdiag, hside, boundaryDartPredecessorRaw,
        hdg, hsd, hout, hcell]
    · have hdg : boundaryBackwardDiagonal (p, gridDirectionCCW dir) =
          boundaryForwardDiagonal (p, dir) := by
        cases dir <;> apply LatticePoint.ext <;>
          simp [boundaryBackwardDiagonal, boundaryForwardDiagonal,
            gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
      have hsd : boundaryBackwardSide (p, gridDirectionCCW dir) = gridStep p dir := by
        cases dir <;> rfl
      simp [boundaryDartSuccessorRaw, hdiag, hside, boundaryDartPredecessorRaw,
        hdg, hsd, hout]
theorem CorridorRectangle.augmented_successor_injective (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) :
    Set.InjOn (boundaryDartSuccessorRaw R.augmentedCells)
      {d | R.AugmentedDart d} := by
  intro d hd e he h
  have h' := congrArg (boundaryDartPredecessorRaw R.augmentedCells) h
  rwa [R.augmented_predecessor_successor hl hb hd,
    R.augmented_predecessor_successor hl hb he] at h'
def CorridorRectangle.augmentedDarts (R : CorridorRectangle) :
    Finset (LatticePoint × GridDirection) := by
  classical
  exact (R.augmentedCells ×ˢ Finset.univ).filter
    (fun d => gridStep d.1 d.2 ∉ R.augmentedCells)
@[simp] theorem CorridorRectangle.mem_augmentedDarts (R : CorridorRectangle)
    (d : LatticePoint × GridDirection) : d ∈ R.augmentedDarts ↔ R.AugmentedDart d := by
  classical
  simp [augmentedDarts, AugmentedDart]
def CorridorRectangle.augmentedSuccessor (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) : R.augmentedDarts → R.augmentedDarts :=
  fun d => ⟨boundaryDartSuccessorRaw R.augmentedCells d.val,
    (R.mem_augmentedDarts _).mpr
      (R.augmented_boundary_successor hl hb ((R.mem_augmentedDarts _).mp d.property))⟩
theorem CorridorRectangle.augmentedSuccessor_injective (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) :
    Function.Injective (R.augmentedSuccessor hl hb) := by
  intro d e h
  apply Subtype.ext
  exact R.augmented_successor_injective hl hb
    ((R.mem_augmentedDarts _).mp d.property)
    ((R.mem_augmentedDarts _).mp e.property) (congrArg Subtype.val h)
theorem CorridorRectangle.augmented_orbit_returns (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) (d : R.augmentedDarts) :
    ∃ n : ℕ, 0 < n ∧ n ≤ R.augmentedDarts.card ∧
      (R.augmentedSuccessor hl hb)^[n] d = d := by
  classical
  simpa only [Fintype.card_coe] using
    exists_positive_iterate_eq_self_of_fintype_injective
      (R.augmentedSuccessor hl hb) (R.augmentedSuccessor_injective hl hb) d
end
end E1212CrossK
end AlgebraicCorridorAugmentedBoundary

section AlgebraicCorridorWestBoundary
namespace E1212CrossK
noncomputable section
theorem CorridorRectangle.augmented_x_lower {R : CorridorRectangle} {p : LatticePoint}
    (hp : R.AugmentedLeft p) : R.left ≤ p.x + 1 := by
  rcases hp with hp | hp
  · exact hp.1.ge
  · have h := (R.leftReachable_mem hp).1.1
    omega
theorem CorridorRectangle.augmented_y_bounds {R : CorridorRectangle} {p : LatticePoint}
    (hp : R.AugmentedLeft p) : R.bottom ≤ p.y ∧ p.y ≤ R.top := by
  rcases hp with hp | hp
  · exact hp.2
  · exact (R.leftReachable_mem hp).1.2.2
def CorridorRectangle.westDart (R : CorridorRectangle) (y : ℕ) :
    LatticePoint × GridDirection := (⟨R.left - 1, y⟩, .west)
theorem CorridorRectangle.westDart_mem (R : CorridorRectangle)
    (hl : 2 < R.left) {y : ℕ} (hy : R.bottom ≤ y ∧ y ≤ R.top) :
    R.AugmentedDart (R.westDart y) := by
  constructor
  · apply (R.mem_augmentedCells _).mpr
    left
    exact ⟨by dsimp [westDart]; omega, hy⟩
  · intro h
    have hx := R.augmented_x_lower ((R.mem_augmentedCells _).mp h)
    dsimp [westDart, gridStep] at hx
    omega
theorem CorridorRectangle.westDart_successor (R : CorridorRectangle)
    (hl : 2 < R.left) {y : ℕ} (hy : R.bottom < y) (ht : y ≤ R.top) :
    boundaryDartSuccessorRaw R.augmentedCells (R.westDart y) =
      R.westDart (y - 1) := by
  classical
  have hdiag : boundaryForwardDiagonal (R.westDart y) ∉ R.augmentedCells := by
    intro h
    have hx := R.augmented_x_lower ((R.mem_augmentedCells _).mp h)
    dsimp [westDart, boundaryForwardDiagonal, gridDirectionCCW, gridStep] at hx
    omega
  have hside : boundaryForwardSide (R.westDart y) ∈ R.augmentedCells := by
    apply (R.mem_augmentedCells _).mpr
    left
    dsimp [AuxiliaryLeft, boundaryForwardSide, westDart, gridDirectionCCW, gridStep]
    exact ⟨by omega, by omega, by omega⟩
  simp only [boundaryDartSuccessorRaw, if_neg hdiag, if_pos hside]
  rfl
theorem CorridorRectangle.westDart_bottom_turn (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 0 < R.bottom) :
    boundaryDartSuccessorRaw R.augmentedCells (R.westDart R.bottom) =
      (⟨R.left - 1, R.bottom⟩, GridDirection.south) := by
  classical
  have hdiag : boundaryForwardDiagonal (R.westDart R.bottom) ∉ R.augmentedCells := by
    intro h
    have hx := R.augmented_x_lower ((R.mem_augmentedCells _).mp h)
    dsimp [westDart, boundaryForwardDiagonal, gridDirectionCCW, gridStep] at hx
    omega
  have hside : boundaryForwardSide (R.westDart R.bottom) ∉ R.augmentedCells := by
    intro h
    have hy := (R.augmented_y_bounds ((R.mem_augmentedCells _).mp h)).1
    dsimp [westDart, boundaryForwardSide, gridDirectionCCW, gridStep] at hy
    omega
  simp only [boundaryDartSuccessorRaw, if_neg hdiag, if_neg hside]
  rfl
theorem CorridorRectangle.westDart_iterate_to_bottom (R : CorridorRectangle)
    (hl : 2 < R.left) (k : ℕ) (hk : R.bottom + k ≤ R.top) :
    (boundaryDartSuccessorRaw R.augmentedCells)^[k]
      (R.westDart (R.bottom + k)) = R.westDart R.bottom := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rw [R.westDart_successor hl (by omega) hk]
    have hy : R.bottom + (k + 1) - 1 = R.bottom + k := by omega
    rw [hy]
    exact ih (by omega)
theorem CorridorRectangle.westDart_top_to_bottom (R : CorridorRectangle)
    (hl : 2 < R.left) :
    (boundaryDartSuccessorRaw R.augmentedCells)^[R.top - R.bottom]
      (R.westDart R.top) = R.westDart R.bottom := by
  have hy : R.bottom + (R.top - R.bottom) = R.top := by
    have h := R.vertical
    omega
  have h := R.westDart_iterate_to_bottom hl (R.top - R.bottom) (by omega)
  rwa [hy] at h
end
end E1212CrossK
end AlgebraicCorridorWestBoundary

section AlgebraicCorridorReturnOrbit
namespace E1212CrossK
noncomputable section
theorem CorridorRectangle.augmented_iterate_val (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) (d : R.augmentedDarts) (n : ℕ) :
    ((R.augmentedSuccessor hl hb)^[n] d).val =
      (boundaryDartSuccessorRaw R.augmentedCells)^[n] d.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change boundaryDartSuccessorRaw R.augmentedCells
      ((R.augmentedSuccessor hl hb)^[n] d).val = _
    rw [ih]
theorem CorridorRectangle.augmented_raw_iterate_mem (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d) (n : ℕ) :
    R.AugmentedDart ((boundaryDartSuccessorRaw R.augmentedCells)^[n] d) := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact R.augmented_boundary_successor hl hb ih
theorem CorridorRectangle.westDart_raw_period (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) :
    ∃ n : ℕ, 0 < n ∧
      (boundaryDartSuccessorRaw R.augmentedCells)^[n] (R.westDart R.top) =
        R.westDart R.top := by
  let d : R.augmentedDarts := ⟨R.westDart R.top,
    (R.mem_augmentedDarts _).mpr (R.westDart_mem hl ⟨R.vertical, le_rfl⟩)⟩
  obtain ⟨n, hn, _, hreturn⟩ := R.augmented_orbit_returns hl hb d
  refine ⟨n, hn, ?_⟩
  have h := congrArg Subtype.val hreturn
  rw [R.augmented_iterate_val] at h
  exact h
theorem CorridorRectangle.westDart_bottom_to_top (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) :
    ∃ n : ℕ,
      (boundaryDartSuccessorRaw R.augmentedCells)^[n] (R.westDart R.bottom) =
        R.westDart R.top := by
  obtain ⟨m, hm, hperiod⟩ := R.westDart_raw_period hl hb
  let k := R.top - R.bottom
  have hlong : (boundaryDartSuccessorRaw R.augmentedCells)^[m * (k + 1)]
      (R.westDart R.top) = R.westDart R.top :=
    (Function.IsPeriodicPt.mul_const hperiod (k + 1)).eq
  have hle : k ≤ m * (k + 1) := by nlinarith
  refine ⟨m * (k + 1) - k, ?_⟩
  rw [← R.westDart_top_to_bottom hl, ← Function.iterate_add_apply]
  change (boundaryDartSuccessorRaw R.augmentedCells)^[m * (k + 1) - k + k]
    (R.westDart R.top) = _
  rw [Nat.sub_add_cancel hle]
  exact hlong
end
end E1212CrossK
end AlgebraicCorridorReturnOrbit

section AlgebraicCorridorBoundaryCorners
namespace E1212CrossK
noncomputable section
def CorridorRectangle.northCorner (R : CorridorRectangle) : LatticePoint × GridDirection :=
  (⟨R.left - 1, R.top⟩, .north)
def CorridorRectangle.southCorner (R : CorridorRectangle) : LatticePoint × GridDirection :=
  (⟨R.left - 1, R.bottom⟩, .south)
theorem CorridorRectangle.northCorner_mem (R : CorridorRectangle) (hl : 2 < R.left) :
    R.AugmentedDart R.northCorner := by
  constructor
  · apply (R.mem_augmentedCells _).mpr
    left
    exact ⟨by dsimp [northCorner]; omega, R.vertical, le_rfl⟩
  · intro h
    have hy := (R.augmented_y_bounds ((R.mem_augmentedCells _).mp h)).2
    dsimp [northCorner, gridStep] at hy
    omega
theorem CorridorRectangle.northCorner_successor (R : CorridorRectangle)
    (hl : 2 < R.left) :
    boundaryDartSuccessorRaw R.augmentedCells R.northCorner = R.westDart R.top := by
  classical
  have hdiag : boundaryForwardDiagonal R.northCorner ∉ R.augmentedCells := by
    intro h
    have hy := (R.augmented_y_bounds ((R.mem_augmentedCells _).mp h)).2
    dsimp [northCorner, boundaryForwardDiagonal, gridDirectionCCW, gridStep] at hy
    omega
  have hside : boundaryForwardSide R.northCorner ∉ R.augmentedCells := by
    intro h
    have hx := R.augmented_x_lower ((R.mem_augmentedCells _).mp h)
    dsimp [northCorner, boundaryForwardSide, gridDirectionCCW, gridStep] at hx
    omega
  simp only [boundaryDartSuccessorRaw, if_neg hdiag, if_neg hside]
  rfl
theorem CorridorRectangle.north_to_south_exterior (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) :
    (boundaryDartSuccessorRaw R.augmentedCells)^[R.top - R.bottom + 2]
      R.northCorner = R.southCorner := by
  rw [show R.top - R.bottom + 2 = (R.top - R.bottom + 1) + 1 by omega,
    Function.iterate_succ_apply, R.northCorner_successor hl,
    Function.iterate_succ_apply', R.westDart_top_to_bottom hl,
    R.westDart_bottom_turn hl (by omega)]
  rfl
theorem CorridorRectangle.south_to_north_orbit (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) :
    ∃ n : ℕ, (boundaryDartSuccessorRaw R.augmentedCells)^[n]
      R.southCorner = R.northCorner := by
  let d : R.augmentedDarts := ⟨R.northCorner,
    (R.mem_augmentedDarts _).mpr (R.northCorner_mem hl)⟩
  obtain ⟨m, hm, _, hperiod⟩ := R.augmented_orbit_returns hl hb d
  have hraw := congrArg Subtype.val hperiod
  rw [R.augmented_iterate_val] at hraw
  let k := R.top - R.bottom + 2
  have hlong : (boundaryDartSuccessorRaw R.augmentedCells)^[m * (k + 1)]
      R.northCorner = R.northCorner :=
    (Function.IsPeriodicPt.mul_const hraw (k + 1)).eq
  have hle : k ≤ m * (k + 1) := by nlinarith
  refine ⟨m * (k + 1) - k, ?_⟩
  rw [← R.north_to_south_exterior hl hb, ← Function.iterate_add_apply]
  change (boundaryDartSuccessorRaw R.augmentedCells)^[m * (k + 1) - k + k]
    R.northCorner = _
  rw [Nat.sub_add_cancel hle]
  exact hlong
end
end E1212CrossK
end AlgebraicCorridorBoundaryCorners

section AlgebraicCorridorBoundaryLocation
namespace E1212CrossK
noncomputable section
theorem CorridorRectangle.augmented_x_upper {R : CorridorRectangle}
    {p : LatticePoint} (hp : R.AugmentedLeft p) : p.x ≤ R.right := by
  rcases hp with hp | hp
  · have hx := hp.1
    have h := R.horizontal
    omega
  · exact (R.leftReachable_mem hp).1.2.1
theorem CorridorRectangle.boundary_outside_x_upper (R : CorridorRectangle)
    (hno : ¬R.SafeHorizontalCrossing)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d) :
    (boundaryDartOutside d).x ≤ R.right := by
  have hp := (R.mem_augmentedCells _).mp hd.1
  have hu := R.augmented_x_upper hp
  have hn := R.augmentedLeft_misses_right hno hp
  rcases d with ⟨p, dir⟩
  change p.x ≤ R.right at hu
  change p.x ≠ R.right at hn
  cases dir <;> simp [boundaryDartOutside, gridStep] <;> omega
theorem CorridorRectangle.boundary_left_of_rectangle_is_west (R : CorridorRectangle)
    (hl : 2 < R.left) {d : LatticePoint × GridDirection}
    (hd : R.AugmentedDart d)
    (hy : R.bottom ≤ (boundaryDartOutside d).y ∧
      (boundaryDartOutside d).y ≤ R.top)
    (hx : (boundaryDartOutside d).x < R.left) :
    d = R.westDart (boundaryDartOutside d).y := by
  have hp := (R.mem_augmentedCells _).mp hd.1
  have hmin := R.augmented_x_lower hp
  have hqnot : ¬R.AugmentedLeft (boundaryDartOutside d) :=
    fun h => hd.2 ((R.mem_augmentedCells _).mpr h)
  have hqNe : (boundaryDartOutside d).x + 1 ≠ R.left := by
    intro heq
    exact hqnot (Or.inl ⟨heq, hy⟩)
  rcases d with ⟨p, dir⟩
  change R.left ≤ p.x + 1 at hmin
  cases dir
  · simp [boundaryDartOutside, gridStep] at hx hqNe
    omega
  · have hpEq : p.x = R.left - 1 := by
      simp [boundaryDartOutside, gridStep] at hx hqNe
      omega
    simp [westDart, boundaryDartOutside, gridStep, hpEq]
    exact LatticePoint.ext hpEq rfl
  · simp [boundaryDartOutside, gridStep] at hx hqNe
    omega
  · simp [boundaryDartOutside, gridStep] at hx hqNe
    omega
theorem CorridorRectangle.boundary_inside_of_not_west (R : CorridorRectangle)
    (hl : 2 < R.left) (hno : ¬R.SafeHorizontalCrossing)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d)
    (hy : R.bottom ≤ (boundaryDartOutside d).y ∧
      (boundaryDartOutside d).y ≤ R.top)
    (hn : d ≠ R.westDart (boundaryDartOutside d).y) :
    R.Contains (boundaryDartOutside d) := by
  refine ⟨?_, R.boundary_outside_x_upper hno hd, hy⟩
  by_contra h
  exact hn (R.boundary_left_of_rectangle_is_west hl hd hy (Nat.lt_of_not_ge h))
end
end E1212CrossK
end AlgebraicCorridorBoundaryLocation

section AlgebraicCorridorReturnAvoidsWest
namespace E1212CrossK
noncomputable section
theorem CorridorRectangle.southCorner_mem (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) : R.AugmentedDart R.southCorner := by
  have h := R.augmented_boundary_successor hl hb
    (R.westDart_mem hl ⟨le_rfl, R.vertical⟩)
  rwa [R.westDart_bottom_turn hl (by omega)] at h
theorem CorridorRectangle.predecessor_of_west (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d)
    {y : ℕ} (hy : R.bottom ≤ y ∧ y ≤ R.top)
    (hstep : boundaryDartSuccessorRaw R.augmentedCells d = R.westDart y) :
    d = R.northCorner ∨ d = R.westDart (y + 1) := by
  by_cases ht : y = R.top
  · left
    apply R.augmented_successor_injective hl hb hd (R.northCorner_mem hl)
    rw [R.northCorner_successor hl, hstep, ht]
  · right
    have hyNext : R.bottom ≤ y + 1 ∧ y + 1 ≤ R.top := by omega
    apply R.augmented_successor_injective hl hb hd (R.westDart_mem hl hyNext)
    rw [R.westDart_successor hl (by omega) hyNext.2]
    simpa using hstep
theorem CorridorRectangle.return_orbit_avoids_west (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) (n : ℕ)
    (hbefore : ∀ i < n,
      (boundaryDartSuccessorRaw R.augmentedCells)^[i] R.southCorner ≠ R.northCorner) :
    ∀ y, R.bottom ≤ y → y ≤ R.top →
      (boundaryDartSuccessorRaw R.augmentedCells)^[n] R.southCorner ≠ R.westDart y := by
  induction n with
  | zero =>
    intro y hyl hyu heq
    have hdir := congrArg Prod.snd heq
    simp [southCorner, westDart] at hdir
  | succ n ih =>
    intro y hyl hyu heq
    have hmem := R.augmented_raw_iterate_mem hl hb (R.southCorner_mem hl hb) n
    rw [Function.iterate_succ_apply'] at heq
    rcases R.predecessor_of_west hl hb hmem ⟨hyl, hyu⟩ heq with hn | hw
    · exact hbefore n (by omega) hn
    · have hpre := (R.mem_augmentedCells _).mp hmem.1
      rw [hw] at hpre
      have hyNext := R.augmented_y_bounds hpre
      exact ih (fun i hi => hbefore i (by omega)) (y + 1)
        (by omega) hyNext.2 hw
theorem CorridorRectangle.first_return_inside (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) (hno : ¬R.SafeHorizontalCrossing)
    (n : ℕ)
    (hbefore : ∀ i < n,
      (boundaryDartSuccessorRaw R.augmentedCells)^[i] R.southCorner ≠ R.northCorner)
    (hy : R.bottom ≤ (boundaryDartOutside
        ((boundaryDartSuccessorRaw R.augmentedCells)^[n] R.southCorner)).y ∧
      (boundaryDartOutside
        ((boundaryDartSuccessorRaw R.augmentedCells)^[n] R.southCorner)).y ≤ R.top) :
    R.Contains (boundaryDartOutside
      ((boundaryDartSuccessorRaw R.augmentedCells)^[n] R.southCorner)) := by
  apply R.boundary_inside_of_not_west hl hno
    (R.augmented_raw_iterate_mem hl hb (R.southCorner_mem hl hb) n) hy
  exact R.return_orbit_avoids_west hl hb n hbefore _ hy.1 hy.2
end
end E1212CrossK
end AlgebraicCorridorReturnAvoidsWest

section AlgebraicCorridorOrbitWalk
namespace E1212CrossK
noncomputable section
theorem starWalk_of_sequence (p : ℕ → LatticePoint) (n : ℕ)
    (hstep : ∀ i < n, StarAdjacentOrEq (p i) (p (i + 1))) :
    ∃ w : starLatticeGraph.Walk (p 0) (p n),
      ∀ v ∈ w.support, ∃ i ≤ n, p i = v := by
  induction n with
  | zero =>
    refine ⟨.nil, ?_⟩
    intro v hv
    exact ⟨0, le_rfl, (by simpa using hv : v = p 0).symm⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih (fun i hi => hstep i (by omega))
    rcases hstep n (by omega) with heq | hadj
    · refine ⟨w.copy rfl heq, ?_⟩
      intro v hv
      obtain ⟨i, hi, hiv⟩ := hw v (by rwa [SimpleGraph.Walk.support_copy] at hv)
      exact ⟨i, by omega, hiv⟩
    · refine ⟨w.concat hadj, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.support_concat, List.mem_append] at hv
      rcases hv with hv | hv
      · obtain ⟨i, hi, hiv⟩ := hw v hv
        exact ⟨i, by omega, hiv⟩
      · exact ⟨n + 1, le_rfl, (by simpa using hv : v = p (n + 1)).symm⟩
theorem CorridorRectangle.return_orbit_walk (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) (hno : ¬R.SafeHorizontalCrossing) :
    ∃ w : starLatticeGraph.Walk
        (boundaryDartOutside R.southCorner) (boundaryDartOutside R.northCorner),
      ∀ v ∈ w.support, R.bottom ≤ v.y → v.y ≤ R.top →
        R.Contains v ∧ CorridorBad v := by
  classical
  let f := boundaryDartSuccessorRaw R.augmentedCells
  have hex : ∃ n : ℕ, f^[n] R.southCorner = R.northCorner :=
    R.south_to_north_orbit hl hb
  let n := Nat.find hex
  have hn : f^[n] R.southCorner = R.northCorner := Nat.find_spec hex
  have hbefore : ∀ i < n, f^[i] R.southCorner ≠ R.northCorner :=
    fun i hi => Nat.find_min hex hi
  let p : ℕ → LatticePoint := fun i => boundaryDartOutside (f^[i] R.southCorner)
  have hstep : ∀ i < n, StarAdjacentOrEq (p i) (p (i + 1)) := by
    intro i hi
    change StarAdjacentOrEq (boundaryDartOutside (f^[i] R.southCorner))
      (boundaryDartOutside (f^[i + 1] R.southCorner))
    rw [Function.iterate_succ_apply']
    exact R.augmented_boundary_outside_step hl hb
      (R.augmented_raw_iterate_mem hl hb (R.southCorner_mem hl hb) i)
  obtain ⟨w, hw⟩ := starWalk_of_sequence p n hstep
  have hend : p n = boundaryDartOutside R.northCorner := by
    dsimp [p]
    rw [hn]
  have h0 : p 0 = boundaryDartOutside R.southCorner := rfl
  refine ⟨w.copy h0 hend, ?_⟩
  intro v hv hyl hyu
  obtain ⟨i, hi, hiv⟩ := hw v (by rwa [SimpleGraph.Walk.support_copy] at hv)
  have hbounds : R.bottom ≤ (p i).y ∧ (p i).y ≤ R.top := by
    rw [hiv]
    exact ⟨hyl, hyu⟩
  have hinside : R.Contains (p i) := R.first_return_inside hl hb hno i
    (fun j hj => hbefore j (by omega)) hbounds
  have hbad : CorridorBad (p i) := R.augmented_boundary_outside_bad hl hb
    (R.augmented_raw_iterate_mem hl hb (R.southCorner_mem hl hb) i) hinside
  rw [hiv] at hinside hbad
  exact ⟨hinside, hbad⟩
end
end E1212CrossK
end AlgebraicCorridorOrbitWalk

section AlgebraicCorridorRoughBand
namespace E1212CrossK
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
end E1212CrossK
end AlgebraicCorridorRoughBand

section AlgebraicCorridorLocalizedWitness
namespace E1212CrossK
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
end E1212CrossK
end AlgebraicCorridorLocalizedWitness

section AlgebraicCorridorWalkInterval
namespace E1212CrossK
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
end E1212CrossK
end AlgebraicCorridorWalkInterval

section AlgebraicCorridorBandRestriction
namespace E1212CrossK
noncomputable section
theorem corridor_walk_interval_band
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {i j lower B : ℕ} (hij : i ≤ j)
    (hband : ∀ k, i ≤ k → k ≤ j →
      CorridorBandPoint lower B (walk.getVert k)) :
    ∃ subwalk : starLatticeGraph.Walk (walk.getVert i) (walk.getVert j),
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
theorem exists_corridor_band_subwalk
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {lower B : ℕ} (hB : 2 ≤ B)
    (hstartBelow : start.y ≤ lower)
    (hfinishAbove : lower + B - 1 ≤ finish.y) :
    ∃ bandStart bandFinish : LatticePoint,
      ∃ subwalk : starLatticeGraph.Walk bandStart bandFinish,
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
  obtain ⟨subwalk, hsubBand, hsubSupport⟩ :=
    corridor_walk_interval_band walk hij hband
  exact ⟨walk.getVert i, walk.getVert j, subwalk,
    hiEq, by simpa [upper] using hjUpper, walk.getVert_mem_support i,
    hsubBand, hsubSupport⟩
theorem CorridorRectangle.bad_vertical_crossing_of_no_safe_horizontal
    (R : CorridorRectangle) (hl : 2 < R.left) (hb : 1 < R.bottom)
    (hheight : R.bottom < R.top) (hno : ¬R.SafeHorizontalCrossing) :
    ∃ a b : LatticePoint, a.y = R.bottom ∧ b.y = R.top ∧
      ∃ w : starLatticeGraph.Walk a b,
        ∀ p ∈ w.support, R.Contains p ∧ CorridorBad p := by
  obtain ⟨w, hw⟩ := R.return_orbit_walk hl hb hno
  have hB : 2 ≤ R.top - R.bottom + 1 := by omega
  have hlow : (boundaryDartOutside R.southCorner).y ≤ R.bottom := by
    simp [boundaryDartOutside, southCorner, gridStep]
  have hupp : R.bottom + (R.top - R.bottom + 1) - 1 ≤
      (boundaryDartOutside R.northCorner).y := by
    simp [boundaryDartOutside, northCorner, gridStep]
    omega
  obtain ⟨a, b, v, ha, hb', _, hvBand, hvSub⟩ :=
    exists_corridor_band_subwalk w hB hlow hupp
  refine ⟨a, b, ha, ?_, v, ?_⟩
  · omega
  · intro p hp
    have hband := hvBand p hp
    have hlo : R.bottom ≤ p.y := hband.1
    have hhi : p.y ≤ R.top := by
      have h := hband.2
      omega
    exact hw p (hvSub hp) hlo hhi
end
end E1212CrossK
end AlgebraicCorridorBandRestriction

section TransposeDefs
namespace E1212CrossK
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
end E1212CrossK
end TransposeDefs

section AlgebraicCorridorTranspose
namespace E1212CrossK
noncomputable section
theorem CorridorRectangle.bad_horizontal_crossing_of_no_safe_vertical
    (R : CorridorRectangle) (hb : 2 < R.bottom) (hl : 1 < R.left)
    (hwidth : R.left < R.right) (hno : ¬R.SafeVerticalCrossing) :
    ∃ a b : LatticePoint, a.x = R.left ∧ b.x = R.right ∧
      ∃ w : starLatticeGraph.Walk a b,
        ∀ p ∈ w.support, R.Contains p ∧ CorridorBad p := by
  have hn : ¬R.transpose.SafeHorizontalCrossing :=
    fun h => hno (R.safeVertical_of_transpose_horizontal h)
  obtain ⟨a, b, ha, hbe, w, hw⟩ :=
    R.transpose.bad_vertical_crossing_of_no_safe_horizontal hb hl hwidth hn
  refine ⟨corridorTranspose a, corridorTranspose b, ha, hbe,
    w.map corridorTransposeStarGraphHom, ?_⟩
  intro v hv
  obtain ⟨p, hp, hpv⟩ := walk_mem_support_map corridorTransposeStarGraphHom w hv
  rw [corridorTransposeStarGraphHom_apply] at hpv
  subst hpv
  have hs := hw p hp
  constructor
  · exact (R.transpose_contains (corridorTranspose p)).mp (by simpa using hs.1)
  · intro hsafe
    exact hs.2 ((corridorTranspose_safe p).mp hsafe)
end
end E1212CrossK
end AlgebraicCorridorTranspose

section RosserTruncatedAlternating
namespace E1212CrossK
noncomputable section
open scoped BigOperators
def oddTruncatedAlternatingChoose (m r : Nat) : Int :=
  ∑ k ∈ Finset.range (min (2 * r) (m + 1)),
    (-1 : Int) ^ k * m.choose k
theorem sum_choose_mul_truncated_eq_oddTruncated
    (m r : Nat) :
    (∑ k ∈ Finset.range (m + 1),
      m.choose k •
        (if k < 2 * r then (-1 : Int) ^ k else 0)) =
      oddTruncatedAlternatingChoose m r := by
  simp only [nsmul_eq_mul', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hset :
      (Finset.range (m + 1)).filter (fun k => k < 2 * r) =
        Finset.range (min (2 * r) (m + 1)) := by
    ext k
    simp [and_comm]
  rw [hset]
  unfold oddTruncatedAlternatingChoose
  apply Finset.sum_congr rfl
  intro k _hk
  ring
theorem oddTruncatedAlternatingChoose_le_indicator (m r : Nat) :
    oddTruncatedAlternatingChoose m r ≤ if m = 0 then 1 else 0 := by
  cases r with
  | zero =>
      simp [oddTruncatedAlternatingChoose]
      split_ifs <;> omega
  | succ r =>
      by_cases hm : m < 2 * (r + 1)
      · have hmin : min (2 * (r + 1)) (m + 1) = m + 1 :=
          min_eq_right (by omega)
        rw [oddTruncatedAlternatingChoose, hmin,
          Int.alternating_sum_range_choose]
      · have hmLower : 2 * (r + 1) ≤ m := by omega
        have hmPos : 0 < m := by omega
        let t := 2 * (r + 1) - 1
        have htSucc : t + 1 = 2 * (r + 1) := by
          dsimp [t]
          omega
        have htOdd : Odd t := by
          refine ⟨r, ?_⟩
          dsimp [t]
          omega
        have hmEq : m = (m - 1) + 1 := by omega
        have hmin : min (2 * (r + 1)) (m + 1) = 2 * (r + 1) :=
          min_eq_left (by omega)
        rw [oddTruncatedAlternatingChoose, hmin, ← htSucc, hmEq,
          Int.alternating_sum_range_choose_eq_choose, htOdd.neg_one_pow]
        simp
end
end E1212CrossK
end RosserTruncatedAlternating

section RosserRestrictedPairing
namespace E1212CrossK
noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]
def rosserTruncatedSubsets (factors : Finset α) (r : Nat) : Finset (Finset α) :=
  factors.powerset.filter fun subset => subset.card < 2 * r
def rosserAllowedSubsets
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    Finset (Finset α) :=
  (rosserTruncatedSubsets factors r).filter fun subset => allowed subset
def rosserRemovedSubsets
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    Finset (Finset α) :=
  (rosserTruncatedSubsets factors r).filter fun subset => !allowed subset
def rosserRemovedEven
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    Finset (Finset α) :=
  (rosserRemovedSubsets factors r allowed).filter fun subset => Even subset.card
def rosserRemovedOdd
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    Finset (Finset α) :=
  (rosserRemovedSubsets factors r allowed).filter fun subset => Odd subset.card
def rosserRestrictedAlternatingSum
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) : Int :=
  ∑ subset ∈ rosserAllowedSubsets factors r allowed,
    (-1 : Int) ^ subset.card
omit [DecidableEq α] in
set_option maxHeartbeats 1000000 in
theorem rosserTruncated_alternatingSum_eq_oddTruncated
    (factors : Finset α) (r : Nat) :
    (∑ subset ∈ rosserTruncatedSubsets factors r,
        (-1 : Int) ^ subset.card) =
      oddTruncatedAlternatingChoose factors.card r := by
  unfold rosserTruncatedSubsets
  rw [Finset.sum_filter]
  calc
    (∑ subset ∈ factors.powerset,
        if subset.card < 2 * r then (-1 : Int) ^ subset.card else 0) =
      ∑ k ∈ Finset.range (factors.card + 1),
        factors.card.choose k •
          (if k < 2 * r then (-1 : Int) ^ k else 0) := by
      exact Finset.sum_powerset_apply_card
        (fun k => if k < 2 * r then (-1 : Int) ^ k else 0)
    _ = oddTruncatedAlternatingChoose factors.card r :=
      sum_choose_mul_truncated_eq_oddTruncated factors.card r
set_option maxHeartbeats 1000000 in
theorem rosserRemoved_even_union_odd
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    rosserRemovedEven factors r allowed ∪ rosserRemovedOdd factors r allowed =
      rosserRemovedSubsets factors r allowed := by
  ext subset
  constructor
  · intro h
    rcases Finset.mem_union.mp h with heven | hodd
    · exact (Finset.mem_filter.mp heven).1
    · exact (Finset.mem_filter.mp hodd).1
  · intro h
    rcases Nat.even_or_odd subset.card with heven | hodd
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, heven⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hodd⟩)
omit [DecidableEq α] in
set_option maxHeartbeats 1000000 in
theorem rosserRemoved_even_disjoint_odd
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    Disjoint (rosserRemovedEven factors r allowed)
      (rosserRemovedOdd factors r allowed) := by
  rw [Finset.disjoint_left]
  intro subset heven hodd
  have he := (Finset.mem_filter.mp heven).2
  have ho := (Finset.mem_filter.mp hodd).2
  exact (Nat.not_even_iff_odd.mpr ho) he
set_option maxHeartbeats 1000000 in
theorem rosserRemoved_alternatingSum_eq_card_sub
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    (∑ subset ∈ rosserRemovedSubsets factors r allowed,
        (-1 : Int) ^ subset.card) =
      (rosserRemovedEven factors r allowed).card -
        (rosserRemovedOdd factors r allowed).card := by
  rw [← rosserRemoved_even_union_odd factors r allowed,
    Finset.sum_union (rosserRemoved_even_disjoint_odd factors r allowed)]
  have heven :
      (∑ subset ∈ rosserRemovedEven factors r allowed,
          (-1 : Int) ^ subset.card) =
        (rosserRemovedEven factors r allowed).card := by
    calc
      _ = ∑ _subset ∈ rosserRemovedEven factors r allowed, (1 : Int) := by
        apply Finset.sum_congr rfl
        intro subset hsubset
        exact ((Finset.mem_filter.mp hsubset).2.neg_one_pow)
      _ = _ := by simp
  have hodd :
      (∑ subset ∈ rosserRemovedOdd factors r allowed,
          (-1 : Int) ^ subset.card) =
        -(rosserRemovedOdd factors r allowed).card := by
    calc
      _ = ∑ _subset ∈ rosserRemovedOdd factors r allowed, (-1 : Int) := by
        apply Finset.sum_congr rfl
        intro subset hsubset
        exact ((Finset.mem_filter.mp hsubset).2.neg_one_pow)
      _ = _ := by simp
  rw [heven, hodd]
  rw [sub_eq_add_neg]
omit [DecidableEq α] in
set_option maxHeartbeats 1000000 in
theorem rosserTruncated_alternatingSum_eq_allowed_add_removed
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    (∑ subset ∈ rosserTruncatedSubsets factors r,
        (-1 : Int) ^ subset.card) =
      rosserRestrictedAlternatingSum factors r allowed +
        ∑ subset ∈ rosserRemovedSubsets factors r allowed,
          (-1 : Int) ^ subset.card := by
  unfold rosserRestrictedAlternatingSum rosserAllowedSubsets
    rosserRemovedSubsets
  simpa using (Finset.sum_filter_add_sum_filter_not
    (s := rosserTruncatedSubsets factors r)
    (p := fun subset => allowed subset)
    (f := fun subset => (-1 : Int) ^ subset.card)).symm
set_option maxHeartbeats 1000000 in
theorem rosserRestrictedAlternatingSum_le_truncated_of_card
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool)
    (hpair : (rosserRemovedOdd factors r allowed).card ≤
      (rosserRemovedEven factors r allowed).card) :
    rosserRestrictedAlternatingSum factors r allowed ≤
      ∑ subset ∈ rosserTruncatedSubsets factors r,
        (-1 : Int) ^ subset.card := by
  have hsplit := rosserTruncated_alternatingSum_eq_allowed_add_removed
    factors r allowed
  have hremoved := rosserRemoved_alternatingSum_eq_card_sub
    factors r allowed
  rw [hremoved] at hsplit
  have hpairInt :
      ((rosserRemovedOdd factors r allowed).card : Int) ≤
        (rosserRemovedEven factors r allowed).card := by
    exact_mod_cast hpair
  omega
end
end E1212CrossK
end RosserRestrictedPairing

section E1212Base
namespace E1212CrossK
open scoped BigOperators
open Filter Topology
section DistinctNNActivity
variable {α : Type*} [DecidableEq α]
def finiteDistinctNNActivity (weight : α → NNReal) (pool : Finset α)
    (marked : Nat) : NNReal :=
  ∑ labels ∈ pool.powersetCard marked, ∏ label ∈ labels, weight label
theorem finiteDistinctNNActivity_zero (weight : α → NNReal)
    (pool : Finset α) :
    finiteDistinctNNActivity weight pool 0 = 1 := by
  simp [finiteDistinctNNActivity]
theorem finiteDistinctNNActivity_insert_succ
    (weight : α → NNReal) {label : α} {pool : Finset α}
    (hfresh : label ∉ pool) (marked : Nat) :
    finiteDistinctNNActivity weight (insert label pool) (marked + 1) =
      finiteDistinctNNActivity weight pool (marked + 1) +
        weight label * finiteDistinctNNActivity weight pool marked := by
  classical
  let old := pool.powersetCard (marked + 1)
  let new := (pool.powersetCard marked).image (insert label)
  have hdecomposition :
      (insert label pool).powersetCard (marked + 1) = old ∪ new := by
    simpa [old, new, Nat.succ_eq_add_one] using
      (Finset.powersetCard_succ_insert hfresh marked)
  have hdisjoint : Disjoint old new := by
    refine Finset.disjoint_left.mpr ?_
    intro labels hOld hNew
    obtain ⟨tail, hTail, rfl⟩ := Finset.mem_image.mp hNew
    have hsubset : insert label tail ⊆ pool :=
      (Finset.mem_powersetCard.mp hOld).1
    exact hfresh (hsubset (Finset.mem_insert_self label tail))
  have hinjective : Set.InjOn (insert label)
      (↑(pool.powersetCard marked) : Set (Finset α)) := by
    intro left hLeft right hRight heq
    have hleftFresh : label ∉ left := by
      intro hmem
      exact hfresh ((Finset.mem_powersetCard.mp hLeft).1 hmem)
    have hrightFresh : label ∉ right := by
      intro hmem
      exact hfresh ((Finset.mem_powersetCard.mp hRight).1 hmem)
    have herase := congrArg (fun labels : Finset α => labels.erase label) heq
    simpa [Finset.erase_insert hleftFresh,
      Finset.erase_insert hrightFresh] using herase
  rw [finiteDistinctNNActivity, hdecomposition,
    Finset.sum_union hdisjoint]
  change (∑ labels ∈ old, ∏ prime ∈ labels, weight prime) +
      (∑ labels ∈ new, ∏ prime ∈ labels, weight prime) = _
  have hnew :
      (∑ labels ∈ new, ∏ prime ∈ labels, weight prime) =
        weight label *
          ∑ tail ∈ pool.powersetCard marked,
            ∏ prime ∈ tail, weight prime := by
    dsimp [new]
    rw [Finset.sum_image hinjective]
    calc
      (∑ tail ∈ pool.powersetCard marked,
          ∏ prime ∈ insert label tail, weight prime) =
          ∑ tail ∈ pool.powersetCard marked,
            weight label * ∏ prime ∈ tail, weight prime := by
        apply Finset.sum_congr rfl
        intro tail hTail
        rw [Finset.prod_insert]
        intro hmem
        exact hfresh ((Finset.mem_powersetCard.mp hTail).1 hmem)
      _ = weight label *
          ∑ tail ∈ pool.powersetCard marked,
            ∏ prime ∈ tail, weight prime := by
        rw [Finset.mul_sum]
  rw [hnew]
  rfl
theorem finiteDistinctNNActivity_le_pow_sum
    (weight : α → NNReal) :
    ∀ pool marked,
      finiteDistinctNNActivity weight pool marked ≤
        (∑ label ∈ pool, weight label) ^ marked := by
  intro pool
  induction pool using Finset.induction_on with
  | empty =>
      intro marked
      cases marked with
      | zero => simp [finiteDistinctNNActivity]
      | succ marked =>
          have hempty :
              (∅ : Finset α).powersetCard (marked + 1) = ∅ :=
            Finset.powersetCard_eq_empty.mpr (by simp)
          rw [finiteDistinctNNActivity, hempty]
          simp
  | @insert label pool hfresh ih =>
      intro marked
      cases marked with
      | zero => simp [finiteDistinctNNActivity]
      | succ marked =>
          let total : NNReal := ∑ other ∈ pool, weight other
          have htotal : 0 ≤ total := bot_le
          have hsame := ih (marked + 1)
          have hprevious := ih marked
          have hscaled :
              weight label * finiteDistinctNNActivity weight pool marked ≤
                weight label * total ^ marked :=
            mul_le_mul_of_nonneg_left hprevious (by positivity)
          have hlinear :
              total ^ (marked + 1) + weight label * total ^ marked ≤
                total ^ (marked + 1) +
                  (((marked + 1 : Nat) : NNReal) * total ^ marked) *
                    weight label := by
            have hterm :
                weight label * total ^ marked ≤
                  ((marked + 1 : Nat) : NNReal) * total ^ marked *
                    weight label := by
              calc
              weight label * total ^ marked =
                  1 * (total ^ marked * weight label) := by ring
              _ ≤ ((marked + 1 : Nat) : NNReal) *
                    (total ^ marked * weight label) := by
                apply mul_le_mul_of_nonneg_right
                · exact_mod_cast (Nat.succ_le_succ (Nat.zero_le marked))
                · exact bot_le
              _ = ((marked + 1 : Nat) : NNReal) *
                    total ^ marked * weight label := by ring
            simpa [add_comm] using
              add_le_add_left hterm (total ^ (marked + 1))
          have hbernoulli :
              total ^ (marked + 1) +
                  (((marked + 1 : Nat) : NNReal) * total ^ marked) *
                    weight label ≤
                (total + weight label) ^ (marked + 1) := by
            simpa using pow_add_mul_le_add_pow htotal
              (by positivity : 0 ≤ 2 * total + weight label) (marked + 1)
          calc
            finiteDistinctNNActivity weight (insert label pool)
                (marked + 1) =
              finiteDistinctNNActivity weight pool (marked + 1) +
                weight label *
                  finiteDistinctNNActivity weight pool marked := by
              rw [finiteDistinctNNActivity_insert_succ weight hfresh marked]
            _ ≤ total ^ (marked + 1) +
                weight label * total ^ marked := add_le_add hsame hscaled
            _ ≤ total ^ (marked + 1) +
                (((marked + 1 : Nat) : NNReal) * total ^ marked) *
                  weight label := hlinear
            _ ≤ (total + weight label) ^ (marked + 1) := hbernoulli
            _ = (∑ other ∈ insert label pool, weight other) ^
                (marked + 1) := by
              rw [Finset.sum_insert hfresh]
              dsimp [total]
              rw [add_comm]
theorem factorial_mul_finiteDistinctNNActivity_le_pow_sum
    (weight : α → NNReal) :
    ∀ pool marked,
      (marked.factorial : NNReal) *
          finiteDistinctNNActivity weight pool marked ≤
        (∑ label ∈ pool, weight label) ^ marked := by
  intro pool
  induction pool using Finset.induction_on with
  | empty =>
      intro marked
      cases marked with
      | zero => simp [finiteDistinctNNActivity]
      | succ marked =>
          have hempty :
              (∅ : Finset α).powersetCard (marked + 1) = ∅ :=
            Finset.powersetCard_eq_empty.mpr (by simp)
          rw [finiteDistinctNNActivity, hempty]
          simp
  | @insert label pool hfresh inductionHypothesis =>
      intro marked
      cases marked with
      | zero => simp [finiteDistinctNNActivity]
      | succ marked =>
          let total : NNReal := ∑ other ∈ pool, weight other
          have hsame := inductionHypothesis (marked + 1)
          have hprevious := inductionHypothesis marked
          have hscaled :
              (((marked + 1 : Nat) : NNReal) * weight label) *
                    ((marked.factorial : NNReal) *
                      finiteDistinctNNActivity weight pool marked) ≤
                (((marked + 1 : Nat) : NNReal) * weight label) *
                    total ^ marked :=
            mul_le_mul_of_nonneg_left hprevious (by positivity)
          have hbernoulli :
              total ^ (marked + 1) +
                  (((marked + 1 : Nat) : NNReal) * total ^ marked) *
                    weight label ≤
                (total + weight label) ^ (marked + 1) := by
            simpa using pow_add_mul_le_add_pow (show 0 ≤ total from bot_le)
              (show 0 ≤ 2 * total + weight label from bot_le) (marked + 1)
          calc
            (((marked + 1).factorial : Nat) : NNReal) *
                finiteDistinctNNActivity weight (insert label pool)
                  (marked + 1) =
              (((marked + 1).factorial : Nat) : NNReal) *
                (finiteDistinctNNActivity weight pool (marked + 1) +
                  weight label *
                    finiteDistinctNNActivity weight pool marked) := by
              rw [finiteDistinctNNActivity_insert_succ weight hfresh marked]
            _ = (((marked + 1).factorial : Nat) : NNReal) *
                    finiteDistinctNNActivity weight pool (marked + 1) +
                (((marked + 1 : Nat) : NNReal) * weight label) *
                  ((marked.factorial : NNReal) *
                    finiteDistinctNNActivity weight pool marked) := by
              rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
                Nat.cast_one]
              ring
            _ ≤ total ^ (marked + 1) +
                (((marked + 1 : Nat) : NNReal) * weight label) *
                  total ^ marked := add_le_add hsame hscaled
            _ = total ^ (marked + 1) +
                (((marked + 1 : Nat) : NNReal) * total ^ marked) *
                  weight label := by ring
            _ ≤ (total + weight label) ^ (marked + 1) := hbernoulli
            _ = (∑ other ∈ insert label pool, weight other) ^
                (marked + 1) := by
              rw [Finset.sum_insert hfresh]
              dsimp [total]
              rw [add_comm]
theorem finiteDistinctNNActivity_le_pow_div_factorial
    (weight : α → NNReal) (pool : Finset α) (marked : Nat) :
    finiteDistinctNNActivity weight pool marked ≤
      (∑ label ∈ pool, weight label) ^ marked /
        (marked.factorial : NNReal) := by
  apply (le_div_iff₀ (by positivity : (0 : NNReal) < marked.factorial)).2
  simpa [mul_comm] using
    factorial_mul_finiteDistinctNNActivity_le_pow_sum
      weight pool marked
end DistinctNNActivity
noncomputable section
def iwaniecFactorialTerm (M : Real) (k : Nat) : Real := M ^ k / k.factorial
theorem iwaniecFactorialTerm_nonneg {M : Real} (hM : 0 ≤ M) (k : Nat) :
    0 ≤ iwaniecFactorialTerm M k := by
  unfold iwaniecFactorialTerm
  positivity
theorem iwaniecFactorialTerm_succ (M : Real) (k : Nat) :
    iwaniecFactorialTerm M (k + 1) =
      (M / (k + 1 : Nat)) * iwaniecFactorialTerm M k := by
  unfold iwaniecFactorialTerm
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp
theorem iwaniecFactorialTerm_succ_le_half
    {M : Real} (hM : 0 ≤ M) (k : Nat) (hthreshold : 2 * M ≤ (k + 1 : Nat)) :
    iwaniecFactorialTerm M (k + 1) ≤ (1 / 2 : Real) * iwaniecFactorialTerm M k := by
  rw [iwaniecFactorialTerm_succ]
  apply mul_le_mul_of_nonneg_right _ (iwaniecFactorialTerm_nonneg hM k)
  rw [div_le_iff₀ (by positivity : (0 : Real) < (k + 1 : Nat))]
  linarith
theorem iwaniecFactorialTerm_shift_le_geometric
    {M : Real} (hM : 0 ≤ M) (K j : Nat)
    (hthreshold : 2 * M ≤ (K + 1 : Nat)) :
    iwaniecFactorialTerm M (K + j) ≤
      iwaniecFactorialTerm M K * (1 / 2 : Real) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hKj : ((K + 1 : Nat) : Real) ≤ (K + j + 1 : Nat) := by
        exact_mod_cast (show K + 1 ≤ K + j + 1 by omega)
      have hstep := iwaniecFactorialTerm_succ_le_half hM (K + j)
        (hthreshold.trans hKj)
      have hscaled := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : Real) ≤ 1 / 2)
      simp only [Nat.add_succ, pow_succ]
      nlinarith
theorem iwaniecFactorialTerm_sum_tail_le
    {M : Real} (hM : 0 ≤ M) (K upper : Nat)
    (hthreshold : 2 * M ≤ (K + 1 : Nat)) :
    (∑ k ∈ Finset.Ico K upper, iwaniecFactorialTerm M k) ≤
      2 * iwaniecFactorialTerm M K := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hgeom : (∑ j ∈ Finset.range (upper - K), (1 / 2 : Real) ^ j) ≤ 2 := by
    have h := geom_sum_Ico_le_of_lt_one (x := (1 / 2 : Real))
      (m := 0) (n := upper - K) (by norm_num) (by norm_num)
    norm_num at h
    simpa using h
  calc
    (∑ j ∈ Finset.range (upper - K), iwaniecFactorialTerm M (K + j)) ≤
        ∑ j ∈ Finset.range (upper - K),
          iwaniecFactorialTerm M K * (1 / 2 : Real) ^ j :=
      Finset.sum_le_sum (fun j _hj =>
        iwaniecFactorialTerm_shift_le_geometric hM K j hthreshold)
    _ = iwaniecFactorialTerm M K *
        ∑ j ∈ Finset.range (upper - K), (1 / 2 : Real) ^ j := by rw [Finset.mul_sum]
    _ ≤ iwaniecFactorialTerm M K * 2 :=
      mul_le_mul_of_nonneg_left hgeom (iwaniecFactorialTerm_nonneg hM K)
    _ = 2 * iwaniecFactorialTerm M K := by ring
theorem card_Ioc_filter_dvd_eq_div_sub
    (d lower upper : Nat) (hlower : lower ≤ upper) :
    ((Finset.Ioc lower upper).filter fun value => d ∣ value).card =
      upper / d - lower / d := by
  have hsets :
      ((Finset.Ioc lower upper).filter fun value => d ∣ value) =
        ((Finset.Ioc 0 upper).filter fun value => d ∣ value) \
          ((Finset.Ioc 0 lower).filter fun value => d ∣ value) := by
    ext value
    simp
    omega
  have hsubset :
      ((Finset.Ioc 0 lower).filter fun value => d ∣ value) ⊆
        ((Finset.Ioc 0 upper).filter fun value => d ∣ value) := by
    intro value hvalue
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hvalue ⊢
    exact ⟨⟨hvalue.1.1, hvalue.1.2.trans hlower⟩, hvalue.2⟩
  rw [hsets, Finset.card_sdiff_of_subset hsubset,
    Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div]
theorem intervalDiv_abs_le_one (lower length d : Nat) (hd : d ≠ 0) :
    |((((lower + length) / d - lower / d : Nat)) : Real) - (length : Real) / d| ≤ 1 := by
  have hquot : lower / d ≤ (lower + length) / d := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hquot]
  have hlowerFloor : ((lower / d : Nat) : Real) ≤ (lower : Real) / d := Nat.cast_div_le
  have hlowerCeil : (lower : Real) / d < ((lower / d : Nat) : Real) + 1 := by
    have h := Nat.lt_floor_add_one ((lower : Real) / d)
    rw [Nat.floor_div_eq_div] at h
    exact h
  have hupperFloor : ((((lower + length) / d : Nat) : Real)) ≤
      ((lower + length : Nat) : Real) / d := Nat.cast_div_le
  have hupperCeil : ((lower + length : Nat) : Real) / d <
      (((lower + length) / d : Nat) : Real) + 1 := by
    have h := Nat.lt_floor_add_one (((lower + length : Nat) : Real) / d)
    rw [Nat.floor_div_eq_div] at h
    exact h
  have hsplit : ((lower + length : Nat) : Real) / d = (lower : Real) / d + (length : Real) / d := by
    push_cast
    ring
  rw [abs_le]
  constructor <;> rw [hsplit] at hupperFloor hupperCeil <;> linarith
end
end E1212CrossK
end E1212Base

section AlgebraicCorridorBonferroni
namespace E1212CrossK
noncomputable section
open scoped BigOperators
def evenTruncatedAlternatingChoose (m r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (min (2 * r + 1) (m + 1)),
    (-1 : ℤ) ^ k * m.choose k
theorem indicator_le_evenTruncatedAlternatingChoose (m r : ℕ) :
    (if m = 0 then 1 else 0) ≤ evenTruncatedAlternatingChoose m r := by
  by_cases hm : m < 2 * r + 1
  · have hmin : min (2 * r + 1) (m + 1) = m + 1 := min_eq_right (by omega)
    rw [evenTruncatedAlternatingChoose, hmin,
      Int.alternating_sum_range_choose]
  · have hmLower : 2 * r + 1 ≤ m := by omega
    have hmPos : 0 < m := by omega
    let t := 2 * r
    have htSucc : t + 1 = 2 * r + 1 := by rfl
    have htEven : Even t := by
      refine ⟨r, ?_⟩
      dsimp [t]
      omega
    have hmEq : m = (m - 1) + 1 := by omega
    have hmin : min (2 * r + 1) (m + 1) = 2 * r + 1 :=
      min_eq_left (by omega)
    rw [evenTruncatedAlternatingChoose, hmin, ← htSucc, hmEq,
      Int.alternating_sum_range_choose_eq_choose, htEven.neg_one_pow]
    simp
theorem sum_choose_mul_evenTruncated_eq (m r : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      m.choose k •
        (if k < 2 * r + 1 then (-1 : ℤ) ^ k else 0)) =
      evenTruncatedAlternatingChoose m r := by
  simp only [nsmul_eq_mul', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hset :
      (Finset.range (m + 1)).filter (fun k => k < 2 * r + 1) =
        Finset.range (min (2 * r + 1) (m + 1)) := by
    ext k
    simp [and_comm]
  rw [hset]
  unfold evenTruncatedAlternatingChoose
  apply Finset.sum_congr rfl
  intro k hk
  ring
def corridorEvenTruncatedSubsets
    {α : Type*} [DecidableEq α] (factors : Finset α) (r : ℕ) :
    Finset (Finset α) :=
  factors.powerset.filter fun subset => subset.card < 2 * r + 1
theorem corridorEvenTruncated_alternatingSum_eq
    {α : Type*} [DecidableEq α] (factors : Finset α) (r : ℕ) :
    (∑ subset ∈ corridorEvenTruncatedSubsets factors r,
      (-1 : ℤ) ^ subset.card) =
      evenTruncatedAlternatingChoose factors.card r := by
  unfold corridorEvenTruncatedSubsets
  rw [Finset.sum_filter]
  calc
    (∑ subset ∈ factors.powerset,
        if subset.card < 2 * r + 1 then (-1 : ℤ) ^ subset.card else 0) =
      ∑ k ∈ Finset.range (factors.card + 1),
        factors.card.choose k •
          (if k < 2 * r + 1 then (-1 : ℤ) ^ k else 0) := by
      exact Finset.sum_powerset_apply_card
        (fun k => if k < 2 * r + 1 then (-1 : ℤ) ^ k else 0)
    _ = _ := sum_choose_mul_evenTruncated_eq _ _
def corridorAvoidsPrimeState (Q : Finset ℕ) (n : ℕ) : Prop :=
  ∀ q ∈ Q, ¬q ∣ n
noncomputable def corridorActivePrimeFactors (Q : Finset ℕ) (n : ℕ) : Finset ℕ :=
  Q.filter (fun q => q ∣ n)
def corridorLowerBonferroniWeight (Q : Finset ℕ) (r n : ℕ) : ℤ :=
  oddTruncatedAlternatingChoose (corridorActivePrimeFactors Q n).card r
def corridorUpperBonferroniWeight (Q : Finset ℕ) (r n : ℕ) : ℤ :=
  evenTruncatedAlternatingChoose (corridorActivePrimeFactors Q n).card r
noncomputable def corridorAvoidsIndicator (Q : Finset ℕ) (n : ℕ) : ℤ := by
  classical
  exact if corridorAvoidsPrimeState Q n then 1 else 0
theorem corridorActivePrimeFactors_card_eq_zero_iff
    (Q : Finset ℕ) (n : ℕ) :
    (corridorActivePrimeFactors Q n).card = 0 ↔ corridorAvoidsPrimeState Q n := by
  classical
  rw [Finset.card_eq_zero]
  simp [corridorActivePrimeFactors, corridorAvoidsPrimeState]
theorem corridorLowerBonferroniWeight_le_indicator
    (Q : Finset ℕ) (r n : ℕ) :
    corridorLowerBonferroniWeight Q r n ≤
      corridorAvoidsIndicator Q n := by
  classical
  unfold corridorAvoidsIndicator
  unfold corridorLowerBonferroniWeight
  rw [← corridorActivePrimeFactors_card_eq_zero_iff]
  have hbase := oddTruncatedAlternatingChoose_le_indicator
    (corridorActivePrimeFactors Q n).card r
  by_cases hzero : (corridorActivePrimeFactors Q n).card = 0
  · simpa [hzero] using hbase
  · simpa [hzero] using hbase
theorem corridor_indicator_le_UpperBonferroniWeight
    (Q : Finset ℕ) (r n : ℕ) :
    corridorAvoidsIndicator Q n ≤
      corridorUpperBonferroniWeight Q r n := by
  classical
  unfold corridorAvoidsIndicator
  unfold corridorUpperBonferroniWeight
  rw [← corridorActivePrimeFactors_card_eq_zero_iff]
  have hbase := indicator_le_evenTruncatedAlternatingChoose
    (corridorActivePrimeFactors Q n).card r
  by_cases hzero : (corridorActivePrimeFactors Q n).card = 0
  · simpa [hzero] using hbase
  · simpa [hzero] using hbase
noncomputable def corridorInterval (lower T : ℕ) : Finset ℕ :=
  (Finset.range T).image (fun i => lower + i)
noncomputable def corridorPrimeStateAvoidingInterval
    (Q : Finset ℕ) (lower T : ℕ) : Finset ℕ := by
  classical
  exact (corridorInterval lower T).filter (corridorAvoidsPrimeState Q)
theorem corridor_lowerBonferroni_sum_le_avoiding_card
    (Q : Finset ℕ) (r lower T : ℕ) :
    (∑ n ∈ corridorInterval lower T,
      corridorLowerBonferroniWeight Q r n) ≤
      (corridorPrimeStateAvoidingInterval Q lower T).card := by
  classical
  rw [corridorPrimeStateAvoidingInterval, Finset.card_filter,
    Nat.cast_sum]
  apply Finset.sum_le_sum
  intro n hn
  simpa [corridorAvoidsIndicator] using
    corridorLowerBonferroniWeight_le_indicator Q r n
theorem corridor_avoiding_card_le_upperBonferroni_sum
    (Q : Finset ℕ) (r lower T : ℕ) :
    ((corridorPrimeStateAvoidingInterval Q lower T).card : ℤ) ≤
      ∑ n ∈ corridorInterval lower T,
        corridorUpperBonferroniWeight Q r n := by
  classical
  rw [corridorPrimeStateAvoidingInterval, Finset.card_filter,
    Nat.cast_sum]
  apply Finset.sum_le_sum
  intro n hn
  simpa [corridorAvoidsIndicator] using
    corridor_indicator_le_UpperBonferroniWeight Q r n
def corridorSubsetDivides (subset : Finset ℕ) (n : ℕ) : Prop :=
  ∀ q ∈ subset, q ∣ n
noncomputable def corridorDividingTruncatedSubsets
    (Q : Finset ℕ) (r n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (rosserTruncatedSubsets Q r).filter (fun subset =>
    corridorSubsetDivides subset n)
noncomputable def corridorDividingEvenTruncatedSubsets
    (Q : Finset ℕ) (r n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (corridorEvenTruncatedSubsets Q r).filter (fun subset =>
    corridorSubsetDivides subset n)
theorem corridorDividingTruncatedSubsets_eq
    (Q : Finset ℕ) (r n : ℕ) :
    corridorDividingTruncatedSubsets Q r n =
      rosserTruncatedSubsets (corridorActivePrimeFactors Q n) r := by
  classical
  ext subset
  constructor
  · intro h
    obtain ⟨h1, hdiv⟩ := Finset.mem_filter.mp h
    obtain ⟨hpow, hcard⟩ := Finset.mem_filter.mp h1
    have hsub := Finset.mem_powerset.mp hpow
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hcard⟩
    intro q hq
    exact Finset.mem_filter.mpr ⟨hsub hq, hdiv q hq⟩
  · intro h
    obtain ⟨hpow, hcard⟩ := Finset.mem_filter.mp h
    have hsub := Finset.mem_powerset.mp hpow
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hcard⟩, ?_⟩
    · intro q hq
      exact (Finset.mem_filter.mp (hsub hq)).1
    · intro q hq
      exact (Finset.mem_filter.mp (hsub hq)).2
theorem corridorDividingEvenTruncatedSubsets_eq
    (Q : Finset ℕ) (r n : ℕ) :
    corridorDividingEvenTruncatedSubsets Q r n =
      corridorEvenTruncatedSubsets (corridorActivePrimeFactors Q n) r := by
  classical
  ext subset
  constructor
  · intro h
    obtain ⟨h1, hdiv⟩ := Finset.mem_filter.mp h
    obtain ⟨hpow, hcard⟩ := Finset.mem_filter.mp h1
    have hsub := Finset.mem_powerset.mp hpow
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hcard⟩
    intro q hq
    exact Finset.mem_filter.mpr ⟨hsub hq, hdiv q hq⟩
  · intro h
    obtain ⟨hpow, hcard⟩ := Finset.mem_filter.mp h
    have hsub := Finset.mem_powerset.mp hpow
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hcard⟩, ?_⟩
    · intro q hq
      exact (Finset.mem_filter.mp (hsub hq)).1
    · intro q hq
      exact (Finset.mem_filter.mp (hsub hq)).2
theorem corridorLowerBonferroniWeight_eq_subset_sum
    (Q : Finset ℕ) (r n : ℕ) :
    corridorLowerBonferroniWeight Q r n =
      ∑ subset ∈ corridorDividingTruncatedSubsets Q r n,
        (-1 : ℤ) ^ subset.card := by
  unfold corridorLowerBonferroniWeight
  rw [corridorDividingTruncatedSubsets_eq,
    rosserTruncated_alternatingSum_eq_oddTruncated]
theorem corridorUpperBonferroniWeight_eq_subset_sum
    (Q : Finset ℕ) (r n : ℕ) :
    corridorUpperBonferroniWeight Q r n =
      ∑ subset ∈ corridorDividingEvenTruncatedSubsets Q r n,
        (-1 : ℤ) ^ subset.card := by
  unfold corridorUpperBonferroniWeight
  rw [corridorDividingEvenTruncatedSubsets_eq,
    corridorEvenTruncated_alternatingSum_eq]
noncomputable def corridorSubsetMultipleCount
    (subset : Finset ℕ) (lower T : ℕ) : ℕ := by
  classical
  exact ((corridorInterval lower T).filter (corridorSubsetDivides subset)).card
theorem corridor_lowerBonferroni_sum_eq_subset_multiple_sum
    (Q : Finset ℕ) (r lower T : ℕ) :
    (∑ n ∈ corridorInterval lower T,
      corridorLowerBonferroniWeight Q r n) =
      ∑ subset ∈ rosserTruncatedSubsets Q r,
        (-1 : ℤ) ^ subset.card * corridorSubsetMultipleCount subset lower T := by
  classical
  simp_rw [corridorLowerBonferroniWeight_eq_subset_sum,
    corridorDividingTruncatedSubsets, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro subset hsubset
  unfold corridorSubsetMultipleCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hdiv : corridorSubsetDivides subset n
  · simp [hdiv]
  · simp [hdiv]
theorem corridor_upperBonferroni_sum_eq_subset_multiple_sum
    (Q : Finset ℕ) (r lower T : ℕ) :
    (∑ n ∈ corridorInterval lower T,
      corridorUpperBonferroniWeight Q r n) =
      ∑ subset ∈ corridorEvenTruncatedSubsets Q r,
        (-1 : ℤ) ^ subset.card * corridorSubsetMultipleCount subset lower T := by
  classical
  simp_rw [corridorUpperBonferroniWeight_eq_subset_sum,
    corridorDividingEvenTruncatedSubsets, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro subset hsubset
  unfold corridorSubsetMultipleCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hdiv : corridorSubsetDivides subset n
  · simp [hdiv]
  · simp [hdiv]
theorem corridorSubsetDivides_iff_prod_dvd
    {Q subset : Finset ℕ} (hsubset : subset ⊆ Q)
    (hprime : ∀ q ∈ Q, q.Prime) (n : ℕ) :
    corridorSubsetDivides subset n ↔ (∏ q ∈ subset, q) ∣ n := by
  classical
  constructor
  · intro hdiv
    induction subset using Finset.induction_on with
    | empty => simp
    | @insert p subset hpnot ih =>
        rw [Finset.prod_insert hpnot]
        have hpQ : p ∈ Q := hsubset (Finset.mem_insert_self p subset)
        have hsQ : subset ⊆ Q := fun q hq => hsubset (Finset.mem_insert_of_mem hq)
        have hpPrime := hprime p hpQ
        have hcop : Nat.Coprime p (∏ q ∈ subset, q) := by
          rw [Nat.coprime_prod_right_iff]
          intro q hq
          have hqPrime := hprime q (hsQ hq)
          apply (Nat.coprime_primes hpPrime hqPrime).2
          intro hpq
          apply hpnot
          simpa [hpq] using hq
        apply hcop.mul_dvd_of_dvd_of_dvd
        · exact hdiv p (Finset.mem_insert_self _ _)
        · apply ih hsQ
          intro q hq
          exact hdiv q (Finset.mem_insert_of_mem hq)
  · intro hprod q hq
    exact (Finset.dvd_prod_of_mem (fun x => x) hq).trans hprod
theorem corridorInterval_eq_Ico (lower T : ℕ) :
    corridorInterval lower T = Finset.Ico lower (lower + T) := by
  classical
  ext n
  simp only [corridorInterval, Finset.mem_image, Finset.mem_range,
    Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
  · rintro ⟨hnLower, hnUpper⟩
    exact ⟨n - lower, by omega, by omega⟩
theorem corridorSubsetMultipleCount_eq_dvd
    {Q subset : Finset ℕ} (hsubset : subset ⊆ Q)
    (hprime : ∀ q ∈ Q, q.Prime) (lower T : ℕ) :
    corridorSubsetMultipleCount subset lower T =
      ((Finset.Ico lower (lower + T)).filter
        (fun n => (∏ q ∈ subset, q) ∣ n)).card := by
  classical
  unfold corridorSubsetMultipleCount
  rw [corridorInterval_eq_Ico]
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => corridorSubsetDivides_iff_prod_dvd hsubset hprime n)
theorem corridorSubsetMultipleCount_error
    {Q subset : Finset ℕ} (hsubset : subset ⊆ Q)
    (hprime : ∀ q ∈ Q, q.Prime) {lower : ℕ} (hlower : 0 < lower) (T : ℕ) :
    |(corridorSubsetMultipleCount subset lower T : ℝ) -
        (T : ℝ) / ((∏ q ∈ subset, q) : ℕ)| ≤ 1 := by
  classical
  let d : ℕ := ∏ q ∈ subset, q
  let lowerBase := lower - 1
  have hdPos : 0 < d := by
    dsimp [d]
    exact Finset.prod_pos fun q hq => (hprime q (hsubset hq)).pos
  have hd : d ≠ 0 := hdPos.ne'
  have hinterval : Finset.Ico lower (lower + T) =
      Finset.Ioc lowerBase (lowerBase + T) := by
    ext n
    dsimp [lowerBase]
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [corridorSubsetMultipleCount_eq_dvd hsubset hprime, hinterval,
    card_Ioc_filter_dvd_eq_div_sub d lowerBase (lowerBase + T) (by omega)]
  have hrem := intervalDiv_abs_le_one lowerBase T d hd
  dsimp [d] at hrem ⊢
  exact hrem
noncomputable def corridorTruncatedEulerMain
    (Q : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ subset ∈ rosserTruncatedSubsets Q r,
    (-1 : ℝ) ^ subset.card / (((∏ q ∈ subset, q) : ℕ) : ℝ)
noncomputable def corridorEvenTruncatedEulerMain
    (Q : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ subset ∈ corridorEvenTruncatedSubsets Q r,
    (-1 : ℝ) ^ subset.card / (((∏ q ∈ subset, q) : ℕ) : ℝ)
noncomputable def corridorEulerProduct (Q : Finset ℕ) : ℝ :=
  ∏ q ∈ Q, (1 - (q : ℝ)⁻¹)
theorem corridorEulerProduct_eq_powerset_sum (Q : Finset ℕ) :
    corridorEulerProduct Q =
      ∑ subset ∈ Q.powerset,
        (-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ) := by
  classical
  unfold corridorEulerProduct
  rw [show (∏ q ∈ Q, (1 - (q : ℝ)⁻¹)) =
      ∏ q ∈ Q, (1 + (-(q : ℝ)⁻¹)) by
        apply Finset.prod_congr rfl
        intro q hq
        ring]
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro subset hsubset
  rw [Finset.prod_neg]
  simp only [Finset.prod_inv_distrib, Nat.cast_prod]
  ring
noncomputable def corridorPowersetTail
    (Q : Finset ℕ) (K : ℕ) : Finset (Finset ℕ) := by
  classical
  exact Q.powerset.filter (fun subset => K ≤ subset.card)
noncomputable def corridorPowersetTailMass
    (Q : Finset ℕ) (K : ℕ) : ℝ :=
  ∑ subset ∈ corridorPowersetTail Q K,
    (1 : ℝ) / (((∏ q ∈ subset, q) : ℕ) : ℝ)
theorem corridorEulerProduct_eq_truncated_add_tail
    (Q : Finset ℕ) (r : ℕ) :
    corridorEulerProduct Q = corridorTruncatedEulerMain Q r +
      ∑ subset ∈ corridorPowersetTail Q (2 * r),
        (-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ) := by
  classical
  rw [corridorEulerProduct_eq_powerset_sum]
  unfold corridorTruncatedEulerMain corridorPowersetTail rosserTruncatedSubsets
  have hsplit := Finset.sum_filter_add_sum_filter_not Q.powerset
    (fun subset : Finset ℕ => subset.card < 2 * r)
    (fun subset => (-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ))
  simpa only [not_lt] using hsplit.symm
theorem corridorEulerProduct_eq_evenTruncated_add_tail
    (Q : Finset ℕ) (r : ℕ) :
    corridorEulerProduct Q = corridorEvenTruncatedEulerMain Q r +
      ∑ subset ∈ corridorPowersetTail Q (2 * r + 1),
        (-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ) := by
  classical
  rw [corridorEulerProduct_eq_powerset_sum]
  unfold corridorEvenTruncatedEulerMain corridorPowersetTail
    corridorEvenTruncatedSubsets
  have hsplit := Finset.sum_filter_add_sum_filter_not Q.powerset
    (fun subset : Finset ℕ => subset.card < 2 * r + 1)
    (fun subset => (-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ))
  simpa only [not_lt] using hsplit.symm
theorem corridor_truncatedEulerMain_error_le_tailMass
    (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime) (r : ℕ) :
    |corridorEulerProduct Q - corridorTruncatedEulerMain Q r| ≤
      corridorPowersetTailMass Q (2 * r) := by
  rw [corridorEulerProduct_eq_truncated_add_tail, add_sub_cancel_left]
  unfold corridorPowersetTailMass
  calc
    |∑ subset ∈ corridorPowersetTail Q (2 * r),
        (-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ)| ≤
      ∑ subset ∈ corridorPowersetTail Q (2 * r),
        |(-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ subset ∈ corridorPowersetTail Q (2 * r),
        (1 : ℝ) / (((∏ q ∈ subset, q) : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro subset hsubset
      have hsubQ : subset ⊆ Q := by
        exact (Finset.mem_filter.mp hsubset).1 |> Finset.mem_powerset.mp
      have hprodPos : (0 : ℝ) < ((∏ q ∈ subset, q) : ℕ) := by
        exact_mod_cast Finset.prod_pos (fun q hq => (hprime q (hsubQ hq)).pos)
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hprodPos]
theorem corridor_evenTruncatedEulerMain_error_le_tailMass
    (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime) (r : ℕ) :
    |corridorEulerProduct Q - corridorEvenTruncatedEulerMain Q r| ≤
      corridorPowersetTailMass Q (2 * r + 1) := by
  rw [corridorEulerProduct_eq_evenTruncated_add_tail, add_sub_cancel_left]
  unfold corridorPowersetTailMass
  calc
    |∑ subset ∈ corridorPowersetTail Q (2 * r + 1),
        (-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ)| ≤
      ∑ subset ∈ corridorPowersetTail Q (2 * r + 1),
        |(-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ subset ∈ corridorPowersetTail Q (2 * r + 1),
        (1 : ℝ) / (((∏ q ∈ subset, q) : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro subset hsubset
      have hsubQ : subset ⊆ Q := by
        exact (Finset.mem_filter.mp hsubset).1 |> Finset.mem_powerset.mp
      have hprodPos : (0 : ℝ) < ((∏ q ∈ subset, q) : ℕ) := by
        exact_mod_cast Finset.prod_pos (fun q hq => (hprime q (hsubQ hq)).pos)
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hprodPos]
theorem corridor_lowerBonferroni_main_sub_card_le
    (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (r : ℕ) {lower : ℕ} (hlower : 0 < lower) (T : ℕ) :
    (T : ℝ) * corridorTruncatedEulerMain Q r -
        (rosserTruncatedSubsets Q r).card ≤
      ((∑ n ∈ corridorInterval lower T,
        corridorLowerBonferroniWeight Q r n : ℤ) : ℝ) := by
  classical
  have hsum := corridor_lowerBonferroni_sum_eq_subset_multiple_sum Q r lower T
  have hsumR := congrArg (fun z : ℤ => (z : ℝ)) hsum
  push_cast at hsumR
  have hcast : ((∑ n ∈ corridorInterval lower T,
      corridorLowerBonferroniWeight Q r n : ℤ) : ℝ) =
      ∑ n ∈ corridorInterval lower T,
        (corridorLowerBonferroniWeight Q r n : ℝ) := by push_cast; rfl
  rw [hcast, hsumR]
  have hterm : ∀ subset ∈ rosserTruncatedSubsets Q r,
      (-1 : ℝ) ^ subset.card *
          ((T : ℝ) / ((∏ q ∈ subset, q) : ℕ)) - 1 ≤
        (-1 : ℝ) ^ subset.card *
          corridorSubsetMultipleCount subset lower T := by
    intro subset hsubset
    have hsubQ : subset ⊆ Q := by
      exact (Finset.mem_filter.mp hsubset).1 |> Finset.mem_powerset.mp
    have herr := corridorSubsetMultipleCount_error hsubQ hprime hlower T
    rw [abs_le] at herr
    rcases Nat.even_or_odd subset.card with heven | hodd
    · rw [heven.neg_one_pow]
      norm_num at herr ⊢
      linarith
    · rw [hodd.neg_one_pow]
      norm_num at herr ⊢
      linarith
  calc
    (T : ℝ) * corridorTruncatedEulerMain Q r -
        (rosserTruncatedSubsets Q r).card =
      ∑ subset ∈ rosserTruncatedSubsets Q r,
        ((-1 : ℝ) ^ subset.card *
          ((T : ℝ) / ((∏ q ∈ subset, q) : ℕ)) - 1) := by
      unfold corridorTruncatedEulerMain
      rw [Finset.mul_sum]
      have hones : ((rosserTruncatedSubsets Q r).card : ℝ) =
          ∑ _subset ∈ rosserTruncatedSubsets Q r, (1 : ℝ) := by simp
      rw [hones, ← Finset.sum_sub_distrib]
      push_cast
      apply Finset.sum_congr rfl
      intro subset hsubset
      ring
    _ ≤ ∑ subset ∈ rosserTruncatedSubsets Q r,
        (-1 : ℝ) ^ subset.card *
          corridorSubsetMultipleCount subset lower T := by
      apply Finset.sum_le_sum
      intro subset hsubset
      exact hterm subset hsubset
theorem corridor_upperBonferroni_le_main_add_card
    (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (r : ℕ) {lower : ℕ} (hlower : 0 < lower) (T : ℕ) :
    ((∑ n ∈ corridorInterval lower T,
        corridorUpperBonferroniWeight Q r n : ℤ) : ℝ) ≤
      (T : ℝ) * corridorEvenTruncatedEulerMain Q r +
        (corridorEvenTruncatedSubsets Q r).card := by
  classical
  have hsum := corridor_upperBonferroni_sum_eq_subset_multiple_sum Q r lower T
  have hsumR := congrArg (fun z : ℤ => (z : ℝ)) hsum
  push_cast at hsumR
  have hcast : ((∑ n ∈ corridorInterval lower T,
      corridorUpperBonferroniWeight Q r n : ℤ) : ℝ) =
      ∑ n ∈ corridorInterval lower T,
        (corridorUpperBonferroniWeight Q r n : ℝ) := by push_cast; rfl
  rw [hcast, hsumR]
  have hterm : ∀ subset ∈ corridorEvenTruncatedSubsets Q r,
      (-1 : ℝ) ^ subset.card *
          corridorSubsetMultipleCount subset lower T ≤
        (-1 : ℝ) ^ subset.card *
          ((T : ℝ) / ((∏ q ∈ subset, q) : ℕ)) + 1 := by
    intro subset hsubset
    have hsubQ : subset ⊆ Q := by
      exact (Finset.mem_filter.mp hsubset).1 |> Finset.mem_powerset.mp
    have herr := corridorSubsetMultipleCount_error hsubQ hprime hlower T
    rw [abs_le] at herr
    rcases Nat.even_or_odd subset.card with heven | hodd
    · rw [heven.neg_one_pow]
      norm_num at herr ⊢
      linarith
    · rw [hodd.neg_one_pow]
      norm_num at herr ⊢
      linarith
  calc
    (∑ subset ∈ corridorEvenTruncatedSubsets Q r,
        (-1 : ℝ) ^ subset.card *
          corridorSubsetMultipleCount subset lower T) ≤
      ∑ subset ∈ corridorEvenTruncatedSubsets Q r,
        ((-1 : ℝ) ^ subset.card *
          ((T : ℝ) / ((∏ q ∈ subset, q) : ℕ)) + 1) := by
      apply Finset.sum_le_sum
      intro subset hsubset
      exact hterm subset hsubset
    _ = (T : ℝ) * corridorEvenTruncatedEulerMain Q r +
        (corridorEvenTruncatedSubsets Q r).card := by
      unfold corridorEvenTruncatedEulerMain
      rw [Finset.mul_sum]
      have hones : ((corridorEvenTruncatedSubsets Q r).card : ℝ) =
          ∑ _subset ∈ corridorEvenTruncatedSubsets Q r, (1 : ℝ) := by simp
      rw [hones, ← Finset.sum_add_distrib]
      push_cast
      apply Finset.sum_congr rfl
      intro subset hsubset
      ring
end
end E1212CrossK
end AlgebraicCorridorBonferroni

section AlgebraicCorridorBonferroniTail
namespace E1212CrossK
noncomputable section
open scoped BigOperators NNReal
noncomputable def corridorElementaryMass (Q : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ subset ∈ Q.powersetCard k,
    (1 : ℝ) / (((∏ q ∈ subset, q) : ℕ) : ℝ)
noncomputable def corridorPrimeReciprocalMass (Q : Finset ℕ) : ℝ :=
  ∑ q ∈ Q, (q : ℝ)⁻¹
theorem corridorPowersetTailMass_antitone
    (Q : Finset ℕ) {K L : ℕ} (hKL : K ≤ L) :
    corridorPowersetTailMass Q L ≤ corridorPowersetTailMass Q K := by
  classical
  unfold corridorPowersetTailMass corridorPowersetTail
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro subset hsubset
    rw [Finset.mem_filter] at hsubset ⊢
    exact ⟨hsubset.1, hKL.trans hsubset.2⟩
  · intro subset hsubset hnot
    positivity
theorem corridorPowersetTailMass_eq_sum_elementary
    (Q : Finset ℕ) (K : ℕ) :
    corridorPowersetTailMass Q K =
      ∑ k ∈ Finset.Ico K (Q.card + 1), corridorElementaryMass Q k := by
  classical
  unfold corridorPowersetTailMass
  let tail := corridorPowersetTail Q K
  have hmaps : ∀ subset ∈ tail,
      subset.card ∈ Finset.Ico K (Q.card + 1) := by
    intro subset hsubset
    have hs := Finset.mem_filter.mp hsubset
    have hsubQ := Finset.mem_powerset.mp hs.1
    exact Finset.mem_Ico.mpr ⟨hs.2, Nat.lt_succ_of_le (Finset.card_le_card hsubQ)⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps
    (fun subset : Finset ℕ =>
      (1 : ℝ) / (((∏ q ∈ subset, q) : ℕ) : ℝ))
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro k hk
  unfold corridorElementaryMass
  apply Finset.sum_congr
  · ext subset
    simp only [tail, corridorPowersetTail, Finset.mem_filter,
      Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hK⟩, hcard⟩
      exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩
      have hkLower := (Finset.mem_Ico.mp hk).1
      exact ⟨⟨hsub, by omega⟩, hcard⟩
  · intro subset hsubset
    rfl
noncomputable def corridorReciprocalWeightNN (q : ℕ) : NNReal :=
  (q : NNReal)⁻¹
theorem corridorElementaryMass_le_factorialTerm
    (Q : Finset ℕ) (k : ℕ) :
    corridorElementaryMass Q k ≤
      corridorPrimeReciprocalMass Q ^ k / (k.factorial : ℝ) := by
  have hnn := finiteDistinctNNActivity_le_pow_div_factorial
    corridorReciprocalWeightNN Q k
  have hleft : (finiteDistinctNNActivity corridorReciprocalWeightNN Q k : ℝ) =
      corridorElementaryMass Q k := by
    unfold corridorElementaryMass finiteDistinctNNActivity corridorReciprocalWeightNN
    push_cast
    apply Finset.sum_congr rfl
    intro subset hsubset
    rw [Finset.prod_inv_distrib]
    rw [one_div]
  have hsum : ((∑ label ∈ Q, corridorReciprocalWeightNN label : NNReal) : ℝ) =
      corridorPrimeReciprocalMass Q := by
    unfold corridorPrimeReciprocalMass corridorReciprocalWeightNN
    simp only [NNReal.coe_sum, NNReal.coe_inv, NNReal.coe_natCast]
  have hnnR : (finiteDistinctNNActivity corridorReciprocalWeightNN Q k : ℝ) ≤
      (((∑ label ∈ Q, corridorReciprocalWeightNN label) ^ k /
        (k.factorial : NNReal) : NNReal) : ℝ) := by
    exact_mod_cast hnn
  rw [hleft, NNReal.coe_div, NNReal.coe_pow, hsum,
    NNReal.coe_natCast] at hnnR
  exact hnnR
theorem corridorPowersetTailMass_le_factorialTail
    (Q : Finset ℕ) (K : ℕ) :
    corridorPowersetTailMass Q K ≤
      ∑ k ∈ Finset.Ico K (Q.card + 1),
        iwaniecFactorialTerm (corridorPrimeReciprocalMass Q) k := by
  rw [corridorPowersetTailMass_eq_sum_elementary]
  apply Finset.sum_le_sum
  intro k hk
  exact corridorElementaryMass_le_factorialTerm Q k
theorem corridorPowersetTailMass_le_twice_first
    (Q : Finset ℕ) (K : ℕ)
    (hthreshold : 2 * corridorPrimeReciprocalMass Q ≤ (K + 1 : ℕ)) :
    corridorPowersetTailMass Q K ≤
      2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q) K := by
  have hmass : 0 ≤ corridorPrimeReciprocalMass Q := by
    unfold corridorPrimeReciprocalMass
    positivity
  exact (corridorPowersetTailMass_le_factorialTail Q K).trans
    (iwaniecFactorialTerm_sum_tail_le hmass K (Q.card + 1) hthreshold)
end
end E1212CrossK
end AlgebraicCorridorBonferroniTail

section AlgebraicCorridorBonferroniCard
namespace E1212CrossK
noncomputable section
open scoped BigOperators
theorem powerset_filter_card_lt_le
    {α : Type*} [DecidableEq α] (Q : Finset α) (K : ℕ) :
    (Q.powerset.filter fun subset => subset.card < K).card ≤
      K * (Q.card + 1) ^ K := by
  classical
  rw [Finset.card_filter]
  have hregroup := Finset.sum_powerset_apply_card
    (fun k : ℕ => if k < K then 1 else 0) (x := Q)
  simp only [nsmul_eq_mul, mul_ite, mul_one, mul_zero] at hregroup
  rw [hregroup]
  calc
    (∑ k ∈ Finset.range (Q.card + 1),
        if k < K then Q.card.choose k else 0) ≤
      ∑ k ∈ Finset.range (Q.card + 1),
        if k < K then (Q.card + 1) ^ K else 0 := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hkK : k < K
      · simp only [hkK, if_true]
        exact (Nat.choose_le_pow Q.card k).trans
          ((Nat.pow_le_pow_left Q.card.le_succ k).trans
            (Nat.pow_le_pow_right (by omega : 0 < Q.card + 1) hkK.le))
      · simp [hkK]
    _ = ((Finset.range (Q.card + 1)).filter fun k => k < K).card *
        (Q.card + 1) ^ K := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ K * (Q.card + 1) ^ K := by
      apply Nat.mul_le_mul_right
      have hsub : ((Finset.range (Q.card + 1)).filter fun k => k < K) ⊆
          Finset.range K := by
        intro k hk
        rw [Finset.mem_filter] at hk
        exact Finset.mem_range.mpr hk.2
      simpa using Finset.card_le_card hsub
theorem rosserTruncatedSubsets_card_le (Q : Finset ℕ) (r : ℕ) :
    (rosserTruncatedSubsets Q r).card ≤
      (2 * r) * (Q.card + 1) ^ (2 * r) := by
  exact powerset_filter_card_lt_le Q (2 * r)
theorem corridorEvenTruncatedSubsets_card_le (Q : Finset ℕ) (r : ℕ) :
    (corridorEvenTruncatedSubsets Q r).card ≤
      (2 * r + 1) * (Q.card + 1) ^ (2 * r + 1) := by
  exact powerset_filter_card_lt_le Q (2 * r + 1)
end
end E1212CrossK
end AlgebraicCorridorBonferroniCard

section E1212Sieve
namespace E1212CrossK
noncomputable section
open scoped BigOperators
theorem sieve_lower (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (r : ℕ) {lower : ℕ}
    (hlower : 0 < lower) (T : ℕ)
    (hth : 2 * corridorPrimeReciprocalMass Q ≤ ((2 * r + 1 : ℕ) : ℝ)) :
    (T : ℝ) * (corridorEulerProduct Q -
        2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q) (2 * r)) -
      (((2 * r) * (Q.card + 1) ^ (2 * r) : ℕ) : ℝ) ≤
      ((corridorPrimeStateAvoidingInterval Q lower T).card : ℝ) := by
  have h1 := corridor_lowerBonferroni_main_sub_card_le Q hQ r hlower T
  have h2 := corridor_lowerBonferroni_sum_le_avoiding_card Q r lower T
  have h3 := corridor_truncatedEulerMain_error_le_tailMass Q hQ r
  have h4 := corridorPowersetTailMass_le_twice_first Q (2 * r) hth
  have h5 := rosserTruncatedSubsets_card_le Q r
  have h2R : ((∑ n ∈ corridorInterval lower T, corridorLowerBonferroniWeight Q r n : ℤ) : ℝ) ≤
      ((corridorPrimeStateAvoidingInterval Q lower T).card : ℝ) := by exact_mod_cast h2
  have h5R : ((rosserTruncatedSubsets Q r).card : ℝ) ≤
      (((2 * r) * (Q.card + 1) ^ (2 * r) : ℕ) : ℝ) := by exact_mod_cast h5
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have h3' := (abs_le.mp h3).2
  have hmain : (T : ℝ) * (corridorEulerProduct Q -
      2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q) (2 * r)) ≤
      (T : ℝ) * corridorTruncatedEulerMain Q r :=
    mul_le_mul_of_nonneg_left (by linarith) hT
  linarith
theorem sieve_upper (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (r : ℕ) {lower : ℕ}
    (hlower : 0 < lower) (T : ℕ)
    (hth : 2 * corridorPrimeReciprocalMass Q ≤ ((2 * r + 1 + 1 : ℕ) : ℝ)) :
    ((corridorPrimeStateAvoidingInterval Q lower T).card : ℝ) ≤
      (T : ℝ) * (corridorEulerProduct Q +
        2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q) (2 * r + 1)) +
      (((2 * r + 1) * (Q.card + 1) ^ (2 * r + 1) : ℕ) : ℝ) := by
  have h1 := corridor_upperBonferroni_le_main_add_card Q hQ r hlower T
  have h2 := corridor_avoiding_card_le_upperBonferroni_sum Q r lower T
  have h3 := corridor_evenTruncatedEulerMain_error_le_tailMass Q hQ r
  have h4 := corridorPowersetTailMass_le_twice_first Q (2 * r + 1) hth
  have h5 := corridorEvenTruncatedSubsets_card_le Q r
  have h2R : ((corridorPrimeStateAvoidingInterval Q lower T).card : ℝ) ≤
      ((∑ n ∈ corridorInterval lower T, corridorUpperBonferroniWeight Q r n : ℤ) : ℝ) := by
    exact_mod_cast h2
  have h5R : ((corridorEvenTruncatedSubsets Q r).card : ℝ) ≤
      (((2 * r + 1) * (Q.card + 1) ^ (2 * r + 1) : ℕ) : ℝ) := by exact_mod_cast h5
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have h3' := (abs_le.mp h3).1
  have hmain : (T : ℝ) * corridorEvenTruncatedEulerMain Q r ≤
      (T : ℝ) * (corridorEulerProduct Q +
        2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q) (2 * r + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hT
  linarith
theorem exists_many_composite_avoiding (Q1 Q2 : Finset ℕ) (lower T M : ℕ)
    (hQ2 : ∀ q ∈ Q2, q.Prime ∧ q ≤ M) (hM : M < lower) :
    ((corridorPrimeStateAvoidingInterval Q1 lower T).card : ℝ) -
        ((corridorPrimeStateAvoidingInterval Q2 lower T).card : ℝ) ≤
      ((((corridorPrimeStateAvoidingInterval Q1 lower T) \
        (corridorPrimeStateAvoidingInterval Q2 lower T))).card : ℝ) ∧
    ∀ n ∈ (corridorPrimeStateAvoidingInterval Q1 lower T) \
        (corridorPrimeStateAvoidingInterval Q2 lower T),
      lower ≤ n ∧ n < lower + T ∧ (∀ q ∈ Q1, ¬ q ∣ n) ∧
        ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ n = a * b := by
  classical
  constructor
  · have h := Finset.le_card_sdiff (corridorPrimeStateAvoidingInterval Q2 lower T)
      (corridorPrimeStateAvoidingInterval Q1 lower T)
    have h' : ((corridorPrimeStateAvoidingInterval Q1 lower T).card : ℤ) -
        (corridorPrimeStateAvoidingInterval Q2 lower T).card ≤
        ((((corridorPrimeStateAvoidingInterval Q1 lower T) \
          (corridorPrimeStateAvoidingInterval Q2 lower T))).card : ℤ) := by omega
    exact_mod_cast h'
  · intro n hn
    rw [Finset.mem_sdiff] at hn
    obtain ⟨h1, h2⟩ := hn
    unfold corridorPrimeStateAvoidingInterval at h1 h2
    rw [Finset.mem_filter] at h1
    obtain ⟨hI, hav⟩ := h1
    have hI' : lower ≤ n ∧ n < lower + T := by
      unfold corridorInterval at hI
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
      have := Finset.mem_range.mp hi
      omega
    have hnot : ¬ corridorAvoidsPrimeState Q2 n := by
      intro h
      exact h2 (Finset.mem_filter.mpr ⟨hI, h⟩)
    unfold corridorAvoidsPrimeState at hnot
    push_neg at hnot
    obtain ⟨q, hq, hqn⟩ := hnot
    obtain ⟨hqp, hqM⟩ := hQ2 q hq
    obtain ⟨b, rfl⟩ := hqn
    refine ⟨hI'.1, hI'.2, hav, q, b, hqp.one_lt, ?_, rfl⟩
    by_contra hb
    push_neg at hb
    interval_cases b
    · omega
    · omega
end
end E1212CrossK
end E1212Sieve

section AlgebraicCorridorBandState
namespace E1212CrossK
noncomputable section
def corridorBandPrimeFactors (lower B : ℕ) : Finset ℕ :=
  (Finset.range B).biUnion (fun i => (lower + i).primeFactors)
theorem mem_corridorBandPrimeFactors_of_dvd
    {lower B y p : ℕ} (hlower : 0 < lower)
    (hyLower : lower ≤ y) (hyUpper : y < lower + B)
    (hp : p.Prime) (hpy : p ∣ y) :
    p ∈ corridorBandPrimeFactors lower B := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hyLower
  have hiB : i < B := by omega
  apply Finset.mem_biUnion.mpr
  refine ⟨i, Finset.mem_range.mpr hiB, ?_⟩
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp, ?_, ?_⟩
  · simpa [hi] using hpy
  · subst y
    omega
theorem corridorBandPrimeFactors_state
    {lower B : ℕ} (hlower : 0 < lower) :
    ∀ y, lower ≤ y → y < lower + B →
      ∀ p, p.Prime → p ∣ y → p ∈ corridorBandPrimeFactors lower B := by
  intro y hyLower hyUpper p hp hpy
  exact mem_corridorBandPrimeFactors_of_dvd hlower hyLower hyUpper hp hpy
theorem prime_of_mem_corridorBandPrimeFactors
    {lower B p : ℕ} (hp : p ∈ corridorBandPrimeFactors lower B) :
    p.Prime := by
  rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
  exact Nat.prime_of_mem_primeFactors hpi
theorem dvd_of_mem_corridorBandPrimeFactors
    {lower B p : ℕ} (hp : p ∈ corridorBandPrimeFactors lower B) :
    ∃ i, i < B ∧ p ∣ lower + i := by
  rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
  exact ⟨i, Finset.mem_range.mp hi, Nat.dvd_of_mem_primeFactors hpi⟩
end
end E1212CrossK
end AlgebraicCorridorBandState

section E1212Window
namespace E1212CrossK
noncomputable section
open scoped BigOperators
theorem exists_composite_avoiding_window (Q1 Q2 : Finset ℕ) (hQ1 : ∀ q ∈ Q1, q.Prime)
    (hQ2 : ∀ q ∈ Q2, q.Prime) (M s T r : ℕ) (hQ2M : ∀ q ∈ Q2, q ≤ M) (hMs : M < s)
    (h1 : 2 * corridorPrimeReciprocalMass Q1 ≤ ((2 * r + 1 : ℕ) : ℝ))
    (h2 : 2 * corridorPrimeReciprocalMass Q2 ≤ ((2 * r + 1 + 1 : ℕ) : ℝ))
    (hpos : (T : ℝ) * (corridorEulerProduct Q2 +
        2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q2) (2 * r + 1)) +
      (((2 * r + 1) * (Q2.card + 1) ^ (2 * r + 1) : ℕ) : ℝ) <
      (T : ℝ) * (corridorEulerProduct Q1 -
        2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q1) (2 * r)) -
      (((2 * r) * (Q1.card + 1) ^ (2 * r) : ℕ) : ℝ)) :
    ∃ n, s ≤ n ∧ n < s + T ∧ (∀ q ∈ Q1, ¬ q ∣ n) ∧ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ n = a * b := by
  classical
  have hs : 0 < s := by omega
  have hl := sieve_lower Q1 hQ1 r hs T h1
  have hu := sieve_upper Q2 hQ2 r hs T h2
  obtain ⟨hcard, hmem⟩ := exists_many_composite_avoiding Q1 Q2 s T M
    (fun q hq => ⟨hQ2 q hq, hQ2M q hq⟩) hMs
  have hposCard : (0 : ℝ) < ((((corridorPrimeStateAvoidingInterval Q1 s T) \
      (corridorPrimeStateAvoidingInterval Q2 s T))).card : ℝ) := by linarith
  have hne : ((corridorPrimeStateAvoidingInterval Q1 s T) \
      (corridorPrimeStateAvoidingInterval Q2 s T)).Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hposCard
  obtain ⟨n, hn⟩ := hne
  obtain ⟨h1', h2', h3', h4'⟩ := hmem n hn
  exact ⟨n, h1', h2', h3', h4'⟩
theorem one_sub_mass_le_euler (E : Finset ℕ) (hE : ∀ q ∈ E, 1 ≤ q) :
    1 - corridorPrimeReciprocalMass E ≤ corridorEulerProduct E := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [corridorPrimeReciprocalMass, corridorEulerProduct]
  | @insert a E ha ih =>
    have ih' := ih (fun q hq => hE q (Finset.mem_insert_of_mem hq))
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast hE a (Finset.mem_insert_self a E)
    have hinv : (a : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
    have hinv0 : 0 ≤ (a : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
    have hS : 0 ≤ corridorPrimeReciprocalMass E := by
      unfold corridorPrimeReciprocalMass
      exact Finset.sum_nonneg fun q _ => inv_nonneg.mpr (Nat.cast_nonneg q)
    unfold corridorPrimeReciprocalMass corridorEulerProduct at *
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hmul := mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hinv)
    nlinarith [mul_nonneg hinv0 hS]
theorem euler_union (P E : Finset ℕ) (h : Disjoint P E) :
    corridorEulerProduct (P ∪ E) = corridorEulerProduct P * corridorEulerProduct E := by
  unfold corridorEulerProduct
  exact Finset.prod_union h
theorem mass_union (P E : Finset ℕ) (h : Disjoint P E) :
    corridorPrimeReciprocalMass (P ∪ E) =
      corridorPrimeReciprocalMass P + corridorPrimeReciprocalMass E := by
  unfold corridorPrimeReciprocalMass
  exact Finset.sum_union h
theorem mass_le_card_div (E : Finset ℕ) (w : ℕ) (hw : 0 < w) (hE : ∀ q ∈ E, w ≤ q) :
    corridorPrimeReciprocalMass E ≤ E.card / (w : ℝ) := by
  unfold corridorPrimeReciprocalMass
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  calc ∑ q ∈ E, (q : ℝ)⁻¹ ≤ ∑ _q ∈ E, (w : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro q hq
        have : (w : ℝ) ≤ q := by exact_mod_cast hE q hq
        exact inv_anti₀ hwR this
    _ = E.card / (w : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
theorem mass_nonneg (E : Finset ℕ) : 0 ≤ corridorPrimeReciprocalMass E := by
  unfold corridorPrimeReciprocalMass
  exact Finset.sum_nonneg fun q _ => inv_nonneg.mpr (Nat.cast_nonneg q)
theorem factorialTerm_le_half_pow {S : ℝ} (hS : 0 ≤ S) (k : ℕ) (hk : 2 * Real.exp 1 * S ≤ k) :
    iwaniecFactorialTerm S k ≤ (1 / 2 : ℝ) ^ k := by
  unfold iwaniecFactorialTerm
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hst := Stirling.le_factorial_stirling k
  have hsqrt : (1 : ℝ) ≤ √(2 * Real.pi * k) := by
    rw [Real.one_le_sqrt]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
    nlinarith [Real.pi_gt_three]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hbase : 0 < (k : ℝ) / Real.exp 1 := div_pos hkR he
  have hfact : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
    have hp : 0 ≤ ((k : ℝ) / Real.exp 1) ^ k := by positivity
    nlinarith
  have hSk : S ≤ (1 / 2) * ((k : ℝ) / Real.exp 1) := by
    rw [mul_div_assoc', le_div_iff₀ he]
    linarith
  calc S ^ k / (k.factorial : ℝ) ≤ S ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
        div_le_div_of_nonneg_left (pow_nonneg hS k) (pow_pos hbase k) hfact
    _ ≤ ((1 / 2) * ((k : ℝ) / Real.exp 1)) ^ k / ((k : ℝ) / Real.exp 1) ^ k := by
        gcongr
    _ = (1 / 2 : ℝ) ^ k := by
        rw [mul_pow, mul_div_assoc, div_self (pow_pos hbase k).ne', mul_one]
theorem card_primeFactors_le_log (m : ℕ) (hm : m ≠ 0) : m.primeFactors.card ≤ Nat.log 2 m := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
theorem card_bandPrimeFactors_le (lower B M : ℕ) (hlower : 0 < lower)
    (hM : lower + B ≤ M + 1) :
    (corridorBandPrimeFactors lower B).card ≤ B * Nat.log 2 M := by
  unfold corridorBandPrimeFactors
  calc ((Finset.range B).biUnion fun i => (lower + i).primeFactors).card
        ≤ ∑ i ∈ Finset.range B, (lower + i).primeFactors.card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range B, Nat.log 2 M := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact (card_primeFactors_le_log _ (by omega)).trans (Nat.log_mono_right (by omega))
    _ = B * Nat.log 2 M := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
end
end E1212CrossK
end E1212Window

section AlgebraicCorridorMonomials
namespace E1212CrossK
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
end E1212CrossK
end AlgebraicCorridorMonomials

section AlgebraicCorridorScales
namespace E1212CrossK.CorridorScale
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
end E1212CrossK.CorridorScale
end AlgebraicCorridorScales

section DBMertensSecond
open Finset Real Nat
namespace HilbertDB.MertensSecond
theorem log_eq_sum_factorization {m : ℕ} (hm : m ≠ 0) {S : Finset ℕ} (hS : m.primeFactors ⊆ S) :
    Real.log m = ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p := by
  have key : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p) := by
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) (Nat.prod_primeFactors_pow_factorization hm)
  rw [key, Real.log_prod (fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity)]
  simp_rw [Real.log_pow]
  apply Finset.sum_subset hS
  intro p _ hp
  have : m.factorization p = 0 := by
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
  simp [this]
lemma primeFactors_factorial_subset (n : ℕ) : (n !).primeFactors ⊆ primesLE n := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [mem_primesLE]
  exact ⟨(hpp.dvd_factorial).1 (Nat.dvd_of_mem_primeFactors hp), hpp⟩
theorem log_factorial_eq_sum (n : ℕ) :
    Real.log (n ! : ℕ) = ∑ p ∈ primesLE n, ((n !).factorization p : ℝ) * Real.log p :=
  log_eq_sum_factorization (Nat.factorial_ne_zero n) (primeFactors_factorial_subset n)
lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n / p ≤ (n !).factorization p := by
  rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
  have h1 : (1 : ℕ) ∈ Ico 1 (Nat.log p n + 2) := by simp
  have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this
lemma real_div_sub_one_le {n p : ℕ} (hp : 0 < p) : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
  have h := Nat.div_add_mod n p
  have h2 := Nat.mod_lt n hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h3 : (n : ℝ) < p * ((n / p : ℕ) : ℝ) + p := by
    have : n < p * (n / p) + p := by omega
    exact_mod_cast this
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith
lemma log_factorial_le (n : ℕ) : Real.log (n ! : ℕ) ≤ n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
  exact_mod_cast Nat.factorial_le_pow n
lemma log_factorial_ge (n : ℕ) : n * Real.log n - n ≤ Real.log (n ! : ℕ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hf : (0 : ℝ) < (n ! : ℕ) := by exact_mod_cast Nat.factorial_pos n
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (by positivity) n
  have h2 : Real.log ((n : ℝ) ^ n / (n ! : ℕ)) ≤ n := by
    calc Real.log ((n : ℝ) ^ n / (n ! : ℕ)) ≤ Real.log (Real.exp n) :=
          Real.log_le_log (by positivity) h
      _ = n := Real.log_exp _
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
  linarith
theorem sum_log_div_le (n : ℕ) :
    ∑ p ∈ primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primesLE_zero]; exact Real.log_nonneg (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ p ∈ primesLE n, ((n : ℝ) / p - 1) * Real.log p ≤ Real.log (n ! : ℕ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (mem_primesLE.1 hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hl
    calc (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := real_div_sub_one_le hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp n
  have htheta : ∑ p ∈ primesLE n, Real.log p ≤ Real.log 4 * n := by
    have := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) hn'.le
    rwa [Chebyshev.theta_eq_sum_primesLE_log] at this
  have hsplit : ∑ p ∈ primesLE n, ((n : ℝ) / p - 1) * Real.log p =
      n * ∑ p ∈ primesLE n, Real.log p / p - ∑ p ∈ primesLE n, Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _; ring
  have h2 := log_factorial_le n
  have : (n : ℝ) * ∑ p ∈ primesLE n, Real.log p / p ≤ n * (Real.log n + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hn'
lemma sum_primesLE_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ primesLE (n + 1), f p =
      ∑ p ∈ primesLE n, f p + (if (n + 1).Prime then f (n + 1) else 0) := by
  rw [primesLE_eq_filter_range, primesLE_eq_filter_range, Finset.range_add_one, filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp), add_comm]
  · simp
lemma primesLE_two : primesLE 2 = {2} := by
  ext p; rw [mem_primesLE, mem_singleton]; constructor
  · rintro ⟨h, hp⟩
    have := hp.two_le
    omega
  · rintro rfl; exact ⟨le_rfl, Nat.prime_two⟩
lemma one_sub_div_le_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - a / b ≤ Real.log b - Real.log a := by
  have h := Real.log_le_sub_one_of_pos (show 0 < a / b by positivity)
  rw [Real.log_div ha.ne' hb.ne'] at h
  linarith
theorem abel_invariant (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ primesLE n, (1 : ℝ) / p - (∑ p ∈ primesLE n, Real.log p / p) / Real.log n ≤
      Real.log (Real.log n) - Real.log (Real.log 2) +
        Real.log 4 * (1 / Real.log 2 - 1 / Real.log n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [primesLE_two]
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp only [sum_singleton, Nat.cast_ofNat]
    field_simp
    ring_nf
    rfl
  | succ n hn ih =>
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have hl1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
    have hmono : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
    set T := ∑ p ∈ primesLE n, Real.log p / p with hT
    set R := ∑ p ∈ primesLE n, (1 : ℝ) / p with hR
    have hT1 := sum_primesLE_succ (fun p => Real.log p / p) n
    have hR1 := sum_primesLE_succ (fun p => (1 : ℝ) / p) n
    have key : ∑ p ∈ primesLE (n + 1), (1 : ℝ) / p -
        (∑ p ∈ primesLE (n + 1), Real.log p / p) / Real.log ((n + 1 : ℕ) : ℝ) =
        (R - T / Real.log n) + T * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
      rw [hT1, hR1]
      push_cast
      split_ifs
      · field_simp
        ring
      · field_simp
        ring
    rw [key]
    have hTle : T ≤ Real.log n + Real.log 4 := sum_log_div_le n
    have hd : 0 ≤ 1 / Real.log n - 1 / Real.log ((n : ℝ) + 1) := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hl hmono
    have h1 : T * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
        (Real.log n + Real.log 4) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hTle hd
    have h2 : Real.log n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
        Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n) := by
      have := one_sub_div_le_log_sub hl hl1
      have e : Real.log n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) =
          1 - Real.log n / Real.log ((n : ℝ) + 1) := by field_simp
      linarith
    push_cast
    nlinarith
theorem sum_inv_primes_le' (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ primesLE n, (1 : ℝ) / p ≤ Real.log (Real.log n) + 3 - Real.log (Real.log 2) := by
  have h := abel_invariant n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT := sum_log_div_le n
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hTdiv : (∑ p ∈ primesLE n, Real.log p / p) / Real.log n ≤ 1 + Real.log 4 / Real.log n := by
    rw [div_le_iff₀ hl]
    have : (1 + Real.log 4 / Real.log n) * Real.log n = Real.log n + Real.log 4 := by
      field_simp
    linarith
  have e : Real.log 4 * (1 / Real.log 2 - 1 / Real.log n) = 2 - Real.log 4 / Real.log n := by
    rw [h4]; field_simp
  linarith
theorem sum_inv_primes_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ primesLE n, (1 : ℝ) / p ≤ Real.log (Real.log n) + 4 := by
  have h := sum_inv_primes_le' n hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / Real.log 2 by positivity)
  rw [Real.log_div (by norm_num) hl2.ne', Real.log_one] at h1
  have h2 : 1 / Real.log 2 < 2 := by
    rw [div_lt_iff₀ hl2]; have := Real.log_two_gt_d9; linarith
  linarith
end HilbertDB.MertensSecond
end DBMertensSecond

section DBMertensThirdLower
namespace HilbertDB.MertensThirdLower
open Real Finset
noncomputable def Sm (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
noncomputable def Lm (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, -Real.log (1 - 1 / (p:ℝ))
noncomputable def Qm (n : ℕ) : ℝ := ∏ p ∈ (range (n + 1)).filter Nat.Prime, (1 - 1 / (p:ℝ))
noncomputable def cM : ℝ := 2 * Real.log 2 - 1 + 1 / 12
noncomputable def Hm (n : ℕ) : ℝ :=
  Lm n - Real.log (Real.log n) + (Real.log n + cM - Sm n) / Real.log n + 1 / n
lemma filter_succ (n : ℕ) : (range (n + 2)).filter Nat.Prime =
    if (n+1).Prime then insert (n+1) ((range (n+1)).filter Nat.Prime)
    else (range (n+1)).filter Nat.Prime := by
  rw [Finset.range_add_one, Finset.filter_insert]
lemma not_mem_filter (n : ℕ) : n + 1 ∉ (range (n+1)).filter Nat.Prime := by simp
lemma Sm_succ (n : ℕ) : Sm (n+1) = Sm n +
    (if (n+1).Prime then Real.log ((n:ℝ)+1) / ((n:ℝ)+1) else 0) := by
  unfold Sm
  rw [filter_succ]
  split_ifs
  · rw [sum_insert (not_mem_filter n)]; push_cast; ring
  · simp
lemma Lm_succ (n : ℕ) : Lm (n+1) = Lm n +
    (if (n+1).Prime then -Real.log (1 - 1 / ((n:ℝ)+1)) else 0) := by
  unfold Lm
  rw [filter_succ]
  split_ifs
  · rw [sum_insert (not_mem_filter n)]; push_cast; ring
  · simp
lemma Qm_succ (n : ℕ) : Qm (n+1) = Qm n *
    (if (n+1).Prime then (1 - 1 / ((n:ℝ)+1)) else 1) := by
  unfold Qm
  rw [filter_succ]
  split_ifs
  · rw [prod_insert (not_mem_filter n)]; push_cast; ring
  · simp
lemma Qm_nonneg (n : ℕ) : 0 ≤ Qm n := by
  unfold Qm
  apply prod_nonneg
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have : 1 / (p:ℝ) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith
lemma Qm_anti (n : ℕ) : ∀ m, n ≤ m → Qm m ≤ Qm n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih =>
    rw [Qm_succ]
    refine le_trans ?_ ih
    split_ifs
    · have h0 := Qm_nonneg m
      have h1 : (0:ℝ) ≤ 1 / ((m:ℝ)+1) := by positivity
      nlinarith
    · simp
lemma Qm_eq_exp (n : ℕ) : Qm n = Real.exp (- Lm n) := by
  unfold Qm Lm
  rw [← sum_neg_distrib, Real.exp_sum]
  apply prod_congr rfl
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have : 0 < 1 - 1 / (p:ℝ) := by
    have : 1 / (p:ℝ) < 1 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  rw [neg_neg, Real.exp_log this]
lemma log_fact_le (t : ℕ) (ht : 1 ≤ t) :
    Real.log (t.factorial) ≤ ((t:ℝ)+1) * Real.log t - t + 1 := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have htp : (0:ℝ) < t := by exact_mod_cast ht
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have h1 := Real.one_sub_inv_le_log_of_pos (x := ((t:ℝ)+1)/t) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), inv_div] at h1
    have h2 : 1 - (t:ℝ) / (t+1) = 1 / (t+1) := by field_simp; ring
    rw [h2] at h1
    have h3 : 1 ≤ ((t:ℝ)+1) * (Real.log (t+1) - Real.log t) := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    push_cast
    nlinarith
lemma sum_div_log_le (t : ℕ) :
    ∑ p ∈ (range (t+1)).filter Nat.Prime, ((t / p : ℕ) : ℝ) * Real.log p
      ≤ Real.log (t.factorial) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := (range (t+1)).filter Nat.Prime) ?_ ?_)
  · apply sum_le_sum
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
    rw [Nat.factorization_factorial hpp (Nat.lt_succ_of_le (Nat.log_le_self p t))]
    have h1 : 1 ∈ Ico 1 (t+1) := by
      simp only [mem_Ico]; have := hpp.two_le; omega
    have := Finset.single_le_sum (f := fun i => t / p ^ i) (fun _ _ => Nat.zero_le _) h1
    simp only [pow_one] at this
    exact_mod_cast this
  · intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hpp, Nat.dvd_factorial hpp.pos hpt, Nat.factorial_ne_zero t⟩
  · intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
lemma theta_le (t : ℕ) :
    ∑ p ∈ (range (t+1)).filter Nat.Prime, Real.log p ≤ 2 * Real.log 2 * t := by
  have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg t)
  rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range] at h
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  rw [this] at h
  linarith
lemma log_aux (t : ℝ) (ht : 64 ≤ t) : Real.log t + 1 ≤ t / 12 := by
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
  have h1 := Real.log_le_sub_one_of_pos (x := t / 64) (by positivity)
  rw [Real.log_div (by positivity) (by norm_num), h64] at h1
  have := Real.log_two_lt_d9
  linarith
lemma mertens1 (t : ℕ) (ht : 64 ≤ t) : Sm t ≤ Real.log t + cM := by
  have htr : (64:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (t:ℝ) * Sm t ≤ ∑ p ∈ (range (t+1)).filter Nat.Prime,
      (((t / p : ℕ) : ℝ) * Real.log p + Real.log p) := by
    unfold Sm
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hp2 : (0:ℝ) < p := by exact_mod_cast hpp.pos
    have hlt := Nat.lt_mul_div_succ t hpp.pos
    have hle : (t:ℝ) ≤ p * (((t / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
    have : (t:ℝ) / p ≤ ((t / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp2]; linarith
    have hl := Real.log_natCast_nonneg p
    calc (t:ℝ) * (Real.log p / p) = ((t:ℝ) / p) * Real.log p := by ring
      _ ≤ (((t / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right this hl
      _ = _ := by ring
  rw [sum_add_distrib] at h1
  have h2 := sum_div_log_le t
  have h3 := theta_le t
  have h4 := log_fact_le t (by omega)
  have h5 := log_aux t htr
  have htp : (0:ℝ) < t := by linarith
  have key : (t:ℝ) * Sm t ≤ t * (Real.log t + cM) := by
    unfold cM; nlinarith
  exact le_of_mul_le_mul_left key htp
lemma key_ineq (a b u : ℝ) (ha : 0 < a) (hab : a < b) (hu : -a ≤ u) :
    u / b - Real.log b ≤ u / a - Real.log a := by
  have hb : 0 < b := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (x := b / a) (by positivity)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h1
  have e1 : u / b - u / a = -(u * (b - a)) / (a * b) := by field_simp; ring
  have e2 : 1 - a / b = (b - a) / b := by field_simp
  have h2 : -(u * (b - a)) / (a * b) ≤ (b - a) / b := by
    rw [div_le_div_iff₀ (by positivity) hb]
    have : 0 < b - a := by linarith
    have : -u * (b - a) ≤ a * (b - a) := mul_le_mul_of_nonneg_right (by linarith) this.le
    nlinarith
  linarith
lemma H_step (m : ℕ) (hm : 64 ≤ m) : Hm (m+1) ≤ Hm m := by
  have hS := mertens1 m hm
  have hmr : (64:ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < Real.log m := Real.log_pos (by linarith)
  have hab : Real.log m < Real.log ((m:ℝ)+1) := Real.log_lt_log (by linarith) (by linarith)
  have hb : 0 < Real.log ((m:ℝ)+1) := by linarith
  have K := key_ineq _ _ (cM - Sm m) ha hab (by linarith)
  have hD : -Real.log (1 - 1 / ((m:ℝ)+1)) ≤ 1 / m := by
    have e : 1 - 1 / ((m:ℝ)+1) = ((m:ℝ)+1)⁻¹ * m := by field_simp; ring
    have := Real.log_le_sub_one_of_pos (x := ((m:ℝ)+1) / m) (by positivity)
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_inv]
    rw [Real.log_div (by positivity) (by positivity)] at this
    have e2 : ((m:ℝ)+1) / m - 1 = 1 / m := by field_simp; ring
    linarith
  have hinv : 1 / ((m:ℝ)+1) ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hinv0 : 0 ≤ 1 / ((m:ℝ)+1) := by positivity
  have ea : (Real.log m + cM - Sm m) / Real.log m = 1 + (cM - Sm m) / Real.log m := by
    field_simp; ring
  unfold Hm
  rw [Lm_succ, Sm_succ]
  push_cast
  rw [ea]
  split_ifs
  · have eb : (Real.log ((m:ℝ)+1) + cM - (Sm m + Real.log ((m:ℝ)+1) / ((m:ℝ)+1)))
        / Real.log ((m:ℝ)+1) = 1 + (cM - Sm m) / Real.log ((m:ℝ)+1) - 1 / ((m:ℝ)+1) := by
      field_simp; ring
    rw [eb]; linarith
  · have eb : (Real.log ((m:ℝ)+1) + cM - (Sm m + 0))
        / Real.log ((m:ℝ)+1) = 1 + (cM - Sm m) / Real.log ((m:ℝ)+1) := by
      field_simp; ring
    rw [eb]; linarith
lemma H_le (n : ℕ) (hn : 64 ≤ n) : Hm n ≤ Hm 64 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_refl _
  | succ n hn ih => exact le_trans (H_step n hn) ih
lemma log_ge (p q m : ℕ) (hq : 0 < q) (h : 2 ^ m ≤ p ^ q) :
    (m:ℝ) / q * Real.log 2 ≤ Real.log p := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; rw [zero_pow hq.ne'] at h; have := Nat.one_le_two_pow (n := m); omega
    · exact h0
  have : (m:ℝ) * Real.log 2 ≤ q * Real.log p := by
    rw [← Real.log_pow, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast h
  rw [div_mul_eq_mul_div, div_le_iff₀ hq']
  linarith
lemma filt64 : (Finset.range 65).filter Nat.Prime =
    {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} := by decide
lemma Q64 : Qm 64 = 770527199232000/5855632691117327 := by
  unfold Qm
  rw [filt64]
  norm_num [prod_insert]
lemma S64 : (419/100 : ℝ) * Real.log 2 ≤ Sm 64 := by
  unfold Sm
  rw [filt64]
  norm_num [sum_insert]
  have h3 := log_ge 3 2 3 (by norm_num) (by norm_num)
  have h5 := log_ge 5 4 9 (by norm_num) (by norm_num)
  have h7 := log_ge 7 4 11 (by norm_num) (by norm_num)
  have h11 := log_ge 11 3 10 (by norm_num) (by norm_num)
  have h13 := log_ge 13 3 11 (by norm_num) (by norm_num)
  have h17 := log_ge 17 1 4 (by norm_num) (by norm_num)
  have h19 := log_ge 19 1 4 (by norm_num) (by norm_num)
  have h23 := log_ge 23 2 9 (by norm_num) (by norm_num)
  have h29 := log_ge 29 4 19 (by norm_num) (by norm_num)
  have h31 := log_ge 31 4 19 (by norm_num) (by norm_num)
  have h37 := log_ge 37 1 5 (by norm_num) (by norm_num)
  have h41 := log_ge 41 3 16 (by norm_num) (by norm_num)
  have h43 := log_ge 43 3 16 (by norm_num) (by norm_num)
  have h47 := log_ge 47 2 11 (by norm_num) (by norm_num)
  have h53 := log_ge 53 3 17 (by norm_num) (by norm_num)
  have h59 := log_ge 59 4 23 (by norm_num) (by norm_num)
  have h61 := log_ge 61 4 23 (by norm_num) (by norm_num)
  norm_num at h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47 h53 h59 h61
  have := Real.log_two_gt_d9
  linarith
lemma H64 : Hm 64 ≤ Real.log 3 := by
  have hL : Lm 64 = -Real.log (Qm 64) := by
    rw [Qm_eq_exp, Real.log_exp]; ring
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hℓ : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
  have hℓpos : 0 < Real.log 64 := by rw [hℓ]; linarith
  have hS := S64
  have hX : (Real.log 64 + cM - Sm 64) / Real.log 64 ≤ 0.44 - 1/64 := by
    rw [div_le_iff₀ hℓpos]; unfold cM; rw [hℓ]; linarith
  have hE : Real.exp 0.44 ≤ 3 * Real.log 64 * (770527199232000/5855632691117327) := by
    have e : Real.exp (0.44:ℝ) = Real.exp 0.055 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    have h1 : Real.exp 0.055 ≤ 1 / (1 - 0.055) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    have h2 : Real.exp 0.055 ^ 8 ≤ (1 / (1 - 0.055)) ^ 8 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1 8
    rw [e, hℓ]
    norm_num at h2 ⊢
    linarith
  have hlog : (0.44:ℝ) ≤ Real.log 3 + Real.log (Real.log 64)
      + Real.log (770527199232000/5855632691117327) := by
    have := Real.log_le_log (Real.exp_pos _) hE
    rw [Real.log_exp, Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by norm_num) hℓpos.ne'] at this
    exact this
  unfold Hm
  rw [hL, Q64]
  simp only [Nat.cast_ofNat]
  linarith
lemma big (n : ℕ) (hn : 64 ≤ n) : 1 / (3 * Real.log n) ≤ Qm n := by
  have hH := le_trans (H_le n hn) H64
  have hS := mertens1 n hn
  have hnr : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  have hnn : 0 ≤ (Real.log n + cM - Sm n) / Real.log n := div_nonneg (by linarith) hlogpos.le
  have h1n : 0 ≤ 1 / (n:ℝ) := by positivity
  have hL : Lm n ≤ Real.log 3 + Real.log (Real.log n) := by unfold Hm at hH; linarith
  rw [Qm_eq_exp]
  have e : 1 / (3 * Real.log n) = Real.exp (-(Real.log 3 + Real.log (Real.log n))) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hlogpos]
    rw [one_div]
  rw [e]
  exact Real.exp_le_exp.mpr (by linarith)
lemma small (a b : ℕ) (qb r : ℝ) (hQ : Qm b = qb) (hr : r ≤ Real.log a) (hrpos : 0 < r)
    (h : 1 ≤ 3 * r * qb) (n : ℕ) (han : a ≤ n) (hnb : n ≤ b) :
    1 / (3 * Real.log n) ≤ Qm n := by
  have ha : (a:ℝ) ≤ n := by exact_mod_cast han
  have hapos : 0 < (a:ℝ) := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp at hr; linarith
    · exact_mod_cast h0
  have hlog : Real.log a ≤ Real.log n := Real.log_le_log hapos ha
  calc 1 / (3 * Real.log n) ≤ 1 / (3 * r) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ qb := by rw [div_le_iff₀ (by positivity)]; linarith
    _ = Qm b := hQ.symm
    _ ≤ Qm n := Qm_anti n b hnb
lemma Q4 : Qm 4 = 1/3 := by
  unfold Qm
  rw [show (Finset.range (4+1)).filter Nat.Prime = {2,3} by decide]
  norm_num [prod_insert]
lemma Q10 : Qm 10 = 8/35 := by
  unfold Qm
  rw [show (Finset.range (10+1)).filter Nat.Prime = {2,3,5,7} by decide]
  norm_num [prod_insert]
lemma Q42 : Qm 42 = 19110297600/131710070791 := by
  unfold Qm
  rw [show (Finset.range (42+1)).filter Nat.Prime = {2,3,5,7,11,13,17,19,23,29,31,37,41} by decide]
  norm_num [prod_insert]
lemma main (n : ℕ) (hn : 3 ≤ n) : 1 / (3 * Real.log n) ≤ Qm n := by
  have hl2 := Real.log_two_gt_d9
  rcases le_or_gt n 4 with h4 | h4
  · have := log_ge 3 2 3 (by norm_num) (by norm_num)
    norm_num at this
    exact small 3 4 (1/3) 1.03 Q4 (by push_cast; linarith) (by norm_num) (by norm_num) n hn h4
  rcases le_or_gt n 10 with h10 | h10
  · have := log_ge 5 4 9 (by norm_num) (by norm_num)
    norm_num at this
    exact small 5 10 (8/35) 1.5 Q10 (by push_cast; linarith) (by norm_num) (by norm_num) n
      (by omega) h10
  rcases le_or_gt n 42 with h42 | h42
  · have := log_ge 11 3 10 (by norm_num) (by norm_num)
    norm_num at this
    exact small 11 42 _ 2.3 Q42 (by push_cast; linarith) (by norm_num) (by norm_num) n
      (by omega) h42
  rcases le_or_gt n 64 with h64 | h64
  · have := log_ge 43 3 16 (by norm_num) (by norm_num)
    norm_num at this
    exact small 43 64 _ 3 Q64 (by push_cast; linarith) (by norm_num) (by norm_num) n
      (by omega) h64
  exact big n h64.le
theorem prod_one_sub_inv_ge (x : ℕ) (hx : 2 ≤ x) :
    1 / (3 * Real.log x) ≤ ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
  have key : 1 / (3 * Real.log x) ≤ Qm x := by
    rcases Nat.lt_or_ge x 3 with h | h
    · have hx2 : x = 2 := by omega
      subst hx2
      have hl2 := Real.log_two_gt_d9
      have hQ : Qm 2 = 1 / 2 := by
        unfold Qm
        rw [show (Finset.range (2 + 1)).filter Nat.Prime = {2} by decide]
        norm_num
      rw [hQ]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · exact main x h
  have heq : Qm x = ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
    unfold Qm
    simp only [one_div]
  rw [← heq]
  exact key
end HilbertDB.MertensThirdLower
end DBMertensThirdLower

section DBPrimeReciprocalLower
open Finset Real Nat
namespace HilbertDB.PrimeReciprocalLower
lemma prod_pow_factorization_of_subset {m : ℕ} (hm : m ≠ 0) {S : Finset ℕ}
    (hS : m.primeFactors ⊆ S) : ∏ p ∈ S, p ^ m.factorization p = m := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm]
  symm
  apply Finset.prod_subset hS
  intro p _ hp
  have : m.factorization p = 0 := by
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
  simp [this]
lemma primeFactors_subset_primesLE {m n : ℕ} (_hm : m ≠ 0) (hmn : m ≤ n) :
    m.primeFactors ⊆ primesLE n := by
  intro p hp
  rw [mem_primesLE]
  exact ⟨(Nat.le_of_mem_primeFactors hp).trans hmn, Nat.prime_of_mem_primeFactors hp⟩
theorem sum_inv_le_prod_geom (n : ℕ) :
    ∑ m ∈ Icc 1 n, (1 : ℝ) / m ≤
      ∏ p ∈ primesLE n, ∑ k ∈ range (n + 1), ((1 : ℝ) / p) ^ k := by
  rw [Finset.prod_sum]
  set P := primesLE n
  let fac : ℕ → (∀ a ∈ P, ℕ) := fun m a _ => m.factorization a
  let g : (∀ a ∈ P, ℕ) → ℝ := fun x => ∏ i ∈ P.attach, ((1 : ℝ) / i.1) ^ (x i.1 i.2)
  have hg : ∀ m ∈ Icc 1 n, g (fac m) = (1 : ℝ) / m := by
    intro m hm
    have hm0 : m ≠ 0 := by simp only [mem_Icc] at hm; omega
    simp only [g, fac]
    rw [Finset.prod_attach P (fun i => ((1 : ℝ) / i) ^ (m.factorization i))]
    simp_rw [div_pow, one_pow]
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    congr 1
    have := prod_pow_factorization_of_subset hm0
      (primeFactors_subset_primesLE hm0 (mem_Icc.1 hm).2)
    exact_mod_cast this
  have hinj : Set.InjOn fac (Icc 1 n : Set ℕ) := by
    intro m hm m' hm' h
    simp only [coe_Icc, Set.mem_Icc] at hm hm'
    apply Nat.eq_of_factorization_eq (by omega) (by omega)
    intro p
    by_cases hp : p ∈ P
    · exact congrFun (congrFun h p) hp
    · have h1 : p ∉ m.primeFactors := fun h' =>
        hp (primeFactors_subset_primesLE (by omega) hm.2 h')
      have h2 : p ∉ m'.primeFactors := fun h' =>
        hp (primeFactors_subset_primesLE (by omega) hm'.2 h')
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at h1 h2
      rw [h1, h2]
  have himg : (Icc 1 n).image fac ⊆ P.pi (fun _ => range (n + 1)) := by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    rw [Finset.mem_pi]
    intro a _
    simp only [fac, mem_range]
    have hm0 : m ≠ 0 := by simp only [mem_Icc] at hm; omega
    have := Nat.factorization_lt a hm0
    have := (mem_Icc.1 hm).2
    omega
  calc ∑ m ∈ Icc 1 n, (1 : ℝ) / m = ∑ m ∈ Icc 1 n, g (fac m) :=
        (Finset.sum_congr rfl hg).symm
    _ = ∑ x ∈ (Icc 1 n).image fac, g x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ P.pi (fun _ => range (n + 1)), g x :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun x _ _ => by
          simp only [g]; exact Finset.prod_nonneg fun i _ => by positivity)
lemma geom_le {p : ℝ} (hp : 2 ≤ p) (N : ℕ) :
    ∑ k ∈ range N, ((1 : ℝ) / p) ^ k ≤ p / (p - 1) := by
  have hx1 : (1 : ℝ) / p ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq (by linarith)] at h; linarith
  rw [geom_sum_eq hx1]
  have hp0 : 0 < p := by linarith
  have hxpos : 0 < (1 : ℝ) / p := by positivity
  have hxn : 0 ≤ ((1 : ℝ) / p) ^ N := by positivity
  have e1 : (1 : ℝ) / p - 1 = -((p - 1) / p) := by field_simp; ring
  rw [e1, div_neg, ← neg_div, neg_sub, div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith
lemma sum_Icc_inv_mul (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Icc 2 n, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) = 1 - 1 / n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have e : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
    rw [e]
    push_cast
    field_simp
    ring
theorem log_le_prod_primes (n : ℕ) :
    Real.log (n + 1) ≤ ∏ p ∈ primesLE n, (p : ℝ) / ((p : ℝ) - 1) := by
  have h1 := log_add_one_le_harmonic n
  rw [harmonic_eq_sum_Icc] at h1
  push_cast at h1
  have h2 := sum_inv_le_prod_geom n
  have h3 : ∏ p ∈ primesLE n, ∑ k ∈ range (n + 1), ((1 : ℝ) / p) ^ k ≤
      ∏ p ∈ primesLE n, (p : ℝ) / ((p : ℝ) - 1) := by
    apply Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    intro p hp
    exact geom_le (by exact_mod_cast (mem_primesLE.1 hp).2.two_le) _
  simp_rw [one_div] at h2 h3 ⊢
  calc Real.log (n + 1) ≤ ∑ i ∈ Icc 1 n, (i : ℝ)⁻¹ := h1
    _ ≤ _ := h2
    _ ≤ _ := h3
theorem log_log_sub_one_le_sum_inv_primes (n : ℕ) (hn : 1 ≤ n) :
    Real.log (Real.log (n + 1)) - 1 ≤ ∑ p ∈ primesLE n, (1 : ℝ) / p := by
  have hl : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have h1 := log_le_prod_primes n
  have hpos : ∀ p ∈ primesLE n, 0 < (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.1 hp).2.two_le
    apply _root_.div_pos <;> linarith
  have h2 : Real.log (Real.log (n + 1)) ≤
      ∑ p ∈ primesLE n, ((1 : ℝ) / p + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    calc Real.log (Real.log (n + 1)) ≤ Real.log (∏ p ∈ primesLE n, (p : ℝ) / ((p : ℝ) - 1)) :=
          Real.log_le_log hl h1
      _ = ∑ p ∈ primesLE n, Real.log ((p : ℝ) / ((p : ℝ) - 1)) :=
          Real.log_prod (fun p hp => (hpos p hp).ne')
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.1 hp).2.two_le
          have := Real.log_le_sub_one_of_pos (hpos p hp)
          have e : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / p + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have h0 : (p : ℝ) ≠ 0 := by linarith
            have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp; ring
          linarith
  have h3 : ∑ p ∈ primesLE n, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    have hsub : primesLE n ⊆ Icc 2 n := by
      intro p hp
      have := mem_primesLE.1 hp
      simp only [mem_Icc]; exact ⟨this.2.two_le, this.1⟩
    calc _ ≤ ∑ m ∈ Icc 2 n, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => by
            have : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.1 hm).1
            apply div_nonneg zero_le_one; nlinarith)
      _ = 1 - 1 / n := sum_Icc_inv_mul n hn
      _ ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / n := by positivity
          linarith
  rw [Finset.sum_add_distrib] at h2
  linarith
theorem exists_sum_inv_primes_ge (C : ℝ) : ∃ n : ℕ, C ≤ ∑ p ∈ primesLE n, (1 : ℝ) / p := by
  refine ⟨⌈Real.exp (Real.exp (C + 1))⌉₊ + 1, ?_⟩
  set n := ⌈Real.exp (Real.exp (C + 1))⌉₊ + 1
  have h := log_log_sub_one_le_sum_inv_primes n (by omega)
  have h1 : Real.exp (Real.exp (C + 1)) ≤ (n : ℝ) + 1 := by
    have := Nat.le_ceil (Real.exp (Real.exp (C + 1)))
    simp only [n]; push_cast; linarith
  have h2 : Real.exp (C + 1) ≤ Real.log ((n : ℝ) + 1) := by
    rw [← Real.log_exp (Real.exp (C + 1))]
    exact Real.log_le_log (Real.exp_pos _) h1
  have h3 : C + 1 ≤ Real.log (Real.log ((n : ℝ) + 1)) := by
    rw [← Real.log_exp (C + 1)]
    exact Real.log_le_log (Real.exp_pos _) h2
  linarith
end HilbertDB.PrimeReciprocalLower
end DBPrimeReciprocalLower

section E1212SupportScale
namespace E1212CrossK.CorridorScale
noncomputable section
open Filter Real
def sw (N : ℝ) : ℕ := Nat.floor (ell N ^ 5)
def sW (N : ℝ) : ℕ := sw N ^ 24
def sR (N : ℝ) : ℕ := Nat.ceil (Real.sqrt (L N))
theorem ev_log_sq_le : ∀ᶠ t : ℝ in atTop, Real.log t ^ 2 ≤ t / 4 := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t ht h1
  have hlog : 0 ≤ Real.log t := Real.log_nonneg h1
  simp only [Real.norm_eq_abs, id] at ht
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)] at ht
  linarith
theorem ev_log_le : ∀ᶠ t : ℝ in atTop, 200 * Real.log t ≤ t := by
  have h := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 200 by norm_num)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t ht h1
  have hlog : 0 ≤ Real.log t := Real.log_nonneg h1
  simp only [Real.norm_eq_abs, id] at ht
  rw [abs_of_nonneg hlog, abs_of_nonneg (by linarith)] at ht
  linarith
theorem sqrt_large {L : ℝ} (hL : 100000000 ≤ L) :
    10000 ≤ Real.sqrt L ∧ Real.sqrt L ≤ L / 10000 ∧ 100 ≤ Real.sqrt (Real.sqrt L) := by
  have h1 : (10000 : ℝ) ≤ Real.sqrt L := by
    rw [show (10000 : ℝ) = Real.sqrt 100000000 by
      rw [show (100000000 : ℝ) = 10000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hL
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ L by linarith)
  refine ⟨h1, ?_, ?_⟩
  · nlinarith
  · rw [show (100 : ℝ) = Real.sqrt 10000 by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h1
theorem log_le_four_quarter {L : ℝ} (hL : 0 < L) : Real.log L ≤ 4 * Real.sqrt (Real.sqrt L) := by
  have hq : 0 < Real.sqrt (Real.sqrt L) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL)
  have hpow : Real.sqrt (Real.sqrt L) ^ 4 = L := by
    have h1 := Real.sq_sqrt (Real.sqrt_nonneg L)
    have h2 := Real.sq_sqrt hL.le
    calc Real.sqrt (Real.sqrt L) ^ 4 = (Real.sqrt (Real.sqrt L) ^ 2) ^ 2 := by ring
      _ = L := by rw [h1, h2]
  have hlog : Real.log L = 4 * Real.log (Real.sqrt (Real.sqrt L)) := by
    rw [← hpow, Real.log_pow]
    push_cast
    ring_nf
    rw [hpow]
  rw [hlog]
  have := Real.log_le_sub_one_of_pos hq
  linarith
theorem exp_ge_pow4 {u : ℝ} (hu : 0 ≤ u) : u ^ 4 / 24 ≤ Real.exp u := by
  have h := Real.pow_div_factorial_le_exp u hu 4
  norm_num [Nat.factorial] at h
  linarith
theorem core_L {L : ℝ} (hL : 100000000 ≤ L) (R : ℕ) (hR1 : Real.sqrt L ≤ R)
    (hR2 : (R : ℝ) ≤ Real.sqrt L + 1) :
    2 * Real.exp 1 * (Real.log (120 * L) + 6) ≤ 2 * R ∧
    4 * (1 / 2 : ℝ) ^ (2 * R) ≤ 1 / (200 * L) ∧
    2 * (2 * R + 1) * Real.exp (121 * L * (2 * R + 1)) < Real.exp (L ^ 2) / (60 * L) := by
  obtain ⟨hs1, hs2, hq⟩ := sqrt_large hL
  have hLpos : 0 < L := by linarith
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq := Real.sq_sqrt hLpos.le
  have hqq := Real.sq_sqrt (Real.sqrt_nonneg L)
  refine ⟨?_, ?_, ?_⟩
  ·
    have hl := log_le_four_quarter hLpos
    have h120 : Real.log (120 * L) = Real.log 120 + Real.log L :=
      Real.log_mul (by norm_num) hLpos.ne'
    have hl120 : Real.log 120 < 5 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he1 := Real.exp_one_gt_d9
      have hpow : Real.exp 5 = Real.exp 1 ^ 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he1.le 5
      rw [hpow]
      norm_num at h5
      linarith
    rw [h120]
    have hexp_pos := Real.exp_pos 1
    have hq0 : 0 ≤ Real.sqrt (Real.sqrt L) := Real.sqrt_nonneg _
    have hbound : Real.log 120 + Real.log L + 6 ≤ 11 + 4 * Real.sqrt (Real.sqrt L) := by linarith
    have hpos : 0 ≤ Real.log 120 + Real.log L + 6 := by
      have : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      have : 0 ≤ Real.log 120 := Real.log_nonneg (by norm_num)
      linarith
    calc 2 * Real.exp 1 * (Real.log 120 + Real.log L + 6)
        ≤ 2 * 3 * (11 + 4 * Real.sqrt (Real.sqrt L)) := by
          apply mul_le_mul (by linarith) hbound hpos (by norm_num)
      _ ≤ 2 * Real.sqrt L := by nlinarith
      _ ≤ 2 * R := by linarith
  ·
    have h4 : (1 / 2 : ℝ) ^ (2 * R) = 1 / 4 ^ R := by
      rw [pow_mul, one_div_pow, one_div_pow]; norm_num
    rw [h4, mul_one_div]
    have hexpR : Real.exp R ≤ 4 ^ R := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) R
    have hu := exp_ge_pow4 (show (0 : ℝ) ≤ R by positivity)
    have hR4 : (R : ℝ) ^ 4 ≥ L ^ 2 := by
      have : L ≤ (R : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hbig : 800 * L ≤ 4 ^ R := by
      have : 800 * L ≤ L ^ 2 / 24 := by nlinarith
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have hR3 : (2 * R + 1 : ℝ) ≤ 3 * Real.sqrt L := by linarith
    have hR3' : (2 * R + 1 : ℝ) ≤ L / 1000 := by linarith
    have hexp1 : 121 * L * (2 * R + 1) ≤ L ^ 2 / 2 := by nlinarith
    have hmono := Real.exp_le_exp.mpr hexp1
    have hquad := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ L ^ 2 / 2 by positivity)
    have hsplit : Real.exp (L ^ 2) = Real.exp (L ^ 2 / 2) * Real.exp (L ^ 2 / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [lt_div_iff₀ (by positivity), hsplit]
    have hE := Real.exp_pos (L ^ 2 / 2)
    have hL2 : (960 : ℝ) < L ^ 2 := by nlinarith
    have hq2 : 120 * L ^ 2 < (L ^ 2 / 2) ^ 2 / 2 := by
      have hm := mul_pos (by positivity : (0 : ℝ) < L ^ 2) (by linarith : (0 : ℝ) < L ^ 2 - 960)
      nlinarith
    have hE2 : 120 * L ^ 2 < Real.exp (L ^ 2 / 2) := by nlinarith
    have hlhs : 2 * (2 * R + 1) * Real.exp (121 * L * (2 * R + 1)) ≤
        2 * L * Real.exp (L ^ 2 / 2) := by
      have h0 : (0 : ℝ) ≤ 2 * (2 * R + 1) := by positivity
      calc 2 * (2 * R + 1) * Real.exp (121 * L * (2 * R + 1))
          ≤ 2 * (2 * R + 1) * Real.exp (L ^ 2 / 2) := mul_le_mul_of_nonneg_left hmono h0
        _ ≤ 2 * L * Real.exp (L ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_right _ hE.le
          linarith
    nlinarith
theorem eventually_support_numbers :
    ∀ᶠ N : ℝ in atTop,
      100000000 ≤ L N ∧ 1000 ≤ ell N ∧ 1 < N ∧
      Real.exp (L N) = ell N ∧ Real.exp (ell N) = N ∧
      L N ^ 2 ≤ ell N / 4 ∧ 200 * L N ≤ ell N ∧ 200 * Real.log (ell N) ≤ ell N := by
  have hLbig := L_tendsto.eventually_ge_atTop (100000000 : ℝ)
  have hell := ell_tendsto.eventually_ge_atTop (1000 : ℝ)
  have h1 := ell_tendsto.eventually ev_log_sq_le
  have h2 := ell_tendsto.eventually ev_log_le
  filter_upwards [hLbig, hell, h1, h2, eventually_gt_atTop (1 : ℝ)] with N hL hl h1 h2 hN
  refine ⟨hL, hl, hN, exp_L (by linarith), exp_ell (by linarith), h1, ?_, h2⟩
  exact h2
theorem natLog_mul_log_two_le (m : ℕ) (hm : 0 < m) :
    (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log m := by
  have h := Nat.pow_log_le_self 2 hm.ne'
  have hR : ((2 : ℝ) ^ Nat.log 2 m) ≤ m := by exact_mod_cast h
  have := Real.log_le_log (by positivity) hR
  rwa [Real.log_pow] at this
end
end E1212CrossK.CorridorScale
end E1212SupportScale

section E1212Support
namespace E1212CrossK.CorridorScale
noncomputable section
open Filter Real
theorem euler_primesLE_ge (w : ℕ) (hw : 2 ≤ w) :
    1 / (3 * Real.log w) ≤ corridorEulerProduct (Nat.primesLE w) := by
  have h := HilbertDB.MertensThirdLower.prod_one_sub_inv_ge w hw
  unfold corridorEulerProduct
  convert h using 2
  first
    | rfl
    | (ext p; simp [Nat.mem_primesLE, Nat.lt_succ_iff]; try tauto)
theorem euler_primesLE_le (W : ℕ) (hW : 1 ≤ W) :
    corridorEulerProduct (Nat.primesLE W) ≤ 1 / Real.log (W + 1) := by
  have h := HilbertDB.PrimeReciprocalLower.log_le_prod_primes W
  have hlog : 0 < Real.log ((W : ℝ) + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ W := by exact_mod_cast hW
    linarith)
  have hprod : corridorEulerProduct (Nat.primesLE W) *
      ∏ p ∈ Nat.primesLE W, (p : ℝ) / ((p : ℝ) - 1) = 1 := by
    unfold corridorEulerProduct
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.two_le_of_mem_primesLE hp)
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    try exact div_self hne
  have hV : 0 ≤ corridorEulerProduct (Nat.primesLE W) := by
    unfold corridorEulerProduct
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.two_le_of_mem_primesLE hp)
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  rw [le_div_iff₀ hlog]
  nlinarith
theorem mass_primesLE_le (w : ℕ) (hw : 2 ≤ w) :
    corridorPrimeReciprocalMass (Nat.primesLE w) ≤ Real.log (Real.log w) + 4 := by
  have h := HilbertDB.MertensSecond.sum_inv_primes_le w hw
  unfold corridorPrimeReciprocalMass
  simpa [one_div] using h
theorem support_frac_sum_le {LL : ℝ} (hLpos : 0 < LL) :
    1 / (60 * LL) + 1 / (100 * LL) + 1 / (200 * LL) ≤ 1 / (30 * LL) := by
  have e1 : 1 / (60 * LL) + 1 / (100 * LL) + 1 / (200 * LL) =
      (1 / 60 + 1 / 100 + 1 / 200) * LL⁻¹ := by ring
  have e2 : 1 / (30 * LL) = (1 / 30) * LL⁻¹ := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hLpos.le)
theorem support_err_bound (R a b W : ℕ) (LL : ℝ)
    (ha : ((a : ℕ) : ℝ) + 1 ≤ (W : ℝ) + 2) (hb : ((b : ℕ) : ℝ) + 1 ≤ (W : ℝ) + 2)
    (hWexp : (W : ℝ) + 2 ≤ Real.exp (121 * LL)) :
    (((2 * R) * (a + 1) ^ (2 * R) : ℕ) : ℝ) +
      (((2 * R + 1) * (b + 1) ^ (2 * R + 1) : ℕ) : ℝ) ≤
      2 * (2 * R + 1) * Real.exp (121 * LL * (2 * R + 1)) := by
  push_cast
  have hbase : (1 : ℝ) ≤ (W : ℝ) + 2 := by
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    linarith
  have hpow : ((W : ℝ) + 2) ^ (2 * R + 1) ≤ Real.exp (121 * LL * (2 * R + 1)) := by
    calc ((W : ℝ) + 2) ^ (2 * R + 1) ≤ Real.exp (121 * LL) ^ (2 * R + 1) :=
          pow_le_pow_left₀ (by linarith) hWexp _
      _ = Real.exp (121 * LL * (2 * R + 1)) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have e1 : ((a : ℝ) + 1) ^ (2 * R) ≤ ((W : ℝ) + 2) ^ (2 * R + 1) :=
    (pow_le_pow_left₀ (by positivity) ha _).trans
      (pow_le_pow_right₀ hbase (by omega))
  have e2 : ((b : ℝ) + 1) ^ (2 * R + 1) ≤ ((W : ℝ) + 2) ^ (2 * R + 1) :=
    pow_le_pow_left₀ (by positivity) hb _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have e1' := mul_le_mul_of_nonneg_left (e1.trans hpow) (by positivity : (0 : ℝ) ≤ 2 * R)
  have e2' := mul_le_mul_of_nonneg_left (e2.trans hpow) (by positivity : (0 : ℝ) ≤ 2 * R + 1)
  have hE0 := Real.exp_pos (121 * LL * (2 * R + 1))
  linarith
set_option maxHeartbeats 1600000 in
theorem eventually_band_window :
    ∀ᶠ N : ℝ in atTop, ∀ (lower s : ℕ), 1 < lower →
      lower + band N - 1 ≤ Nat.floor (4 * N) → sW N < s →
      ∃ v, s ≤ v ∧ v < s + supportGap N ∧ (∃ a b : ℕ, 1 < a ∧ 1 < b ∧ v = a * b) ∧
        ∀ y, lower ≤ y → y < lower + band N → Nat.Coprime v y := by
  filter_upwards [eventually_support_numbers] with N hnum
  obtain ⟨hL, hl, hN, heL, heN, hsq, h200, _⟩ := hnum
  intro lower s hlower hup hs
  classical
  set ℓ := ell N with hℓ
  set LL := L N with hLL
  set B := band N with hB
  set w := sw N with hwdef
  set W := sW N with hWdef
  set R := sR N with hRdef
  set T := supportGap N with hTdef
  set M := Nat.floor (4 * N) with hMdef
  have hLpos : 0 < LL := by linarith
  have hℓpos : 0 < ℓ := by linarith
  have hw_le : (w : ℝ) ≤ ℓ ^ 5 := Nat.floor_le (by positivity)
  have hw_gt : ℓ ^ 5 - 1 < (w : ℝ) := by
    have := Nat.lt_floor_add_one (ℓ ^ 5)
    rw [hwdef]; unfold sw; linarith
  have hℓ5 : (1000 : ℝ) ^ 5 ≤ ℓ ^ 5 := pow_le_pow_left₀ (by norm_num) hl 5
  have hw_half : ℓ ^ 5 / 2 ≤ (w : ℝ) := by linarith
  have hw2R : (2 : ℝ) ≤ w := by linarith
  have hw2 : 2 ≤ w := by exact_mod_cast hw2R
  have hwpos : (0 : ℝ) < w := by linarith
  have hlogℓ : Real.log ℓ = LL := by rw [← heL, Real.log_exp]
  have hlogw_le : Real.log w ≤ 5 * LL := by
    have := Real.log_le_log hwpos hw_le
    rw [Real.log_pow, hlogℓ] at this
    push_cast at this
    linarith
  have hlogw_ge : 5 * LL - 1 ≤ Real.log w := by
    have h1 := Real.log_le_log (by positivity) hw_half
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    rw [hlogℓ] at h1
    push_cast at h1
    linarith
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hsqrt0 : 0 ≤ Real.sqrt LL := Real.sqrt_nonneg _
  have hR1 : Real.sqrt LL ≤ R := Nat.le_ceil _
  have hR2 : (R : ℝ) ≤ Real.sqrt LL + 1 := (Nat.ceil_lt_add_one hsqrt0).le
  obtain ⟨hc1, hc2, hc3⟩ := core_L hL R hR1 hR2
  have hT1 : Real.exp (LL ^ 2) ≤ T := Nat.le_ceil _
  let E := (corridorBandPrimeFactors lower B).filter fun q => w < q
  let Q1 := Nat.primesLE w ∪ E
  let Q2 := Nat.primesLE W
  have hdisj : Disjoint (Nat.primesLE w) E := by
    rw [Finset.disjoint_left]
    intro q hq hqE
    have h1 := Nat.le_of_mem_primesLE hq
    have h2 := (Finset.mem_filter.mp hqE).2
    omega
  have hEprime : ∀ q ∈ E, q.Prime := fun q hq =>
    prime_of_mem_corridorBandPrimeFactors (Finset.mem_filter.mp hq).1
  have hQ1prime : ∀ q ∈ Q1, q.Prime := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · exact Nat.prime_of_mem_primesLE h
    · exact hEprime q h
  have hQ2prime : ∀ q ∈ Q2, q.Prime := fun q hq => Nat.prime_of_mem_primesLE hq
  have hBpos : 1 ≤ B := by
    have : (1 : ℝ) ≤ B := by
      have h := Nat.le_ceil (10000 * ℓ ^ 2)
      have : (1 : ℝ) ≤ 10000 * ℓ ^ 2 := by nlinarith
      rw [hB]; unfold band; linarith
    exact_mod_cast this
  have hBR : (B : ℝ) ≤ 10000 * ℓ ^ 2 + 1 := by
    rw [hB]; unfold band
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hMpos : 0 < M := by omega
  have hEcard : E.card ≤ B * Nat.log 2 M :=
    (Finset.card_filter_le _ _).trans
      (card_bandPrimeFactors_le lower B M (by omega) (by omega))
  have hlogM : (Nat.log 2 M : ℝ) ≤ 2 * ℓ := by
    have h := natLog_mul_log_two_le M hMpos
    have hM4 : (M : ℝ) ≤ 4 * N := Nat.floor_le (by linarith)
    have hlogM : Real.log M ≤ Real.log 4 + ℓ := by
      have := Real.log_le_log (by exact_mod_cast hMpos) hM4
      rwa [Real.log_mul (by norm_num) (by linarith)] at this
    have hl4 : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9; push_cast; linarith
    have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hnn : (0 : ℝ) ≤ Nat.log 2 M := Nat.cast_nonneg _
    nlinarith
  have hK : (E.card : ℝ) ≤ 30000 * ℓ ^ 3 := by
    have h1 : (E.card : ℝ) ≤ B * Nat.log 2 M := by exact_mod_cast hEcard
    have h2 : (B : ℝ) * Nat.log 2 M ≤ (10000 * ℓ ^ 2 + 1) * (2 * ℓ) :=
      mul_le_mul hBR hlogM (Nat.cast_nonneg _) (by positivity)
    nlinarith
  have hKw : (E.card : ℝ) / w ≤ 1 / 2 := by
    have hℓ2 : (120000 : ℝ) ≤ ℓ ^ 2 := by
      have hmm : (1000 : ℝ) * 1000 ≤ ℓ * ℓ := mul_le_mul hl hl (by norm_num) (by linarith)
      rw [sq]; linarith
    have hℓ3 : (0 : ℝ) ≤ ℓ ^ 3 := by positivity
    have h5 : ℓ ^ 3 * 120000 ≤ ℓ ^ 3 * ℓ ^ 2 := mul_le_mul_of_nonneg_left hℓ2 hℓ3
    have h5' : ℓ ^ 5 = ℓ ^ 3 * ℓ ^ 2 := by ring
    have hcw : (E.card : ℝ) ≤ (w : ℝ) / 2 := by linarith
    rw [div_le_iff₀ hwpos]
    linarith
  have hSE : corridorPrimeReciprocalMass E ≤ 1 / 2 :=
    (mass_le_card_div E w (by omega) (fun q hq => (Finset.mem_filter.mp hq).2.le)).trans hKw
  have hSE0 := mass_nonneg E
  have hSP := mass_primesLE_le w hw2
  have hloglogw : Real.log (Real.log w) ≤ Real.log (120 * LL) :=
    Real.log_le_log hlogw_pos (by linarith)
  have hS1 : corridorPrimeReciprocalMass Q1 ≤ Real.log (120 * LL) + 6 := by
    rw [mass_union _ _ hdisj]; linarith
  have hS1nn : 0 ≤ corridorPrimeReciprocalMass Q1 := mass_nonneg _
  have hWge : 2 ≤ W := by
    rw [hWdef]; unfold sW
    calc 2 ≤ w := hw2
      _ ≤ w ^ 24 := Nat.le_self_pow (by norm_num) w
  have hlogW : Real.log W = 24 * Real.log w := by
    rw [hWdef]; unfold sW; push_cast; rw [Real.log_pow]; push_cast; ring
  have hS2 : corridorPrimeReciprocalMass Q2 ≤ Real.log (120 * LL) + 6 := by
    have h := mass_primesLE_le W hWge
    have hlogWpos : 0 < Real.log W := by rw [hlogW]; positivity
    have : Real.log (Real.log W) ≤ Real.log (120 * LL) :=
      Real.log_le_log hlogWpos (by rw [hlogW]; linarith)
    linarith
  have hS2nn : 0 ≤ corridorPrimeReciprocalMass Q2 := mass_nonneg _
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h2eS1 : 2 * Real.exp 1 * corridorPrimeReciprocalMass Q1 ≤ 2 * R := by
    have := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)
    linarith
  have h2eS2 : 2 * Real.exp 1 * corridorPrimeReciprocalMass Q2 ≤ 2 * R := by
    have := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)
    linarith
  have hth1 : 2 * corridorPrimeReciprocalMass Q1 ≤ ((2 * R + 1 : ℕ) : ℝ) := by
    push_cast; nlinarith
  have hth2 : 2 * corridorPrimeReciprocalMass Q2 ≤ ((2 * R + 1 + 1 : ℕ) : ℝ) := by
    push_cast; nlinarith
  have hF1 := factorialTerm_le_half_pow hS1nn (2 * R) (by push_cast; linarith)
  have hF2 := factorialTerm_le_half_pow hS2nn (2 * R + 1) (by push_cast; linarith)
  have hhalf : (1 / 2 : ℝ) ^ (2 * R + 1) ≤ (1 / 2) ^ (2 * R) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hVP := euler_primesLE_ge w hw2
  have hVE := one_sub_mass_le_euler E (fun q hq => (hEprime q hq).one_lt.le)
  have hV1 : 1 / (30 * LL) ≤ corridorEulerProduct Q1 := by
    rw [euler_union _ _ hdisj]
    have hVPpos : 0 < 1 / (3 * Real.log w) := by positivity
    have h1 : 1 / (3 * Real.log w) * (1 / 2) ≤
        corridorEulerProduct (Nat.primesLE w) * corridorEulerProduct E :=
      mul_le_mul hVP (by linarith) (by norm_num) (hVPpos.le.trans hVP)
    have h2 : 1 / (30 * LL) ≤ 1 / (3 * Real.log w) * (1 / 2) := by
      rw [div_mul_div_comm, one_mul]
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    linarith
  have hV2 : corridorEulerProduct Q2 ≤ 1 / (100 * LL) := by
    have h := euler_primesLE_le W (by omega)
    have hlog1 : 100 * LL ≤ Real.log ((W : ℝ) + 1) := by
      have : Real.log W ≤ Real.log ((W : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [hlogW] at this
      linarith
    exact h.trans (one_div_le_one_div_of_le (by positivity) hlog1)
  have hWexp : (W : ℝ) + 2 ≤ Real.exp (121 * LL) := by
    have h1 : (W : ℝ) ≤ Real.exp (120 * LL) := by
      rw [hWdef]; unfold sW; push_cast
      calc (w : ℝ) ^ 24 ≤ (ℓ ^ 5) ^ 24 := pow_le_pow_left₀ hwpos.le hw_le 24
        _ = Real.exp (120 * LL) := by
          rw [← pow_mul, ← heL, ← Real.exp_nat_mul]; push_cast; ring_nf
    have h2 : Real.exp (121 * LL) = Real.exp (120 * LL) * Real.exp LL := by
      rw [← Real.exp_add]; ring_nf
    have h3 : (3 : ℝ) ≤ Real.exp LL := by rw [heL]; linarith
    have h4 := Real.exp_pos (120 * LL)
    have h5 : (1 : ℝ) ≤ Real.exp (120 * LL) := Real.one_le_exp (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h3 h4.le
    rw [h2]
    linarith only [h1, h5, h6]
  have hQ1card : ((Q1.card : ℕ) : ℝ) + 1 ≤ (W : ℝ) + 2 := by
    have h1 : Q1.card ≤ (Nat.primesLE w).card + E.card := Finset.card_union_le _ _
    have h2 : (Nat.primesLE w).card ≤ w + 1 := by
      unfold Nat.primesLE Nat.primesBelow
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h3 : ((Q1.card : ℕ) : ℝ) ≤ w + 1 + E.card := by
      have : Q1.card ≤ w + 1 + E.card := by omega
      exact_mod_cast this
    have h4 : (w : ℝ) + E.card ≤ W := by
      rw [hWdef]; unfold sW; rw [← hwdef]; push_cast
      have hw24 : (w : ℝ) ^ 2 ≤ (w : ℝ) ^ 24 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have hEc : (E.card : ℝ) ≤ w := by
        have := (div_le_iff₀ hwpos).mp hKw
        linarith
      have hww : (w : ℝ) * 2 ≤ w * w := mul_le_mul_of_nonneg_left hw2R hwpos.le
      have hsqw : (w : ℝ) ^ 2 = w * w := sq _
      linarith
    linarith
  have hQ2card : ((Q2.card : ℕ) : ℝ) + 1 ≤ (W : ℝ) + 2 := by
    have h2 : Q2.card ≤ W + 1 := by
      unfold Q2 Nat.primesLE Nat.primesBelow
      exact (Finset.card_filter_le _ _).trans (by simp)
    have : ((Q2.card : ℕ) : ℝ) ≤ W + 1 := by exact_mod_cast h2
    linarith
  have hErr : (((2 * R) * (Q1.card + 1) ^ (2 * R) : ℕ) : ℝ) +
      (((2 * R + 1) * (Q2.card + 1) ^ (2 * R + 1) : ℕ) : ℝ) ≤
      2 * (2 * R + 1) * Real.exp (121 * LL * (2 * R + 1)) :=
    support_err_bound R Q1.card Q2.card W LL hQ1card hQ2card hWexp
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (Real.exp_pos _) hT1
  have hpos : (T : ℝ) * (corridorEulerProduct Q2 +
        2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q2) (2 * R + 1)) +
      (((2 * R + 1) * (Q2.card + 1) ^ (2 * R + 1) : ℕ) : ℝ) <
      (T : ℝ) * (corridorEulerProduct Q1 -
        2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q1) (2 * R)) -
      (((2 * R) * (Q1.card + 1) ^ (2 * R) : ℕ) : ℝ) := by
    have hbr : 1 / (60 * LL) ≤ (corridorEulerProduct Q1 -
        2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q1) (2 * R)) -
        (corridorEulerProduct Q2 +
        2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q2) (2 * R + 1)) := by
      have hq := support_frac_sum_le hLpos
      linarith
    have hmain := mul_le_mul_of_nonneg_left hbr hTpos.le
    have hT60 : Real.exp (LL ^ 2) / (60 * LL) ≤ (T : ℝ) * (1 / (60 * LL)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hT1 (by positivity)
    linarith only [hmain, hT60, hErr, hc3]
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ := exists_composite_avoiding_window Q1 Q2 hQ1prime hQ2prime
    W s T R (fun q hq => Nat.le_of_mem_primesLE hq) hs hth1 hth2 hpos
  refine ⟨v, hv1, hv2, hv4, ?_⟩
  intro y hy1 hy2
  apply Nat.coprime_of_dvd
  intro p hp hpv hpy
  have hpband : p ∈ corridorBandPrimeFactors lower B :=
    mem_corridorBandPrimeFactors_of_dvd (by omega) hy1 hy2 hp hpy
  apply hv3 p _ hpv
  by_cases hpw : p ≤ w
  · exact Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨hpw, hp⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpband, by omega⟩)
theorem eventually_sW_gap_le_half :
    ∀ᶠ N : ℝ in atTop, sW N + supportGap N + 1 ≤ Nat.floor (N / 2) := by
  filter_upwards [eventually_support_numbers, eventually_C_mul_ell_pow_lt_N 8 120]
    with N hnum hsmall
  obtain ⟨hL, hl, hN, heL, heN, hsq, h200, _⟩ := hnum
  have hl0 : 0 ≤ ell N := by linarith
  have hsw : (sw N : ℝ) ≤ ell N ^ 5 := Nat.floor_le (by positivity)
  have hsW : (sW N : ℝ) ≤ ell N ^ 120 := by
    unfold sW; push_cast
    calc (sw N : ℝ) ^ 24 ≤ (ell N ^ 5) ^ 24 := pow_le_pow_left₀ (Nat.cast_nonneg _) hsw 24
      _ = ell N ^ 120 := by ring
  have hgap : (supportGap N : ℝ) ≤ Real.exp (ell N / 4) + 1 := by
    unfold supportGap
    have := (Nat.ceil_lt_add_one (Real.exp_pos (L N ^ 2)).le).le
    have h2 : Real.exp (L N ^ 2) ≤ Real.exp (ell N / 4) := Real.exp_le_exp.mpr hsq
    linarith
  have hexp : 8 * Real.exp (ell N / 4) ≤ N := by
    refine le_trans ?_ heN.le
    have hsplit : Real.exp (ell N) = Real.exp (ell N / 4) * Real.exp (ell N * (3 / 4)) := by
      rw [← Real.exp_add]; ring_nf
    have h1 := Real.add_one_le_exp (ell N * (3 / 4))
    have hE := Real.exp_pos (ell N / 4)
    rw [hsplit]
    nlinarith
  have hN16 : 16 ≤ N := by
    have := Real.add_one_le_exp (ell N)
    rw [heN] at this; linarith
  have hreal : ((sW N + supportGap N + 1 : ℕ) : ℝ) ≤ N / 2 := by
    push_cast
    linarith
  exact Nat.le_floor hreal
theorem eventually_band_safe_supports :
    ∀ᶠ N : ℝ in atTop, ∀ (lower x : ℕ),
      1 < lower → lower + band N - 1 ≤ Nat.floor (4 * N) →
      Nat.floor (N / 2) ≤ x →
      ∃ west east : ℕ,
        west < x ∧ x < east ∧ west < east ∧
        x ≤ west + supportGap N ∧ east ≤ x + supportGap N ∧
        (∀ y, lower ≤ y → y < lower + band N → SafePoint {x := west, y := y}) ∧
        (∀ y, lower ≤ y → y < lower + band N → SafePoint {x := east, y := y}) := by
  filter_upwards [eventually_band_window, eventually_sW_gap_le_half] with N hwin hhalf
  intro lower x hlower hupper hx
  obtain ⟨west, hw1, hw2, hwc, hwcop⟩ :=
    hwin lower (x - supportGap N) hlower hupper (by omega)
  obtain ⟨east, he1, he2, hec, hecop⟩ := hwin lower (x + 1) hlower hupper (by omega)
  have safe : ∀ v, Composite v → (∀ y, lower ≤ y → y < lower + band N → Nat.Coprime v y) →
      ∀ y, lower ≤ y → y < lower + band N → SafePoint {x := v, y := y} := by
    intro v hv hcop y hy1 hy2
    obtain ⟨a, b, ha, hb, rfl⟩ := hv
    refine ⟨?_, ?_, hcop y hy1 hy2, Or.inl ⟨a, b, ha, hb, rfl⟩⟩
    · show 1 < a * b
      nlinarith
    · show 1 < y
      omega
  refine ⟨west, east, by omega, by omega, by omega, by omega, by omega,
    safe west hwc hwcop, safe east hec hecop⟩
end
end E1212CrossK.CorridorScale
end E1212Support

section AlgebraicCorridorBlockSelection
namespace E1212CrossK
noncomputable section
def corridorBlockIndex (lower B n : ℕ) : ℕ := (n - lower) / B
noncomputable def corridorRoughCompositeCandidates
    (z : ℝ) (lower T : ℕ) : Finset ℕ := by
  classical
  exact ((Finset.range T).image (fun i => lower + i)).filter
    (fun n => Composite n ∧ CorridorRough z n)
theorem mem_corridorRoughCompositeCandidates
    {z : ℝ} {lower T n : ℕ} :
    n ∈ corridorRoughCompositeCandidates z lower T ↔
      lower ≤ n ∧ n < lower + T ∧ Composite n ∧ CorridorRough z n := by
  classical
  simp only [corridorRoughCompositeCandidates, Finset.mem_filter,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hcomp, hrough⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _, hcomp, hrough⟩
  · rintro ⟨hnLower, hnUpper, hcomp, hrough⟩
    refine ⟨?_, hcomp, hrough⟩
    have hi : n - lower < T := by omega
    exact ⟨n - lower, hi, by omega⟩
theorem exists_corridor_dense_block_rows
    {lower T B r : ℕ} (candidates : Finset ℕ)
    (hB : 0 < B) (hblocks : 0 < T / B)
    (hrange : ∀ n ∈ candidates,
      lower ≤ n ∧ n < lower + (T / B) * B)
    (hcount : (T / B) * r ≤ candidates.card) :
    ∃ blockIndex : ℕ, blockIndex < T / B ∧
      ∃ row : Fin r → ℕ,
        Function.Injective row ∧
        (∀ i, row i ∈ candidates) ∧
        (∀ i, lower + blockIndex * B ≤ row i ∧
          row i < lower + (blockIndex + 1) * B) := by
  classical
  let blocks := Finset.range (T / B)
  let bucket : ℕ → ℕ := corridorBlockIndex lower B
  have hmaps : ∀ n ∈ candidates, bucket n ∈ blocks := by
    intro n hn
    have hnRange := hrange n hn
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hB).2
    try dsimp [bucket, corridorBlockIndex]
    omega
  have hblocksNonempty : blocks.Nonempty := by
    refine ⟨0, ?_⟩
    simp [blocks, hblocks]
  have hcount' : blocks.card * r ≤ candidates.card := by
    simpa [blocks] using hcount
  obtain ⟨j, hj, hjcard⟩ :=
    Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := candidates) (t := blocks) (f := bucket)
      hmaps hblocksNonempty hcount'
  let fiber := candidates.filter (fun n => bucket n = j)
  let row : Fin r → ℕ := fiber.orderEmbOfCardLe hjcard
  have hrowMem : ∀ i, row i ∈ fiber := by
    intro i
    exact Finset.orderEmbOfCardLe_mem fiber hjcard i
  refine ⟨j, Finset.mem_range.mp hj, row, (fiber.orderEmbOfCardLe hjcard).injective,
    ?_, ?_⟩
  · intro i
    exact (Finset.mem_filter.mp (hrowMem i)).1
  · intro i
    have hiFiber := Finset.mem_filter.mp (hrowMem i)
    have hiRange := hrange (row i) hiFiber.1
    have hquot : (row i - lower) / B = j := by
      simpa [bucket, corridorBlockIndex] using hiFiber.2
    have hmod := Nat.mod_lt (row i - lower) hB
    have hdecomp := Nat.mod_add_div (row i - lower) B
    rw [hquot, Nat.mul_comm B j] at hdecomp
    have hjmul : (j + 1) * B = j * B + B := by ring
    rw [hjmul]
    constructor <;> omega
theorem exists_corridor_rough_composite_block_rows
    {z : ℝ} {lower T B r : ℕ}
    (hB : 0 < B) (hblocks : 0 < T / B)
    (hcount : (T / B) * r ≤
      (corridorRoughCompositeCandidates z lower ((T / B) * B)).card) :
    ∃ blockLower : ℕ, ∃ row : Fin r → ℕ,
      Function.Injective row ∧
      (lower ≤ blockLower ∧ blockLower + B ≤ lower + T) ∧
      (∀ i, blockLower ≤ row i ∧ row i < blockLower + B) ∧
      (∀ i, Composite (row i)) ∧
      (∀ i, CorridorRough z (row i)) := by
  let candidates := corridorRoughCompositeCandidates z lower ((T / B) * B)
  have hrange : ∀ n ∈ candidates,
      lower ≤ n ∧ n < lower + (T / B) * B := by
    intro n hn
    have hspec := mem_corridorRoughCompositeCandidates.mp hn
    exact ⟨hspec.1, hspec.2.1⟩
  obtain ⟨j, hj, row, hrow, hrowMem, hrowBlock⟩ :=
    exists_corridor_dense_block_rows candidates hB hblocks hrange hcount
  let blockLower := lower + j * B
  have hband : ∀ i, blockLower ≤ row i ∧ row i < blockLower + B := by
    intro i
    have hi := hrowBlock i
    dsimp [blockLower]
    have hmul : (j + 1) * B = j * B + B := by ring
    rw [hmul] at hi
    omega
  have hblockRange : lower ≤ blockLower ∧ blockLower + B ≤ lower + T := by
    dsimp [blockLower]
    constructor
    · omega
    · have hjNext : j + 1 ≤ T / B := by omega
      have hmul := Nat.mul_le_mul_right B hjNext
      have hfullLe : (T / B) * B ≤ T := Nat.div_mul_le_self T B
      have hjmul : (j + 1) * B = j * B + B := by ring
      rw [hjmul] at hmul
      omega
  have hcomp : ∀ i, Composite (row i) := by
    intro i
    exact (mem_corridorRoughCompositeCandidates.mp (hrowMem i)).2.2.1
  have hrough : ∀ i, CorridorRough z (row i) := by
    intro i
    exact (mem_corridorRoughCompositeCandidates.mp (hrowMem i)).2.2.2
  exact ⟨blockLower, row, hrow, hblockRange, hband, hcomp, hrough⟩
end
end E1212CrossK
end AlgebraicCorridorBlockSelection

section E1212Rows
namespace E1212CrossK.CorridorScale
noncomputable section
open Filter Real
theorem ell_div_L_tendsto :
    Tendsto (fun N : ℝ => ell N / L N) atTop atTop := by
  have hbase := (Real.tendsto_exp_div_pow_atTop 1).comp L_tendsto
  apply hbase.congr'
  filter_upwards [eventually_large_domain] with N hdom
  simp only [Function.comp_apply, pow_one,
    exp_L (zero_lt_one.trans_le hdom.2.1)]
theorem log_z_tendsto : Tendsto (fun N : ℝ => Real.log (z N)) atTop atTop := by
  have hscaled := ell_div_L_tendsto.const_mul_atTop
    (show (0 : ℝ) < 1 / 1000 by norm_num)
  apply hscaled.congr'
  filter_upwards [eventually_large_domain] with N hdom
  have hu : 0 < u N := by unfold u; nlinarith [hdom.2.2]
  rw [log_z (zero_lt_one.trans hdom.1) hu]
  unfold u
  field_simp [show L N ≠ 0 by exact (zero_lt_one.trans_le hdom.2.2).ne']
theorem z_tendsto : Tendsto z atTop atTop := by
  have hexp := Real.tendsto_exp_atTop.comp log_z_tendsto
  apply hexp.congr'
  filter_upwards [eventually_large_domain] with N hdom
  have hu : 0 < u N := by unfold u; nlinarith [hdom.2.2]
  simp only [Function.comp_apply]
  rw [Real.exp_log (z_pos (zero_lt_one.trans hdom.1) hu)]
def roughW (N : ℝ) : ℕ := Nat.floor (z N)
def roughWW (N : ℝ) : ℕ := roughW N ^ 24
def roughR (N : ℝ) : ℕ := Nat.ceil (3 * (L N + 8))
theorem ev_log_le' : ∀ᶠ t : ℝ in atTop, 1000000 * Real.log t ≤ t := by
  have h := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 1000000 by norm_num)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t ht h1
  have hlog : 0 ≤ Real.log t := Real.log_nonneg h1
  simp only [Real.norm_eq_abs, id] at ht
  rw [abs_of_nonneg hlog, abs_of_nonneg (by linarith)] at ht
  linarith
theorem eventually_rows_numbers :
    ∀ᶠ N : ℝ in atTop,
      100000000 ≤ L N ∧ 100000 ≤ ell N ∧ 1 < N ∧
      Real.exp (L N) = ell N ∧ Real.exp (ell N) = N ∧ 1000000 * L N ≤ ell N := by
  have hLbig := L_tendsto.eventually_ge_atTop (100000000 : ℝ)
  have hell := ell_tendsto.eventually_ge_atTop (100000 : ℝ)
  have h2 := ell_tendsto.eventually ev_log_le'
  filter_upwards [hLbig, hell, h2, eventually_gt_atTop (1 : ℝ)] with N hL hl h2 hN
  exact ⟨hL, hl, hN, exp_L (by linarith), exp_ell (by linarith), h2⟩
set_option maxHeartbeats 1600000 in
theorem eventually_rough_candidates_count :
    ∀ᶠ N : ℝ in atTop, ∀ (lower T : ℕ), Nat.floor (N / 2) ≤ lower →
      N ^ (9 / 10 : ℝ) ≤ (T : ℝ) →
      0 < T / band N ∧
      (T / band N) * rows N ≤
        (corridorRoughCompositeCandidates (z N) lower ((T / band N) * band N)).card := by
  filter_upwards [eventually_rows_numbers] with N hnum
  obtain ⟨hL, hl, hN, heL, heN, hLl⟩ := hnum
  intro lower T hlower hT
  classical
  set ℓ := ell N with hℓ
  set LL := L N with hLL
  set B := band N with hB
  set w := roughW N with hwdef
  set W := roughWW N with hWdef
  set r := roughR N with hrdef
  have hLpos : 0 < LL := by linarith
  have hℓpos : 0 < ℓ := by linarith
  have hu : u N = 1000 * LL := rfl
  set lam := ℓ / (1000 * LL) with hlam
  have hlam_ge : 1000 ≤ lam := by
    rw [hlam, le_div_iff₀ (by positivity)]; linarith
  have hlam_le : lam ≤ ℓ := by
    rw [hlam, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1000 * LL by linarith) hℓpos.le
    linarith
  have hz : z N = Real.exp lam := by
    unfold z
    rw [Real.rpow_def_of_pos (by linarith), hu]
    congr 1
    simp only [hlam, hℓ, ell]
    ring
  have hzge : (4 : ℝ) ≤ z N := by
    rw [hz]
    have := Real.add_one_le_exp lam
    linarith
  have hw_le : (w : ℝ) ≤ z N := Nat.floor_le (by linarith)
  have hw_gt : z N - 1 < (w : ℝ) := by
    have := Nat.lt_floor_add_one (z N)
    rw [hwdef]; unfold roughW; linarith
  have hw_half : z N / 2 ≤ (w : ℝ) := by linarith
  have hw2R : (2 : ℝ) ≤ w := by linarith
  have hw2 : 2 ≤ w := by exact_mod_cast hw2R
  have hwpos : (0 : ℝ) < w := by linarith
  have hlogw_le : Real.log w ≤ lam := by
    have := Real.log_le_log hwpos hw_le
    rwa [hz, Real.log_exp] at this
  have hlogw_ge : lam - 1 ≤ Real.log w := by
    have h1 := Real.log_le_log (by positivity) hw_half
    rw [Real.log_div (by positivity) (by norm_num), hz, Real.log_exp] at h1
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hlogw_pos : 0 < Real.log w := by linarith
  let Q1 := Nat.primesLE w
  let Q2 := Nat.primesLE W
  have hQ1prime : ∀ q ∈ Q1, q.Prime := fun q hq => Nat.prime_of_mem_primesLE hq
  have hQ2prime : ∀ q ∈ Q2, q.Prime := fun q hq => Nat.prime_of_mem_primesLE hq
  have hWge : 2 ≤ W := by
    rw [hWdef]; unfold roughWW
    calc 2 ≤ w := hw2
      _ ≤ w ^ 24 := Nat.le_self_pow (by norm_num) w
  have hlogW : Real.log W = 24 * Real.log w := by
    rw [hWdef]; unfold roughWW; push_cast; rw [Real.log_pow]; push_cast; ring
  have hS1 : corridorPrimeReciprocalMass Q1 ≤ LL + 8 := by
    have h := mass_primesLE_le w hw2
    have : Real.log (Real.log w) ≤ LL :=
      (Real.log_le_log hlogw_pos (hlogw_le.trans hlam_le)).trans (le_of_eq rfl)
    linarith
  have hS2 : corridorPrimeReciprocalMass Q2 ≤ LL + 8 := by
    have h := mass_primesLE_le W hWge
    have hlogWpos : 0 < Real.log W := by rw [hlogW]; positivity
    have h24 : Real.log (Real.log W) ≤ Real.log 24 + LL := by
      have h1 : Real.log W ≤ 24 * ℓ := by rw [hlogW]; linarith
      have := Real.log_le_log hlogWpos h1
      rwa [Real.log_mul (by norm_num) (by linarith)] at this
    have hl24 : Real.log 24 < 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      have e4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
        rw [← Real.exp_add]; norm_num
      have h22 := mul_le_mul h2 h2 (by norm_num) (Real.exp_pos 2).le
      rw [e4]
      linarith
    linarith
  have hS1nn := mass_nonneg Q1
  have hS2nn := mass_nonneg Q2
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hr1 : 3 * (LL + 8) ≤ (r : ℝ) := Nat.le_ceil _
  have hr2 : (r : ℝ) ≤ 3 * (LL + 8) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have he3S1 := mul_le_mul_of_nonneg_right he3.le hS1nn
  have he3S2 := mul_le_mul_of_nonneg_right he3.le hS2nn
  have he1S1 := mul_le_mul_of_nonneg_right he1 hS1nn
  have he1S2 := mul_le_mul_of_nonneg_right he1 hS2nn
  have h2eS1 : 2 * Real.exp 1 * corridorPrimeReciprocalMass Q1 ≤ 2 * r := by
    linarith only [he3S1, hS1, hr1]
  have h2eS2 : 2 * Real.exp 1 * corridorPrimeReciprocalMass Q2 ≤ 2 * r := by
    linarith only [he3S2, hS2, hr1]
  have hth1 : 2 * corridorPrimeReciprocalMass Q1 ≤ ((2 * r + 1 : ℕ) : ℝ) := by
    push_cast; linarith only [he1S1, h2eS1]
  have hth2 : 2 * corridorPrimeReciprocalMass Q2 ≤ ((2 * r + 1 + 1 : ℕ) : ℝ) := by
    push_cast; linarith only [he1S2, h2eS2]
  have hF1 := factorialTerm_le_half_pow hS1nn (2 * r) (by push_cast; linarith)
  have hF2 := factorialTerm_le_half_pow hS2nn (2 * r + 1) (by push_cast; linarith)
  have hhalf : (1 / 2 : ℝ) ^ (2 * r + 1) ≤ (1 / 2) ^ (2 * r) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hFsmall : 4 * (1 / 2 : ℝ) ^ (2 * r) ≤ 1 / (30 * lam) := by
    have h4 : (1 / 2 : ℝ) ^ (2 * r) = 1 / 4 ^ r := by
      rw [pow_mul, one_div_pow, one_div_pow]; norm_num
    rw [h4, mul_one_div]
    have hexpR : Real.exp r ≤ 4 ^ r := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) r
    have hr3 : Real.exp (3 * LL) ≤ Real.exp r := Real.exp_le_exp.mpr (by linarith)
    have hl3 : Real.exp (3 * LL) = ℓ ^ 3 := by
      rw [← heL, ← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hl3] at hr3
    have hcube : 120 * ℓ ≤ ℓ ^ 3 := by
      have hsq : (100000 : ℝ) * 100000 ≤ ℓ * ℓ := mul_le_mul hl hl (by norm_num) (by linarith)
      have h2' : (120 : ℝ) ≤ ℓ ^ 2 := by rw [sq]; linarith
      have h3' := mul_le_mul_of_nonneg_left h2' hℓpos.le
      have e3 : ℓ ^ 3 = ℓ * ℓ ^ 2 := by ring
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hV1 : 1 / (3 * lam) ≤ corridorEulerProduct Q1 :=
    (one_div_le_one_div_of_le (by positivity) (by linarith)).trans (euler_primesLE_ge w hw2)
  have hV2 : corridorEulerProduct Q2 ≤ 1 / (20 * lam) := by
    have h := euler_primesLE_le W (by omega)
    have hlog1 : 20 * lam ≤ Real.log ((W : ℝ) + 1) := by
      have : Real.log W ≤ Real.log ((W : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [hlogW] at this
      linarith
    exact h.trans (one_div_le_one_div_of_le (by positivity) hlog1)
  have hWexp : (W : ℝ) + 2 ≤ Real.exp (25 * lam) := by
    have h1 : (W : ℝ) ≤ Real.exp (24 * lam) := by
      rw [hWdef]; unfold roughWW; push_cast
      calc (w : ℝ) ^ 24 ≤ (z N) ^ 24 := pow_le_pow_left₀ hwpos.le hw_le 24
        _ = Real.exp (24 * lam) := by
          rw [hz, ← Real.exp_nat_mul]; push_cast; ring_nf
    have h2 : Real.exp (25 * lam) = Real.exp (24 * lam) * Real.exp lam := by
      rw [← Real.exp_add]; ring_nf
    have h3 : (4 : ℝ) ≤ Real.exp lam := by rw [← hz]; exact hzge
    have h5 : (1 : ℝ) ≤ Real.exp (24 * lam) := Real.one_le_exp (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (24 * lam)).le
    rw [h2]
    linarith only [h1, h5, h6]
  have hQ1card : ((Q1.card : ℕ) : ℝ) + 1 ≤ (W : ℝ) + 2 := by
    have h2 : Q1.card ≤ w + 1 := by
      unfold Q1 Nat.primesLE Nat.primesBelow
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h3 : w ≤ W := by
      rw [hWdef]; unfold roughWW; exact Nat.le_self_pow (by norm_num) w
    have : Q1.card + 1 ≤ W + 2 := by omega
    exact_mod_cast this
  have hQ2card : ((Q2.card : ℕ) : ℝ) + 1 ≤ (W : ℝ) + 2 := by
    have h2 : Q2.card ≤ W + 1 := by
      unfold Q2 Nat.primesLE Nat.primesBelow
      exact (Finset.card_filter_le _ _).trans (by simp)
    have : ((Q2.card : ℕ) : ℝ) ≤ W + 1 := by exact_mod_cast h2
    linarith
  have hrL : (2 * r + 1 : ℝ) ≤ 7 * LL := by linarith
  have hErr : (((2 * r) * (Q1.card + 1) ^ (2 * r) : ℕ) : ℝ) +
      (((2 * r + 1) * (Q2.card + 1) ^ (2 * r + 1) : ℕ) : ℝ) ≤
      Real.exp (ℓ / 5) := by
    push_cast
    have hbase : (1 : ℝ) ≤ (W : ℝ) + 2 := by linarith
    have hpow : ((W : ℝ) + 2) ^ (2 * r + 1) ≤ Real.exp (ℓ * (7 / 40)) := by
      calc ((W : ℝ) + 2) ^ (2 * r + 1) ≤ Real.exp (25 * lam) ^ (2 * r + 1) :=
            pow_le_pow_left₀ (by linarith) hWexp _
        _ = Real.exp (25 * lam * (2 * r + 1)) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ Real.exp (ℓ * (7 / 40)) := by
            apply Real.exp_le_exp.mpr
            have : 25 * lam * (2 * r + 1) ≤ 25 * lam * (7 * LL) :=
              mul_le_mul_of_nonneg_left hrL (by positivity)
            have hl : 25 * lam * (7 * LL) = ℓ * (7 / 40) := by
              rw [hlam]; field_simp; ring
            linarith
    have e1 : ((Q1.card : ℝ) + 1) ^ (2 * r) ≤ ((W : ℝ) + 2) ^ (2 * r + 1) :=
      (pow_le_pow_left₀ (by positivity) hQ1card _).trans
        (pow_le_pow_right₀ hbase (by omega))
    have e2 : ((Q2.card : ℝ) + 1) ^ (2 * r + 1) ≤ ((W : ℝ) + 2) ^ (2 * r + 1) :=
      pow_le_pow_left₀ (by positivity) hQ2card _
    have e1' := mul_le_mul_of_nonneg_left (e1.trans hpow) (by positivity : (0 : ℝ) ≤ 2 * r)
    have e2' := mul_le_mul_of_nonneg_left (e2.trans hpow)
      (by positivity : (0 : ℝ) ≤ 2 * r + 1)
    have hsmall : 2 * (2 * r + 1) ≤ Real.exp (ℓ / 40) := by
      have hq := Real.add_one_le_exp (ℓ / 40)
      linarith only [hq, hrL, hLl, hLpos]
    have hsplit : Real.exp (ℓ / 5) = Real.exp (ℓ / 40) * Real.exp (ℓ * (7 / 40)) := by
      rw [← Real.exp_add]; ring_nf
    have hE0 := Real.exp_pos (ℓ * (7 / 40))
    have hsm := mul_le_mul_of_nonneg_right hsmall hE0.le
    rw [hsplit]
    linarith only [e1', e2', hsm, hE0]
  have hT9 : Real.exp (ℓ * (9 / 10)) ≤ (T : ℝ) := by
    rw [← heN] at hT
    rwa [← Real.exp_mul] at hT
  have hBR : (B : ℝ) ≤ 10000 * ℓ ^ 2 + 1 := by
    rw [hB]; unfold band
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hBge : 10000 * ℓ ^ 2 ≤ (B : ℝ) := by rw [hB]; unfold band; exact Nat.le_ceil _
  have hBpos : 0 < B := by
    have hl2 : (0 : ℝ) < ℓ ^ 2 := by positivity
    have : (0 : ℝ) < B := by linarith
    exact_mod_cast this
  have hexpbig : 2 * (10000 * ℓ ^ 2 + 1) ≤ Real.exp (ℓ * (9 / 10)) := by
    have hq := Real.pow_div_factorial_le_exp (ℓ * (9 / 10)) (by positivity) 3
    have hf3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hf3] at hq
    have hcu : (ℓ * (9 / 10)) ^ 3 = (729 / 1000) * (ℓ ^ 2 * ℓ) := by ring
    rw [hcu] at hq
    have hl2 : (0 : ℝ) ≤ ℓ ^ 2 := by positivity
    have hl' : (100000000000000 : ℝ) ≤ ℓ := by linarith
    have hll := mul_le_mul_of_nonneg_left hl' hl2
    have hsq : (100000 : ℝ) * 100000 ≤ ℓ * ℓ := mul_le_mul hl hl (by norm_num) (by linarith)
    have hsq' : ℓ ^ 2 = ℓ * ℓ := sq ℓ
    linarith only [hq, hll, hsq, hsq']
  have h2B : 2 * B ≤ T := by
    have : (2 * B : ℝ) ≤ T := by linarith
    exact_mod_cast this
  have hblocks : 0 < T / B := Nat.div_pos (by omega) hBpos
  refine ⟨hblocks, ?_⟩
  set T' := (T / B) * B with hT'
  have hT'T : T ≤ 2 * T' := by
    have hrem := Nat.mod_lt T hBpos
    have hdecomp := Nat.mod_add_div T B
    have h1 : B ≤ B * (T / B) := Nat.le_mul_of_pos_right _ hblocks
    rw [hT', Nat.mul_comm (T / B) B]
    linarith only [hrem, hdecomp, h1]
  have hlowerW : W < lower := by
    have hN2 : N / 2 - 1 < (Nat.floor (N / 2) : ℝ) := by
      have := Nat.lt_floor_add_one (N / 2); linarith
    have hW1 : (W : ℝ) + 2 ≤ Real.exp (ℓ / 5) := by
      have : Real.exp (25 * lam) ≤ Real.exp (ℓ / 5) := by
        apply Real.exp_le_exp.mpr
        rw [hlam]
        rw [show 25 * (ℓ / (1000 * LL)) = ℓ / (40 * LL) by ring]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := mul_le_mul_of_nonneg_left (show (5 : ℝ) ≤ 40 * LL by linarith) hℓpos.le
        linarith
      linarith
    have hNbig : 4 * Real.exp (ℓ / 5) ≤ N := by
      rw [← heN]
      have hq := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ ℓ * (4 / 5) by positivity)
      have hsplit : Real.exp ℓ = Real.exp (ℓ / 5) * Real.exp (ℓ * (4 / 5)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hsplit]
      have hE5 := Real.exp_pos (ℓ / 5)
      have h4 : (4 : ℝ) ≤ Real.exp (ℓ * (4 / 5)) := by
        have := Real.add_one_le_exp (ℓ * (4 / 5))
        linarith
      have := mul_le_mul_of_nonneg_left h4 hE5.le
      linarith
    have : (W : ℝ) < lower := by
      have hl : (Nat.floor (N / 2) : ℝ) ≤ lower := by exact_mod_cast hlower
      linarith
    exact_mod_cast this
  have hTpos' : (0 : ℝ) < T' := by
    have : 0 < T' := Nat.mul_pos hblocks hBpos
    exact_mod_cast this
  have hpos' : (T' : ℝ) * (1 / (8 * lam)) + Real.exp (ℓ / 5) ≤
      (T' : ℝ) * (corridorEulerProduct Q1 -
        2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q1) (2 * r)) -
      (((2 * r) * (Q1.card + 1) ^ (2 * r) : ℕ) : ℝ) -
      ((T' : ℝ) * (corridorEulerProduct Q2 +
        2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q2) (2 * r + 1)) +
      (((2 * r + 1) * (Q2.card + 1) ^ (2 * r + 1) : ℕ) : ℝ)) := by
    have hbr : 1 / (4 * lam) ≤ (corridorEulerProduct Q1 -
        2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q1) (2 * r)) -
        (corridorEulerProduct Q2 +
        2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q2) (2 * r + 1)) := by
      have hq : 1 / (4 * lam) + 1 / (20 * lam) + 1 / (30 * lam) ≤ 1 / (3 * lam) := by
        have e1 : 1 / (4 * lam) + 1 / (20 * lam) + 1 / (30 * lam) =
            (1 / 4 + 1 / 20 + 1 / 30) * lam⁻¹ := by ring
        have e2 : 1 / (3 * lam) = (1 / 3) * lam⁻¹ := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr (by linarith))
      linarith
    have hmain := mul_le_mul_of_nonneg_left hbr hTpos'.le
    have hT'big : 2 * Real.exp (ℓ / 5) ≤ (T' : ℝ) * (1 / (8 * lam)) := by
      have hT'R : Real.exp (ℓ * (9 / 10)) ≤ 2 * (T' : ℝ) := by
        have : (T : ℝ) ≤ 2 * T' := by exact_mod_cast hT'T
        linarith
      have hsplit : Real.exp (ℓ * (9 / 10)) = Real.exp (ℓ / 5) * Real.exp (ℓ * (7 / 10)) := by
        rw [← Real.exp_add]; ring_nf
      have hq := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ ℓ * (7 / 10) by positivity)
      have h16 : 32 * lam ≤ Real.exp (ℓ * (7 / 10)) := by
        have := Real.add_one_le_exp (ℓ * (7 / 10))
        have hll := mul_le_mul_of_nonneg_left hl hℓpos.le
        linarith only [hq, hll, hlam_le, hℓpos]
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      have hE := Real.exp_pos (ℓ / 5)
      have h16' := mul_le_mul_of_nonneg_left h16 hE.le
      rw [hsplit] at hT'R
      linarith only [h16', hT'R]
    have hsplit8 : (T' : ℝ) * (1 / (4 * lam)) = (T' : ℝ) * (1 / (8 * lam)) +
        (T' : ℝ) * (1 / (8 * lam)) := by ring
    linarith only [hmain, hsplit8, hT'big, hErr]
  have hsl := sieve_lower Q1 hQ1prime r (by omega : 0 < lower) T' hth1
  have hsu := sieve_upper Q2 hQ2prime r (by omega : 0 < lower) T' hth2
  obtain ⟨hcard, hmem⟩ := exists_many_composite_avoiding Q1 Q2 lower T' W
    (fun q hq => ⟨hQ2prime q hq, Nat.le_of_mem_primesLE hq⟩) hlowerW
  have hsub : ((corridorPrimeStateAvoidingInterval Q1 lower T') \
      (corridorPrimeStateAvoidingInterval Q2 lower T')) ⊆
      corridorRoughCompositeCandidates (z N) lower T' := by
    intro n hn
    obtain ⟨h1, h2, h3, h4⟩ := hmem n hn
    rw [mem_corridorRoughCompositeCandidates]
    refine ⟨h1, h2, h4, ?_⟩
    intro p hp hpn
    by_contra hpz
    push_neg at hpz
    have hpw : p ≤ w := Nat.le_floor hpz
    exact h3 p (Nat.mem_primesLE.mpr ⟨hpw, hp⟩) hpn
  have hcardsub := Finset.card_le_card hsub
  have hrows : (rows N : ℝ) ≤ (B : ℝ) * (1 / (8 * lam)) := by
    have hr := (rows_bounds (by linarith : 1 ≤ L N)).2
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    have hlam8 : 8 * lam = ℓ / (125 * LL) := by rw [hlam]; field_simp; ring
    rw [hlam8]
    have : (20000000 * LL ^ 2) * (ℓ / (125 * LL)) = 160000 * LL * ℓ := by
      field_simp; ring
    have hBl : 160000 * LL * ℓ ≤ (B : ℝ) := by
      have h16 := mul_le_mul_of_nonneg_left (show 16 * LL ≤ ℓ by linarith) hℓpos.le
      have hsq' : ℓ ^ 2 = ℓ * ℓ := sq ℓ
      linarith only [h16, hsq', hBge]
    calc (rows N : ℝ) * (ℓ / (125 * LL)) ≤ (20000000 * LL ^ 2) * (ℓ / (125 * LL)) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
      _ ≤ B := by linarith
  have hgoal : (((T / B) * rows N : ℕ) : ℝ) ≤
      ((corridorRoughCompositeCandidates (z N) lower T').card : ℝ) := by
    have h1 : (((T / B) * rows N : ℕ) : ℝ) ≤ (T' : ℝ) * (1 / (8 * lam)) := by
      rw [hT']; push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hrows (Nat.cast_nonneg _)
    have h2 : ((corridorPrimeStateAvoidingInterval Q1 lower T').card : ℝ) -
        ((corridorPrimeStateAvoidingInterval Q2 lower T').card : ℝ) ≤
        ((corridorRoughCompositeCandidates (z N) lower T').card : ℝ) :=
      hcard.trans (by exact_mod_cast hcardsub)
    have hE := Real.exp_pos (ℓ / 5)
    linarith
  exact_mod_cast hgoal
theorem eventually_band_rows :
    ∀ᶠ N : ℝ in atTop, ∀ (lower T : ℕ), Nat.floor (N / 2) ≤ lower →
      N ^ (9 / 10 : ℝ) ≤ (T : ℝ) →
      ∃ blockLower : ℕ, ∃ row : Fin (rows N) → ℕ,
        Function.Injective row ∧
        (lower ≤ blockLower ∧ blockLower + band N ≤ lower + T) ∧
        (∀ i, blockLower ≤ row i ∧ row i < blockLower + band N) ∧
        (∀ i, Composite (row i)) ∧
        (∀ i, CorridorRough (z N) (row i)) := by
  filter_upwards [eventually_rough_candidates_count, eventually_rows_numbers] with N hc hnum
  intro lower T hlower hT
  obtain ⟨hblocks, hcount⟩ := hc lower T hlower hT
  have hB : 0 < band N := Nat.pos_of_ne_zero (by
    intro h; rw [h] at hblocks; simp at hblocks)
  exact exists_corridor_rough_composite_block_rows hB hblocks hcount
end
end E1212CrossK.CorridorScale
end E1212Rows

section AlgebraicCorridorScaleLogBounds
namespace E1212CrossK.CorridorScale
noncomputable section
theorem log_factorial_le_mul_log (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
  have h : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hpos h
    _ = (n : ℝ) * Real.log n := by rw [Real.log_pow]
theorem radius_bounds {N : ℝ} (hell : 1 ≤ ell N) :
    1 ≤ radius N ∧ (radius N : ℝ) ≤ 10005 * Real.exp (L N ^ 2 + 2 * L N) := by
  have hell0 : 0 < ell N := zero_lt_one.trans_le hell
  have hL0 : 0 ≤ L N := Real.log_nonneg hell
  have hE1 : (1 : ℝ) ≤ Real.exp (L N ^ 2 + 2 * L N) := Real.one_le_exp (by positivity)
  have hE2 : Real.exp (L N ^ 2) ≤ Real.exp (L N ^ 2 + 2 * L N) :=
    Real.exp_le_exp.mpr (by linarith)
  have hE3 : ell N ^ 2 ≤ Real.exp (L N ^ 2 + 2 * L N) := by
    have h : ell N ^ 2 = Real.exp (2 * L N) := by
      rw [← exp_L hell0, ← Real.exp_nat_mul]; push_cast; ring_nf
    rw [h]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hD : (supportGap N : ℝ) ≤ Real.exp (L N ^ 2) + 1 :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hB : (band N : ℝ) ≤ 10000 * ell N ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (sq_nonneg (ell N)))).le
  have hD1Real : (1 : ℝ) ≤ supportGap N :=
    (Real.one_le_exp (by positivity)).trans (Nat.le_ceil _)
  have hD1 : 1 ≤ supportGap N := by exact_mod_cast hD1Real
  constructor
  · unfold radius
    omega
  · simp only [radius, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith
theorem radius_pos {N : ℝ} (hell : 1 ≤ ell N) : 0 < (radius N : ℝ) := by
  exact_mod_cast (show 0 < radius N from (radius_bounds hell).1)
theorem log_radius_le {N : ℝ} (hell : 1 ≤ ell N) (hL : 1 ≤ L N) :
    Real.log (radius N : ℝ) ≤ 15 * L N ^ 2 := by
  have hbound := Real.log_le_log (radius_pos hell) (radius_bounds hell).2
  rw [Real.log_mul (by norm_num : (10005 : ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at hbound
  have hconst : Real.log 10005 < 12 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.pow_div_factorial_le_exp (12 : ℝ) (by norm_num) 8
    norm_num [Nat.factorial] at h
    linarith
  nlinarith
theorem log_rows_le {N : ℝ} (hL : 1 ≤ L N) :
    Real.log (rows N : ℝ) ≤ 20000002 * L N := by
  obtain ⟨hr, hrUpper⟩ := rows_bounds hL
  have hr0 : (0 : ℝ) < rows N := by exact_mod_cast (show 0 < rows N from hr)
  have hL0 : 0 < L N := zero_lt_one.trans_le hL
  have hb := Real.log_le_log hr0 hrUpper
  rw [Real.log_mul (by norm_num : (20000000 : ℝ) ≠ 0) (pow_ne_zero _ hL0.ne'), Real.log_pow] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20000000)
  have hlogL := Real.log_le_sub_one_of_pos hL0
  linarith
theorem coefficientBound_pos {N : ℝ} (hell : 1 ≤ ell N) : 0 < coefficientBound N := by
  exact mul_pos (by exact_mod_cast Nat.factorial_pos (rows N))
    (pow_pos (radius_pos hell) _)
theorem log_coefficientBound_le {N : ℝ} (hell : 1 ≤ ell N) (hL : 1 ≤ L N) :
    Real.log (coefficientBound N) ≤ 2000000000000000 * L N ^ 5 := by
  obtain ⟨hr, hrUpper⟩ := rows_bounds hL
  have hdUpper := (degree_bounds hL).2
  have hr0 : (0 : ℝ) ≤ rows N := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ degree N := Nat.cast_nonneg _
  have hL0 : 0 ≤ L N := zero_le_one.trans hL
  have hfact := log_factorial_le_mul_log (rows N)
  have hrowlog : (rows N : ℝ) * Real.log (rows N : ℝ) ≤
      (20000000 * L N ^ 2) * (20000002 * L N) := by
    exact (mul_le_mul_of_nonneg_left (log_rows_le hL) hr0).trans
      (mul_le_mul_of_nonneg_right hrUpper (mul_nonneg (by norm_num) hL0))
  have hdr : (degree N : ℝ) * (rows N : ℝ) ≤ (5000 * L N) * (20000000 * L N ^ 2) :=
    mul_le_mul hdUpper hrUpper hr0 (mul_nonneg (by norm_num) hL0)
  have hradiuslog : (degree N : ℝ) * (rows N : ℝ) * Real.log (radius N : ℝ) ≤
      ((5000 * L N) * (20000000 * L N ^ 2)) * (15 * L N ^ 2) := by
    exact (mul_le_mul_of_nonneg_left (log_radius_le hell hL) (mul_nonneg hd0 hr0)).trans
      (mul_le_mul_of_nonneg_right hdr (mul_nonneg (by norm_num) (sq_nonneg _)))
  have hL35 : L N ^ 3 ≤ L N ^ 5 := pow_le_pow_right₀ hL (by norm_num)
  rw [coefficientBound,
    Real.log_mul (by exact_mod_cast (Nat.factorial_ne_zero (rows N)))
      (pow_ne_zero _ (radius_pos hell).ne'), Real.log_pow, Nat.cast_mul]
  calc
    Real.log ((rows N).factorial : ℝ) + (degree N : ℝ) * (rows N : ℝ) * Real.log (radius N : ℝ) ≤
        (20000000 * L N ^ 2) * (20000002 * L N) +
          ((5000 * L N) * (20000000 * L N ^ 2)) * (15 * L N ^ 2) :=
      add_le_add (hfact.trans hrowlog) hradiuslog
    _ ≤ 2000000000000000 * L N ^ 5 := by
      nlinarith [pow_nonneg hL0 5]
theorem valueBound_pos {N : ℝ} (hN : 0 < N) (hell : 1 ≤ ell N) : 0 < valueBound N := by
  unfold valueBound
  exact mul_pos (mul_pos (by positivity) (coefficientBound_pos hell))
    (pow_pos (mul_pos (by norm_num) hN) _)
theorem log_valueBound_le {N : ℝ} (hN : 0 < N) (hell : 1 ≤ ell N) (hL : 1 ≤ L N) :
    Real.log (valueBound N) ≤ (degree N : ℝ) * ell N + 3000000000000000 * L N ^ 5 := by
  have hr0 : (0 : ℝ) ≤ rows N := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ degree N := Nat.cast_nonneg _
  have hr1 : (0 : ℝ) < (rows N : ℝ) + 1 := by positivity
  have hc := coefficientBound_pos hell
  have hcoef := log_coefficientBound_le hell hL
  have hrows := (rows_bounds hL).2
  have hdegree := (degree_bounds hL).2
  have hcard := Real.log_le_sub_one_of_pos hr1
  have hlog4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have hdlog : (degree N : ℝ) * Real.log 4 ≤ 15000 * L N := by
    have ht := mul_le_mul_of_nonneg_left hlog4 hd0
    nlinarith
  have hL25 : L N ^ 2 ≤ L N ^ 5 := pow_le_pow_right₀ hL (by norm_num)
  have hL15 : L N ≤ L N ^ 5 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hL (by norm_num : 1 ≤ 5))
  rw [valueBound, Real.log_mul (mul_ne_zero hr1.ne' hc.ne')
    (pow_ne_zero _ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hN.ne')),
    Real.log_mul hr1.ne' hc.ne', Real.log_pow,
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hN.ne']
  change _ ≤ (degree N : ℝ) * Real.log N + 3000000000000000 * L N ^ 5
  nlinarith [pow_nonneg (zero_le_one.trans hL) 5]
end
end E1212CrossK.CorridorScale
end AlgebraicCorridorScaleLogBounds

section AlgebraicCorridorCofactors
namespace E1212CrossK
noncomputable section
open scoped BigOperators
def corridorCofactorVector {t : ℕ}
    (A : Matrix (Fin t) (Fin (t + 1)) ℤ) (j : Fin (t + 1)) : ℤ :=
  (-1 : ℤ) ^ j.val * (A.submatrix id j.succAbove).det
def corridorBorderMatrix {t : ℕ} (row : Fin (t + 1) → ℤ)
    (A : Matrix (Fin t) (Fin (t + 1)) ℤ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ :=
  Matrix.of (Fin.cons row (fun i => A i) : Fin (t + 1) → Fin (t + 1) → ℤ)
@[simp] theorem corridorBorderMatrix_zero {t : ℕ} (row : Fin (t + 1) → ℤ)
    (A : Matrix (Fin t) (Fin (t + 1)) ℤ) (k : Fin (t + 1)) :
    corridorBorderMatrix row A 0 k = row k := by
  simp [corridorBorderMatrix]
@[simp] theorem corridorBorderMatrix_succ {t : ℕ} (row : Fin (t + 1) → ℤ)
    (A : Matrix (Fin t) (Fin (t + 1)) ℤ) (i : Fin t) (k : Fin (t + 1)) :
    corridorBorderMatrix row A i.succ k = A i k := by
  simp [corridorBorderMatrix]
theorem corridorCofactorVector_dot_eq_border_det {t : ℕ}
    (A : Matrix (Fin t) (Fin (t + 1)) ℤ) (row : Fin (t + 1) → ℤ) :
    (∑ j, row j * corridorCofactorVector A j) =
      Matrix.det (corridorBorderMatrix row A) := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hminor :
      Matrix.submatrix (corridorBorderMatrix row A) Fin.succ j.succAbove =
        A.submatrix id j.succAbove := by
    ext i k
    simp [Matrix.submatrix_apply]
  rw [hminor, corridorBorderMatrix_zero]
  simp only [corridorCofactorVector]
  ring
theorem corridorCofactorVector_annihilates_rows {t : ℕ}
    (A : Matrix (Fin t) (Fin (t + 1)) ℤ) (i : Fin t) :
    ∑ j, A i j * corridorCofactorVector A j = 0 := by
  rw [corridorCofactorVector_dot_eq_border_det]
  apply Matrix.det_zero_of_row_eq (M := corridorBorderMatrix (fun j => A i j) A)
    (Fin.succ_ne_zero i).symm
  funext k
  simp
theorem corridorCofactorVector_ne_zero_of_minor {t : ℕ}
    (A : Matrix (Fin t) (Fin (t + 1)) ℤ) (j : Fin (t + 1))
    (hminor : (A.submatrix id j.succAbove).det ≠ 0) :
    corridorCofactorVector A ≠ 0 := by
  have hj : corridorCofactorVector A j ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0)) hminor
  intro hzero
  exact hj (congrFun hzero j)
theorem corridorCofactorVector_height_bound {t d : ℕ} {R : ℝ}
    (A : Matrix (Fin t) (Fin (t + 1)) ℤ)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ R ^ d) (j : Fin (t + 1)) :
    |(corridorCofactorVector A j : ℝ)| ≤ (t.factorial : ℝ) * R ^ (d * t) := by
  have hdet := Matrix.det_le
    (A := (A.submatrix id j.succAbove).map (fun z : ℤ => (z : ℝ)))
    (abv := (AbsoluteValue.abs : AbsoluteValue ℝ ℝ)) (x := R ^ d)
    (fun i k => by simpa using hA i (j.succAbove k))
  have habs : |(corridorCofactorVector A j : ℝ)| =
      |((A.submatrix id j.succAbove).det : ℝ)| := by
    simp [corridorCofactorVector, abs_mul, abs_pow]
  rw [habs, Int.cast_det]
  have hdet' : |((A.submatrix id j.succAbove).map (fun z : ℤ => (z : ℝ))).det| ≤
      (Fintype.card (Fin t)).factorial • (R ^ d) ^ Fintype.card (Fin t) := hdet
  simpa only [Fintype.card_fin, nsmul_eq_mul, ← pow_mul] using hdet'
end
end E1212CrossK
end AlgebraicCorridorCofactors

section AlgebraicCorridorMaximalMinor
namespace E1212CrossK
noncomputable section
open scoped BigOperators
theorem corridorMinor_rows_injective {r c t : ℕ}
    (M : Matrix (Fin r) (Fin c) ℤ) (rows : Fin t → Fin r) (cols : Fin t → Fin c)
    (hdet : (M.submatrix rows cols).det ≠ 0) : Function.Injective rows := by
  intro i j heq
  by_contra hij
  apply hdet
  apply Matrix.det_zero_of_row_eq hij
  funext k
  exact congrArg (fun a => M a (cols k)) heq
theorem corridorMinor_cols_injective {r c t : ℕ}
    (M : Matrix (Fin r) (Fin c) ℤ) (rows : Fin t → Fin r) (cols : Fin t → Fin c)
    (hdet : (M.submatrix rows cols).det ≠ 0) : Function.Injective cols := by
  intro i j heq
  by_contra hij
  apply hdet
  apply Matrix.det_zero_of_column_eq hij
  intro k
  exact congrArg (M (rows k)) heq
theorem corridorMinor_order_le_rows {r c t : ℕ}
    (M : Matrix (Fin r) (Fin c) ℤ) (rows : Fin t → Fin r) (cols : Fin t → Fin c)
    (hdet : (M.submatrix rows cols).det ≠ 0) : t ≤ r := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective rows (corridorMinor_rows_injective M rows cols hdet)
theorem corridor_exists_maximal_minor {r : ℕ}
    (M : Matrix (Fin r) (Fin (r + 1)) ℤ) :
    ∃ t : ℕ, t ≤ r ∧ ∃ rows : Fin t → Fin r, ∃ cols : Fin t → Fin (r + 1),
      Function.Injective rows ∧ Function.Injective cols ∧
      (M.submatrix rows cols).det ≠ 0 ∧
      ∀ (rows' : Fin (t + 1) → Fin r) (cols' : Fin (t + 1) → Fin (r + 1)),
        (M.submatrix rows' cols').det = 0 := by
  classical
  let P : ℕ → Prop := fun t =>
    ∃ rows : Fin t → Fin r, ∃ cols : Fin t → Fin (r + 1),
      (M.submatrix rows cols).det ≠ 0
  have hzero : P 0 := by
    refine ⟨Fin.elim0, Fin.elim0, ?_⟩
    simp
  let t := Nat.findGreatest P r
  have ht : P t := Nat.findGreatest_spec (Nat.zero_le r) hzero
  obtain ⟨rows, cols, hdet⟩ := ht
  refine ⟨t, Nat.findGreatest_le r, rows, cols,
    corridorMinor_rows_injective M rows cols hdet,
    corridorMinor_cols_injective M rows cols hdet, hdet, ?_⟩
  intro rows' cols'
  by_contra hnonzero
  have hbound := corridorMinor_order_le_rows M rows' cols' hnonzero
  have htoo := Nat.le_findGreatest hbound (show P (t + 1) from ⟨rows', cols', hnonzero⟩)
  change t + 1 ≤ t at htoo
  omega
theorem corridor_exists_bounded_minor_kernel {r d : ℕ} {R : ℝ}
    (M : Matrix (Fin r) (Fin (r + 1)) ℤ) (hR : 1 ≤ R)
    (hM : ∀ i j, |(M i j : ℝ)| ≤ R ^ d) :
    ∃ t : ℕ, t ≤ r ∧ ∃ cols : Fin (t + 1) → Fin (r + 1),
      ∃ weight : Fin (t + 1) → ℤ,
        Function.Injective cols ∧ weight ≠ 0 ∧
        (∀ i, ∑ j, M i (cols j) * weight j = 0) ∧
        (∀ j, |(weight j : ℝ)| ≤ (r.factorial : ℝ) * R ^ (d * r)) := by
  classical
  obtain ⟨t, htr, rows, oldCols, _hrows, hcols, hdet, hmax⟩ :=
    corridor_exists_maximal_minor M
  have hextra : ∃ extra : Fin (r + 1), extra ∉ Set.range oldCols := by
    by_contra hnone
    push_neg at hnone
    have hsurj : Function.Surjective oldCols := hnone
    have hcard := Fintype.card_le_of_surjective oldCols hsurj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨extra, hextra⟩ := hextra
  let cols : Fin (t + 1) → Fin (r + 1) := Fin.cons extra oldCols
  let A : Matrix (Fin t) (Fin (t + 1)) ℤ := M.submatrix rows cols
  let weight : Fin (t + 1) → ℤ := corridorCofactorVector A
  have hcols' : Function.Injective cols := Fin.cons_injective_of_injective hextra hcols
  have hminor : (A.submatrix id (0 : Fin (t + 1)).succAbove).det ≠ 0 := by
    simpa only [A, cols, Matrix.submatrix, Matrix.of_apply, Fin.succAbove_zero, Fin.cons_succ,
      id_eq] using hdet
  refine ⟨t, htr, cols, weight, hcols', corridorCofactorVector_ne_zero_of_minor A 0 hminor, ?_, ?_⟩
  · intro i
    change (∑ j, (fun j => M i (cols j)) j * corridorCofactorVector A j) = 0
    rw [corridorCofactorVector_dot_eq_border_det]
    have hborder :
        corridorBorderMatrix (fun j => M i (cols j)) A =
          M.submatrix (Fin.cons i rows) cols := by
      ext j k
      cases j using Fin.cases <;> simp [A, Matrix.submatrix_apply]
    rw [hborder]
    exact hmax (Fin.cons i rows) cols
  · intro j
    have hlocal := corridorCofactorVector_height_bound A
      (fun i k => hM (rows i) (cols k)) j
    have hfactorial : (t.factorial : ℝ) ≤ (r.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le htr
    have hpower : R ^ (d * t) ≤ R ^ (d * r) :=
      pow_le_pow_right₀ hR (Nat.mul_le_mul_left d htr)
    exact hlocal.trans (mul_le_mul hfactorial hpower
      (pow_nonneg (zero_le_one.trans hR) _) (Nat.cast_nonneg _))
end
end E1212CrossK
end AlgebraicCorridorMaximalMinor

section AlgebraicCorridorSparsePolynomial
namespace E1212CrossK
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
end E1212CrossK
end AlgebraicCorridorSparsePolynomial

section AlgebraicCorridorEvaluation
namespace E1212CrossK
open scoped BigOperators
theorem corridorPolynomial_eval_modEq {σ : Type*} (H : MvPolynomial σ ℤ)
    {q : ℤ} {a b : σ → ℤ} (hab : ∀ i, a i ≡ b i [ZMOD q]) :
    MvPolynomial.eval a H ≡ MvPolynomial.eval b H [ZMOD q] := by
  refine MvPolynomial.induction_on
    (motive := fun P => MvPolynomial.eval a P ≡ MvPolynomial.eval b P [ZMOD q]) H ?_ ?_ ?_
  · intro c
    simpa only [MvPolynomial.eval_C] using (Int.ModEq.refl (n := q) c)
  · intro P Q hP hQ
    simpa only [MvPolynomial.eval_add] using hP.add hQ
  · intro P i hP
    simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hP.mul (hab i)
theorem corridorPolynomial_dvd_eval_neg_root (H : MvPolynomial (Fin 2) ℤ)
    (root offset : Fin 2 → ℤ) (q : ℤ)
    (hzero : MvPolynomial.eval offset H = 0)
    (hdiv : ∀ i, q ∣ root i + offset i) :
    q ∣ MvPolynomial.eval (fun i => -root i) H := by
  have hmod : ∀ i, offset i ≡ -root i [ZMOD q] := by
    intro i
    apply Int.modEq_iff_dvd.mpr
    rw [show -root i - offset i = -(root i + offset i) by ring]
    exact dvd_neg.mpr (hdiv i)
  have heval := corridorPolynomial_eval_modEq H hmod
  rw [hzero] at heval
  exact Int.modEq_zero_iff_dvd.mp heval.symm
theorem corridorPolynomial_prime_product_dvd_eval_neg_root
    {ι : Type*} [Fintype ι] (H : MvPolynomial (Fin 2) ℤ)
    (root : Fin 2 → ℤ) (offset : ι → Fin 2 → ℤ) (q : ι → ℕ)
    (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hzero : ∀ i, MvPolynomial.eval (offset i) H = 0)
    (hdiv : ∀ i j, (q i : ℤ) ∣ root j + offset i j) :
    ((∏ i, q i : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j => -root j) H := by
  apply Int.natCast_dvd.mpr
  apply Fintype.prod_dvd_of_isRelPrime
  · intro i j hij
    apply Nat.coprime_iff_isRelPrime.mp
    apply (Nat.coprime_primes (hq i) (hq j)).mpr
    exact fun heq => hij (hinj heq)
  · intro i
    exact Int.natCast_dvd.mp
      (corridorPolynomial_dvd_eval_neg_root H root (offset i) (q i) (hzero i) (hdiv i))
theorem corridorPolynomial_eval_eq_zero_of_prime_product_large
    {ι : Type*} [Fintype ι] (H : MvPolynomial (Fin 2) ℤ)
    (root : Fin 2 → ℤ) (offset : ι → Fin 2 → ℤ) (q : ι → ℕ)
    (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hzero : ∀ i, MvPolynomial.eval (offset i) H = 0)
    (hdiv : ∀ i j, (q i : ℤ) ∣ root j + offset i j)
    (hsize : (MvPolynomial.eval (fun j => -root j) H).natAbs < ∏ i, q i) :
    MvPolynomial.eval (fun j => -root j) H = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (corridorPolynomial_prime_product_dvd_eval_neg_root H root offset q hq hinj hzero hdiv)
  simpa only [Int.natAbs_natCast] using hsize
end E1212CrossK
end AlgebraicCorridorEvaluation

section AlgebraicCorridorInterpolation
namespace E1212CrossK
noncomputable section
open scoped BigOperators
theorem corridor_integer_interpolation (d : ℕ) (_hd : 1 ≤ d) (R : ℝ) (hR : 1 ≤ R)
    (point : Fin (corridorInterpolationRowCount d) → Fin 2 → ℤ)
    (hpoint : ∀ i k, |(point i k : ℝ)| ≤ R) :
    ∃ H : MvPolynomial (Fin 2) ℤ,
      H ≠ 0 ∧ H.totalDegree ≤ d ∧
      (∀ i, MvPolynomial.eval (point i) H = 0) ∧
      (corridorPolynomialHeight H : ℝ) ≤
        ((corridorInterpolationRowCount d).factorial : ℝ) *
          R ^ (d * corridorInterpolationRowCount d) := by
  classical
  let r := corridorInterpolationRowCount d
  have hcard : (corridorMonomialExponents d).card = r + 1 :=
    (corridorMonomialExponents_card d).trans (corridorInterpolationRowCount_succ d).symm
  let enumerate : Fin (r + 1) ≃ ↥(corridorMonomialExponents d) :=
    (Finset.equivFinOfCardEq hcard).symm
  let monomial : Fin (r + 1) → (Fin 2 →₀ ℕ) := fun j => (enumerate j).val
  have hmono : Function.Injective monomial :=
    Subtype.val_injective.comp enumerate.injective
  have hdegree : ∀ j, (monomial j).sum (fun _ n => n) ≤ d :=
    fun j => mem_corridorMonomialExponents.mp (enumerate j).property
  let M : Matrix (Fin r) (Fin (r + 1)) ℤ :=
    fun i j => MvPolynomial.eval (point i) (MvPolynomial.monomial (monomial j) 1)
  have hM : ∀ i j, |(M i j : ℝ)| ≤ R ^ d :=
    fun i j => corridor_eval_monomial_abs_le (point i) (monomial j) hR (hpoint i) (hdegree j)
  obtain ⟨t, _htr, cols, weight, hcols, hweight, hkernel, hheight⟩ :=
    corridor_exists_bounded_minor_kernel M hR hM
  let selected : Fin (t + 1) → (Fin 2 →₀ ℕ) := monomial ∘ cols
  have hselected : Function.Injective selected := hmono.comp hcols
  let H := corridorSparsePolynomial selected weight
  refine ⟨H, corridorSparsePolynomial_ne_zero selected weight hselected hweight,
    corridorSparsePolynomial_totalDegree_le selected weight (fun j => hdegree (cols j)), ?_, ?_⟩
  · intro i
    rw [corridorSparsePolynomial_eval]
    calc
      (∑ j, weight j * MvPolynomial.eval (point i) (MvPolynomial.monomial (selected j) 1)) =
          ∑ j, M i (cols j) * weight j := by
        apply Finset.sum_congr rfl
        intro j _
        exact mul_comm _ _
      _ = 0 := hkernel i
  · have hB : 0 ≤ (r.factorial : ℝ) * R ^ (d * r) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hR) _)
    exact corridorPolynomialHeight_le_of_coeff_bound H hB
      (corridorSparsePolynomial_coeff_bound selected weight hselected hB hheight)
theorem corridor_integer_interpolation_and_divisibility
    (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 1 ≤ R)
    (point : Fin (corridorInterpolationRowCount d) → Fin 2 → ℤ)
    (hpoint : ∀ i k, |(point i k : ℝ)| ≤ R) :
    ∃ H : MvPolynomial (Fin 2) ℤ,
      H ≠ 0 ∧ H.totalDegree ≤ d ∧
      (∀ i, MvPolynomial.eval (point i) H = 0) ∧
      (corridorPolynomialHeight H : ℝ) ≤
        ((corridorInterpolationRowCount d).factorial : ℝ) *
          R ^ (d * corridorInterpolationRowCount d) ∧
      ∀ (root : Fin 2 → ℤ) (q : Fin (corridorInterpolationRowCount d) → ℕ),
        (∀ i, (q i).Prime) → Function.Injective q →
        (∀ i k, (q i : ℤ) ∣ root k + point i k) →
        ((∏ i, q i : ℕ) : ℤ) ∣ MvPolynomial.eval (fun k => -root k) H := by
  obtain ⟨H, hnonzero, hdegree, hvanish, hheight⟩ :=
    corridor_integer_interpolation d hd R hR point hpoint
  refine ⟨H, hnonzero, hdegree, hvanish, hheight, ?_⟩
  intro root q hq hinj hdiv
  exact corridorPolynomial_prime_product_dvd_eval_neg_root H root point q hq hinj hvanish hdiv
end
end E1212CrossK
end AlgebraicCorridorInterpolation

section AlgebraicCorridorNegation
namespace E1212CrossK
noncomputable section
open scoped BigOperators
def corridorNegateVariables : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => -MvPolynomial.X i)
@[simp] theorem corridorNegateVariables_C (a : ℤ) :
    corridorNegateVariables (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [corridorNegateVariables]
@[simp] theorem corridorNegateVariables_X (i : Fin 2) :
    corridorNegateVariables (MvPolynomial.X i) = -MvPolynomial.X i := by
  simp [corridorNegateVariables]
theorem corridorNegateVariables_eval (H : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ) :
    MvPolynomial.eval x (corridorNegateVariables H) =
      MvPolynomial.eval (fun i => -x i) H := by
  refine MvPolynomial.induction_on
    (motive := fun P => MvPolynomial.eval x (corridorNegateVariables P) =
      MvPolynomial.eval (fun i => -x i) P) H ?_ ?_ ?_
  · intro a
    simp
  · intro P Q hP hQ
    simpa only [map_add] using congrArg₂ (fun a b : ℤ => a + b) hP hQ
  · intro P i hP
    simp only [map_mul, corridorNegateVariables_X, map_neg, MvPolynomial.eval_X, hP]
theorem corridorNegateVariables_monomial (e : Fin 2 →₀ ℕ) (a : ℤ) :
    corridorNegateVariables (MvPolynomial.monomial e a) =
      MvPolynomial.monomial e ((-1 : ℤ) ^ e.sum (fun _ n => n) * a) := by
  classical
  rw [corridorNegateVariables, MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
  have hpow (i : Fin 2) :
      (-MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) ^ e i =
        MvPolynomial.C ((-1 : ℤ) ^ e i) * MvPolynomial.X i ^ e i := by
    rw [neg_pow]
    simp only [map_pow, map_neg, map_one]
  simp_rw [hpow]
  rw [Finset.prod_mul_distrib]
  have hC : (∏ i ∈ e.support, MvPolynomial.C ((-1 : ℤ) ^ e i)) =
      (MvPolynomial.C ((-1 : ℤ) ^ e.sum (fun _ n => n)) : MvPolynomial (Fin 2) ℤ) := by
    rw [← map_prod, Finset.prod_pow_eq_pow_sum]
    rfl
  have hX : (∏ i ∈ e.support, (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) ^ e i) =
      MvPolynomial.monomial e 1 := by
    simpa only [Finsupp.prod] using (MvPolynomial.monic_monomial_eq (R := ℤ) e).symm
  rw [hC, hX, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial]
  simp only [mul_one, one_mul, mul_comm]
theorem corridorNegateVariables_coeff (H : MvPolynomial (Fin 2) ℤ) (e : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff e (corridorNegateVariables H) =
      (-1 : ℤ) ^ e.sum (fun _ n => n) * MvPolynomial.coeff e H := by
  classical
  refine MvPolynomial.induction_on'
    (P := fun P => MvPolynomial.coeff e (corridorNegateVariables P) =
      (-1 : ℤ) ^ e.sum (fun _ n => n) * MvPolynomial.coeff e P) H ?_ ?_
  · intro u a
    rw [corridorNegateVariables_monomial]
    by_cases hue : u = e
    · subst u
      simp
    · simp [MvPolynomial.coeff_monomial, hue]
  · intro P Q hP hQ
    simp only [map_add, MvPolynomial.coeff_add, hP, hQ, mul_add]
theorem corridorNegateVariables_support (H : MvPolynomial (Fin 2) ℤ) :
    (corridorNegateVariables H).support = H.support := by
  ext e
  have hsign : (-1 : ℤ) ^ e.sum (fun _ n => n) ≠ 0 := pow_ne_zero _ (by decide)
  simp only [MvPolynomial.mem_support_iff, corridorNegateVariables_coeff, mul_ne_zero_iff]
  exact ⟨And.right, fun h => ⟨hsign, h⟩⟩
theorem corridorNegateVariables_ne_zero {H : MvPolynomial (Fin 2) ℤ} (hH : H ≠ 0) :
    corridorNegateVariables H ≠ 0 := by
  intro hz
  apply hH
  apply MvPolynomial.ext
  intro e
  have hsign : (-1 : ℤ) ^ e.sum (fun _ n => n) ≠ 0 := pow_ne_zero _ (by decide)
  have hcoeff := corridorNegateVariables_coeff H e
  rw [hz, MvPolynomial.coeff_zero] at hcoeff
  exact (mul_eq_zero.mp hcoeff.symm).resolve_left hsign
theorem corridorNegateVariables_totalDegree (H : MvPolynomial (Fin 2) ℤ) :
    (corridorNegateVariables H).totalDegree = H.totalDegree := by
  simp only [MvPolynomial.totalDegree, corridorNegateVariables_support]
theorem corridorNegateVariables_height (H : MvPolynomial (Fin 2) ℤ) :
    corridorPolynomialHeight (corridorNegateVariables H) = corridorPolynomialHeight H := by
  simp [corridorPolynomialHeight, corridorNegateVariables_support,
    corridorNegateVariables_coeff, Int.natAbs_mul, Int.natAbs_pow]
end
end E1212CrossK
end AlgebraicCorridorNegation

section AlgebraicCorridorValueBound
namespace E1212CrossK
noncomputable section
open scoped BigOperators
theorem corridor_coeff_natAbs_le_height (H : MvPolynomial (Fin 2) ℤ) (e : Fin 2 →₀ ℕ) :
    (MvPolynomial.coeff e H).natAbs ≤ corridorPolynomialHeight H := by
  by_cases hz : MvPolynomial.coeff e H = 0
  · simp only [hz, Int.natAbs_zero]
    exact Nat.zero_le _
  · exact Finset.le_sup (f := fun e => (MvPolynomial.coeff e H).natAbs)
      (MvPolynomial.mem_support_iff.mpr hz)
theorem corridor_coeff_abs_le_height (H : MvPolynomial (Fin 2) ℤ) (e : Fin 2 →₀ ℕ) :
    |((MvPolynomial.coeff e H : ℤ) : ℝ)| ≤ (corridorPolynomialHeight H : ℝ) := by
  have hc : ((MvPolynomial.coeff e H).natAbs : ℝ) ≤ (corridorPolynomialHeight H : ℝ) := by
    exact_mod_cast corridor_coeff_natAbs_le_height H e
  simpa only [Nat.cast_natAbs, Int.cast_abs] using hc
theorem corridor_polynomial_eval_abs_le (H : MvPolynomial (Fin 2) ℤ)
    {d : ℕ} {X : ℝ} (hdegree : H.totalDegree ≤ d) (hX : 1 ≤ X)
    (x : Fin 2 → ℤ) (hx : ∀ k, |(x k : ℝ)| ≤ X) :
    |(MvPolynomial.eval x H : ℝ)| ≤
      ((d + 2).choose 2 : ℝ) * (corridorPolynomialHeight H : ℝ) * X ^ d := by
  classical
  have hsupport : H.support ⊆ corridorMonomialExponents d := by
    intro e he
    exact mem_corridorMonomialExponents.mpr ((MvPolynomial.le_totalDegree he).trans hdegree)
  have hsum : MvPolynomial.eval x H =
      ∑ e ∈ H.support, MvPolynomial.coeff e H *
        MvPolynomial.eval x (MvPolynomial.monomial e 1) := by
    rw [MvPolynomial.eval_eq]
    apply Finset.sum_congr rfl
    intro e _
    simp only [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  have hsumR : (MvPolynomial.eval x H : ℝ) =
      ∑ e ∈ H.support, ((MvPolynomial.coeff e H : ℤ) : ℝ) *
        (MvPolynomial.eval x (MvPolynomial.monomial e 1) : ℝ) := by
    exact_mod_cast hsum
  let B : ℝ := (corridorPolynomialHeight H : ℝ) * X ^ d
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hX) _)
  calc
    |(MvPolynomial.eval x H : ℝ)| =
        |∑ e ∈ H.support, ((MvPolynomial.coeff e H : ℤ) : ℝ) *
          (MvPolynomial.eval x (MvPolynomial.monomial e 1) : ℝ)| := congrArg abs hsumR
    _ ≤ ∑ e ∈ H.support, |((MvPolynomial.coeff e H : ℤ) : ℝ) *
          (MvPolynomial.eval x (MvPolynomial.monomial e 1) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ H.support, B := by
      apply Finset.sum_le_sum
      intro e he
      rw [abs_mul]
      exact mul_le_mul (corridor_coeff_abs_le_height H e)
        (corridor_eval_monomial_abs_le x e hX hx ((MvPolynomial.le_totalDegree he).trans hdegree))
        (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (H.support.card : ℝ) * B := by simp
    _ ≤ ((corridorMonomialExponents d).card : ℝ) * B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsupport) hB
    _ = ((d + 2).choose 2 : ℝ) * (corridorPolynomialHeight H : ℝ) * X ^ d := by
      rw [corridorMonomialExponents_card]
      exact (mul_assoc _ _ _).symm
theorem corridor_algebraic_zero_of_large_prime_product
    (d : ℕ) (hd : 1 ≤ d) (R X : ℝ) (hR : 1 ≤ R) (hX : 1 ≤ X)
    (root : Fin 2 → ℤ) (point : Fin (corridorInterpolationRowCount d) → Fin 2 → ℤ)
    (q : Fin (corridorInterpolationRowCount d) → ℕ)
    (hpoint : ∀ i k, |(point i k : ℝ)| ≤ R)
    (hroot : ∀ k, |(root k : ℝ)| ≤ X)
    (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hdiv : ∀ i k, (q i : ℤ) ∣ root k + point i k)
    (hsize : ((d + 2).choose 2 : ℝ) *
        (((corridorInterpolationRowCount d).factorial : ℝ) *
          R ^ (d * corridorInterpolationRowCount d)) * X ^ d < ((∏ i, q i : ℕ) : ℝ)) :
    ∃ F : MvPolynomial (Fin 2) ℤ,
      F ≠ 0 ∧ F.totalDegree ≤ d ∧ MvPolynomial.eval root F = 0 ∧
      (corridorPolynomialHeight F : ℝ) ≤
        ((corridorInterpolationRowCount d).factorial : ℝ) *
          R ^ (d * corridorInterpolationRowCount d) := by
  obtain ⟨H, hH, hdegree, _hvanish, hheight, hdivisibility⟩ :=
    corridor_integer_interpolation_and_divisibility d hd R hR point hpoint
  have hvalue := corridor_polynomial_eval_abs_le H hdegree hX (fun k => -root k)
    (fun k => by simpa only [Int.cast_neg, abs_neg] using hroot k)
  have hupper := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hheight (Nat.cast_nonneg ((d + 2).choose 2)))
    (pow_nonneg (zero_le_one.trans hX) d)
  have hsmall := (hvalue.trans hupper).trans_lt hsize
  have hnat : (MvPolynomial.eval (fun k => -root k) H).natAbs < ∏ i, q i := by
    have hcast : ((MvPolynomial.eval (fun k => -root k) H).natAbs : ℝ) < ((∏ i, q i : ℕ) : ℝ) := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hsmall
    exact_mod_cast hcast
  have hzero : MvPolynomial.eval (fun k => -root k) H = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hdivisibility root q hq hinj hdiv)
    simpa only [Int.natAbs_natCast] using hnat
  refine ⟨corridorNegateVariables H, corridorNegateVariables_ne_zero hH, ?_, ?_, ?_⟩
  · simpa only [corridorNegateVariables_totalDegree] using hdegree
  · simpa only [corridorNegateVariables_eval] using hzero
  · simpa only [corridorNegateVariables_height] using hheight
end
end E1212CrossK
end AlgebraicCorridorValueBound

section AlgebraicCorridorScaleProduction
namespace E1212CrossK.CorridorScale
noncomputable section
open Filter
open scoped BigOperators
theorem eventually_coefficientBound_le_height :
    ∀ᶠ N : ℝ in atTop, coefficientBound N ≤ (height N : ℝ) := by
  filter_upwards [eventually_large_domain,
    L_tendsto.eventually_gt_atTop (2000000000000000 : ℝ)] with N hdom hlarge
  have hsmall : 2000000000000000 * L N ^ 5 < L N ^ 6 := by
    calc
      _ < L N * L N ^ 5 :=
        mul_lt_mul_of_pos_right hlarge (pow_pos (zero_lt_one.trans_le hdom.2.2) 5)
      _ = _ := by ring
  have hlog := (log_coefficientBound_le hdom.2.1 hdom.2.2).trans_lt hsmall
  have hc := (Real.log_lt_iff_lt_exp (coefficientBound_pos hdom.2.1)).mp hlog
  exact hc.le.trans (Nat.le_ceil _)
theorem eventually_valueBound_lt_z_pow_rows :
    ∀ᶠ N : ℝ in atTop, valueBound N < z N ^ rows N := by
  filter_upwards [eventually_large_domain,
    eventually_C_mul_L_pow_lt_ell 3000000000000000 5] with N hdom hsmall
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hu : 0 < u N := by unfold u; linarith [hdom.2.2]
  have hd : (1 : ℝ) ≤ degree N := by exact_mod_cast (degree_bounds hdom.2.2).1
  have hell : 0 < ell N := zero_lt_one.trans_le hdom.2.1
  have hlog : Real.log (valueBound N) < ((rows N : ℝ) / u N) * ell N := by
    calc
      _ ≤ (degree N : ℝ) * ell N + 3000000000000000 * L N ^ 5 :=
        log_valueBound_le hN hdom.2.1 hdom.2.2
      _ < (degree N : ℝ) * ell N + ell N := by linarith only [hsmall]
      _ ≤ (2 * (degree N : ℝ)) * ell N := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (rows_div_u_ge_twice_degree hu) hell.le
  have hpowlog : Real.log (z N ^ rows N) = ((rows N : ℝ) / u N) * ell N := by
    rw [Real.log_pow, log_z hN hu]
    ring
  rw [← hpowlog] at hlog
  exact (Real.log_lt_log_iff (valueBound_pos hN hdom.2.1) (pow_pos (z_pos hN hu) _)).mp hlog
theorem z_pow_rows_lt_product {N : ℝ} (hN : 0 < N) (hu : 0 < u N)
    (hr : 0 < rows N) (q : Fin (rows N) → ℕ)
    (hlarge : ∀ i, z N < (q i : ℝ)) :
    z N ^ rows N < ((∏ i, q i : ℕ) : ℝ) := by
  letI : Nonempty (Fin (rows N)) := ⟨⟨0, hr⟩⟩
  have hp := Finset.prod_lt_prod_of_nonempty (s := Finset.univ)
    (f := fun _ : Fin (rows N) => z N) (g := fun i => (q i : ℝ))
    (fun _ _ => z_pos hN hu) (fun i _ => hlarge i) Finset.univ_nonempty
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_prod] using hp
theorem log_product_lower {N : ℝ} (hN : 0 < N) (hu : 0 < u N)
    (hr : 0 < rows N) (q : Fin (rows N) → ℕ)
    (hlarge : ∀ i, z N < (q i : ℝ)) :
    ((rows N : ℝ) / u N) * ell N < Real.log ((∏ i, q i : ℕ) : ℝ) := by
  have h := Real.log_lt_log (pow_pos (z_pos hN hu) _)
    (z_pow_rows_lt_product hN hu hr q hlarge)
  rw [Real.log_pow, log_z hN hu] at h
  convert h using 1 <;> ring
theorem eventually_algebraic_point :
    ∀ᶠ N : ℝ in atTop,
      ∀ (root : Fin 2 → ℤ) (point : Fin (rows N) → Fin 2 → ℤ) (q : Fin (rows N) → ℕ),
        (∀ i k, |(point i k : ℝ)| ≤ (radius N : ℝ)) →
        (∀ k, |(root k : ℝ)| ≤ 4 * N) →
        (∀ i, (q i).Prime) → Function.Injective q →
        (∀ i, z N < (q i : ℝ)) →
        (∀ i k, (q i : ℤ) ∣ root k + point i k) →
        ∃ F : MvPolynomial (Fin 2) ℤ,
          F ≠ 0 ∧ F.totalDegree ≤ degree N ∧ MvPolynomial.eval root F = 0 ∧
          corridorPolynomialHeight F ≤ height N := by
  filter_upwards [eventually_large_domain, eventually_coefficientBound_le_height,
    eventually_valueBound_lt_z_pow_rows] with N hdom hheight hvalue
  intro root point q hpoint hroot hq hinj hlarge hdiv
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hu : 0 < u N := by unfold u; linarith [hdom.2.2]
  have hr : 0 < rows N := (rows_bounds hdom.2.2).1
  have hproduct := hvalue.trans (z_pow_rows_lt_product hN hu hr q hlarge)
  have hR : (1 : ℝ) ≤ radius N := by exact_mod_cast (radius_bounds hdom.2.1).1
  have hX : (1 : ℝ) ≤ 4 * N := by linarith [hdom.1]
  have hsize : ((degree N + 2).choose 2 : ℝ) *
      (((corridorInterpolationRowCount (degree N)).factorial : ℝ) *
        (radius N : ℝ) ^ (degree N * corridorInterpolationRowCount (degree N))) *
      (4 * N) ^ degree N < ((∏ i, q i : ℕ) : ℝ) := by
    simpa only [valueBound, coefficientBound, rows, ← corridorInterpolationRowCount_succ,
      Nat.cast_add, Nat.cast_one] using hproduct
  obtain ⟨F, hF, hdegree, hzero, hbound⟩ :=
    corridor_algebraic_zero_of_large_prime_product (degree N) (degree_bounds hdom.2.2).1
      (radius N : ℝ) (4 * N) hR hX root point q hpoint hroot hq hinj hdiv hsize
  refine ⟨F, hF, hdegree, hzero, ?_⟩
  have hh : (corridorPolynomialHeight F : ℝ) ≤ (height N : ℝ) := hbound.trans hheight
  exact_mod_cast hh
end
end E1212CrossK.CorridorScale
end AlgebraicCorridorScaleProduction

section AlgebraicCorridorOffsets
namespace E1212CrossK
noncomputable section
def corridorCoordNat (p : LatticePoint) : Fin 2 → Nat :=
  Fin.cases p.x (fun _ => p.y)
def corridorOffset (base point : LatticePoint) : Fin 2 → Int :=
  fun k => (corridorCoordNat point k : Int) - corridorCoordNat base k
def corridorRoot (base : LatticePoint) : Fin 2 → Int :=
  fun k => (corridorCoordNat base k : Int)
@[simp] theorem corridorCoordNat_zero (p : LatticePoint) : corridorCoordNat p 0 = p.x := rfl
@[simp] theorem corridorCoordNat_one (p : LatticePoint) : corridorCoordNat p 1 = p.y := rfl
theorem corridorOffset_add_root (base point : LatticePoint) (k : Fin 2) :
    corridorRoot base k + corridorOffset base point k =
      (corridorCoordNat point k : Int) := by
  unfold corridorRoot corridorOffset
  ring
theorem corridorOffset_natAbs_le_of_dist_le {a b B : Nat}
    (hdist : Nat.dist a b ≤ B) :
    Int.natAbs ((a : Int) - (b : Int)) ≤ B := by
  rcases le_total b a with hba | hab
  · rw [Int.natAbs_natCast_sub_natCast_of_ge hba]
    rw [Nat.dist_eq_sub_of_le_right hba] at hdist
    exact hdist
  · have hrewrite : (a : Int) - (b : Int) = -((b : Int) - (a : Int)) := by ring
    rw [hrewrite, Int.natAbs_neg, Int.natAbs_natCast_sub_natCast_of_ge hab]
    rw [Nat.dist_eq_sub_of_le hab] at hdist
    exact hdist
theorem corridorOffset_abs_le_of_dist_le
    {base point : LatticePoint} {B : Nat}
    (hx : Nat.dist point.x base.x ≤ B)
    (hy : Nat.dist point.y base.y ≤ B) :
    ∀ k, |((corridorOffset base point k : Int) : ℝ)| ≤ B := by
  intro k
  fin_cases k
  · have h := corridorOffset_natAbs_le_of_dist_le hx
    have h' : ((point.x : Int) - (base.x : Int)).natAbs ≤ B := by
      exact h
    change |(((point.x : Int) - (base.x : Int) : Int) : ℝ)| ≤ B
    simpa only [Nat.cast_natAbs, Int.cast_abs] using (show
      ((((point.x : Int) - (base.x : Int)).natAbs : ℝ) ≤ B) by exact_mod_cast h')
  · have h := corridorOffset_natAbs_le_of_dist_le hy
    have h' : ((point.y : Int) - (base.y : Int)).natAbs ≤ B := by
      exact h
    change |(((point.y : Int) - (base.y : Int) : Int) : ℝ)| ≤ B
    simpa only [Nat.cast_natAbs, Int.cast_abs] using (show
      ((((point.y : Int) - (base.y : Int)).natAbs : ℝ) ≤ B) by exact_mod_cast h')
theorem corridorRoot_abs_le {base : LatticePoint} {X : Nat}
    (hx : base.x ≤ X) (hy : base.y ≤ X) :
    ∀ k, |(corridorRoot base k : ℝ)| ≤ X := by
  intro k
  fin_cases k <;> simp [corridorRoot, corridorCoordNat]
  · exact_mod_cast hx
  · exact_mod_cast hy
theorem corridorOffset_prime_divisibility
    {base point : LatticePoint} {q : Nat}
    (hqx : q ∣ point.x) (hqy : q ∣ point.y) :
    ∀ k, (q : Int) ∣ corridorRoot base k + corridorOffset base point k := by
  intro k
  rw [corridorOffset_add_root]
  fin_cases k
  · exact_mod_cast hqx
  · exact_mod_cast hqy
theorem corridor_localized_rows_algebraic_point
    {N : Real} {base : LatticePoint}
    (hN : 0 < N)
    (hscale :
      ∀ (root : Fin 2 → Int)
        (point : Fin (CorridorScale.rows N) → Fin 2 → Int)
        (q : Fin (CorridorScale.rows N) → Nat),
        (∀ i k, |(point i k : Real)| ≤ CorridorScale.radius N) →
        (∀ k, |(root k : Real)| ≤ 4 * N) →
        (∀ i, (q i).Prime) → Function.Injective q →
        (∀ i, CorridorScale.z N < (q i : Real)) →
        (∀ i k, (q i : Int) ∣ root k + point i k) →
        ∃ F : MvPolynomial (Fin 2) Int,
          F ≠ 0 ∧ F.totalDegree ≤ CorridorScale.degree N ∧
          MvPolynomial.eval root F = 0 ∧
          corridorPolynomialHeight F ≤ CorridorScale.height N)
    (pointNat : Fin (CorridorScale.rows N) → LatticePoint)
    (hspan : ∀ i, Nat.dist (pointNat i).x base.x ≤ CorridorScale.radius N ∧
      Nat.dist (pointNat i).y base.y ≤ CorridorScale.radius N)
    (hq : Fin (CorridorScale.rows N) → Nat)
    (hqprime : ∀ i, (hq i).Prime) (hqinj : Function.Injective hq)
    (hqlarge : ∀ i, CorridorScale.z N < (hq i : Real))
    (hqdiv : ∀ i, (hq i) ∣ (pointNat i).x ∧ (hq i) ∣ (pointNat i).y)
    (hbase : base.x ≤ Nat.floor (4 * N) ∧ base.y ≤ Nat.floor (4 * N)) :
    ∃ F : MvPolynomial (Fin 2) Int,
      F ≠ 0 ∧ F.totalDegree ≤ CorridorScale.degree N ∧
      MvPolynomial.eval (corridorRoot base) F = 0 ∧
      corridorPolynomialHeight F ≤ CorridorScale.height N := by
  let pointInt : Fin (CorridorScale.rows N) → Fin 2 → Int :=
    fun i k => corridorOffset base (pointNat i) k
  have hpointInt : ∀ i k, |(pointInt i k : Real)| ≤ CorridorScale.radius N := by
    intro i k
    exact corridorOffset_abs_le_of_dist_le (hspan i).1 (hspan i).2 k
  have hrootInt : ∀ k, |(corridorRoot base k : Real)| ≤ 4 * N := by
    intro k
    have hx : base.x ≤ Nat.floor (4 * N) := hbase.1
    have hy : base.y ≤ Nat.floor (4 * N) := hbase.2
    have hfloor : (Nat.floor (4 * N) : Real) ≤ 4 * N := Nat.floor_le (by positivity)
    exact (corridorRoot_abs_le (X := Nat.floor (4 * N)) hx hy k).trans hfloor
  have hdivInt : ∀ i k, (hq i : Int) ∣ corridorRoot base k + pointInt i k := by
    intro i k
    exact corridorOffset_prime_divisibility (hqdiv i).1 (hqdiv i).2 k
  obtain ⟨F, hF, hd, hz, hh⟩ := hscale (corridorRoot base) pointInt hq
    hpointInt hrootInt hqprime hqinj hqlarge hdivInt
  exact ⟨F, hF, hd, hz, hh⟩
end
end E1212CrossK
end AlgebraicCorridorOffsets

section AlgebraicCorridorScaleThreshold
namespace E1212CrossK.CorridorScale
noncomputable section
open Filter
def AlgebraicPointAtScale (N : Real) : Prop :=
  ∀ (root : Fin 2 → Int) (point : Fin (rows N) → Fin 2 → Int)
    (q : Fin (rows N) → Nat),
    (∀ i k, |(point i k : Real)| ≤ radius N) →
    (∀ k, |(root k : Real)| ≤ 4 * N) →
    (∀ i, (q i).Prime) → Function.Injective q →
    (∀ i, z N < (q i : Real)) →
    (∀ i k, (q i : Int) ∣ root k + point i k) →
    ∃ F : MvPolynomial (Fin 2) Int,
      F ≠ 0 ∧ F.totalDegree ≤ degree N ∧ MvPolynomial.eval root F = 0 ∧
      corridorPolynomialHeight F ≤ height N
theorem eventually_AlgebraicPointAtScale :
    ∀ᶠ N : Real in atTop, AlgebraicPointAtScale N := by
  simpa only [AlgebraicPointAtScale] using eventually_algebraic_point
theorem exists_AlgebraicPointAtScale_threshold :
    ∃ N₀ : Real, ∀ N ≥ N₀, AlgebraicPointAtScale N :=
  eventually_atTop.mp eventually_AlgebraicPointAtScale
theorem localized_rows_algebraic_point_at_large_scale
    {N N₀ : Real} (hNpos : 0 < N) (hN : N₀ ≤ N)
    (hscale : ∀ N ≥ N₀, AlgebraicPointAtScale N)
    {base : LatticePoint}
    (pointNat : Fin (rows N) → LatticePoint)
    (hspan : ∀ i, Nat.dist (pointNat i).x base.x ≤ radius N ∧
      Nat.dist (pointNat i).y base.y ≤ radius N)
    (q : Fin (rows N) → Nat)
    (hqprime : ∀ i, (q i).Prime) (hqinj : Function.Injective q)
    (hqlarge : ∀ i, z N < (q i : Real))
    (hqdiv : ∀ i, (q i) ∣ (pointNat i).x ∧ (q i) ∣ (pointNat i).y)
    (hbase : base.x ≤ Nat.floor (4 * N) ∧ base.y ≤ Nat.floor (4 * N)) :
    ∃ F : MvPolynomial (Fin 2) Int,
      F ≠ 0 ∧ F.totalDegree ≤ degree N ∧
      MvPolynomial.eval (corridorRoot base) F = 0 ∧
      corridorPolynomialHeight F ≤ height N := by
  apply corridor_localized_rows_algebraic_point hNpos (hscale N hN)
    pointNat hspan q hqprime hqinj hqlarge hqdiv hbase
end
end E1212CrossK.CorridorScale
end AlgebraicCorridorScaleThreshold

section AlgebraicCorridorCrossingAlgebraic
namespace E1212CrossK.CorridorScale
noncomputable section
theorem bad_crossing_algebraic_point_at_scale
    {N : ℝ} (hN : 0 < N) (hscale : AlgebraicPointAtScale N)
    {lower : ℕ}
    (row : Fin (rows N) → ℕ) (hrow : Function.Injective row)
    (hrough : ∀ i, CorridorRough (z N) (row i))
    (hrowBand : ∀ i, lower ≤ row i ∧ row i < lower + band N)
    (hBandBelowZ : (band N : ℝ) < z N)
    (hrowComposite : ∀ i, Composite (row i))
    (hsupports : ∀ x : ℕ, Nat.floor (N / 2) ≤ x → ∃ west east : ℕ,
      west < x ∧ x < east ∧ west < east ∧
      x ≤ west + supportGap N ∧ east ≤ x + supportGap N ∧
      (∀ y, CorridorBandPoint lower (band N) {x := west, y := y} →
        SafePoint {x := west, y := y}) ∧
      (∀ y, CorridorBandPoint lower (band N) {x := east, y := y} →
        SafePoint {x := east, y := y}))
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    (hBandTwo : 2 ≤ band N)
    (hstartBelow : start.y ≤ lower)
    (hfinishAbove : lower + band N - 1 ≤ finish.y)
    (hcoordinate : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y)
    (hboxLower : ∀ p, p ∈ walk.support → Nat.floor (N / 2) ≤ p.x)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p)
    (hbox : ∀ p, p ∈ walk.support →
      p.x ≤ Nat.floor (4 * N) ∧ p.y ≤ Nat.floor (4 * N)) :
    ∃ base : LatticePoint, base ∈ walk.support ∧
      ∃ F : MvPolynomial (Fin 2) ℤ,
        F ≠ 0 ∧ F.totalDegree ≤ degree N ∧
        MvPolynomial.eval (corridorRoot base) F = 0 ∧
        corridorPolynomialHeight F ≤ height N := by
  obtain ⟨base, point, q, hbaseMem, hspan, hpointRow,
      hqPrime, hqLarge, hqDiv, hqInj⟩ :=
    corridor_bad_crossing_localized_rows row hrow hrough hrowBand
      hBandBelowZ hrowComposite hsupports walk hBandTwo hstartBelow
      hfinishAbove hcoordinate hboxLower hbad
  have hspanRadius : ∀ i,
      Nat.dist (point i).x base.x ≤ radius N ∧
      Nat.dist (point i).y base.y ≤ radius N := by
    intro i
    have hi := hspan i
    constructor <;> unfold radius <;> omega
  obtain ⟨F, hF, hd, hz, hh⟩ :=
    corridor_localized_rows_algebraic_point hN hscale point hspanRadius q
      hqPrime hqInj hqLarge hqDiv (hbox base hbaseMem)
  exact ⟨base, hbaseMem, F, hF, hd, hz, hh⟩
end
end E1212CrossK.CorridorScale
end AlgebraicCorridorCrossingAlgebraic

section AlgebraicCorridorGeometricScale
namespace E1212CrossK.CorridorScale
noncomputable section
open Filter
theorem eventually_band_lt_z :
    ∀ᶠ N : ℝ in atTop, (band N : ℝ) < z N := by
  filter_upwards [eventually_large_domain,
    eventually_C_mul_L_pow_lt_ell 3000 2,
    ell_tendsto.eventually_gt_atTop (10002 : ℝ)] with N hdom hscale hellLarge
  have hNPos : 0 < N := zero_lt_one.trans hdom.1
  have hellPos : 0 < ell N := zero_lt_one.trans_le hdom.2.1
  have hLPos : 0 < L N := zero_lt_one.trans_le hdom.2.2
  have hu : 0 < u N := by unfold u; positivity
  have hband : (band N : ℝ) ≤ 10000 * ell N ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10000 * ell N ^ 2)).le
  have hbandCube : (band N : ℝ) < ell N ^ 3 := by
    nlinarith [sq_nonneg (ell N - 1)]
  have hexponent : 3 * L N < ell N / u N := by
    unfold u
    apply (lt_div_iff₀ (by positivity : 0 < 1000 * L N)).mpr
    nlinarith
  have hzExp : z N = Real.exp (ell N / u N) := by
    rw [← log_z hNPos hu, Real.exp_log (z_pos hNPos hu)]
  have hellCube : ell N ^ 3 = Real.exp (3 * L N) := by
    calc
      ell N ^ 3 = Real.exp (L N) ^ 3 := by
        rw [exp_L hellPos]
      _ = Real.exp ((3 : ℝ) * L N) :=
        (Real.exp_nat_mul (L N) 3).symm
  rw [hellCube] at hbandCube
  rw [hzExp]
  exact hbandCube.trans (Real.exp_lt_exp.mpr hexponent)
theorem eventually_two_z_lt_floor_half :
    ∀ᶠ N : ℝ in atTop, 2 * z N < (Nat.floor (N / 2) : ℝ) := by
  filter_upwards [eventually_large_domain,
    eventually_ge_atTop (64 : ℝ)] with N hdom hN64
  have hN : 1 ≤ N := hdom.1.le
  have hu : 0 < u N := by unfold u; nlinarith [hdom.2.2]
  have hexponent : 1 / u N ≤ (1 / 2 : ℝ) := by
    unfold u
    rw [div_le_iff₀ (mul_pos (by norm_num)
      (zero_lt_one.trans_le hdom.2.2))]
    nlinarith [hdom.2.2]
  have hzsqrt : z N ≤ Real.sqrt N := by
    unfold z
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN hexponent
  have hsqrt : Real.sqrt N ≤ N / 8 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg (N - 64)]
  have hmargin : 2 * z N + 1 ≤ N / 2 := by
    nlinarith
  have hfloor := Nat.lt_floor_add_one (N / 2)
  exact lt_of_lt_of_le (by linarith : 2 * z N < N / 2 - 1)
    (by linarith : N / 2 - 1 ≤ (Nat.floor (N / 2) : ℝ))
theorem eventually_band_two :
    ∀ᶠ N : ℝ in atTop, 2 ≤ band N := by
  filter_upwards [eventually_large_domain] with N hdom
  have hceil : 10000 * ell N ^ 2 ≤ (band N : ℝ) := Nat.le_ceil _
  have hellPos : 0 < ell N := zero_lt_one.trans_le hdom.2.1
  have hreal : (2 : ℝ) ≤ band N := by nlinarith [sq_pos_of_pos hellPos]
  exact_mod_cast hreal
end
end E1212CrossK.CorridorScale
end AlgebraicCorridorGeometricScale

section AlgebraicCorridorBadCrossingScale
namespace E1212CrossK.CorridorScale
noncomputable section
open Filter
theorem eventually_bad_vertical_crossing_algebraic_point :
    ∀ᶠ N : ℝ in atTop, ∀ {lower T : ℕ}
      {start finish : LatticePoint}
      (walk : starLatticeGraph.Walk start finish),
      Nat.floor (N / 2) ≤ lower → lower + T - 1 ≤ Nat.floor (4 * N) →
      N ^ (9 / 10 : ℝ) ≤ (T : ℝ) →
      start.y ≤ lower → lower + T - 1 ≤ finish.y →
      (∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y) →
      (∀ p, p ∈ walk.support → Nat.floor (N / 2) ≤ p.x) →
      (∀ p, p ∈ walk.support → CorridorBad p) →
      (∀ p, p ∈ walk.support →
        p.x ≤ Nat.floor (4 * N) ∧ p.y ≤ Nat.floor (4 * N)) →
      ∃ base : LatticePoint, base ∈ walk.support ∧
        ∃ F : MvPolynomial (Fin 2) ℤ,
          F ≠ 0 ∧ F.totalDegree ≤ degree N ∧
          MvPolynomial.eval (corridorRoot base) F = 0 ∧
          corridorPolynomialHeight F ≤ height N := by
  filter_upwards [eventually_large_domain,
    eventually_two_z_lt_floor_half,
    eventually_band_lt_z,
    eventually_band_two,
    eventually_band_rows,
    eventually_band_safe_supports,
    eventually_AlgebraicPointAtScale,
    z_tendsto.eventually_ge_atTop (2 : ℝ)] with
      N hdom htwoZ hbandZ hbandTwo hrows hsupports hscale hzTwo
  intro lower T start finish walk hlower hupper hT hstart hfinish
    hcoordinate hwalkXLower hbad hbox
  have hNPos : 0 < N := zero_lt_one.trans hdom.1
  have hlowerPos : 0 < lower := by
    have hfloorPos : (0 : ℝ) < (Nat.floor (N / 2) : ℝ) :=
      (show 0 < 2 * z N by nlinarith).trans htwoZ
    exact lt_of_lt_of_le (by exact_mod_cast hfloorPos) hlower
  obtain ⟨blockLower, row, hrow, hblockRange, hrowBand,
      hrowComposite, hrough⟩ := hrows lower T hlower hT
  have hblockTwo : 1 < blockLower := by
    have hzPos : 0 < z N := by linarith
    have hlowCast : (Nat.floor (N / 2) : ℝ) ≤ lower := by exact_mod_cast hlower
    have hlowReal : (2 : ℝ) < lower := by linarith
    have hlowNat : 2 < lower := by exact_mod_cast hlowReal
    omega
  have hblockUpper : blockLower + band N - 1 ≤ Nat.floor (4 * N) := by
    omega
  have hsupportAll : ∀ x : ℕ, Nat.floor (N / 2) ≤ x →
      ∃ west east : ℕ,
        west < x ∧ x < east ∧ west < east ∧
        x ≤ west + supportGap N ∧ east ≤ x + supportGap N ∧
        (∀ y, CorridorBandPoint blockLower (band N) {x := west, y := y} →
          SafePoint {x := west, y := y}) ∧
        (∀ y, CorridorBandPoint blockLower (band N) {x := east, y := y} →
          SafePoint {x := east, y := y}) := by
    intro x hx
    obtain ⟨west, east, h1, h2, h3, h4, h5, hw, he⟩ :=
      hsupports blockLower x hblockTwo hblockUpper hx
    exact ⟨west, east, h1, h2, h3, h4, h5, fun y hy => hw y hy.1 hy.2,
      fun y hy => he y hy.1 hy.2⟩
  have hstartBlock : start.y ≤ blockLower :=
    hstart.trans hblockRange.1
  have hfinishBlock : blockLower + band N - 1 ≤ finish.y := by
    omega
  exact bad_crossing_algebraic_point_at_scale hNPos hscale row hrow hrough
    hrowBand hbandZ hrowComposite hsupportAll walk hbandTwo hstartBlock
    hfinishBlock hcoordinate hwalkXLower hbad hbox
end
end E1212CrossK.CorridorScale
end AlgebraicCorridorBadCrossingScale

section AlgebraicCorridorTarget
namespace E1212CrossK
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
end E1212CrossK
end AlgebraicCorridorTarget

section DirectionDefs
namespace E1212CrossK.CorridorScale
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
end E1212CrossK.CorridorScale
end DirectionDefs

section AlgebraicCorridorDirectionAvoidance
namespace E1212CrossK.CorridorScale
noncomputable section
open Filter MeasureTheory
theorem eventually_no_bad_vertical_crossing_of_directionAvoidance :
    ∀ᶠ N : ℝ in atTop, ∀ α : ℝ, DirectionAvoidance N α →
      ∀ {lower T : ℕ} {start finish : LatticePoint}
        (walk : starLatticeGraph.Walk start finish),
        Nat.floor (N / 2) ≤ lower → lower + T - 1 ≤ Nat.floor (4 * N) →
        N ^ (9 / 10 : ℝ) ≤ (T : ℝ) →
        start.y ≤ lower → lower + T - 1 ≤ finish.y →
        (∀ p, p ∈ walk.support → directionCorridor N α p) →
        ¬(∀ p, p ∈ walk.support → CorridorBad p) := by
  filter_upwards [eventually_bad_vertical_crossing_algebraic_point,
    eventually_ge_atTop (8 : ℝ)] with N hcross hN
  intro α havoid lower T start finish walk hl hu hT hs hf hcorr hbad
  have hcoords : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y := by
    intro p hp
    have h := hcorr p hp
    have hx : (1 : ℝ) < p.x := by linarith [h.1]
    have hy : (1 : ℝ) < p.y := by linarith [h.2.2.1]
    exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩
  have hxl : ∀ p, p ∈ walk.support → Nat.floor (N / 2) ≤ p.x := by
    intro p hp
    have h := hcorr p hp
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ N / 2)).trans h.1
  have hbox : ∀ p, p ∈ walk.support →
      p.x ≤ Nat.floor (4 * N) ∧ p.y ≤ Nat.floor (4 * N) := by
    intro p hp
    have h := hcorr p hp
    exact ⟨Nat.le_floor h.2.1, Nat.le_floor h.2.2.2.1⟩
  obtain ⟨base, hb, F, hF, hd, hz, hh⟩ :=
    hcross walk hl hu hT hs hf hcoords hxl hbad hbox
  apply havoid base (hcorr base hb) F hF hd hh
  have hroot : corridorRoot base = ![(base.x : ℤ), (base.y : ℤ)] := by
    funext k
    fin_cases k <;> rfl
  rwa [hroot] at hz
end
end E1212CrossK.CorridorScale
end AlgebraicCorridorDirectionAvoidance

section AlgebraicCorridorSafeCrossing
namespace E1212CrossK
noncomputable section
theorem CorridorScale.eventually_safe_horizontal_crossing :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ (α : ℝ) (R : CorridorRectangle),
      DirectionAvoidance N α →
      2 < R.left → 1 < R.bottom → R.bottom < R.top →
      Nat.floor (N / 2) ≤ R.bottom → R.top ≤ Nat.floor (4 * N) →
      N ^ (9 / 10 : ℝ) ≤ ((R.top - R.bottom + 1 : ℕ) : ℝ) →
      (∀ p, R.Contains p → directionCorridor N α p) →
      R.SafeHorizontalCrossing := by
  filter_upwards [eventually_no_bad_vertical_crossing_of_directionAvoidance]
    with N hnoBad
  intro α R havoid hl hb hheight hlow hupp hsize hcorr
  by_contra hno
  obtain ⟨a, b, ha, hbe, w, hw⟩ :=
    R.bad_vertical_crossing_of_no_safe_horizontal hl hb hheight hno
  apply hnoBad α havoid (lower := R.bottom)
    (T := R.top - R.bottom + 1) w hlow (by omega) hsize
      (by omega) (by omega)
      (fun p hp => hcorr p (hw p hp).1)
  exact fun p hp => (hw p hp).2
end
end E1212CrossK
end AlgebraicCorridorSafeCrossing

section AlgebraicCorridorPolynomialTranspose
namespace E1212CrossK
noncomputable section
def corridorSwapIndex : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
def corridorTransposePolynomial (F : MvPolynomial (Fin 2) ℤ) :=
  MvPolynomial.rename corridorSwapIndex F
theorem corridorTransposePolynomial_twice (F : MvPolynomial (Fin 2) ℤ) :
    corridorTransposePolynomial (corridorTransposePolynomial F) = F := by
  unfold corridorTransposePolynomial
  rw [MvPolynomial.rename_rename]
  have h : (corridorSwapIndex ∘ corridorSwapIndex) = id := by
    funext i
    fin_cases i <;> simp [corridorSwapIndex]
  rw [h, MvPolynomial.rename_id_apply]
theorem corridorTransposePolynomial_ne_zero {F : MvPolynomial (Fin 2) ℤ}
    (hF : F ≠ 0) : corridorTransposePolynomial F ≠ 0 := by
  intro h
  have hh := congrArg corridorTransposePolynomial h
  rw [corridorTransposePolynomial_twice] at hh
  exact hF (by simpa [corridorTransposePolynomial] using hh)
theorem corridorTransposePolynomial_totalDegree (F : MvPolynomial (Fin 2) ℤ) :
    (corridorTransposePolynomial F).totalDegree = F.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_rename_le _ _)
  have h := MvPolynomial.totalDegree_rename_le corridorSwapIndex
    (corridorTransposePolynomial F)
  change (corridorTransposePolynomial (corridorTransposePolynomial F)).totalDegree ≤ _ at h
  rwa [corridorTransposePolynomial_twice] at h
theorem corridorTransposePolynomial_eval (F : MvPolynomial (Fin 2) ℤ) (p : LatticePoint) :
    MvPolynomial.eval (corridorRoot p) (corridorTransposePolynomial F) =
      MvPolynomial.eval (corridorRoot (corridorTranspose p)) F := by
  unfold corridorTransposePolynomial
  rw [MvPolynomial.eval_rename]
  have heq : corridorRoot p ∘ corridorSwapIndex = corridorRoot (corridorTranspose p) := by
    funext i
    fin_cases i <;> simp [corridorSwapIndex, corridorRoot, corridorTranspose,
      corridorCoordNat, Function.comp_def] <;> rfl
  rw [heq]
theorem corridorTransposePolynomial_height_le (F : MvPolynomial (Fin 2) ℤ) :
    corridorPolynomialHeight (corridorTransposePolynomial F) ≤ corridorPolynomialHeight F := by
  unfold corridorPolynomialHeight
  apply Finset.sup_le
  intro e he
  have hs := MvPolynomial.support_rename_of_injective
    (p := F) corridorSwapIndex.injective
  change e ∈ (MvPolynomial.rename corridorSwapIndex F).support at he
  rw [hs, Finset.mem_image] at he
  obtain ⟨d, hd, rfl⟩ := he
  rw [corridorTransposePolynomial, MvPolynomial.coeff_rename_mapDomain
    corridorSwapIndex corridorSwapIndex.injective]
  exact Finset.le_sup (f := fun e => (MvPolynomial.coeff e F).natAbs) hd
theorem corridorTransposePolynomial_height (F : MvPolynomial (Fin 2) ℤ) :
    corridorPolynomialHeight (corridorTransposePolynomial F) = corridorPolynomialHeight F := by
  apply le_antisymm (corridorTransposePolynomial_height_le F)
  have h := corridorTransposePolynomial_height_le (corridorTransposePolynomial F)
  rwa [corridorTransposePolynomial_twice] at h
theorem CorridorScale.eventually_safe_vertical_crossing :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ (α : ℝ) (R : CorridorRectangle),
      DirectionAvoidance N α →
      2 < R.bottom → 1 < R.left → R.left < R.right →
      Nat.floor (N / 2) ≤ R.left → R.right ≤ Nat.floor (4 * N) →
      N ^ (9 / 10 : ℝ) ≤ ((R.right - R.left + 1 : ℕ) : ℝ) →
      (∀ p, R.Contains p → directionCorridor N α p) →
      R.SafeVerticalCrossing := by
  filter_upwards [eventually_bad_vertical_crossing_algebraic_point,
    Filter.eventually_ge_atTop (8 : ℝ)] with N hcross hN
  intro α R havoid hb hl hwidth hleft hright hsize hcorr
  by_contra hno
  have hn : ¬R.transpose.SafeHorizontalCrossing :=
    fun h => hno (R.safeVertical_of_transpose_horizontal h)
  obtain ⟨a, b, ha, hbe, w, hw⟩ :=
    R.transpose.bad_vertical_crossing_of_no_safe_horizontal hb hl hwidth hn
  have hcor : ∀ p ∈ w.support, directionCorridor N α (corridorTranspose p) := by
    intro p hp
    exact hcorr _ ((R.transpose_contains (corridorTranspose p)).mp
      (by simpa using (hw p hp).1))
  have hcoords : ∀ p ∈ w.support, 1 < p.x ∧ 1 < p.y := by
    intro p hp
    have h := hcor p hp
    have hx : (1 : ℝ) < p.x := by
      have hh := h.2.2.1
      change N / 2 ≤ (p.x : ℝ) at hh
      linarith
    have hy : (1 : ℝ) < p.y := by
      have hh := h.1
      change N / 2 ≤ (p.y : ℝ) at hh
      linarith
    exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩
  have hxl : ∀ p ∈ w.support, Nat.floor (N / 2) ≤ p.x := by
    intro p hp
    have h := (hcor p hp).2.2.1
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ N / 2)).trans h
  have hbox : ∀ p ∈ w.support,
      p.x ≤ Nat.floor (4 * N) ∧ p.y ≤ Nat.floor (4 * N) := by
    intro p hp
    have h := hcor p hp
    exact ⟨Nat.le_floor h.2.2.2.1, Nat.le_floor h.2.1⟩
  obtain ⟨base, hbase, F, hF, hd, hz, hh⟩ :=
    hcross (lower := R.left) (T := R.right - R.left + 1) w
      hleft (by omega) hsize (by exact ha.le) (by dsimp [CorridorRectangle.transpose] at hbe; omega)
      hcoords hxl (fun p hp => (hw p hp).2) hbox
  have hz' : MvPolynomial.eval (corridorRoot (corridorTranspose base))
      (corridorTransposePolynomial F) = 0 := by
    rw [corridorTransposePolynomial_eval, corridorTranspose_twice]
    exact hz
  have hroot : corridorRoot (corridorTranspose base) =
      ![((corridorTranspose base).x : ℤ), ((corridorTranspose base).y : ℤ)] := by
    funext i
    fin_cases i <;> rfl
  apply havoid _ (hcor base hbase) _ (corridorTransposePolynomial_ne_zero hF)
    (by rwa [corridorTransposePolynomial_totalDegree])
    (by rwa [corridorTransposePolynomial_height])
  rwa [hroot] at hz'
end
end E1212CrossK
end AlgebraicCorridorPolynomialTranspose

section CrossingDefs
namespace E1212CrossK.CorridorScale
noncomputable section
def CrossingProperty (N α : ℝ) : Prop :=
  ∀ R : CorridorRectangle, (∀ p, R.Contains p → directionCorridor N α p) →
    (R.bottom < R.top → N ^ (9 / 10 : ℝ) ≤ ((R.top - R.bottom + 1 : ℕ) : ℝ) →
      R.SafeHorizontalCrossing) ∧
    (R.left < R.right → N ^ (9 / 10 : ℝ) ≤ ((R.right - R.left + 1 : ℕ) : ℝ) →
      R.SafeVerticalCrossing)
end
end E1212CrossK.CorridorScale
end CrossingDefs

section ContainedCrossings
namespace E1212CrossK
noncomputable section
open CorridorScale
theorem CorridorRectangle.bounds_of_directionCorridor {N α : ℝ}
    (R : CorridorRectangle) (hN : 8 ≤ N)
    (h : ∀ p, R.Contains p → directionCorridor N α p) :
    2 < R.left ∧ 2 < R.bottom ∧
      Nat.floor (N / 2) ≤ R.left ∧ Nat.floor (N / 2) ≤ R.bottom ∧
      R.right ≤ Nat.floor (4 * N) ∧ R.top ≤ Nat.floor (4 * N) := by
  have hlo := h ⟨R.left, R.bottom⟩
    ⟨le_rfl, R.horizontal, le_rfl, R.vertical⟩
  have hhi := h ⟨R.right, R.top⟩
    ⟨R.horizontal, le_rfl, R.vertical, le_rfl⟩
  have hl : N / 2 ≤ (R.left : ℝ) := hlo.1
  have hb : N / 2 ≤ (R.bottom : ℝ) := hlo.2.2.1
  have hlf : Nat.floor (N / 2) ≤ R.left := by
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ N / 2)).trans hl
  have hbf : Nat.floor (N / 2) ≤ R.bottom := by
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ N / 2)).trans hb
  refine ⟨?_, ?_, hlf, hbf, Nat.le_floor hhi.2.1, Nat.le_floor hhi.2.2.2.1⟩
  · have hr : (2 : ℝ) < R.left := by linarith
    exact_mod_cast hr
  · have hr : (2 : ℝ) < R.bottom := by linarith
    exact_mod_cast hr
theorem CorridorScale.eventually_crossingProperty :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α : ℝ, DirectionAvoidance N α → CrossingProperty N α := by
  filter_upwards [eventually_safe_horizontal_crossing, eventually_safe_vertical_crossing,
    Filter.eventually_ge_atTop (8 : ℝ)] with N hh hv hN
  intro α havoid R hcorr
  obtain ⟨hl, hb, hlf, hbf, hrf, htf⟩ := R.bounds_of_directionCorridor hN hcorr
  exact ⟨fun hlt hsize => hh α R havoid hl (by omega) hlt hbf htf hsize hcorr,
    fun hlt hsize => hv α R havoid hb (by omega) hlt hlf hrf hsize hcorr⟩
end
end E1212CrossK
end ContainedCrossings

section E1212Glue
namespace E1212CrossK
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
end E1212CrossK
end E1212Glue

section E1212GlueV
namespace E1212CrossK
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
end E1212CrossK
end E1212GlueV

section E1212ProofCross
namespace E1212CrossK
open Filter CorridorScale
theorem dyadic_tendsto : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
theorem h1_proof : OMA.R_erdos_1212_R1_H1_R1.H1 := by
  filter_upwards [dyadic_tendsto.eventually eventually_crossingProperty] with j hj
  intro α hav l r b t hlr hC hbt hsize
  have hDA : DirectionAvoidance ((2 : ℝ) ^ j) α := by
    intro p hp F hF hd hh
    exact hav p.x p.y hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 F hF hd hh
  let R : CorridorRectangle := ⟨l, r, b, t, hlr, hbt.le⟩
  have hcorr : ∀ p, R.Contains p → directionCorridor ((2 : ℝ) ^ j) α p := by
    intro p hp
    exact hC p.x p.y hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  exact horizontal_to_G4 R ((hj α hDA R hcorr).1 hbt hsize)
theorem h2_proof : OMA.R_erdos_1212_R1_H1_R1.H2 := by
  filter_upwards [dyadic_tendsto.eventually eventually_crossingProperty] with j hj
  intro α hav l r b t hbt hC hlr hsize
  have hDA : DirectionAvoidance ((2 : ℝ) ^ j) α := by
    intro p hp F hF hd hh
    exact hav p.x p.y hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 F hF hd hh
  let R : CorridorRectangle := ⟨l, r, b, t, hlr.le, hbt⟩
  have hcorr : ∀ p, R.Contains p → directionCorridor ((2 : ℝ) ^ j) α p := by
    intro p hp
    exact hC p.x p.y hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  exact vertical_to_G4 R ((hj α hDA R hcorr).2 hlr hsize)
end E1212CrossK
end E1212ProofCross


theorem OMA.solution : OMA.R_erdos_1212_R1_H1_R1.H1 := E1212CrossK.h1_proof

