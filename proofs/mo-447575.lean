import OMAStatements.S_mo_447575
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
# A ray traversal for the Penrose rhombs
Lean formalization: @LDJAI
Prior art: CGAL 5.5.2 documents the planar-arrangement zone traversal (February 2023),
which lists the faces crossed by a segment in order. Applied to finite patches of
the supplied tiling, it gives the same tile-word task. This submission formalizes
a traversal under the stated patch model, without claiming a novel general algorithm.
https://doc.cgal.org/5.5.2/Arrangement_on_surface_2/group__PkgArrangementOnSurface2Funcs.html

Geometric idea: intersect the four open side inequalities and advance to the exit.
We implement the endpoints as finite arithmetic decision trees and verify the entire
stream, including local selection, absence of accumulation, and exact tile coverage.
-/

namespace OMA.PenroseProof
open OMA.S_mo_447575
noncomputable section

-- Branch on whether one tile coordinate changes along the ray.
def varying (s nz z : Expr) : Expr := .branch s .zero nz (.branch .zero s nz z)
def validConstant (offset yes : Expr) : Expr := .branch .zero offset (.branch offset .one yes .zero) .zero

-- Individual coordinate strips have entry and exit roots at coordinates zero and one.
def endpoint (high : Bool) (offset slope : Expr) : Expr :=
  let l := Expr.div (.sub .zero offset) slope
  let r := Expr.div (.sub .one offset) slope
  if high then .branch .zero slope r l else .branch .zero slope l r

-- Intersect moving strips. A constant coordinate outside the open strip makes the interval empty.
def plan (high : Bool) : Expr :=
  let x := endpoint high .b .a
  let y := endpoint high .f .c
  let both := if high then Expr.branch x y x y else Expr.branch x y y x
  varying .a (varying .c both (validConstant .f x))
    (varying .c (validConstant .b y) .zero)

def machine : Program := (plan false, plan true)

def low (b a : ℝ) := if 0 < a then -b/a else (1-b)/a
def high (b a : ℝ) := if 0 < a then (1-b)/a else -b/a

lemma strip (b a t : ℝ) (ha : a ≠ 0) :
    (low b a < t ∧ t < high b a) ↔ (0 < b+a*t ∧ b+a*t < 1) := by
  rcases lt_or_gt_of_ne ha with hn|hp
  · simp only [low, high, not_lt.mpr hn.le, if_false, div_lt_iff_of_neg hn,
      lt_div_iff_of_neg hn]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith [mul_comm a t]
  · simp only [low, high, hp, if_true, div_lt_iff₀ hp, lt_div_iff₀ hp]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith [mul_comm a t]

lemma ev_vary (s u v : Expr) (b a f c : ℝ) :
    (varying s u v).eval b a f c =
    if s.eval b a f c = 0 then v.eval b a f c else u.eval b a f c := by
  rcases lt_trichotomy (s.eval b a f c) 0 with h|h|h
  · simp [varying, Expr.eval,h,h.ne]
  · simp [varying, Expr.eval,h]
  · simp [varying, Expr.eval,h,not_lt.mpr h.le,h.ne']

lemma ev_valid (s u : Expr) (b a f c : ℝ) :
    (validConstant s u).eval b a f c =
    if 0 < s.eval b a f c ∧ s.eval b a f c < 1 then u.eval b a f c else 0 := by
  by_cases h : 0 < s.eval b a f c <;> by_cases k : s.eval b a f c < 1 <;>
    simp [validConstant, Expr.eval,h,k]

lemma ev_lo (b a f c : ℝ) (s v : Expr) :
    (endpoint false s v).eval b a f c = low (s.eval b a f c) (v.eval b a f c) := by
  simp [endpoint, Expr.eval, low]

lemma ev_hi (b a f c : ℝ) (s v : Expr) :
    (endpoint true s v).eval b a f c = high (s.eval b a f c) (v.eval b a f c) := by
  simp [endpoint, Expr.eval, high]

lemma scalar_spec (b a f c t : ℝ) (hmove : a ≠ 0 ∨ c ≠ 0) :
    ((plan false).eval b a f c < t ∧ t < (plan true).eval b a f c) ↔
      ((0 < b+a*t ∧ b+a*t < 1) ∧ (0 < f+c*t ∧ f+c*t < 1)) := by
  simp only [plan, Bool.false_eq_true, if_false, if_true, ev_vary, ev_valid,
    Expr.eval, ev_lo, ev_hi]
  by_cases ha : a = 0
  · subst a
    have hc : c ≠ 0 := hmove.resolve_left (by simp)
    by_cases hb : 0 < b ∧ b < 1
    · simpa [hc,hb] using strip f c t hc
    · simp [hc,hb]; exact le_of_lt
  · by_cases hc : c = 0
    · subst c
      by_cases hf : 0 < f ∧ f < 1
      · simpa [ha,hf] using strip b a t ha
      · simp [ha,hf]; exact le_of_lt
    · simp only [ha, hc, if_false]
      rw [← strip b a t ha, ← strip f c t hc]
      split_ifs <;> constructor <;> intro h <;> grind

lemma coords_ray (q : Tile) (p d : Point) (t : ℝ) :
    coord q (ray p d t) =
    ((coord q p).1 + (det d q.v / det q.u q.v)*t,
     (coord q p).2 + (det q.u d / det q.u q.v)*t) := by
  ext <;> simp [coord, det, ray, div_eq_mul_inv] <;> ring

lemma slope_nonzero (q : Tile) (d : Point) (hd : d ≠ 0) (hq : det q.u q.v ≠ 0) :
    det d q.v / det q.u q.v ≠ 0 ∨ det q.u d / det q.u q.v ≠ 0 := by
  by_contra! h
  have h₁ := (div_eq_zero_iff.mp h.1).resolve_right hq
  have h₂ := (div_eq_zero_iff.mp h.2).resolve_right hq
  have hx : d.1 * det q.u q.v = 0 := by
    unfold det at *
    linear_combination q.u.1*h₁ + q.v.1*h₂
  have hy : d.2 * det q.u q.v = 0 := by
    unfold det at *
    linear_combination q.u.2*h₁ + q.v.2*h₂
  exact hd (Prod.ext ((mul_eq_zero.mp hx).resolve_right hq) ((mul_eq_zero.mp hy).resolve_right hq))

-- The two finite expression trees describe exactly the open geometric intersection.
lemma cut_spec (q : Tile) (p d : Point) (t : ℝ) (hd : d ≠ 0) (hq : det q.u q.v ≠ 0) :
    (cut machine q p d).1 < t ∧ t < (cut machine q p d).2 ↔ Inside q (ray p d t) := by
  unfold Inside
  rw [coords_ray]
  exact scalar_spec _ _ _ _ _ (slope_nonzero q d hd hq)

def boundary (q : Tile) (p d : Point) : Set ℝ :=
  {s | ClosedTile q (ray p d s) ∧ ¬ Inside q (ray p d s)}

lemma cont_coords (q : Tile) (p d : Point) :
    Continuous (fun s => (coord q (ray p d s)).1) ∧
    Continuous (fun s => (coord q (ray p d s)).2) := by
  constructor <;> simp [coord, det, ray] <;> fun_prop

lemma closed_trace (q : Tile) (p d : Point) :
    IsClosed {s | ClosedTile q (ray p d s)} := by
  obtain ⟨h,k⟩ := cont_coords q p d
  exact (isClosed_Icc.preimage h).inter (isClosed_Icc.preimage k)

lemma closed_boundary (q : Tile) (p d : Point) : IsClosed (boundary q p d) := by
  obtain ⟨h,k⟩ := cont_coords q p d
  exact (closed_trace q p d).inter ((isOpen_Ioo.preimage h).inter (isOpen_Ioo.preimage k)).isClosed_compl

-- A finite collection of closed tile boundaries cannot fill any ray interval.
lemma avoid_edges (T : Tiling) (p d : Point) (hn : NoEdgeRun T p d)
    (L : List Tile) (hL : ∀ q ∈ L, q ∈ T.tiles) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∃ s ∈ Set.Ioo a b, ∀ q ∈ L, s ∉ boundary q p d := by
  induction L generalizing a b with
  | nil => exact ⟨(a+b)/2, ⟨by linarith, by linarith⟩, by simp⟩
  | cons q l ih =>
    have hnq := hn q (hL q (by simp)) a b ha hab
    push Not at hnq
    obtain ⟨w,hw,hnw⟩ := hnq
    let U := Set.Ioo a b ∩ (boundary q p d)ᶜ
    have hwU : w ∈ U := ⟨hw, fun h => h.2 (hnw h.1)⟩
    obtain ⟨u,v,huv,hu⟩ := (isOpen_Ioo.inter (closed_boundary q p d).isOpen_compl).exists_Ioo_subset
      (show U.Nonempty from ⟨w,hwU⟩)
    let m := (u+v)/2
    have hm : m ∈ Set.Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    obtain ⟨s,hs,hrest⟩ := ih (fun r hr => hL r (by simp [hr])) m v
      (ha.trans (hu hm).1.1.le) hm.2
    have hsU := hu (show s ∈ Set.Ioo u v from ⟨hm.1.trans hs.1,hs.2⟩)
    exact ⟨s,hsU.1,fun r hr => by
      rcases List.mem_cons.mp hr with he|he
      · subst r; exact hsU.2
      · exact hrest r he⟩

lemma in_window (p d : Point) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hsx : s ≤ x+1) :
    |(ray p d s).1| + |(ray p d s).2| ≤ radius p d x := by
  dsimp [ray, radius]
  rw [abs_of_nonneg hx]
  have h₁ := abs_add_le (p.1) (s*d.1)
  have h₂ := abs_add_le (p.2) (s*d.2)
  rw [abs_mul, abs_of_nonneg hs] at h₁ h₂
  linarith [mul_le_mul_of_nonneg_right hsx (abs_nonneg d.1),
    mul_le_mul_of_nonneg_right hsx (abs_nonneg d.2)]

-- Isolate the current parameter from the finitely many strictly later entry times.
lemma gap (L : List ℝ) (x : ℝ) :
    ∃ y, x < y ∧ y ≤ x+1 ∧ ∀ b ∈ L, x < b → y ≤ b := by
  induction L with
  | nil => exact ⟨x+1, by linarith, le_rfl, by simp⟩
  | cons b L ih =>
    obtain ⟨y,hxy,hy,hL⟩ := ih
    by_cases hb : x < b
    · exact ⟨min b y, lt_min hb hxy, (min_le_right ..).trans hy,
        fun z hz hxz => (List.mem_cons.mp hz).elim (fun e => e ▸ min_le_left ..)
          (fun h => (min_le_right ..).trans (hL z h hxz))⟩
    · exact ⟨y,hxy,hy,fun z hz hxz => (List.mem_cons.mp hz).elim
        (fun e => False.elim (hb (e ▸ hxz))) (fun h => hL z h hxz)⟩

lemma inside_closed {q : Tile} {z : Point} (h : Inside q z) : ClosedTile q z :=
  ⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.le,h.2.2.le⟩⟩

-- Choose a boundary-free point before the first strictly later candidate entry.
lemma candidate (T : Tiling) (p d : Point) (hd : d ≠ 0) (hn : NoEdgeRun T p d)
    (x : ℝ) (hx : 0 ≤ x) :
    ∃ q ∈ T.patch (radius p d x), (cut machine q p d).1 ≤ x ∧ x < (cut machine q p d).2 := by
  let L := T.patch (radius p d x)
  obtain ⟨y,hxy,hy,hgap⟩ := gap (L.map (fun q => (cut machine q p d).1)) x
  obtain ⟨s,hs,hsafe⟩ := avoid_edges T p d hn L (T.sound _) x y hx hxy
  obtain ⟨q,hq,hclosed⟩ := T.cover (ray p d s)
  have hmem : q ∈ L := T.complete _ q _ hq hclosed (in_window p d hx (hx.trans hs.1.le) (hs.2.le.trans hy))
  have hi : Inside q (ray p d s) := by
    by_contra h
    exact hsafe q hmem ⟨hclosed,h⟩
  obtain ⟨hl,hr⟩ := (cut_spec q p d s hd (T.shape q hq).1).2 hi
  refine ⟨q,hmem,?_,hs.1.trans hr⟩
  by_contra! h
  exact (not_lt.mpr (hgap _ (List.mem_map_of_mem hmem) h)) (hl.trans hs.2)

lemma find_tile {α : Type} (f : α → Bool) (L : List α) (h : ∃ q ∈ L, f q = true) :
    ∃ q ∈ L, f q = true ∧ L.find? f = some q := by
  induction L with
  | nil => simp at h
  | cons a l ih =>
    cases he : f a with
    | true => exact ⟨a,by simp,he,by simp [List.find?,he]⟩
    | false =>
      obtain ⟨q,hq,hf⟩ := h
      have hmem : q ∈ l := (List.mem_cons.mp hq).resolve_left (by rintro rfl; simp_all)
      obtain ⟨r,hr,hfr,hfind⟩ := ih ⟨q,hmem,hf⟩
      exact ⟨r,by simp [hr],hfr,by simp [List.find?,he,hfind]⟩

lemma step_spec (T : Tiling) (p d : Point) (hd : d ≠ 0) (hn : NoEdgeRun T p d)
    (x : ℝ) (hx : 0 ≤ x) :
    let a := advance machine T p d x
    a.1 ∈ T.tiles ∧ (cut machine a.1 p d).1 ≤ x ∧ x < a.2 ∧ a.2 = (cut machine a.1 p d).2 := by
  obtain ⟨q,hq,hh⟩ := candidate T p d hd hn x hx
  let f := fun r => decide ((cut machine r p d).1 ≤ x ∧ x < (cut machine r p d).2)
  obtain ⟨r,hr,hf,hfind⟩ := find_tile f (T.patch (radius p d x)) ⟨q,hq,decide_eq_true hh⟩
  have he : (cut machine r p d).1 ≤ x ∧ x < (cut machine r p d).2 := of_decide_eq_true hf
  have hstep : advance machine T p d x = (r,(cut machine r p d).2) := by
    unfold advance
    change ((List.find? f (T.patch (radius p d x))).getD default, _) = _
    rw [hfind]
    rfl
  rw [hstep]
  exact ⟨T.sound _ r hr,he.1,he.2,rfl⟩

lemma nonneg_time (T : Tiling) (p d : Point) (hd : d ≠ 0) (hn : NoEdgeRun T p d) (n : ℕ) :
    0 ≤ time machine T p d n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (step_spec T p d hd hn _ ih).2.2.1.le

-- Distinct exit times prevent tile revisits. A bounded ray segment meets only finitely many tiles.
lemma certified (T : Tiling) (p d : Point) (hd : d ≠ 0) (hn : NoEdgeRun T p d) :
    let t := time machine T p d
    StrictMono t ∧ (∀ B : ℝ, ∃ n, B < t n) ∧
      ∀ n, ∃ q ∈ T.tiles, letter machine T p d n = q.thin ∧
        (∀ s ∈ Set.Ioo (t n) (t (n+1)), Inside q (ray p d s)) ∧
        ClosedTile q (ray p d (t (n+1))) ∧ ¬ Inside q (ray p d (t (n+1))) := by
  let t := time machine T p d
  let v := visited machine T p d
  have hs (n : ℕ) : v n ∈ T.tiles ∧ (cut machine (v n) p d).1 ≤ t n ∧ t n < t (n+1) ∧
      t (n+1) = (cut machine (v n) p d).2 :=
    step_spec T p d hd hn (t n) (nonneg_time T p d hd hn n)
  have mono : StrictMono t := strictMono_nat_of_lt_succ (fun n => (hs n).2.2.1)
  have inj : Function.Injective v := by
    intro i j h
    have he : t (i+1) = t (j+1) := by rw [(hs i).2.2.2,(hs j).2.2.2,h]
    exact Nat.add_right_cancel (mono.injective he)
  have open_piece (n : ℕ) {s : ℝ} (h : s ∈ Set.Ioo (t n) (t (n+1))) :
      Inside (v n) (ray p d s) :=
    (cut_spec _ _ _ _ hd (T.shape _ (hs n).1).1).1
      ⟨lt_of_le_of_lt (hs n).2.1 h.1, (hs n).2.2.2 ▸ h.2⟩
  have cofinal (B : ℝ) : ∃ n, B < t n := by
    by_contra! hb
    have hB : 0 ≤ B := hb 0
    let L := T.patch (radius p d B)
    have hsub : Set.range v ⊆ {q | q ∈ L} := by
      rintro _ ⟨n,rfl⟩
      obtain ⟨s,h₁,h₂⟩ := exists_between ((hs n).2.2.1)
      have hs0 := (nonneg_time T p d hd hn n).trans h₁.le
      exact T.complete _ _ _ (hs n).1 (inside_closed (open_piece n ⟨h₁,h₂⟩))
        (in_window p d hB hs0 (by linarith [hb (n+1)]))
    exact (Set.infinite_range_of_injective inj) (L.finite_toSet.subset hsub)
  refine ⟨mono,cofinal,?_⟩
  intro n
  have hc := cut_spec (v n) p d (t (n+1)) hd (T.shape _ (hs n).1).1
  have hx := (hs n).2.2.2
  refine ⟨v n,(hs n).1,rfl,(fun s h => open_piece n h),?_,?_⟩
  · have hh : Set.Ioo (t n) (t (n+1)) ⊆ {s | ClosedTile (v n) (ray p d s)} :=
      fun _ h => inside_closed (open_piece n h)
    apply (closed_trace (v n) p d).closure_subset_iff.mpr hh
    rw [closure_Ioo ((hs n).2.2.1.ne)]
    exact ⟨(hs n).2.2.1.le,le_rfl⟩
  · intro hi
    exact (lt_irrefl _) (hx ▸ (hc.2 hi).2)


-- Every interior crossing overlaps an enumerated interval, so disjoint interiors identify the tile.
lemma exhaustive (T : Tiling) (p d : Point) (hd : d ≠ 0) (hn : NoEdgeRun T p d)
    (q : Tile) (hq : q ∈ T.tiles) :
    (∃ s : ℝ, 0 < s ∧ Inside q (ray p d s)) ↔ ∃! n : ℕ, visited machine T p d n = q := by
  classical
  let t := time machine T p d
  let v := visited machine T p d
  have hs (n : ℕ) : v n ∈ T.tiles ∧ (cut machine (v n) p d).1 ≤ t n ∧ t n < t (n+1) ∧
      t (n+1) = (cut machine (v n) p d).2 :=
    step_spec T p d hd hn (t n) (nonneg_time T p d hd hn n)
  obtain ⟨mono,cofinal,_⟩ := certified T p d hd hn
  have visit_inside (n : ℕ) {w : ℝ} (hl : t n < w) (hr : w < t (n+1)) :
      Inside (v n) (ray p d w) :=
    (cut_spec _ _ _ _ hd (T.shape _ (hs n).1).1).1
      ⟨(hs n).2.1.trans_lt hl,hr.trans_le (hs n).2.2.2.le⟩
  constructor
  · rintro ⟨s,hs0,his⟩
    have hit : ∃ j, s < t (j+1) := by
      obtain ⟨j,hj⟩ := cofinal s
      exact ⟨j,hj.trans (hs j).2.2.1⟩
    let n := Nat.find hit
    have hnup : s < t (n+1) := Nat.find_spec hit
    have hnlo : t n ≤ s := by
      cases he : n with
      | zero => exact hs0.le
      | succ k =>
        apply le_of_not_gt
        apply Nat.find_min hit
        change k < n
        omega
    obtain ⟨hlow,hhigh⟩ := (cut_spec q p d s hd (T.shape q hq).1).2 his
    obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hhigh hnup)
    obtain ⟨hwq,hwn⟩ := lt_min_iff.mp hw'
    have heq : v n = q := T.disjoint _ (hs n).1 _ hq _ (visit_inside n (hnlo.trans_lt hw) hwn)
      ((cut_spec q p d w hd (T.shape q hq).1).1 ⟨hlow.trans hw,hwq⟩)
    refine ⟨n,heq,?_⟩
    intro m hm
    have hv : v m = v n := hm.trans heq.symm
    have ht : t (m+1) = t (n+1) := by rw [(hs m).2.2.2,(hs n).2.2.2,hv]
    exact Nat.add_right_cancel (mono.injective ht)
  · rintro ⟨n,he,_⟩
    obtain ⟨w,h₁,h₂⟩ := exists_between (hs n).2.2.1
    exact ⟨w,(nonneg_time T p d hd hn n).trans_lt h₁,he ▸ visit_inside n h₁ h₂⟩

end
end OMA.PenroseProof

theorem OMA.solution : type_of% @OMA.S_mo_447575.main := by
  refine ⟨OMA.PenroseProof.machine, ?_⟩
  intro T p d hd hn
  obtain ⟨hm,hc,hs⟩ := OMA.PenroseProof.certified T p d hd hn
  exact ⟨hm,hc,hs,OMA.PenroseProof.exhaustive T p d hd hn⟩
