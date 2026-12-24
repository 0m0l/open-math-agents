import OMAStatements.S_mo_364015
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.HausdorffDimension

-- The contradiction uses only the permutations of the first three columns.
-- The test frames are constructed near the end. On their union, one chart
-- converts the three target planes into three independent complex lines.
-- The two transpositions constrain windings, and the three-cycle gives
-- incompatible values of a homotopy invariant in ZMod 3.

-- A line is encoded by eight spanning vectors, some of which may vanish.
-- Projection transports a nonzero section along a compact cylinder.
noncomputable section
open OMA.S_mo_364015 Finset
open scoped Real ComplexConjugate
namespace WeylObstruction
abbrev J := ↥unitInterval
abbrev V := Fin 3 → ℂ
abbrev LineData := Fin 8 → V
abbrev Triple := Fin 3 → LineData

def OnLine (D : LineData) (v : V) : Prop :=
  v ≠ 0 ∧ (∃ a, D a ≠ 0) ∧ ∀ a, ∃ c : ℂ, D a = c • v

def Valid (D : Triple) : Prop :=
  (∀ i, ∃ v, OnLine (D i) v) ∧
  (∀ w : Fin 3 → V, (∀ i, OnLine (D i) (w i)) → (Matrix.of w).det ≠ 0)

def ip (x y : V) := ∑ i, conj (x i) * y i
def ratio (x y : V) := ip x y / ip x x
def proj (D : LineData) (x : V) : V := ∑ a, ip (D a) x • D a

theorem ip_nz {v : V} (h : v ≠ 0) : ip v v ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hn : (0:ℝ) < ∑ i, Complex.normSq (v i) :=
    sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _) ⟨i,mem_univ _,Complex.normSq_pos.mpr hi⟩
  unfold ip
  simp_rw [mul_comm (conj _),Complex.mul_conj]
  exact_mod_cast hn.ne'

theorem ip_smul (v w : V) (a b : ℂ) : ip (a • v) (b • w) = conj a * b * ip v w := by
  unfold ip
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul,map_mul]
  ring

theorem OnLine.rel {D : LineData} {v w : V} (hv : OnLine D v) (hw : OnLine D w) :
    ratio v w ≠ 0 ∧ w = ratio v w • v := by
  obtain ⟨i,hi⟩ := hv.2.1
  obtain ⟨a,ha⟩ := hv.2.2 i
  obtain ⟨b,hb⟩ := hw.2.2 i
  have hb' : b ≠ 0 := by rintro rfl; simp [hb] at hi
  have he : w = (b⁻¹*a) • v := by rw [mul_smul,← ha,hb,inv_smul_smul₀ hb']
  have hr : ratio v w = b⁻¹*a := by
    unfold ratio
    rw [he, show ip v ((b⁻¹*a) • v) = (b⁻¹*a)*ip v v by
      simpa using ip_smul v v 1 (b⁻¹*a),mul_div_cancel_right₀ _ (ip_nz hv.1)]
  rw [hr]
  exact ⟨fun h ↦ hw.1 (he.trans (by rw [h,zero_smul])),he⟩

theorem OnLine.scale {D : LineData} {v : V} (hv : OnLine D v) {c : ℂ} (hc : c ≠ 0) :
    OnLine D (c • v) := by
  refine ⟨smul_ne_zero hc hv.1,hv.2.1,fun i ↦ ?_⟩
  obtain ⟨a,ha⟩ := hv.2.2 i
  exact ⟨a*c⁻¹,by rw [mul_smul,inv_smul_smul₀ hc,ha]⟩

theorem proj_col {D : LineData} {v : V} (hv : OnLine D v) (x : V) :
    ∃ c : ℂ, proj D x = c • v := by
  choose a ha using hv.2.2
  refine ⟨∑ i, ip (D i) x * a i, ?_⟩
  rw [sum_smul]
  apply sum_congr rfl
  intro i _
  rw [mul_smul,← ha]

theorem proj_nz {D : LineData} {v : V} (hv : OnLine D v) : proj D v ≠ 0 := by
  choose a ha using hv.2.2
  obtain ⟨i,hi⟩ := hv.2.1
  have hn : (0:ℝ) < ∑ i, Complex.normSq (a i) :=
    sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _) ⟨i,mem_univ _,Complex.normSq_pos.mpr
      (fun h ↦ hi (by rw [ha,h,zero_smul]))⟩
  have he : proj D v = ((↑(∑ i, Complex.normSq (a i)) : ℂ)* ip v v) • v := by
    rw [Complex.ofReal_sum,sum_mul,sum_smul]
    apply sum_congr rfl
    intro j _
    rw [ha,show ip (a j • v) v = conj (a j)*ip v v by simpa using ip_smul v v (a j) 1,
      ← mul_smul,← Complex.mul_conj,mul_comm _ (a j),mul_assoc]
  rw [he]
  exact smul_ne_zero (mul_ne_zero (by exact_mod_cast hn.ne') (ip_nz hv.1)) hv.1

theorem ctRatio {X : Type} [TopologicalSpace X] {v w : X → V} (hv : Continuous v)
    (hw : Continuous w) (hn : ∀ x, v x ≠ 0) : Continuous (fun x ↦ ratio (v x) (w x)) := by
  exact Continuous.div (by unfold ip; fun_prop) (by unfold ip; fun_prop) (fun x ↦ ip_nz (hn x))

theorem ctProj : Continuous (fun p : LineData × V ↦ proj p.1 p.2) := by
  unfold proj ip
  fun_prop

def compatible (D E : LineData) : Prop := ∃ i, proj E (D i) ≠ 0

theorem proj_step {D E : LineData} (h : compatible D E) (he : ∃ w, OnLine E w)
    {v : V} (hv : OnLine D v) : OnLine E (proj E v) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨c,hc⟩ := hv.2.2 i
  have hnv : proj E v ≠ 0 := by
    intro hn
    apply hi
    rw [hc,← smul_zero c,← hn]
    unfold proj
    rw [smul_sum]
    apply sum_congr rfl
    intro j _
    rw [show ip (E j) (c • v) = c*ip (E j) v by simpa using ip_smul (E j) v 1 c,mul_smul]
  obtain ⟨w,hw⟩ := he
  obtain ⟨a,ha⟩ := proj_col hw v
  rw [ha] at hnv ⊢
  exact hw.scale (fun he ↦ hnv (by rw [he,zero_smul]))

theorem self_comp {D : LineData} (h : ∃ v, OnLine D v) : compatible D D := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨i,hi⟩ := hv.2.1
  obtain ⟨c,hc⟩ := hv.2.2 i
  exact ⟨i,proj_nz (show OnLine D (D i) by
    rw [hc]; exact hv.scale (fun he ↦ hi (by rw [hc,he,zero_smul])))⟩

theorem proj_cont {X : Type} [TopologicalSpace X] {D : X → LineData} {v : X → V}
    (hD : Continuous D) (hv : Continuous v) : Continuous (fun x ↦ proj (D x) (v x)) := by
  unfold proj ip
  fun_prop

theorem open_comp {X : Type} [TopologicalSpace X] {D E : X → LineData}
    (hd : Continuous D) (he : Continuous E) : IsOpen {x | compatible (D x) (E x)} := by
  simp only [compatible, Set.ofPred_exists]
  exact isOpen_iUnion fun i ↦ isOpen_ne_fun (proj_cont he ((continuous_apply i).comp hd)) continuous_const

set_option maxHeartbeats 800000 in
theorem move_line {X : Type} [TopologicalSpace X] [CompactSpace X] (D : J × X → LineData)
    (hd : Continuous D) (he : ∀ p, ∃ v, OnLine (D p) v) (f : X → V) (hf : Continuous f)
    (h0 : ∀ x, OnLine (D (0,x)) (f x)) :
    ∃ g : X → V, Continuous g ∧ (∀ x, OnLine (D (1,x)) (g x)) ∧
    ∀ x y, f x = f y → (∀ t, D (t,x) = D (t,y)) → g x = g y := by
  let P (t : J) := ∃ g : X → V, Continuous g ∧ (∀ x, OnLine (D (t,x)) (g x)) ∧
    ∀ x y, f x = f y → (∀ u, D (u,x) = D (u,y)) → g x = g y
  have step (t u : J) (h : ∀ x, compatible (D (t,x)) (D (u,x))) : P t → P u := by
    rintro ⟨g,hg,hv,heq⟩
    refine ⟨fun x ↦ proj (D (u,x)) (g x),proj_cont hd.curry_right hg,
      fun x ↦ proj_step (h x) (he _) (hv x),fun x y hf' h' ↦ ?_⟩
    dsimp only
    rw [h' u,heq x y hf' h']
  have result : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have ho : IsOpen {p : J × X | compatible (D (t,p.2)) (D p) ∧ compatible (D p) (D (t,p.2))} :=
      (open_comp (hd.curry_right.comp continuous_snd) hd).inter
        (open_comp hd (hd.curry_right.comp continuous_snd))
    obtain ⟨a,b,oa,_,ha,hb,hab⟩ := generalized_tube_lemma
      (isCompact_singleton (x := t)) isCompact_univ ho (by
        rintro ⟨u,x⟩ ⟨hu,_⟩
        obtain rfl : u = t := hu
        exact ⟨self_comp (he _),self_comp (he _)⟩)
    filter_upwards [oa.eventually_mem (ha rfl)] with u hu
    exact propext ⟨step u t (fun x ↦ (hab (a := (u,x)) ⟨hu,hb trivial⟩).2),
      step t u (fun x ↦ (hab (a := (u,x)) ⟨hu,hb trivial⟩).1)⟩
  exact Eq.mp (result.apply_eq_of_preconnectedSpace 0 1) (show P 0 from ⟨f,hf,h0,fun _ _ h _ ↦ h⟩)

theorem lift_line {X : Type} [TopologicalSpace X] [CompactSpace X] (D : J × X → LineData)
    (hd : Continuous D) (he : ∀ p, ∃ v, OnLine (D p) v) (f : X → V) (hf : Continuous f)
    (h0 : ∀ x, OnLine (D (0,x)) (f x)) :
    ∃ g : J × X → V, Continuous g ∧ (∀ p, OnLine (D p) (g p)) ∧
    ∀ x y, f x = f y → D (0,x) = D (0,y) → g (0,x) = g (0,y) := by
  let A (p : J × J × X) := D (p.1 * p.2.1,p.2.2)
  obtain ⟨g,hg,hv,hr⟩ := move_line A (by unfold A; fun_prop) (fun p ↦ he _)
    (fun p ↦ f p.2) (hf.comp continuous_snd) (by intro x; simpa [A] using h0 x.2)
  refine ⟨g,hg,fun p ↦ ?_,fun x y e h ↦ hr (0,x) (0,y) e ?_⟩
  · simpa [A] using hv p
  · intro t; simpa [A] using h
end WeylObstruction
end

-- A mod-three index for maps from the three-sphere into ℂ² minus the origin.
-- Label a point by its dominant coordinate and one of three sectors.
-- On sufficiently small cells at most two sectors occur per coordinate.
-- The alternating cochains h1, h2, h3 compute the index by prism sums.
-- It is one for a map commuting with scalar rotation and zero for an invariant map.

open OMA.S_mo_364015
open Finset
namespace WeylObstruction
abbrev K := ZMod 3
abbrev L := Bool × K

def rot (x : L) : L := (x.1, x.2 + 1)

def good (s : Finset L) : Prop :=
  ∀ i : Bool, ∃ k : K, (i,k) ∉ s

def h1 (x y : L) : K := (x.2 ^ 2 * y.2 - y.2 ^ 2 * x.2)

def d1 {X : Type} (f : X → X → K) (x y z : X) := f y z - f x z + f x y

def d2 {X : Type} (f : X → X → X → K) (x y z w : X) :=
  f y z w - f x z w + f x y w - f x y z

def d3 {X : Type} (f : X → X → X → X → K) (x y z w u : X) :=
  f y z w u - f x z w u + f x y w u - f x y z u + f x y z w

theorem h1sum (x y : L) :
    h1 x y + h1 (rot x) (rot y) + h1 (rot (rot x)) (rot (rot y)) = y.2 - x.2 := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  simp only [h1, rot]
  revert a b
  decide +kernel

def kind (x : L) : K := if x.1 then 1 else 0

def h2 (x y z : L) : K :=
  (kind x + kind y + kind z) *
    (kind x * x.2 + kind y * y.2 + kind z * z.2) * d1 h1 x y z

def h3 (x y z w : L) : K :=
  -((x.2 + y.2 + z.2 + w.2)^2) * d2 h2 x y z w

theorem k3 : (3 : K) = 0 := by decide

theorem mixed (x y z : L) (hx : good {x,y,z}) :
    h2 (rot x) (rot y) (rot z) - h2 x y z = d1 h1 x y z := by
  have hd : d1 h1 (rot x) (rot y) (rot z) = d1 h1 x y z := by
    simp only [rot, d1, h1]
    ring
  unfold h2
  rw [hd]
  have hr : (kind x + kind y + kind z)^2 = 1 ∨ d1 h1 x y z = 0 := by
    obtain ⟨k,hk⟩ := hx x.1
    simp only [mem_insert, mem_singleton, not_or] at hk
    rcases x with ⟨a,u⟩
    rcases y with ⟨b,v⟩
    rcases z with ⟨c,w⟩
    clear hx hd
    cases a <;> cases b <;> cases c <;> first
    | left; decide +revert
    | right; revert hk; simp only [Prod.mk.injEq, true_and]; decide +revert
  change (kind x + kind y + kind z) *
    (kind x * (x.2 + 1) + kind y * (y.2 + 1) + kind z * (z.2 + 1)) * _ - _ = _
  rcases hr with hr | hr
  · linear_combination d1 h1 x y z * hr
  · simp [hr]

theorem h3sum (x y z w : L) (hx : good {x,y,z,w}) :
    h3 x y z w + h3 (rot x) (rot y) (rot z) (rot w) +
      h3 (rot (rot x)) (rot (rot y)) (rot (rot z)) (rot (rot w)) = d2 h2 x y z w := by
  have aux (a b c d : L) (hg : good {a,b,c,d}) :
      d2 h2 (rot a) (rot b) (rot c) (rot d) = d2 h2 a b c d := by
    have m (u v t : L) (hs : ({u,v,t} : Finset L) ⊆ {a,b,c,d}) :=
      sub_eq_iff_eq_add.mp (mixed u v t (fun i ↦
        (hg i).imp fun _ h h' ↦ h (hs h')))
    unfold d2
    rw [m b c d (by simp), m a c d (by simp), m a b d (by simp), m a b c (by simp)]
    unfold d1
    ring
  have hx' : good {rot x,rot y,rot z,rot w} := by
    intro i
    obtain ⟨a,ha⟩ := hx i
    refine ⟨a+1, ?_⟩
    rcases x with ⟨_,_⟩
    rcases y with ⟨_,_⟩
    rcases z with ⟨_,_⟩
    rcases w with ⟨_,_⟩
    simpa [rot] using ha
  unfold h3
  rw [aux _ _ _ _ hx', aux _ _ _ _ hx]
  have hn : ∀ a b c d : K, -((a+b+c+d)^2) - ((a+1+(b+1)+(c+1)+(d+1))^2) -
      ((a+1+1+(b+1+1)+(c+1+1)+(d+1+1))^2) = 1 := by decide +kernel
  simp only [rot]
  linear_combination d2 h2 x y z w * hn x.2 y.2 z.2 w.2

theorem swap21 (a b c : L) : h2 b a c = -h2 a b c := by
  unfold h2 d1 h1
  ring
theorem swap22 (a b c : L) : h2 a c b = -h2 a b c := by
  unfold h2 d1 h1
  ring
theorem swap31 (a b c d : L) : h3 b a c d = -h3 a b c d := by
  unfold h3 d2
  rw [swap21 a b d,swap21 a b c]
  ring
theorem swap32 (a b c d : L) : h3 a c b d = -h3 a b c d := by
  unfold h3 d2
  rw [swap21 b c d,swap22 a b c]
  ring
theorem swap33 (a b c d : L) : h3 a b d c = -h3 a b c d := by
  unfold h3 d2
  rw [swap22 b c d,swap22 a c d]
  ring

theorem noTwo (a : K) (e : a = -a) : a = 0 := by
  revert a
  decide +kernel

theorem dup21 (a b : L) : h2 a a b = 0 := noTwo _ (swap21 a a b)
theorem dup22 (a b : L) : h2 a b b = 0 := noTwo _ (swap22 a b b)
theorem dup23 (a b : L) : h2 a b a = 0 := by rw [swap22 a a b, dup21, neg_zero]
theorem dup31 (a b c : L) : h3 a a b c = 0 := noTwo _ (swap31 a a b c)
theorem dup32 (a b c : L) : h3 a b b c = 0 := noTwo _ (swap32 a b b c)
theorem dup33 (a b c : L) : h3 a b c c = 0 := noTwo _ (swap33 a b c c)
theorem dup34 (a b c : L) : h3 a b a c = 0 := by rw [swap32 a a b c, dup31, neg_zero]
theorem dup35 (a b c : L) : h3 a b c b = 0 := by rw [swap33 a b b c, dup32, neg_zero]
theorem dup36 (a b c : L) : h3 a b c a = 0 := by rw [swap33 a b a c, dup34, neg_zero]

theorem good_card (s : Finset L) (h : good s) : s.card ≤ 4 := by
  obtain ⟨a,ha⟩ := h true
  obtain ⟨b,hb⟩ := h false
  have hc := card_le_univ (insert (true, a) (insert (false,b) s))
  rw [card_insert_of_notMem (by simp [ha]),card_insert_of_notMem hb] at hc
  have ht : Fintype.card L = 6 := by decide
  omega

theorem closed3 (a b c d e : L) (h : good {a,b,c,d,e}) : d3 h3 a b c d e = 0 := by
  have hc := good_card _ h
  unfold d3
  by_cases h01 : a = b
  · subst b
    simp only [dup31]
    abel
  by_cases h02 : a = c
  · subst c
    simp only [dup31, dup34]
    rw [swap31 a b d e]
    abel
  by_cases h03 : a = d
  · subst d
    simp only [dup34, dup36]
    rw [swap32 b a c e, swap31 a b c e]
    abel
  by_cases h04 : a = e
  · subst e
    simp only [dup36]
    rw [swap33 b c a d, swap32 b a c d, swap31 a b c d]
    abel
  by_cases h12 : b = c
  · subst c
    simp only [dup31, dup32]
    abel
  by_cases h13 : b = d
  · subst d
    simp only [dup34, dup32, dup35]
    rw [swap32 a b c e]
    abel
  by_cases h14 : b = e
  · subst e
    simp only [dup36, dup35]
    rw [swap33 a c b d, swap32 a b c d]
    abel
  by_cases h23 : c = d
  · subst d
    simp only [dup32, dup33]
    abel
  by_cases h24 : c = e
  · subst e
    simp only [dup35, dup33]
    rw [swap33 a b c d]
    abel
  by_cases h34 : d = e
  · subst e
    simp only [dup33]
    abel
  simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34] at hc

abbrev Trace (X : Type) := ℕ → X
def p1 {X : Type} (n : ℕ) (f : X → X → K) (x : Trace X) :=
  ∑ i ∈ range n, f (x i) (x (i+1))

def p2 {X : Type} (n : ℕ) (f : X → X → X → K) (x y : Trace X) :=
  ∑ i ∈ range n, (f (x i) (x (i+1)) (y (i+1)) - f (x i) (y i) (y (i+1)))

def p3 {X : Type} (n : ℕ) (f : X → X → X → X → K) (x y z : Trace X) :=
  ∑ i ∈ range n, (f (x i) (x (i+1)) (y (i+1)) (z (i+1)) -
    f (x i) (y i) (y (i+1)) (z (i+1)) + f (x i) (y i) (z i) (z (i+1)))

theorem prism1 {X : Type} (n : ℕ) (f : X → X → K) (x y : Trace X) :
    p2 n (d1 f) x y = f (x n) (y n) - f (x 0) (y 0) - (p1 n f y - p1 n f x) := by
  unfold p2 p1 d1
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    rw [ih]
    abel

theorem prism2 {X : Type} (n : ℕ) (f : X → X → X → K) (x y z : Trace X) :
    p3 n (d2 f) x y z =
      f (x n) (y n) (z n) - f (x 0) (y 0) (z 0) - d1 (p2 n f) x y z := by
  unfold p3 d1 p2 d2
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    rw [ih]
    abel

abbrev Row := Trace L
abbrev Sheet := Trace Row
abbrev Block := Trace Sheet

def ok (s : Bool → K) (x : L) := x.2 ≠ s x.1

theorem good3 {s : Bool → K} {a b c : L} (ha : ok s a) (hb : ok s b) (hc : ok s c) :
    good {a,b,c} := by
  intro i
  refine ⟨s i, ?_⟩
  simp only [mem_insert, mem_singleton]
  rintro (rfl | rfl | rfl) <;> simp [ok] at *

theorem good4 {s : Bool → K} {a b c d : L} (ha : ok s a) (hb : ok s b) (hc : ok s c)
    (hd : ok s d) : good {a,b,c,d} := by
  intro i
  refine ⟨s i, ?_⟩
  simp only [mem_insert, mem_singleton]
  rintro (rfl | rfl | rfl | rfl) <;> simp [ok] at *

theorem good5 {s : Bool → K} {a b c d e : L} (ha : ok s a) (hb : ok s b) (hc : ok s c)
    (hd : ok s d) (he : ok s e) : good {a,b,c,d,e} := by
  intro i
  refine ⟨s i, ?_⟩
  simp only [mem_insert, mem_singleton]
  rintro (rfl | rfl | rfl | rfl | rfl) <;> simp [ok] at *

def nearRow (s : Bool → K) (i : ℕ) (x : Row) := ok s (x i) ∧ ok s (x (i+1))
def nearSheet (s : Bool → K) (i j : ℕ) (x : Sheet) :=
  nearRow s i (x j) ∧ nearRow s i (x (j+1))
def nearBlock (s : Bool → K) (i j k : ℕ) (x : Block) :=
  nearSheet s i j (x k) ∧ nearSheet s i j (x (k+1))

def row3 (n : ℕ) := p3 (3*n) h3
def sheet3 (n : ℕ) := p2 n (row3 n)
def index (n : ℕ) := p1 (3*n) (sheet3 n)

theorem row_closed (m : ℕ) (x y z w : Row)
    (hs : ∀ i < m, ∃ s, nearRow s i x ∧ nearRow s i y ∧ nearRow s i z ∧ nearRow s i w) :
    d2 (p3 m h3) x y z w =
      h3 (x m) (y m) (z m) (w m) - h3 (x 0) (y 0) (z 0) (w 0) := by
  unfold d2 p3
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨s,hx,hy,hz,hw⟩ := hs m (Nat.lt_succ_self _)
    have e0 := closed3 _ _ _ _ _ (good5 hx.1 hx.2 hy.2 hz.2 hw.2)
    have e1 := closed3 _ _ _ _ _ (good5 hx.1 hy.1 hy.2 hz.2 hw.2)
    have e2 := closed3 _ _ _ _ _ (good5 hx.1 hy.1 hz.1 hz.2 hw.2)
    have e3 := closed3 _ _ _ _ _ (good5 hx.1 hy.1 hz.1 hw.1 hw.2)
    specialize ih (fun i hi ↦ hs i (Nat.lt_succ_of_lt hi))
    unfold d3 at e0 e1 e2 e3
    simp only [sum_range_succ]
    linear_combination ih - e0 + e1 - e2 + e3

def boundary (n : ℕ) (x : Sheet) : Prop :=
  (∀ j, x j (3*n) = x j 0) ∧ (∀ i, x n i = x n 0)

theorem sheet_closed (n : ℕ) (x y z : Sheet) (hx : boundary n x) (hy : boundary n y)
    (hz : boundary n z)
    (hs : ∀ j < n, ∀ i < 3*n, ∃ s, nearSheet s i j x ∧ nearSheet s i j y ∧ nearSheet s i j z) :
    d1 (sheet3 n) x y z = - row3 n (x 0) (y 0) (z 0) := by
  have hn : row3 n (x n) (y n) (z n) = 0 := by
    unfold row3 p3
    apply sum_eq_zero
    intro i _
    rw [hx.2 i,hx.2 (i+1),hy.2 i,hy.2 (i+1),hz.2 i,hz.2 (i+1),dup31,dup32,dup33]
    abel
  have he : p3 n (d2 (row3 n)) x y z = 0 := by
    apply sum_eq_zero
    intro j hj
    specialize hs j (mem_range.mp hj)
    unfold row3
    rw [row_closed _ _ _ _ _ (fun i hi ↦ (hs i hi).imp fun s h ↦
        ⟨h.1.1,h.1.2,h.2.1.2,h.2.2.2⟩),
      row_closed _ _ _ _ _ (fun i hi ↦ (hs i hi).imp fun s h ↦
        ⟨h.1.1,h.2.1.1,h.2.1.2,h.2.2.2⟩),
      row_closed _ _ _ _ _ (fun i hi ↦ (hs i hi).imp fun s h ↦
        ⟨h.1.1,h.2.1.1,h.2.2.1,h.2.2.2⟩)]
    simp only [hx.1,hy.1,hz.1,sub_self,add_zero]
  rw [prism2,hn] at he
  unfold sheet3
  linear_combination -he

def properBlock (n : ℕ) (x : Block) :=
  x (3*n) = x 0 ∧ (∀ k, boundary n (x k)) ∧ ∀ k i, x (k+1) 0 i = x k 0 (i+1)

def closeBlock (n : ℕ) (x y : Block) :=
  ∀ k < 3*n, ∀ j < n, ∀ i < 3*n, ∃ s, nearBlock s i j k x ∧ nearBlock s i j k y

theorem index_congr (n : ℕ) (x y : Block) (hx : properBlock n x) (hy : properBlock n y)
    (hs : closeBlock n x y) : index n x = index n y := by
  have he : p2 (3*n) (d1 (sheet3 n)) x y = 0 := by
    apply sum_eq_zero
    intro k hk
    specialize hs k (mem_range.mp hk)
    rw [sheet_closed _ _ _ _ (hx.2.1 k) (hx.2.1 (k+1)) (hy.2.1 (k+1))
      (fun j hj i hi ↦ (hs j hj i hi).imp fun _ h ↦ ⟨h.1.1,h.1.2,h.2.2⟩),
      sheet_closed _ _ _ _ (hx.2.1 k) (hy.2.1 k) (hy.2.1 (k+1))
      (fun j hj i hi ↦ (hs j hj i hi).imp fun _ h ↦ ⟨h.1.1,h.2.1,h.2.2⟩)]
    refine sub_eq_zero.mpr (congrArg Neg.neg ?_)
    unfold row3 p3
    apply sum_congr rfl
    intro i _
    rw [hx.2.2 k i,hy.2.2 k i]
    abel
  rw [prism1,hx.1,hy.1] at he
  unfold index
  linear_combination he

theorem split3 (n : ℕ) (f : ℕ → K) :
    (∑ i ∈ range (3*n), f i) =
    ∑ i ∈ range n, (f i + f (i+n) + f (i+n+n)) := by
  rw [show 3*n = n+n+n by omega,sum_range_add,sum_range_add,sum_add_distrib,sum_add_distrib]
  simp only [add_assoc,add_comm,add_left_comm]

theorem index_fixed (n : ℕ) (x : Block) (h : ∀ k, x (k+n) = x k) : index n x = 0 := by
  unfold index p1
  rw [split3]
  apply sum_eq_zero
  intro i _
  simp only [show ∀ k, k+n+1 = k+1+n from fun k ↦ by omega, h]
  generalize sheet3 n (x i) (x (i+1)) = v
  linear_combination v * k3

def rr (x : Row) : Row := fun i ↦ rot (x i)
def rs (x : Sheet) : Sheet := fun j ↦ rr (x j)
def row2 (n : ℕ) := p2 (3*n) h2
def sheet2 (n : ℕ) := p1 n (row2 n)
def row1 (n : ℕ) := p1 (3*n) h1

theorem row_norm (n : ℕ) (x y z : Row)
    (hx : x (3*n) = x 0) (hy : y (3*n) = y 0) (hz : z (3*n) = z 0)
    (hs : ∀ i < 3*n, ∃ s, nearRow s i x ∧ nearRow s i y ∧ nearRow s i z) :
    row3 n x y z + row3 n (rr x) (rr y) (rr z) + row3 n (rr (rr x)) (rr (rr y)) (rr (rr z))
      = -d1 (row2 n) x y z := by
  have e := prism2 (3*n) h2 x y z
  rw [hx,hy,hz,sub_self,zero_sub] at e
  unfold row2
  rw [← e]
  unfold row3 p3 rr
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨s,ha,hb,hc⟩ := hs i (mem_range.mp hi)
  linear_combination h3sum _ _ _ _ (good4 ha.1 ha.2 hb.2 hc.2) -
    h3sum _ _ _ _ (good4 ha.1 hb.1 hb.2 hc.2) + h3sum _ _ _ _ (good4 ha.1 hb.1 hc.1 hc.2)

theorem sheet_norm (n : ℕ) (x y : Sheet) (hx : boundary n x) (hy : boundary n y)
    (hl : ∀ i, y 0 i = x 0 (i+1))
    (hs : ∀ j < n, ∀ i < 3*n, ∃ s, nearSheet s i j x ∧ nearSheet s i j y) :
    sheet3 n x y + sheet3 n (rs x) (rs y) + sheet3 n (rs (rs x)) (rs (rs y))
      = sheet2 n y - sheet2 n x := by
  have en : row2 n (x n) (y n) = 0 := by
    unfold row2 p2
    apply sum_eq_zero
    intro i _
    rw [hx.2 i,hx.2 (i+1),hy.2 i,hy.2 (i+1),dup21,dup22,sub_zero]
  have ez : row2 n (x 0) (y 0) = 0 := by
    unfold row2 p2
    apply sum_eq_zero
    intro i _
    rw [hl i,sub_self]
  have e := prism1 n (row2 n) x y
  rw [en,ez,sub_self,zero_sub] at e
  unfold sheet2
  rw [neg_eq_iff_eq_neg.mp e.symm]
  unfold sheet3 p2 rs
  rw [← sum_add_distrib,← sum_add_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  specialize hs j (mem_range.mp hj)
  linear_combination row_norm _ _ _ _ (hx.1 j) (hx.1 (j+1)) (hy.1 (j+1))
    (fun i hi ↦ (hs i hi).imp fun _ h ↦ ⟨h.1.1,h.1.2,h.2.2⟩) -
    row_norm _ _ _ _ (hx.1 j) (hy.1 j) (hy.1 (j+1))
    (fun i hi ↦ (hs i hi).imp fun _ h ↦ ⟨h.1.1,h.2.1,h.2.2⟩)

theorem row_diff (n : ℕ) (x y : Row) (hx : x (3*n) = x 0) (hy : y (3*n) = y 0)
    (hs : ∀ i < 3*n, ∃ s, nearRow s i x ∧ nearRow s i y) :
    row2 n (rr x) (rr y) - row2 n x y = row1 n x - row1 n y := by
  have e := prism1 (3*n) h1 x y
  rw [hx,hy,sub_self,zero_sub,neg_sub] at e
  unfold row1
  rw [← e]
  unfold row2 p2 rr
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨s,ha,hb⟩ := hs i (mem_range.mp hi)
  linear_combination mixed _ _ _ (good3 ha.1 ha.2 hb.2) - mixed _ _ _ (good3 ha.1 hb.1 hb.2)

theorem sheet_diff (n : ℕ) (x : Sheet) (hx : boundary n x)
    (hs : ∀ j < n, ∀ i < 3*n, ∃ s, nearSheet s i j x) :
    sheet2 n (rs x) - sheet2 n x = row1 n (x 0) := by
  have en : row1 n (x n) = 0 := by
    unfold row1 p1
    apply sum_eq_zero
    intro i _
    rw [hx.2 i,hx.2 (i+1)]
    unfold h1
    ring
  unfold sheet2 p1 rs
  rw [← sum_sub_distrib]
  calc
    _ = ∑ j ∈ range n, (row1 n (x j) - row1 n (x (j+1))) := by
      apply sum_congr rfl
      intro j hj
      exact row_diff n _ _ (hx.1 _) (hx.1 _) (hs j (mem_range.mp hj))
    _ = _ := by rw [sum_range_sub' (fun j ↦ row1 n (x j)),en,sub_zero]

theorem row_base (n : ℕ) (x : Row) (h : ∀ i, x (i+n) = rot (x i)) :
    row1 n x = 1 := by
  unfold row1 p1
  rw [split3]
  calc
    _ = ∑ i ∈ range n, ((x (i+1)).2 - (x i).2) := by
      apply sum_congr rfl
      intro i _
      simp only [show ∀ k, k+n+1 = k+1+n from fun k ↦ by omega, h]
      apply h1sum
    _ = _ := by
      rw [sum_range_sub (fun i ↦ (x i).2), show x n = rot (x 0) by simpa using h 0]
      simp [rot]

theorem index_free (n : ℕ) (hn : 0 < n) (x : Block) (hx : properBlock n x)
    (hs : closeBlock n x x) (h : ∀ k, x (k+n) = rs (x k)) : index n x = 1 := by
  have e : ∀ i, x 0 0 (i+n) = rot (x 0 0 i) := by
    have ht (k i : ℕ) : x k 0 i = x 0 0 (i+k) := by
      induction k generalizing i with
      | zero => rfl
      | succ k ih =>
        rw [hx.2.2,ih,show i+1+k=i+k.succ by omega]
    intro i
    rw [← ht,show x n = rs (x 0) by simpa using h 0]
    rfl
  unfold index p1
  rw [split3]
  calc
    _ = ∑ k ∈ range n, (sheet2 n (x (k+1)) - sheet2 n (x k)) := by
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      simp only [show ∀ j, j+n+1 = j+1+n from fun j ↦ by omega,h]
      exact sheet_norm n _ _ (hx.2.1 _) (hx.2.1 _) (hx.2.2 _)
        (fun j hj i hi ↦ (hs k (by omega) j hj i hi).imp fun _ h' ↦ h'.1)
    _ = _ := by
      rw [sum_range_sub (fun k ↦ sheet2 n (x k)),show x n = rs (x 0) by simpa using h 0]
      exact (sheet_diff n _ (hx.2.1 0)
        (fun j hj i hi ↦ (hs 0 (by omega) j hj i hi).imp fun _ h' ↦ h'.1.1)).trans
          (row_base n _ e)

theorem no_grid (n : ℕ) (hn : 0 < n) (x : ℕ → Block) (hx : ∀ t, properBlock n (x t))
    (hs : ∀ t < n, closeBlock n (x t) (x (t+1)))
    (hf : ∀ k, x 0 (k+n) = rs (x 0 k)) (hi : ∀ k, x n (k+n) = x n k) : False := by
  have same (t : ℕ) (ht : t ≤ n) : index n (x t) = index n (x 0) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      exact (index_congr n _ _ (hx t) (hx _) (hs t ht)).symm.trans (ih (by omega))
  have es : closeBlock n (x 0) (x 0) := fun k hk j hj i hi ↦
    (hs 0 hn k hk j hj i hi).imp fun _ a ↦ ⟨a.1,a.1⟩
  have hh := same n le_rfl
  rw [index_fixed n _ hi,index_free n hn _ (hx 0) es hf] at hh
  exact zero_ne_one hh

noncomputable section
open scoped Real ComplexConjugate
def turn (a : ℝ) : Circle := Circle.exp (2 * π * a / 3)
def root := turn 1
def ζ := (root : ℂ)
theorem ctTurn : Continuous turn := by
  unfold turn
  fun_prop

theorem turn_add (a b : ℝ) : turn (a+b) = turn a * turn b := by
  unfold turn
  rw [← Circle.exp_add]
  congr 1
  ring

theorem turn_zero : turn 0 = 1 := by simp [turn]
theorem turn_three : turn 3 = 1 := by
  rw [turn,show 2 * π * 3 / 3 = 2 * π by ring, Circle.exp_two_pi]

theorem prim : IsPrimitiveRoot ζ 3 := by
  convert Complex.isPrimitiveRoot_exp 3 (by decide) using 1
  unfold ζ root turn
  rw [Circle.coe_exp]
  push_cast
  congr 1
  ring1

theorem cube : ζ^3 = 1 := prim.pow_eq_one
theorem tri : ζ^2 + ζ + 1 = 0 := by
  apply (mul_eq_zero.mp (show (ζ^2 + ζ + 1) * (ζ-1) = 0 by
    linear_combination cube)).resolve_right
  exact sub_ne_zero.mpr (prim.ne_one (by decide))

theorem normζ : ‖ζ‖ = 1 := Circle.norm_coe _
theorem conjζ : star ζ = ζ^2 := by
  apply mul_left_cancel₀ (show ζ ≠ 0 from Circle.coe_ne_zero _)
  rw [show ζ * ζ^2 = ζ^3 by ring,cube]
  change ζ * conj ζ = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,normζ]
  simp

theorem imζ : ζ.im ≠ 0 := by
  intro h
  have a := congrArg Complex.re tri
  simp [pow_two,h] at a
  nlinarith [sq_nonneg (ζ.re + 1/2)]

def sector (z : ℂ) : K :=
  if 0 < z.re ∧ (ζ*z).re ≤ 0 then 0 else
  if 0 < (ζ^2*z).re ∧ z.re ≤ 0 then 1 else 2

def score (k : K) (z : ℂ) : ℝ :=
  if k = 0 then z.re else if k = 1 then (ζ^2*z).re else (ζ*z).re

theorem signs {z : ℂ} (hz : z ≠ 0) :
    z.re + (ζ*z).re + (ζ^2*z).re = 0 ∧ (z.re ≠ 0 ∨ (ζ*z).re ≠ 0) := by
  constructor
  · rw [← Complex.add_re,← Complex.add_re,show z + ζ*z + ζ^2*z = (ζ^2+ζ+1)*z by ring,tri]
    simp
  · by_contra! h
    have hn := h.2
    rw [Complex.mul_re, h.1, mul_zero,zero_sub, neg_eq_zero] at hn
    exact hz (Complex.ext h.1 ((mul_eq_zero.mp hn).resolve_left imζ))

theorem sector_rot {z : ℂ} (hz : z ≠ 0) : sector (ζ*z) = sector z + 1 := by
  have ⟨hs,hne⟩ := signs hz
  unfold sector
  rw [show ζ*(ζ*z) = ζ^2*z by ring,show ζ^2*(ζ*z) = z by rw [← mul_assoc,
    show ζ^2*ζ=ζ^3 by ring,cube,one_mul]]
  split_ifs <;> first | decide | (rcases hne with h | h <;> grind)

theorem sector_pos {z : ℂ} (hz : z ≠ 0) : 0 < score (sector z) z := by
  have ⟨hs,hne⟩ := signs hz
  unfold sector
  split_ifs
  · change 0 < z.re; grind
  · change 0 < (ζ^2*z).re; grind
  · change 0 < (ζ*z).re; grind

def side (v : ℂ × ℂ) : Bool := decide (‖v.2‖ ≤ ‖v.1‖)
def pick (v : ℂ × ℂ) (b : Bool) : ℂ := if b then v.1 else v.2
def tag (v : ℂ × ℂ) : L := (side v,sector (pick v (side v)))
def twist (v : ℂ × ℂ) : ℂ × ℂ := (ζ*v.1,ζ*v.2)

theorem pick_max (v : ℂ × ℂ) (b : Bool) : ‖pick v b‖ ≤ ‖pick v (side v)‖ := by
  unfold pick side
  cases b <;> simp <;> split <;> grind

theorem pick_ne {v : ℂ × ℂ} (hv : v ≠ 0) : pick v (side v) ≠ 0 := by
  intro h
  have h1 := pick_max v true
  have h2 := pick_max v false
  rw [h] at h1 h2
  simp [pick] at h1 h2
  exact hv (Prod.ext h1 h2)

theorem tag_rot {v : ℂ × ℂ} (hv : v ≠ 0) : tag (twist v) = rot (tag v) := by
  have hs : side (twist v) = side v := by simp [side,twist,normζ]
  have hp (b : Bool) : pick (twist v) b = ζ * pick v b := by cases b <;> rfl
  unfold rot tag
  rw [hs,hp,sector_rot (pick_ne hv)]

def avoids (b : Bool) (k : K) : Set (ℂ × ℂ) :=
  {v | score k (pick v b) < 0 ∨ ‖pick v b‖ < ‖pick v (!b)‖}

theorem ctPick (b : Bool) : Continuous (fun v ↦ pick v b) := by
  cases b <;> simp [pick] <;> fun_prop

theorem open_avoids (b : Bool) (k : K) : IsOpen (avoids b k) := by
  have hc : Continuous (score k) := by
    unfold score
    by_cases h : k = 0 <;> by_cases h' : k = 1 <;> simp [h,h'] <;> fun_prop
  exact (isOpen_lt (hc.comp (ctPick b)) continuous_const).union
    (isOpen_lt (ctPick b).norm (ctPick (!b)).norm)

theorem exists_avoid {v : ℂ × ℂ} (hv : v ≠ 0) (b : Bool) : ∃ k, v ∈ avoids b k := by
  by_cases h : pick v b = 0
  · refine ⟨0,Or.inr ?_⟩
    rw [h,norm_zero,norm_pos_iff]
    intro h'
    cases b <;> simp [pick] at h h' <;> exact hv (Prod.ext (by assumption) (by assumption))
  have ⟨hs,hne⟩ := signs h
  by_contra! hc
  have a := hc 0
  have e := hc 1
  have d := hc 2
  change ¬ ((pick v b).re < 0 ∨ _) at a
  change ¬ ((ζ^2*pick v b).re < 0 ∨ _) at e
  change ¬ ((ζ*pick v b).re < 0 ∨ _) at d
  grind

theorem safe_tag {v : ℂ × ℂ} (hv : v ≠ 0) (s : Bool → K)
    (h : ∀ b, v ∈ avoids b (s b)) : ok s (tag v) := by
  change sector (pick v (side v)) ≠ s (side v)
  intro he
  specialize h (side v)
  rw [← he] at h
  exact h.elim (not_lt_of_ge (sector_pos (pick_ne hv)).le)
    (not_lt_of_ge (pick_max v _))

abbrev Spin := {v : ℂ × ℂ // ‖v.1‖^2 + ‖v.2‖^2 = 1}

def point (r : J) (a b : Circle) : Spin :=
  ⟨(↑(Real.sqrt (1-r.val)) * (a : ℂ), ↑(Real.sqrt r.val) * (b : ℂ)), by
    simp only [norm_mul,Complex.norm_real, Real.norm_eq_abs,sq_abs,Circle.norm_coe,
      mul_one,Real.sq_sqrt (sub_nonneg.mpr r.property.2),Real.sq_sqrt r.property.1, sub_add_cancel]⟩

theorem ctPoint : Continuous (fun p : J × Circle × Circle ↦ point p.1 p.2.1 p.2.2) := by
  unfold point Spin
  fun_prop

def spin (x : Spin) : Spin :=
  ⟨twist x.val, by simpa [twist,norm_mul,normζ] using x.property⟩

def clampJ (a : ℝ) : J := Set.projIcc 0 1 zero_le_one a
theorem ctClamp : Continuous clampJ := continuous_projIcc (h := zero_le_one)
theorem cl_zero : clampJ 0 = 0 := by ext; simp [clampJ]
theorem cl_one : clampJ 1 = 1 := by ext; simp [clampJ]

abbrev Box := ℝ × ℝ × ℝ × ℝ
def gridPoint (v : Box) : J × Spin :=
  (clampJ v.1,point (clampJ v.2.2.1) (turn (v.2.2.2 + v.2.1)) (turn v.2.1))
theorem ctGrid : Continuous gridPoint := by
  exact (ctClamp.comp continuous_fst).prodMk (ctPoint.comp
    ((ctClamp.comp (by fun_prop : Continuous (fun v : Box ↦ v.2.2.1))).prodMk
      ((ctTurn.comp (by fun_prop : Continuous (fun v : Box ↦ v.2.2.2 + v.2.1))).prodMk
        (ctTurn.comp (by fun_prop : Continuous (fun v : Box ↦ v.2.1))))))

def gpos (n t k j i : ℕ) : Box := (t / (n : ℝ), k / (n : ℝ), j / (n : ℝ), i / (n : ℝ))

theorem gpos_close (n : ℕ) (hn : 0 < n) (δ : ℝ) (hd : 1 / (n : ℝ) < δ)
    (t k j i : ℕ) (u v w z : ℕ)
    (ht : u = t ∨ u = t+1) (hk : v = k ∨ v = k+1)
    (hj : w = j ∨ w = j+1) (hi : z = i ∨ z = i+1) :
    gpos n u v w z ∈ Metric.ball (gpos n t k j i) δ := by
  have hl (a b : ℕ) (hab : a = b ∨ a = b+1) : dist (a/(n:ℝ)) (b/(n:ℝ)) < δ := by
    rcases hab with rfl | rfl
    · rw [dist_self]
      exact lt_trans (by positivity) hd
    · rw [Real.dist_eq,← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_of_pos (by positivity)]
      exact hd
  simp only [Metric.mem_ball,gpos,Prod.dist_eq,max_lt_iff]
  exact ⟨hl _ _ ht,hl _ _ hk,hl _ _ hj,hl _ _ hi⟩

def sample (n : ℕ) (f : J × Spin → ℂ × ℂ) (t : ℕ) : Block :=
  fun k j i ↦ tag (f (gridPoint (gpos n t k j i)))

theorem regular_sample (n : ℕ) (hn : 0 < n) (f : J × Spin → ℂ × ℂ) (t : ℕ) :
    properBlock n (sample n f t) := by
  have h : (n : ℝ) ≠ 0 := by positivity
  have d3 : 3 * (n : ℝ) / n = 3 := by field_simp
  refine ⟨?_,fun k ↦ ⟨fun j ↦ ?_,fun i ↦ ?_⟩,fun k i ↦ ?_⟩
  · funext j i
    simp [sample,gridPoint,gpos,d3,turn_add,turn_zero,turn_three]
  · simp [sample,gridPoint,gpos,d3,turn_add,turn_three]
  · simp [sample,gridPoint,gpos,div_self h,cl_one,point]
  · have e : (i : ℝ) / n + ((k:ℝ)+1)/n = ((i:ℝ)+1)/n + (k:ℝ)/n := by ring
    simp [sample,gridPoint,gpos,cl_zero,point,e]

theorem add_turn (n : ℕ) (hn : 0 < n) (t k j i : ℕ) :
    gridPoint (gpos n t (k+n) j i) =
      ((gridPoint (gpos n t k j i)).1, spin (gridPoint (gpos n t k j i)).2) := by
  have h : (n : ℝ) ≠ 0 := by positivity
  have h1 : (↑(k+n) : ℝ)/n = k/(n:ℝ) + 1 := by rw [Nat.cast_add,add_div,div_self h]
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [gridPoint,gpos,h1,point,spin,twist,← add_assoc,turn_add,Circle.coe_mul,ζ,root]
  apply Prod.ext <;> simp only <;> ring

theorem no_deformation (f : J × Spin → ℂ × ℂ) (hc : Continuous f) (hz : ∀ v, f v ≠ 0)
    (h0 : ∀ u, f (0,spin u) = twist (f (0,u))) (h1 : ∀ u, f (1,spin u) = f (1,u)) :
    False := by
  let U (s : Bool → K) := ⋂ b, (f ∘ gridPoint) ⁻¹' avoids b (s b)
  have ho (s : Bool → K) : IsOpen (U s) :=
    isOpen_iInter_of_finite fun b ↦ (open_avoids b (s b)).preimage (hc.comp ctGrid)
  have hu : Metric.closedBall (0 : Box) 3 ⊆ ⋃ s, U s := by
    intro v _
    choose s hs using exists_avoid (hz (gridPoint v))
    exact Set.mem_iUnion.mpr ⟨s,Set.mem_iInter.mpr hs⟩
  obtain ⟨δ,hδ,H⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall _ _) ho hu
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  let n := m+1
  have hn : 0 < n := Nat.succ_pos _
  have hd : (1:ℝ)/n < δ := by simpa [n] using hm
  refine no_grid n hn (sample n f) (regular_sample n hn f) ?_ ?_ ?_
  · intro t ht k hk j hj i hi
    have hd3 (a : ℕ) (ha : a < 3*n) : dist ((a:ℝ) / n) 0 ≤ 3 := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
      exact_mod_cast ha.le
    have hb : gpos n t k j i ∈ Metric.closedBall (0 : Box) 3 := by
      simp only [Metric.mem_closedBall,gpos,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,max_le_iff]
      exact ⟨hd3 t (by omega),hd3 k hk,hd3 j (by omega),hd3 i hi⟩
    obtain ⟨s,hs⟩ := H _ hb
    refine ⟨s,?_⟩
    have unit (u v w z : ℕ) (hu' : u = t ∨ u = t+1) (hv : v = k ∨ v = k+1)
        (hw : w = j ∨ w = j+1) (hz' : z = i ∨ z = i+1) :
        ok s (sample n f u v w z) :=
      safe_tag (hz _) s (fun b ↦ (Set.mem_iInter.mp (hs (gpos_close n hn δ hd t k j i u v w z hu' hv hw hz'))) b)
    unfold nearBlock nearSheet nearRow
    repeat' apply And.intro
    all_goals apply unit <;> first | exact Or.inl rfl | exact Or.inr rfl
  · intro k
    funext j i
    unfold sample rs rr
    rw [add_turn _ hn]
    have ei : (gridPoint (gpos n 0 k j i)).1 = 0 := by simp [gridPoint,gpos,cl_zero]
    rw [ei,h0,tag_rot (hz _)]
    rw [← ei]
  · intro k
    funext j i
    unfold sample
    rw [add_turn _ hn]
    have ei : (gridPoint (gpos n n k j i)).1 = 1 := by
      simp [gridPoint,gpos,cl_one]
    rw [ei,h1]
    congr 2
    exact (Prod.ext ei.symm rfl)
end
end WeylObstruction

-- The weight of a family of lines over a cylinder with both end circles collapsed
-- is the winding of a section at the second end when constant at the first.
-- The determinant forces the three weights of independent lines to sum to zero.
noncomputable section
open scoped Real ComplexConjugate
open OMA.S_mo_364015
namespace WeylObstruction

def HasLog {X : Type} [TopologicalSpace X] (f : X → ℂ) : Prop :=
  ∃ l : X → ℂ, Continuous l ∧ ∀ x, Complex.exp (l x) = f x

theorem log_const {X : Type} [TopologicalSpace X] {c : ℂ} (hc : c ≠ 0) :
    HasLog (fun _ : X ↦ c) :=
  ⟨_,continuous_const,fun _ ↦ Complex.exp_log hc⟩

theorem log_move {X : Type} [TopologicalSpace X] (f : J × X → ℂ)
    (hf : Continuous f) (hn : ∀ p, f p ≠ 0) (h : HasLog (fun x ↦ f (0,x))) : HasLog f := by
  obtain ⟨l,hl,he⟩ := h
  let F : C(J × X,{z : ℂ // z ≠ 0}) := ⟨fun p ↦ ⟨f p,hn p⟩,hf.subtype_mk _⟩
  let L : C(X,ℂ) := ⟨l,hl⟩
  have h0 : ∀ a, F (0,a) = (⟨Complex.exp (L a),Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    fun a ↦ Subtype.ext (he a).symm
  exact ⟨_,(Complex.isCoveringMap_exp.liftHomotopy F L h0).continuous,fun a ↦
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts F L h0) a)⟩

theorem log_end {X : Type} [TopologicalSpace X] (f : J × X → ℂ)
    (hf : Continuous f) (hn : ∀ p, f p ≠ 0) (h : HasLog (fun x ↦ f (0,x))) :
    HasLog (fun x ↦ f (1,x)) := by
  obtain ⟨l,hl,he⟩ := log_move f hf hn h
  exact ⟨_,hl.curry_right,fun x ↦ he (1,x)⟩

theorem exp_const {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → ℂ) (hf : Continuous f) (h : ∀ x, Complex.exp (f x) = 1) (x y : X) : f x = f y :=
  Complex.isCoveringMap_exp.const_of_comp hf
    (fun a b ↦ Subtype.ext ((h a).trans (h b).symm)) x y

def winds (f : Circle → ℂ) (m : ℤ) : Prop :=
  ∃ l : Circle → ℂ, Continuous l ∧ ∀ z : Circle, f z = (z:ℂ)^m * Complex.exp (l z)

theorem desc {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {e : X → Y} (he : Topology.IsQuotientMap e) {f : X → Z} (hf : Continuous f)
    (h : ∀ x y, e x = e y → f x = f y) :
    ∃ g : Y → Z, Continuous g ∧ ∀ x, g (e x) = f x := by
  choose u hu using he.surjective
  have eq (x : X) : f (u (e x)) = f x := h _ _ (hu _)
  exact ⟨fun y ↦ f (u y),he.continuous_iff.mpr (hf.congr (fun x ↦ (eq x).symm)),eq⟩

theorem exists_winds {f : Circle → ℂ} (hf : Continuous f) (hn : ∀ z, f z ≠ 0) :
    ∃ m, winds f m := by
  obtain ⟨l,hl,he⟩ := log_end (fun p : J × ℝ ↦ f (Circle.exp (p.1.val * p.2)))
    (by fun_prop) (fun _ ↦ hn _) (by simpa using log_const (X := ℝ) (hn 1))
  simp only [show (1 : J).val = 1 by rfl,one_mul] at he
  have hd (a : ℝ) : Complex.exp (l (a+2*π) - l a) = 1 := by
    rw [← Complex.exp_eq_exp_iff_exp_sub_eq_one,he,he,Circle.exp_add_two_pi]
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp (hd 0)
  let k (a : ℝ) := l a - (m:ℂ) * (a:ℂ) * Complex.I
  have hp : Function.Periodic k (2*π) := by
    intro a
    have h := (exp_const (fun a ↦ l (a+2*π) - l a) (by fun_prop) hd a 0).trans hm
    unfold k
    push_cast
    linear_combination h
  obtain ⟨g,hg,eg⟩ := desc
    (Circle.isCoveringMap_exp.isOpenMap.isQuotientMap Circle.exp.continuous Circle.exp_surjective)
    (show Continuous k by unfold k; fun_prop) (by
      intro a b h
      obtain ⟨r,rfl⟩ := Circle.exp_eq_exp.mp h
      exact hp.int_mul r b)
  refine ⟨m,g,hg,fun z ↦ ?_⟩
  obtain ⟨a,rfl⟩ := Circle.exp_surjective z
  rw [eg,← he a,Circle.coe_exp,← Complex.exp_int_mul,← Complex.exp_add]
  congr 1
  unfold k
  ring

theorem winds.zero {f : Circle → ℂ} (h : HasLog f) : winds f 0 := by
  obtain ⟨l,hl,he⟩ := h
  exact ⟨l,hl,fun z ↦ by simp [he]⟩

theorem winds.mul {f g : Circle → ℂ} {m n : ℤ} (h : winds f m) (h' : winds g n) :
    winds (fun z ↦ f z * g z) (m+n) := by
  obtain ⟨l,hl,he⟩ := h
  obtain ⟨k,hk,hk'⟩ := h'
  exact ⟨_,hl.add hk,fun z ↦ by
    dsimp only
    rw [Pi.add_apply,he,hk',Complex.exp_add,zpow_add₀ (Circle.coe_ne_zero _)]
    ring⟩

theorem winds.unique {f : Circle → ℂ} {m n : ℤ} (h : winds f m) (h' : winds f n) : m = n := by
  obtain ⟨l,hl,he⟩ := h
  obtain ⟨k,hk,hk'⟩ := h'
  let a (t : ℝ) := (m:ℂ) * (t * Complex.I) + l (Circle.exp t)
  let b (t : ℝ) := (n:ℂ) * (t * Complex.I) + k (Circle.exp t)
  have e (t : ℝ) : Complex.exp (a t - b t) = 1 := by
    rw [← Complex.exp_eq_exp_iff_exp_sub_eq_one]
    unfold a b
    rw [Complex.exp_add,Complex.exp_add,Complex.exp_int_mul,Complex.exp_int_mul,
      ← Circle.coe_exp,← he,← hk']
  have eq := exp_const _ (by unfold a b; fun_prop) e (2*π) 0
  unfold a b at eq
  rw [Circle.exp_two_pi,Circle.exp_zero] at eq
  push_cast at eq
  have ez : ((m:ℂ)-n)*(2*π*Complex.I)=0 := by linear_combination eq
  have hπ : (2*(π:ℂ)*Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp ez).resolve_right hπ)

theorem winds.of_ratio {f g : Circle → ℂ} {m n : ℤ} (hf : winds f m) (hg : winds g n)
    (hf0 : ∀ z, f z ≠ 0) (hl : HasLog (fun z ↦ g z / f z)) : m = n := by
  have e := hf.mul (winds.zero hl)
  simp only [add_zero,mul_div_cancel₀ _ (hf0 _)] at e
  exact e.unique hg

theorem winds_change {f g : Circle → ℂ} {m n : ℤ} (hf : winds f m) (hg : winds g n)
    (h : HasLog (fun z ↦ g z / f z)) : m = n := by
  apply winds.of_ratio hf hg _ h
  obtain ⟨l,hl,he⟩ := hf
  intro z
  rw [he]
  exact mul_ne_zero (zpow_ne_zero _ (Circle.coe_ne_zero _)) (Complex.exp_ne_zero _)

abbrev Cap := J × Circle → LineData
def weight (D : Cap) (m : ℤ) : Prop :=
  ∃ g : J × Circle → V, Continuous g ∧ (∀ p, OnLine (D p) (g p)) ∧
  (∀ z, g (0,z) = g (0,1)) ∧ winds (fun z ↦ ratio (g (1,1)) (g (1,z))) m

theorem ratio_comp {D : LineData} {a b c : V} (ha : OnLine D a) (hb : OnLine D b)
    (hc : OnLine D c) : ratio a c = ratio b c * ratio a b := by
  apply smul_left_injective ℂ ha.1
  dsimp only
  rw [mul_smul,← (ha.rel hb).2,← (ha.rel hc).2,← (hb.rel hc).2]

theorem weight_unique {D : Cap} (hd : ∀ z, D (1,z) = D (1,1)) {m n : ℤ}
    (h : weight D m) (h' : weight D n) : m = n := by
  obtain ⟨f,hf,hv,h0,hw⟩ := h
  obtain ⟨g,hg,hu,h0',hw'⟩ := h'
  have H : HasLog (fun z ↦ ratio (f (1,z)) (g (1,z))) := by
    apply log_end (fun p ↦ ratio (f p) (g p)) (ctRatio hf hg (fun p ↦ (hv p).1))
      (fun p ↦ ((hv p).rel (hu p)).1)
    simpa only [h0,h0'] using log_const (X := Circle) ((hv (0,1)).rel (hu (0,1))).1
  have ha (z) : OnLine (D (1,1)) (f (1,z)) := hd z ▸ hv (1,z)
  have hb (z) : OnLine (D (1,1)) (g (1,z)) := hd z ▸ hu (1,z)
  have hfa := ha 1
  have hgb := hb 1
  have hh := (winds.zero H).mul hw
  have ht := hw'.mul (winds.zero (log_const (X := Circle) (hfa.rel hgb).1))
  have he : winds (fun z ↦ ratio (f (1,1)) (g (1,z))) m := by
    simpa only [← ratio_comp hfa (ha _) (hb _),zero_add] using hh
  have he' : winds (fun z ↦ ratio (f (1,1)) (g (1,z))) n := by
    simpa only [← ratio_comp hfa hgb (hb _),add_zero] using ht
  exact he.unique he'

abbrev Disc := J × J × Circle
def panel (D : Disc → LineData) (r : J) : Cap := fun p ↦ D (p.1,r,p.2)
def faces (D : Disc → LineData) :=
  (∀ r z, D (0,r,z) = D (0,r,1)) ∧
    (∀ z, D (1,0,z) = D (1,0,1)) ∧ (∀ z, D (1,1,z) = D (1,1,1))

theorem square_lift (D : Disc → LineData) (hd : Continuous D)
    (hv : ∀ p, ∃ w, OnLine (D p) w) (hz : ∀ r z, D (0,r,z) = D (0,r,1)) :
    ∃ g : Disc → V, Continuous g ∧ (∀ p, OnLine (D p) (g p)) ∧
      (∀ r z, g (0,r,z) = g (0,r,1)) := by
  obtain ⟨v,hv0⟩ := hv (0,0,1)
  obtain ⟨g,hg,hg',heq⟩ := move_line
    (fun p : J × Disc ↦ D (p.1*p.2.1,p.1*p.2.2.1,p.2.2.2))
    (by fun_prop) (fun _ ↦ hv _) (fun _ ↦ v) continuous_const
    (fun x ↦ by simpa [hz] using hv0)
  simp only [one_mul] at hg'
  exact ⟨g,hg,hg',fun r z ↦ heq _ _ rfl (fun t ↦ by simp [hz])⟩

theorem end_winds (D : Cap) (g : J × Circle → V) (hg : Continuous g)
    (hu : ∀ p, OnLine (D p) (g p)) (he : ∀ z, D (1,z) = D (1,1)) :
    ∃ m, winds (fun z ↦ ratio (g (1,1)) (g (1,z))) m := by
  apply exists_winds (ctRatio continuous_const hg.curry_right (fun _ ↦ (hu (1,1)).1))
  exact fun z ↦ ((hu (1,1)).rel (he z ▸ hu (1,z))).1

theorem compare_panels (D : Disc → LineData) (hd : Continuous D)
    (hv : ∀ p, ∃ w, OnLine (D p) w) (hz : ∀ r z, D (0,r,z) = D (0,r,1))
    (he : ∀ r z, D (1,r,z) = D (1,r,1)) {m n : ℤ}
    (ha : weight (panel D 0) m) (hb : weight (panel D 1) n) : m = n := by
  obtain ⟨g,hg,hv',hg0⟩ := square_lift D hd hv hz
  let f (p : J × Circle) := ratio (g (1,p.1,1)) (g (1,p.1,p.2))
  have hn (p : J × Circle) : f p ≠ 0 := ((hv' (1,p.1,1)).rel
    (he p.1 p.2 ▸ hv' (1,p.1,p.2))).1
  have hf : Continuous f := ctRatio (by fun_prop) (by fun_prop) (fun _ ↦ (hv' _).1)
  obtain ⟨a,wa⟩ := exists_winds (hf.curry_right (x := 0)) (fun z ↦ hn (0,z))
  obtain ⟨b,wb⟩ := exists_winds (hf.curry_right (x := 1)) (fun z ↦ hn (1,z))
  have ww (r : J) (u : ℤ) (w : winds (fun z ↦ f (r,z)) u) : weight (panel D r) u :=
    ⟨fun p ↦ g (p.1,r,p.2),by fun_prop, fun p ↦ hv' _,hg0 r,w⟩
  rw [weight_unique (he 0) ha (ww _ _ wa),weight_unique (he 1) hb (ww _ _ wb)]
  apply winds_change wa wb
  apply log_end (fun p ↦ f p / f (0,p.2))
    (hf.div (hf.curry_right.comp continuous_snd) (fun _ ↦ hn _)) (fun _ ↦ div_ne_zero (hn _) (hn _))
  simpa only [div_self (hn _)] using log_const (X := Circle) (one_ne_zero : (1:ℂ) ≠ 0)

theorem sum_weights (D : J × Circle → Triple) (hv : ∀ p, Valid (D p))
    (hd : ∀ z, D (1,z) = D (1,1)) (m : Fin 3 → ℤ)
    (h : ∀ i, weight (fun p ↦ D p i) (m i)) : m 0 + m 1 + m 2 = 0 := by
  choose g hc hg h0 hw using h
  let A (p : J × Circle) := Matrix.of (fun i ↦ g i p)
  have hn (p) : (A p).det ≠ 0 := (hv p).2 _ (fun i ↦ hg i p)
  have hh : HasLog (fun z : Circle ↦ (A (1,z)).det) := by
    apply log_end (fun p ↦ (A p).det) _ hn
    · have he (z : Circle) : A (0,z) = A (0,1) := congrArg Matrix.of (funext (fun i ↦ h0 i z))
      simp_rw [he]
      exact log_const (hn _)
    · simp only [A,Matrix.det_fin_three,Matrix.of_apply]
      fun_prop
  let v (z : Circle) (i : Fin 3) := ratio (g i (1,1)) (g i (1,z))
  have e (z : Circle) : (A (1,z)).det = (∏ i, v z i) * (A (1,1)).det := by
    rw [← Matrix.det_mul_column]
    congr 1
    ext i j
    have hgz : OnLine (D (1,1) i) (g i (1,z)) := by rw [← hd z]; exact hg i (1,z)
    exact congrFun ((hg i (1,1)).rel hgz).2 j
  have hw' := (((hw 0).mul (hw 1)).mul (hw 2)).mul
    (winds.zero (log_const (X := Circle) (hn (1,1))))
  rw [add_zero] at hw'
  have ee : (fun z : Circle ↦ (A (1,z)).det) = (fun z ↦ v z 0 * v z 1 * v z 2 * (A (1,1)).det) := by
    funext z
    rw [e z,Fin.prod_univ_three]
  rw [ee] at hh
  exact hw'.unique (winds.zero hh)
end WeylObstruction
end

-- Present the three-sphere as the join of two circles. This also gives
-- a logarithm for every continuous nonvanishing complex function there.
noncomputable section
open scoped Real ComplexConjugate
open OMA.S_mo_364015
namespace WeylObstruction

abbrev JoinSpace := J × Circle × Circle
def joinPt (p : JoinSpace) := point p.1 p.2.1 p.2.2

theorem join_onto : Function.Surjective joinPt := by
  rintro ⟨⟨x,y⟩,h⟩
  change ‖x‖^2 + ‖y‖^2 = 1 at h
  let r : J := ⟨‖y‖^2,sq_nonneg _,by nlinarith [sq_nonneg ‖x‖]⟩
  refine ⟨(r,Circle.exp x.arg,Circle.exp y.arg),Subtype.ext ?_⟩
  simp only [joinPt,point,r,show (1:ℝ) - ‖y‖^2 = ‖x‖^2 by linarith,
    Real.sqrt_sq (norm_nonneg _),Circle.coe_exp,Complex.norm_mul_exp_arg_mul_I]

theorem ctJoin : Continuous joinPt := ctPoint
theorem spin_compact : CompactSpace Spin := by
  have h := isCompact_range ctJoin
  rw [Set.range_eq_univ.mpr join_onto] at h
  exact isCompact_univ_iff.mp h

theorem join_zero (a b : Circle) : point 0 a b = point 0 a 1 := by
  ext <;> simp [point]
theorem join_one (a b : Circle) : point 1 a b = point 1 1 b := by
  ext <;> simp [point]

theorem join_desc {Y : Type} [TopologicalSpace Y] (f : JoinSpace → Y) (hf : Continuous f)
    (hz : ∀ a b, f (0,a,b) = f (0,a,1)) (ho : ∀ a b, f (1,a,b) = f (1,1,b)) :
    ∃ g : Spin → Y, Continuous g ∧ ∀ r a b, g (point r a b) = f (r,a,b) := by
  suffices ∃ g : Spin → Y, Continuous g ∧ ∀ p, g (joinPt p) = f p by
    obtain ⟨g,hg,he⟩ := this
    exact ⟨g,hg,fun r a b ↦ he (r,a,b)⟩
  apply desc (ctJoin.isClosedMap.isQuotientMap ctJoin join_onto) hf
  rintro ⟨r,a,b⟩ ⟨s,c,d⟩ h
  have hx := congrArg (fun q : Spin ↦ q.val.1) h
  have hy := congrArg (fun q : Spin ↦ q.val.2) h
  simp only [joinPt,point] at hx hy
  have hnt := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hy
  simp only [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt r.property.1, Real.sq_sqrt s.property.1] at hnt
  obtain rfl : r = s := Subtype.ext hnt
  have h1 (hr : r ≠ 1) : a = c := by
    have hlt : r.val < 1 := r.property.2.lt_of_ne (fun he ↦ hr (Subtype.ext he))
    exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (sub_pos.mpr hlt)).ne') hx)
  have h2 (hr : r ≠ 0) : b = d := by
    have hgt : 0 < r.val := r.property.1.lt_of_ne (fun he ↦ hr (Subtype.ext he.symm))
    exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hgt).ne') hy)
  by_cases h0 : r = 0
  · subst r
    rw [hz,hz c,h1 zero_ne_one]
  by_cases h3 : r = 1
  · subst r
    rw [ho,ho c,h2 one_ne_zero]
  rw [h1 h3,h2 h0]

theorem spin_log {f : Spin → ℂ} (hf : Continuous f) (hn : ∀ x, f x ≠ 0) : HasLog f := by
  let A (p : J × Circle) := point (unitInterval.symm p.1) p.2 1
  have he : HasLog (fun a ↦ f (point 0 a 1)) := by
    have h := log_end (fun p ↦ f (A p)) (hf.comp
      (ctJoin.comp (show Continuous (fun p : J × Circle ↦ (unitInterval.symm p.1,p.2,(1 : Circle))) by
        fun_prop))) (fun p ↦ hn _) (by
          simp only [A,unitInterval.symm_zero,join_one]
          exact log_const (hn _))
    simpa only [A,unitInterval.symm_one] using h
  obtain ⟨l,hl,el⟩ := log_move (fun p ↦ f (joinPt p)) (hf.comp ctJoin) (fun _ ↦ hn _) (by
    obtain ⟨k,hk,ek⟩ := he
    exact ⟨fun p ↦ k p.1,hk.comp continuous_fst,fun p ↦ by rw [ek]; exact congrArg f (join_zero _ _).symm⟩)
  have eq (x y : JoinSpace) (h : joinPt x = joinPt y) :
      Complex.exp (l x-l y) = 1 := by
    rw [← Complex.exp_eq_exp_iff_exp_sub_eq_one,el,el]; exact congrArg f h
  have h0 (a b : Circle) : l (0,a,b) = l (0,a,1) := by
    have e := exp_const (fun t ↦ l (0,a,t)-l (0,a,1)) (by fun_prop)
      (fun t ↦ eq _ _ (join_zero a t)) b 1
    exact sub_eq_zero.mp (e.trans (sub_self _))
  have h1 (a b : Circle) : l (1,a,b) = l (1,1,b) := by
    have e := exp_const (fun t ↦ l (1,t,b)-l (1,1,b)) (by fun_prop)
      (fun t ↦ eq _ _ (join_one t b)) a 1
    exact sub_eq_zero.mp (e.trans (sub_self _))
  obtain ⟨g,hg,eg⟩ := join_desc l hl h0 h1
  refine ⟨g,hg,fun u ↦ ?_⟩
  obtain ⟨⟨r,a,b⟩,rfl⟩ := join_onto u
  change Complex.exp (g (point r a b)) = _
  rw [eg,el]
end WeylObstruction
end

-- Correct a section along the two circles by powers and logarithms.
-- The resulting Hopf lift is invariant if the end weights agree modulo three.
noncomputable section
open OMA.S_mo_364015
namespace WeylObstruction

theorem pt_spin (r : J) (a b : Circle) :
    spin (point r a b) = point r (root*a) (root*b) := by
  apply Subtype.ext
  simp only [spin,twist,point,Circle.coe_mul,ζ]
  apply Prod.ext <;> simp only <;> ring

theorem pow_root (m n : ℤ) (h : 3 ∣ m-n) : ζ^m / ζ^n = 1 := by
  rw [← zpow_sub₀ (show ζ ≠ 0 from Circle.coe_ne_zero _)]
  obtain ⟨d,hd⟩ := h
  rw [hd,zpow_mul,show ζ^(3:ℤ) = 1 by exact cube,one_zpow]

theorem invariant_section (D : Disc → LineData) (B : Spin → LineData)
    (hd : Continuous D) (hv : ∀ p, ∃ w, OnLine (D p) w) (hz : faces D)
    (he : ∀ r a b, B (point r a b) = D (1,r,a/b)) {m n : ℤ}
    (h0 : weight (panel D 0) m) (h1 : weight (panel D 1) n) (hm : 3 ∣ m-n) :
    ∃ f : Spin → V, Continuous f ∧ (∀ x, OnLine (B x) (f x)) ∧ ∀ x, f (spin x) = f x := by
  obtain ⟨g,hg,hu,hg0⟩ := square_lift D hd hv hz.1
  have section_wind (r : J) (k : ℤ) (hw : weight (panel D r) k)
      (hr : ∀ z, D (1,r,z) = D (1,r,1)) :
      ∃ l : Circle → ℂ, Continuous l ∧ ∀ z : Circle,
        g (1,r,z) = ((z:ℂ)^k * Complex.exp (l z)) • g (1,r,1) := by
    obtain ⟨j,hj⟩ := end_winds (panel D r) (fun p ↦ g (p.1,r,p.2)) (by fun_prop)
      (fun p ↦ hu _) hr
    have ek : k = j := weight_unique hr hw
      ⟨fun p ↦ g (p.1,r,p.2),by fun_prop,fun p ↦ hu _,hg0 r,hj⟩
    subst j
    obtain ⟨l,hl,el⟩ := hj
    refine ⟨l,hl,fun z ↦ ?_⟩
    have ht : OnLine (D (1,r,1)) (g (1,r,z)) := by rw [← hr z]; exact hu _
    rw [← el z]
    exact ((hu (1,r,1)).rel ht).2
  obtain ⟨l,hl,el⟩ := section_wind 0 m h0 hz.2.1
  obtain ⟨k,hk,ek⟩ := section_wind 1 n h1 hz.2.2
  let factor (r : J) (a b : Circle) :=
    (b:ℂ)^m / (a:ℂ)^n * Complex.exp
      (-((1-(r.val : ℂ))*l (a/b) + (r.val:ℂ)*k (a/b)))
  have nz (r a b) : factor r a b ≠ 0 :=
    mul_ne_zero (div_ne_zero (zpow_ne_zero _ (Circle.coe_ne_zero _))
      (zpow_ne_zero _ (Circle.coe_ne_zero _))) (Complex.exp_ne_zero _)
  let f (p : JoinSpace) := factor p.1 p.2.1 p.2.2 • g (1,p.1,p.2.1/p.2.2)
  have cf : Continuous f := by
    have e (j : ℤ) : Continuous (fun a : Circle ↦ (a:ℂ)^j) :=
      continuous_subtype_val.zpow₀ _ (fun a ↦ Or.inl (Circle.coe_ne_zero a))
    have hq : Continuous (fun p : JoinSpace ↦ (p.2.2:ℂ)^m / (p.2.1:ℂ)^n) :=
      ((e m).comp (by fun_prop : Continuous (fun p : JoinSpace ↦ p.2.2))).div
        ((e n).comp (by fun_prop : Continuous (fun p : JoinSpace ↦ p.2.1)))
        (fun _ ↦ zpow_ne_zero _ (Circle.coe_ne_zero _))
    unfold f factor
    fun_prop
  have f0 (a b : Circle) : f (0,a,b) = ((a:ℂ)^m / (a:ℂ)^n) • g (1,0,1) := by
    unfold f factor
    simp only [show (0 : J).val = 0 by rfl, Complex.ofReal_zero,sub_zero,one_mul,zero_mul,add_zero]
    rw [el (a/b),← mul_smul,Complex.exp_neg,Circle.coe_div,div_zpow]
    congr 1
    have := Complex.exp_ne_zero (l (a/b))
    have := zpow_ne_zero m (Circle.coe_ne_zero b)
    field_simp
  have f1 (a b : Circle) : f (1,a,b) = ((b:ℂ)^m / (b:ℂ)^n) • g (1,1,1) := by
    unfold f factor
    simp only [show (1 : J).val = 1 by rfl, Complex.ofReal_one,sub_self,one_mul,zero_mul,zero_add]
    rw [ek (a/b),← mul_smul,Complex.exp_neg,Circle.coe_div,div_zpow]
    congr 1
    have := Complex.exp_ne_zero (k (a/b))
    have := zpow_ne_zero n (Circle.coe_ne_zero a)
    field_simp
  obtain ⟨u,hc,eu⟩ := join_desc f cf (fun a b ↦ (f0 a b).trans (f0 a 1).symm)
    (fun a b ↦ (f1 a b).trans (f1 1 b).symm)
  refine ⟨u,hc,?_,?_⟩
  · intro x
    obtain ⟨⟨r,a,b⟩,rfl⟩ := join_onto x
    unfold joinPt
    rw [he,eu]
    exact (hu _).scale (nz _ _ _)
  · intro x
    obtain ⟨⟨r,a,b⟩,rfl⟩ := join_onto x
    unfold joinPt
    rw [pt_spin,eu,eu]
    unfold f factor
    simp only [mul_div_mul_left_eq_div,Circle.coe_mul,mul_zpow]
    rw [mul_div_mul_comm,show (root:ℂ)^m / (root:ℂ)^n = 1 from pow_root m n hm,one_mul]
end WeylObstruction
end

-- Reduce the obstruction for frames to the index for pairs of complex numbers.
-- Use a smooth auxiliary vector to project the nontrivial Fourier column
-- along the fixed column, preserving the two required endpoint symmetries.
noncomputable section
open OMA.S_mo_364015 Finset
open scoped Real ComplexConjugate Topology
namespace WeylObstruction
abbrev CY := J × Spin
abbrev Amb := ℝ × ℂ × ℂ
def incl (x : CY) : Amb := (x.1.val,x.2.val)
def rotate (p : Amb) : Amb := (p.1,twist p.2)
def act (x : CY) : CY := (x.1,spin x.2)
def atEnd (x : CY) := x.1 = 0 ∨ x.1 = 1
theorem ctIncl : Continuous incl := by unfold incl; fun_prop
theorem incl_inj : Function.Injective incl := by
  intro x y h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
theorem rot3 (p : Amb) : rotate (rotate (rotate p)) = p := by
  have e (z : ℂ) : ζ * (ζ * (ζ * z)) = z := by rw [show ζ * (ζ * (ζ * z)) = ζ^3 * z by ring,cube,one_mul]
  simp [rotate,twist,e]
theorem ctSpin : Continuous spin := by unfold spin twist; fun_prop
theorem act3 (p : CY) : act (act (act p)) = p := incl_inj (rot3 (incl p))
theorem spin3 (u : Spin) : spin (spin (spin u)) = u := congrArg Prod.snd (act3 (0,u))

def symWeight (h : Amb → ℝ) (p : Amb) :=
  h p * (p.1 * (1-p.1) + h (rotate p) * h (rotate (rotate p)))

theorem cdRot : ContDiff ℝ 1 rotate := by
  unfold rotate twist
  fun_prop

theorem sym_end (h : Amb → ℝ) (p : CY) (hp : atEnd p) :
    symWeight h (incl (act p)) = symWeight h (incl p) := by
  change symWeight h (rotate (incl p)) = _
  unfold symWeight
  rw [rot3]
  change h _ * (p.1.val * (1-p.1.val) + _) = h _ * (p.1.val * (1-p.1.val) + _)
  rcases hp with h | h <;> rw [h] <;> norm_num <;> ring

theorem ip_re_pos {v : V} (hv : v ≠ 0) : 0 < (ip v v).re := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hn : (0:ℝ) < ∑ i, Complex.normSq (v i) :=
    sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _) ⟨i,mem_univ _,Complex.normSq_pos.mpr hi⟩
  unfold ip
  simp_rw [mul_comm (conj _),Complex.mul_conj,← Complex.ofReal_sum,Complex.ofReal_re]
  exact hn

theorem weight_function (P : CY → V) (hc : Continuous P) (hn : ∀ x, P x ≠ 0)
    (hs : ∀ x, atEnd x → P (act x) = P x) (x : CY) :
    ∃ g : Amb → ℝ, ContDiff ℝ 1 g ∧ (∀ y, atEnd y → g (incl (act y)) = g (incl y)) ∧
    (∀ y, 0 ≤ g (incl y)) ∧ 0 < g (incl x) ∧
    ∀ y, 0 < g (incl y) → 0 < (ip (P x) (P y)).re := by
  let _ := spin_compact
  let bad := {y | (ip (P x) (P y)).re ≤ 0}
  have hbad : IsClosed bad := isClosed_le (by unfold ip; fun_prop) continuous_const
  obtain ⟨h,hU,hd,hr⟩ := (hbad.isCompact.image ctIncl).isClosed.isOpen_compl.exists_contDiff_support_eq
    (n := 1)
  have hnn (p) : 0 ≤ h p := (hr (Set.mem_range_self p)).1
  have pos (y : CY) : 0 < h (incl y) ↔ 0 < (ip (P x) (P y)).re := by
    rw [(hnn _).lt_iff_ne',← Function.mem_support,hU,Set.mem_compl_iff,
      show (incl y ∈ incl '' bad) ↔ y ∈ bad by
        exact ⟨fun ⟨z,hz,hz'⟩ ↦ (incl_inj hz') ▸ hz,fun hy ↦ ⟨y,hy,rfl⟩⟩]
    change (¬ (ip (P x) (P y)).re ≤ 0) ↔ _; exact not_le
  have aux (y : CY) : 0 ≤ y.1.val * (1 - y.1.val) :=
    mul_nonneg y.1.property.1 (sub_nonneg.mpr y.1.property.2)
  refine ⟨symWeight h,?_,sym_end h,fun y ↦ mul_nonneg (hnn _) (add_nonneg (aux _)
    (mul_nonneg (hnn _) (hnn _))),?_,?_⟩
  · unfold symWeight
    have h1 := hd.comp cdRot
    have h2 := hd.comp (cdRot.comp cdRot)
    exact hd.mul (((contDiff_fst.mul (contDiff_const.sub contDiff_fst))).add (h1.mul h2))
  · have h0 := ip_re_pos (hn x)
    apply mul_pos ((pos x).mpr h0)
    by_cases e : atEnd x
    · have h1 : 0 < h (incl (act x)) := (pos _).mpr (by rw [hs x e]; exact h0)
      have h2 : 0 < h (incl (act (act x))) :=
        (pos _).mpr (by rw [hs (act x) e,hs x e]; exact h0)
      exact add_pos_of_nonneg_of_pos (aux _) (mul_pos h1 h2)
    · have hz : 0 < x.1.val := x.1.property.1.lt_of_ne (fun a ↦ e (Or.inl (Subtype.ext a.symm)))
      have ho : x.1.val < 1 := x.1.property.2.lt_of_ne (fun a ↦ e (Or.inr (Subtype.ext a)))
      exact add_pos_of_pos_of_nonneg (mul_pos hz (sub_pos.mpr ho)) (mul_nonneg (hnn _) (hnn _))
  · intro y hy
    apply (pos y).mp
    exact (hnn _).lt_of_ne (fun e ↦ by unfold symWeight at hy; rw [← e,zero_mul] at hy; exact lt_irrefl _ hy)

theorem reg_sum (P : CY → V) (hc : Continuous P) (hn : ∀ x, P x ≠ 0)
    (hs : ∀ x, atEnd x → P (act x) = P x) :
    ∃ g : Amb → V, ContDiff ℝ 1 g ∧ (∀ y, atEnd y → g (incl (act y)) = g (incl y)) ∧
      ∀ y, ip (g (incl y)) (P y) ≠ 0 := by
  let _ := spin_compact
  choose h hd he hnn hp hgood using weight_function P hc hn hs
  have ho (x : CY) : IsOpen {y | 0 < h x (incl y)} :=
    isOpen_lt continuous_const ((hd x).continuous.comp ctIncl)
  obtain ⟨s,hs'⟩ := isCompact_univ.elim_finite_subcover _ ho
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x,hp x⟩)
  refine ⟨fun p ↦ ∑ x ∈ s, (h x p : ℂ) • P x,?_,?_,?_⟩
  · apply ContDiff.sum
    intro x _
    exact (Complex.ofRealCLM.contDiff.comp (hd x)).smul contDiff_const
  · intro y hy
    simp only [he _ y hy]
  intro y
  have eq : ip (∑ x ∈ s, (h x (incl y) : ℂ) • P x) (P y) =
      ∑ x ∈ s, (h x (incl y) : ℂ) * ip (P x) (P y) := by
    unfold ip
    simp only [Finset.sum_apply,map_sum,Finset.sum_mul,Pi.smul_apply,smul_eq_mul,map_mul,
      Complex.conj_ofReal,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro i _
    ring
  rw [eq]
  apply ne_of_apply_ne Complex.re
  rw [Complex.zero_re,Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply ne_of_gt
  obtain ⟨x,hxs,hx⟩ := Set.mem_iUnion₂.mp (hs' (Set.mem_univ y))
  refine sum_pos' (fun a _ ↦ ?_) ⟨x,hxs,mul_pos hx (hgood x y hx)⟩
  rcases (hnn a y).eq_or_lt with e | e
  · rw [← e,zero_mul]
  · exact (mul_pos e (hgood a y e)).le

def polar4 (p : Box) : Amb := (p.1,Complex.ofRealCLM (Real.cos p.2.1) *
    Complex.exp (Complex.ofRealCLM p.2.2.1 * Complex.I),
  Complex.ofRealCLM (Real.sin p.2.1) * Complex.exp (Complex.ofRealCLM p.2.2.2 * Complex.I))
theorem cdPolar : ContDiff ℝ 1 polar4 := by
  unfold polar4
  fun_prop
theorem polar_onto (x : CY) : ∃ p, polar4 p = incl x := by
  rcases x with ⟨t,⟨⟨a,b⟩,h⟩⟩
  change ‖a‖^2 + ‖b‖^2 = 1 at h
  have hb : ‖b‖ ≤ 1 := by nlinarith [sq_nonneg ‖a‖]
  have he : -1 ≤ ‖b‖ := by linarith [norm_nonneg b]
  refine ⟨(t.val,Real.arcsin ‖b‖,a.arg,b.arg),?_⟩
  simp only [polar4,incl,Real.cos_arcsin,Real.sin_arcsin he hb,
    show 1 - ‖b‖^2 = ‖a‖^2 by linarith,Real.sqrt_sq (norm_nonneg _)]
  exact Prod.ext rfl (Prod.ext (Complex.norm_mul_exp_arg_mul_I a) (Complex.norm_mul_exp_arg_mul_I b))

def realAxis (a : ℝ) : V := ![(a:ℂ),0,0]
def transverse (v : V) := ∀ a, v ≠ realAxis a

theorem choose_vector (P : CY → V) (hc : Continuous P) (hn : ∀ x, P x ≠ 0)
    (hs : ∀ x, atEnd x → P (act x) = P x) :
    ∃ G : CY → V, Continuous G ∧ (∀ x, atEnd x → G (act x) = G x) ∧
      (∀ x, ip (G x) (P x) ≠ 0) ∧ ∀ x, transverse (G x) := by
  let _ := spin_compact
  obtain ⟨g,hg,he,hip⟩ := reg_sum P hc hn hs
  let bad (p : ℝ × Box) := realAxis p.1 - g (polar4 p.2)
  have hdiff : ContDiff ℝ 1 bad := by
    have hd : ContDiff ℝ 1 realAxis := by
      apply contDiff_pi.mpr
      intro i
      fin_cases i
      · exact Complex.ofRealCLM.contDiff
      · exact contDiff_const
      · exact contDiff_const
    exact (hd.comp contDiff_fst).sub (hg.comp (cdPolar.comp contDiff_snd))
  have hdim : Module.finrank ℝ (ℝ × Box) < Module.finrank ℝ V := by
    simp [Box,V,Module.finrank_prod,Module.finrank_pi_fintype,Complex.finrank_real_complex]
  have hd := hdiff.dense_compl_range_of_finrank_lt_finrank hdim
  let U := {p : V × CY | ip (g (incl p.2) + p.1) (P p.2) ≠ 0}
  have ho : IsOpen U := by
    have hg' := hg.continuous
    have hi := ctIncl
    exact isOpen_ne_fun (by unfold ip; fun_prop) continuous_const
  obtain ⟨u,v,ou,_,hu,hv,huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:V))) isCompact_univ ho (by
      rintro ⟨z,y⟩ ⟨hz,_⟩
      obtain rfl : z = 0 := hz
      change ip (g (incl y)+0) (P y) ≠ 0
      rw [add_zero]; exact hip _)
  obtain ⟨a,ha',ha⟩ := hd.exists_mem_open ou ⟨0,hu rfl⟩
  refine ⟨fun x ↦ g (incl x) + a,(hg.continuous.comp ctIncl).add continuous_const,
    fun x hx ↦ by dsimp only; rw [he x hx],fun x ↦ huv (a := (a,x)) ⟨ha,hv trivial⟩,?_⟩
  intro x b h
  obtain ⟨p,hp⟩ := polar_onto x
  apply ha'
  exact ⟨(b,p),by unfold bad; dsimp only; rw [hp]; dsimp only at h; rw [← h,add_sub_cancel_left]⟩

def len (p : V) := Real.sqrt (‖p 0‖^2 + ‖p 1‖^2 + ‖p 2‖^2)
def cancelAxis (p q : V) : ℂ × ℂ :=
  ((p 0 - (len p : ℂ))*q 1 - p 1*q 0,(p 0 - (len p : ℂ))*q 2 - p 2*q 0)
def perp (v p q : V) := ip v p • q - ip v q • p
def collapse (v p q : V) := cancelAxis v (perp v p q)

theorem not_axis {p : V} (h : transverse p) : p 0 ≠ (len p : ℂ) := by
  intro e
  have he : (len p)^2 = ‖p 0‖^2 + ‖p 1‖^2 + ‖p 2‖^2 := Real.sq_sqrt (by positivity)
  rw [e,Complex.norm_of_nonneg (show 0 ≤ len p by unfold len; positivity)] at he
  have h1 : p 1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖p 2‖])
  have h2 : p 2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖p 1‖])
  apply h (len p)
  funext i
  fin_cases i <;> assumption

theorem cancel_nz {p q : V} (h : transverse p) (hn : q ≠ 0) (hq : ip p q = 0) :
    cancelAxis p q ≠ 0 := by
  intro hz
  have e1 : (p 0-(len p:ℂ))*q 1 - p 1*q 0 = 0 := congrArg Prod.fst hz
  have e2 : (p 0-(len p:ℂ))*q 2 - p 2*q 0 = 0 := congrArg Prod.snd hz
  have hl : ((len p:ℂ))^2 = conj (p 0) * p 0 + conj (p 1) * p 1 + conj (p 2) * p 2 := by
    have he : (len p)^2 = ‖p 0‖^2 + ‖p 1‖^2 + ‖p 2‖^2 := Real.sq_sqrt (by positivity)
    rw [← Complex.ofReal_pow,he]
    simp only [Complex.ofReal_add,Complex.sq_norm,← Complex.mul_conj]
    ring
  have hpos : 0 < len p := by
    have hp : p ≠ 0 := by
      intro e
      apply h 0
      rw [e]
      funext i; fin_cases i <;> simp [realAxis]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
    change p i ≠ 0 at hi
    apply Real.sqrt_pos.mpr
    fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] at hi <;> positivity
  have hc : (len p:ℂ) - conj (p 0) ≠ 0 := by
    intro he
    apply not_axis h
    simpa using congrArg (conj : ℂ → ℂ) (sub_eq_zero.mp he).symm
  have hn0 := sub_ne_zero.mpr (not_axis h)
  unfold ip at hq
  rw [Fin.sum_univ_three] at hq
  have ht : (len p:ℂ)*((len p:ℂ)-conj (p 0))*q 0 = 0 := by
    linear_combination (p 0-(len p:ℂ))*hq - conj (p 1)*e1 - conj (p 2)*e2 + q 0*hl
  have hu := (mul_eq_zero.mp ht).resolve_left
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hc)
  rw [hu,mul_zero,sub_zero] at e1 e2
  apply hn
  funext i
  fin_cases i
  · exact hu
  · exact (mul_eq_zero.mp e1).resolve_left hn0
  · exact (mul_eq_zero.mp e2).resolve_left hn0

theorem collapse_nz {v p q : V} (h : transverse v) (hp : ip v p ≠ 0)
    (hq : ∀ a : ℂ, q ≠ a • p) : collapse v p q ≠ 0 := by
  apply cancel_nz h
  · intro e
    apply hq ((ip v p)⁻¹ * ip v q)
    rw [mul_smul,← sub_eq_zero.mp e,inv_smul_smul₀ hp]
  · have e (a b : V) : ip v (a-b) = ip v a - ip v b := by
      simp [ip,mul_sub,sum_sub_distrib]
    unfold perp
    rw [e,show ip v (ip v p • q) = ip v p*ip v q by simpa using ip_smul v q 1 (ip v p),
      show ip v (ip v q • p) = ip v q*ip v p by simpa using ip_smul v p 1 (ip v q)]
    ring

theorem collapse_smul (v p q : V) (a : ℂ) :
    collapse v p (a • q) = (a*(collapse v p q).1,a*(collapse v p q).2) := by
  have e : ip v (a • q) = a * ip v q := by simpa using ip_smul v q 1 a
  unfold collapse cancelAxis perp
  rw [e]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  apply Prod.ext <;> simp only <;> ring

theorem no_pair (P Q : CY → V) (hp : Continuous P) (hq : Continuous Q)
    (hn : ∀ x, P x ≠ 0) (hi : ∀ x, ∀ a : ℂ, Q x ≠ a • P x)
    (hs : ∀ x, atEnd x → P (act x) = P x)
    (hz : ∀ u, Q (0,spin u) = ζ • Q (0,u)) (ho : ∀ u, Q (1,spin u) = Q (1,u)) : False := by
  obtain ⟨g,hg,he,hr,ht⟩ := choose_vector P hp hn hs
  apply no_deformation (fun x ↦ collapse (g x) (P x) (Q x)) _
    (fun x ↦ collapse_nz (ht x) (hr x) (hi x))
  · intro u
    change collapse (g (act (0,u))) (P (act (0,u))) (Q (0,spin u)) = _
    rw [he _ (Or.inl rfl),hs _ (Or.inl rfl),hz,collapse_smul]
    rfl
  · intro u
    change collapse (g (act (1,u))) (P (act (1,u))) (Q (1,spin u)) = _
    rw [he _ (Or.inr rfl),hs _ (Or.inr rfl),ho]
  · unfold collapse cancelAxis perp ip len
    fun_prop

def cyc : Equiv.Perm (Fin 3) :=
  ⟨fun i ↦ ![1,2,0] i,fun i ↦ ![2,0,1] i,by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩
def addCol (g : Fin 3 → V) := g 0 + g 1 + g 2
def eigCol (g : Fin 3 → V) := g 0 + ζ^2 • g 1 + ζ • g 2

theorem add_ne {g : Fin 3 → V} (h : (Matrix.of g).det ≠ 0) : addCol g ≠ 0 := by
  intro e
  have h' : LinearIndependent ℂ g := Matrix.linearIndependent_rows_of_det_ne_zero h
  have he : (∑ i, (1:ℂ) • g i) = 0 := by simpa only [Fin.sum_univ_three,one_smul,addCol] using e
  exact one_ne_zero (Fintype.linearIndependent_iff.mp h' _ he 0)

theorem eig_ne {g : Fin 3 → V} (h : (Matrix.of g).det ≠ 0) (a : ℂ) :
    eigCol g ≠ a • addCol g := by
  intro e
  have h' : LinearIndependent ℂ g := Matrix.linearIndependent_rows_of_det_ne_zero h
  have he : (∑ i, (![1-a,ζ^2-a,ζ-a] : Fin 3 → ℂ) i • g i) = 0 := by
    simp [Fin.sum_univ_three,sub_smul]
    unfold eigCol addCol at e
    rw [smul_add,smul_add] at e
    calc
      _ = (g 0 + ζ^2 • g 1 + ζ • g 2) - (a • g 0 + a • g 1 + a • g 2) := by abel
      _ = 0 := sub_eq_zero.mpr e
  have hh := Fintype.linearIndependent_iff.mp h' _ he
  have h0 : 1-a = 0 := hh 0
  have h2 : ζ-a = 0 := hh 2
  exact prim.ne_one (by decide) ((sub_eq_zero.mp h2).trans (sub_eq_zero.mp h0).symm)

theorem eig_cycle (g : Fin 3 → V) :
    eigCol (fun i ↦ g (cyc i)) = ζ • eigCol g := by
  change g 1 + ζ^2 • g 2 + ζ • g 0 = ζ • (g 0 + ζ^2 • g 1 + ζ • g 2)
  rw [smul_add,smul_add,← mul_smul,← mul_smul,show ζ*ζ^2 = 1 by rw [← pow_succ',cube],
    ← pow_two,one_smul]
  abel

theorem no_frame (g : CY → Fin 3 → V) (hc : Continuous g)
    (hn : ∀ p, (Matrix.of (g p)).det ≠ 0)
    (hz : ∀ u i, g (0,spin u) i = g (0,u) (cyc i))
    (ho : ∀ u i, g (1,spin u) i = g (1,u) i) : False := by
  refine no_pair (fun p ↦ addCol (g p)) (fun p ↦ eigCol (g p))
    (by unfold addCol; fun_prop) (by unfold eigCol; fun_prop)
    (fun p ↦ add_ne (hn p)) (fun p ↦ eig_ne (hn p)) ?_ ?_ ?_
  · rintro ⟨t,u⟩ (ht | ht) <;> change t = _ at ht <;> subst t
    · change addCol (g (0,spin u)) = addCol (g (0,u))
      rw [funext (hz u)]
      change g (0,u) 1 + g (0,u) 2 + g (0,u) 0 = g (0,u) 0 + g (0,u) 1 + g (0,u) 2
      abel
    · exact congrArg addCol (funext (ho u))
  · intro u; rw [funext (hz u),eig_cycle]
  · intro u; rw [funext (ho u)]

theorem no_lines (D : CY → Triple) (hc : Continuous D) (hv : ∀ x, Valid (D x))
    (hz : ∀ u i, D (0,spin u) i = D (0,u) (cyc i))
    (ho : ∀ u i, D (1,spin u) i = D (1,u) i)
    (hsec : ∀ i, ∃ f : Spin → V, Continuous f ∧ (∀ u, OnLine (D (1,u) i) (f u)) ∧
      ∀ u, f (spin u) = f u) : False := by
  let _ := spin_compact
  have lift (i : Fin 3) : ∃ g : CY → V, Continuous g ∧ (∀ p, OnLine (D p i) (g p)) ∧
      ∀ u, g (1,spin u) = g (1,u) := by
    obtain ⟨f,hf,hf0,hf1⟩ := hsec i
    let E (p : J × CY) := D (unitInterval.symm (p.1 * unitInterval.symm p.2.1),p.2.2) i
    obtain ⟨g,hg,hg0,hg1⟩ := move_line E (by unfold E; fun_prop)
      (fun p ↦ (hv _).1 i) (fun p ↦ f p.2) (hf.comp continuous_snd)
      (by intro p; simpa [E] using hf0 p.2)
    refine ⟨g,hg,fun p ↦ ?_,fun u ↦ hg1 _ _ (hf1 u) ?_⟩
    · simpa [E] using hg0 p
    · intro t
      simp [E,ho]
  choose g hg hg0 hg1 using lift
  let B (u : Spin) : Fin 3 → V := ![g 0 (0,u),g 0 (0,spin u),g 0 (0,spin (spin u))]
  have hB (i : Fin 3) : Continuous (fun u ↦ B u i) := by
    have hs := ctSpin
    fin_cases i <;> simp [B] <;> fun_prop
  have hvB (u : Spin) (i : Fin 3) : OnLine (D (0,u) i) (B u i) := by
    have ha := hg0 0 (0,spin u)
    have hb := hg0 0 (0,spin (spin u))
    rw [hz] at ha
    rw [hz,hz] at hb
    fin_cases i
    · exact hg0 0 (0,u)
    · exact ha
    · exact hb
  have hcB (u : Spin) (i : Fin 3) : B (spin u) i = B u (cyc i) := by
    fin_cases i <;> first | rfl | simp [B,spin3,cyc]
  have logB (i : Fin 3) : HasLog (fun u ↦ ratio (g i (0,u)) (B u i)) :=
    spin_log (ctRatio (hg i).curry_right (hB i) (fun u ↦ (hg0 i (0,u)).1))
      (fun u ↦ ((hg0 i (0,u)).rel (hvB u i)).1)
  unfold HasLog at logB
  choose l hl he using logB
  let A (p : CY) (i : Fin 3) :=
    Complex.exp ((1-(p.1.val:ℂ)) * l i p.2) • g i p
  have a0 (u i) : A (0,u) i = B u i := by
    simp only [A,show (0:J).val = 0 by rfl,Complex.ofReal_zero,sub_zero,one_mul,he]
    exact ((hg0 i (0,u)).rel (hvB u i)).2.symm
  have a1 (u i) : A (1,u) i = g i (1,u) := by
    simp [A]
  apply no_frame A (by unfold A; apply continuous_pi; intro i; fun_prop)
  · exact fun p ↦ (hv p).2 _ (fun i ↦ (hg0 i p).scale (Complex.exp_ne_zero _))
  · intro u i; rw [a0,a0,hcB]
  · intro u i; rw [a1,a1,hg1]
end WeylObstruction
end

-- On the common face of two test families the last two weights are equal.
-- Together with the determinant relation this makes all differences multiples
-- of three. Invariant sections at the Hopf end now contradict no_lines.
noncomputable section
open OMA.S_mo_364015
namespace WeylObstruction

def sw : Equiv.Perm (Fin 3) :=
  ⟨fun i ↦ ![1,0,2] i,fun i ↦ ![1,0,2] i,by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩
def tailSw : Equiv.Perm (Fin 3) :=
  ⟨fun i ↦ ![0,2,1] i,fun i ↦ ![0,2,1] i,by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

theorem impossible (A B : Disc → Triple) (D : CY → Triple)
    (ca : Continuous A) (cb : Continuous B) (cc : Continuous D)
    (va : ∀ p, Valid (A p)) (vb : ∀ p, Valid (B p)) (vd : ∀ p, Valid (D p))
    (ha0 : ∀ r z, A (0,r,z) = A (0,r,1))
    (ha1 : ∀ z, A (1,0,z) = A (1,0,1))
    (hb0 : ∀ r z, B (0,r,z) = B (0,r,1))
    (hb1 : ∀ r z, B (1,r,z) = B (1,r,1))
    (hab : ∀ s z, B (s,0,z) = A (s,0,z))
    (hs : ∀ s z i, A (s,1,z) i = A (s,0,z) (sw i))
    (ht : ∀ s z i, B (s,1,z) i = A (s,0,z) (tailSw i))
    (hh : ∀ r a b, D (1,point r a b) = A (1,r,a/b))
    (hcy : ∀ u i, D (0,spin u) i = D (0,u) (cyc i)) : False := by
  let E (i : Fin 3) (p : Disc) := A p i
  have ce (i) : Continuous (E i) := (continuous_apply _).comp ca
  have ve (i p) : ∃ w, OnLine (E i p) w := (va p).1 i
  have fe (i) : faces (E i) := by
    unfold faces E
    refine ⟨fun r z ↦ congrFun (ha0 r z) _,fun z ↦ congrFun (ha1 z) _,fun z ↦ ?_⟩
    rw [hs,hs 1 1,ha1]
  have we (i) : ∃ m, weight (panel (E i) 0) m := by
    obtain ⟨g,hg,hv,h0⟩ := square_lift (E i) (ce i) (ve i) (fe i).1
    obtain ⟨m,hm⟩ := end_winds (panel (E i) 0) (fun p ↦ g (p.1,0,p.2))
      (by fun_prop) (fun p ↦ hv _) (fe i).2.1
    exact ⟨m,fun p ↦ g (p.1,0,p.2),by fun_prop,fun p ↦ hv _,h0 0,hm⟩
  choose m hm using we
  have sum := sum_weights (fun p ↦ A (p.1,0,p.2)) (fun p ↦ va _) ha1 m hm
  have eq : m 1 = m 2 := by
    apply compare_panels (fun p ↦ B p 1) ((continuous_apply _).comp cb)
      (fun p ↦ (vb p).1 1) (fun r z ↦ congrFun (hb0 r z) _) (fun r z ↦ congrFun (hb1 r z) _)
    · have e : panel (fun p ↦ B p 1) 0 = panel (E 1) 0 := funext fun p ↦ congrFun (hab p.1 p.2) _
      rw [e]; exact hm 1
    · have e : panel (fun p ↦ B p 1) 1 = panel (E 2) 0 := funext fun p ↦ ht p.1 p.2 1
      rw [e]; exact hm 2
  apply no_lines D cc vd hcy
  · intro u i
    obtain ⟨⟨r,a,b⟩,rfl⟩ := join_onto u
    unfold joinPt
    rw [pt_spin,hh,hh,mul_div_mul_left_eq_div]
  intro i
  have e : panel (E i) 1 = panel (E (sw i)) 0 := funext fun p ↦ hs p.1 p.2 i
  have hm' : weight (panel (E i) 1) (m (sw i)) := e.symm ▸ hm (sw i)
  exact invariant_section (E i) (fun u ↦ D (1,u) i) (ce i) (ve i) (fe i)
    (fun r a b ↦ congrFun (hh r a b) _) (hm i) hm' (by
      fin_cases i
      · change 3 ∣ m 0 - m 1; omega
      · change 3 ∣ m 1 - m 0; omega
      · change 3 ∣ m 2 - m 2; omega)
end WeylObstruction
end

-- Explicit unitary frames for the two transpositions and the Hopf family.
noncomputable section
open OMA.S_mo_364015 Finset
open scoped Real ComplexConjugate
namespace WeylObstruction

def composeF (M N : UnitaryFrame) : UnitaryFrame := fun i j ↦ ∑ k, M i k * N k j
def idF : UnitaryFrame := fun i j ↦ if i = j then 1 else 0
def shiftF (M : UnitaryFrame) (σ : Equiv.Perm (Fin 3)) : UnitaryFrame :=
  fun i j ↦ M i (columnIndex σ.symm j)

theorem comp_id (M : UnitaryFrame) : composeF M idF = M := by
  funext i j
  simp [composeF,idF]

theorem comp_frame {M N : UnitaryFrame} (hm : IsUnitaryFrame M) (hn : IsUnitaryFrame N) :
    IsUnitaryFrame (composeF M N) := by
  have gram (A : UnitaryFrame) (h : IsUnitaryFrame A) :
      (Matrix.of A).conjTranspose * Matrix.of A = 1 := by
    ext i j
    simpa [Matrix.mul_apply,Matrix.one_apply] using h i j
  have e : Matrix.of (composeF M N) = Matrix.of M * Matrix.of N := rfl
  have he : (Matrix.of (composeF M N)).conjTranspose * Matrix.of (composeF M N) = 1 := by
    rw [e,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (Matrix.of M).conjTranspose,
      gram M hm,Matrix.one_mul,gram N hn]
  intro i j
  simpa [Matrix.mul_apply,Matrix.one_apply] using congrArg (fun B ↦ B i j) he

theorem comp_assoc (M N P : UnitaryFrame) :
    composeF (composeF M N) P = composeF M (composeF N P) := by
  funext i j
  simp only [composeF,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem flag_scale {M N : UnitaryFrame} (d : Fin 4 → ℂ) (hd : ∀ i, d i * star (d i) = 1)
    (h : ∀ a i, M a i = N a i * d i) : flag M = flag N := by
  funext i a b
  unfold flag
  rw [h,h,star_mul,← mul_assoc,mul_assoc (N a i),hd,mul_one]

theorem phase_ok (a : Circle) : (a:ℂ) * star (a:ℂ) = 1 := by
  change (a:ℂ) * conj (a:ℂ) = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe]
  simp

def west (s : J) : ℝ := Real.sqrt (1-s.val)
def east (s : J) : ℝ := Real.sqrt s.val
theorem trig (s : J) : (west s:ℂ)^2 + (east s:ℂ)^2 = 1 := by
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add]
  simp [west,east,Real.sq_sqrt (sub_nonneg.mpr s.property.2),Real.sq_sqrt s.property.1]
theorem west0 : west 0 = 1 := by simp [west]
theorem east0 : east 0 = 0 := by simp [east]
theorem west1 : west 1 = 0 := by simp [west]
theorem east1 : east 1 = 1 := by simp [east]
theorem ctWest : Continuous west := by unfold west; fun_prop
theorem ctEast : Continuous east := by unfold east; fun_prop

def XR (c d : ℝ) (z : ℂ) : UnitaryFrame :=
  ![![(c:ℂ),0,0,-(d:ℂ)],![0,1,0,0],![0,0,1,0],![z*d,0,0,z*c]]
def UR (v : ℂ × ℂ) : UnitaryFrame :=
  ![![v.1,-star v.2,0,0],![v.2,star v.1,0,0],![0,0,1,0],![0,0,0,1]]
def TR (c d : ℝ) : UnitaryFrame :=
  ![![1,0,0,0],![0,(c:ℂ),-(d:ℂ),0],![0,(d:ℂ),(c:ℂ),0],![0,0,0,1]]
def realPair (r : J) : ℂ × ℂ := (west r,east r)
def X (s : J) (z : Circle) := XR (west s) (east s) (z:ℂ)
def U (r : J) := UR (realPair r)
def T (r : J) := TR (west r) (east r)

theorem X_ok (s : J) (z : Circle) : IsUnitaryFrame (X s z) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [X,XR,Fin.sum_univ_succ]
  all_goals
    have h : (z:ℂ) * conj (z:ℂ) = 1 := phase_ok z
    first
    | ring1
    | linear_combination trig s + (east s:ℂ)^2 * h
    | linear_combination trig s + (west s:ℂ)^2 * h
    | linear_combination (east s:ℂ)*(west s:ℂ)*h

theorem TR_ok (r : J) : IsUnitaryFrame (T r) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [T,TR,Fin.sum_univ_succ] <;>
    first | ring1 | linear_combination trig r

theorem UR_ok (v : ℂ × ℂ) (h : v.1 * star v.1 + v.2 * star v.2 = 1) :
    IsUnitaryFrame (UR v) := by
  intro i j
  simp only [Complex.star_def] at h
  fin_cases i <;> fin_cases j <;> simp [UR,Fin.sum_univ_succ] <;>
    first | ring1 | linear_combination h

theorem U_ok (r : J) : IsUnitaryFrame (U r) := by
  apply UR_ok
  simp [realPair]
  linear_combination trig r

theorem spin_frame (u : Spin) : IsUnitaryFrame (UR u.val) := by
  apply UR_ok
  simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_add,u.property,Complex.ofReal_one]

def diskA (p : Disc) : UnitaryFrame := composeF (X p.1 p.2.2) (U p.2.1)
def diskB (p : Disc) : UnitaryFrame := composeF (X p.1 p.2.2) (T p.2.1)
def baseH (u : Spin) := composeF (X 1 1) (UR u.val)
theorem da_ok (p : Disc) : IsUnitaryFrame (diskA p) := comp_frame (X_ok _ _) (U_ok _)
theorem db_ok (p : Disc) : IsUnitaryFrame (diskB p) := comp_frame (X_ok _ _) (TR_ok _)

theorem cdXR : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℂ ↦ XR p.1 p.2.1 p.2.2) := by
  apply contDiff_pi.mpr; intro i; apply contDiff_pi.mpr; intro j
  fin_cases i <;> fin_cases j <;> simp [XR] <;>
    first
    | fun_prop
    | exact Complex.ofRealCLM.contDiff.comp contDiff_fst
    | exact (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).neg
    | exact (contDiff_snd.comp contDiff_snd).mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_fst.comp contDiff_snd))
    | exact (contDiff_snd.comp contDiff_snd).mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)

theorem cdUR : ContDiff ℝ 1 UR := by
  have hc : ContDiff ℝ 1 (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  apply contDiff_pi.mpr; intro i; apply contDiff_pi.mpr; intro j
  fin_cases i <;> fin_cases j <;> simp [UR] <;> fun_prop

theorem cdTR : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ TR p.1 p.2) := by
  have hc : ContDiff ℝ 1 (Complex.ofReal) := Complex.ofRealCLM.contDiff
  apply contDiff_pi.mpr; intro i; apply contDiff_pi.mpr; intro j
  fin_cases i <;> fin_cases j <;> simp [TR] <;> fun_prop

theorem cdComp : ContDiff ℝ 1 (fun p : UnitaryFrame × UnitaryFrame ↦ composeF p.1 p.2) := by
  unfold composeF
  fun_prop

theorem cdFlag : ContDiff ℝ 1 flag := by
  have hc : ContDiff ℝ 1 (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  unfold flag
  simp only [Complex.star_def]
  fun_prop

theorem da_zero (r : J) (z : Circle) : flag (diskA (0,r,z)) = flag (diskA (0,r,1)) := by
  apply flag_scale ![1,1,1,(z:ℂ)]
  · intro i; fin_cases i <;> first | exact phase_ok z | simp
  intro a i
  fin_cases a <;> fin_cases i <;>
    simp [diskA,composeF,X,XR,U,UR,Fin.sum_univ_succ,west0,east0]
theorem db_zero (r : J) (z : Circle) : flag (diskB (0,r,z)) = flag (diskB (0,r,1)) := by
  apply flag_scale ![1,1,1,(z:ℂ)]
  · intro i; fin_cases i <;> first | exact phase_ok z | simp
  intro a i
  fin_cases a <;> fin_cases i <;>
    simp [diskB,composeF,X,XR,T,TR,Fin.sum_univ_succ,west0,east0]

theorem db_one (r : J) (z : Circle) : flag (diskB (1,r,z)) = flag (diskB (1,r,1)) := by
  apply flag_scale ![(z:ℂ),1,1,1]
  · intro i; fin_cases i <;> first | exact phase_ok z | simp
  intro a i
  fin_cases a <;> fin_cases i <;>
    simp [diskB,composeF,X,XR,T,TR,Fin.sum_univ_succ,west1,east1]

theorem d_common (s : J) (z : Circle) : diskB (s,0,z) = diskA (s,0,z) := by
  have e : T 0 = U 0 := by simp [T,U,TR,realPair,UR,west0,east0]
  unfold diskB diskA
  dsimp only
  rw [e]
theorem da_one (z : Circle) : flag (diskA (1,0,z)) = flag (diskA (1,0,1)) := by
  rw [← d_common,← d_common,db_one]

theorem da_swap (s : J) (z : Circle) :
    flag (diskA (s,1,z)) = flag (shiftF (diskA (s,0,z)) sw) := by
  apply flag_scale ![1,-1,1,1]
  · intro i; fin_cases i <;> simp
  intro a i
  fin_cases i <;> simp [diskA,shiftF,sw,columnIndex,composeF,U,UR,realPair,Fin.sum_univ_succ,
    west0,east0,west1,east1]

theorem db_swap (s : J) (z : Circle) :
    flag (diskB (s,1,z)) = flag (shiftF (diskA (s,0,z)) tailSw) := by
  rw [← d_common]
  apply flag_scale ![1,1,-1,1]
  · intro i; fin_cases i <;> simp
  intro a i
  fin_cases i <;> simp [diskB,shiftF,tailSw,columnIndex,composeF,T,TR,Fin.sum_univ_succ,
    west0,east0,west1,east1]

theorem hopf_disk (r : J) (a b : Circle) :
    flag (baseH (point r a b)) = flag (diskA (1,r,a/b)) := by
  apply flag_scale ![(b:ℂ),star (a:ℂ),1,1]
  · intro i
    fin_cases i
    · exact phase_ok b
    · change star (a:ℂ) * star (star (a:ℂ)) = 1
      rw [star_star,mul_comm,phase_ok]
    · simp
    · simp
  intro j i
  have e : (a:ℂ) / (b:ℂ) * (b:ℂ) = a := div_mul_cancel₀ _ (Circle.coe_ne_zero b)
  have ea : (a:ℂ) * conj (a:ℂ) = 1 := phase_ok a
  have eb : (b:ℂ) * conj (b:ℂ) = 1 := phase_ok b
  have e' : (a:ℂ) / (b:ℂ) * conj (a:ℂ) = conj (b:ℂ) := by
    rw [div_mul_eq_mul_div,ea,div_eq_iff (Circle.coe_ne_zero b),mul_comm,eb]
  fin_cases j <;> fin_cases i <;>
    simp [baseH,point,diskA,X,XR,composeF,U,UR,realPair,Fin.sum_univ_succ,
      Circle.coe_div,west,east] <;>
    first | ring1 | linear_combination -Real.sqrt r.val * e' | linear_combination -Real.sqrt (1-r.val) * e
end WeylObstruction
end

-- A path from a Fourier matrix to the identity interpolates between the
-- cyclic permutation of columns and the Hopf family on the three-sphere.
noncomputable section
open OMA.S_mo_364015 Finset
open scoped Real ComplexConjugate
namespace WeylObstruction

def mix (c d e : ℂ) : UnitaryFrame :=
  ![![(c-d+e)/2,(c-d-e)/2,d,0],![(c-d-e)/2,(c-d+e)/2,d,0],
    ![d,d,c+d,0],![0,0,0,1]]

set_option maxHeartbeats 1000000 in
theorem mix_ok (c d e : ℂ) (h : conj c*c + 3*conj d*d = 1) (k : conj c*d + conj d*c = 0)
    (he : conj e*e = 1) : IsUnitaryFrame (mix c d e) := by
  intro i j
  have two : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by ring,map_add,map_one]
  fin_cases i <;> fin_cases j <;> simp [mix,Fin.sum_univ_succ,two] <;>
    first
    | linear_combination h/2 - k/2 + he/2
    | linear_combination h/2 - k/2 - he/2
    | linear_combination k
    | linear_combination h + k

def rho : ℂ := (↑(Real.sqrt 3) : ℂ)⁻¹
theorem rho_sq : 3 * rho^2 = 1 := by
  have h : ((↑(Real.sqrt 3) : ℂ))^2 = 3 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [rho,inv_pow,h]
  norm_num
theorem rho_star : conj rho = rho := by simp [rho]
def diffRoot : ℂ := (ζ-ζ^2)*rho

theorem diff_norm : ‖diffRoot‖ = 1 := by
  have h : diffRoot * conj diffRoot = 1 := by
    have hc : conj ζ = ζ^2 := conjζ
    have hc2 : conj (ζ^2) = ζ := by rw [← hc,Complex.conj_conj]
    unfold diffRoot
    rw [map_mul,map_sub,rho_star,hc2,hc]
    linear_combination rho_sq + rho^2 * ((2-ζ)*cube - tri)
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  have ha := congrArg Complex.re h
  rw [Complex.ofReal_re,Complex.one_re] at ha
  nlinarith [norm_nonneg diffRoot]

def arc (a t : ℝ) : ℂ := Complex.exp (Complex.ofRealCLM ((1-t)*a)*Complex.I)
theorem cdArc (a : ℝ) : ContDiff ℝ 1 (arc a) := by
  unfold arc
  fun_prop
theorem arc_unit (a t : ℝ) : conj (arc a t)*arc a t = 1 := by
  rw [mul_comm]
  exact phase_ok (Circle.exp ((1-t)*a))

def fourier (t : ℝ) : UnitaryFrame :=
  mix ((1+arc π t)/2) ((1-arc π t)*rho/2) (arc diffRoot.arg t)

theorem fourier_ok (t : ℝ) : IsUnitaryFrame (fourier t) := by
  apply mix_ok
  · simp only [map_div₀,map_add,map_sub,map_one,map_mul,rho_star,map_ofNat]
    linear_combination (arc_unit π t)/2 +
      (1-conj (arc π t))*(1-arc π t)*rho_sq/4
  · simp only [map_div₀,map_add,map_sub,map_one,map_mul,rho_star,map_ofNat]
    linear_combination -rho * (arc_unit π t)/2
  · exact arc_unit _ _

theorem cdFourier : ContDiff ℝ 1 fourier := by
  have hp := cdArc π
  have he := cdArc diffRoot.arg
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [fourier,mix] <;> fun_prop

theorem fourier_one : fourier 1 = idF := by
  have h (a) : arc a 1 = 1 := by simp [arc]
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [fourier,h,mix,idF]

theorem fourier_zero : fourier 0 =
    ![![ζ*rho,ζ^2*rho,rho,0],![ζ^2*rho,ζ*rho,rho,0],![rho,rho,rho,0],![0,0,0,1]] := by
  have hp : arc π 0 = -1 := by
    unfold arc
    rw [sub_zero,one_mul]
    exact Complex.exp_pi_mul_I
  have he : arc diffRoot.arg 0 = diffRoot := by
    unfold arc
    rw [sub_zero,one_mul]
    change Complex.exp ((diffRoot.arg:ℂ) * Complex.I) = diffRoot
    simpa only [diff_norm,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I diffRoot
  rw [fourier,hp,he,diffRoot]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mix] <;> first | ring1 | linear_combination -rho*tri/2

def shiftPhase : UnitaryFrame :=
  ![![ζ,0,0,0],![0,ζ^2,0,0],![0,0,1,0],![0,0,0,1]]

theorem mult_fourier : composeF shiftPhase (fourier 0) = shiftF (fourier 0) cyc := by
  rw [fourier_zero]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [shiftF,cyc,columnIndex,shiftPhase,composeF,Fin.sum_univ_succ] <;>
    first | ring1 | linear_combination rho*cube | linear_combination ζ*rho*cube

theorem spin_phase (u : Spin) : UR (spin u).val = composeF (UR u.val) shiftPhase := by
  have hc : conj ζ = ζ^2 := conjζ
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [UR,spin,twist,composeF,shiftPhase,Fin.sum_univ_succ,hc] <;> ring

def actionF (p : CY) := composeF (baseH p.2) (fourier p.1.val)
theorem action_ok (p : CY) : IsUnitaryFrame (actionF p) :=
  comp_frame (comp_frame (X_ok 1 1) (spin_frame p.2)) (fourier_ok _)
theorem action_one (u : Spin) : actionF (1,u) = baseH u := by
  change composeF _ (fourier 1) = _
  rw [fourier_one,comp_id]
theorem action_zero (u : Spin) : actionF (0,spin u) = shiftF (actionF (0,u)) cyc := by
  change composeF (composeF (X 1 1) (UR (spin u).val)) (fourier 0) =
    shiftF (composeF (composeF (X 1 1) (UR u.val)) (fourier 0)) cyc
  rw [spin_phase,← comp_assoc (X 1 1),comp_assoc _ shiftPhase,mult_fourier]
  rfl
end WeylObstruction
end

-- Complexify left multiplication by the imaginary unit of a target flag.
-- Project to a fixed eigenspace, remove the scalar direction, and keep
-- three coordinates. Away from the opposite pole this preserves independence.
noncomputable section
open OMA.S_mo_364015 Finset
open scoped ComplexConjugate
namespace WeylObstruction
abbrev OC := Fin 8 → ℂ

def cv (x : Octonion) : OC := fun i ↦ (x i : ℂ)
def skewM (v : Octonion) : Matrix (Fin 8) (Fin 8) ℂ := Matrix.of ![![0, -(v 1 : ℂ), -(v 2 : ℂ), -(v 3 : ℂ), -(v 4 : ℂ), -(v 5 : ℂ), -(v 6 : ℂ), -(v 7 : ℂ)],
  ![(v 1 : ℂ), 0, -(v 3 : ℂ), (v 2 : ℂ), -(v 5 : ℂ), (v 4 : ℂ), (v 7 : ℂ), -(v 6 : ℂ)],
  ![(v 2 : ℂ), (v 3 : ℂ), 0, -(v 1 : ℂ), -(v 6 : ℂ), -(v 7 : ℂ), (v 4 : ℂ), (v 5 : ℂ)],
  ![(v 3 : ℂ), -(v 2 : ℂ), (v 1 : ℂ), 0, -(v 7 : ℂ), (v 6 : ℂ), -(v 5 : ℂ), (v 4 : ℂ)],
  ![(v 4 : ℂ), (v 5 : ℂ), (v 6 : ℂ), (v 7 : ℂ), 0, -(v 1 : ℂ), -(v 2 : ℂ), -(v 3 : ℂ)],
  ![(v 5 : ℂ), -(v 4 : ℂ), (v 7 : ℂ), -(v 6 : ℂ), (v 1 : ℂ), 0, (v 3 : ℂ), -(v 2 : ℂ)],
  ![(v 6 : ℂ), -(v 7 : ℂ), -(v 4 : ℂ), (v 5 : ℂ), (v 2 : ℂ), -(v 3 : ℂ), 0, (v 1 : ℂ)],
  ![(v 7 : ℂ), (v 6 : ℂ), -(v 5 : ℂ), -(v 4 : ℂ), (v 3 : ℂ), (v 2 : ℂ), -(v 1 : ℂ), 0]]
def Lm (v : Octonion) : OC →ₗ[ℂ] OC := (skewM v).mulVecLin
def cd (x y : OC) : ℂ := ∑ i, x i * y i
def sq (v : Octonion) : ℂ := ∑ i, (v i : ℂ) * (v i : ℂ)
def oneO := coordinateAxis 0
def unitO := coordinateAxis 1

theorem LM (v : Octonion) (x : OC) (i : Fin 8) :
    Lm v x i = ∑ j, skewM v i j * x j := rfl

theorem oct_exp (v x : Octonion) : octMul v x = ![
  (v 0*x 0 + (-1)*v 1*x 1 + (-1)*v 2*x 2 + 0*(-1)*v 2*x 3 - (-1)*(-1)*v 3*x 3) - ((x 4+0*x 5)*v 4 + (-1)*(-x 5)*v 5 + (-1)*(-x 6)*v 6 + 0*(-1)*(-x 6)*v 7 - (-1)*(-1)*(-x 7)*v 7),
  (v 0*x 1+v 1*x 0+0*v 1*x 1-(-1)*v 2*x 3+(-1)*v 3*x 2) - ((x 4+0*x 5)*v 5+(-x 5)*v 4+0*(-x 5)*v 5-(-1)*(-x 6)*v 7+(-1)*(-x 7)*v 6),
  (v 0*x 2+(-1)*v 1*x 3+v 2*x 0+0*v 2*x 1-(-1)*v 3*x 1) - ((x 4+0*x 5)*v 6+(-1)*(-x 5)*v 7+(-x 6)*v 4+0*(-x 6)*v 5-(-1)*(-x 7)*v 5),
  (v 0*x 3+v 1*x 2+0*v 1*x 3-v 2*x 1+v 3*x 0) - ((x 4+0*x 5)*v 7+(-x 5)*v 6+0*(-x 5)*v 7-(-x 6)*v 5+(-x 7)*v 4),
  (x 4*v 0 + (-1)*x 5*v 1 + (-1)*x 6*v 2 + 0*(-1)*x 6*v 3 - (-1)*(-1)*x 7*v 3) + (v 4*(x 0+0*x 1) + (-1)*v 5*(-x 1) + (-1)*v 6*(-x 2) + 0*(-1)*v 6*(-x 3) - (-1)*(-1)*v 7*(-x 3)),
  (x 4*v 1+x 5*v 0+0*x 5*v 1-(-1)*x 6*v 3+(-1)*x 7*v 2) + (v 4*(-x 1)+v 5*(x 0+0*x 1)+0*v 5*(-x 1)-(-1)*v 6*(-x 3)+(-1)*v 7*(-x 2)),
  (x 4*v 2+(-1)*x 5*v 3+x 6*v 0+0*x 6*v 1-(-1)*x 7*v 1) + (v 4*(-x 2)+(-1)*v 5*(-x 3)+v 6*(x 0+0*x 1)+0*v 6*(-x 1)-(-1)*v 7*(-x 1)),
  (x 4*v 3+x 5*v 2+0*x 5*v 3-x 6*v 1+x 7*v 0) + (v 4*(-x 3)+v 5*(-x 2)+0*v 5*(-x 3)-v 6*(-x 1)+v 7*(x 0+0*x 1))] := rfl

set_option maxHeartbeats 1000000 in
theorem Lreal (v x : Octonion) (hv : v 0 = 0) : Lm v (cv x) = cv (octMul v x) := by
  funext i
  fin_cases i <;> simp [LM,cv,oct_exp,skewM,Fin.sum_univ_succ,hv] <;> ring

theorem skew_zero (v : Octonion) (x : OC) : cd x (Lm v x) = 0 := by
  simp [cd,LM,skewM,Fin.sum_univ_succ]
  ring

theorem cd_self_eig (v : Octonion) (x : OC) (h : Lm v x = (-Complex.I) • x) : cd x x = 0 := by
  have e := skew_zero v x
  rw [h] at e
  apply mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [mul_zero,← e]
  unfold cd
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem sq_real (v : Octonion) : sq v = (dot v v : ℂ) := by
  simp [dot,sq]

theorem sq_ne {v : Octonion} (h : v ≠ 0) : sq v ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hp : 0 < dot v v := sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
  rw [sq_real]
  exact_mod_cast hp.ne'

set_option maxHeartbeats 3000000 in
theorem Lsquare (v : Octonion) (hv : v 0 = 0) (x : OC) :
    Lm v (Lm v x) = (-sq v) • x := by
  funext i
  fin_cases i <;> simp [LM,skewM,sq,hv,Fin.sum_univ_succ] <;> ring

theorem Lkernel (v : Octonion) (hv : v 0 = 0) (hv' : v ≠ 0) (x : OC) (h : Lm v x = 0) :
    x = 0 := by
  have he := Lsquare v hv x
  rw [h,map_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr (sq_ne hv'))

theorem Lplus (v u : Octonion) (x : OC) : Lm (v+u) x = Lm v x + Lm u x := by
  funext i
  simp only [Pi.add_apply,LM,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← add_mul]
  congr 1
  fin_cases i <;> fin_cases j <;> simp [skewM] <;> abel

theorem odd_eigen (v : Octonion) (hv : v 1 ≠ 0) (x : OC)
    (hx : Lm v x = (-Complex.I) • x) (h0 : x 0 = 0) (h2 : x 2 = 0) (h4 : x 4 = 0)
    (h6 : x 6 = 0) : x = 0 := by
  let w : Octonion := ![0,v 1,0,v 3,0,v 5,0,v 7]
  have hw : w ≠ 0 := fun h ↦ hv (congrFun h 1)
  apply Lkernel w rfl hw
  have a := congrFun hx 0
  have b := congrFun hx 2
  have c := congrFun hx 4
  have d := congrFun hx 6
  funext i
  fin_cases i <;> simp [LM,skewM,w,Fin.sum_univ_succ,h0,h2,h4,h6] at a b c d ⊢ <;> assumption

theorem Lunit (v : Octonion) (hv : v 0 = 0) : Lm v (cv oneO) = cv v := by
  funext i
  fin_cases i <;> simp [LM,skewM,cv,oneO,coordinateAxis,Fin.sum_univ_succ,hv]

def full (v : Octonion) (x : OC) := x + Complex.I • Lm v x
theorem full_eig (v : Octonion) (hv : v 0 = 0) (hn : dot v v = 1) (x : OC) :
    Lm v (full v x) = (-Complex.I) • full v x := by
  unfold full
  rw [map_add,map_smul,Lsquare v hv,sq_real,hn,Complex.ofReal_one,smul_add,
    ← mul_smul,← mul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,mul_neg,mul_one,add_comm]

def chop (v : Octonion) (x : OC) := full v x - (full v x 0) • full v (cv oneO)
def extract (v : Octonion) : OC →ₗ[ℂ] V where
  toFun x := fun i ↦ chop v x (![2,4,6] i)
  map_add' x y := by
    funext i
    simp only [chop,full,map_add,smul_add,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' c x := by
    funext i
    simp only [chop,full,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul, RingHom.id_apply]
    ring

theorem chop_zero (v : Octonion) (hv : v 0 = 0) (hn : dot v v = 1) (ho : v 1 ≠ 0)
    (x : OC) (h : extract v x = 0) : chop v x = 0 := by
  have he : Lm v (chop v x) = (-Complex.I) • chop v x := by
    unfold chop
    rw [map_sub,map_smul,full_eig v hv hn,full_eig v hv hn,smul_sub,smul_comm (full v x 0)]
  refine odd_eigen v ho _ he ?_ (congrFun h 0) (congrFun h 1) (congrFun h 2)
  unfold chop full
  rw [Lunit v hv]
  simp [cv,oneO,coordinateAxis,hv]

theorem cd_add (x y z : OC) : cd x (y+z) = cd x y + cd x z := by
  simp [cd,mul_add,sum_add_distrib]
theorem cd_mul (x y : OC) (a : ℂ) : cd x (a • y) = a*cd x y := by
  simp only [cd,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  ring
theorem cd_axis (x : OC) : cd x (cv oneO) = x 0 := by
  simp [cd,cv,oneO,coordinateAxis,Fin.sum_univ_succ]

theorem extract_kernel (v u : Octonion) (hv : v 0 = 0) (hn : dot v v = 1) (ho : v 1 ≠ 0)
    (hu : u 0 = 0) (hne : v+u ≠ 0) (x : OC) (hx : Lm u x = (-Complex.I) • x)
    (h0 : x 0 = 0) (h : extract v x = 0) : x = 0 := by
  have he := sub_eq_zero.mp (chop_zero v hv hn ho x h)
  have ha : full v x 0 = -Complex.I * cd x (cv v) := by
    simp [full,LM,skewM,Fin.sum_univ_succ,h0,cd,cv]
    ring
  have hb := congrArg (cd x) he
  rw [ha] at hb
  unfold full at hb
  rw [Lunit v hv,cd_add,cd_self_eig u _ hx,cd_mul,skew_zero,cd_mul,cd_add,cd_axis,h0,cd_mul] at hb
  have hz : cd x (cv v) = 0 := by
    have ht : cd x (cv v) * cd x (cv v) = 0 := by
      linear_combination -hb + cd x (cv v)^2 * Complex.I_sq
    exact mul_self_eq_zero.mp ht
  rw [ha,hz,mul_zero,zero_smul] at he
  have hl : Lm v x = Complex.I • x := by
    have hm := congrArg (fun y : OC ↦ (-Complex.I) • y) he
    change (-Complex.I) • (x+Complex.I • Lm v x) = (-Complex.I) • (0:OC) at hm
    rw [smul_add,← mul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,smul_zero,neg_smul] at hm
    exact neg_add_eq_zero.mp hm |>.symm
  apply Lkernel (v+u) (by simp [hv,hu]) hne
  rw [Lplus,hl,hx,neg_smul,add_neg_cancel]

theorem oct_unit_l (x : Octonion) : octMul oneO x = x := by
  funext i
  fin_cases i <;> simp [oct_exp,oneO,coordinateAxis]

theorem oct_unit_r (x : Octonion) : octMul x oneO = x := by
  funext i
  fin_cases i <;> simp [oct_exp,oneO,coordinateAxis]

theorem dot_axis (i : Fin 8) (x : Octonion) : dot (coordinateAxis i) x = x i := by
  simp [dot,coordinateAxis]
theorem cd_cv (x y : Octonion) : cd (cv x) (cv y) = (dot x y : ℂ) := by
  simp [cd,cv,dot]

def ex (i : Fin 3) := coordinateAxis (![2,4,6] i)
def ey (i : Fin 3) := octMul unitO (ex i)
theorem ey_sign (i : Fin 3) (a b : Fin 8) :
    ey i a * ey i b = coordinateAxis (![3,5,7] i) a * coordinateAxis (![3,5,7] i) b := by
  have e : ey i = if i = 2 then -coordinateAxis 7 else coordinateAxis (![3,5,7] i) := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [ey,ex,oct_exp,unitO,coordinateAxis]
  rw [e]
  fin_cases i <;> simp

def toTriple (v : Octonion) (F : OctonionFlag) : Triple :=
  fun i j ↦ extract v (full F.1 (cv (F.2 i j)))

theorem ctFull : Continuous (fun p : Octonion × OC ↦ full p.1 p.2) := by
  have ct (i j : Fin 8) : Continuous (fun v : Octonion ↦ skewM v i j) := by
    fin_cases i <;> fin_cases j <;> simp [skewM] <;> fun_prop
  have hl : Continuous (fun p : Octonion × OC ↦ Lm p.1 p.2) := by
    apply continuous_pi
    intro i
    simp only [LM]
    apply continuous_finsetSum
    intro j _
    exact ((ct i j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
  exact continuous_snd.add ((continuous_const (y := Complex.I)).smul hl)

theorem ctTriple (v : Octonion) : Continuous (toTriple v) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (extract v).continuous_of_finiteDimensional.comp (ctFull.comp
    (continuous_fst.prodMk (show Continuous (fun p : OctonionFlag ↦ cv (p.2 i j)) by
      unfold cv; fun_prop)))

theorem three_valid {D : Triple} (v u : Octonion) (hv : v 0 = 0) (hn : dot v v = 1)
    (ho : v 1 ≠ 0) (hu : u 0 = 0) (hne : v+u ≠ 0)
    (w d : Fin 3 → OC) (hw : ∀ i, Lm u (w i) = (-Complex.I) • w i)
    (hz : ∀ i, w i 0 = 0) (he : ∀ i j, cd (d i) (w j) = if i = j then 1 else 0)
    (hc : ∀ i a, ∃ c : ℂ, D i a = c • extract v (w i))
    (hd : ∀ i, ∃ a, D i a ≠ 0) : Valid D := by
  have hp (i) : OnLine (D i) (extract v (w i)) := by
    refine ⟨?_,hd i,hc i⟩
    intro h
    have e := extract_kernel v u hv hn ho hu hne _ (hw i) (hz i) h
    have h1 := he i i
    simp [e,cd] at h1
  refine ⟨fun i ↦ ⟨_,hp i⟩,?_⟩
  intro g hg hdet
  obtain ⟨b,hb,hb0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  let c (i : Fin 3) := b i * ratio (extract v (w i)) (g i)
  let x : OC := ∑ i, c i • w i
  have hx : extract v x = 0 := by
    unfold x
    rw [map_sum]
    funext a
    have ht : ∑ i, b i * g i a = 0 := congrFun hb0 a
    rw [Finset.sum_apply,Pi.zero_apply,← ht]
    apply sum_congr rfl
    intro i _
    rw [map_smul]
    unfold c
    rw [mul_smul,← ((hp i).rel (hg i)).2]
    rfl
  have hk : x = 0 := by
    apply extract_kernel v u hv hn ho hu hne x _ _ hx
    · unfold x
      rw [map_sum,Finset.smul_sum]
      apply sum_congr rfl
      intro i _
      rw [map_smul,hw,smul_comm]
    · simp [x,Finset.sum_apply,hz]
  apply hb
  funext i
  have hi : cd (d i) x = c i := by
    unfold x
    rw [Fin.sum_univ_three,cd_add,cd_add,cd_mul,cd_mul,cd_mul,he,he,he]
    fin_cases i <;> simp
  rw [hk,show cd (d i) 0 = 0 by simp [cd]] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_right ((hp i).rel (hg i)).1

theorem flag_valid (v : Octonion) (hv : v 0 = 0) (hn : dot v v = 1) (ho : v 1 ≠ 0)
    (f : OctonionFlag) (h : IsOctonionFlag f) (hne : v + f.1 ≠ 0) : Valid (toTriple v f) := by
  obtain ⟨A,hm,hi,hf,hp⟩ := h
  have hA : A oneO = oneO := by
    obtain ⟨x,hx⟩ := A.surjective oneO
    simpa only [oct_unit_l,hx,oct_unit_r] using (hm oneO x).symm
  have hr (x : Octonion) : A x 0 = x 0 := by
    have e := hi oneO x
    rw [hA] at e
    simpa only [oneO,dot_axis] using e
  have hu : f.1 0 = 0 := by rw [hf,hr]; simp [coordinateAxis]
  have hs : dot f.1 f.1 = 1 := by rw [hf,hi,dot_axis]; simp [coordinateAxis]
  let X i := A (ex i)
  let Y i := A (ey i)
  let w (i : Fin 3) := full f.1 (cv (X i))
  have hY (i : Fin 3) : Lm f.1 (cv (X i)) = cv (Y i) := by
    rw [Lreal _ _ hu,hf]
    unfold X Y ey unitO
    rw [hm]
  have hw (i) : Lm f.1 (w i) = (-Complex.I) • w i := full_eig _ hu hs _
  have hx (i) : w i 0 = 0 := by
    unfold w full
    rw [hY]
    simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,cv,X,Y,hr]
    fin_cases i <;> simp [ey,unitO,oct_exp,ex,coordinateAxis]
  have he (i j) : cd (cv (X i)) (w j) = if i = j then 1 else 0 := by
    unfold w full
    rw [hY,cd_add,cd_mul,cd_cv,cd_cv]
    unfold X Y
    rw [hi,hi]
    unfold ex
    rw [dot_axis,dot_axis]
    fin_cases i <;> fin_cases j <;> simp [ey,unitO,oct_exp,ex,coordinateAxis]
  have hp' (i : Fin 3) (a : Fin 8) : cv (f.2 i a) =
      (X i a : ℂ) • cv (X i) + (Y i a : ℂ) • cv (Y i) := by
    funext b
    simp only [cv,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hp,X,ex,Y,Complex.ofReal_add,
      Complex.ofReal_mul]
    have es : ey i = if i = 2 then -coordinateAxis 7 else coordinateAxis (![3,5,7] i) := by
      funext j
      fin_cases i <;> fin_cases j <;> simp [ey,ex,oct_exp,unitO,coordinateAxis]
    rw [es]
    fin_cases i <;> simp
  have ha (i a) : toTriple v f i a =
      ((X i a : ℂ) - (Y i a : ℂ)*Complex.I) • extract v (w i) := by
    have hy : full f.1 (cv (Y i)) = (-Complex.I) • w i := by
      rw [← hw]
      unfold w full
      rw [map_add,map_smul,hY]
    have lin (s t : ℂ) : full f.1 (s • cv (X i) + t • cv (Y i)) =
        s • w i + t • full f.1 (cv (Y i)) := by
      unfold w full
      rw [map_add,map_smul,map_smul,smul_add,smul_add,smul_add,smul_comm Complex.I s,
        smul_comm Complex.I t]
      abel
    unfold toTriple
    rw [hp',lin,hy,← mul_smul,← add_smul,map_smul,mul_neg,sub_eq_add_neg]
  apply three_valid v f.1 hv hn ho hu hne w (fun i ↦ cv (X i)) hw hx he
    (fun i a ↦ ⟨_,ha i a⟩)
  intro i
  have hwi : extract v (w i) ≠ 0 := by
    intro hh
    have ez := extract_kernel v _ hv hn ho hu hne _ (hw i) (hx i) hh
    have eh := he i i
    simp [ez,cd] at eh
  have hxi : X i ≠ 0 := by
    intro h0
    have eh := he i i
    simp [h0,cd,cv] at eh
  obtain ⟨a,hna⟩ := Function.ne_iff.mp hxi
  refine ⟨a,?_⟩
  rw [ha]
  apply smul_ne_zero _ hwi
  intro hz
  apply hna
  simpa using congrArg Complex.re hz
end WeylObstruction
end

-- Each test family is covered by a smooth parametrization with five real variables.
-- The union of their images in six coordinates misses a point in the open ball.
noncomputable section
open OMA.S_mo_364015 Finset MeasureTheory
open scoped Real ContDiff Topology ENNReal
namespace WeylObstruction

abbrev Five := Fin 5 → ℝ
abbrev Six := Fin 6 → ℝ
def coords (x : Octonion) : Six := ![x 2,x 3,x 4,x 5,x 6,x 7]
def norm6 (p : Six) := ∑ i, p i * p i
def pole (p : Six) : Octonion :=
  ![0,Real.sqrt (1-norm6 p),p 0,p 1,p 2,p 3,p 4,p 5]
theorem pole_coords (p : Six) : coords (pole p) = p := by
  funext i
  fin_cases i <;> rfl
theorem pole_dot (p : Six) (h : norm6 p < 1) : dot (pole p) (pole p) = 1 := by
  have H := Real.sq_sqrt (sub_nonneg.mpr h.le)
  simp [dot,pole,Fin.sum_univ_succ]
  unfold norm6 at *
  simp [Fin.sum_univ_succ] at *
  linear_combination H

def rawA (x : Five) : UnitaryFrame :=
  composeF (XR (x 0) (x 1) (Complex.exp (Complex.ofRealCLM (x 4)*Complex.I)))
    (UR (Complex.ofRealCLM (x 2),Complex.ofRealCLM (x 3)))

def rawB (x : Five) : UnitaryFrame :=
  composeF (XR (x 0) (x 1) (Complex.exp (Complex.ofRealCLM (x 4)*Complex.I)))
    (TR (x 2) (x 3))

def rawD (x : Amb) : UnitaryFrame :=
  composeF (composeF (X 1 1) (UR x.2)) (fourier x.1)

theorem cdRawA : ContDiff ℝ 1 rawA := by
  exact cdComp.comp (((cdXR.comp (show ContDiff ℝ 1 (fun x : Five ↦
    (x 0,x 1,Complex.exp (Complex.ofRealCLM (x 4)*Complex.I))) by fun_prop))).prodMk
      (cdUR.comp (show ContDiff ℝ 1 (fun x : Five ↦
        (Complex.ofRealCLM (x 2),Complex.ofRealCLM (x 3))) by fun_prop)))

theorem cdRawB : ContDiff ℝ 1 rawB := by
  exact cdComp.comp ((cdXR.comp (show ContDiff ℝ 1 (fun x : Five ↦
    (x 0,x 1,Complex.exp (Complex.ofRealCLM (x 4)*Complex.I))) by fun_prop)).prodMk
      (cdTR.comp (show ContDiff ℝ 1 (fun x : Five ↦ (x 2,x 3)) by fun_prop)))

theorem cdRawD : ContDiff ℝ 1 rawD :=
  cdComp.comp ((cdComp.comp (contDiff_const.prodMk (cdUR.comp contDiff_snd))).prodMk
    (cdFourier.comp contDiff_fst))

theorem ctDiskA : Continuous diskA := by
  have he := ctEast
  have hw := ctWest
  exact cdComp.continuous.comp ((cdXR.continuous.comp
    (show Continuous (fun p : Disc ↦ (west p.1,east p.1,(p.2.2:ℂ))) by fun_prop)).prodMk
      (cdUR.continuous.comp (show Continuous (fun p : Disc ↦ realPair p.2.1) by
        unfold realPair; fun_prop)))

theorem ctDiskB : Continuous diskB := by
  have he := ctEast
  have hw := ctWest
  exact cdComp.continuous.comp ((cdXR.continuous.comp
    (show Continuous (fun p : Disc ↦ (west p.1,east p.1,(p.2.2:ℂ))) by fun_prop)).prodMk
      (cdTR.continuous.comp (show Continuous (fun p : Disc ↦ (west p.2.1,east p.2.1)) by fun_prop)))

theorem raw_image (p : Disc) : ∃ x, rawA x = diskA p ∧ rawB x = diskB p := by
  rcases p with ⟨s,r,z⟩
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  exact ⟨![west s,east s,west r,east r,t],rfl,rfl⟩

theorem small_compl (A B : Five → Six) (D : Amb → Six) (ha : ContDiff ℝ 1 A)
    (hb : ContDiff ℝ 1 B) (hd : ContDiff ℝ 1 D) :
    ∃ p : Six, norm6 p < 1 ∧ p ∉ Set.range A ∧ p ∉ Set.range B ∧ p ∉ Set.range D := by
  have hu : dimH (Set.range A ∪ Set.range B ∪ Set.range D) < Module.finrank ℝ Six := by
    rw [dimH_union,dimH_union]
    apply lt_of_le_of_lt (max_le_max (max_le_max ha.dimH_range_le hb.dimH_range_le)
      hd.dimH_range_le)
    norm_num [Five,Six,Amb,Module.finrank_prod,Complex.finrank_real_complex]
  have dense := dense_compl_of_dimH_lt_finrank hu
  have hn : IsOpen {x | norm6 x < 1} := isOpen_lt (by unfold norm6; fun_prop) continuous_const
  obtain ⟨p,hp,h⟩ := dense.exists_mem_open hn ⟨0,by simp [norm6]⟩
  exact ⟨p,h,fun ha ↦ hp (.inl (.inl ha)),fun hb ↦ hp (.inl (.inr hb)),fun hd ↦ hp (.inr hd)⟩

theorem common_pole (F : UnitaryFlag → OctonionFlag) (hc : ContDiff ℝ ∞ F) :
    ∃ v : Octonion, v 0 = 0 ∧ dot v v = 1 ∧ v 1 ≠ 0 ∧
      (∀ p, v + (F (flag (diskA p))).1 ≠ 0) ∧ (∀ p, v + (F (flag (diskB p))).1 ≠ 0) ∧
      ∀ p, v + (F (flag (actionF p))).1 ≠ 0 := by
  let G (x : UnitaryFrame) := coords (-(F (flag x)).1)
  have hg : ContDiff ℝ 1 G := by
    have hq : ContDiff ℝ 1 (fun p : OctonionFlag ↦ coords (-p.1)) := by
      apply contDiff_pi.mpr
      intro i
      fin_cases i <;> simp [coords] <;> fun_prop
    exact hq.comp ((hc.of_le (by simp)).comp cdFlag)
  obtain ⟨p,hp,ha,hb,hd⟩ := small_compl _ _ _ (hg.comp cdRawA) (hg.comp cdRawB) (hg.comp cdRawD)
  refine ⟨pole p,rfl,pole_dot p hp,(Real.sqrt_pos.mpr (sub_pos.mpr hp)).ne',?_,?_,?_⟩
  · intro y he
    obtain ⟨x,hx,_⟩ := raw_image y
    apply ha
    refine ⟨x,?_⟩
    unfold Function.comp G
    rw [hx,← eq_neg_of_add_eq_zero_left he,pole_coords]
  · intro y he
    obtain ⟨x,_,hx⟩ := raw_image y
    apply hb
    refine ⟨x,?_⟩
    unfold Function.comp G
    rw [hx,← eq_neg_of_add_eq_zero_left he,pole_coords]
  · intro y he
    apply hd
    refine ⟨incl y,?_⟩
    change coords (-(F (flag (actionF y))).1) = p
    rw [← eq_neg_of_add_eq_zero_left he,pole_coords]
end WeylObstruction
end


open OMA.S_mo_364015
namespace WeylObstruction

theorem continuous_actionF : Continuous actionF := by
  have e : actionF = rawD ∘ incl := by
    funext p
    simp only [Function.comp_apply, actionF, baseH, rawD, incl]
  exact e.symm ▸ (cdRawD.continuous.comp ctIncl)

theorem impossible_at (G : UnitaryFrame → Triple)
    (ct : Continuous G) (eq : ∀ M N, flag M = flag N → G M = G N)
    (perm : ∀ M, IsUnitaryFrame M → ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 3),
      G (shiftF M σ) i = G M (σ i))
    (va : ∀ p, Valid (G (diskA p))) (vb : ∀ p, Valid (G (diskB p)))
    (vd : ∀ p, Valid (G (actionF p))) : False := by
  have ca : Continuous (fun p ↦ G (diskA p)) := ct.comp ctDiskA
  have cb : Continuous (fun p ↦ G (diskB p)) := ct.comp ctDiskB
  have cc : Continuous (fun p ↦ G (actionF p)) := ct.comp continuous_actionF
  refine impossible (fun p ↦ G (diskA p)) (fun p ↦ G (diskB p)) (fun p ↦ G (actionF p)) ca cb cc va vb vd (fun r z ↦ eq _ _ (da_zero r z))
    (fun z ↦ eq _ _ (da_one z)) (fun r z ↦ eq _ _ (db_zero r z)) (fun r z ↦ eq _ _ (db_one r z))
    (fun s z ↦ congrArg G (d_common s z)) ?_ ?_ ?_ ?_
  · intro s z i
    exact (congrFun (eq _ _ (da_swap s z)) i).trans (perm _ (da_ok (s,0,z)) sw i)
  · intro s z i
    exact (congrFun (eq _ _ (db_swap s z)) i).trans (perm _ (da_ok (s,0,z)) tailSw i)
  · intro r a b
    exact (congrArg G (action_one (point r a b))).trans (eq _ _ (hopf_disk r a b))
  · intro u i
    exact (congrFun (congrArg G (action_zero u)) i).trans (perm _ (action_ok (0,u)) cyc i)

theorem toTriple_relabel (v : Octonion) (f g : OctonionFlag) (σ : Equiv.Perm (Fin 3))
    (e : g = (f.1,fun j ↦ f.2 (σ j))) (i : Fin 3) : toTriple v g i = toTriple v f (σ i) := by
  subst g
  rfl

end WeylObstruction

open WeylObstruction
open OMA.S_mo_364015 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364015.main) := by
  rintro ⟨F,hc,h⟩
  obtain ⟨v,hv,hn,ho,ha,hb,hd⟩ := common_pole F hc
  let G (C : UnitaryFrame) := toTriple v (F (flag C))
  have ct : Continuous G := (ctTriple v).comp (hc.continuous.comp cdFlag.continuous)
  have eq (M N : UnitaryFrame) (he : flag M = flag N) : G M = G N := by
    unfold G
    rw [he]
  have perm (M : UnitaryFrame) (hm : IsUnitaryFrame M) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
      G (shiftF M σ) i = G M (σ i) := by
    exact toTriple_relabel v _ _ σ ((h M hm).2.1 σ.symm) i
  exact impossible_at G ct eq perm
    (fun p ↦ flag_valid v hv hn ho _ (h _ (da_ok p)).1 (ha p))
    (fun p ↦ flag_valid v hv hn ho _ (h _ (db_ok p)).1 (hb p))
    (fun p ↦ flag_valid v hv hn ho _ (h _ (action_ok p)).1 (hd p))
