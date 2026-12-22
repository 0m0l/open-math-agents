import OMAStatements.S_mo_275492

-- Problem: mo-275492

-- Source: https://mathoverflow.net/questions/275492

-- Credit: @Eloitor (formal statement), Sebastien Palcoux (question)

/-!
# A counterexample to MO-275492
Each stage is a two-sided chain of globular spheres. One formerly unit-sized
component shrinks at each step, and the new geodesics force the prescribed
rigidity. In the completion the positive chain accumulates and its two
semicircle paths give a loop. Any filling of the loop misses the high part
of some component, where projection to its base circle detects winding one.
-/

-- MO275492Suspension
section

namespace MO275492

open Set

/-- The two ends of the product are collapsed separately. -/
inductive Susp (A : Type)
  | south
  | north
  | mid (a : A) (s : Set.Ioo (-1 : ℝ) 1)

namespace Susp

variable {A : Type}

def height : Susp A → ℝ
  | south => -1
  | north => 1
  | mid _ s => s

def base (a₀ : A) : Susp A → A
  | south => a₀
  | north => a₀
  | mid a _ => a

def eqtr (a : A) : Susp A := mid a ⟨0, by constructor <;> norm_num⟩

theorem height_nonneg_succ (x : Susp A) : 0 ≤ 1 + x.height := by
  cases x with
  | south => norm_num [height]
  | north => norm_num [height]
  | mid a s => change 0 ≤ 1 + (s : ℝ); linarith [s.property.1]

theorem height_le_one (x : Susp A) : x.height ≤ 1 := by
  cases x with
  | south => norm_num [height]
  | north => norm_num [height]
  | mid a s => exact s.property.2.le

theorem height_eq_south {x : Susp A} : x.height = -1 → x = south := by
  cases x with
  | south => simp
  | north => norm_num [height]
  | mid a s => intro h; exfalso; exact (ne_of_gt s.property.1) h

theorem height_eq_north {x : Susp A} : x.height = 1 → x = north := by
  cases x with
  | south => norm_num [height]
  | north => simp
  | mid a s => intro h; exfalso; exact (ne_of_lt s.property.2) h

theorem ext_height_base (a₀ : A) {x y : Susp A}
    (hh : x.height = y.height) (hb : x.base a₀ = y.base a₀) : x = y := by
  cases x with
  | south => exact (height_eq_south hh.symm).symm
  | north => exact (height_eq_north hh.symm).symm
  | mid a s =>
    cases y with
    | south => exact height_eq_south hh
    | north => exact height_eq_north hh
    | mid b t =>
      have hst : s = t := Subtype.ext hh
      have hab : a = b := hb
      subst b
      subst t
      rfl

/-- Quotient from the closed product, using the two special endpoint constructors. -/
noncomputable def q (a : A) (s : Set.Icc (-1 : ℝ) 1) : Susp A :=
  if h₁ : (s : ℝ) = -1 then south else
  if h₂ : (s : ℝ) = 1 then north else
  mid a ⟨s, lt_of_le_of_ne s.property.1 (Ne.symm h₁),
    lt_of_le_of_ne s.property.2 h₂⟩

theorem height_q (a : A) (s : Set.Icc (-1 : ℝ) 1) : (q a s).height = s := by
  unfold q
  split
  · rename_i h; exact h.symm
  · split
    · rename_i h; exact h.symm
    · rfl

theorem q_surjective [Nonempty A] : Function.Surjective (fun p : A × Set.Icc (-1 : ℝ) 1 => q p.1 p.2) := by
  classical
  let a₀ : A := Classical.choice ‹Nonempty A›
  intro x
  cases x with
  | south => exact ⟨(a₀, ⟨-1, by constructor <;> norm_num⟩), by simp [q]⟩
  | north => exact ⟨(a₀, ⟨1, by constructor <;> norm_num⟩), by norm_num [q]⟩
  | mid a s =>
    refine ⟨(a, ⟨s, s.property.1.le, s.property.2.le⟩), ?_⟩
    simp [q, ne_of_gt s.property.1, ne_of_lt s.property.2]

section Metric

variable [MetricSpace A]

noncomputable def direct (a₀ : A) (R : ℝ) (x y : Susp A) : ℝ :=
  max (dist (x.base a₀) (y.base a₀)) (R * |x.height - y.height|)

noncomputable def up (R : ℝ) (x : Susp A) : ℝ := R * (1 - x.height)
noncomputable def down (R : ℝ) (x : Susp A) : ℝ := R * (1 + x.height)

noncomputable def rho (a₀ : A) (R : ℝ) (x y : Susp A) : ℝ :=
  min (direct a₀ R x y) (min (up R x + up R y) (down R x + down R y))

theorem up_nonneg (R : ℝ) (hR : 0 ≤ R) (x : Susp A) : 0 ≤ up R x :=
  mul_nonneg hR (sub_nonneg.mpr x.height_le_one)

theorem down_nonneg (R : ℝ) (hR : 0 ≤ R) (x : Susp A) : 0 ≤ down R x :=
  mul_nonneg hR x.height_nonneg_succ

theorem rho_nonneg (a₀ : A) (R : ℝ) (hR : 0 ≤ R) (x y : Susp A) :
    0 ≤ rho a₀ R x y :=
  le_min (le_max_of_le_left dist_nonneg)
    (le_min (add_nonneg (up_nonneg _ hR _) (up_nonneg _ hR _))
      (add_nonneg (down_nonneg _ hR _) (down_nonneg _ hR _)))

theorem rho_eq_direct_or_tips (a₀ : A) (R : ℝ) (x y : Susp A) :
    rho a₀ R x y = direct a₀ R x y ∨
    rho a₀ R x y = up R x + up R y ∨
    rho a₀ R x y = down R x + down R y := by
  simp only [rho, min_def]
  split_ifs <;> simp_all

theorem rho_self (a₀ : A) (R : ℝ) (hR : 0 ≤ R) (x : Susp A) :
    rho a₀ R x x = 0 := by
  apply le_antisymm _ (rho_nonneg _ _ hR _ _)
  calc
    rho a₀ R x x ≤ direct a₀ R x x := min_le_left _ _
    _ = 0 := by simp [direct]

theorem rho_comm (a₀ : A) (R : ℝ) (x y : Susp A) :
    rho a₀ R x y = rho a₀ R y x := by
  simp only [rho, direct, dist_comm (x.base a₀), abs_sub_comm x.height,
    add_comm (up R x), add_comm (down R x)]

theorem rho_eq_zero (a₀ : A) (R : ℝ) (hR : 0 < R) {x y : Susp A}
    (h : rho a₀ R x y = 0) : x = y := by
  rcases rho_eq_direct_or_tips a₀ R x y with hd | hu | hl
  · have hz : direct a₀ R x y = 0 := hd.symm.trans h
    have hbase : dist (x.base a₀) (y.base a₀) = 0 :=
      le_antisymm ((le_max_left _ _).trans_eq hz) dist_nonneg
    have huv : R * |x.height - y.height| = 0 :=
      le_antisymm ((le_max_right _ _).trans_eq hz) (mul_nonneg hR.le (abs_nonneg _))
    have hheight : x.height = y.height := by
      have hz' := (mul_eq_zero.mp huv).resolve_left hR.ne'
      exact sub_eq_zero.mp (abs_eq_zero.mp hz')
    exact ext_height_base a₀ hheight (dist_eq_zero.mp hbase)
  · have hz := hu.symm.trans h
    have hx : up R x = 0 := by linarith [up_nonneg R hR.le x, up_nonneg R hR.le y]
    have hy : up R y = 0 := by linarith [up_nonneg R hR.le x, up_nonneg R hR.le y]
    have get {z : Susp A} (hz' : up R z = 0) : z = north := by
      apply height_eq_north
      have := (mul_eq_zero.mp hz').resolve_left hR.ne'
      linarith
    exact (get hx).trans (get hy).symm
  · have hz := hl.symm.trans h
    have hx : down R x = 0 := by linarith [down_nonneg R hR.le x, down_nonneg R hR.le y]
    have hy : down R y = 0 := by linarith [down_nonneg R hR.le x, down_nonneg R hR.le y]
    have get {z : Susp A} (hz' : down R z = 0) : z = south := by
      apply height_eq_south
      have := (mul_eq_zero.mp hz').resolve_left hR.ne'
      linarith
    exact (get hx).trans (get hy).symm

theorem direct_triangle (a₀ : A) (R : ℝ) (hR : 0 ≤ R) (x y z : Susp A) :
    direct a₀ R x z ≤ direct a₀ R x y + direct a₀ R y z := by
  unfold direct
  apply max_le
  · exact (dist_triangle _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · have hmul := mul_le_mul_of_nonneg_left (abs_sub_le x.height y.height z.height) hR
    rw [mul_add] at hmul
    exact hmul.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem direct_le_twice (a₀ : A) (R : ℝ) (hR : 0 ≤ R)
    (hdiam : ∀ a b : A, dist a b ≤ 2 * R) (x y : Susp A) :
    direct a₀ R x y ≤ 2 * R := by
  apply max_le (hdiam _ _)
  have hxy : |x.height - y.height| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [x.height_nonneg_succ, x.height_le_one,
      y.height_nonneg_succ, y.height_le_one]
  exact (mul_le_mul_of_nonneg_left hxy hR).trans_eq (by ring)

theorem up_le_direct_add (a₀ : A) (R : ℝ) (hR : 0 ≤ R) (x y : Susp A) :
    up R x ≤ direct a₀ R x y + up R y := by
  have hxy := mul_le_mul_of_nonneg_left (neg_abs_le (x.height - y.height)) hR
  have hd : R * |x.height - y.height| ≤ direct a₀ R x y := le_max_right _ _
  unfold up
  nlinarith

theorem down_le_direct_add (a₀ : A) (R : ℝ) (hR : 0 ≤ R) (x y : Susp A) :
    down R x ≤ direct a₀ R x y + down R y := by
  have hxy := mul_le_mul_of_nonneg_left (le_abs_self (x.height - y.height)) hR
  have hd : R * |x.height - y.height| ≤ direct a₀ R x y := le_max_right _ _
  unfold down
  nlinarith

theorem direct_comm (a₀ : A) (R : ℝ) (x y : Susp A) :
    direct a₀ R x y = direct a₀ R y x := by
  simp only [direct, dist_comm (x.base a₀), abs_sub_comm x.height]

theorem rho_triangle (a₀ : A) (R : ℝ) (hR : 0 ≤ R)
    (hdiam : ∀ a b : A, dist a b ≤ 2 * R) (x y z : Susp A) :
    rho a₀ R x z ≤ rho a₀ R x y + rho a₀ R y z := by
  have hd : rho a₀ R x z ≤ direct a₀ R x z := min_le_left _ _
  have hu : rho a₀ R x z ≤ up R x + up R z :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hl : rho a₀ R x z ≤ down R x + down R z :=
    (min_le_right _ _).trans (min_le_right _ _)
  rcases rho_eq_direct_or_tips a₀ R x y with hxy | hxy | hxy <;>
    rcases rho_eq_direct_or_tips a₀ R y z with hyz | hyz | hyz <;> rw [hxy, hyz]
  · exact hd.trans (direct_triangle _ _ hR _ _ _)
  · linarith [up_le_direct_add a₀ R hR x y]
  · linarith [down_le_direct_add a₀ R hR x y]
  · linarith [up_le_direct_add a₀ R hR z y, direct_comm a₀ R z y]
  · linarith [up_nonneg R hR y]
  · have h := hd.trans (direct_le_twice _ _ hR hdiam x z)
    have hSum : up R y + down R y = 2 * R := by unfold up down; ring
    linarith [up_nonneg R hR x, down_nonneg R hR z]
  · linarith [down_le_direct_add a₀ R hR z y, direct_comm a₀ R z y]
  · have h := hd.trans (direct_le_twice _ _ hR hdiam x z)
    have hSum : up R y + down R y = 2 * R := by unfold up down; ring
    linarith [down_nonneg R hR x, up_nonneg R hR z]
  · linarith [down_nonneg R hR y]

noncomputable def metric (a₀ : A) (R : ℝ) (hR : 0 < R)
    (hdiam : ∀ a b : A, dist a b ≤ 2 * R) : MetricSpace (Susp A) where
  dist := rho a₀ R
  dist_self := rho_self a₀ R hR.le
  dist_comm := rho_comm a₀ R
  dist_triangle := rho_triangle a₀ R hR.le hdiam
  eq_of_dist_eq_zero := rho_eq_zero a₀ R hR

theorem rho_north (a₀ : A) {R : ℝ} (hR : 0 ≤ R) (x : Susp A) :
    rho a₀ R x north = up R x := by
  have hx₁ : 0 ≤ 1 - x.height := sub_nonneg.mpr x.height_le_one
  have hx₂ : -1 ≤ x.height := by linarith [x.height_nonneg_succ]
  have hd : up R x ≤ direct a₀ R x north := by
    apply le_max_of_le_right
    change R * (1 - x.height) ≤ R * |x.height - 1|
    rw [abs_of_nonpos (sub_nonpos.mpr x.height_le_one), neg_sub]
  have hh : up R x ≤ down R x + down R (north : Susp A) := by
    change R * (1 - x.height) ≤ R * (1 + x.height) + R * (1 + 1)
    nlinarith [mul_nonneg hR x.height_nonneg_succ]
  unfold rho
  have hun : up R (north : Susp A) = 0 := by norm_num [up, height]
  rw [hun, add_zero, min_eq_left hh, min_eq_right hd]

theorem rho_south (a₀ : A) {R : ℝ} (hR : 0 ≤ R) (x : Susp A) :
    rho a₀ R x south = down R x := by
  have hx₂ : -1 ≤ x.height := by linarith [x.height_nonneg_succ]
  have hd : down R x ≤ direct a₀ R x south := by
    apply le_max_of_le_right
    change R * (1 + x.height) ≤ R * |x.height - (-1)|
    have he : x.height - (-1) = 1 + x.height := by ring
    rw [he, abs_of_nonneg x.height_nonneg_succ]
  have hh : down R x ≤ up R x + up R (south : Susp A) := by
    change R * (1 + x.height) ≤ R * (1 - x.height) + R * (1 - (-1))
    nlinarith [mul_nonneg hR (sub_nonneg.mpr x.height_le_one)]
  unfold rho
  have hds : down R (south : Susp A) = 0 := by norm_num [down, height]
  rw [hds, add_zero, min_eq_right hh, min_eq_right hd]

theorem rho_eqtr (a₀ : A) {R : ℝ} (hdiam : ∀ a b : A, dist a b ≤ 2 * R) (a b : A) :
    rho a₀ R (eqtr a) (eqtr b) = dist a b := by
  have hh : dist a b ≤ R + R := by linarith [hdiam a b]
  simp [rho, direct, up, down, eqtr, height, base, max_eq_left dist_nonneg, min_eq_left hh]

theorem rho_q_le (a₀ : A) {R : ℝ} (hR : 0 ≤ R) (a b : A)
    (s t : Set.Icc (-1 : ℝ) 1) :
    rho a₀ R (q a s) (q b t) ≤ max (dist a b) (R * |(s : ℝ) - t|) := by
  rcases (lt_or_eq_of_le s.property.1) with hs | hs
  · rcases lt_or_eq_of_le s.property.2 with hs' | hs'
    · rcases lt_or_eq_of_le t.property.1 with ht | ht
      · rcases lt_or_eq_of_le t.property.2 with ht' | ht'
        · have hd : direct a₀ R (q a s) (q b t) =
              max (dist a b) (R * |(s : ℝ) - t|) := by
            simp [direct, height, q, base, ne_of_gt hs, ne_of_lt hs',
              ne_of_gt ht, ne_of_lt ht']
          exact (min_le_left _ _).trans_eq hd
        · have hh : q b t = north := height_eq_north ((height_q b t).trans ht')
          rw [hh, rho_north _ hR, up, height_q, ht',
            abs_of_nonpos (sub_nonpos.mpr s.property.2), neg_sub]
          exact le_max_right _ _
      · have hh : q b t = south := height_eq_south ((height_q b t).trans ht.symm)
        rw [hh, rho_south _ hR, down, height_q, ← ht,
          abs_of_nonneg (sub_nonneg.mpr s.property.1)]
        exact le_max_of_le_right (by ring_nf <;> rfl)
    · have hh : q a s = north := height_eq_north ((height_q a s).trans hs')
      rw [hh, rho_comm, rho_north _ hR, up, height_q, hs',
        abs_of_nonneg (sub_nonneg.mpr t.property.2)]
      exact le_max_right _ _
  · have hh : q a s = south := height_eq_south ((height_q a s).trans hs.symm)
    rw [hh, rho_comm, rho_south _ hR, down, height_q, ← hs,
      abs_of_nonpos (sub_nonpos.mpr t.property.1), neg_sub]
    exact le_max_of_le_right (by ring_nf <;> rfl)


theorem lipschitz_q (a₀ : A) {R : ℝ} (hR : 0 < R)
    (hdiam : ∀ a b : A, dist a b ≤ 2 * R) :
    letI := metric a₀ R hR hdiam
    LipschitzWith ⟨max 1 R, le_max_of_le_left zero_le_one⟩
      (fun p : A × Set.Icc (-1 : ℝ) 1 => q p.1 p.2) := by
  letI := metric a₀ R hR hdiam
  apply LipschitzWith.of_dist_le_mul
  intro p u
  change rho a₀ R (q p.1 p.2) (q u.1 u.2) ≤ max 1 R *
    max (dist p.1 u.1) |(p.2 : ℝ) - u.2|
  refine (rho_q_le a₀ hR.le p.1 u.1 p.2 u.2).trans ?_
  apply max_le
  · calc
      dist p.1 u.1 ≤ max (dist p.1 u.1) |(p.2 : ℝ) - u.2| := le_max_left _ _
      _ ≤ max 1 R * max (dist p.1 u.1) |(p.2 : ℝ) - u.2| := by
        exact le_mul_of_one_le_left
          (le_max_of_le_left dist_nonneg) (le_max_left _ _)
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _)
      (abs_nonneg _) (le_max_of_le_left zero_le_one)

theorem compactSpace [CompactSpace A] (a₀ : A) {R : ℝ} (hR : 0 < R)
     (hdiam : ∀ a b : A, dist a b ≤ 2 * R) :
     letI := metric a₀ R hR hdiam
     CompactSpace (Susp A) := by
  letI := metric a₀ R hR hdiam
  letI : Nonempty A := ⟨a₀⟩
  rw [← isCompact_univ_iff, ← q_surjective.range_eq]
  exact isCompact_range (lipschitz_q a₀ hR hdiam).continuous

theorem rho_mono {m m' : MetricSpace A} (a₀ : A) {R R' : ℝ}
    (hR : R ≤ R') (h : ∀ a b : A, @dist A m.toDist a b ≤ @dist A m'.toDist a b)
    (x y : Susp A) : @rho A m a₀ R x y ≤ @rho A m' a₀ R' x y := by
  unfold rho direct up down
  refine min_le_min (max_le_max (h _ _) (mul_le_mul_of_nonneg_right hR (abs_nonneg _))) ?_
  refine min_le_min (add_le_add ?_ ?_) (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr x.height_le_one)
  · exact mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr y.height_le_one)
  · exact mul_le_mul_of_nonneg_right hR x.height_nonneg_succ
  · exact mul_le_mul_of_nonneg_right hR y.height_nonneg_succ


end Metric

end Susp

end MO275492

end

-- MO275492Segments
section

namespace MO275492

open Set

/-- The exact geodesic convention of the target. -/
def Segment {A : Type} [MetricSpace A] (x y : A) (γ : unitInterval → A) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧ ∀ s t, dist (γ s) (γ t) = dist s t * dist x y

theorem Segment.of_le {A : Type} [MetricSpace A] {x y : A} {γ : unitInterval → A}
    (h0 : γ 0 = x) (h1 : γ 1 = y)
    (hγ : ∀ s t, dist (γ s) (γ t) ≤ dist s t * dist x y) :
    Segment x y γ := by
  refine ⟨h0, h1, fun s t => le_antisymm (hγ s t) ?_⟩
  have aux : ∀ a b : unitInterval, a ≤ b → dist a b * dist x y ≤ dist (γ a) (γ b) := by
    intro a b hab
    have ha := hγ 0 a
    have hb := hγ b 1
    rw [h0] at ha
    rw [h1] at hb
    have ha' : dist x (γ a) ≤ (a : ℝ) * dist x y := by
      change dist x (γ a) ≤ |0 - (a : ℝ)| * dist x y at ha
      rwa [zero_sub, abs_neg, abs_of_nonneg a.property.1] at ha
    have hb' : dist (γ b) y ≤ (1 - (b : ℝ)) * dist x y := by
      change dist (γ b) y ≤ |(b : ℝ) - 1| * dist x y at hb
      rwa [abs_of_nonpos (sub_nonpos.mpr b.property.2), neg_sub] at hb
    have hdist : dist a b = (b : ℝ) - a := by
      change |(a : ℝ) - b| = _
      rw [abs_of_nonpos (sub_nonpos.mpr (show (a : ℝ) ≤ (b : ℝ) from hab)), neg_sub]
    rw [hdist]
    linarith [dist_triangle x (γ a) y, dist_triangle (γ a) (γ b) y]
  rcases le_total s t with hst | hts
  · exact aux s t hst
  · rw [dist_comm s t, dist_comm (γ s) (γ t)]
    exact aux t s hts

namespace Susp

variable {A : Type} [MetricSpace A]

def hpoint (x : Susp A) : Set.Icc (-1 : ℝ) 1 :=
  ⟨x.height, by linarith [x.height_nonneg_succ], x.height_le_one⟩

theorem q_hpoint (a₀ : A) (x : Susp A) : q (x.base a₀) x.hpoint = x := by
  cases x with
  | south => simp [q, base, hpoint, height]
  | north => norm_num [q, base, hpoint, height]
  | mid a s => simp [q, base, hpoint, height, ne_of_gt s.property.1, ne_of_lt s.property.2]

theorem rho_north_le_direct_tip (a₀ : A) {R : ℝ} (x y : Susp A) :
    rho a₀ R x y ≤ up R x + up R y :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem rho_south_le_direct_tip (a₀ : A) {R : ℝ} (x y : Susp A) :
    rho a₀ R x y ≤ down R x + down R y :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem segment_direct (a₀ : A) {R : ℝ} (hR : 0 < R)
    (hdiam : ∀ a b : A, dist a b ≤ 2 * R) (x y : Susp A)
    (hh : rho a₀ R x y = direct a₀ R x y)
    (hg : ∃ γ, Segment (x.base a₀) (y.base a₀) γ) :
    letI := metric a₀ R hR hdiam
    ∃ γ, Segment x y γ := by
  letI := metric a₀ R hR hdiam
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hg
  let heightAt (t : unitInterval) : Set.Icc (-1 : ℝ) 1 :=
    ⟨(1 - (t : ℝ)) * x.height + (t : ℝ) * y.height, by
       have hx : -1 ≤ x.height := by linarith [x.height_nonneg_succ]
       have hy : -1 ≤ y.height := by linarith [y.height_nonneg_succ]
       constructor
       · nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr t.property.2),
          mul_le_mul_of_nonneg_left hy t.property.1]
       · nlinarith [mul_le_mul_of_nonneg_left x.height_le_one (sub_nonneg.mpr t.property.2),
          mul_le_mul_of_nonneg_left y.height_le_one t.property.1]⟩
  let f : unitInterval → Susp A := fun t => q (γ t) (heightAt t)
  refine ⟨f, Segment.of_le ?_ ?_ ?_⟩
  · have hi : heightAt 0 = x.hpoint := Subtype.ext (by simp [heightAt, hpoint])
    change q (γ 0) (heightAt 0) = x
    rw [hγ0, hi, q_hpoint]
  · have hi : heightAt 1 = y.hpoint := Subtype.ext (by simp [heightAt, hpoint])
    change q (γ 1) (heightAt 1) = y
    rw [hγ1, hi, q_hpoint]
  · intro s t
    change rho a₀ R (q (γ s) (heightAt s)) (q (γ t) (heightAt t)) ≤
      dist s t * rho a₀ R x y
    have hsub : ((heightAt s : ℝ) - heightAt t) =
        ((s : ℝ) - t) * (y.height - x.height) := by dsimp [heightAt]; ring
    refine (rho_q_le a₀ hR.le _ _ _ _).trans ?_
    rw [hsub, abs_mul, hγ, hh]
    apply max_le
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) dist_nonneg
    · have hst : |(s : ℝ) - t| = dist s t := rfl
      rw [hst, abs_sub_comm y.height]
      calc
        R * (dist s t * |x.height - y.height|) =
            dist s t * (R * |x.height - y.height|) := by ring
        _ ≤ dist s t * direct a₀ R x y :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) dist_nonneg

theorem segment_north (a₀ : A) {R : ℝ} (hR : 0 < R)
    (hdiam : ∀ a b : A, dist a b ≤ 2 * R) (x y : Susp A)
    (hh : rho a₀ R x y = up R x + up R y) :
    letI := metric a₀ R hR hdiam
    ∃ γ, Segment x y γ := by
  letI := metric a₀ R hR hdiam
  let A₀ := up R x
  let B₀ := up R y
  let D := A₀ + B₀
  have ha₀ : 0 ≤ A₀ := up_nonneg _ hR.le _
  have hb₀ : 0 ≤ B₀ := up_nonneg _ hR.le _
  have hD : 0 ≤ D := add_nonneg ha₀ hb₀
  have ha₁ : A₀ ≤ 2 * R := by
    dsimp [A₀, up]
    have hh' : 1 - x.height ≤ 2 := by linarith [x.height_nonneg_succ]
    exact (mul_le_mul_of_nonneg_left hh' hR.le).trans_eq (by ring)
  have hb₁ : B₀ ≤ 2 * R := by
    dsimp [B₀, up]
    have hh' : 1 - y.height ≤ 2 := by linarith [y.height_nonneg_succ]
    exact (mul_le_mul_of_nonneg_left hh' hR.le).trans_eq (by ring)
  let p (t : unitInterval) : ℝ := D * (t : ℝ) - A₀
  have hpLo (t : unitInterval) : -A₀ ≤ p t := by
    dsimp [p]
    linarith [mul_nonneg hD t.property.1]
  have hpHi (t : unitInterval) : p t ≤ B₀ := by
    have ht := mul_le_mul_of_nonneg_left t.property.2 hD
    dsimp [p, D] at *
    linarith
  let u (t : unitInterval) : Set.Icc (-1 : ℝ) 1 :=
    ⟨1 - |p t| / R, by
      constructor
      · have h3 : |p t| ≤ 2 * R :=
          abs_le.mpr ⟨by linarith [hpLo t], (hpHi t).trans hb₁⟩
        have := (div_le_iff₀ hR).mpr h3
        linarith
      · linarith [div_nonneg (abs_nonneg (p t)) hR.le]⟩
  let b (t : unitInterval) : A := if p t ≤ 0 then x.base a₀ else y.base a₀
  let f (t : unitInterval) : Susp A := q (b t) (u t)
  have hU (t : unitInterval) : up R (f t) = |p t| := by
    rw [show up R (f t) = R * (1 - (f t).height) from rfl, show (f t).height = u t from height_q _ _]
    change R * (1 - (1 - |p t| / R)) = |p t|
    field_simp
    ring
  have hp0 : p 0 = -A₀ := by simp [p]
  have hp1 : p 1 = B₀ := by simp [p, D]
  have hf0 : f 0 = x := by
    have hb : b 0 = x.base a₀ := by simp [b, hp0, ha₀]
    have hu : u 0 = x.hpoint := by
      apply Subtype.ext
      change 1 - |p 0| / R = x.height
      rw [hp0, abs_neg, abs_of_nonneg ha₀]
      dsimp [A₀, up]
      field_simp
      ring
    change q (b 0) (u 0) = x
    rw [hb, hu, q_hpoint]
  have hf1 : f 1 = y := by
    by_cases hb' : B₀ = 0
    · have hh' : y = north := by
        apply height_eq_north
        have hz := (mul_eq_zero.mp hb').resolve_left hR.ne'
        linarith
      rw [hh']
      apply height_eq_north
      have hu := hU 1
      rw [hp1, hb', abs_zero] at hu
      have hz := (mul_eq_zero.mp hu).resolve_left hR.ne'
      linarith
    · have hb : b 1 = y.base a₀ := by simp [b, hp1, lt_of_le_of_ne hb₀ (Ne.symm hb')]
      have hu : u 1 = y.hpoint := by
        apply Subtype.ext
        change 1 - |p 1| / R = y.height
        rw [hp1, abs_of_nonneg hb₀]
        dsimp [B₀, up]
        field_simp
        ring
      change q (b 1) (u 1) = y
      rw [hb, hu, q_hpoint]
  refine ⟨f, Segment.of_le hf0 hf1 ?_⟩
  have hseg (s t : unitInterval) (hst : s ≤ t) :
      rho a₀ R (f s) (f t) ≤ dist s t * D := by
    have hp : p s ≤ p t := by
      dsimp [p]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ (t : ℝ) from hst) hD) A₀
    have hdiff : dist s t * D = p t - p s := by
      change |(s : ℝ) - t| * D = _
      rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from hst)), neg_sub]
      dsimp [p]; ring
    rw [hdiff]
    by_cases ht : p t ≤ 0
    · have hs : p s ≤ 0 := hp.trans ht
      have hbeq : b s = b t := by simp [b, hs, ht]
      have huEq : |(u s : ℝ) - u t| = (p t - p s) / R := by
        change |(1 - |p s| / R) - (1 - |p t| / R)| = _
        rw [abs_of_nonpos hs, abs_of_nonpos ht]
        have hrewrite : (1 - -p s / R) - (1 - -p t / R) = -((p t - p s) / R) := by
          ring
        rw [hrewrite, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hp) hR.le)]
      change rho a₀ R (q (b s) (u s)) (q (b t) (u t)) ≤ _
      refine (rho_q_le a₀ hR.le _ _ _ _).trans ?_
      rw [hbeq, dist_self, huEq, max_eq_right (mul_nonneg hR.le (div_nonneg (sub_nonneg.mpr hp) hR.le))]
      exact (mul_div_cancel₀ _ hR.ne').le
    · by_cases hs : p s ≤ 0
      · have hbound := rho_north_le_direct_tip a₀ (f s) (f t) (R := R)
        rw [hU, hU, abs_of_nonpos hs, abs_of_pos (lt_of_not_ge ht)] at hbound
        linarith
      · have hbeq : b s = b t := by simp [b, hs, ht]
        have huEq : |(u s : ℝ) - u t| = (p t - p s) / R := by
          change |(1 - |p s| / R) - (1 - |p t| / R)| = _
          rw [abs_of_pos (lt_of_not_ge hs), abs_of_pos (lt_of_not_ge ht)]
          have hrewrite : (1 - p s / R) - (1 - p t / R) = (p t - p s) / R := by ring
          rw [hrewrite, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hp) hR.le)]
        change rho a₀ R (q (b s) (u s)) (q (b t) (u t)) ≤ _
        refine (rho_q_le a₀ hR.le _ _ _ _).trans ?_
        rw [hbeq, dist_self, huEq, max_eq_right (mul_nonneg hR.le (div_nonneg (sub_nonneg.mpr hp) hR.le))]
        exact (mul_div_cancel₀ _ hR.ne').le
  intro s t
  change rho a₀ R (f s) (f t) ≤ dist s t * rho a₀ R x y
  rw [hh]
  rcases le_total s t with hst | hts
  · exact hseg s t hst
  · rw [rho_comm a₀ R (f s), dist_comm s]
    exact hseg t s hts


def flip : Susp A → Susp A
  | north => south
  | south => north
  | mid a t => mid a ⟨-(t : ℝ), by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem height_flip (x : Susp A) : x.flip.height = -x.height := by
  cases x <;> norm_num [flip, height]

theorem base_flip (a₀ : A) (x : Susp A) : x.flip.base a₀ = x.base a₀ := by
  cases x <;> rfl

theorem flip_flip (x : Susp A) : x.flip.flip = x := by
  cases x with
  | north | south => rfl
  | mid a s =>
    have h : (⟨-(-(s : ℝ)), by simpa using s.property⟩ : Set.Ioo (-1 : ℝ) 1) = s :=
      Subtype.ext (neg_neg _)
    simp only [flip]
    exact congrArg (mid a) h

theorem up_flip (R : ℝ) (x : Susp A) : up R x.flip = down R x := by
  simp [up, down, height_flip, sub_eq_add_neg]

theorem down_flip (R : ℝ) (x : Susp A) : down R x.flip = up R x := by
  simp [up, down, height_flip, sub_eq_add_neg]

theorem rho_flip (a₀ : A) (R : ℝ) (x y : Susp A) :
    rho a₀ R x.flip y.flip = rho a₀ R x y := by
  simp only [rho, up_flip, down_flip, direct, height_flip, base_flip, neg_sub_neg]
  rw [abs_sub_comm y.height, min_comm (down R x + down R y)]

theorem segment_south (a₀ : A) {R : ℝ} (hR : 0 < R)
    (hdiam : ∀ a b : A, dist a b ≤ 2 * R) (x y : Susp A)
    (hh : rho a₀ R x y = down R x + down R y) :
    letI := metric a₀ R hR hdiam
    ∃ γ, Segment x y γ := by
  letI := metric a₀ R hR hdiam
  have hFlip : rho a₀ R x.flip y.flip = up R x.flip + up R y.flip := by
    simpa only [rho_flip, up_flip] using hh
  obtain ⟨γ, h0, h1, hγ⟩ := segment_north a₀ hR hdiam x.flip y.flip hFlip
  refine ⟨fun t => (γ t).flip, ?_, ?_, ?_⟩
  · change (γ 0).flip = x
    rw [h0, flip_flip]
  · change (γ 1).flip = y
    rw [h1, flip_flip]
  · intro s t
    change rho a₀ R (γ s).flip (γ t).flip = dist s t * rho a₀ R x y
    rw [rho_flip]
    have hγ' := hγ s t
    change rho a₀ R (γ s) (γ t) = dist s t * rho a₀ R x.flip y.flip at hγ'
    rw [hγ', rho_flip]

theorem segment_exists (a₀ : A) {R : ℝ} (hR : 0 < R)
    (hdiam : ∀ a b : A, dist a b ≤ 2 * R)
    (hgeo : ∀ a b : A, (∃ γ, Segment a b γ) ∨ dist a b = 2 * R) (x y : Susp A) :
    letI := metric a₀ R hR hdiam
    ∃ γ, Segment x y γ := by
  letI := metric a₀ R hR hdiam
  rcases rho_eq_direct_or_tips a₀ R x y with hd | hu | hl
  · rcases hgeo (x.base a₀) (y.base a₀) with hg | hdiam'
    · exact segment_direct a₀ hR hdiam x y hd hg
    · have hd' : direct a₀ R x y = 2 * R := by
        apply le_antisymm (direct_le_twice _ _ hR.le hdiam _ _)
        exact hdiam'.symm.trans_le (le_max_left _ _)
      have hr : rho a₀ R x y = 2 * R := hd.trans hd'
      by_cases h : up R x + up R y ≤ down R x + down R y
      · have hr' := rho_north_le_direct_tip a₀ (R := R) x y
        have hh : up R x + up R y ≤ 2 * R := by
          have h' : up R x + up R y + (down R x + down R y) = 4 * R := by
            unfold up down; ring
          linarith
        exact segment_north a₀ hR hdiam x y (le_antisymm hr' (hh.trans_eq hr.symm))
      · have hr' := rho_south_le_direct_tip a₀ (R := R) x y
        have hh : down R x + down R y ≤ 2 * R := by
          have h' : up R x + up R y + (down R x + down R y) = 4 * R := by
            unfold up down; ring
          linarith
        exact segment_south a₀ hR hdiam x y (le_antisymm hr' (hh.trans_eq hr.symm))
  · exact segment_north a₀ hR hdiam x y hu
  · exact segment_south a₀ hR hdiam x y hl

theorem segment_outside_equator (a₀ : A) {R : ℝ} (hR : 0 < R)
    (hdiam : ∀ a b : A, dist a b ≤ 2 * R) {x y : A} (hne : x ≠ y)
    (hgeo : ∃ γ, Segment x y γ) :
    letI := metric a₀ R hR hdiam
    ∃ f, Segment (eqtr x) (eqtr y) f ∧ ∃ t, (f t).height ≠ 0 := by
  letI := metric a₀ R hR hdiam
  let D := dist x y
  have hD : 0 < D := dist_pos.mpr hne
  let a := D / (2 * R)
  have ha0 : 0 < a := div_pos hD (by positivity)
  have ha1 : a ≤ 1 := (div_le_one (by positivity)).mpr (hdiam x y)
  obtain ⟨γ, h0, h1, hγ⟩ := hgeo
  let u (t : unitInterval) : Set.Icc (-1 : ℝ) 1 :=
    ⟨a * min (t : ℝ) (1 - t), by
      have ht0 : 0 ≤ min (t : ℝ) (1 - t) := le_min t.property.1 (sub_nonneg.mpr t.property.2)
      have ht1 : min (t : ℝ) (1 - t) ≤ 1 := (min_le_left _ _).trans t.property.2
      exact ⟨by linarith [mul_nonneg ha0.le ht0], by
         simpa using mul_le_mul ha1 ht1 ht0 zero_le_one⟩⟩
  let f (t : unitInterval) := q (γ t) (u t)
  have hu0 : u 0 = (eqtr x).hpoint := Subtype.ext (by simp [u, hpoint, eqtr, height])
  have hu1 : u 1 = (eqtr y).hpoint := Subtype.ext (by simp [u, hpoint, eqtr, height])
  refine ⟨f, Segment.of_le ?_ ?_ ?_, ?_⟩
  · change q (γ 0) (u 0) = eqtr x
    rw [h0, hu0]
    exact q_hpoint a₀ (eqtr x)
  · change q (γ 1) (u 1) = eqtr y
    rw [h1, hu1]
    exact q_hpoint a₀ (eqtr y)
  · intro s t
    change rho a₀ R (q (γ s) (u s)) (q (γ t) (u t)) ≤
      dist s t * rho a₀ R (eqtr x) (eqtr y)
    refine (rho_q_le a₀ hR.le _ _ _ _).trans ?_
    rw [rho_eqtr _ hdiam, hγ]
    apply max_le le_rfl
    have hh : |min (s : ℝ) (1 - s) - min (t : ℝ) (1 - t)| ≤ dist s t := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      apply max_le (le_refl _)
      have hi : (1 - (s : ℝ)) - (1 - t) = (t : ℝ) - s := by ring
      rw [hi, abs_sub_comm]
    have he : ((u s : ℝ) - u t) = a * (min (s : ℝ) (1 - s) - min (t : ℝ) (1 - t)) := by
      dsimp [u]; ring
    rw [he, abs_mul, abs_of_pos ha0]
    have hRa : R * a = D / 2 := by dsimp [a]; field_simp
    calc
      R * (a * |min (s : ℝ) (1 - s) - min (t : ℝ) (1 - t)|) =
          (R * a) * |min (s : ℝ) (1 - s) - min (t : ℝ) (1 - t)| := by ring
      _ ≤ (D / 2) * dist s t := by rw [hRa]; exact mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ dist s t * D := by
        have hh' : D / 2 ≤ D := by linarith
        simpa [mul_comm] using mul_le_mul_of_nonneg_right hh' (dist_nonneg (x := s) (y := t))
  · let t : unitInterval := ⟨1 / 2, by norm_num⟩
    refine ⟨t, ne_of_gt ?_⟩
    change 0 < (q (γ t) (u t)).height
    rw [height_q]
    change 0 < a * min (t : ℝ) (1 - t)
    exact mul_pos ha0 (lt_min (by norm_num [t]) (by norm_num [t]))


end Susp

end MO275492

end

-- MO275492ModelSphere
section

namespace MO275492

open Set

/-- Iterated signed suspension of two points. -/
def RawSphere (d : ℕ) : Type :=
  Nat.rec Bool (fun _ A => Susp A) d

def level (d : ℕ) : RawSphere d → RawSphere (d+1) := Susp.eqtr

def lPole : (d : ℕ) → RawSphere d
  | 0 => false
  | d+1 => level d (lPole d)

def rPole : (d : ℕ) → RawSphere d
  | 0 => true
  | d+1 => level d (rPole d)

theorem level_injective (d : ℕ) : Function.Injective (level d) := by
  intro x y h
  exact Susp.mid.inj h |>.1

theorem lPole_ne_rPole (d : ℕ) : lPole d ≠ rPole d := by
  induction d with
  | zero => change false ≠ true; decide
  | succ d ih => exact fun h => ih (level_injective d h)

noncomputable def boolMetric (w : ℝ) (hw : 0 < w) : MetricSpace Bool where
  dist a b := if a = b then 0 else w
  dist_self := by intro x; simp
  dist_comm := by intro x y; simp [eq_comm]
  dist_triangle := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp [hw.le]
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hh
    simp [hh, hw.ne'] at h

noncomputable def radius (w : ℝ) (d : ℕ) : ℝ := if d = 0 then w / 2 else 1

theorem radius_pos {w : ℝ} (hw : 0 < w) (d : ℕ) : 0 < radius w d := by
  unfold radius
  split <;> positivity

structure SphereData (w : ℝ) (d : ℕ) where
  met : MetricSpace (RawSphere d)
  compact : @CompactSpace (RawSphere d) met.toUniformSpace.toTopologicalSpace
  diam : ∀ x y : RawSphere d, @dist _ met.toDist x y ≤ 2 * radius w d
  endpointDist : @dist _ met.toDist (lPole d) (rPole d) = w
  seg : ∀ x y : RawSphere d, (∃ γ, @Segment _ met x y γ) ∨
    @dist _ met.toDist x y = 2 * radius w d

noncomputable def sphereData (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) : (d : ℕ) → SphereData w d
  | 0 => by
    letI : MetricSpace (RawSphere 0) := boolMetric w hw
    letI : Finite (RawSphere 0) := inferInstanceAs (Finite Bool)
    letI : DecidableEq (RawSphere 0) := inferInstanceAs (DecidableEq Bool)
    refine ⟨boolMetric w hw, inferInstance, ?_, ?_, ?_⟩
    · intro a b
      change (if a = b then 0 else w) ≤ 2 * radius w 0
      have h2 : 2 * radius w 0 = w := by simp [radius] <;> ring
      rw [h2]
      split <;> linarith
    · change (if false = true then 0 else w) = w
      simp
    · intro a b
      by_cases h : a=b
      · subst b
        left
        exact ⟨fun _ => a, rfl, rfl, by intro s t; simp⟩
      · right
        change (if a = b then 0 else w) = 2 * radius w 0
        simp [h, radius] <;> ring
  | d+1 => by
    let data := sphereData w hw hw1 d
    letI : MetricSpace (RawSphere d) := data.met
    letI : CompactSpace (RawSphere d) := data.compact
    let R := radius w d
    have hR : 0 < R := radius_pos hw d
    let m := Susp.metric (lPole d) R hR data.diam
    have h2 : 2 * R ≤ 2 * radius w (d + 1) := by
      by_cases h : d = 0
      · simp [R, radius, h]
        linarith
      · simp [R, radius, h]
    refine ⟨m, Susp.compactSpace (lPole d) hR data.diam, ?_, ?_, ?_⟩
    · intro x y
      change Susp.rho (lPole d) R x y ≤ 2 * radius w (d+1)
      exact (min_le_left _ _).trans ((Susp.direct_le_twice _ _ hR.le data.diam _ _).trans h2)
    · change Susp.rho (lPole d) R (Susp.eqtr (lPole d)) (Susp.eqtr (rPole d)) = w
      exact (Susp.rho_eqtr _ data.diam _ _).trans data.endpointDist
    · intro x y
      exact Or.inl (Susp.segment_exists (lPole d) hR data.diam data.seg x y)
termination_by structural d => d

/-- Positive-dimensional models are geodesic. -/
theorem sphereData_seg_pos (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (d : ℕ)
    (x y : RawSphere (d+1)) : ∃ γ, @Segment _ (sphereData w hw hw1 (d+1)).met x y γ := by
  letI := (sphereData w hw hw1 d).met
  rw [sphereData]
  exact Susp.segment_exists (lPole d) (radius_pos hw d) (sphereData w hw hw1 d).diam
    (sphereData w hw hw1 d).seg x y

theorem sphereData_level_dist (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (d : ℕ) (x y : RawSphere d) :
    @dist _ (sphereData w hw hw1 (d+1)).met.toDist (level d x) (level d y) =
      @dist _ (sphereData w hw hw1 d).met.toDist x y := by
  letI := (sphereData w hw hw1 d).met
  rw [sphereData]
  exact Susp.rho_eqtr _ (sphereData w hw hw1 d).diam _ _

theorem sphereData_level_outside (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (d : ℕ)
    (x y : RawSphere (d+1)) (hne : x ≠ y) :
    ∃ γ, @Segment _ (sphereData w hw hw1 (d+2)).met (level (d+1) x) (level (d+1) y) γ ∧
      ∃ t, γ t ∉ range (level (d+1)) := by
  letI := (sphereData w hw hw1 (d+1)).met
  rw [sphereData]
  obtain ⟨f, hf, t, ht⟩ := Susp.segment_outside_equator (lPole (d+1))
    (radius_pos hw (d+1)) (sphereData w hw hw1 (d+1)).diam hne
    (sphereData_seg_pos w hw hw1 d x y)
  refine ⟨f, hf, t, ?_⟩
  rintro ⟨u, hu⟩
  apply ht
  rw [← hu]
  rfl

end MO275492

end

-- MO275492Globe
section

namespace MO275492

open Set Topology Metric

abbrev Globe (n : ℕ) := {x : Fin (n+1) → ℝ // ∑ i, |x i| = 1}

namespace Globe

variable {n : ℕ}

def eqtr (x : Globe n) : Globe (n+1) :=
  ⟨Fin.snoc x.val 0, by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, abs_zero, add_zero, x.property]⟩

@[simp] theorem eqtr_castSucc (x : Globe n) (i : Fin (n+1)) :
    (eqtr x).val i.castSucc = x.val i := by simp [eqtr]

@[simp] theorem eqtr_last (x : Globe n) :
    (eqtr x).val (Fin.last (n+1)) = 0 := by simp [eqtr]

theorem eqtr_injective (n : ℕ) : Function.Injective (eqtr (n := n)) := by
  intro x y h
  apply Subtype.ext
  funext i
  simpa only [eqtr_castSucc] using congrArg (fun z : Globe (n+1) => z.val i.castSucc) h

theorem continuous_eqtr (n : ℕ) : Continuous (eqtr (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact continuous_const
  | cast i => simp only [Fin.snoc_castSucc]; exact (continuous_apply i).comp continuous_subtype_val

theorem mem_range_eqtr (x : Globe (n+1)) :
    x ∈ Set.range eqtr ↔ x.val (Fin.last (n+1)) = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact eqtr_last y
  intro h
  have h' := x.property
  rw [Fin.sum_univ_castSucc, h, abs_zero, add_zero] at h'
  refine ⟨⟨fun i => x.val i.castSucc, h'⟩, Subtype.ext ?_⟩
  funext i
  induction i using Fin.lastCases with
  | last => exact (eqtr_last _).trans h.symm
  | cast i => exact eqtr_castSucc _ i

def left (n : ℕ) : Globe n :=
  ⟨fun i => if i = 0 then -1 else 0, by simp [apply_ite (fun t : ℝ => |t|)]⟩

def right (n : ℕ) : Globe n :=
  ⟨fun i => if i = 0 then 1 else 0, by simp [apply_ite (fun t : ℝ => |t|)]⟩

theorem left_ne_right (n : ℕ) : left n ≠ right n := by
  intro h
  have e := congrArg (fun z : Globe n => z.val 0) h
  norm_num [left, right] at e

@[simp] theorem eqtr_left (n : ℕ) : eqtr (left n) = left (n+1) := by
  apply Subtype.ext
  funext i
  induction i using Fin.lastCases with
  | last => simp [eqtr_last, left]
  | cast i => simp [eqtr_castSucc, left]

@[simp] theorem eqtr_right (n : ℕ) : eqtr (right n) = right (n+1) := by
  apply Subtype.ext
  funext i
  induction i using Fin.lastCases with
  | last => simp [eqtr_last, right]
  | cast i => simp [eqtr_castSucc, right]

noncomputable def mass (v : Fin (n+1) → ℝ) : ℝ := ∑ i, |v i|

theorem continuous_mass (n : ℕ) : Continuous (mass (n := n)) := by
  unfold mass
  fun_prop

theorem mass_pos {v : Fin (n+1) → ℝ} (hv : v ≠ 0) : 0 < mass v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => abs_nonneg _) ⟨i, Finset.mem_univ _, abs_pos.mpr hi⟩

theorem mass_smul (a : ℝ) (v : Fin (n+1) → ℝ) : mass (a • v) = |a| * mass v := by
  simp [mass, Pi.smul_apply, abs_mul, Finset.mul_sum]

theorem val_ne_zero (x : Globe n) : x.val ≠ 0 := by
  intro h
  have e := x.property
  simp [h] at e

noncomputable def unit (v : Fin (n+1) → ℝ) (hv : v ≠ 0) : Globe n :=
  ⟨(mass v)⁻¹ • v, by
    change mass _ = _
    rw [mass_smul, abs_of_pos (inv_pos.mpr (mass_pos hv)), inv_mul_cancel₀ (mass_pos hv).ne']⟩

theorem unit_unique (x : Globe n) {v : Fin (n+1) → ℝ} (hv : v ≠ 0)
    {a : ℝ} (ha : 0 < a) (e : v = a • x.val) : unit v hv = x := by
  subst v
  have h : mass x.val = 1 := x.property
  apply Subtype.ext
  simp [unit, mass_smul, h, abs_of_pos ha, inv_smul_smul₀ ha.ne']

theorem continuous_unit {X : Type*} [TopologicalSpace X] {f : X → Fin (n+1) → ℝ}
    (hf : Continuous f) (h : ∀ x, f x ≠ 0) : Continuous (fun x => unit (f x) (h x)) := by
  exact (((continuous_mass n).comp hf).inv₀ (fun x => (mass_pos (h x)).ne') |>.smul hf).subtype_mk _

end Globe
end MO275492

namespace MO275492.Globe

open Set Topology Metric

abbrev ES (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

noncomputable def sphereEquiv (n : ℕ) : Globe n ≃ₜ sphere (0 : ES n) 1 := by
  let E := EuclideanSpace.equiv (Fin (n+1)) ℝ
  have hX : ∀ x : Globe n, 0 < ‖E.symm x.val‖ := by
    intro x
    apply norm_pos_iff.mpr
    simpa using val_ne_zero x
  have hY : ∀ y : sphere (0 : ES n) 1, E y.val ≠ 0 := by
    intro y
    simpa using (ne_zero_of_mem_unit_sphere y)
  refine
    { toFun := fun x => ⟨‖E.symm x.val‖⁻¹ • E.symm x.val, ?_⟩
      invFun := fun y => unit (E y.val) (hY y)
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := continuous_unit (E.continuous.comp continuous_subtype_val) hY }
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hX x)), inv_mul_cancel₀ (hX x).ne']
  · intro x
    exact unit_unique x _ (inv_pos.mpr (hX x)) (by simp)
  · intro y
    have h : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    have h' : 0 < (mass (E y.val))⁻¹ := inv_pos.mpr (mass_pos (hY y))
    apply Subtype.ext
    change ‖E.symm ((mass (E y.val))⁻¹ • E y.val)‖⁻¹ •
      E.symm ((mass (E y.val))⁻¹ • E y.val) = y.val
    rw [map_smul, E.symm_apply_apply, norm_smul, h, Real.norm_eq_abs,
      abs_of_pos h', mul_one, inv_smul_smul₀ h'.ne']
  · have hc : Continuous (fun x : Globe n => E.symm x.val) := E.symm.continuous.comp continuous_subtype_val
    exact ((hc.norm.inv₀ fun x => (hX x).ne').smul hc).subtype_mk _

end MO275492.Globe

end

-- MO275492SphereShape
section

namespace MO275492

open Set Topology

namespace Susp

variable {A : Type} {n : ℕ}

noncomputable def globeAt (a₀ : A) (e : A → Globe n) (x : Susp A) : Globe (n+1) :=
  ⟨Fin.snoc (fun i => (1 - |x.height|) * (e (x.base a₀)).val i) x.height, by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, abs_mul, ← Finset.mul_sum,
      (e (x.base a₀)).property, mul_one]
    rw [abs_of_nonneg]
    · ring
    · have hx : -1 ≤ x.height := by linarith [x.height_nonneg_succ]
      linarith [abs_le.mpr ⟨hx,x.height_le_one⟩]⟩

theorem globeAt_eqtr (a₀ : A) (e : A → Globe n) (x : A) :
    globeAt a₀ e (eqtr x) = Globe.eqtr (e x) := by
  apply Subtype.ext
  dsimp [globeAt, Globe.eqtr, eqtr, height, base]
  simp

theorem globeAt_project (a₀ : A) (e : A → Globe n) (a : A) (s : Set.Icc (-1 : ℝ) 1) :
    (globeAt a₀ e (q a s)).val =
      Fin.snoc (fun i => (1 - |(s : ℝ)|) * (e a).val i) s := by
  by_cases hs : (s : ℝ) = -1
  · simp [globeAt, hs, height_q]
  by_cases ht : (s : ℝ) = 1
  · simp [globeAt, ht, height_q]
  · simp [globeAt, q, hs, ht, height, base]

theorem globeAt_injective (a₀ : A) {e : A → Globe n} (he : Function.Injective e) :
    Function.Injective (globeAt a₀ e) := by
  intro x y hxy
  have ht : x.height = y.height := by
    simpa [globeAt] using congrArg (fun p : Globe (n+1) => p.val (Fin.last _)) hxy
  by_cases hnl : x.height = -1
  · exact (height_eq_south hnl).trans (height_eq_south (ht.symm.trans hnl)).symm
  by_cases hnr : x.height = 1
  · exact (height_eq_north hnr).trans (height_eq_north (ht.symm.trans hnr)).symm
  apply ext_height_base a₀ ht
  apply he
  apply Subtype.ext
  funext i
  have hcast := congrArg (fun p : Globe (n+1) => p.val i.castSucc) hxy
  simp only [globeAt, Fin.snoc_castSucc, ← ht] at hcast
  have hx : |x.height| < 1 := by
    rw [abs_lt]
    exact ⟨lt_of_le_of_ne (by linarith [x.height_nonneg_succ]) (Ne.symm hnl),
      lt_of_le_of_ne x.height_le_one hnr⟩
  exact mul_left_cancel₀ (sub_pos.mpr hx).ne' hcast

theorem globeAt_surjective (a₀ : A) {e : A → Globe n} (he : Function.Surjective e) :
    Function.Surjective (globeAt a₀ e) := by
  intro x
  let s := x.val (Fin.last (n+1))
  have hsum : (∑ i : Fin (n+1), |x.val i.castSucc|) + |s| = 1 := by
    simpa only [Fin.sum_univ_castSucc] using x.property
  have hsumN : 0 ≤ ∑ i : Fin (n+1), |x.val i.castSucc| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum' : (∑ i : Fin (n+1), |x.val i.castSucc|) = 1 - |s| := by linarith
  have hs : s ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (by linarith : |s| ≤ 1)
  by_cases hend : |s| = 1
  · refine ⟨q a₀ ⟨s, hs⟩, Subtype.ext ?_⟩
    rw [globeAt_project]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Fin.snoc_last _ _
    · rw [Fin.snoc_castSucc]
      change (1 - |s|) * _ = x.val j.castSucc
      have hz : |x.val j.castSucc| ≤ 0 := by
        have h := Finset.single_le_sum (f := fun i : Fin (n+1) => |x.val i.castSucc|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ j)
        linarith
      rw [hend, sub_self, zero_mul]
      exact (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))).symm
  · have hsm : 0 < 1 - |s| := by
      have hle := (abs_le.mpr hs)
      exact sub_pos.mpr (lt_of_le_of_ne hle hend)
    let b : Globe n := ⟨fun i => (1 - |s|)⁻¹ * x.val i.castSucc, by
      simp only [abs_mul, abs_of_pos (inv_pos.mpr hsm), ← Finset.mul_sum, hsum']
      exact inv_mul_cancel₀ hsm.ne'⟩
    obtain ⟨a, ha⟩ := he b
    refine ⟨q a ⟨s, hs⟩, Subtype.ext ?_⟩
    rw [globeAt_project, ha]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Fin.snoc_last _ _
    · rw [Fin.snoc_castSucc]
      change (1 - |s|) * ((1 - |s|)⁻¹ * x.val j.castSucc) = x.val j.castSucc
      rw [← mul_assoc, mul_inv_cancel₀ hsm.ne', one_mul]

theorem globeAt_continuous [MetricSpace A] [CompactSpace A] (a₀ : A)
    {R : ℝ} (hR : 0 < R) (hdiam : ∀ a b : A, dist a b ≤ 2 * R)
    {e : A → Globe n} (he : Continuous e) :
    letI := metric a₀ R hR hdiam
    Continuous (globeAt a₀ e) := by
  letI := metric a₀ R hR hdiam
  letI : Nonempty A := ⟨a₀⟩
  let Q : A × Set.Icc (-1 : ℝ) 1 → Susp A := fun p => q p.1 p.2
  have hQ : Continuous Q := (lipschitz_q a₀ hR hdiam).continuous
  have hquo : IsQuotientMap Q := hQ.isClosedMap.isQuotientMap hQ q_surjective
  apply hquo.continuous_iff.mpr
  apply Continuous.subtype_mk
  change Continuous (fun p : A × Set.Icc (-1 : ℝ) 1 => (globeAt a₀ e (q p.1 p.2)).val)
  simp_rw [globeAt_project]
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact continuous_subtype_val.comp continuous_snd
  · simp only [Fin.snoc_castSucc]
    exact (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).abs)).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp (he.comp continuous_fst)))

noncomputable def globeHomeo [MetricSpace A] [CompactSpace A] (a₀ : A)
    {R : ℝ} (hR : 0 < R) (hdiam : ∀ a b : A, dist a b ≤ 2 * R) (e : A ≃ₜ Globe n) :
    letI := metric a₀ R hR hdiam
    Susp A ≃ₜ Globe (n+1) := by
  letI := metric a₀ R hR hdiam
  letI : CompactSpace (Susp A) := compactSpace a₀ hR hdiam
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (globeAt a₀ e)
      ⟨globeAt_injective a₀ e.injective, globeAt_surjective a₀ e.surjective⟩)
    (globeAt_continuous a₀ hR hdiam e.continuous)

end Susp

end MO275492

end

-- MO275492SphereCompare
section

namespace MO275492

open Set Topology

theorem Susp.rho_le_scaled {A : Type} {m m' : MetricSpace A}
    (a₀ : A) {R R' K : ℝ} (hK : 0 ≤ K) (hR : R ≤ K * R')
    (h : ∀ a b : A, @dist A m.toDist a b ≤ K * @dist A m'.toDist a b) (x y : Susp A) :
    @Susp.rho A m a₀ R x y ≤ K * @Susp.rho A m' a₀ R' x y := by
  have hdr : @Susp.direct A m a₀ R x y ≤ K * @Susp.direct A m' a₀ R' x y := by
    unfold Susp.direct
    apply max_le
    · exact (h _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK)
    · calc
        R * |x.height - y.height| ≤ (K * R') * |x.height - y.height| :=
          mul_le_mul_of_nonneg_right hR (abs_nonneg _)
        _ = K * (R' * |x.height - y.height|) := by ring
        _ ≤ K * max (@dist A m'.toDist (x.base a₀) (y.base a₀))
            (R' * |x.height - y.height|) := mul_le_mul_of_nonneg_left (le_max_right _ _) hK
  have hu (z : Susp A) : Susp.up R z ≤ K * Susp.up R' z := by
    unfold Susp.up
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr z.height_le_one)
  have hd (z : Susp A) : Susp.down R z ≤ K * Susp.down R' z := by
    unfold Susp.down
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hR z.height_nonneg_succ
  rcases @Susp.rho_eq_direct_or_tips A m' a₀ R' x y with H | H | H <;> rw [H]
  · exact (min_le_left _ _).trans hdr
  · refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_
    rw [mul_add]
    exact add_le_add (hu x) (hu y)
  · refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
    rw [mul_add]
    exact add_le_add (hd x) (hd y)

theorem sphereData_le_scaled
    {w₁ w₂ K : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hu₁ : w₁ ≤ 1) (hu₂ : w₂ ≤ 1)
    (hK : 1 ≤ K) (hW : w₁ ≤ K * w₂) (n : ℕ) (x y : RawSphere n) :
    @dist _ (sphereData w₁ hw₁ hu₁ n).met.toDist x y ≤
      K * @dist _ (sphereData w₂ hw₂ hu₂ n).met.toDist x y := by
  induction n with
  | zero =>
    letI : DecidableEq (RawSphere 0) := inferInstanceAs (DecidableEq Bool)
    change (if x = y then 0 else w₁) ≤ K * (if x = y then 0 else w₂)
    by_cases h : x=y <;> simp [h, hW]
  | succ n ih =>
    rw [sphereData, sphereData]
    change @Susp.rho _ (sphereData w₁ hw₁ hu₁ n).met (lPole n) (radius w₁ n) x y ≤
      K * @Susp.rho _ (sphereData w₂ hw₂ hu₂ n).met (lPole n) (radius w₂ n) x y
    apply Susp.rho_le_scaled _ (by linarith)
    · by_cases h : n=0
      · simp [radius, h]
        linarith [hW]
      · simpa [radius, h] using hK
    · exact ih

theorem sphereData_mono {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hu₁ : w₁ ≤ 1) (hu₂ : w₂ ≤ 1) (hW : w₁ ≤ w₂) (n : ℕ) (x y : RawSphere n) :
    @dist _ (sphereData w₁ hw₁ hu₁ n).met.toDist x y ≤
      @dist _ (sphereData w₂ hw₂ hu₂ n).met.toDist x y := by
  simpa using sphereData_le_scaled hw₁ hw₂ hu₁ hu₂ (K := 1) le_rfl (by simpa using hW) n x y

def globeZero : Bool → Globe 0
  | false => Globe.left 0
  | true => Globe.right 0

theorem globeZero_bijective : Function.Bijective globeZero := by
  constructor
  · intro x y h
    cases x <;> cases y
    · rfl
    · exact (Globe.left_ne_right 0 h).elim
    · exact (Globe.left_ne_right 0 h.symm).elim
    · rfl
  · intro x
    have hx : |x.val 0| = 1 := by simpa using x.property
    by_cases hp : 0 ≤ x.val 0
    · rw [abs_of_nonneg hp] at hx
      refine ⟨true, Subtype.ext ?_⟩
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simpa [globeZero, Globe.right] using hx.symm
    · rw [abs_of_neg (lt_of_not_ge hp)] at hx
      refine ⟨false, Subtype.ext ?_⟩
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simp [globeZero, Globe.left]
      linarith

noncomputable def sphereGlobe : (n : ℕ) → RawSphere n → Globe n
  | 0 => globeZero
  | n+1 => Susp.globeAt (lPole n) (sphereGlobe n)

theorem sphereGlobe_bijective (n : ℕ) : Function.Bijective (sphereGlobe n) := by
  induction n with
  | zero => exact globeZero_bijective
  | succ n ih => exact ⟨Susp.globeAt_injective _ ih.injective,
      Susp.globeAt_surjective _ ih.surjective⟩

theorem sphereGlobe_continuous (w : ℝ) (hw : 0 < w) (hu : w ≤ 1) (n : ℕ) :
    letI := (sphereData w hw hu n).met
    Continuous (sphereGlobe n) := by
  induction n with
  | zero =>
    letI : MetricSpace (RawSphere 0) := (sphereData w hw hu 0).met
    letI : Finite (RawSphere 0) := inferInstanceAs (Finite Bool)
    exact continuous_of_discreteTopology (f := sphereGlobe 0)
  | succ n ih =>
    letI : MetricSpace (RawSphere n) := (sphereData w hw hu n).met
    letI : CompactSpace (RawSphere n) := (sphereData w hw hu n).compact
    change @Continuous (RawSphere (n+1)) (Globe (n+1))
      (sphereData w hw hu (n+1)).met.toUniformSpace.toTopologicalSpace _ (sphereGlobe (n+1))
    rw [sphereData]
    exact Susp.globeAt_continuous (lPole n) (radius_pos hw n) (sphereData w hw hu n).diam ih

noncomputable def sphereHomeo (w : ℝ) (hw : 0 < w) (hu : w ≤ 1) (n : ℕ) :
    letI := (sphereData w hw hu n).met
    RawSphere n ≃ₜ Globe n := by
  letI : MetricSpace (RawSphere n) := (sphereData w hw hu n).met
  letI : CompactSpace (RawSphere n) := (sphereData w hw hu n).compact
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (sphereGlobe n) (sphereGlobe_bijective n))
    (sphereGlobe_continuous w hw hu n)

theorem sphereHomeo_apply (w : ℝ) (hw : 0 < w) (hu : w ≤ 1) (n : ℕ) (x : RawSphere n) :
    (sphereHomeo w hw hu n) x = sphereGlobe n x := rfl

theorem sphereHomeo_level (w : ℝ) (hw : 0 < w) (hu : w ≤ 1) (n : ℕ) (x : RawSphere n) :
    (sphereHomeo w hw hu (n+1)) (level n x) = Globe.eqtr ((sphereHomeo w hw hu n) x) :=
  Susp.globeAt_eqtr _ _ _

theorem sphereHomeo_lPole (w : ℝ) (hw : 0 < w) (hu : w ≤ 1) (n : ℕ) :
    (sphereHomeo w hw hu n) (lPole n) = Globe.left n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lPole, sphereHomeo_level, ih, Globe.eqtr_left]

theorem sphereHomeo_rPole (w : ℝ) (hw : 0 < w) (hu : w ≤ 1) (n : ℕ) :
    (sphereHomeo w hw hu n) (rPole n) = Globe.right n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rPole, sphereHomeo_level, ih, Globe.eqtr_right]

theorem sphereHomeo_same (w v : ℝ) (hw : 0 < w) (hv : 0 < v) (hu : w ≤ 1) (h' : v ≤ 1)
    (n : ℕ) (x : RawSphere n) :
    (sphereHomeo w hw hu n) x = (sphereHomeo v hv h' n) x := rfl

end MO275492

end

-- MO275492ChainMetric
section

namespace MO275492

open Set Filter
open scoped BigOperators Topology

/-- The pieces of a chain are indexed by ℤ, with consecutive marked vertices identified. -/
inductive Chain (A : Type) (l r : A)
  | vertex (j : ℤ)
  | edge (j : ℤ) (a : A) (hl : a ≠ l) (hr : a ≠ r)

namespace Chain

variable {A : Type} {l r : A}

def index : Chain A l r → ℤ
  | vertex i => i
  | edge i _ _ _ => i

noncomputable def proj (j : ℤ) : Chain A l r → A
  | vertex i => if i ≤ j then l else r
  | edge i a _ _ => if i < j then l else if j < i then r else a

noncomputable def inc (j : ℤ) (a : A) : Chain A l r := by
  classical
  exact if hl : a = l then vertex j
    else if hr : a = r then vertex (j + 1)
    else edge j a hl hr

theorem index_inc (j : ℤ) (a : A) : (inc (l := l) (r := r) j a).index = j ∨
    (inc (l := l) (r := r) j a).index = j + 1 := by
  classical
  unfold inc
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem proj_lt_index {i : ℤ} {x : Chain A l r} (hi : i < x.index) : x.proj i = r := by
  cases x with
  | vertex j =>
    change i < j at hi
    simp [proj, not_le.mpr hi]
  | edge j a hl hr =>
    change i < j at hi
    simp [proj, hi, not_lt.mpr hi.le]

theorem proj_index_lt {i : ℤ} {x : Chain A l r} (hi : x.index < i) : x.proj i = l := by
  cases x with
  | vertex j =>
    change j < i at hi
    simp [proj, hi.le]
  | edge j a hl hr =>
    change j < i at hi
    simp [proj, hi]

theorem proj_inc_left {i j : ℤ} (h : i < j) (a : A) : (inc (l := l) (r := r) j a).proj i = r := by
  apply proj_lt_index
  rcases index_inc (l := l) (r := r) j a with hh | hh <;> rw [hh] <;> linarith

theorem proj_inc_right {i j : ℤ} (h : j < i) (a : A) : (inc (l := l) (r := r) j a).proj i = l := by
  classical
  unfold inc
  split
  · exact proj_index_lt h
  · split
    · have hi : j + 1 ≤ i := by omega
      simp [proj, hi]
    · exact proj_index_lt h

theorem proj_inc_same (hlr : l ≠ r) (j : ℤ) (a : A) :
    (inc (l := l) (r := r) j a).proj j = a := by
  classical
  unfold inc
  split
  · rename_i h; simp [proj, h]
  · split
    · rename_i h; simp [proj, h, show ¬j + 1 ≤ j by omega]
    · simp [proj]

theorem proj_separates (hlr : l ≠ r) {x y : Chain A l r}
    (h : ∀ j, x.proj j = y.proj j) : x = y := by
  cases x with
  | vertex i =>
    cases y with
    | vertex j =>
      rcases lt_trichotomy i j with hij | hij | hij
      · have hi := h i
        simp [proj, not_le.mpr hij] at hi
        exact (hlr hi).elim
      · subst j; rfl
      · have hj := h j
        simp [proj, not_le.mpr hij] at hj
        exact (hlr hj.symm).elim
    | edge j b hbl hbr =>
      have hj := h j
      by_cases h' : i ≤ j
      · simp [proj, h'] at hj
        exact (hbl hj.symm).elim
      · simp [proj, h'] at hj
        exact (hbr hj.symm).elim
  | edge i a hal har =>
    cases y with
    | vertex j =>
      have hi := h i
      by_cases h' : j ≤ i
      · simp [proj, h'] at hi
        exact (hal hi).elim
      · simp [proj, h'] at hi
        exact (har hi).elim
    | edge j b hbl hbr =>
      rcases lt_trichotomy i j with hij | hij | hij
      · have hi := h i
        simp [proj, hij, not_lt.mpr hij.le] at hi
        exact (har hi).elim
      · subst j
        have hh : a = b := by simpa [proj] using h i
        subst b
        rfl
      · have hi := h i
        simp [proj, hij] at hi
        exact (hal hi).elim

section Metric

variable (m : ℤ → MetricSpace A)

noncomputable def componentDist (i : ℤ) (x y : Chain A l r) : ℝ :=
  @dist A (m i).toDist (x.proj i) (y.proj i)

theorem finSupport_componentDist (x y : Chain A l r) :
    Set.Finite (Function.support (fun i => componentDist m i x y)) := by
  apply ((Finset.Icc (min x.index y.index) (max x.index y.index)).finite_toSet).subset
  intro i hi
  simp only [Finset.mem_coe, Finset.mem_Icc]
  constructor
  · by_contra hlo
    have hw : i < min x.index y.index := lt_of_not_ge hlo
    have hx : i < x.index := hw.trans_le (min_le_left _ _)
    have hy : i < y.index := hw.trans_le (min_le_right _ _)
    apply hi
    change @dist A (m i).toDist (x.proj i) (y.proj i) = 0
    rw [proj_lt_index hx, proj_lt_index hy]
    exact @dist_self _ (m i).toPseudoMetricSpace _
  · by_contra hhi
    have hw : max x.index y.index < i := lt_of_not_ge hhi
    have hx : x.index < i := (le_max_left _ _).trans_lt hw
    have hy : y.index < i := (le_max_right _ _).trans_lt hw
    apply hi
    change @dist A (m i).toDist (x.proj i) (y.proj i) = 0
    rw [proj_index_lt hx, proj_index_lt hy]
    exact @dist_self _ (m i).toPseudoMetricSpace _

theorem summable_componentDist (x y : Chain A l r) :
    Summable (fun i => componentDist m i x y) :=
  summable_of_hasFiniteSupport (finSupport_componentDist m x y)

noncomputable def distance (x y : Chain A l r) : ℝ :=
  ∑' i : ℤ, componentDist m i x y

theorem distance_nonneg (x y : Chain A l r) : 0 ≤ distance m x y := by
  exact tsum_nonneg (fun i => @dist_nonneg _ (m i).toPseudoMetricSpace _ _)

theorem component_le_distance (i : ℤ) (x y : Chain A l r) :
    componentDist m i x y ≤ distance m x y := by
  exact (summable_componentDist m x y).le_tsum i
    (fun j _ => @dist_nonneg _ (m j).toPseudoMetricSpace _ _)

theorem distance_self (x : Chain A l r) : distance m x x = 0 := by
  unfold distance
  have h : (fun i => componentDist m i x x) = (fun _ => (0 : ℝ)) :=
    funext fun i => @dist_self _ (m i).toPseudoMetricSpace _
  rw [h, tsum_zero]

theorem distance_comm (x y : Chain A l r) : distance m x y = distance m y x := by
  unfold distance
  apply tsum_congr
  intro i
  exact @dist_comm _ (m i).toPseudoMetricSpace _ _

theorem distance_triangle (x y z : Chain A l r) :
    distance m x z ≤ distance m x y + distance m y z := by
  unfold distance
  rw [← (summable_componentDist m x y).tsum_add (summable_componentDist m y z)]
  apply (summable_componentDist m x z).tsum_le_tsum _
    ((summable_componentDist m x y).add (summable_componentDist m y z))
  intro i
  exact @dist_triangle _ (m i).toPseudoMetricSpace _ _ _

theorem eq_of_distance_eq_zero (hlr : l ≠ r) {x y : Chain A l r}
    (h : distance m x y = 0) : x = y := by
  apply proj_separates hlr
  intro i
  exact @eq_of_dist_eq_zero _ (m i) _ _
    (le_antisymm ((component_le_distance m i x y).trans_eq h)
      (@dist_nonneg _ (m i).toPseudoMetricSpace _ _))

noncomputable def metric (hlr : l ≠ r) : MetricSpace (Chain A l r) where
  dist := distance m
  dist_self := distance_self m
  dist_comm := distance_comm m
  dist_triangle := distance_triangle m
  eq_of_dist_eq_zero := eq_of_distance_eq_zero m hlr

theorem inc_distance (hlr : l ≠ r) (i : ℤ) (a b : A) :
    distance m (inc (l := l) (r := r) i a) (inc i b) = @dist _ (m i).toDist a b := by
  unfold distance
  rw [tsum_eq_single i]
  · simp only [componentDist, proj_inc_same hlr]
  · intro j hj
    rcases lt_or_gt_of_ne hj with h | h
    · unfold componentDist
      rw [proj_inc_left h, proj_inc_left h]
      exact @dist_self _ (m j).toPseudoMetricSpace _
    · unfold componentDist
      rw [proj_inc_right h, proj_inc_right h]
      exact @dist_self _ (m j).toPseudoMetricSpace _

theorem proj_lipschitz (hlr : l ≠ r) (i : ℤ) :
    letI := m i
    letI := metric m hlr
    LipschitzWith 1 (fun x : Chain A l r => x.proj i) := by
  letI := m i
  letI := metric m hlr
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  exact component_le_distance m i x y

theorem inc_isometry (hlr : l ≠ r) (i : ℤ) :
    letI := m i
    letI := metric m hlr
    Isometry (inc (l := l) (r := r) i) := by
  letI := m i
  letI := metric m hlr
  exact Isometry.of_dist_eq (inc_distance m hlr i)

end Metric

end Chain

end MO275492

end

-- MO275492ChainMaps
section

namespace MO275492.Chain

open Set Filter Topology
open scoped NNReal

variable {A B : Type} {l r : A} {l' r' : B}

def liftMap (f : A → B) (hi : Function.Injective f) (hl : f l = l') (hr : f r = r') :
    Chain A l r → Chain B l' r'
  | vertex j => vertex j
  | edge j a ha hb =>
    edge j (f a) (fun H => ha (hi (H.trans hl.symm))) (fun H => hb (hi (H.trans hr.symm)))

theorem proj_liftMap (f : A → B) (hi : Function.Injective f) (hl : f l = l') (hr : f r = r')
    (i : ℤ) (x : Chain A l r) :
    (liftMap f hi hl hr x).proj i = f (x.proj i) := by
  cases x
  · simp only [liftMap, proj]; split <;> simp_all
  · simp only [liftMap, proj]; split <;> simp_all; split <;> simp_all

theorem index_liftMap (f : A → B) (hi : Function.Injective f) (hl : f l = l') (hr : f r = r')
    (x : Chain A l r) : (liftMap f hi hl hr x).index = x.index := by
  cases x <;> rfl

theorem liftMap_inc (f : A → B) (hi : Function.Injective f) (hl : f l = l') (hr : f r = r')
    (i : ℤ) (x : A) : liftMap f hi hl hr (inc i x) = inc i (f x) := by
  classical
  simp only [inc]
  split
  · rename_i h; simp [h, hl, liftMap]
  split
  · rename_i h1 h2
    have h1' : f x ≠ l' := fun h => h1 (hi (h.trans hl.symm))
    have hrr : r' ≠ l' := by rw [← hr, ← h2]; exact h1'
    simp [hrr, h2, hr, liftMap]
  · rename_i h1 h2
    have h1' : f x ≠ l' := fun h => h1 (hi (h.trans hl.symm))
    have h2' : f x ≠ r' := fun h => h2 (hi (h.trans hr.symm))
    simp [h1', h2', liftMap]

theorem liftMap_injective (hlr : l ≠ r)
    (f : A → B) (hi : Function.Injective f) (hl : f l = l') (hr : f r = r') :
    Function.Injective (liftMap f hi hl hr) := by
  intro x y h
  apply proj_separates hlr
  intro j
  apply hi
  rw [← proj_liftMap f hi hl hr, ← proj_liftMap f hi hl hr, h]

section

variable (m : ℤ → MetricSpace A) (m' : ℤ → MetricSpace B)

theorem distance_mapped_le (K : ℝ)
    (f : A → B) (hi : Function.Injective f) (hl : f l = l') (hr : f r = r')
    (hLip : ∀ (j : ℤ) (a b : A), @dist _ (m' j).toDist (f a) (f b) ≤
      K * @dist _ (m j).toDist a b) (x y : Chain A l r) :
    distance m' (liftMap f hi hl hr x) (liftMap f hi hl hr y) ≤ K * distance m x y := by
  unfold distance
  rw [← tsum_mul_left]
  apply (summable_componentDist m' _ _).tsum_le_tsum _ ((summable_componentDist m x y).mul_left K)
  intro j
  unfold componentDist
  simp only [proj_liftMap]
  exact hLip j _ _

theorem le_mapped_distance (K : ℝ)
    (f : A → B) (hi : Function.Injective f) (hl : f l = l') (hr : f r = r')
    (hAnti : ∀ (j : ℤ) (a b : A), @dist _ (m j).toDist a b ≤
      K * @dist _ (m' j).toDist (f a) (f b)) (x y : Chain A l r) :
    distance m x y ≤ K * distance m' (liftMap f hi hl hr x) (liftMap f hi hl hr y) := by
  unfold distance
  rw [← tsum_mul_left]
  apply (summable_componentDist m _ _).tsum_le_tsum _
    ((summable_componentDist m' _ _).mul_left K)
  intro j
  unfold componentDist
  simp only [proj_liftMap]
  exact hAnti j _ _

theorem liftMap_isometry (hlr : l ≠ r) (hlr' : l' ≠ r')
    (f : A → B) (hi : Function.Injective f) (hl : f l = l') (hr : f r = r')
    (hIso : ∀ (j : ℤ) (a b : A), @dist _ (m' j).toDist (f a) (f b) =
      @dist _ (m j).toDist a b) :
    letI := metric m hlr
    letI := metric m' hlr'
    Isometry (liftMap f hi hl hr) := by
  letI := metric m hlr
  letI := metric m' hlr'
  apply Isometry.of_dist_eq
  intro x y
  change distance m' (liftMap f hi hl hr x) (liftMap f hi hl hr y) = distance m x y
  unfold distance
  apply tsum_congr
  intro j
  unfold componentDist
  simp only [proj_liftMap]
  exact hIso j _ _

theorem liftMap_isEmbedding (hlr : l ≠ r) (hlr' : l' ≠ r') (K : ℝ≥0)
    (f : A → B) (hi : Function.Injective f) (hl : f l = l') (hr : f r = r')
    (hLip : ∀ (j : ℤ) (a b : A), @dist _ (m' j).toDist (f a) (f b) ≤
      @dist _ (m j).toDist a b)
    (hAnti : ∀ (j : ℤ) (a b : A), @dist _ (m j).toDist a b ≤
      (K : ℝ) * @dist _ (m' j).toDist (f a) (f b)) :
    letI := metric m hlr
    letI := metric m' hlr'
    IsEmbedding (liftMap f hi hl hr) := by
  letI := metric m hlr
  letI := metric m' hlr'
  have hAnti' : AntilipschitzWith K (liftMap f hi hl hr) :=
    AntilipschitzWith.of_le_mul_dist (le_mapped_distance m m' K f hi hl hr hAnti)
  have hLip' : LipschitzWith 1 (liftMap f hi hl hr) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change distance m' (liftMap f hi hl hr x) (liftMap f hi hl hr y) ≤ 1 * distance m x y
    exact distance_mapped_le m m' 1 f hi hl hr (fun j a b => by simpa using hLip j a b) x y
  exact hAnti'.isEmbedding hLip'.continuous

end

end MO275492.Chain

end

-- MO275492ChainTopology
section

namespace MO275492.Chain

open Set Filter Topology

variable {A : Type} {l r : A}

theorem inc_left (i : ℤ) : inc (l := l) (r := r) i l = vertex i := by
  simp [inc]

theorem inc_right (hlr : l ≠ r) (i : ℤ) : inc (l := l) (r := r) i r = vertex (i + 1) := by
  simp [inc, hlr.symm]

theorem inc_surj_range (x : Chain A l r) : ∃ i a, inc i a = x := by
  cases x with
  | vertex i => exact ⟨i, l, inc_left i⟩
  | edge i a hal har => exact ⟨i, a, by simp [inc, hal, har]⟩

theorem inc_glue (hlr : l ≠ r) (i : ℤ) :
    inc (l := l) (r := r) i r = inc (i+1) l := by
  rw [inc_left, inc_right hlr]

theorem inc_sep (hlr : l ≠ r) {i j : ℤ} {a b : A} (hij : i < j)
    (h : inc (l := l) (r := r) i a = inc j b) : j = i+1 ∧ a = r ∧ b = l := by
  have ha := congrArg (proj i) h
  have hb := congrArg (proj j) h
  rw [proj_inc_same hlr, proj_inc_left hij] at ha
  rw [proj_inc_right hij, proj_inc_same hlr] at hb
  subst a
  subst b
  rw [inc_right hlr, inc_left] at h
  exact ⟨(vertex.inj h).symm, rfl, rfl⟩

section

variable (m : ℤ → MetricSpace A)

theorem family_locallyFinite (hlr : l ≠ r) :
    letI := metric m hlr
    LocallyFinite (fun i : ℤ => range (inc (l := l) (r := r) i)) := by
  letI := metric m hlr
  intro x
  cases x with
  | vertex i =>
    let d1 := @dist A (m (i-1)).toDist l r
    let d2 := @dist A (m i).toDist l r
    have hd1 : 0 < d1 := @dist_pos _ (m (i-1)) l r |>.mpr hlr
    have hd2 : 0 < d2 := @dist_pos _ (m i) l r |>.mpr hlr
    refine ⟨Metric.ball (vertex i) (min d1 d2), Metric.ball_mem_nhds _ (lt_min hd1 hd2), ?_⟩
    apply ((Finset.Icc (i-1) i).finite_toSet).subset
    intro j hj
    change (range (inc j) ∩ Metric.ball (vertex i) (min d1 d2)).Nonempty at hj
    obtain ⟨y, ⟨⟨b, rfl⟩, hy⟩⟩ := hj
    simp only [Finset.mem_coe, Finset.mem_Icc]
    constructor
    · by_contra! h
      have hle := component_le_distance m (i-1) (inc (l := l) (r := r) j b) (vertex i)
      have hh : proj (i-1) (vertex i : Chain A l r) = r := by
        simp [proj, show ¬i ≤ i - 1 by omega]
      unfold componentDist at hle
      rw [proj_inc_right h, hh] at hle
      exact (not_lt_of_ge ((min_le_left _ _).trans hle)) hy
    · by_contra! h
      have hle := component_le_distance m i (inc (l := l) (r := r) j b) (vertex i)
      have hh : proj i (vertex i : Chain A l r) = l := by simp [proj]
      unfold componentDist at hle
      rw [proj_inc_left h, hh, @dist_comm _ (m i).toPseudoMetricSpace] at hle
      exact (not_lt_of_ge ((min_le_right _ _).trans hle)) hy
  | edge i a hla hra =>
    let d1 := @dist A (m i).toDist l a
    let d2 := @dist A (m i).toDist r a
    have hd1 : 0 < d1 := @dist_pos _ (m i) l a |>.mpr hla.symm
    have hd2 : 0 < d2 := @dist_pos _ (m i) r a |>.mpr hra.symm
    refine ⟨Metric.ball (edge i a hla hra) (min d1 d2),
      Metric.ball_mem_nhds _ (lt_min hd1 hd2), ?_⟩
    apply (Set.finite_singleton i).subset
    intro j hj
    change (range (inc j) ∩ Metric.ball (edge i a hla hra) (min d1 d2)).Nonempty at hj
    obtain ⟨u, ⟨⟨b, rfl⟩, hball⟩⟩ := hj
    rw [mem_singleton_iff]
    have hh : proj i (edge i a hla hra) = a := by simp [proj]
    have hle := component_le_distance m i (inc (l := l) (r := r) j b) (edge i a hla hra)
    unfold componentDist at hle
    rw [hh] at hle
    rcases lt_trichotomy j i with h | h | h
    · rw [proj_inc_right h] at hle
      exact ((not_lt_of_ge ((min_le_left _ _).trans hle)) hball).elim
    · exact h
    · rw [proj_inc_left h] at hle
      exact ((not_lt_of_ge ((min_le_right _ _).trans hle)) hball).elim

theorem weak_closed (hlr : l ≠ r) (hca : ∀ i, @CompactSpace A (m i).toUniformSpace.toTopologicalSpace) :
    letI := metric m hlr
    ∀ S : Set (Chain A l r), (∀ i : ℤ, @IsClosed A (m i).toUniformSpace.toTopologicalSpace ((inc i) ⁻¹' S)) →
      IsClosed S := by
  letI := metric m hlr
  intro S hs
  let T (i : ℤ) : Set (Chain A l r) := inc i '' (inc i ⁻¹' S)
  have hloc : LocallyFinite T :=
    (family_locallyFinite m hlr).subset (fun i x hx => by
      rcases hx with ⟨b, _, rfl⟩
      exact mem_range_self b)
  have hS : S = ⋃ i, T i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, b, rfl⟩ := inc_surj_range x
      exact mem_iUnion.mpr ⟨i, b, hx, rfl⟩
    · intro hx
      obtain ⟨i, b, hb, rfl⟩ := mem_iUnion.mp hx
      exact hb
  rw [hS]
  apply hloc.isClosed_iUnion
  intro i
  letI := m i
  letI := hca i
  exact ((hs i).isCompact.image (inc_isometry m hlr i).continuous).isClosed

theorem compact_in_finite_pieces (hlr : l ≠ r) :
    letI := metric m hlr
    ∀ K : Set (Chain A l r), IsCompact K → ∃ lo hi : ℤ,
      ∀ x ∈ K, ∃ i, lo ≤ i ∧ i ≤ hi ∧ x ∈ range (inc i) := by
  letI := metric m hlr
  intro K hK
  let I := {i : ℤ | (range (inc (l := l) (r := r) i) ∩ K).Nonempty}
  have hI : I.Finite := (family_locallyFinite m hlr).finite_nonempty_inter_compact hK
  obtain ⟨lo, hlo⟩ := hI.bddBelow
  obtain ⟨hi, hhi⟩ := hI.bddAbove
  refine ⟨lo, hi, ?_⟩
  intro x hx
  obtain ⟨j, a, h⟩ := inc_surj_range x
  have hm : x ∈ range (inc j) := ⟨a,h⟩
  have hj : j ∈ I := ⟨x,hm,hx⟩
  exact ⟨j, hlo hj, hhi hj, hm⟩

theorem vertex_distance (i j : ℤ) (h : i ≤ j) :
    distance m (vertex i : Chain A l r) (vertex j) =
      ∑ k ∈ Finset.Ico i j, @dist A (m k).toDist l r := by
  unfold distance
  rw [tsum_eq_sum (s := Finset.Ico i j)]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    unfold componentDist
    rw [show proj k (vertex i : Chain A l r) = l by simp [proj, hk'.1],
      show proj k (vertex j : Chain A l r) = r by simp [proj, not_le.mpr hk'.2]]
  · intro k hk
    change componentDist m k (vertex i : Chain A l r) (vertex j) = 0
    unfold componentDist
    by_cases hki : k < i
    · have hkj : k < j := hki.trans_le h
      rw [show proj k (vertex i : Chain A l r) = r by simp [proj, not_le.mpr hki],
        show proj k (vertex j : Chain A l r) = r by simp [proj, not_le.mpr hkj]]
      exact @dist_self _ (m k).toPseudoMetricSpace _
    · have hjk : j ≤ k := by
        contrapose! hk
        exact Finset.mem_Ico.mpr ⟨le_of_not_gt hki,hk⟩
      rw [show proj k (vertex i : Chain A l r) = l by simp [proj, h.trans hjk],
        show proj k (vertex j : Chain A l r) = l by simp [proj, hjk]]
      exact @dist_self _ (m k).toPseudoMetricSpace _

end

end MO275492.Chain

end

-- MO275492ChainProper
section

namespace MO275492.Chain

open Set Filter Topology

variable {A : Type} {l r : A} (m : ℤ → MetricSpace A)

theorem index_dist_le (hlr : l ≠ r) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ (i : ℤ) (a b : A), @dist _ (m i).toDist a b ≤ D)
    (x : Chain A l r) : distance m x (vertex x.index) ≤ D := by
  cases x with
  | vertex k => simpa only [index, distance_self] using hD
  | edge k a hl hr =>
    have hi : inc (l := l) (r := r) k a = edge k a hl hr := by simp [inc, hl, hr]
    have hv : inc (l := l) (r := r) k l = vertex k := inc_left k
    change distance m (edge k a hl hr) (vertex k) ≤ D
    rw [← hi, ← hv, inc_distance m hlr]
    exact hdiam _ _ _

theorem far_vertex_le_distance (a b : ℤ) (hab : a ≤ b)
    (hunit : ∀ i : ℤ, a ≤ i → i < b → 1 ≤ @dist _ (m i).toDist l r) :
    ((b - a : ℤ) : ℝ) ≤ distance m (vertex a : Chain A l r) (vertex b) := by
  rw [vertex_distance m a b hab]
  have hC : (∑ _ ∈ Finset.Ico a b, (1 : ℝ)) = ((b - a : ℤ) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Int.card_Ico_of_le a b hab
  rw [← hC]
  exact Finset.sum_le_sum (fun i hi => hunit i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)

theorem chain_not_bounded (hlr : l ≠ r) (hneg : ∀ i : ℤ, i < 0 →
    1 ≤ @dist _ (m i).toDist l r) :
    letI := metric m hlr
    ¬ Bornology.IsBounded (Set.univ : Set (Chain A l r)) := by
  letI := metric m hlr
  intro hb
  obtain ⟨ε, hε⟩ := hb.subset_closedBall (vertex 0)
  obtain ⟨j, hj⟩ := exists_int_lt (min (-ε) 0)
  have hj0 : j < 0 := by exact_mod_cast hj.trans_le (min_le_right _ _)
  have hd := far_vertex_le_distance m j 0 hj0.le (fun _ _ hi => hneg _ hi)
  have hmem : vertex j ∈ Metric.closedBall (vertex 0 : Chain A l r) ε := hε (mem_univ _)
  change distance m (vertex j : Chain A l r) (vertex 0) ≤ ε at hmem
  simp only [Int.cast_sub, Int.cast_zero] at hd
  linarith [hj.trans_le (min_le_left _ _)]

theorem chain_proper (hlr : l ≠ r)
    (hca : ∀ i, @CompactSpace A (m i).toUniformSpace.toTopologicalSpace)
    {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ (i : ℤ) (a b : A), @dist _ (m i).toDist a b ≤ D)
    (N : ℤ) (hneg : ∀ i : ℤ, i < 0 → 1 ≤ @dist _ (m i).toDist l r)
    (hpos : ∀ i : ℤ, N ≤ i → 1 ≤ @dist _ (m i).toDist l r) :
    letI := metric m hlr
    ProperSpace (Chain A l r) := by
  letI := metric m hlr
  constructor
  intro x ε
  obtain ⟨K, hK⟩ := exists_int_gt
    (ε + D + max (distance m x (vertex 0)) (distance m x (vertex N)) + 1)
  let F := Finset.Icc (-K) (N+K)
  have hS : Metric.closedBall x ε ⊆ ⋃ i ∈ (F : Set ℤ), range (inc i) := by
    intro y hy
    have hY : distance m y x ≤ ε := hy
    have hdiff := index_dist_le m hlr hD hdiam y
    have hyV (k : ℤ) : distance m (vertex y.index : Chain A l r) (vertex k) ≤
          D + ε + distance m x (vertex k) := by
      have hcut1 := distance_triangle m (vertex y.index) y (vertex k)
      have hcut2 := distance_triangle m y x (vertex k)
      rw [distance_comm m (vertex y.index) y] at hcut1
      linarith
    have hLo : -K ≤ y.index := by
      by_contra! hh
      by_cases hz : y.index ≤ 0
      · have hf := far_vertex_le_distance m y.index 0 hz (fun _ _ hi => hneg _ hi)
        simp only [Int.cast_sub, Int.cast_zero] at hf
        have ht : (y.index : ℝ) < -K := by exact_mod_cast hh
        linarith [hyV 0, le_max_left (distance m x (vertex 0)) (distance m x (vertex N))]
      · have hnon : 0 ≤ (y.index : ℝ) := by exact_mod_cast (le_of_not_ge hz)
        have hε : 0 ≤ ε := (distance_nonneg m y x).trans hY
        have hmax : 0 ≤ max (distance m x (vertex 0)) (distance m x (vertex N)) :=
          le_max_of_le_left (distance_nonneg _ _ _)
        have ht : (y.index : ℝ) < -K := by exact_mod_cast hh
        linarith
    have hHi : y.index ≤ N+K := by
      by_contra! hh
      by_cases hz : N ≤ y.index
      · have hf := far_vertex_le_distance m N y.index hz (fun _ hi _ => hpos _ hi)
        rw [distance_comm m (vertex N)] at hf
        simp only [Int.cast_sub] at hf
        have ht : (N : ℝ) + K < y.index := by exact_mod_cast hh
        linarith [hyV N, le_max_right (distance m x (vertex 0)) (distance m x (vertex N))]
      · have hε : 0 ≤ ε := (distance_nonneg m y x).trans hY
        have hmax : 0 ≤ max (distance m x (vertex 0)) (distance m x (vertex N)) :=
          le_max_of_le_left (distance_nonneg _ _ _)
        have ht : (N : ℝ) + K < y.index := by exact_mod_cast hh
        have hh' : (y.index : ℝ) < N := by exact_mod_cast (lt_of_not_ge hz)
        linarith
    have hyR : y ∈ range (inc (l := l) (r := r) y.index) := by
      cases y with
      | vertex i => exact ⟨l, inc_left i⟩
      | edge i a hl hr => exact ⟨a, by simp [index, inc, hl, hr]⟩
    exact mem_iUnion.mpr ⟨y.index, mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hLo,hHi⟩, hyR⟩⟩
  apply IsCompact.of_isClosed_subset _ Metric.isClosed_closedBall hS
  apply F.finite_toSet.isCompact_biUnion
  intro i _
  letI := m i
  letI := hca i
  exact isCompact_range (inc_isometry m hlr i).continuous

end MO275492.Chain

end

-- MO275492SegmentJoin
section

namespace MO275492.Segment

open Set
open scoped unitInterval

lemma reach {D d : ℝ} (h₀ : 0 ≤ d) (h₁ : d ≤ D) : ∃ t : I, (t : ℝ) * D = d := by
  rcases (h₀.trans h₁).eq_or_lt with h | h
  · exact ⟨0, by change 0 * D = d; linarith⟩
  · exact ⟨⟨d / D, div_nonneg h₀ h.le, (div_le_one h).mpr h₁⟩, div_mul_cancel₀ _ h.ne'⟩

lemma rescale_dist (s t : I) {D : ℝ} (hd : 0 ≤ D) :
    dist s t * D = |(s : ℝ) * D - (t : ℝ) * D| := by
  change |(s : ℝ) - t| * D = _
  rw [← sub_mul, abs_mul, abs_of_nonneg hd]

variable {A : Type} [MetricSpace A] {x y z : A} {g h : I → A}

lemma cross_bound (hxy : Segment x y g) (hyz : Segment y z h) (s t : I) :
    dist (g s) (h t) ≤ |(s : ℝ) * dist x y - (dist x y + (t : ℝ) * dist y z)| := by
  have hs : dist (g s) y = (1 - (s : ℝ)) * dist x y := by
    have hs := hxy.2.2 s 1
    rw [hxy.2.1] at hs
    change dist (g s) y = |(s : ℝ) - 1| * dist x y at hs
    rwa [abs_of_nonpos (sub_nonpos.mpr s.property.2), neg_sub] at hs
  have ht : dist y (h t) = (t : ℝ) * dist y z := by
    have ht := hyz.2.2 0 t
    rw [hyz.1] at ht
    change dist y (h t) = |0 - (t : ℝ)| * dist y z at ht
    rwa [zero_sub, abs_neg, abs_of_nonneg t.property.1] at ht
  refine (dist_triangle (g s) y (h t)).trans ?_
  rw [hs, ht, abs_sub_comm]
  exact le_trans (le_of_eq (by ring)) (le_abs_self _)

/-- The arc-length graph of two segments is single valued, even for segments of zero
length. This gives a concatenation without excluding either endpoint from either arc. -/
theorem join (hxy : Segment x y g) (hyz : Segment y z h)
    (hD : dist x z = dist x y + dist y z) :
    ∃ f, Segment x z f ∧ Set.range g ⊆ Set.range f ∧ Set.range h ⊆ Set.range f := by
  let L := dist x y
  let R := dist y z
  let D := dist x z
  have hL : 0 ≤ L := dist_nonneg
  have hR : 0 ≤ R := dist_nonneg
  have hDz : 0 ≤ D := dist_nonneg
  have he : D = L + R := hD
  let Arc : ℝ → A → Prop := fun d a =>
    (∃ s : I, d = (s : ℝ) * L ∧ a = g s) ∨
    (∃ t : I, d = L + (t : ℝ) * R ∧ a = h t)
  have hArc : ∀ d b u v, Arc d u → Arc b v → dist u v ≤ |d - b| := by
    intro d b u v hu hv
    rcases hu with ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩ <;>
      rcases hv with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
    · rw [hxy.2.2, rescale_dist s t hL]
    · exact cross_bound hxy hyz s t
    · rw [dist_comm, abs_sub_comm]
      exact cross_bound hxy hyz t s
    · rw [hyz.2.2, rescale_dist s t hR, add_sub_add_left_eq_sub]
  have hex (s : I) : ∃ a, Arc ((s : ℝ) * D) a := by
    rcases le_total ((s : ℝ) * D) L with hs | hs
    · obtain ⟨t, ht⟩ := reach (mul_nonneg s.property.1 hDz) hs
      exact ⟨g t, .inl ⟨t, ht.symm, rfl⟩⟩
    · have hsd := mul_le_of_le_one_left hDz s.property.2
      obtain ⟨t, ht⟩ := reach (sub_nonneg.mpr hs) (show (s : ℝ) * D - L ≤ R by linarith)
      exact ⟨h t, .inr ⟨t, by linarith, rfl⟩⟩
  choose f hf using hex
  have unique (s : I) (a) (ha : Arc ((s : ℝ) * D) a) : f s = a := by
    apply dist_le_zero.mp
    simpa using hArc _ _ _ _ (hf s) ha
  have incl (d a) (hd : 0 ≤ d) (hd' : d ≤ D) (ha : Arc d a) : a ∈ range f := by
    obtain ⟨s, hs⟩ := reach hd hd'
    exact ⟨s, unique s a (hs.symm ▸ ha)⟩
  refine ⟨f, Segment.of_le ?_ ?_ ?_, ?_, ?_⟩
  · exact unique 0 x (.inl ⟨0, by simp, hxy.1.symm⟩)
  · exact unique 1 z (.inr ⟨1, by simp [he], hyz.2.1.symm⟩)
  · intro s t
    rw [rescale_dist s t hDz]
    exact hArc _ _ _ _ (hf s) (hf t)
  · rintro _ ⟨s, rfl⟩
    exact incl _ _ (mul_nonneg s.property.1 hL)
      ((mul_le_of_le_one_left hL s.property.2).trans (by linarith)) (.inl ⟨s, rfl, rfl⟩)
  · rintro _ ⟨t, rfl⟩
    exact incl _ _ (add_nonneg hL (mul_nonneg t.property.1 hR))
      (by rw [he]; exact add_le_add_right (mul_le_of_le_one_left hR t.property.2) L)
      (.inr ⟨t, rfl, rfl⟩)

end MO275492.Segment

end

-- MO275492ChainSegments
section

namespace MO275492

open Set
open scoped unitInterval

theorem Segment.chain_reverse {A : Type} [MetricSpace A] {x y : A}
    {γ : unitInterval → A} (hγ : Segment x y γ) :
    Segment y x (γ ∘ unitInterval.symm) := by
  refine ⟨by simpa using hγ.2.1, by simpa using hγ.1, ?_⟩
  intro s t
  change dist (γ (unitInterval.symm s)) (γ (unitInterval.symm t)) = _
  rw [hγ.2.2, dist_comm y x]
  congr 1
  change |(1 - (s : ℝ)) - (1 - (t : ℝ))| = |(s : ℝ) - t|
  rw [show (1 - (s : ℝ)) - (1 - (t : ℝ)) = (t : ℝ) - s by ring, abs_sub_comm]

theorem Segment.range_chain_reverse {A : Type} (γ : unitInterval → A) :
    range (γ ∘ unitInterval.symm) = range γ :=
  unitInterval.symm_bijective.surjective.range_comp γ

namespace Chain

variable {A : Type} {l r : A}
variable (m : ℤ → MetricSpace A) (hlr : l ≠ r)

theorem inc_proj_index (x : Chain A l r) : inc x.index (x.proj x.index) = x := by
  classical
  cases x with
  | vertex i => simp [index, proj, inc]
  | edge i a hal har => simp [index, proj, inc, hal, har]

theorem segment_inc (i : ℤ) {a b : A} {g : unitInterval → A}
    (hg : @Segment A (m i) a b g) :
    let := metric m hlr
    Segment (inc (l := l) (r := r) i a) (inc i b) (inc i ∘ g) := by
  let := metric m hlr
  refine ⟨congrArg (inc i) hg.1, congrArg (inc i) hg.2.1, ?_⟩
  intro s t
  change distance m (inc i (g s)) (inc i (g t)) = dist s t * distance m (inc i a) (inc i b)
  rw [inc_distance m hlr, inc_distance m hlr, hg.2.2]

theorem distance_split_vertex (x y : Chain A l r) (k : ℤ)
    (hx : x.index < k) (hy : k ≤ y.index) :
    distance m x y = distance m x (vertex k) + distance m (vertex k) y := by
  unfold distance
  rw [← (summable_componentDist m x (vertex k)).tsum_add
    (summable_componentDist m (vertex k) y)]
  apply tsum_congr
  intro j
  let := m j
  change dist (x.proj j) (y.proj j) =
    dist (x.proj j) ((vertex k : Chain A l r).proj j) +
      dist ((vertex k : Chain A l r).proj j) (y.proj j)
  rcases lt_or_ge j k with h | h
  · have h1 : (vertex k : Chain A l r).proj j = r := proj_lt_index h
    rw [h1, proj_lt_index (h.trans_le hy), dist_self, add_zero]
  · have h1 : (vertex k : Chain A l r).proj j = l := by simp [proj, h]
    rw [h1, proj_index_lt (hx.trans_le h), dist_self, zero_add]

theorem segment_exists (hgeo : ∀ i (a b : A), ∃ g, @Segment A (m i) a b g)
    (x y : Chain A l r) : let := metric m hlr; ∃ g, Segment x y g := by
  let := metric m hlr
  have aux : ∀ (N : ℕ) (a b : Chain A l r), a.index ≤ b.index →
      (b.index - a.index).toNat ≤ N → ∃ g, Segment a b g := by
    intro N
    induction N with
    | zero =>
      intro a b hab h
      have he : a.index = b.index := by omega
      let i := a.index
      obtain ⟨g, hg⟩ := hgeo i (a.proj i) (b.proj i)
      have hi := segment_inc m hlr i hg
      change Segment (inc a.index (a.proj a.index)) (inc a.index (b.proj a.index)) _ at hi
      rw [inc_proj_index, he, inc_proj_index] at hi
      exact ⟨_, hi⟩
    | succ N ih =>
      intro a b hab h
      by_cases he : a.index = b.index
      · exact ih a b hab (by omega)
      let k := a.index + 1
      let z : Chain A l r := vertex k
      obtain ⟨g, hg⟩ := hgeo a.index (a.proj a.index) r
      have hg1 := segment_inc m hlr a.index hg
      have hz : inc (l := l) (r := r) a.index r = z := by
        classical
        simp [z, k, inc, hlr.symm]
      rw [inc_proj_index, hz] at hg1
      have hz' : z.index = k := rfl
      have hzb : z.index ≤ b.index := by rw [hz']; dsimp [k]; omega
      obtain ⟨p, hp⟩ := ih z b hzb (by rw [hz']; dsimp [k]; omega)
      obtain ⟨q, hq, _, _⟩ := hg1.join hp
        (distance_split_vertex m a b k (by dsimp [k]; omega) hzb)
      exact ⟨q, hq⟩
  rcases le_total x.index y.index with h | h
  · exact aux _ x y h le_rfl
  · obtain ⟨g, hg⟩ := aux _ y x h le_rfl
    exact ⟨_, hg.chain_reverse⟩

theorem distance_split_component (hmark : l ≠ r) (x y : Chain A l r) (i : ℤ)
    (hx : x.index ≤ i) (hy : i ≤ y.index) :
    distance m x y =
      (distance m x (inc i (x.proj i)) +
        distance m (inc (l := l) (r := r) i (x.proj i)) (inc i (y.proj i))) +
        distance m (inc i (y.proj i)) y := by
  let a := inc (l := l) (r := r) i (x.proj i)
  let b := inc (l := l) (r := r) i (y.proj i)
  change distance m x y = (distance m x a + distance m a b) + distance m b y
  unfold distance
  rw [← (summable_componentDist m x a).tsum_add (summable_componentDist m a b),
    ← ((summable_componentDist m x a).add (summable_componentDist m a b)).tsum_add
      (summable_componentDist m b y)]
  apply tsum_congr
  intro j
  let := m j
  change dist (x.proj j) (y.proj j) =
    (dist (x.proj j) (a.proj j) + dist (a.proj j) (b.proj j)) + dist (b.proj j) (y.proj j)
  rcases lt_trichotomy j i with h | hEq | h
  · rw [show a.proj j = r from proj_inc_left h _, show b.proj j = r from proj_inc_left h _,
      proj_lt_index (h.trans_le hy), dist_self, add_zero, add_zero]
  · subst j
    rw [show a.proj i = x.proj i from proj_inc_same hmark _ _,
      show b.proj i = y.proj i from proj_inc_same hmark _ _, dist_self, dist_self,
      zero_add, add_zero]
  · rw [show a.proj j = l from proj_inc_right h _, show b.proj j = l from proj_inc_right h _,
      proj_index_lt (hx.trans_lt h), dist_self, zero_add, zero_add]

theorem segment_prescribed (hgeo : ∀ i (a b : A), ∃ g, @Segment A (m i) a b g)
    (x y : Chain A l r) (i : ℤ) (g : unitInterval → A)
    (hg : @Segment A (m i) (x.proj i) (y.proj i) g) (hne : x.proj i ≠ y.proj i) :
    let := metric m hlr
    ∃ p, Segment x y p ∧ range (inc i ∘ g) ⊆ range p := by
  let := metric m hlr
  have aux (u v : Chain A l r) (huv : u.index ≤ v.index) (p : unitInterval → A)
      (hp : @Segment A (m i) (u.proj i) (v.proj i) p) (hn : u.proj i ≠ v.proj i) :
      ∃ f, Segment u v f ∧ range (inc i ∘ p) ⊆ range f := by
    have hu : u.index ≤ i := by
      by_contra! hi
      exact hn ((proj_lt_index hi).trans (proj_lt_index (hi.trans_le huv)).symm)
    have hv : i ≤ v.index := by
      by_contra! hi
      exact hn ((proj_index_lt (huv.trans_lt hi)).trans (proj_index_lt hi).symm)
    let a := inc (l := l) (r := r) i (u.proj i)
    let b := inc (l := l) (r := r) i (v.proj i)
    have he : dist u v = (dist u a + dist a b) + dist b v :=
      distance_split_component m hlr u v i hu hv
    have he' : dist u b = dist u a + dist a b := by
      linarith [dist_triangle u a b, dist_triangle u b v]
    obtain ⟨q, hq⟩ := segment_exists m hlr hgeo u a
    obtain ⟨s, hs⟩ := segment_exists m hlr hgeo b v
    have hp' := segment_inc m hlr i hp
    obtain ⟨t, ht, _, hpt⟩ := hq.join hp' he'
    obtain ⟨f, hf, htf, _⟩ := ht.join hs (by rw [he', he])
    exact ⟨f, hf, hpt.trans htf⟩
  rcases le_total x.index y.index with h | h
  · exact aux x y h g hg hne
  · let := m i
    obtain ⟨f, hf, hfg⟩ := aux y x h _ hg.chain_reverse hne.symm
    refine ⟨_, hf.chain_reverse, ?_⟩
    rw [Segment.range_chain_reverse]
    have hr : range (inc (l := l) (r := r) i ∘ (g ∘ unitInterval.symm)) =
        range (inc i ∘ g) := Segment.range_chain_reverse (inc i ∘ g)
    exact hr ▸ hfg

end Chain
end MO275492

end

-- MO275492TowerMetric
section

namespace MO275492.Tower

open Set Filter Topology

noncomputable def finalWidth (k : ℤ) : ℝ :=
  if 0 ≤ k then (1/2 : ℝ)^(k.toNat+1) else 1

noncomputable def stageWidth (i : ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k ∧ k < (i : ℤ) then finalWidth k else 1

theorem finalWidth_pos (k : ℤ) : 0 < finalWidth k := by
  unfold finalWidth
  split <;> positivity

theorem finalWidth_le (k : ℤ) : finalWidth k ≤ 1 := by
  unfold finalWidth
  split
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · rfl

theorem stageWidth_pos (i : ℕ) (k : ℤ) : 0 < stageWidth i k := by
  unfold stageWidth
  split
  · exact finalWidth_pos _
  · exact zero_lt_one

theorem stageWidth_le (i : ℕ) (k : ℤ) : stageWidth i k ≤ 1 := by
  unfold stageWidth
  split
  · exact finalWidth_le _
  · rfl

theorem stageWidth_neg (i : ℕ) {k : ℤ} (hk : k < 0) : stageWidth i k = 1 := by
  simp [stageWidth, not_le.mpr hk]

theorem stageWidth_future (i : ℕ) {k : ℤ} (hk : (i : ℤ) ≤ k) : stageWidth i k = 1 := by
  simp [stageWidth, not_lt.mpr hk]

theorem stageWidth_stable (i : ℕ) {k : ℤ} (hk : k < (i : ℤ)) :
    stageWidth i k = finalWidth k := by
  by_cases h : 0 ≤ k <;> simp [stageWidth, finalWidth, h, hk]

theorem stageWidth_final_le (i : ℕ) (k : ℤ) : finalWidth k ≤ stageWidth i k := by
  unfold stageWidth
  split
  · rfl
  · exact finalWidth_le _

theorem stageWidth_step_other (i : ℕ) {k : ℤ} (hk : k ≠ (i : ℤ)) :
    stageWidth (i+1) k = stageWidth i k := by
  by_cases h : k < (i : ℤ)
  · rw [stageWidth_stable i h, stageWidth_stable (i+1) (by omega)]
  · rw [stageWidth_future i (le_of_not_gt h), stageWidth_future (i+1) (by omega)]

theorem stageWidth_step_le (i : ℕ) (k : ℤ) : stageWidth (i+1) k ≤ stageWidth i k := by
  by_cases h : k = (i : ℤ)
  · rw [h, stageWidth_future i le_rfl]
    exact stageWidth_le _ _
  · exact le_of_eq (stageWidth_step_other i h)

theorem stageWidth_step_antile (i : ℕ) (k : ℤ) :
    stageWidth i k ≤ (finalWidth (i : ℤ))⁻¹ * stageWidth (i+1) k := by
  by_cases h : k = (i : ℤ)
  · rw [h, stageWidth_future i le_rfl, stageWidth_stable (i+1) (by omega),
      inv_mul_cancel₀ (finalWidth_pos (i : ℤ)).ne']
  · rw [stageWidth_step_other i h]
    exact le_mul_of_one_le_left (stageWidth_pos i k).le
      ((one_le_inv₀ (finalWidth_pos (i : ℤ))).mpr (finalWidth_le _))

abbrev P (i : ℕ) := Chain (RawSphere (i+1)) (lPole (i+1)) (rPole (i+1))

noncomputable def locOrig (i : ℕ) (k : ℤ) : MetricSpace (RawSphere (i+1)) :=
  (sphereData (stageWidth i k) (stageWidth_pos i k) (stageWidth_le i k) (i+1)).met

noncomputable def locFinal (i : ℕ) (k : ℤ) : MetricSpace (RawSphere (i+1)) :=
  (sphereData (finalWidth k) (finalWidth_pos k) (finalWidth_le k) (i+1)).met

noncomputable def origMetric (i : ℕ) : MetricSpace (P i) :=
  Chain.metric (locOrig i) (lPole_ne_rPole (i+1))

noncomputable def finalMetric (i : ℕ) : MetricSpace (P i) :=
  Chain.metric (locFinal i) (lPole_ne_rPole (i+1))

def step (i : ℕ) : P i → P (i+1) :=
  Chain.liftMap (level (i+1)) (level_injective _) rfl rfl

theorem step_injective (i : ℕ) : Function.Injective (step i) :=
  Chain.liftMap_injective (lPole_ne_rPole _) _ (level_injective _) rfl rfl

theorem step_proj (i : ℕ) (k : ℤ) (x : P i) : (step i x).proj k = level (i+1) (x.proj k) :=
  Chain.proj_liftMap _ (level_injective _) rfl rfl _ _

theorem step_inc (i : ℕ) (k : ℤ) (x : RawSphere (i+1)) :
    step i (Chain.inc k x) = Chain.inc k (level (i+1) x) :=
  Chain.liftMap_inc _ (level_injective _) rfl rfl _ _

theorem step_index (i : ℕ) (x : P i) : (step i x).index = x.index :=
  Chain.index_liftMap _ (level_injective _) rfl rfl _

theorem locOrig_diam (i : ℕ) (k : ℤ) (x y : RawSphere (i+1)) :
    @dist _ (locOrig i k).toDist x y ≤ 2 := by
  exact ((sphereData (stageWidth i k) (stageWidth_pos i k) (stageWidth_le i k) (i+1)).diam x y).trans_eq (by simp [radius])

theorem locOrig_geod (i : ℕ) (k : ℤ) (x y : RawSphere (i+1)) :
    ∃ γ, @Segment _ (locOrig i k) x y γ :=
  sphereData_seg_pos _ _ _ _ _ _

theorem locFinal_geod (i : ℕ) (k : ℤ) (x y : RawSphere (i+1)) :
    ∃ γ, @Segment _ (locFinal i k) x y γ :=
  sphereData_seg_pos _ _ _ _ _ _

theorem step_locFinal_dist (i : ℕ) (k : ℤ) (a b : RawSphere (i+1)) :
    @dist _ (locFinal (i+1) k).toDist (level (i+1) a) (level (i+1) b) =
      @dist _ (locFinal i k).toDist a b :=
  sphereData_level_dist _ _ _ _ _ _

theorem step_locOrig_dist_cmp (i : ℕ) (k : ℤ) (a b : RawSphere (i+1)) :
    @dist _ (locOrig (i+1) k).toDist (level (i+1) a) (level (i+1) b) ≤
      @dist _ (locOrig i k).toDist a b := by
  unfold locOrig
  rw [sphereData_level_dist]
  exact sphereData_mono _ _ _ _ (stageWidth_step_le i k) _ _ _

theorem step_locOrig_dist_back (i : ℕ) (k : ℤ) (a b : RawSphere (i+1)) :
    @dist _ (locOrig i k).toDist a b ≤
      (finalWidth (i : ℤ))⁻¹ *
        @dist _ (locOrig (i+1) k).toDist (level (i+1) a) (level (i+1) b) := by
  unfold locOrig
  rw [sphereData_level_dist]
  exact sphereData_le_scaled _ _ _ _ ((one_le_inv₀ (finalWidth_pos _)).mpr (finalWidth_le _))
    (stageWidth_step_antile i k) _ _ _

theorem step_locOrig_dist_other (i : ℕ) {k : ℤ} (hk : k ≠ (i : ℤ)) (a b : RawSphere (i+1)) :
    @dist _ (locOrig (i+1) k).toDist (level (i+1) a) (level (i+1) b) =
      @dist _ (locOrig i k).toDist a b := by
  unfold locOrig
  rw [sphereData_level_dist]
  apply le_antisymm
  · exact sphereData_mono _ _ _ _ (stageWidth_step_le i k) _ _ _
  · exact sphereData_mono _ _ _ _ (le_of_eq (stageWidth_step_other i hk).symm) _ _ _

theorem step_embedding (i : ℕ) :
    letI := origMetric i
    letI := origMetric (i+1)
    IsEmbedding (step i) := by
  apply Chain.liftMap_isEmbedding (locOrig i) (locOrig (i+1)) (lPole_ne_rPole _) (lPole_ne_rPole _)
    ⟨(finalWidth (i : ℤ))⁻¹, (inv_pos.mpr (finalWidth_pos _)).le⟩
    _ (level_injective _) rfl rfl
  · exact step_locOrig_dist_cmp i
  · exact step_locOrig_dist_back i

theorem step_isometry_final (i : ℕ) :
    letI := finalMetric i
    letI := finalMetric (i+1)
    Isometry (step i) :=
  Chain.liftMap_isometry (locFinal i) (locFinal (i+1)) (lPole_ne_rPole _) (lPole_ne_rPole _)
    _ (level_injective _) rfl rfl (step_locFinal_dist i)

theorem orig_distance_step_le (i : ℕ) (x y : P i) :
    Chain.distance (locOrig (i+1)) (step i x) (step i y) ≤ Chain.distance (locOrig i) x y := by
  have H := Chain.distance_mapped_le (locOrig i) (locOrig (i+1)) 1
    (level (i+1)) (level_injective _) rfl rfl
    (fun j a b => by simpa using step_locOrig_dist_cmp i j a b) x y
  rw [one_mul] at H
  exact H

theorem dist_change_eq (i : ℕ) (x y : P i) :
    Chain.distance (locOrig i) x y =
      Chain.distance (locOrig (i+1)) (step i x) (step i y) +
        (Chain.componentDist (locOrig i) (i : ℤ) x y -
          Chain.componentDist (locOrig (i+1)) (i : ℤ) (step i x) (step i y)) := by
  let g (j : ℤ) := if j = (i : ℤ) then
    Chain.componentDist (locOrig i) (i : ℤ) x y -
      Chain.componentDist (locOrig (i+1)) (i : ℤ) (step i x) (step i y) else 0
  have hg : Summable g := summable_of_ne_finset_zero (s := {(i : ℤ)}) (fun j hj => by
    apply if_neg
    simpa using hj)
  have hfun : (fun j => Chain.componentDist (locOrig i) j x y) =
      fun j => Chain.componentDist (locOrig (i+1)) j (step i x) (step i y) + g j := by
    funext j
    by_cases hj : j=(i : ℤ)
    · subst j
      simp [g]
    · unfold Chain.componentDist
      rw [step_proj, step_proj, step_locOrig_dist_other i hj]
      simp [g, hj]
  have gsum : (∑' j : ℤ, g j) = g (i : ℤ) := tsum_eq_single (i : ℤ) (fun j hj => if_neg hj)
  unfold Chain.distance
  rw [hfun, (Chain.summable_componentDist _ _ _).tsum_add hg, gsum]
  simp [g]

theorem dist_change_le_two (i : ℕ) (x y : P i) :
    Chain.distance (locOrig i) x y - 2 ≤ Chain.distance (locOrig (i+1)) (step i x) (step i y) := by
  have h := dist_change_eq i x y
  have h1 : Chain.componentDist (locOrig i) (i : ℤ) x y ≤ 2 := locOrig_diam _ _ _ _
  have h2 : 0 ≤ Chain.componentDist (locOrig (i+1)) (i : ℤ) (step i x) (step i y) :=
    @dist_nonneg _ (locOrig (i+1) i).toPseudoMetricSpace _ _
  linarith

theorem step_image_dense_two (i : ℕ) (y : P (i+1)) :
    ∃ x : P i, Chain.distance (locOrig (i+1)) (step i x) y ≤ 2 := by
  obtain ⟨j, b, rfl⟩ := Chain.inc_surj_range y
  let a : RawSphere (i+1) := Susp.base (lPole (i+1)) b
  refine ⟨Chain.inc j a, ?_⟩
  rw [step_inc, Chain.inc_distance _ (lPole_ne_rPole _)]
  exact locOrig_diam _ _ _ _

theorem chain_orig_geod (i : ℕ) (x y : P i) :
    ∃ γ, @Segment _ (origMetric i) x y γ :=
  Chain.segment_exists (locOrig i) (lPole_ne_rPole _) (locOrig_geod i) x y

theorem chain_orig_proper (i : ℕ) : @ProperSpace (P i) (origMetric i).toPseudoMetricSpace := by
  apply Chain.chain_proper (locOrig i) (lPole_ne_rPole _) (D := 2)
    (fun j => (sphereData (stageWidth i j) _ _ (i+1)).compact) (by norm_num) (locOrig_diam i) i
  · intro j hj
    have h := (sphereData (stageWidth i j) (stageWidth_pos i j) (stageWidth_le i j) (i+1)).endpointDist
    exact le_of_eq (h.trans (stageWidth_neg i hj)).symm
  · intro j hj
    have h := (sphereData (stageWidth i j) (stageWidth_pos i j) (stageWidth_le i j) (i+1)).endpointDist
    exact le_of_eq (h.trans (stageWidth_future i hj)).symm

theorem chain_orig_unbounded (i : ℕ) :
    letI := origMetric i
    ¬ Bornology.IsBounded (Set.univ : Set (P i)) := by
  apply Chain.chain_not_bounded (locOrig i) (lPole_ne_rPole _)
  intro j hj
  have h := (sphereData (stageWidth i j) (stageWidth_pos i j) (stageWidth_le i j) (i+1)).endpointDist
  exact le_of_eq ((show @dist _ (locOrig i j).toDist (lPole (i+1)) (rPole (i+1)) = stageWidth i j from h).trans
    (stageWidth_neg i hj)).symm

end MO275492.Tower

end

-- MO275492GlobularCW
section

namespace MO275492.Globe

open Set Topology Metric

variable {n r : ℕ}

def axis (h : r ≤ n) : Fin (n+1) := ⟨r, by omega⟩

def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]
@[simp] theorem sgn_mul (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]
@[simp] theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> norm_num [sgn]

def low (h : r ≤ n) (i : Fin r) : Fin (n+1) := ⟨i, by omega⟩

def trunc (h : r ≤ n) (x : Fin (n+1) → ℝ) : Fin r → ℝ := fun i => x (low h i)

noncomputable def poleVec (_h : r ≤ n) (b : Bool) (u : Fin r → ℝ) (i : Fin (n+1)) : ℝ :=
  if e : i.val < r then u ⟨i.val, e⟩ else if i.val = r then sgn b * (1 - ‖u‖) else 0

@[simp] theorem poleVec_low (h : r ≤ n) (b : Bool) (u : Fin r → ℝ) (i : Fin r) :
    poleVec h b u (low h i) = u i := by simp [poleVec, low]

@[simp] theorem poleVec_axis (h : r ≤ n) (b : Bool) (u : Fin r → ℝ) :
    poleVec h b u (axis h) = sgn b * (1 - ‖u‖) := by simp [poleVec, axis]

theorem poleVec_high (h : r ≤ n) (b : Bool) (u : Fin r → ℝ)
    {i : Fin (n+1)} (hi : r < i.val) : poleVec h b u i = 0 := by
  simp [poleVec, not_lt.mpr hi.le, ne_of_gt hi]

theorem poleVec_ne_zero (h : r ≤ n) (b : Bool) (u : Fin r → ℝ) : poleVec h b u ≠ 0 := by
  intro he
  have hu : u = 0 := by
    funext i
    simpa using congrFun he (low h i)
  have absurd := congrFun he (axis h)
  cases b <;> norm_num [hu, sgn] at absurd

theorem continuous_poleVec (h : r ≤ n) (b : Bool) : Continuous (poleVec h b) := by
  apply continuous_pi
  intro i
  by_cases e : i.val < r
  · simp only [poleVec, dif_pos e]
    exact continuous_apply _
  by_cases e' : i.val = r
  · simp only [poleVec, dif_neg e, if_pos e']
    fun_prop
  · simp only [poleVec, dif_neg e, if_neg e']
    exact continuous_const

noncomputable def charMap (h : r ≤ n) (b : Bool) (u : Fin r → ℝ) : Globe n :=
  unit (poleVec h b u) (poleVec_ne_zero h b u)

theorem continuous_charMap (h : r ≤ n) (b : Bool) : Continuous (charMap h b) :=
  continuous_unit (continuous_poleVec h b) (poleVec_ne_zero h b)

theorem charMap_low (h : r ≤ n) (b : Bool) (u : Fin r → ℝ) :
    trunc h (charMap h b u).val = (mass (poleVec h b u))⁻¹ • u := by
  funext i
  simp [trunc, charMap, unit]

theorem charMap_axis (h : r ≤ n) (b : Bool) (u : Fin r → ℝ) :
    (charMap h b u).val (axis h) = (mass (poleVec h b u))⁻¹ * (sgn b * (1 - ‖u‖)) := by
  simp [charMap, unit]

theorem charMap_high (h : r ≤ n) (b : Bool) (u : Fin r → ℝ) {i : Fin (n+1)}
    (hi : r < i.val) : (charMap h b u).val i = 0 := by
  simp [charMap, unit, poleVec_high h b u hi]

noncomputable def scale (h : r ≤ n) (x : Globe n) : ℝ := ‖trunc h x.val‖ + |x.val (axis h)|

noncomputable def recover (h : r ≤ n) (x : Globe n) : Fin r → ℝ :=
  (scale h x)⁻¹ • trunc h x.val

theorem charMap_scale (h : r ≤ n) (b : Bool) {u : Fin r → ℝ} (hu : ‖u‖ ≤ 1) :
    scale h (charMap h b u) = (mass (poleVec h b u))⁻¹ := by
  have hm := inv_pos.mpr (mass_pos (poleVec_ne_zero h b u))
  rw [scale, charMap_axis, charMap_low, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_sgn, abs_of_pos hm, abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

theorem charMap_inj (h : r ≤ n) (b : Bool) :
    InjOn (charMap h b) (closedBall 0 1) := by
  suffices LeftInvOn (recover h) (charMap h b) (closedBall 0 1) from this.injOn
  intro u hu
  rw [mem_closedBall_zero_iff] at hu
  rw [recover, charMap_scale h b hu, charMap_low, inv_smul_smul₀ (inv_pos.mpr
    (mass_pos (poleVec_ne_zero h b u))).ne']

def support (r : ℕ) (x : Globe n) : Prop := ∀ i : Fin (n+1), r < i.val → x.val i = 0

theorem scale_pos (h : r ≤ n) {x : Globe n} (hx : support r x) : 0 < scale h x := by
  by_contra! hneg
  unfold scale at hneg
  have hu : trunc h x.val = 0 := norm_eq_zero.mp
    (le_antisymm (by linarith [abs_nonneg (x.val (axis h))]) (norm_nonneg _))
  have ht : x.val (axis h) = 0 := abs_eq_zero.mp
    (le_antisymm (by linarith [norm_nonneg (trunc h x.val)]) (abs_nonneg _))
  apply val_ne_zero x
  funext i
  rcases lt_trichotomy i.val r with e|e|e
  · exact congrFun hu ⟨i, e⟩
  · rw [show i = axis h from Fin.ext e]; exact ht
  · exact hx i e

theorem recover_norm (h : r ≤ n) {x : Globe n} (hx : support r x) :
    ‖recover h x‖ = (scale h x)⁻¹ * ‖trunc h x.val‖ := by
  rw [recover, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (scale_pos h hx))]

theorem charMap_recover (h : r ≤ n) (b : Bool) {x : Globe n} (hx : support r x)
    (hb : 0 ≤ sgn b * x.val (axis h)) : charMap h b (recover h x) = x := by
  have hδ := inv_pos.mpr (scale_pos h hx)
  apply unit_unique x _ hδ
  funext i
  rcases lt_trichotomy i.val r with e|e|e
  · rw [show i = low h ⟨i, e⟩ from rfl, poleVec_low]
    rfl
  · rw [show i = axis h from Fin.ext e, poleVec_axis, recover_norm h hx, Pi.smul_apply, smul_eq_mul]
    have ht : |x.val (axis h)| = sgn b * x.val (axis h) := by
      simpa only [abs_mul, abs_sgn, one_mul] using abs_of_nonneg hb
    have h1 : 1 = (scale h x)⁻¹ * (‖trunc h x.val‖ + sgn b * x.val (axis h)) := by
      rw [← ht]
      exact (inv_mul_cancel₀ (scale_pos h hx).ne').symm
    conv_lhs => rhs; lhs; rw [h1]
    calc
      _ = (scale h x)⁻¹ * (sgn b * sgn b) * x.val (axis h) := by ring
      _ = _ := by rw [sgn_mul, mul_one]
  · rw [poleVec_high h b _ e, Pi.smul_apply, hx i e, smul_zero]


def face (h : r ≤ n) (b : Bool) : Set (Globe n) :=
  {x | support r x ∧ 0 ≤ sgn b * x.val (axis h)}

def interiorFace (h : r ≤ n) (b : Bool) : Set (Globe n) :=
  {x | support r x ∧ 0 < sgn b * x.val (axis h)}

def rim (h : r ≤ n) : Set (Globe n) :=
  {x | support r x ∧ x.val (axis h) = 0}

theorem recover_le (h : r ≤ n) {x : Globe n} (hx : support r x) : ‖recover h x‖ ≤ 1 := by
  rw [recover_norm h hx, inv_mul_le_iff₀ (scale_pos h hx), mul_one, scale]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem charMap_sign (h : r ≤ n) (b : Bool) (u : Fin r → ℝ) :
    sgn b * (charMap h b u).val (axis h) = (mass (poleVec h b u))⁻¹ * (1 - ‖u‖) := by
  rw [charMap_axis]
  calc
    _ = (mass (poleVec h b u))⁻¹ * (sgn b * sgn b) * (1 - ‖u‖) := by ring
    _ = _ := by rw [sgn_mul, mul_one]

theorem image_closed (h : r ≤ n) (b : Bool) :
    charMap h b '' closedBall 0 1 = face h b := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i hi => charMap_high h b u hi, ?_⟩
    rw [charMap_sign]
    exact mul_nonneg (inv_pos.mpr (mass_pos (poleVec_ne_zero h b u))).le
      (sub_nonneg.mpr (mem_closedBall_zero_iff.mp hu))
  · rintro ⟨hx, hb⟩
    exact ⟨recover h x, mem_closedBall_zero_iff.mpr (recover_le h hx),
      charMap_recover h b hx hb⟩

theorem image_open (h : r ≤ n) (b : Bool) :
    charMap h b '' ball 0 1 = interiorFace h b := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i hi => charMap_high h b u hi, ?_⟩
    rw [charMap_sign]
    exact mul_pos (inv_pos.mpr (mass_pos (poleVec_ne_zero h b u)))
      (sub_pos.mpr (mem_ball_zero_iff.mp hu))
  · rintro ⟨hx, hb⟩
    refine ⟨recover h x, ?_, charMap_recover h b hx hb.le⟩
    rw [mem_ball_zero_iff, recover_norm h hx, inv_mul_lt_iff₀ (scale_pos h hx), mul_one, scale]
    exact lt_add_of_pos_right _ (abs_pos.mpr (right_ne_zero_of_mul hb.ne'))

theorem image_boundary (h : r ≤ n) (b : Bool) :
    charMap h b '' sphere 0 1 = rim h := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i hi => charMap_high h b u hi, ?_⟩
    simp [charMap_axis, mem_sphere_zero_iff_norm.mp hu]
  · rintro ⟨hx, hb⟩
    refine ⟨recover h x, ?_, charMap_recover h b hx (by simp [hb])⟩
    rw [mem_sphere_zero_iff_norm, recover_norm h hx]
    have ht : scale h x = ‖trunc h x.val‖ := by simp [scale, hb]
    exact (congrArg (fun t => (scale h x)⁻¹ * t) ht.symm).trans
      (inv_mul_cancel₀ (scale_pos h hx).ne')

theorem interiorFace_subset (h : r ≤ n) (b : Bool) : interiorFace h b ⊆ face h b :=
  fun _ hx => ⟨hx.1, hx.2.le⟩

theorem mem_interiorFace_axis {h : r ≤ n} {b : Bool} {x : Globe n}
    (hx : x ∈ interiorFace h b) : x.val (axis h) ≠ 0 := right_ne_zero_of_mul hx.2.ne'

theorem unique_interior {s : ℕ} {h : r ≤ n} {g : s ≤ n} {b c : Bool} {x : Globe n}
    (hx : x ∈ interiorFace h b) (hy : x ∈ interiorFace g c) : r = s ∧ b = c := by
  rcases lt_trichotomy r s with e|e|e
  · exact (mem_interiorFace_axis hy (hx.1 (axis g) e)).elim
  · subst s
    refine ⟨rfl, ?_⟩
    have hx' := hx.2
    have hy' := hy.2
    cases b <;> cases c <;> first | rfl | norm_num [sgn] at hx' hy'; linarith
  · exact (mem_interiorFace_axis hx (hy.1 (axis h) e)).elim

theorem interiorFace_not_opposite {h : r ≤ n} {b : Bool} {x : Globe n}
    (hx : x ∈ interiorFace h b) : x ∉ face h (!b) := by
  intro he
  have h' := he.2
  rw [sgn_not, neg_mul] at h'
  linarith [hx.2]

theorem interiorFace_nonempty (h : r ≤ n) (b : Bool) : (interiorFace h b).Nonempty := by
  rw [← image_open]
  exact ⟨_, Set.mem_image_of_mem (charMap h b) (mem_ball_self one_pos)⟩

theorem faces_cover (h : r ≤ n) {x : Globe n} (hx : support r x) :
    ∃ b, x ∈ face h b := by
  rcases le_total (x.val (axis h)) 0 with he|he
  · exact ⟨false, hx, by simpa [sgn] using he⟩
  · exact ⟨true, hx, by simpa [sgn] using he⟩

theorem cover_top (x : Globe n) : ∃ b, x ∈ face (le_refl n) b :=
  faces_cover (le_refl n) (fun i hi => by omega)

theorem rim_lower {h : r+1 ≤ n} {x : Globe n} (hx : x ∈ rim h) :
    ∃ b, x ∈ face (Nat.le_of_succ_le h) b := by
  apply faces_cover
  intro i hi
  rcases eq_or_lt_of_le (show r+1 ≤ i.val by omega) with e|e
  · rw [show i = axis h from Fin.ext e.symm]
    exact hx.2
  · exact hx.1 i e

theorem rim_zero {h : 0 ≤ n} : rim h = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  apply val_ne_zero x
  funext i
  rcases eq_or_lt_of_le (Nat.zero_le i.val) with e|e
  · rw [show i = axis h from Fin.ext e.symm]
    exact hx.2
  · exact hx.1 i e

def endPt (n : ℕ) (b : Bool) : Globe n := if b then right n else left n

theorem endPt_mem (n : ℕ) (b : Bool) : endPt n b ∈ interiorFace (Nat.zero_le n) b := by
  constructor
  · intro i hi
    have ne : i ≠ 0 := by intro h; subst i; simp at hi
    cases b <;> simp [endPt, left, right, ne]
  · have e : axis (Nat.zero_le n) = 0 := rfl
    cases b <;> norm_num [e, sgn, left, right, endPt]

theorem face_zero (n : ℕ) (b : Bool) : face (Nat.zero_le n) b = {endPt n b} := by
  have hx := interiorFace_subset _ b (endPt_mem n b)
  rw [← image_closed] at hx ⊢
  obtain ⟨u, hu, he⟩ := hx
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨⟨u, hu, he⟩, ?_⟩
  rintro x ⟨v, _, rfl⟩
  exact (congrArg _ (Subsingleton.elim v u)).trans he

theorem interiorFace_zero (n : ℕ) (b : Bool) :
    interiorFace (Nat.zero_le n) b = {endPt n b} :=
  Set.Subset.antisymm ((interiorFace_subset _ b).trans (face_zero n b).subset)
    (Set.singleton_subset_iff.mpr (endPt_mem n b))

theorem face_excludes_far {h : r ≤ n} {x : Globe n} {b : Bool} {i : Fin (n+1)}
    (hx : x ∈ face h b) (hi : r < i.val) : x.val i = 0 := hx.1 i hi

theorem eqtr_interior (h : r ≤ n) (b : Bool) :
    eqtr '' interiorFace h b = interiorFace (Nat.le_succ_of_le h) b := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      induction i using Fin.lastCases with
      | last => exact eqtr_last _
      | cast i => rw [eqtr_castSucc]; exact hy.1 i hi
    · rw [show axis (Nat.le_succ_of_le h) = (axis h).castSucc from rfl, eqtr_castSucc]
      exact hy.2
  · intro hx
    obtain ⟨y, rfl⟩ := (mem_range_eqtr x).mpr (hx.1 (Fin.last (n+1)) (by simp; omega))
    refine ⟨y, ⟨?_, ?_⟩, rfl⟩
    · intro i hi
      rw [← eqtr_castSucc]
      exact hx.1 i.castSucc hi
    · rw [← eqtr_castSucc y (axis h)]
      exact hx.2

theorem continuousOn_symm_of_closed_inj {X : Type*} [TopologicalSpace X] [T2Space X]
    (p : PartialEquiv (Fin r → ℝ) X) (hs : p.source = ball 0 1)
    (hc : ContinuousOn p (closedBall 0 1)) (hi : InjOn p (closedBall 0 1)) :
    ContinuousOn p.symm p.target := by
  let s := closedBall (0 : Fin r → ℝ) 1
  let f := s.domRestrict p
  have : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hf : Continuous f := hc.domRestrict
  have he := hf.isClosedEmbedding (by
    intro x y e
    exact Subtype.ext (hi x.property y.property e))
  have ht : p.target = f '' {x : s | x.val ∈ p.source} := by
    rw [← p.image_source_eq_target]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, ball_subset_closedBall (hs ▸ hx)⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, rfl⟩
  rw [ht, he.isEmbedding.isInducing.continuousOn_image_iff]
  exact continuous_subtype_val.continuousOn.congr (fun x hx => p.left_inv hx)

universe u v

structure Family (n : ℕ) (X : Type u) [TopologicalSpace X] where
  put : ℤ → Globe n → X
  emb : ∀ i, IsEmbedding (put i)
  cover : ∀ x, ∃ i y, put i y = x
  glue : ∀ i, put i (right n) = put (i+1) (left n)
  sep : ∀ {i j x y}, i < j → put i x = put j y → j = i + 1 ∧ x = right n ∧ y = left n
  weak : ∀ S : Set X, (∀ i, IsClosed (put i ⁻¹' S)) → IsClosed S

namespace Family

variable {X : Type u} [TopologicalSpace X] (F : Family n X)

def lift : Family n (ULift.{v} X) where
  put i y := ULift.up (F.put i y)
  emb i := Homeomorph.ulift.symm.isEmbedding.comp (F.emb i)
  cover x := by
    obtain ⟨i, y, e⟩ := F.cover x.down
    exact ⟨i, y, congrArg ULift.up e⟩
  glue i := congrArg ULift.up (F.glue i)
  sep h he := F.sep h (congrArg ULift.down he)
  weak S hS := by
    have h : IsClosed (ULift.up ⁻¹' S) := F.weak _ hS
    exact h.preimage (Homeomorph.ulift (X := X)).continuous

abbrev Idx (n r : ℕ) := ℤ × {b : Bool // r ≤ n ∧ (r = 0 → b = false)}

def base (n : ℕ) (i : ℤ) : Idx n 0 := ⟨i, false, Nat.zero_le _, fun _ => rfl⟩

def top (i : ℤ) (b : Bool) (h : r+1 ≤ n) : Idx n (r+1) :=
  ⟨i, b, h, by simp⟩

noncomputable def cellMap (r : ℕ) (j : Idx n r) : PartialEquiv (Fin r → ℝ) X :=
  Set.InjOn.toPartialEquiv (F.put j.1 ∘ charMap j.2.property.1 j.2.val) (ball 0 1)
    (fun _ hx _ hy e => charMap_inj j.2.property.1 j.2.val (ball_subset_closedBall hx)
      (ball_subset_closedBall hy) ((F.emb j.1).injective e))

theorem cellMap_cont (r : ℕ) (j : Idx n r) : Continuous (F.cellMap r j) :=
  (F.emb j.1).continuous.comp (continuous_charMap j.2.property.1 j.2.val)

theorem cellMap_inj (r : ℕ) (j : Idx n r) : InjOn (F.cellMap r j) (closedBall 0 1) :=
  fun _ hx _ hy e => charMap_inj j.2.property.1 j.2.val hx hy ((F.emb j.1).injective e)

theorem cellMap_open (r : ℕ) (j : Idx n r) :
    F.cellMap r j '' ball 0 1 = F.put j.1 '' interiorFace j.2.property.1 j.2.val := by
  rw [← image_open, Set.image_image]
  rfl

theorem cellMap_closed (r : ℕ) (j : Idx n r) :
    F.cellMap r j '' closedBall 0 1 = F.put j.1 '' face j.2.property.1 j.2.val := by
  rw [← image_closed, Set.image_image]
  rfl

theorem cellMap_rim (r : ℕ) (j : Idx n r) :
    F.cellMap r j '' sphere 0 1 = F.put j.1 '' rim j.2.property.1 := by
  rw [← image_boundary j.2.property.1 j.2.val, Set.image_image]
  rfl

theorem not_right (j : Idx n r) {x : Globe n}
    (hx : x ∈ interiorFace j.2.property.1 j.2.val) : x ≠ right n := by
  rintro rfl
  obtain ⟨he, hb⟩ := unique_interior hx (endPt_mem n true)
  exact Bool.false_ne_true ((j.2.property.2 he).symm.trans hb)

theorem pairwise :
    (univ : Set (Σ r, Idx n r)).PairwiseDisjoint (fun a => F.cellMap a.1 a.2 '' ball 0 1) := by
  rintro ⟨r, i⟩ _ ⟨s, j⟩ _ h
  apply Set.disjoint_left.mpr
  intro x hi hj
  change x ∈ F.cellMap r i '' ball 0 1 at hi
  change x ∈ F.cellMap s j '' ball 0 1 at hj
  rw [cellMap_open] at hi hj
  obtain ⟨u, hu, rfl⟩ := hi
  obtain ⟨v, hv, he⟩ := hj
  rcases lt_trichotomy i.1 j.1 with hij|hij|hij
  · exact not_right i hu (F.sep hij he.symm).2.1
  · rw [← hij] at he
    have huv := (F.emb i.1).injective he
    subst v
    obtain ⟨hr, hb⟩ := unique_interior hu hv
    subst s
    have : i = j := Prod.ext hij (Subtype.ext hb)
    exact h (by rw [this])
  · exact not_right j hv (F.sep hij he).2.1

def nearIdx (n m : ℕ) (i : ℤ) : Set (Idx n m) := {j | j.1 ∈ Set.Icc (i-1) (i+1)}

theorem nearIdx_finite (n m : ℕ) (i : ℤ) : (nearIdx n m i).Finite := by
  exact (Set.finite_Icc (i-1) (i+1)).prod (Set.finite_univ (α := {b : Bool // m ≤ n ∧ (m = 0 → b = false)}))
    |>.subset (fun _ hx => ⟨hx, Set.mem_univ _⟩)

theorem face_cover_index (h : r ≤ n) (i : ℤ) {x : Globe n} (hx : support r x) :
    ∃ j : Idx n r, j ∈ nearIdx n r i ∧ F.put i x ∈ F.cellMap r j '' closedBall 0 1 := by
  obtain ⟨b, hb⟩ := faces_cover h hx
  cases r with
  | zero =>
    rw [face_zero] at hb
    obtain rfl := Set.mem_singleton_iff.mp hb
    cases b with
    | false =>
      refine ⟨base n i, ?_, ?_⟩
      · change i-1 ≤ i ∧ i ≤ i+1
        omega
      · rw [cellMap_closed, face_zero]
        exact ⟨_, Set.mem_singleton _, rfl⟩
    | true =>
      refine ⟨base n (i+1), ?_, ?_⟩
      · change i-1 ≤ i+1 ∧ i+1 ≤ i+1
        omega
      · rw [cellMap_closed, face_zero]
        exact ⟨_, Set.mem_singleton _, (F.glue i).symm⟩
  | succ r =>
    refine ⟨top i b h, ?_, ?_⟩
    · change i-1 ≤ i ∧ i ≤ i+1
      omega
    · rw [cellMap_closed]
      exact ⟨x, hb, rfl⟩

theorem lower_union (r : ℕ) (j : Idx n r) :
    ∃ I : ∀ m, Finset (Idx n m), MapsTo (F.cellMap r j) (sphere 0 1)
      (⋃ (m < r) (a ∈ I m), F.cellMap m a '' closedBall 0 1) := by
  classical
  refine ⟨fun m => (nearIdx_finite n m j.1).toFinset, ?_⟩
  rw [mapsTo_iff_image_subset, cellMap_rim]
  rintro x ⟨y, hy, rfl⟩
  cases r with
  | zero => rw [rim_zero] at hy; exact hy.elim
  | succ r =>
    obtain ⟨b, hb⟩ := rim_lower hy
    obtain ⟨a, ha, ha'⟩ := F.face_cover_index (Nat.le_of_succ_le j.2.property.1) j.1 hb.1
    exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨by omega, Set.mem_iUnion.mpr
      ⟨a, Set.mem_iUnion.mpr ⟨by simpa using ha, ha'⟩⟩⟩⟩

theorem cover_cell (x : X) : ∃ j : Idx n n, x ∈ F.cellMap n j '' closedBall 0 1 := by
  obtain ⟨i, y, rfl⟩ := F.cover x
  obtain ⟨j, _, hj⟩ := F.face_cover_index (le_refl n) i (x := y) (fun k hk => by omega)
  exact ⟨j, hj⟩

theorem closed_of_closedcell (A : Set X)
    (hA : ∀ r j, IsClosed (A ∩ F.cellMap r j '' closedBall 0 1)) : IsClosed A := by
  apply F.weak
  intro i
  let B := ⋃ j ∈ nearIdx n n i, A ∩ F.cellMap n j '' closedBall 0 1
  have hB : IsClosed B := (nearIdx_finite n n i).isClosed_biUnion (fun j _ => hA n j)
  have e : F.put i ⁻¹' A = F.put i ⁻¹' B := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj, hj'⟩ := F.face_cover_index (le_refl n) i (x := y) (fun k hk => by omega)
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hy, hj'⟩⟩
    · intro hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
      obtain ⟨_, ha, _⟩ := Set.mem_iUnion.mp hj
      exact ha
  rw [e]
  exact hB.preimage (F.emb i).continuous

variable [T2Space X]

noncomputable def cw : CWComplex (univ : Set X) where
  cell r := ULift.{u} (Idx n r)
  map r a := F.cellMap r a.down
  source_eq := fun _ _ => rfl
  continuousOn := fun r j => (F.cellMap_cont r j.down).continuousOn
  continuousOn_symm := fun r j => continuousOn_symm_of_closed_inj _ rfl
    (F.cellMap_cont r j.down).continuousOn (F.cellMap_inj r j.down)
  pairwiseDisjoint' := by
    rintro ⟨r, ⟨i⟩⟩ _ ⟨s, ⟨j⟩⟩ _ h
    apply F.pairwise (Set.mem_univ ⟨r, i⟩) (Set.mem_univ ⟨s, j⟩)
    intro e
    exact h (congrArg (fun a : Σ k, Idx n k =>
      (⟨a.1, ULift.up a.2⟩ : Σ k, ULift.{u} (Idx n k))) e)
  mapsTo' := by
    classical
    intro r a
    obtain ⟨I, hI⟩ := F.lower_union r a.down
    refine ⟨fun m => (I m).image ULift.up, ?_⟩
    intro x hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hI hx)
    obtain ⟨hmr, hm⟩ := Set.mem_iUnion.mp hm
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
    obtain ⟨hji, hy⟩ := Set.mem_iUnion.mp hj
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hmr, Set.mem_iUnion.mpr
      ⟨ULift.up j, Set.mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ hji, hy⟩⟩⟩⟩
  closed' := fun A _ hA => F.closed_of_closedcell A (fun r a => hA r (ULift.up a))
  union' := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨j, hj⟩ := F.cover_cell x
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨ULift.up j, hj⟩⟩

open Topology.RelCWComplex

theorem regular :
    letI := F.cw
    ∀ r (a : cell (univ : Set X) r), InjOn (RelCWComplex.map r a) (closedBall 0 1) :=
  fun r a => F.cellMap_inj r a.down

theorem finite :
    letI := F.cw
    ∀ r (a : cell (univ : Set X) r),
      {b : cell (univ : Set X) (r+1) | openCell r a ⊆ cellFrontier (r+1) b}.Finite := by
  letI := F.cw
  intro r
  change ∀ a : ULift.{u} (Idx n r),
    {b : ULift.{u} (Idx n (r+1)) | F.cellMap r a.down '' ball 0 1 ⊆
      F.cellMap (r+1) b.down '' sphere 0 1}.Finite
  rintro ⟨a⟩
  apply ((nearIdx_finite n (r+1) a.1).image ULift.up).subset
  rintro ⟨b⟩ hb
  refine ⟨b, ?_, rfl⟩
  change F.cellMap r a '' ball 0 1 ⊆ F.cellMap (r+1) b '' sphere 0 1 at hb
  rw [cellMap_open, cellMap_rim] at hb
  obtain ⟨x, hx⟩ := interiorFace_nonempty a.2.property.1 a.2.val
  obtain ⟨y, _, he⟩ := hb ⟨x, hx, rfl⟩
  change a.1-1 ≤ b.1 ∧ b.1 ≤ a.1+1
  rcases lt_trichotomy a.1 b.1 with e|e|e
  · have := (F.sep e he.symm).1
    omega
  · omega
  · have := (F.sep e he).1
    omega

theorem opposite_diff {r : ℕ} (i : ℤ) (b : Bool) (h : r+1 ≤ n) :
    F.cellMap (r+1) (top i (!b) h) '' closedBall 0 1 ≠
      F.cellMap (r+1) (top i b h) '' closedBall 0 1 := by
  rw [cellMap_closed, cellMap_closed]
  change F.put i '' face h (!b) ≠ F.put i '' face h b
  obtain ⟨x, hx⟩ := interiorFace_nonempty h b
  intro e
  have he : F.put i x ∈ F.put i '' face h (!b) := by
    rw [e]
    exact ⟨x, interiorFace_subset h b hx, rfl⟩
  obtain ⟨y, hy, he'⟩ := he
  have := (F.emb i).injective he'
  subst y
  exact interiorFace_not_opposite hx hy

theorem boundary :
    letI := F.cw
    ∀ r (a : cell (univ : Set X) r), ∀ x ∈ cellFrontier r a,
      ∃ s : ℕ, ∃ b : cell (univ : Set X) s,
        closedCell s b ≠ closedCell r a ∧ x ∈ cellFrontier s b := by
  letI := F.cw
  intro r
  change ∀ a : ULift.{u} (Idx n r), ∀ x ∈ F.cellMap r a.down '' sphere 0 1,
    ∃ s : ℕ, ∃ b : ULift.{u} (Idx n s), F.cellMap s b.down '' closedBall 0 1 ≠
      F.cellMap r a.down '' closedBall 0 1 ∧ x ∈ F.cellMap s b.down '' sphere 0 1
  rintro ⟨⟨i, b, h, he⟩⟩ x hx
  change x ∈ F.cellMap r ⟨i, b, h, he⟩ '' sphere 0 1 at hx
  rw [cellMap_rim] at hx
  cases r with
  | zero => simp [rim_zero] at hx
  | succ r =>
    refine ⟨r+1, ULift.up (top i (!b) h), F.opposite_diff i b h, ?_⟩
    change x ∈ F.cellMap (r+1) (top i (!b) h) '' sphere 0 1
    rw [cellMap_rim]
    exact hx

variable {Y : Type v} [TopologicalSpace Y] [T2Space Y] (G : Family (n+1) Y)
variable (f : X → Y)

def up (a : Idx n r) : Idx (n+1) r :=
  ⟨a.1, a.2.val, Nat.le_succ_of_le a.2.property.1, a.2.property.2⟩

theorem map_open (hf : ∀ i x, f (F.put i x) = G.put i (eqtr x)) (r : ℕ) (a : Idx n r) :
    f '' (F.cellMap r a '' ball 0 1) = G.cellMap r (up a) '' ball 0 1 := by
  rw [cellMap_open, cellMap_open]
  change f '' (F.put a.1 '' interiorFace a.2.property.1 a.2.val) =
    G.put a.1 '' interiorFace (Nat.le_succ_of_le a.2.property.1) a.2.val
  rw [← eqtr_interior a.2.property.1 a.2.val, image_image, image_image]
  simp only [hf]

theorem skeleton_data (hf : ∀ i x, f (F.put i x) = G.put i (eqtr x)) (he : IsEmbedding f) :
    letI := F.cw
    letI := G.cw
    IsEmbedding f ∧ range f = (skeleton (univ : Set Y) n : Set Y) ∧
    ∀ r ≤ n, ∀ V : Set Y,
      (∃ a : cell (univ : Set X) r, f '' openCell r a = V) ↔
      (∃ b : cell (univ : Set Y) r, openCell r b = V) := by
  letI := F.cw
  letI := G.cw
  have heq : ∀ r ≤ n, ∀ V : Set Y,
      (∃ a : cell (univ : Set X) r, f '' openCell r a = V) ↔
      (∃ b : cell (univ : Set Y) r, openCell r b = V) := by
    intro r hr V
    change (∃ a : ULift.{u} (Idx n r), f '' (F.cellMap r a.down '' ball 0 1) = V) ↔
      (∃ b : ULift.{v} (Idx (n+1) r), G.cellMap r b.down '' ball 0 1 = V)
    constructor
    · rintro ⟨⟨a⟩, rfl⟩
      exact ⟨ULift.up (up a), (F.map_open G f hf r a).symm⟩
    · rintro ⟨⟨⟨i, b, h, hb⟩⟩, rfl⟩
      exact ⟨ULift.up ⟨i, b, hr, hb⟩, F.map_open G f hf r ⟨i, b, hr, hb⟩⟩
  refine ⟨he, ?_, heq⟩
  ext y
  change y ∈ range f ↔ y ∈ (skeleton (univ : Set Y) n)
  rw [CWComplex.mem_skeleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x ∈ ⋃ r, ⋃ a : cell (univ : Set X) r, openCell r a := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      exact Set.mem_univ _
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hr
    have hrn : r ≤ n := (show ULift.{u} (Idx n r) from a).down.2.property.1
    obtain ⟨b, hb⟩ := (heq r hrn _).mp ⟨a, rfl⟩
    exact ⟨r, Nat.cast_le.mpr hrn, b, hb.symm ▸ Set.mem_image_of_mem _ ha⟩
  · rintro ⟨r, hr, b, hb⟩
    obtain ⟨a, ha⟩ := (heq r (Nat.cast_le.mp hr) _).mpr ⟨b, rfl⟩
    rw [← ha] at hb
    exact Set.image_subset_range _ _ hb

end Family
end MO275492.Globe

end

-- MO275492ChainFamily
section

namespace MO275492.Chain

open Set Topology

variable {n : ℕ} {A : Type} {l r : A}

noncomputable def family (m : ℤ → MetricSpace A) (hlr : l ≠ r)
    (e : ∀ i, @Homeomorph A (Globe n) (m i).toUniformSpace.toTopologicalSpace _)
    (hl : ∀ i, e i l = Globe.left n) (hr : ∀ i, e i r = Globe.right n) :
    letI := metric m hlr
    Globe.Family n (Chain A l r) := by
  letI := metric m hlr
  have hcomp : ∀ i, @CompactSpace A (m i).toUniformSpace.toTopologicalSpace := by
    intro i
    letI := m i
    letI : CompactSpace (Globe n) := (Globe.sphereEquiv n).symm.compactSpace
    exact (e i).symm.compactSpace
  have hA (i : ℤ) (a : A) : (letI := m i; (e i).symm (e i a)) = a := by
    letI := m i
    exact (e i).symm_apply_apply a
  have hG (i : ℤ) (x : Globe n) : e i (letI := m i; (e i).symm x) = x := by
    letI := m i
    exact (e i).apply_symm_apply x
  refine
    { put := fun i x => letI := m i; inc i ((e i).symm x)
      emb := ?_
      cover := ?_
      glue := ?_
      sep := ?_
      weak := ?_ }
  · intro i
    letI := m i
    exact (inc_isometry m hlr i).isEmbedding.comp (e i).symm.isEmbedding
  · intro x
    obtain ⟨i, a, ha⟩ := inc_surj_range x
    exact ⟨i, e i a, by rw [hA, ha]⟩
  · intro i
    rw [← hr i, ← hl (i+1), hA, hA]
    exact inc_glue hlr i
  · intro i j x y hij he
    obtain ⟨hij', hx, hy⟩ := inc_sep hlr hij he
    exact ⟨hij', by rw [← hr i, ← hx, hG],
      by rw [← hl j, ← hy, hG]⟩
  · intro S hS
    apply weak_closed m hlr hcomp
    intro i
    letI := m i
    have h := (hS i).preimage (e i).continuous
    simpa only [Set.preimage_preimage, Function.comp_def, hA] using h

theorem family_put (m : ℤ → MetricSpace A) (hlr : l ≠ r)
    (e : ∀ i, @Homeomorph A (Globe n) (m i).toUniformSpace.toTopologicalSpace _)
    (hl : ∀ i, e i l = Globe.left n) (hr : ∀ i, e i r = Globe.right n) (i : ℤ) (x : Globe n) :
    letI := metric m hlr
    letI := m i
    (family m hlr e hl hr).put i x = inc i ((e i).symm x) := rfl

end MO275492.Chain

end

-- MO275492OpenChart
section

namespace MO275492.Globe.Family

open Set Metric Topology Topology.RelCWComplex

universe u

theorem open_chart {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
    (F : Family n X) {x : X} {S : Set X} (hS : S ∈ 𝓝 x) :
    ∃ (D : Set (Fin n → ℝ)) (_ : IsOpen D) (φ : D → X), Continuous φ ∧
      Function.Injective φ ∧ ∃ z : D, φ z ∈ interior S := by
  letI := F.cw
  obtain ⟨j,hj⟩ := F.cover_cell x
  let a : cell (univ : Set X) n := ULift.up j
  have hcl : x ∈ closure (openCell n a) := by
    rw [closure_openCell_eq_closedCell]
    exact hj
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hcl (interior S) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hS)
  change y ∈ F.cellMap n j '' ball 0 1 at hy'
  obtain ⟨v,hv,rfl⟩ := hy'
  refine ⟨ball 0 1, isOpen_ball, fun z => F.cellMap n j z.val,
    (F.cellMap_cont n j).comp continuous_subtype_val, ?_, ⟨⟨v,hv⟩,hy⟩⟩
  intro z w e
  exact Subtype.ext (F.cellMap_inj n j (ball_subset_closedBall z.property)
    (ball_subset_closedBall w.property) e)

end MO275492.Globe.Family

end

-- MO275492RawSphereCover
section

namespace MO275492

open Set

noncomputable def param : (d : ℕ) → Bool → (Fin d → ℝ) → RawSphere d
  | 0, b, _ => b
  | d+1, b, u => Susp.q (param d b (fun i => u i.castSucc))
      (Set.projIcc (-1 : ℝ) 1 (by norm_num) (u (Fin.last d)))

theorem param_surj (d : ℕ) (x : RawSphere d) : ∃ b u, param d b u = x := by
  induction d with
  | zero => exact ⟨x, 0, rfl⟩
  | succ d ih =>
    have : Nonempty (RawSphere d) := ⟨lPole d⟩
    obtain ⟨⟨a,s⟩, hs⟩ := Susp.q_surjective (A := RawSphere d) x
    obtain ⟨b, u, hu⟩ := ih a
    refine ⟨b, Fin.snoc u s.val, ?_⟩
    rw [param, Fin.snoc_last, Set.projIcc_of_mem _ s.property]
    simp only [Fin.snoc_castSucc, hu]
    exact hs

theorem param_dist_le (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (d : ℕ) (b : Bool)
    (u v : Fin d → ℝ) :
    @dist _ (sphereData w hw hw1 d).met.toDist (param d b u) (param d b v) ≤ dist u v := by
  induction d with
  | zero =>
    letI := (sphereData w hw hw1 0).met
    have he : param 0 b u = param 0 b v := rfl
    rw [he, dist_self]
    exact dist_nonneg
  | succ d ih =>
    letI := (sphereData w hw hw1 d).met
    rw [sphereData, param, param]
    apply (Susp.rho_q_le (lPole d) (radius_pos hw d).le _ _ _ _).trans
    refine max_le ((ih _ _).trans ?_) ?_
    · exact (dist_pi_le_iff dist_nonneg).mpr (fun i => dist_le_pi_dist u v i.castSucc)
    · have hR : radius w d ≤ 1 := by unfold radius; split <;> linarith
      apply (mul_le_of_le_one_left (abs_nonneg _) hR).trans
      have hp := (LipschitzWith.projIcc (show (-1 : ℝ) ≤ 1 by norm_num)).dist_le_mul_of_le
        (dist_le_pi_dist u v (Fin.last d))
      simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] using hp

theorem param_lipschitz (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (d : ℕ) (b : Bool) :
    letI := (sphereData w hw hw1 d).met
    LipschitzWith 1 (param d b) := by
  letI := (sphereData w hw hw1 d).met
  exact LipschitzWith.mk_one (param_dist_le w hw hw1 d b)

theorem param_cover (d : ℕ) : (⋃ b, range (param d b)) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨b, u, hu⟩ := param_surj d x
  exact mem_iUnion.mpr ⟨b,u,hu⟩

end MO275492

end

-- MO275492Connectivity
section

namespace MO275492.Connectivity

open Set Metric Module NormedSpace ContinuousMap
open scoped unitInterval Topology

noncomputable section

abbrev Box (k : ℕ) := Fin k → I
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
abbrev RoundSphere (n : ℕ) := sphere (0 : Ambient n) 1

variable {k n : ℕ}

def incl (x : Box k) : Fin k → ℝ := fun i => x i

lemma incl_cont (k : ℕ) : Continuous (@incl k) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

/-- Smooth approximation relative to the entire fiber over a point, not just the boundary. -/
lemma approximate (f : C(Box k, RoundSphere n)) (a : RoundSphere n) :
    ∃ g : (Fin k → ℝ) → Ambient n, ContDiff ℝ 1 g ∧
      (∀ x, ‖g (incl x) - (f x : Ambient n)‖ < 1) ∧
      ∀ x, f x = a → g (incl x) = a := by
  let r : (Fin k → ℝ) → Box k := fun u i => projIcc 0 1 zero_le_one (u i)
  have hr : Continuous r := continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)
  have hr' (x : Box k) : r (incl x) = x := funext fun i => projIcc_val zero_le_one (x i)
  let F : (Fin k → ℝ) → Ambient n := fun u => (f (r u) : Ambient n) - (a : Ambient n)
  have hF : Continuous F := (f.continuous.comp hr).subtype_val.sub continuous_const
  obtain ⟨g, hg, hd, hs⟩ :=
    hF.exists_contDiff_approx 1 (ε := fun _ => 1) continuous_const (fun _ => zero_lt_one)
  refine ⟨fun u => g u + (a : Ambient n), hg.add contDiff_const, ?_, ?_⟩
  · intro x
    have e : g (incl x) + (a : Ambient n) - (f x : Ambient n) = g (incl x) - F (incl x) := by
      dsimp [F]; rw [hr']; abel
    rw [e, ← dist_eq_norm]
    exact hd _
  · intro x hx
    have h0 : g (incl x) = 0 := by
      by_contra h
      have h' : F (incl x) ≠ 0 := hs (show incl x ∈ Function.support g from h)
      apply h'
      simp [F, hr', hx]
    simp [h0]

/-- A ray missing the approximant and the prescribed point. -/
lemma missing (hk : k < n) {g : (Fin k → ℝ) → Ambient n} (hg : ContDiff ℝ 1 g) (a : RoundSphere n) :
    ∃ p : RoundSphere n, a ≠ p ∧ ∀ u, normalize (g u) ≠ (p : Ambient n) := by
  let G : ((Fin k → ℝ) × ℝ) → Ambient n := fun z => z.2 • g z.1
  let A : ℝ → Ambient n := fun t => t • (a : Ambient n)
  have hG : ContDiff ℝ 1 G := contDiff_snd.smul (hg.comp contDiff_fst)
  have hA : ContDiff ℝ 1 A := contDiff_id.smul contDiff_const
  have hdim : dimH (range G ∪ range A) < finrank ℝ (Ambient n) := by
    rw [dimH_union]
    refine max_lt (hG.dimH_range_le.trans_lt (Nat.cast_lt.mpr ?_))
      (hA.dimH_range_le.trans_lt (Nat.cast_lt.mpr ?_))
    · simp [Ambient, finrank_prod, hk]
    · simp [Ambient]; omega
  obtain ⟨w, hw⟩ := (dense_compl_of_dimH_lt_finrank hdim).nonempty
  have hwG : w ∉ range G := fun h => hw (.inl h)
  have hwA : w ∉ range A := fun h => hw (.inr h)
  have hw0 : w ≠ 0 := fun h => hwA ⟨0, by simp [A, h]⟩
  let p : RoundSphere n := ⟨normalize w, mem_sphere_zero_iff_norm.mpr (norm_normalize hw0)⟩
  have hp : ‖w‖ • (p : Ambient n) = w := norm_smul_normalize w
  refine ⟨p, ?_, ?_⟩
  · intro e; apply hwA; exact ⟨‖w‖, by dsimp [A]; rw [e]; exact hp⟩
  · intro u e
    apply hwG
    refine ⟨(u, ‖w‖ * ‖g u‖⁻¹), ?_⟩
    change (‖w‖ * ‖g u‖⁻¹) • g u = w
    rw [mul_smul]
    change ‖w‖ • normalize (g u) = w
    rw [e, hp]

/-- Contract an omitted point complement linearly in its stereographic chart. -/
lemma punctured (f : C(Box k, RoundSphere n)) (a p : RoundSphere n) (ha : a ≠ p)
    (hf : ∀ x, f x ≠ p) (D : Set (Box k)) (hD : ∀ x ∈ D, f x = a) :
    f.HomotopicRel (ContinuousMap.const _ a) D := by
  let : Fact (finrank ℝ (Ambient n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let e := stereographic' n p
  have ha' : a ∈ e.source := by simpa [e] using ha
  have hf' : ∀ x, f x ∈ e.source := by simpa [e] using hf
  have c₁ : Continuous (fun x => e (f x)) := e.continuousOn.comp_continuous f.continuous hf'
  have c₂ : Continuous e.symm := continuousOn_univ.mp (by
    simpa [e] using e.continuousOn_symm)
  let H : I × Box k → RoundSphere n := fun z =>
    e.symm (e (f z.2) + (z.1 : ℝ) • (e a - e (f z.2)))
  have cH : Continuous H :=
    c₂.comp ((c₁.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_const.sub (c₁.comp continuous_snd))))
  refine ⟨{ toFun := H, continuous_toFun := cH, map_zero_left := ?_,
            map_one_left := ?_, prop' := ?_ }⟩
  · intro x; simpa [H] using e.left_inv (hf' x)
  · intro x; simpa [H] using e.left_inv ha'
  · intro t x hx
    change H (t, x) = f x
    simp only [H, hD x hx, sub_self, smul_zero, add_zero]
    exact e.left_inv ha'

lemma in_ball_ne_zero {v w : Ambient n} (hv : ‖v‖ = 1)
    (h : ‖w - v‖ < 1) (t : I) : v + (t : ℝ) • (w - v) ≠ 0 := by
  intro e
  have h₁ : ‖(t : ℝ) • (w - v)‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt h
  rw [eq_neg_of_add_eq_zero_right e, norm_neg, hv] at h₁
  exact (lt_irrefl _) h₁

/-- Below the sphere dimension every cube map contracts relative to any prescribed fiber. -/
lemma globe_contract (hk : k < n) (f : C(Box k, RoundSphere n)) (a : RoundSphere n) (D : Set (Box k))
    (hD : ∀ x ∈ D, f x = a) : f.HomotopicRel (ContinuousMap.const _ a) D := by
  obtain ⟨g, hg, hd, ha⟩ := approximate f a
  obtain ⟨p, hap, hp⟩ := missing hk hg a
  let L : I × Box k → Ambient n := fun z =>
    (f z.2 : Ambient n) + (z.1 : ℝ) • (g (incl z.2) - (f z.2 : Ambient n))
  have cL : Continuous L := by
    have h₁ : Continuous (fun z : I × Box k => (f z.2 : Ambient n)) :=
      (f.continuous.comp continuous_snd).subtype_val
    exact h₁.add ((continuous_subtype_val.comp continuous_fst).smul
      ((hg.continuous.comp ((incl_cont k).comp continuous_snd)).sub h₁))
  have hL (z : I × Box k) : L z ≠ 0 :=
    in_ball_ne_zero (mem_sphere_zero_iff_norm.mp (f z.2).prop) (hd _) z.1
  let H : I × Box k → RoundSphere n := fun z =>
    ⟨normalize (L z), mem_sphere_zero_iff_norm.mpr (norm_normalize (hL z))⟩
  have cH : Continuous H :=
    (cL.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (hL z))).smul cL |>.subtype_mk _
  let f' : C(Box k, RoundSphere n) := ⟨fun x => H (1, x), cH.comp (continuous_const.prodMk continuous_id)⟩
  have hF : f.HomotopicRel f' D := by
    refine ⟨{ toFun := H, continuous_toFun := cH, map_zero_left := ?_,
              map_one_left := fun _ => rfl, prop' := ?_ }⟩
    · intro x
      apply Subtype.ext
      simpa [H, L] using normalize_eq_self_of_norm_eq_one
        (mem_sphere_zero_iff_norm.mp (f x).prop)
    · intro t x hx
      change H (t, x) = f x
      apply Subtype.ext
      simpa [H, L, ha x (hD x hx), hD x hx] using
        normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp a.prop)
  apply hF.trans
  refine punctured f' a p hap ?_ D (fun x hx => (hF.fst_eq_snd hx).symm.trans (hD x hx))
  intro x e
  apply hp (incl x)
  simpa [f', H, L] using congrArg (fun q : RoundSphere n => (q : Ambient n)) e

variable {X : Type*} [TopologicalSpace X]

/-- Contracting maps without moving prescribed fibers glues along cut points. -/
def SmallMaps (k : ℕ) (A : Set X) : Prop :=
  ∀ (f : C(Box k, X)), (∀ x, f x ∈ A) → ∀ a ∈ A, ∀ D : Set (Box k),
    (∀ x ∈ D, f x = a) → f.HomotopicRel (ContinuousMap.const _ a) D

lemma smallMaps_of_globe (hk : k < n) {A : Set X} (e : A ≃ₜ RoundSphere n) :
    SmallMaps k A := by
  intro f hf a ha D hD
  let u : C(Box k, RoundSphere n) := ⟨fun x => e ⟨f x, hf x⟩,
    e.continuous.comp (f.continuous.subtype_mk hf)⟩
  let v : C(RoundSphere n, X) := ⟨fun t => (e.symm t : X), e.symm.continuous.subtype_val⟩
  have hu : ∀ x ∈ D, u x = e ⟨a, ha⟩ :=
    fun x hx => congrArg e (Subtype.ext (hD x hx))
  have h := (globe_contract hk u (e ⟨a, ha⟩) D hu).comp_continuousMap v
  have h₀ : v.comp u = f := by ext x; simp [u, v]
  have h₁ : v.comp (ContinuousMap.const (Box k) (e ⟨a, ha⟩)) = ContinuousMap.const _ a := by
    ext x; simp [v]
  rwa [h₀, h₁] at h

lemma edge_mem {Y : Type*} [TopologicalSpace Y] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) {u : Y → X} (hu : Continuous u)
    (h : ∀ z, u z ∈ A ∪ B) {z : Y} (hz : z ∈ frontier {z | u z ∈ A}) :
    u z ∈ A ∧ u z ∈ B := by
  change z ∈ frontier (u ⁻¹' A) at hz
  rw [frontier_eq_closure_inter_closure, (hA.preimage hu).closure_eq] at hz
  exact ⟨hz.1, closure_minimal
    (show (u ⁻¹' A)ᶜ ⊆ u ⁻¹' B from fun t ht => (h t).resolve_left ht)
    (hB.preimage hu) hz.2⟩

lemma collapse_leaf {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (sA : SmallMaps k A) (a : X) (ha : a ∈ A) (hb : a ∈ B)
    (hint : ∀ x ∈ A, x ∈ B → x = a)
    (f : C(Box k, X)) (hf : ∀ x, f x ∈ A ∪ B) (D : Set (Box k)) (hD : ∀ x ∈ D, f x ∈ B) :
    ∃ g : C(Box k, X), (∀ x, g x ∈ B) ∧ f.HomotopicRel g D := by
  classical
  let r : C(Box k, X) :=
    ⟨fun x => if f x ∈ A then f x else a,
      Continuous.if (fun x hx => by
        obtain ⟨h₁, h₂⟩ := edge_mem hA hB f.continuous hf hx
        exact hint _ h₁ h₂) f.continuous continuous_const⟩
  have hr (x) : r x ∈ A := by
    change (if f x ∈ A then f x else a) ∈ A
    split <;> assumption
  have hr' (x) (hx : f x ∈ B) : r x = a := by
    change (if f x ∈ A then f x else a) = a
    split
    · exact hint _ ‹_› hx
    · rfl
  obtain ⟨P⟩ := sA r hr a ha (f ⁻¹' B) hr'
  let H : I × Box k → X := fun z => if f z.2 ∈ A then P z else f z.2
  have hfix (t : I) (x : Box k) (hx : f x ∈ B) : P (t, x) = a :=
    P.eq_snd t hx
  have cH : Continuous H := by
    refine Continuous.if ?_ P.continuous (f.continuous.comp continuous_snd)
    intro z hz
    obtain ⟨h₁, h₂⟩ := edge_mem hA hB (f.continuous.comp continuous_snd) (fun t => hf t.2) hz
    exact (hfix z.1 z.2 h₂).trans (hint _ h₁ h₂).symm
  let g : C(Box k, X) := ⟨fun x => H (1, x), cH.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g, ?_, ⟨{ toFun := H, continuous_toFun := cH, map_zero_left := ?_,
                    map_one_left := fun _ => rfl, prop' := ?_ }⟩⟩
  · intro x
    change (if f x ∈ A then P (1, x) else f x) ∈ B
    split
    · rw [P.apply_one]; exact hb
    · exact (hf x).resolve_left ‹_›
  · intro x
    by_cases hx : f x ∈ A <;> simp [H, P.apply_zero, r, hx]
  · intro t x hx
    change (if f x ∈ A then P (t, x) else f x) = f x
    split
    · exact (hfix t x (hD x hx)).trans (hint _ ‹_› (hD x hx)).symm
    · rfl

lemma SmallMaps.union {A B : Set X} (sA : SmallMaps k A) (sB : SmallMaps k B)
    (hA : IsClosed A) (hB : IsClosed B)
    (a : X) (ha : a ∈ A) (hb : a ∈ B) (hint : ∀ x ∈ A, x ∈ B → x = a) :
    SmallMaps k (A ∪ B) := by
  intro f hf y hy D hD
  rcases hy with hy | hy
  · obtain ⟨g, hg, H⟩ := collapse_leaf hB hA sB a hb ha (fun x u v => hint x v u)
      f (fun x => (hf x).symm) D (fun x hx => (hD x hx).symm ▸ hy)
    exact H.trans (sA g hg y hy D (fun x hx => (H.fst_eq_snd hx).symm.trans (hD x hx)))
  · obtain ⟨g, hg, H⟩ := collapse_leaf hA hB sA a ha hb hint
      f hf D (fun x hx => (hD x hx).symm ▸ hy)
    exact H.trans (sB g hg y hy D (fun x hx => (H.fst_eq_snd hx).symm.trans (hD x hx)))

def block (S : ℤ → Set X) (lo hi : ℤ) := ⋃ i ∈ Set.Icc lo hi, S i

lemma mem_block {Y : Type*} {S : ℤ → Set Y} {lo hi : ℤ} {x : Y} :
    x ∈ block S lo hi ↔ ∃ i, lo ≤ i ∧ i ≤ hi ∧ x ∈ S i := by
  simp [block, and_assoc]

lemma on_block (S : ℤ → Set X) (poles : ℤ → X) (hclosed : ∀ i, IsClosed (S i))
    (hs : ∀ i, SmallMaps k (S i))
    (hL : ∀ i, poles i ∈ S i) (hR : ∀ i, poles (i+1) ∈ S i)
    (hsep : ∀ i j x, i < j → x ∈ S i → x ∈ S j → j = i+1 ∧ x = poles j)
    (lo hi : ℤ) (hle : lo ≤ hi) : SmallMaps k (block S lo hi) := by
  suffices step : ∀ m : ℕ, SmallMaps k (block S lo (lo + m)) by
    convert! step (hi-lo).toNat using 2
    omega
  intro m
  induction m with
  | zero => simpa [block] using hs lo
  | succ m ih =>
    let b : ℤ := lo + m
    have eq : block S lo (lo + (m.succ : ℤ)) = block S lo b ∪ S (b+1) := by
      ext x
      rw [mem_block, mem_union, mem_block]
      constructor
      · rintro ⟨i, hu, hv, hi⟩
        by_cases he : i = b+1
        · exact .inr (he ▸ hi)
        · exact .inl ⟨i, hu, by omega, hi⟩
      · rintro (⟨i, hu, hv, hi⟩ | hx)
        · exact ⟨i, hu, by omega, hi⟩
        · exact ⟨b+1, by omega, by omega, hx⟩
    rw [eq]
    have hb : IsClosed (block S lo b) :=
      (Set.finite_Icc lo b).isClosed_biUnion (fun i _ => hclosed i)
    refine ih.union (hs _) hb (hclosed _) (poles (b+1))
      (mem_block.mpr ⟨b, by omega, le_rfl, hR b⟩) (hL _) ?_
    intro x hx hx'
    obtain ⟨i, _, hi, hm⟩ := mem_block.mp hx
    exact (hsep i (b+1) x (by omega) hm hx').2

/-- A compact part of a chain meets only a finite block.  Collapse it one cut point at
a time.  In particular this handles degree zero, where the cube boundary is empty. -/
theorem chain_pi_subsingleton (n : ℕ) (S : ℤ → Set X) (poles : ℤ → X)
    (hclosed : ∀ i, IsClosed (S i))
    (hcompact : ∀ K, IsCompact K → ∃ lo hi : ℤ, ∀ x ∈ K, ∃ i, lo ≤ i ∧ i ≤ hi ∧ x ∈ S i)
    (hshape : ∀ i, Nonempty ((S i) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1))
    (hL : ∀ i, poles i ∈ S i) (hR : ∀ i, poles (i+1) ∈ S i)
    (hsep : ∀ i j x, i < j → x ∈ S i → x ∈ S j → j = i+1 ∧ x = poles j)
    (k : ℕ) (hk : k < n) (y : X) : Subsingleton (HomotopyGroup.Pi k X y) := by
  have hs : ∀ i, SmallMaps k (S i) := fun i => smallMaps_of_globe hk (hshape i).some
  have comp : ∀ f : GenLoop (Fin k) X y, GenLoop.Homotopic f GenLoop.const := by
    intro f
    let u : C(Box k, X) := f.val
    obtain ⟨lo, hi, hc⟩ := hcompact (insert y (range u)) ((isCompact_range u.continuous).insert y)
    have hy : y ∈ block S lo hi := mem_block.mpr (hc y (mem_insert _ _))
    have hu : ∀ x, u x ∈ block S lo hi :=
      fun x => mem_block.mpr (hc _ (mem_insert_of_mem y (mem_range_self x)))
    obtain ⟨i, hi₁, hi₂, _⟩ := mem_block.mp hy
    exact on_block S poles hclosed hs hL hR hsep lo hi (hi₁.trans hi₂)
      u hu y hy (Cube.boundary (Fin k)) f.property
  change Subsingleton (Quotient (GenLoop.Homotopic.setoid (Fin k) y))
  exact ⟨fun p q => Quotient.inductionOn₂ p q fun f g =>
    Quotient.sound ((comp f).trans (comp g).symm)⟩

end

end MO275492.Connectivity

end

-- GlobeUpper
section

namespace MO275492Upper


open Set Topology Metric
open scoped NNReal

def DimLE (Y : Type*) [TopologicalSpace Y] (n : ℕ) : Prop :=
  ∀ U : Set (Set Y), U.Finite → (∀ V ∈ U, IsOpen V) → ⋃₀ U = univ →
    ∃ V : Set (Set Y), V.Finite ∧ (∀ W ∈ V, IsOpen W) ∧ ⋃₀ V = univ ∧
      (∀ W ∈ V, ∃ A ∈ U, W ⊆ A) ∧
      ∀ y : Y, {W ∈ V | y ∈ W}.ncard ≤ n + 1

private noncomputable def badParam {J : Type*} [Fintype J] [DecidableEq J]
    {E X : Type*} (A : Finset J) (F : E → X) (p : J → X → ℝ)
    (v : (E × ℝ) × (↑(Aᶜ) → ℝ)) : J → ℝ :=
  fun j => if h : j ∈ A then v.1.2 * p j (F v.1.1) else v.2 ⟨j, Finset.mem_compl.mpr h⟩

private theorem badParam_lip {J : Type*} [Fintype J] [DecidableEq J]
    {E X : Type*} [MetricSpace E] [MetricSpace X]
    (A : Finset J) (T : Set E) (F : E → X) (p : J → X → ℝ) (L : ℝ≥0)
    (hF : LipschitzOnWith L F T) (hp : ∀ j, LipschitzWith 1 (p j))
    (hp0 : ∀ j x, 0 ≤ p j x) (hp1 : ∀ j x, p j x ≤ 1) (m : ℕ) :
    LipschitzOnWith (1 + m * L) (badParam A F p)
      {v : (E × ℝ) × (↑(Aᶜ) → ℝ) | v.1.1 ∈ T ∧ |v.1.2| ≤ m} := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  rw [dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)]
  intro j
  by_cases hj : j ∈ A
  · have hfirst : dist u.1.1 v.1.1 ≤ dist u v :=
      (le_max_left _ _).trans (le_max_left _ _)
    have hsecond : dist u.1.2 v.1.2 ≤ dist u v :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hpp : dist (p j (F u.1.1)) (p j (F v.1.1)) ≤ (L : ℝ) * dist u v := by
      calc
        _ ≤ dist (F u.1.1) (F v.1.1) := by
          simpa using (lipschitzWith_iff_dist_le_mul.mp (hp j)) _ _
        _ ≤ (L : ℝ) * dist u.1.1 v.1.1 :=
          (lipschitzOnWith_iff_dist_le_mul.mp hF) _ hu.1 _ hv.1
        _ ≤ _ := mul_le_mul_of_nonneg_left hfirst L.coe_nonneg
    have ha : |p j (F u.1.1)| ≤ 1 := by
      simpa [abs_of_nonneg (hp0 _ _)] using hp1 j (F u.1.1)
    have ht : |v.1.2| ≤ (m : ℝ) := hv.2
    rw [badParam, dif_pos hj, badParam, dif_pos hj, Real.dist_eq]
    have he : u.1.2 * p j (F u.1.1) - v.1.2 * p j (F v.1.1) =
        (u.1.2 - v.1.2) * p j (F u.1.1) +
          v.1.2 * (p j (F u.1.1) - p j (F v.1.1)) := by ring
    rw [he]
    calc
      _ ≤ _ := abs_add_le _ _
      _ = dist u.1.2 v.1.2 * |p j (F u.1.1)| +
          |v.1.2| * dist (p j (F u.1.1)) (p j (F v.1.1)) := by
        rw [abs_mul, abs_mul, Real.dist_eq, Real.dist_eq]
      _ ≤ dist u v * 1 + (m : ℝ) * ((L : ℝ) * dist u v) := by
        exact add_le_add
          (mul_le_mul hsecond ha (abs_nonneg _) dist_nonneg)
          (mul_le_mul ht hpp dist_nonneg (by positivity))
      _ = _ := by push_cast; ring
  · rw [badParam, dif_neg hj, badParam, dif_neg hj]
    calc
      _ ≤ dist u.2 v.2 := dist_le_pi_dist _ _ _
      _ ≤ dist u v := le_max_right _ _
      _ ≤ _ := by
        push_cast
        nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) * (L : ℝ) by positivity)
          (dist_nonneg (x := u) (y := v))]

private theorem goodWeights {J X : Type*} [Fintype J] [MetricSpace X] (n : ℕ)
    (T : ℕ → Set (Fin n → ℝ)) (F : ℕ → (Fin n → ℝ) → X) (L : ℕ → ℝ≥0)
    (hl : ∀ i, LipschitzOnWith (L i) (F i) (T i))
    (hc : (⋃ i, F i '' T i) = univ) (p : J → X → ℝ)
    (hp : ∀ j, LipschitzWith 1 (p j)) (hp0 : ∀ j x, 0 ≤ p j x)
    (hp1 : ∀ j x, p j x ≤ 1) :
    ∃ w : J → ℝ, (∀ j, 0 < w j) ∧
      ∀ (x : X) (A : Finset J), A.card = n + 2 → ∀ t : ℝ, 0 < t →
        ¬ ∀ j ∈ A, p j x / w j = t := by
  classical
  let I := {A : Finset J // A.card = n + 2}
  let Q (A : I) := ((Fin n → ℝ) × ℝ) × (↑(A.1ᶜ) → ℝ)
  let dom (A : I) (i m : ℕ) : Set (Q A) := {v | v.1.1 ∈ T i ∧ |v.1.2| ≤ m}
  let B : Set (J → ℝ) := ⋃ (A : I) (i : ℕ) (m : ℕ), badParam A.1 (F i) p '' dom A i m
  by_cases hn : Fintype.card J < n + 2
  · refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
    intro x A hA t ht
    have h := Finset.card_le_univ A
    omega
  have hB : dimH B ≤ (Fintype.card J - 1 : ℕ) := by
    simp only [B, dimH_iUnion, iSup_le_iff]
    intro A i m
    calc
      _ ≤ dimH (dom A i m) := (badParam_lip _ _ _ _ _ (hl i) hp hp0 hp1 m).dimH_image_le
      _ ≤ dimH (univ : Set (Q A)) := dimH_mono (subset_univ _)
      _ = _ := by
        rw [Real.dimH_univ_eq_finrank]
        congr 1
        change Module.finrank ℝ (((Fin n → ℝ) × ℝ) × (↑(A.1ᶜ) → ℝ)) = _
        simp [Module.finrank_prod]
        have hA := A.2
        omega
  have hd : Dense Bᶜ := dense_compl_of_dimH_lt_finrank
    (hB.trans_lt (by simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; exact_mod_cast (show
      Fintype.card J - 1 < Fintype.card J by omega)))
  let O : Set (J → ℝ) := ⋂ j, {w | 0 < w j}
  have hO : IsOpen O := isOpen_iInter_of_finite
    (fun j => isOpen_lt continuous_const (continuous_apply j))
  have hne : O.Nonempty := ⟨fun _ => 1, mem_iInter.mpr (fun _ => show (0 : ℝ) < 1 from one_pos)⟩
  obtain ⟨w, hwB, hwO⟩ := hd.exists_mem_open hO hne
  have hw : ∀ j, 0 < w j := mem_iInter.mp hwO
  refine ⟨w, hw, ?_⟩
  intro x A hA t ht he
  have hx : x ∈ ⋃ i, F i '' T i := hc.symm ▸ mem_univ x
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx
  obtain ⟨m, hm⟩ := exists_nat_gt |t⁻¹|
  let a : I := ⟨A, hA⟩
  let v : Q a := ((z, t⁻¹), fun j => w j)
  have hv : v ∈ dom a i m := ⟨hz, hm.le⟩
  have hb : badParam A (F i) p v = w := by
    funext j
    by_cases hj : j ∈ A
    · rw [badParam, dif_pos hj]
      have hj' := (div_eq_iff (hw j).ne').mp (he j hj)
      change t⁻¹ * p j (F i z) = w j
      rw [hj', ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    · rw [badParam, dif_neg hj]
  exact hwB (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨m, v, hv, hb⟩⟩⟩)

private theorem coverScores {X : Type*} [MetricSpace X] (S : Set X)
    (A : Set S) (hA : IsOpen A) :
    ∃ p : X → ℝ, LipschitzWith 1 p ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, p x ≤ 1) ∧
      ∀ x : S, 0 < p x ↔ x ∈ A := by
  let D : Set X := Subtype.val '' Aᶜ
  by_cases hd : D.Nonempty
  · refine ⟨fun x => min (infDist x D) 1, (lipschitz_infDist_pt D).min_const 1,
      fun _ => le_min infDist_nonneg zero_le_one, fun _ => min_le_right _ _, ?_⟩
    intro x
    constructor
    · intro hx
      by_contra hn
      have h : x.val ∈ D := ⟨x, hn, rfl⟩
      have hz : infDist x.val D = 0 := infDist_zero_of_mem h
      simp [hz] at hx
    · intro hx
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hA x hx
      have hlow : r ≤ infDist x.val D := (le_infDist hd).mpr (by
        rintro y ⟨z, hz, rfl⟩
        by_contra! hl
        exact hz (hb (by
          change dist z x < r
          rw [dist_comm]
          exact hl)))
      exact lt_min (hr.trans_le hlow) one_pos
  · refine ⟨fun _ => 1, LipschitzWith.const' _, fun _ => zero_le_one, fun _ => le_rfl, ?_⟩
    intro x
    have h : x ∈ A := by
      by_contra hn
      exact hd ⟨x.val, x, hn, rfl⟩
    exact iff_of_true one_pos h

theorem dimLE_subtype_of_countable_lipschitz (n : ℕ) {X : Type*} [MetricSpace X]
    (S : Set X) (T : ℕ → Set (Fin n → ℝ)) (F : ℕ → (Fin n → ℝ) → X)
    (L : ℕ → ℝ≥0) (hl : ∀ i, LipschitzOnWith (L i) (F i) (T i))
    (hc : (⋃ i, F i '' T i) = univ) : DimLE S n := by
  classical
  intro U hU hopen hcover
  let J := ↥U
  let : Fintype J := hU.fintype
  have hscore (j : J) := coverScores S j.1 (hopen _ j.2)
  choose p hp hp0 hp1 hpos using hscore
  obtain ⟨w, hw, hnotie⟩ := goodWeights n T F L hl hc p hp hp0 hp1
  let g (j : J) (x : S) := p j x / w j
  have hg (j : J) : Continuous (g j) := (hp j).continuous.comp continuous_subtype_val |>.div_const _
  have hgp (j : J) (x : S) : 0 < g j x ↔ x ∈ j.val :=
    (div_pos_iff_of_pos_right (hw j)).trans (hpos j x)
  let I := {A : Finset J // A.card = n + 2}
  let V (j : J) : Set S := {x | 0 < g j x} ∩ ⋂ A : I, ⋃ k : ↑A.1, {x | g k x < g j x}
  have hVopen (j : J) : IsOpen (V j) := (isOpen_lt continuous_const (hg j)).inter
    (isOpen_iInter_of_finite (fun A => isOpen_iUnion (fun k => isOpen_lt (hg k) (hg j))))
  have hVref (j : J) : V j ⊆ j.val := fun x hx => (hgp j x).mp hx.1
  refine ⟨range V, finite_range V, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact hVopen j
  · apply eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃₀ U := hcover.symm ▸ mem_univ x
    obtain ⟨W, hW, hWx⟩ := mem_sUnion.mp hx
    let j : J := ⟨W, hW⟩
    obtain ⟨a, _, hamax⟩ := Finset.exists_max_image Finset.univ
      (fun k : J => g k x) ⟨j, Finset.mem_univ _⟩
    have hma (k : J) : g k x ≤ g a x := hamax k (Finset.mem_univ k)
    have ha : 0 < g a x := ((hgp j x).2 hWx).trans_le (hma j)
    refine mem_sUnion.mpr ⟨V a, mem_range_self a, ha, mem_iInter.mpr ?_⟩
    intro A
    apply mem_iUnion.mpr
    by_contra hn
    have hn' : ∀ (k : J), k ∈ A.1 → g k x = g a x := by
      intro k hk
      exact (hma k).antisymm (le_of_not_gt (fun hl => hn ⟨⟨k, hk⟩, hl⟩))
    exact hnotie x.val A.1 A.2 (g a x) ha hn'
  · rintro _ ⟨j, rfl⟩
    exact ⟨j.val, j.2, hVref j⟩
  · intro x
    let K : Set J := {j | x ∈ V j}
    have hset : {W ∈ range V | x ∈ W} = V '' K := by
      ext W
      change (W ∈ range V ∧ x ∈ W) ↔ W ∈ V '' K
      constructor
      · rintro ⟨⟨j, rfl⟩, hj⟩
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨mem_range_self j, hj⟩
    rw [hset]
    refine (ncard_image_le (toFinite K)).trans ?_
    by_contra! hk
    let K' := (toFinite K).toFinset
    have hk' : n + 2 ≤ K'.card := by
      change n + 2 ≤ ((toFinite K).toFinset).card
      rw [← Set.ncard_eq_toFinset_card K]
      omega
    obtain ⟨A, hAK, hA⟩ := Finset.exists_subset_card_eq hk'
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image A (fun j => g j x) hne
    have hxa : x ∈ V a := (Set.Finite.mem_toFinset (toFinite K)).mp (hAK ha)
    obtain ⟨j, hlt⟩ := mem_iUnion.mp (mem_iInter.mp hxa.2 ⟨A, hA⟩)
    exact (not_lt_of_ge (hamin j.val j.2)) hlt

end MO275492Upper

namespace MO275492Upper

open Set Topology

theorem DimLE.of_isClosedEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {f : X → Y}
    (hf : IsClosedEmbedding f) (hY : DimLE Y n) : DimLE X n := by
  classical
  intro U hU hUo hUcover
  let : Fintype ↥U := hU.fintype
  have hLift (s : U) := (hf.isInducing.isOpen_iff).mp (hUo s.1 s.2)
  choose F hFo hFpre using hLift
  let G : Set (Set Y) := insert (range f)ᶜ (range F)
  have hG : G.Finite := (finite_range _).insert _
  have hGo (W : Set Y) (hW : W ∈ G) : IsOpen W := by
    rcases hW with rfl | ⟨s, rfl⟩
    · exact hf.isClosed_range.isOpen_compl
    · exact hFo s
  have hGcover : ⋃₀ G = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ range f
    · obtain ⟨x, rfl⟩ := hy
      have hx : x ∈ ⋃₀ U := hUcover.symm ▸ mem_univ _
      obtain ⟨s, hsU, hxs⟩ := mem_sUnion.mp hx
      let u : U := ⟨s, hsU⟩
      have hh : f x ∈ F u := by
        change x ∈ f ⁻¹' F u
        rw [hFpre u]
        exact hxs
      exact mem_sUnion.mpr ⟨F u, mem_insert_of_mem _ (mem_range_self u), hh⟩
    · exact mem_sUnion.mpr ⟨_, mem_insert _ _, hy⟩
  obtain ⟨V, hV, hVo, hVcov, hVref, hVn⟩ := hY G hG hGo hGcover
  let pre : Set Y → Set X := fun W => f ⁻¹' W
  let VV : Set (Set Y) := {W ∈ V | (pre W).Nonempty}
  have hVV : VV.Finite := hV.subset (fun _ h => h.1)
  refine ⟨pre '' VV, hVV.image _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨W, hW, rfl⟩
    exact (hVo W hW.1).preimage hf.continuous
  · apply eq_univ_of_forall
    intro x
    have hx : f x ∈ ⋃₀ V := hVcov.symm ▸ mem_univ _
    obtain ⟨W, hWV, hfx⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨pre W, ⟨W, ⟨hWV, ⟨x, hfx⟩⟩, rfl⟩, hfx⟩
  · rintro _ ⟨W, ⟨hWV, hWne⟩, rfl⟩
    obtain ⟨A, hAG, hWA⟩ := hVref W hWV
    rcases hAG with rfl | ⟨s, rfl⟩
    · obtain ⟨x, hx⟩ := hWne
      exact False.elim (hWA hx (mem_range_self x))
    · exact ⟨s.1, s.2, by
        rw [← hFpre s]
        exact preimage_mono hWA⟩
  · intro x
    have hS : {W ∈ pre '' VV | x ∈ W} ⊆ pre '' {W ∈ V | f x ∈ W} := by
      rintro W ⟨⟨A, hA, rfl⟩, hx⟩
      exact ⟨A, ⟨hA.1, hx⟩, rfl⟩
    have hFin : {W ∈ V | f x ∈ W}.Finite := hV.subset (fun _ h => h.1)
    exact (ncard_le_ncard hS (hFin.image _)).trans ((ncard_image_le hFin).trans (hVn (f x)))

theorem DimLE.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (e : X ≃ₜ Y) (hY : DimLE Y n) : DimLE X n :=
  hY.of_isClosedEmbedding e.isClosedEmbedding

theorem DimLE.mono_dim {X : Type*} [TopologicalSpace X] {m n : ℕ}
    (hX : DimLE X m) (hmn : m ≤ n) : DimLE X n := by
  intro U hU hUo hUc
  obtain ⟨V, hV, hVo, hVc, hr, hm⟩ := hX U hU hUo hUc
  exact ⟨V, hV, hVo, hVc, hr, fun x => (hm x).trans (Nat.add_le_add_right hmn 1)⟩

end MO275492Upper


namespace MO275492Upper

open Set Topology Metric

theorem DimLE.cube_of_open_chart {X : Type*} [MetricSpace X] {n k : ℕ}
    (S : Set X) {D : Set (Fin n → ℝ)} (hD : IsOpen D) (φ : D → X)
    (hφ : Continuous φ) (hφinj : Function.Injective φ)
    (hS : ∃ x : D, φ x ∈ interior S) (hdim : DimLE S k) :
    DimLE (Fin n → unitInterval) k := by
  classical
  obtain ⟨c, hc⟩ := hS
  obtain ⟨U, hU, hpre⟩ := IsInducing.subtypeVal.isOpen_iff.mp
    (isOpen_interior.preimage hφ : IsOpen (φ ⁻¹' interior S))
  have hc' : c.val ∈ D ∩ U := ⟨c.2, by
    change c ∈ Subtype.val ⁻¹' U
    rw [hpre]
    exact hc⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (hD.inter hU) _ hc'
  let g (u : Fin n → unitInterval) (i : Fin n) : ℝ := c.val i + (r / 2) * (u i).val
  have hg (u : Fin n → unitInterval) : g u ∈ D ∩ U := hb (by
    change dist (g u) c.val < r
    rw [dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq]
    have he : g u i - c.val i = (r / 2) * (u i).val := by dsimp [g]; ring
    rw [he, abs_of_nonneg (mul_nonneg (by positivity) (u i).2.1)]
    have hle : r / 2 * (u i).val ≤ r / 2 * 1 :=
      mul_le_mul_of_nonneg_left (u i).2.2 (by positivity)
    linarith)
  let gD (u : Fin n → unitInterval) : D := ⟨g u, (hg u).1⟩
  have hgS (u : Fin n → unitInterval) : φ (gD u) ∈ S := interior_subset (by
    have : gD u ∈ (Subtype.val : D → (Fin n → ℝ)) ⁻¹' U := (hg u).2
    rw [hpre] at this
    exact this)
  let e (u : Fin n → unitInterval) : S := ⟨φ (gD u), hgS u⟩
  have hc_g : Continuous g := continuous_pi (fun i => continuous_const.add
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))))
  have hc_e : Continuous e := ((hφ.comp (hc_g.subtype_mk _)).subtype_mk _)
  have hi_e : Function.Injective e := by
    intro u v huv
    have hi : gD u = gD v := hφinj (congrArg Subtype.val huv)
    funext i
    apply Subtype.ext
    have hh : g u i = g v i := congrArg (fun a : D => a.val i) hi
    simp only [g, add_right_inj] at hh
    exact mul_left_cancel₀ (ne_of_gt (by positivity : 0 < r / 2)) hh
  exact hdim.of_isClosedEmbedding (hc_e.isClosedEmbedding hi_e)

end MO275492Upper

end

-- MO275492DimensionLowerNarrow
section

/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver

Adapted from TopologyByExample/Theorems/PolishSpacesBrouwerDim.lean, commit
b4d66956a1fd14652cf3bf6fdfe169134fb5f9fc:
https://github.com/DRMacIver/topology-by-example/blob/b4d66956a1fd14652cf3bf6fdfe169134fb5f9fc/lean/TopologyByExample/Theorems/PolishSpacesBrouwerDim.lean
Source originally written by Gemini under the direction and review of David R. MacIver.
Changes: extracted only the finite cubical Sperner and dimension lower-bound sections;
adapted to Lean 4.33.1 and the exact set-of-sets covering-dimension convention.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Function

namespace MO275492Lower

/-! ### Kuhn's cubical Sperner lemma -/

def DimLE (Y : Type*) [TopologicalSpace Y] (n : ℕ) : Prop :=
  ∀ 𝒰 : Set (Set Y), 𝒰.Finite → (∀ V ∈ 𝒰, IsOpen V) → ⋃₀ 𝒰 = univ →
    ∃ 𝒱 : Set (Set Y), 𝒱.Finite ∧ (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = univ ∧
      (∀ V ∈ 𝒱, ∃ W ∈ 𝒰, V ⊆ W) ∧
      ∀ y : Y, {V ∈ 𝒱 | y ∈ V}.ncard ≤ n + 1

section CubicalSperner

/-- A finite set carrying a fixed-point-free involution has even cardinality. -/
private theorem even_card_of_fixedPointFree_invol {α : Type*}
    (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinvol : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [← hn]; exact ⟨0, rfl⟩
    · have hfa : f a ∈ s := hmem a ha
      have hne_a : f a ≠ a := hne a ha
      let s' : Finset α := (s.erase a).erase (f a)
      have hmem' : ∀ x ∈ s', f x ∈ s' := by
        intro x hx
        have hx1 : x ≠ f a := (Finset.mem_erase.1 hx).1
        have hx2 : x ∈ s.erase a := (Finset.mem_erase.1 hx).2
        have hx3 : x ≠ a := (Finset.mem_erase.1 hx2).1
        have hxs : x ∈ s := (Finset.mem_erase.1 hx2).2
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hmem x hxs⟩⟩
        · intro hfx
          exact hx3 (by simpa only [hinvol x hxs, hinvol a ha] using congrArg f hfx)
        · intro hfx
          exact hx1 (by simpa only [hinvol x hxs] using congrArg f hfx)
      have hsub : s' ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hfa_er : f a ∈ s.erase a := Finset.mem_erase.2 ⟨hne_a, hfa⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hfa_er
        have h2 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
        omega
      have heven' : Even s'.card := ih s'.card (by omega) s' hmem'
        (fun x hx ↦ hinvol x (hsub hx)) (fun x hx ↦ hne x (hsub hx)) rfl
      rcases heven' with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

/-- A Kuhn `n`-simplex of the discrete cube `{0, ..., m + 1}^n` is indexed by its base cube
`b : Fin n → Fin (m + 1)` and a coordinate-order permutation `π : Equiv.Perm (Fin n)`. -/
private abbrev KuhnSimplex (n m : ℕ) := (Fin n → Fin (m + 1)) × Equiv.Perm (Fin n)

/-- The `k`-th vertex of a Kuhn `n`-simplex `(b, π)` in `{0, ..., m + 1}^n`. -/
private def kuhnVertex {n m : ℕ} (σ : KuhnSimplex n m) (k : Fin (n + 1)) :
    Fin n → Fin (m + 2) :=
  fun i ↦ if (σ.2.symm i).val < k.val then (σ.1 i).succ else (σ.1 i).castSucc

/-- A Kuhn `n`-simplex is panchromatic for `c` if its `n + 1` vertices attain all `n + 1` colors. -/
private def IsPanchromatic {n m : ℕ} (c : (Fin n → Fin (m + 2)) → Fin (n + 1))
    (σ : KuhnSimplex n m) : Prop :=
  ∀ col : Fin (n + 1), ∃ k : Fin (n + 1), c (kuhnVertex σ k) = col

private instance {n m : ℕ} (c : (Fin n → Fin (m + 2)) → Fin (n + 1)) (σ : KuhnSimplex n m) :
    Decidable (IsPanchromatic c σ) :=
  inferInstanceAs (Decidable (∀ col : Fin (n + 1), ∃ k : Fin (n + 1), c (kuhnVertex σ k) = col))

/-- The `j`-th facet of a Kuhn `(n + 1)`-simplex is a door if its remaining `n + 1` vertices attain
all colors `0, ..., n` (`Fin.castSucc '' univ`). -/
private def IsDoor {n m : ℕ} (c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2))
    (σ : KuhnSimplex (n + 1) m) (j : Fin (n + 2)) : Prop :=
  ∀ col : Fin (n + 1), ∃ k : Fin (n + 2), k ≠ j ∧ c (kuhnVertex σ k) = col.castSucc

private instance {n m : ℕ} (c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2))
    (σ : KuhnSimplex (n + 1) m) (j : Fin (n + 2)) : Decidable (IsDoor c σ j) :=
  inferInstanceAs (Decidable (∀ col : Fin (n + 1),
    ∃ k : Fin (n + 2), k ≠ j ∧ c (kuhnVertex σ k) = col.castSucc))

/-- Kuhn's cubical Sperner coloring condition on `{0, ..., m + 1}^n`. -/
private def IsCubicalSperner {n m : ℕ} (c : (Fin n → Fin (m + 2)) → Fin (n + 1)) : Prop :=
  (∀ x (i : Fin n), x i = 0 → c x ≠ i.castSucc) ∧
    (∀ x (i : Fin n), x i = Fin.last (m + 1) → c x ≤ i.castSucc)

/-- Every panchromatic `(n + 1)`-simplex has exactly `1` door, and every non-panchromatic
`(n + 1)`-simplex has `0` or `2` doors. -/
private lemma card_doors_mod_two {n m : ℕ}
    (c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)) (σ : KuhnSimplex (n + 1) m) :
    (Finset.univ.filter (fun j : Fin (n + 2) ↦ IsDoor c σ j)).card % 2 =
      if IsPanchromatic c σ then 1 else 0 := by
  let g : Fin (n + 2) → Fin (n + 2) := fun k ↦ c (kuhnVertex σ k)
  let D : Finset (Fin (n + 2)) := Finset.univ.filter (fun j ↦ IsDoor c σ j)
  change D.card % 2 = if IsPanchromatic c σ then 1 else 0
  by_cases hpan : IsPanchromatic c σ
  · rw [if_pos hpan]
    have hsurj : Function.Surjective g := hpan
    have hinj : Function.Injective g := Finite.injective_iff_surjective.2 hsurj
    obtain ⟨j₀, hj₀⟩ := hsurj (Fin.last (n + 1))
    have hD : D = {j₀} := by
      ext j
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hdoor
        by_contra hne
        have hgj_ne : g j ≠ Fin.last (n + 1) := fun h ↦ hne (hinj (h.trans hj₀.symm))
        have hlt : (g j).val < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (g j).isLt)
          (fun heq ↦ hgj_ne (Fin.ext heq))
        obtain ⟨k, hkj, hgk⟩ := hdoor ⟨(g j).val, hlt⟩
        exact hkj (hinj (hgk.trans (Fin.ext rfl)))
      · rintro rfl col
        obtain ⟨k, hgk⟩ := hsurj col.castSucc
        refine ⟨k, ?_, hgk⟩
        intro hkj
        rw [hkj, hj₀] at hgk
        exact Fin.castSucc_ne_last col hgk.symm
    rw [hD, Finset.card_singleton]
  · rw [if_neg hpan]
    rcases D.eq_empty_or_nonempty with hDe | ⟨j₁, hj₁⟩
    · simp only [hDe, Finset.card_empty, Nat.zero_mod]
    · have hdoor1 : IsDoor c σ j₁ := (Finset.mem_filter.1 hj₁).2
      have hgj1_ne : g j₁ ≠ Fin.last (n + 1) := by
        intro hlast
        apply hpan
        intro col
        refine Fin.lastCases ⟨j₁, hlast⟩ (fun col' ↦ ?_) col
        obtain ⟨k, _, hgk⟩ := hdoor1 col'
        exact ⟨k, hgk⟩
      have hlt1 : (g j₁).val < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (g j₁).isLt)
        (fun heq ↦ hgj1_ne (Fin.ext heq))
      let col₀ : Fin (n + 1) := ⟨(g j₁).val, hlt1⟩
      have hgj1 : g j₁ = col₀.castSucc := Fin.ext rfl
      let S : Finset (Fin (n + 2)) := Finset.univ.erase j₁
      let T : Finset (Fin (n + 2)) := Finset.univ.image Fin.castSucc
      have hST_sub : T ⊆ S.image g := by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨col, _, rfl⟩
        obtain ⟨k, hkj, hgk⟩ := hdoor1 col
        exact Finset.mem_image.2 ⟨k, Finset.mem_erase.2 ⟨hkj, Finset.mem_univ k⟩, hgk⟩
      have hcardS : S.card = n + 1 := by simp [S]
      have hcardT : T.card = n + 1 := by
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective (n + 1)), Finset.card_fin]
      have hcard_img : (S.image g).card = S.card :=
        le_antisymm Finset.card_image_le (hcardS ▸ hcardT ▸ Finset.card_le_card hST_sub)
      have hinjS : Set.InjOn g (S : Set (Fin (n + 2))) :=
        Finset.injOn_of_card_image_eq hcard_img
      have himg_eq : S.image g = T :=
        (Finset.eq_of_subset_of_card_le hST_sub (by rw [hcard_img, hcardS, hcardT])).symm
      obtain ⟨j₂, hj₂_ne, hgj₂⟩ := hdoor1 col₀
      have hj₂S : j₂ ∈ S := Finset.mem_erase.2 ⟨hj₂_ne, Finset.mem_univ j₂⟩
      have hD : D = {j₁, j₂} := by
        ext j
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hdoor
          by_contra hnot
          push Not at hnot
          have hjS : j ∈ S := Finset.mem_erase.2 ⟨hnot.1, Finset.mem_univ j⟩
          have hgjT : g j ∈ T := himg_eq ▸ Finset.mem_image_of_mem g hjS
          rcases Finset.mem_image.1 hgjT with ⟨col, _, hgj_eq⟩
          obtain ⟨k, hkj, hgk⟩ := hdoor col
          by_cases hkj1 : k = j₁
          · rw [hkj1] at hgk
            change g j₁ = col.castSucc at hgk
            rw [hgj1] at hgk
            have hcol : col = col₀ := Fin.castSucc_injective _ hgk.symm
            have hjj2 : j = j₂ := hinjS hjS hj₂S (hgj_eq.symm.trans (by rw [hcol]; exact hgj₂.symm))
            exact hnot.2 hjj2
          · have hkS : k ∈ S := Finset.mem_erase.2 ⟨hkj1, Finset.mem_univ k⟩
            exact hkj (hinjS hkS hjS (hgk.trans hgj_eq))
        · rintro (rfl | rfl)
          · exact hdoor1
          · intro col
            by_cases hcol : col = col₀
            · refine ⟨j₁, hj₂_ne.symm, ?_⟩
              change g j₁ = col.castSucc
              rw [hgj1, hcol]
            · obtain ⟨k, hkj1, hgk⟩ := hdoor1 col
              refine ⟨k, ?_, hgk⟩
              rintro rfl
              exact hcol (Fin.castSucc_injective _ (hgk.symm.trans hgj₂))
      rw [hD, Finset.card_pair hj₂_ne.symm]

/-- Cyclic shift on `Fin (n + 1)` mapping `Fin.last n ↦ 0` and `r.castSucc ↦ r.succ`. -/
private def cyclePerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  { toFun := Fin.lastCases 0 Fin.succ
    invFun := Fin.cases (Fin.last n) Fin.castSucc
    left_inv := fun k ↦ by
      refine Fin.lastCases ?_ (fun r ↦ ?_) k <;> simp
    right_inv := fun k ↦ by
      refine Fin.cases ?_ (fun r ↦ ?_) k <;> simp }

private lemma cyclePerm_last (n : ℕ) : cyclePerm n (Fin.last n) = 0 := by
  simp only [cyclePerm, Equiv.coe_fn_mk, Fin.lastCases_last]

private lemma cyclePerm_castSucc (n : ℕ) (r : Fin n) : cyclePerm n r.castSucc = r.succ := by
  simp only [cyclePerm, Equiv.coe_fn_mk, Fin.lastCases_castSucc]

private lemma cyclePerm_symm_zero (n : ℕ) : (cyclePerm n).symm 0 = Fin.last n := by
  simp only [cyclePerm, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.cases_zero]

private lemma cyclePerm_symm_succ (n : ℕ) (r : Fin n) :
    (cyclePerm n).symm r.succ = r.castSucc := by
  simp only [cyclePerm, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.cases_succ]

/-- Swapping adjacent steps `j - 1` and `j` preserves all vertices except vertex `j`. -/
private lemma kuhnVertex_swap {n m : ℕ} (σ : KuhnSimplex (n + 1) m) (j : Fin (n + 2))
    (hj0 : 0 < j.val) (hjn : j.val < n + 1) (k : Fin (n + 2)) (hkj : k ≠ j) :
    kuhnVertex (σ.1, σ.2 * Equiv.swap ⟨j.val - 1, by omega⟩ ⟨j.val, hjn⟩) k =
      kuhnVertex σ k := by
  funext i
  simp only [kuhnVertex]
  let u : Fin (n + 1) := ⟨j.val - 1, by omega⟩
  let v : Fin (n + 1) := ⟨j.val, hjn⟩
  have hkj_val : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
  have hiff : ((Equiv.swap u v) (σ.2.symm i)).val < k.val ↔ (σ.2.symm i).val < k.val := by
    by_cases hau : σ.2.symm i = u
    · rw [hau, Equiv.swap_apply_left]
      simp only [u, v]
      omega
    · by_cases hav : σ.2.symm i = v
      · rw [hav, Equiv.swap_apply_right]
        simp only [u, v]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hau hav]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    have h1' : ((Equiv.swap u v) (σ.2.symm i)).val < k.val := by
      simpa only [Equiv.Perm.mul_def, Equiv.symm_trans, Equiv.symm_swap, Equiv.trans_apply] using h1
    exact h2 (hiff.1 h1')
  · exfalso
    have h1' : ¬((Equiv.swap u v) (σ.2.symm i)).val < k.val := by
      simpa only [not_lt, Equiv.Perm.mul_def, Equiv.symm_trans, Equiv.symm_swap,
          Equiv.trans_apply] using h1
    exact h1' (hiff.2 h3)
  · rfl

/-- Shifting the base cube forward along `π 0` and cycling `π` matches facet `0` with facet
`Fin.last (n + 1)`. -/
private lemma kuhnVertex_shift_fwd {n m : ℕ} (b : Fin (n + 1) → Fin (m + 1))
    (π : Equiv.Perm (Fin (n + 1))) (hbm : (b (π 0)).val < m) (k : Fin (n + 1)) :
    kuhnVertex (Function.update b (π 0) ⟨(b (π 0)).val + 1, by omega⟩, π * cyclePerm n)
      k.castSucc = kuhnVertex (b, π) k.succ := by
  funext i
  simp only [kuhnVertex]
  by_cases hi : i = π 0
  · subst hi
    split_ifs with h1 h2 h3
    · exfalso
      have h1' : n < k.val := by
        simpa only [Equiv.Perm.mul_def, Equiv.symm_trans, Equiv.trans_apply,
            Equiv.symm_apply_apply, cyclePerm_symm_zero, Fin.val_last, Fin.val_castSucc] using h1
      have := k.isLt
      omega
    · exfalso
      simp only [Equiv.symm_apply_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_succ,
          lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, not_true_eq_false] at h2
    · simp only [Function.update_self]
      exact Fin.ext rfl
    · exfalso
      simp only [Equiv.symm_apply_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_succ,
          lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, not_true_eq_false] at h3
  · have hne0 : π.symm i ≠ 0 := fun h ↦ hi (by simpa using congrArg π h)
    obtain ⟨r, hr⟩ := Fin.exists_succ_eq.2 hne0
    have hleft_val : ((π * cyclePerm n).symm i).val = r.val := by
      simp only [Equiv.Perm.mul_def, Equiv.symm_trans, Equiv.trans_apply, ← hr,
          cyclePerm_symm_succ, Fin.val_castSucc]
    have hright_val : (π.symm i).val = r.val + 1 := by
      rw [← hr, Fin.val_succ]
    split_ifs with h1 h2 h3
    · rw [Function.update_of_ne hi]
    · exfalso
      rw [hleft_val, Fin.val_castSucc] at h1
      rw [hright_val, Fin.val_succ] at h2
      omega
    · exfalso
      rw [hleft_val, Fin.val_castSucc] at h1
      rw [hright_val, Fin.val_succ] at h3
      omega
    · rw [Function.update_of_ne hi]

/-- Shifting the base cube backward along `π (Fin.last n)` and inverse-cycling `π` matches facet
`Fin.last (n + 1)` with facet `0`. -/
private lemma kuhnVertex_shift_bwd {n m : ℕ} (b : Fin (n + 1) → Fin (m + 1))
    (π : Equiv.Perm (Fin (n + 1))) (hb0 : 0 < (b (π (Fin.last n))).val) (k : Fin (n + 1)) :
    kuhnVertex
      (Function.update b (π (Fin.last n)) ⟨(b (π (Fin.last n))).val - 1, by omega⟩,
        π * (cyclePerm n).symm) k.succ = kuhnVertex (b, π) k.castSucc := by
  let b' := Function.update b (π (Fin.last n)) ⟨(b (π (Fin.last n))).val - 1, by omega⟩
  let π' := π * (cyclePerm n).symm
  have hπ'0 : π' 0 = π (Fin.last n) := by
    simp only [Equiv.Perm.coe_mul, comp_apply, cyclePerm_symm_zero, π']
  have hb'm : (b' (π' 0)).val < m := by
    rw [hπ'0]
    simp only [b', Function.update_self]
    have := (b (π (Fin.last n))).isLt
    omega
  have hfwd := kuhnVertex_shift_fwd b' π' hb'm k
  have h1 : Function.update b' (π' 0) ⟨(b' (π' 0)).val + 1, by omega⟩ = b := by
    funext i
    by_cases hi : i = π (Fin.last n)
    · subst hi
      have hupd : Function.update b' (π' 0) ⟨(b' (π' 0)).val + 1, by omega⟩ (π (Fin.last n)) =
          ⟨(b' (π' 0)).val + 1, by omega⟩ := by
        simp only [update, hπ'0, ↓reduceDIte, eq_rec_constant]
      rw [hupd]
      apply Fin.ext
      change (b' (π' 0)).val + 1 = (b (π (Fin.last n))).val
      rw [hπ'0]
      simp only [b', Function.update_self]
      omega
    · rw [Function.update_of_ne (hπ'0 ▸ hi)]
      exact Function.update_of_ne hi _ _
  have h2 : π' * cyclePerm n = π := by
    ext x
    simp only [Equiv.Perm.coe_mul, comp_apply, Equiv.symm_apply_apply, π']
  rw [h1, h2] at hfwd
  exact hfwd.symm

/-- Predicate characterizing boundary doors on the top face `x_n = m + 1`. -/
private def IsTopBoundary {n m : ℕ} (p : KuhnSimplex (n + 1) m × Fin (n + 2)) : Prop :=
  p.2 = 0 ∧ p.1.2 0 = Fin.last n ∧ p.1.1 (Fin.last n) = Fin.last m

private instance {n m : ℕ} (p : KuhnSimplex (n + 1) m × Fin (n + 2)) :
    Decidable (IsTopBoundary p) :=
  inferInstanceAs (Decidable (p.2 = 0 ∧ p.1.2 0 = Fin.last n ∧ p.1.1 (Fin.last n) = Fin.last m))

/-- On a `0`-boundary facet `j = Fin.last (n + 1)` with `b (π (Fin.last n)) = 0`, no door exists. -/
private lemma not_isDoor_zero_boundary {n m : ℕ}
    {c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)} (hc : IsCubicalSperner c)
    (σ : KuhnSimplex (n + 1) m) (hb0 : σ.1 (σ.2 (Fin.last n)) = 0) :
    ¬IsDoor c σ (Fin.last (n + 1)) := by
  intro hdoor
  set i₁ := σ.2 (Fin.last n)
  obtain ⟨k, hkne, hgk⟩ := hdoor i₁
  have hklt : k.val < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 k.isLt)
    (fun h ↦ hkne (Fin.ext h))
  have hcoord : kuhnVertex σ k i₁ = 0 := by
    simp only [kuhnVertex, i₁, Equiv.symm_apply_apply, Fin.val_last]
    split_ifs with h
    · omega
    · rw [hb0]; rfl
  exact hc.1 (kuhnVertex σ k) i₁ hcoord hgk

/-- On a non-top upper boundary facet `j = 0` with `b (π 0) = Fin.last m` and `π 0 ≠ Fin.last n`,
no door exists. -/
private lemma not_isDoor_side_boundary {n m : ℕ}
    {c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)} (hc : IsCubicalSperner c)
    (σ : KuhnSimplex (n + 1) m) (hbm : σ.1 (σ.2 0) = Fin.last m) (hne : σ.2 0 ≠ Fin.last n) :
    ¬IsDoor c σ 0 := by
  intro hdoor
  obtain ⟨k, hkne, hgk⟩ := hdoor (Fin.last n)
  have hkpos : 0 < k.val := Nat.pos_of_ne_zero (fun h ↦ hkne (Fin.ext h))
  set i₀ := σ.2 0
  have hcoord : kuhnVertex σ k i₀ = Fin.last (m + 1) := by
    simp only [kuhnVertex, i₀, Equiv.symm_apply_apply, Fin.val_zero]
    split_ifs with h
    · rw [hbm]; exact Fin.ext rfl
    · omega
  have hle : c (kuhnVertex σ k) ≤ i₀.castSucc := hc.2 (kuhnVertex σ k) i₀ hcoord
  rw [hgk] at hle
  have hi₀_lt : i₀.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 i₀.isLt)
    (fun h ↦ hne (Fin.ext h))
  have : n ≤ i₀.val := hle
  omega

/-- Interior pairing map on `KuhnSimplex (n + 1) m × Fin (n + 2)`. -/
private def doorPair {n m : ℕ} (p : KuhnSimplex (n + 1) m × Fin (n + 2)) :
    KuhnSimplex (n + 1) m × Fin (n + 2) :=
  let b := p.1.1
  let π := p.1.2
  let j := p.2
  if hj0 : j.val = 0 then
    if hbm : (b (π 0)).val < m then
      ((Function.update b (π 0) ⟨(b (π 0)).val + 1, by omega⟩, π * cyclePerm n), Fin.last (n + 1))
    else p
  else if hjn : j.val < n + 1 then
    ((b, π * Equiv.swap ⟨j.val - 1, by omega⟩ ⟨j.val, hjn⟩), j)
  else
    if hb0 : 0 < (b (π (Fin.last n))).val then
      ((Function.update b (π (Fin.last n)) ⟨(b (π (Fin.last n))).val - 1, by omega⟩,
        π * (cyclePerm n).symm), 0)
    else p

/-- Updating a function twice at the same index with its original value restores it. -/
private lemma update_update_cancel {α : Type*} [DecidableEq α] {m : ℕ}
    (b : α → Fin (m + 1)) (a₁ a₂ : α) (ha : a₁ = a₂) (v₁ v₂ : Fin (m + 1))
    (hv : v₂ = b a₁) :
    Function.update (Function.update b a₁ v₁) a₂ v₂ = b := by
  subst ha
  funext i
  by_cases hi : i = a₁ <;> simp [hi, hv]

/-- `doorPair` is a fixed-point-free involution on the non-top-boundary doors. -/
private lemma even_card_interior_doors {n m : ℕ}
    {c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)} (hc : IsCubicalSperner c) :
    Even (Finset.univ.filter (fun p : KuhnSimplex (n + 1) m × Fin (n + 2) ↦
      IsDoor c p.1 p.2 ∧ ¬IsTopBoundary p)).card := by
  let S := Finset.univ.filter (fun p : KuhnSimplex (n + 1) m × Fin (n + 2) ↦
    IsDoor c p.1 p.2 ∧ ¬IsTopBoundary p)
  have hcases : ∀ p ∈ S,
      (p.2.val = 0 ∧ (p.1.1 (p.1.2 0)).val < m) ∨
      (0 < p.2.val ∧ p.2.val < n + 1) ∨
      (p.2.val = n + 1 ∧ 0 < (p.1.1 (p.1.2 (Fin.last n))).val) := by
    intro p hp
    rcases (Finset.mem_filter.1 hp).2 with ⟨hdoor, hnotTop⟩
    by_cases hj0 : p.2.val = 0
    · left
      refine ⟨hj0, ?_⟩
      by_contra hge
      have hbm : p.1.1 (p.1.2 0) = Fin.last m := by
        apply Fin.ext
        simp only [Fin.val_last]
        have := (p.1.1 (p.1.2 0)).isLt
        omega
      have hp2 : p.2 = 0 := Fin.ext hj0
      by_cases hlast : p.1.2 0 = Fin.last n
      · exact hnotTop ⟨hp2, hlast, hlast ▸ hbm⟩
      · exact not_isDoor_side_boundary hc p.1 hbm hlast (hp2 ▸ hdoor)
    · by_cases hjn : p.2.val < n + 1
      · right; left; exact ⟨Nat.pos_of_ne_zero hj0, hjn⟩
      · right; right
        have hjlast : p.2.val = n + 1 := by
          have := p.2.isLt; omega
        refine ⟨hjlast, ?_⟩
        by_contra hle
        have hb0 : p.1.1 (p.1.2 (Fin.last n)) = 0 := by
          apply Fin.ext
          simp only [Fin.val_zero]
          omega
        have hp2 : p.2 = Fin.last (n + 1) := Fin.ext hjlast
        exact not_isDoor_zero_boundary hc p.1 hb0 (hp2 ▸ hdoor)
  refine even_card_of_fixedPointFree_invol S doorPair ?_ ?_ ?_
  · intro p hp
    have hdoor : IsDoor c p.1 p.2 := (Finset.mem_filter.1 hp).2.1
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hcases p hp with ⟨hj0, hbm⟩ | ⟨hj0, hjn⟩ | ⟨hjlast, hb0⟩
    · have hpair : doorPair p =
          ((Function.update p.1.1 (p.1.2 0) ⟨(p.1.1 (p.1.2 0)).val + 1, by omega⟩,
            p.1.2 * cyclePerm n), Fin.last (n + 1)) := by
        simp only [doorPair, hj0, ↓reduceDIte, hbm]
      rw [hpair]
      refine ⟨?_, fun htop ↦ by have := congrArg Fin.val htop.1; simp at this⟩
      intro col
      obtain ⟨k, hkne, hgk⟩ := hdoor col
      have hkne0 : k ≠ 0 := fun h ↦ hkne (Fin.ext (by simp [h, hj0]))
      obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.2 hkne0
      refine ⟨r.castSucc, Fin.castSucc_ne_last r, ?_⟩
      rw [kuhnVertex_shift_fwd p.1.1 p.1.2 hbm r]
      exact hgk
    · have hj0' : p.2.val ≠ 0 := Nat.ne_of_gt hj0
      have hpair : doorPair p =
          ((p.1.1, p.1.2 * Equiv.swap ⟨p.2.val - 1, by omega⟩ ⟨p.2.val, hjn⟩), p.2) := by
        simp only [doorPair, hj0', ↓reduceDIte, hjn]
      rw [hpair]
      refine ⟨?_, fun htop ↦ hj0' (congrArg Fin.val htop.1)⟩
      intro col
      obtain ⟨k, hkne, hgk⟩ := hdoor col
      refine ⟨k, hkne, ?_⟩
      rw [kuhnVertex_swap p.1 p.2 hj0 hjn k hkne]
      exact hgk
    · have hj0' : p.2.val ≠ 0 := by omega
      have hjn' : ¬(p.2.val < n + 1) := by omega
      have hpair : doorPair p =
          ((Function.update p.1.1 (p.1.2 (Fin.last n))
              ⟨(p.1.1 (p.1.2 (Fin.last n))).val - 1, by omega⟩,
            p.1.2 * (cyclePerm n).symm), 0) := by
        simp only [doorPair, hj0', ↓reduceDIte, hjn', hb0]
      rw [hpair]
      refine ⟨?_, ?_⟩
      · intro col
        obtain ⟨k, hkne, hgk⟩ := hdoor col
        have hklt : k.val < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 k.isLt)
          (fun h ↦ hkne (Fin.ext (h.trans hjlast.symm)))
        let r : Fin (n + 1) := ⟨k.val, hklt⟩
        refine ⟨r.succ, Fin.succ_ne_zero r, ?_⟩
        rw [kuhnVertex_shift_bwd p.1.1 p.1.2 hb0 r]
        exact hgk
      · intro htop
        have hπ0 : (p.1.2 * (cyclePerm n).symm) 0 = p.1.2 (Fin.last n) := by
          simp only [Equiv.Perm.coe_mul, comp_apply, cyclePerm_symm_zero]
        have hlast_eq : p.1.2 (Fin.last n) = Fin.last n := hπ0 ▸ htop.2.1
        have hval := congrArg Fin.val htop.2.2
        dsimp only at hval
        have hval' : (Function.update p.1.1 (p.1.2 (Fin.last n))
            ⟨(p.1.1 (p.1.2 (Fin.last n))).val - 1, by omega⟩ (p.1.2 (Fin.last n))).val = m := by
          simpa only [hlast_eq, update_self, Fin.val_last] using hval
        rw [Function.update_self] at hval'
        dsimp only at hval'
        have := (p.1.1 (p.1.2 (Fin.last n))).isLt
        omega
  · intro p hp
    rcases hcases p hp with ⟨hj0, hbm⟩ | ⟨hj0, hjn⟩ | ⟨hjlast, hb0⟩
    · have hpair : doorPair p =
          ((Function.update p.1.1 (p.1.2 0) ⟨(p.1.1 (p.1.2 0)).val + 1, by omega⟩,
            p.1.2 * cyclePerm n), Fin.last (n + 1)) := by
        simp only [doorPair, hj0, ↓reduceDIte, hbm]
      rw [hpair]
      have hπlast : (p.1.2 * cyclePerm n) (Fin.last n) = p.1.2 0 := by
        simp only [Equiv.Perm.coe_mul, comp_apply, cyclePerm_last]
      have hb0' : 0 < (Function.update p.1.1 (p.1.2 0) ⟨(p.1.1 (p.1.2 0)).val + 1, by omega⟩
          ((p.1.2 * cyclePerm n) (Fin.last n))).val := by
        rw [hπlast, Function.update_self]; dsimp only; omega
      simp only [doorPair, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        lt_self_iff_false, hb0']
      refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext hj0.symm)
      · exact update_update_cancel p.1.1 _ _ hπlast.symm _ _ (by
          apply Fin.ext; dsimp; rw [cyclePerm_last, Function.update_self]; dsimp)
      · ext x; simp only [Equiv.Perm.coe_mul, comp_apply, Equiv.apply_symm_apply]
    · have hj0' : p.2.val ≠ 0 := Nat.ne_of_gt hj0
      simp only [doorPair, hj0', ↓reduceDIte, hjn]
      refine Prod.ext (Prod.ext rfl ?_) rfl
      ext x; simp only [Equiv.mul_swap_mul_self]
    · have hj0' : p.2.val ≠ 0 := by omega
      have hjn' : ¬(p.2.val < n + 1) := by omega
      have hpair : doorPair p =
          ((Function.update p.1.1 (p.1.2 (Fin.last n))
              ⟨(p.1.1 (p.1.2 (Fin.last n))).val - 1, by omega⟩,
            p.1.2 * (cyclePerm n).symm), 0) := by
        simp only [doorPair, hj0', ↓reduceDIte, hjn', hb0]
      rw [hpair]
      have hπ0 : (p.1.2 * (cyclePerm n).symm) 0 = p.1.2 (Fin.last n) := by
        simp only [Equiv.Perm.coe_mul, comp_apply, cyclePerm_symm_zero]
      have hbm' : (Function.update p.1.1 (p.1.2 (Fin.last n))
          ⟨(p.1.1 (p.1.2 (Fin.last n))).val - 1, by omega⟩
          ((p.1.2 * (cyclePerm n).symm) 0)).val < m := by
        rw [hπ0, Function.update_self]; dsimp only
        have := (p.1.1 (p.1.2 (Fin.last n))).isLt
        omega
      simp only [doorPair, Fin.val_zero, ↓reduceDIte, hbm']
      refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext hjlast.symm)
      · exact update_update_cancel p.1.1 _ _ hπ0.symm _ _ (by
          apply Fin.ext; dsimp; rw [cyclePerm_symm_zero, Function.update_self]; dsimp; omega)
      · ext x; simp only [Equiv.Perm.coe_mul, comp_apply, Equiv.symm_apply_apply]
  · intro p hp
    rcases hcases p hp with ⟨hj0, hbm⟩ | ⟨hj0, hjn⟩ | ⟨hjlast, hb0⟩
    · intro h
      have hval := congrArg (fun q ↦ q.2.val) h
      simp only [doorPair, hj0, ↓reduceDIte, hbm, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero,
          and_false] at hval
    · intro h
      have hj0' : p.2.val ≠ 0 := Nat.ne_of_gt hj0
      have hperm := congrArg (fun q ↦ q.1.2) h
      simp only [doorPair, hj0', ↓reduceDIte, hjn] at hperm
      have hswap : Equiv.swap (⟨p.2.val - 1, by omega⟩ : Fin (n + 1)) ⟨p.2.val, hjn⟩ = 1 :=
        mul_left_cancel (a := p.1.2) (by simpa using hperm)
      have hfix := congrArg (fun e : Equiv.Perm (Fin (n + 1)) ↦ (e ⟨p.2.val, hjn⟩).val) hswap
      simp only [Equiv.swap_apply_right, Equiv.Perm.coe_one, id_eq] at hfix
      omega
    · intro h
      have hj0' : p.2.val ≠ 0 := by omega
      have hjn' : ¬(p.2.val < n + 1) := by omega
      have hval := congrArg (fun q ↦ q.2.val) h
      simp only [doorPair, hj0', ↓reduceDIte, hjn', hb0, Fin.coe_ofNat_eq_mod, Nat.zero_mod] at hval
      omega

/-- Lift a permutation `π'` of `Fin n` to a permutation of `Fin (n + 1)` sending `0 ↦ Fin.last n`
and `r.succ ↦ (π' r).castSucc`. -/
private def liftTopPerm {n : ℕ} (π' : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  { toFun := Fin.cases (Fin.last n) (fun r ↦ (π' r).castSucc)
    invFun := Fin.lastCases 0 (fun r ↦ (π'.symm r).succ)
    left_inv := fun k ↦ by
      refine Fin.cases ?_ (fun r ↦ ?_) k <;> simp
    right_inv := fun k ↦ by
      refine Fin.lastCases ?_ (fun r ↦ ?_) k <;> simp }

/-- Vertices `k.succ` of the lifted top-boundary simplex agree with `Fin.snoc` of the lower
simplex's vertices with `Fin.last (m + 1)`. -/
private lemma kuhnVertex_liftTop {n m : ℕ} (σ' : KuhnSimplex n m) (k : Fin (n + 1)) :
    kuhnVertex (Fin.snoc (α := fun _ ↦ Fin (m + 1)) σ'.1 (Fin.last m), liftTopPerm σ'.2) k.succ =
      Fin.snoc (α := fun _ ↦ Fin (m + 2)) (kuhnVertex σ' k) (Fin.last (m + 1)) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [kuhnVertex, liftTopPerm, Equiv.coe_fn_symm_mk, Fin.lastCases_last, Fin.val_zero,
      Fin.val_succ, Nat.succ_pos, ↓reduceIte, Fin.snoc_last]
    exact Fin.ext rfl
  · simp only [kuhnVertex, liftTopPerm, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc,
      Fin.val_succ, Nat.add_lt_add_iff_right, Fin.snoc_castSucc]

/-- Restriction of a cubical Sperner coloring on `{0, ..., m + 1}^{n + 1}` to the top face
`x_n = m + 1`. -/
private def restrictTopColor {n m : ℕ} {c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)}
    (hc : IsCubicalSperner c) (y : Fin n → Fin (m + 2)) : Fin (n + 1) :=
  ⟨(c (Fin.snoc (α := fun _ ↦ Fin (m + 2)) y (Fin.last (m + 1)))).val, by
    have hle : c (Fin.snoc (α := fun _ ↦ Fin (m + 2)) y (Fin.last (m + 1))) ≤
        (Fin.last n).castSucc :=
      hc.2 _ (Fin.last n) (by simp only [Fin.snoc_last])
    have : (c (Fin.snoc (α := fun _ ↦ Fin (m + 2)) y (Fin.last (m + 1)))).val ≤ n := hle
    omega⟩

private lemma restrictTopColor_castSucc {n m : ℕ}
    {c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)} (hc : IsCubicalSperner c)
    (y : Fin n → Fin (m + 2)) :
    (restrictTopColor hc y).castSucc =
      c (Fin.snoc (α := fun _ ↦ Fin (m + 2)) y (Fin.last (m + 1))) :=
  Fin.ext rfl

private lemma isCubicalSperner_restrictTopColor {n m : ℕ}
    {c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)} (hc : IsCubicalSperner c) :
    IsCubicalSperner (restrictTopColor hc) := by
  refine ⟨fun y i hy0 heq ↦ ?_, fun y i hym ↦ ?_⟩
  · have hsnoc : Fin.snoc (α := fun _ ↦ Fin (m + 2)) y (Fin.last (m + 1)) i.castSucc = 0 := by
      simpa only [Fin.snoc_castSucc] using hy0
    have hne := hc.1 _ i.castSucc hsnoc
    rw [← restrictTopColor_castSucc hc y, heq] at hne
    exact hne rfl
  · have hsnoc :
        Fin.snoc (α := fun _ ↦ Fin (m + 2)) y (Fin.last (m + 1)) i.castSucc = Fin.last (m + 1) := by
      simpa only [Fin.snoc_castSucc] using hym
    have hle := hc.2 _ i.castSucc hsnoc
    rw [← restrictTopColor_castSucc hc y] at hle
    exact hle

/-- The panchromatic `n`-simplices of `restrictTopColor hc` are in bijection with the top-boundary
doors of `c`. -/
private lemma card_topBoundary_doors_eq {n m : ℕ}
    {c : (Fin (n + 1) → Fin (m + 2)) → Fin (n + 2)} (hc : IsCubicalSperner c) :
    (Finset.univ.filter (fun σ' : KuhnSimplex n m ↦
      IsPanchromatic (restrictTopColor hc) σ')).card =
    (Finset.univ.filter (fun p : KuhnSimplex (n + 1) m × Fin (n + 2) ↦
      IsDoor c p.1 p.2 ∧ IsTopBoundary p)).card := by
  refine Finset.card_bij
    (fun (σ' : KuhnSimplex n m) _ ↦
      ((Fin.snoc (α := fun _ ↦ Fin (m + 1)) σ'.1 (Fin.last m), liftTopPerm σ'.2), 0))
    ?_ ?_ ?_
  · intro σ' hσ'
    have hpan : IsPanchromatic (restrictTopColor hc) σ' := (Finset.mem_filter.1 hσ').2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun col ↦ ?_, rfl, by simp [liftTopPerm], by simp⟩
    obtain ⟨k, hk⟩ := hpan col
    refine ⟨k.succ, Fin.succ_ne_zero k, ?_⟩
    rw [kuhnVertex_liftTop, ← restrictTopColor_castSucc hc, hk]
  · intro σ₁ _ σ₂ _ h
    have hb : Fin.snoc (α := fun _ ↦ Fin (m + 1)) σ₁.1 (Fin.last m) =
        Fin.snoc (α := fun _ ↦ Fin (m + 1)) σ₂.1 (Fin.last m) :=
      congrArg (fun p ↦ p.1.1) h
    have hπ : liftTopPerm σ₁.2 = liftTopPerm σ₂.2 := congrArg (fun p ↦ p.1.2) h
    refine Prod.ext (funext fun i ↦ ?_) (Equiv.ext fun r ↦ ?_)
    · have := congrFun hb i.castSucc
      simpa only [Fin.snoc_castSucc] using this
    · have := congrArg (fun e : Equiv.Perm (Fin (n + 1)) ↦ e r.succ) hπ
      exact Fin.castSucc_injective _ (by simpa [liftTopPerm] using this)
  · intro p hp
    rcases (Finset.mem_filter.1 hp).2 with ⟨hdoor, hj0, hπ0, hbm⟩
    let b' : Fin n → Fin (m + 1) := fun i ↦ p.1.1 i.castSucc
    have hlt_fwd : ∀ r : Fin n, (p.1.2 r.succ).val < n := fun r ↦ by
      have hne : p.1.2 r.succ ≠ Fin.last n := fun h ↦
        Fin.succ_ne_zero r (p.1.2.injective (h.trans hπ0.symm))
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (p.1.2 r.succ).isLt)
        (fun h ↦ hne (Fin.ext h))
    have hpos_bwd : ∀ r : Fin n, 0 < (p.1.2.symm r.castSucc).val := fun r ↦ by
      have hne : p.1.2.symm r.castSucc ≠ 0 := fun h ↦ by
        have := congrArg p.1.2 h
        rw [Equiv.apply_symm_apply, hπ0] at this
        exact Fin.castSucc_ne_last r this
      exact Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h))
    let π' : Equiv.Perm (Fin n) :=
      { toFun := fun r ↦ ⟨(p.1.2 r.succ).val, hlt_fwd r⟩
        invFun := fun r ↦ ⟨(p.1.2.symm r.castSucc).val - 1, by
          have := (p.1.2.symm r.castSucc).isLt; have := hpos_bwd r; omega⟩
        left_inv := fun r ↦ by
          apply Fin.ext
          dsimp only
          have hcast : (⟨(p.1.2 r.succ).val, hlt_fwd r⟩ : Fin n).castSucc = p.1.2 r.succ :=
            Fin.ext rfl
          rw [hcast, Equiv.symm_apply_apply]
          simp only [Fin.val_succ, add_tsub_cancel_right]
        right_inv := fun r ↦ by
          apply Fin.ext
          dsimp only
          have hsucc : (⟨(p.1.2.symm r.castSucc).val - 1, by
              have := (p.1.2.symm r.castSucc).isLt; have := hpos_bwd r; omega⟩ : Fin n).succ =
              p.1.2.symm r.castSucc := by
            apply Fin.ext
            have := hpos_bwd r
            simp only [Fin.succ_mk]; omega
          rw [hsucc, Equiv.apply_symm_apply]
          rfl }
    have hb_eq : Fin.snoc (α := fun _ ↦ Fin (m + 1)) b' (Fin.last m) = p.1.1 := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last, hbm]
      · simp only [Fin.snoc_castSucc, b']
    have hπ_eq : liftTopPerm π' = p.1.2 := by
      ext k
      refine Fin.cases ?_ (fun r ↦ ?_) k
      · simp only [liftTopPerm, Equiv.coe_fn_mk, Fin.cases_zero, Fin.val_last, hπ0]
      · simp only [liftTopPerm, Equiv.coe_fn_mk, Fin.castSucc_mk, Fin.eta, Equiv.symm_mk,
          Fin.succ_mk, Fin.cases_succ, π']
    refine ⟨(b', π'), ?_, Prod.ext (Prod.ext hb_eq hπ_eq) hj0.symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro col
    obtain ⟨k, hkne, hgk⟩ := hdoor col
    have hkne0 : k ≠ 0 := hj0 ▸ hkne
    obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.2 hkne0
    refine ⟨r, Fin.castSucc_injective _ ?_⟩
    rw [restrictTopColor_castSucc, ← kuhnVertex_liftTop (b', π') r, hb_eq, hπ_eq, hgk]

/-- **Kuhn's Cubical Sperner Lemma**: for any `n m : ℕ` and any coloring
`c : (Fin n → Fin (m + 2)) → Fin (n + 1)` satisfying Kuhn's cubical Sperner boundary conditions,
the number of panchromatic Kuhn `n`-simplices in `{0, ..., m + 1}^n` is odd. -/
private theorem odd_card_panchromatic_kuhnSimplex :
    ∀ (n m : ℕ) (c : (Fin n → Fin (m + 2)) → Fin (n + 1)),
      IsCubicalSperner c →
      Odd (Finset.univ.filter (fun σ : KuhnSimplex n m ↦ IsPanchromatic c σ)).card
  | 0, m, c, _ => by
    have huniv : Finset.univ.filter (fun σ : KuhnSimplex 0 m ↦ IsPanchromatic c σ) =
        {(Fin.elim0, 1)} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        exact Prod.ext (funext fun i ↦ i.elim0) (Equiv.ext fun i ↦ i.elim0)
      · rintro rfl col
        refine ⟨0, Fin.ext ?_⟩
        have h1 := (c (kuhnVertex (Fin.elim0, 1) 0)).isLt
        have h2 := col.isLt
        omega
    rw [huniv, Finset.card_singleton]
    exact odd_one
  | n + 1, m, c, hc => by
    let Pan := Finset.univ.filter (fun σ : KuhnSimplex (n + 1) m ↦ IsPanchromatic c σ)
    let Doors := Finset.univ.filter (fun p : KuhnSimplex (n + 1) m × Fin (n + 2) ↦
      IsDoor c p.1 p.2)
    let TopDoors := Finset.univ.filter (fun p : KuhnSimplex (n + 1) m × Fin (n + 2) ↦
      IsDoor c p.1 p.2 ∧ IsTopBoundary p)
    let IntDoors := Finset.univ.filter (fun p : KuhnSimplex (n + 1) m × Fin (n + 2) ↦
      IsDoor c p.1 p.2 ∧ ¬IsTopBoundary p)
    have hDoors_sum : Doors.card =
        ∑ σ : KuhnSimplex (n + 1) m,
          (Finset.univ.filter (fun j : Fin (n + 2) ↦ IsDoor c σ j)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_sigma.2 ⟨Finset.mem_univ p.1,
          Finset.mem_filter.2 ⟨Finset.mem_univ p.2, (Finset.mem_filter.1 hp).2⟩⟩
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂
        simpa only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] using h
      · intro q hq
        exact ⟨(q.1, q.2), Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 (Finset.mem_sigma.1 hq).2).2⟩, rfl⟩
    have hPan_sum : Pan.card =
        ∑ σ : KuhnSimplex (n + 1) m, if IsPanchromatic c σ then 1 else 0 :=
      Finset.card_filter _ _
    have hmod1 : Doors.card % 2 = Pan.card % 2 := by
      rw [hDoors_sum, hPan_sum, Finset.sum_nat_mod, Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [card_doors_mod_two c σ]
      split_ifs <;> rfl
    have hsplit : Doors.card = TopDoors.card + IntDoors.card := by
      have hdisj : Disjoint TopDoors IntDoors := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (Finset.mem_filter.1 hp2).2.2 (Finset.mem_filter.1 hp1).2.2
      have hunion : Doors = TopDoors ∪ IntDoors := by
        ext p
        simp only [Doors, TopDoors, IntDoors, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        tauto
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hint_even : Even IntDoors.card := even_card_interior_doors hc
    have htop_odd : Odd TopDoors.card := by
      rw [← card_topBoundary_doors_eq hc]
      exact odd_card_panchromatic_kuhnSimplex n m (restrictTopColor hc)
        (isCubicalSperner_restrictTopColor hc)
    have hDoors_odd : Odd Doors.card := by
      rw [hsplit]
      exact htop_odd.add_even hint_even
    change Odd Pan.card
    rw [Nat.odd_iff] at hDoors_odd ⊢
    omega

/-- Existence form of Kuhn's cubical Sperner lemma. -/
private lemma exists_panchromatic_kuhnSimplex {n m : ℕ}
    (c : (Fin n → Fin (m + 2)) → Fin (n + 1)) (hc : IsCubicalSperner c) :
    ∃ σ : KuhnSimplex n m, IsPanchromatic c σ := by
  have hodd := odd_card_panchromatic_kuhnSimplex n m c hc
  have hpos : 0 < (Finset.univ.filter (fun σ : KuhnSimplex n m ↦ IsPanchromatic c σ)).card :=
    Nat.pos_of_ne_zero (fun h ↦ by simp only [h, Nat.not_odd_zero] at hodd)
  obtain ⟨σ, hσ⟩ := Finset.card_pos.1 hpos
  exact ⟨σ, (Finset.mem_filter.1 hσ).2⟩

/-- Embed the discrete grid `{0, ..., m + 1}^n` into `[0, 1]^n` by dividing by `m + 1`. -/
private def gridPt {n : ℕ} (m : ℕ) (v : Fin n → Fin (m + 2)) : Fin n → unitInterval :=
  fun i ↦ ⟨(v i : ℝ) / (m + 1 : ℝ), by
    have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hle : (v i : ℝ) ≤ (m + 1 : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.1 (v i).isLt
    exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).2 hle⟩⟩

/-- Any two vertices of the same Kuhn simplex lie within `1 / (m + 1)` in the sup metric on
`Fin n → unitInterval`. -/
private lemma dist_gridPt_kuhnVertex_le {n m : ℕ} (σ : KuhnSimplex n m) (k₁ k₂ : Fin (n + 1)) :
    dist (gridPt m (kuhnVertex σ k₁)) (gridPt m (kuhnVertex σ k₂)) ≤ 1 / (m + 1 : ℝ) := by
  have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  rw [dist_pi_le_iff (div_nonneg zero_le_one hpos.le)]
  intro i
  rw [Subtype.dist_eq, Real.dist_eq]
  simp only [gridPt, kuhnVertex]
  rw [← sub_div, abs_div, abs_of_pos hpos]
  apply div_le_div_of_nonneg_right _ hpos.le
  split_ifs <;> simp

end CubicalSperner

/-- **Lebesgue Covering Dimension lower bound**: the `(n + 1)`-cube `[0, 1]^{n + 1}` does not
have covering dimension `≤ n`. -/
theorem not_dimLE_cube_succ (n : ℕ) :
    ¬ DimLE (Fin (n + 1) → unitInterval) n := by
  classical
  intro hdim
  let d := n + 1
  let U : Fin (d + 1) → Set (Fin d → unitInterval) :=
    Fin.lastCases
      {x | ∀ j : Fin d, (x j : ℝ) < 1}
      (fun i ↦ {x | (0 : ℝ) < (x i : ℝ) ∧ ∀ j : Fin d, j < i → (x j : ℝ) < 1})
  have hUo : ∀ k, IsOpen (U k) := fun k ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [U, Fin.lastCases_last]
      have heq : {x : Fin d → unitInterval | ∀ j : Fin d, (x j : ℝ) < 1} =
          ⋂ j : Fin d, {x : Fin d → unitInterval | (x j : ℝ) < 1} := by
        ext x; simp only [unitInterval.coe_lt_one, mem_ofPred_eq, mem_iInter]
      rw [heq]
      exact isOpen_iInter_of_finite fun j ↦
        isOpen_lt (continuous_subtype_val.comp (continuous_apply j)) continuous_const
    · simp only [U, Fin.lastCases_castSucc]
      have h1 : IsOpen {x : Fin d → unitInterval | (0 : ℝ) < (x i : ℝ)} :=
        isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_apply i))
      have h2 : IsOpen {x : Fin d → unitInterval | ∀ j : Fin d, j < i → (x j : ℝ) < 1} := by
        have heq : {x : Fin d → unitInterval | ∀ j : Fin d, j < i → (x j : ℝ) < 1} =
            ⋂ j : {j : Fin d // j < i}, {x : Fin d → unitInterval | (x j.val : ℝ) < 1} := by
          ext x; simp only [unitInterval.coe_lt_one, mem_ofPred_eq, mem_iInter, Subtype.forall]
        rw [heq]
        exact isOpen_iInter_of_finite fun j ↦
          isOpen_lt (continuous_subtype_val.comp (continuous_apply j.val)) continuous_const
      exact h1.inter h2
  have hUcov : (⋃ k, U k) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    let ones : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ (x j : ℝ) = 1
    by_cases hne : ones.Nonempty
    · let i := ones.min' hne
      refine ⟨i.castSucc, ?_⟩
      simp only [U, Fin.lastCases_castSucc, mem_ofPred_eq]
      have hi1 : (x i : ℝ) = 1 := (Finset.mem_filter.1 (Finset.min'_mem ones hne)).2
      refine ⟨by linarith, fun j hji ↦ ?_⟩
      have hne1 : (x j : ℝ) ≠ 1 := by
        intro hj1
        have hle : i ≤ j := Finset.min'_le ones j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj1⟩)
        exact not_lt_of_ge hle hji
      exact lt_of_le_of_ne (x j).property.2 hne1
    · refine ⟨Fin.last d, ?_⟩
      simp only [U, Fin.lastCases_last, mem_ofPred_eq]
      intro j
      have hne1 : (x j : ℝ) ≠ 1 := fun hj1 ↦
        hne ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj1⟩⟩
      exact lt_of_le_of_ne (x j).property.2 hne1
  have hcov : ⋃₀ range U = univ := by rw [sUnion_range]; exact hUcov
  obtain ⟨V, hVfin, hVo, hVcov, hVU, hord⟩ :=
    hdim (range U) (finite_range _) (by rintro _ ⟨k, rfl⟩; exact hUo k) hcov
  have hchoose (W : V) : ∃ k, W.val ⊆ U k := by
    obtain ⟨_, ⟨k, rfl⟩, h⟩ := hVU W.val W.property
    exact ⟨k, h⟩
  choose idx hidx using hchoose
  obtain ⟨δ, hδpos, hleb⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ hVo
    (fun x _ ↦ hVcov ▸ mem_univ x)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδpos
  have hcol : ∀ v : Fin d → Fin (m + 2),
      ∃ W : V, Metric.ball (gridPt m v) δ ⊆ W.val := by
    intro v
    obtain ⟨W, hW, h⟩ := hleb (gridPt m v) (mem_univ _)
    exact ⟨⟨W, hW⟩, h⟩
  choose covering hcovering using hcol
  let c (v : Fin d → Fin (m + 2)) := idx (covering v)
  have hsperner : IsCubicalSperner c := by
    constructor
    · intro v i hvi heq
      have hmem : gridPt m v ∈ U (c v) := hidx (covering v) (hcovering v (Metric.mem_ball_self hδpos))
      rw [heq] at hmem
      simp only [U, Fin.lastCases_castSucc, mem_ofPred_eq, gridPt, hvi, Fin.val_zero,
        Nat.cast_zero, zero_div, lt_self_iff_false, false_and] at hmem
    · intro v i hvi
      have hmem : gridPt m v ∈ U (c v) := hidx (covering v) (hcovering v (Metric.mem_ball_self hδpos))
      have hone : (gridPt m v i : ℝ) = 1 := by
        have hpos : (m + 1 : ℝ) ≠ 0 := by positivity
        simp only [gridPt, hvi, Fin.val_last, Nat.cast_add, Nat.cast_one, ne_eq, hpos,
            not_false_eq_true, div_self, Icc.mk_one, Icc.coe_one]
      by_contra hgt
      have hlt : i.castSucc < c v := not_le.1 hgt
      refine Fin.lastCases ?_ (fun j ↦ ?_) (c v) hmem hlt
      · intro hmem' _
        simp only [U, Fin.lastCases_last, mem_ofPred_eq] at hmem'
        linarith [hmem' i]
      · intro hmem' hlt'
        simp only [U, Fin.lastCases_castSucc, mem_ofPred_eq] at hmem'
        have hij : i < j := Fin.castSucc_lt_castSucc_iff.1 hlt'
        linarith [hmem'.2 i hij]
  obtain ⟨σ, hσ⟩ := exists_panchromatic_kuhnSimplex c hsperner
  let x₀ : Fin d → unitInterval := gridPt m (kuhnVertex σ 0)
  let Q : Set (Set (Fin d → unitInterval)) := {W ∈ V | x₀ ∈ W}
  have hQfin : Q.Finite := hVfin.subset (fun _ h ↦ h.1)
  let : Fintype Q := hQfin.fintype
  let lab : Q → Fin (d + 1) := fun W ↦ idx ⟨W.val, W.property.1⟩
  have hsurj : Surjective lab := by
    intro col
    obtain ⟨k, hk⟩ := hσ col
    have hdist : dist x₀ (gridPt m (kuhnVertex σ k)) < δ :=
      (dist_gridPt_kuhnVertex_le σ 0 k).trans_lt hm
    let W := covering (kuhnVertex σ k)
    exact ⟨⟨W.val, W.property, hcovering _ hdist⟩, hk⟩
  have hcard := Fintype.card_le_of_surjective _ hsurj
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hcard
  have hle := hord x₀
  change Q.ncard ≤ n + 1 at hle
  omega

theorem not_dimLE_cube (n k : ℕ) (hk : k < n) :
    ¬ DimLE (Fin n → unitInterval) k := by
  intro h
  cases n with
  | zero => omega
  | succ n =>
    apply not_dimLE_cube_succ n
    intro U hU hUo hUcov
    obtain ⟨V, hV, hVo, hVcov, hVU, hcard⟩ := h U hU hUo hUcov
    exact ⟨V, hV, hVo, hVcov, hVU, fun y ↦ (hcard y).trans (by omega)⟩

end MO275492Lower

end

end

-- MO275492TowerStages
section

namespace MO275492.Tower

open Set Topology OMA.S_mo_275492

universe u

noncomputable def family (i : ℕ) :
    letI := origMetric i
    Globe.Family (i+1) (P i) := by
  letI := origMetric i
  exact Chain.family (locOrig i) (lPole_ne_rPole (i+1))
    (fun k => sphereHomeo (stageWidth i k) (stageWidth_pos i k) (stageWidth_le i k) (i+1))
    (fun k => sphereHomeo_lPole _ _ _ _) (fun k => sphereHomeo_rPole _ _ _ _)

theorem family_put (i : ℕ) (k : ℤ) (a : RawSphere (i+1)) :
    letI := origMetric i
    (family i).put k (sphereGlobe (i+1) a) = Chain.inc k a := by
  letI := origMetric i
  letI := locOrig i k
  let e : RawSphere (i+1) ≃ₜ Globe (i+1) :=
    sphereHomeo (stageWidth i k) (stageWidth_pos i k) (stageWidth_le i k) (i+1)
  change Chain.inc k (e.symm (e a)) = Chain.inc k a
  rw [e.symm_apply_apply]

theorem family_step (i : ℕ) (k : ℤ) (x : Globe (i+1)) :
    letI := origMetric i
    letI := origMetric (i+1)
    step i ((family i).put k x) = (family (i+1)).put k (Globe.eqtr x) := by
  letI := origMetric i
  letI := origMetric (i+1)
  obtain ⟨a, rfl⟩ := (sphereGlobe_bijective (i+1)).surjective x
  have h : Globe.eqtr (sphereGlobe (i+1) a) = sphereGlobe (i+2) (level (i+1) a) :=
    (sphereHomeo_level 1 one_pos le_rfl (i+1) a).symm
  rw [family_put, h, family_put, step_inc]

noncomputable def liftFamily (i : ℕ) :
    letI := origMetric i
    Globe.Family (i+1) (ULift.{u} (P i)) := by
  letI := origMetric i
  exact (family i).lift

noncomputable def liftCW (i : ℕ) :
    letI := origMetric i
    CWComplex (univ : Set (ULift.{u} (P i))) := by
  letI := origMetric i
  exact (liftFamily.{u} i).cw

theorem skeleton_data (i : ℕ) :
    letI := origMetric i
    letI := origMetric (i+1)
    letI := liftCW.{u} i
    letI := liftCW.{u} (i+1)
    skeletonInclusion (i+1) (ULift.map (step i) : ULift.{u} (P i) → ULift.{u} (P (i+1))) := by
  letI := origMetric i
  letI := origMetric (i+1)
  exact (liftFamily.{u} i).skeleton_data (liftFamily.{u} (i+1)) (ULift.map (step i))
    (fun k x => congrArg ULift.up (family_step i k x)) (step_embedding i).uliftMap

theorem dim_upper (i : ℕ) (S : Set (ULift.{u} (P i))) :
    letI := origMetric i
    dimLE S (i+1) := by
  letI := origMetric i
  obtain ⟨e, he⟩ := exists_surjective_nat (ℤ × Bool)
  let f (j : ℕ) (x : Fin (i+1) → ℝ) : ULift.{u} (P i) :=
    ULift.up (Chain.inc (e j).1 (param (i+1) (e j).2 x))
  apply MO275492Upper.dimLE_subtype_of_countable_lipschitz (i+1) S
    (fun _ => univ) f (fun _ => 1)
  · intro j
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.mk_one
    intro x y
    change Chain.distance (locOrig i)
      (Chain.inc (l := lPole (i+1)) (r := rPole (i+1)) (e j).1 (param (i+1) (e j).2 x))
      (Chain.inc (e j).1 (param (i+1) (e j).2 y)) ≤ dist x y
    rw [Chain.inc_distance _ (lPole_ne_rPole _)]
    exact param_dist_le (stageWidth i (e j).1) (stageWidth_pos _ _) (stageWidth_le _ _)
      (i+1) (e j).2 x y
  · apply eq_univ_of_forall
    rintro ⟨x⟩
    obtain ⟨k, a, rfl⟩ := Chain.inc_surj_range x
    obtain ⟨b, v, rfl⟩ := param_surj (i+1) a
    obtain ⟨j, hj⟩ := he (k,b)
    exact mem_iUnion.mpr ⟨j, v, mem_univ _, by simp [f, hj]⟩

theorem local_dimension (i : ℕ) :
    letI := origMetric i
    constantLocalDim (ULift.{u} (P i)) (i+1) := by
  letI := origMetric i
  intro x S hS
  refine ⟨dim_upper i S, ?_⟩
  intro k hk hdim
  obtain ⟨D,hD,φ,hφ,hφinj,hφS⟩ := (liftFamily.{u} i).open_chart hS
  exact MO275492Lower.not_dimLE_cube (i+1) k hk
    (MO275492Upper.DimLE.cube_of_open_chart S hD φ hφ hφinj hφS hdim)

theorem stage_data (i : ℕ) :
    letI := origMetric i
    letI := liftCW.{u} i
    stage (i+1) (ULift.{u} (P i)) := by
  letI := origMetric i
  letI := liftCW.{u} i
  have : ProperSpace (P i) := chain_orig_proper i
  let L := liftFamily.{u} i
  refine ⟨inferInstance, ?_, ?_, L.regular, local_dimension.{u} i, L.finite, L.boundary, ?_⟩
  · rintro ⟨x⟩ ⟨y⟩
    obtain ⟨γ, h0, h1, hγ⟩ := chain_orig_geod i x y
    exact ⟨fun t => ULift.up (γ t), congrArg ULift.up h0, congrArg ULift.up h1, hγ⟩
  · intro h
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp h
    apply chain_orig_unbounded i
    exact Metric.isBounded_iff.mpr ⟨C, fun x _ y _ =>
      @hC (ULift.up x) (mem_univ _) (ULift.up y) (mem_univ _)⟩
  · intro r a b
    exact ⟨univ, univ, by simp, by simp, ⟨Homeomorph.refl _⟩⟩


theorem lifted_pieces_compact (i : ℕ) :
    letI := origMetric i
    ∀ K : Set (ULift.{u} (P i)), IsCompact K → ∃ lo hi : ℤ, ∀ x ∈ K,
      ∃ j, lo ≤ j ∧ j ≤ hi ∧ x ∈ range ((liftFamily.{u} i).put j) := by
  letI := origMetric i
  intro K hK
  have hc : IsCompact (ULift.down '' K) := hK.image Homeomorph.ulift.continuous
  obtain ⟨lo, hi, hf⟩ := Chain.compact_in_finite_pieces (locOrig i)
    (lPole_ne_rPole (i+1)) _ hc
  refine ⟨lo, hi, ?_⟩
  rintro ⟨x⟩ hx
  obtain ⟨j, h1, h2, a, ha⟩ := hf x ⟨ULift.up x, hx, rfl⟩
  exact ⟨j, h1, h2, sphereGlobe (i+1) a,
    congrArg ULift.up ((family_put i j a).trans ha)⟩

theorem lower_pi (i : ℕ) :
    letI := origMetric i
    ∀ k < i+1, ∀ y : ULift.{u} (P i), Subsingleton (HomotopyGroup.Pi k _ y) := by
  letI := origMetric i
  let L := liftFamily.{u} i
  let S (j : ℤ) := range (L.put j)
  let poles (j : ℤ) := L.put j (Globe.left (i+1))
  have : CompactSpace (Globe (i+1)) := (Globe.sphereEquiv (i+1)).symm.compactSpace
  have hclosed (j : ℤ) : IsClosed (S j) := (isCompact_range (L.emb j).continuous).isClosed
  exact Connectivity.chain_pi_subsingleton (i+1) S poles hclosed (lifted_pieces_compact.{u} i)
    (fun j => ⟨(L.emb j).toHomeomorph.symm.trans (Globe.sphereEquiv (i+1))⟩)
    (fun j => ⟨_, rfl⟩) (fun j => ⟨_, L.glue j⟩)
    (by
      rintro a b x hab ⟨u, rfl⟩ ⟨v, he⟩
      obtain ⟨h, _, hv⟩ := L.sep hab he.symm
      subst v
      exact ⟨h, he.symm⟩)

theorem connectivity_data (i : ℕ) :
    letI := origMetric (i+1)
    ∀ k ≤ i+1, ∀ y : ULift.{u} (P (i+1)), Subsingleton (HomotopyGroup.Pi k _ y) := by
  letI := origMetric (i+1)
  intro k hk
  exact lower_pi.{u} (i+1) k (by omega)

end MO275492.Tower

end

-- MO275492TowerLimit
section

namespace MO275492.Tower

open Set Filter Topology

noncomputable def U : Type := by
  letI : ∀ i, MetricSpace (P i) := finalMetric
  exact Metric.InductiveLimit (f := step) step_isometry_final

noncomputable instance uMetric : MetricSpace U := by
  letI : ∀ i, MetricSpace (P i) := finalMetric
  change MetricSpace (Metric.InductiveLimit (f := step) step_isometry_final)
  infer_instance

noncomputable def into (i : ℕ) (x : P i) : U := by
  letI : ∀ i, MetricSpace (P i) := finalMetric
  exact Metric.toInductiveLimit (f := step) step_isometry_final i x

theorem into_isometry (i : ℕ) :
    letI := finalMetric i
    Isometry (into i) := by
  letI : ∀ j, MetricSpace (P j) := finalMetric
  exact Metric.toInductiveLimit_isometry (f := step) step_isometry_final i

theorem into_injective (i : ℕ) : Function.Injective (into i) :=
  by
    letI := finalMetric i
    exact (into_isometry i).injective

theorem into_commute (i : ℕ) (x : P i) : into (i+1) (step i x) = into i x := by
  letI : ∀ j, MetricSpace (P j) := finalMetric
  exact congrFun (Metric.toInductiveLimit_commute (f := step) step_isometry_final i) x

theorem into_exhausts (u : U) : ∃ i x, into i x = u := by
  letI : ∀ j, MetricSpace (P j) := finalMetric
  change ∃ i x, Metric.toInductiveLimit (f := step) step_isometry_final i x = u
  induction u using Quotient.inductionOn with
  | h p => exact ⟨p.1, p.2, rfl⟩

theorem into_dist_bound (i : ℕ) {x y : P i}
    (h : max x.index y.index < (i : ℤ)) :
    dist (into i x) (into i y) = Chain.distance (locOrig i) x y := by
  letI := finalMetric i
  rw [(into_isometry i).dist_eq]
  change Chain.distance (locFinal i) x y = Chain.distance (locOrig i) x y
  unfold Chain.distance
  apply tsum_congr
  intro j
  by_cases hj : j < (i : ℤ)
  · have hw : stageWidth i j = finalWidth j := stageWidth_stable i hj
    unfold Chain.componentDist locOrig locFinal
    apply le_antisymm
    · exact sphereData_mono _ _ _ _ (le_of_eq hw.symm) _ _ _
    · exact sphereData_mono _ _ _ _ (le_of_eq hw) _ _ _
  · have hu : x.index < j := (le_max_left _ _).trans_lt (h.trans_le (le_of_not_gt hj))
    have hv : y.index < j := (le_max_right _ _).trans_lt (h.trans_le (le_of_not_gt hj))
    unfold Chain.componentDist
    rw [Chain.proj_index_lt hu, Chain.proj_index_lt hv,
      @dist_self _ (locFinal i j).toPseudoMetricSpace, @dist_self _ (locOrig i j).toPseudoMetricSpace]

theorem into_late (i n : ℕ) (h : i ≤ n) (a : P i) :
    ∃ b : P n, into n b = into i a ∧ b.index = a.index := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨a, rfl, rfl⟩
  | succ j _ ih =>
    obtain ⟨b,hb,hi⟩ := ih
    exact ⟨step j b, (into_commute j b).trans hb, (step_index j b).trans hi⟩

theorem stage_dist_limit (x y : U) :
    ∃ d : ℕ → ℝ,
      (∀ i a b, into i a = x → into i b = y → d i = Chain.distance (locOrig i) a b) ∧
      Tendsto d atTop (𝓝 (dist x y)) := by
  classical
  have matchFn (i : ℕ) :
      ∃ d : ℝ, ∀ a b, into i a = x → into i b = y → d = Chain.distance (locOrig i) a b := by
    by_cases h : ∃ a b, into i a = x ∧ into i b = y
    · obtain ⟨a,b,ha,hb⟩ := h
      refine ⟨Chain.distance (locOrig i) a b, fun a' b' ha' hb' => ?_⟩
      have ea : a = a' := into_injective _ (ha.trans ha'.symm)
      have eb : b = b' := into_injective _ (hb.trans hb'.symm)
      rw [ea,eb]
    · refine ⟨dist x y, fun a b ha hb => ?_⟩
      exact (h ⟨a,b,ha,hb⟩).elim
  choose d hd using matchFn
  refine ⟨d, hd, ?_⟩
  obtain ⟨i,a,ha⟩ := into_exhausts x
  obtain ⟨j,b,hb⟩ := into_exhausts y
  let m := max (max i j) ((max a.index b.index).toNat + 1)
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop m] with n hn
  have hi : i ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hj : j ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  obtain ⟨a',ha',hai⟩ := into_late i n hi a
  obtain ⟨b',hb',hbi⟩ := into_late j n hj b
  have key : max a'.index b'.index < (n : ℤ) := by
    have hN := (le_max_right (max i j) ((max a.index b.index).toNat+1)).trans hn
    have hN' : (((max a.index b.index).toNat : ℕ) : ℤ) + 1 ≤ n := by exact_mod_cast hN
    rw [hai,hbi]
    omega
  calc
    dist x y = dist (into n a') (into n b') := by rw [ha',hb',ha,hb]
    _ = Chain.distance (locOrig n) a' b' := into_dist_bound n key
    _ = d n := (hd n a' b' (ha'.trans ha) (hb'.trans hb)).symm

theorem step_leak (i : ℕ) (x y : P i)
    (hne : Chain.distance (locOrig (i+1)) (step i x) (step i y) ≠ Chain.distance (locOrig i) x y) :
    ∃ γ, @Segment _ (origMetric (i+1)) (step i x) (step i y) γ ∧
      ∃ t, γ t ∉ range (step i) := by
  have hp : x.proj (i : ℤ) ≠ y.proj (i : ℤ) := by
    intro h
    have hh := dist_change_eq i x y
    unfold Chain.componentDist at hh
    rw [step_proj, step_proj, h,
      @dist_self _ (locOrig i (i : ℤ)).toPseudoMetricSpace,
      @dist_self _ (locOrig (i+1) (i : ℤ)).toPseudoMetricSpace,
      sub_self, add_zero] at hh
    exact hne hh.symm
  have hp' : (step i x).proj (i : ℤ) ≠ (step i y).proj (i : ℤ) := by
    rw [step_proj,step_proj]
    exact fun h => hp (level_injective _ h)
  obtain ⟨g,hg,t,ht⟩ := sphereData_level_outside (stageWidth (i+1) i)
    (stageWidth_pos (i+1) i) (stageWidth_le (i+1) i) i
      (x.proj (i : ℤ)) (y.proj (i : ℤ)) hp
  have hg' : @Segment _ (locOrig (i+1) (i : ℤ))
      ((step i x).proj (i : ℤ)) ((step i y).proj (i : ℤ)) g := by
    rw [step_proj,step_proj]; exact hg
  obtain ⟨p,hpS,hpr⟩ := Chain.segment_prescribed (locOrig (i+1)) (lPole_ne_rPole _)
    (locOrig_geod (i+1)) (step i x) (step i y) (i : ℤ) g hg' hp'
  obtain ⟨s, hs⟩ := hpr (mem_range_self t)
  refine ⟨p,hpS,s, ?_⟩
  rintro ⟨a,ha⟩
  have h1 : (step i a).proj (i : ℤ) = g t := by
    rw [ha,hs]
    exact Chain.proj_inc_same (lPole_ne_rPole _) _ _
  rw [step_proj] at h1
  exact ht ⟨a.proj _, h1⟩

end MO275492.Tower

end

-- MO275492ExactLift
section

namespace MO275492.Tower

open Set Filter Topology
open OMA.S_mo_275492

universe u

theorem lifted_quasi (i : ℕ) :
    letI := origMetric i
    letI := origMetric (i+1)
    quasiIsometry (ULift.map.{0,0,u,u} (step i)) := by
  letI := origMetric i
  letI := origMetric (i+1)
  refine ⟨1,2,le_rfl,by norm_num,?_,?_⟩
  · intro a b
    constructor
    · change Chain.distance (locOrig i) a.down b.down / 1 - 2 ≤
        Chain.distance (locOrig (i+1)) (step i a.down) (step i b.down)
      rw [div_one]
      exact dist_change_le_two i _ _
    · change Chain.distance (locOrig (i+1)) (step i a.down) (step i b.down) ≤
        1 * Chain.distance (locOrig i) a.down b.down + 2
      rw [one_mul]
      exact (orig_distance_step_le i _ _).trans (by linarith)
  · intro y
    obtain ⟨x,hx⟩ := step_image_dense_two i y.down
    exact ⟨ULift.up x,hx⟩

theorem lifted_dist_nonexpanding (i : ℕ) :
    letI := origMetric i
    letI := origMetric (i+1)
    ∀ x y : ULift.{u} (P i), dist (ULift.up (step i x.down) : ULift.{u} (P (i+1)))
      (ULift.up (step i y.down)) ≤ dist x y := by
  intro x y
  exact orig_distance_step_le i x.down y.down

theorem lifted_rigid (i : ℕ) :
    letI := origMetric i
    letI := origMetric (i+1)
    rigid (ULift.map.{0,0,u,u} (step i)) := by
  letI := origMetric i
  letI := origMetric (i+1)
  intro S _ _ hdst x hx y hy
  by_contra hne
  have hne' : Chain.distance (locOrig (i+1)) (step i x.down) (step i y.down) ≠
      Chain.distance (locOrig i) x.down y.down := hne
  obtain ⟨γ,hγ,t,ht⟩ := step_leak i x.down y.down hne'
  let γL (t : unitInterval) : ULift.{u} (P (i+1)) := ULift.up (γ t)
  have hseg : segmentFromTo ((ULift.map (step i)) x) ((ULift.map (step i)) y) γL :=
    ⟨congrArg ULift.up hγ.1, congrArg ULift.up hγ.2.1, hγ.2.2⟩
  have hin : γL t ∈ (ULift.map (step i)) '' S :=
    (hdst _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ γL hseg) (mem_range_self t)
  obtain ⟨b,_,hb⟩ := hin
  exact ht ⟨b.down, congrArg ULift.down hb⟩

theorem lifted_metricUnion :
    letI : ∀ i, MetricSpace (P i) := origMetric
    metricUnion (X := fun i => ULift.{u} (P i))
      (fun i => ULift.map.{0,0,u,u} (step i)) (U := ULift.{u} U)
      (fun i => ULift.map.{0,0,u,u} (into i)) := by
  letI : ∀ i, MetricSpace (P i) := origMetric
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a b he
    exact ULift.down_injective (into_injective i (congrArg ULift.down he))
  · intro i a
    exact congrArg ULift.up (into_commute i a.down)
  · apply eq_univ_of_forall
    intro z
    obtain ⟨i,a,ha⟩ := into_exhausts z.down
    exact mem_iUnion.mpr ⟨i, ULift.up a, ULift.down_injective ha⟩
  · intro x y
    obtain ⟨d,hd,hT⟩ := stage_dist_limit x.down y.down
    exact ⟨d, fun i a b ha hb =>
      hd i a.down b.down (congrArg ULift.down ha) (congrArg ULift.down hb), hT⟩

end MO275492.Tower

end

-- MO275492CompletionLift
section

namespace MO275492

open UniformSpace

universe u

theorem piOne_not_subsingleton_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} (e : X ≃ₜ Y)
    (hx : ¬ Subsingleton (HomotopyGroup.Pi 1 X x)) :
    ¬ Subsingleton (HomotopyGroup.Pi 1 Y (e x)) := by
  intro hy
  let f : C(X, Y) := ⟨e, e.continuous⟩
  let g : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  have he : x = g (f x) := (e.symm_apply_apply x).symm
  have hback (a : Path.Homotopic.Quotient x x) : ((a.map f).map g).cast he he = a := by
    refine Quotient.inductionOn a ?_
    intro p
    change (((Path.Homotopic.Quotient.mk p).map f).map g).cast he he =
      Path.Homotopic.Quotient.mk p
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    ext t
    exact e.symm_apply_apply (p t)
  let E := HomotopyGroup.pi1EquivFundamentalGroup (X := Y) (x := e x)
  have hQ : Subsingleton (Path.Homotopic.Quotient (f x) (f x)) := E.subsingleton_congr.mp hy
  let E' := HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)
  have hQx : Subsingleton (Path.Homotopic.Quotient x x) := by
    refine ⟨fun a b => ?_⟩
    have heq := @Subsingleton.elim _ hQ (a.map f) (b.map f)
    have h := congrArg (fun c : Path.Homotopic.Quotient (f x) (f x) => (c.map g).cast he he) heq
    simpa only [hback] using h
  exact hx (E'.subsingleton_congr.mpr hQx)

theorem piOne_not_subsingleton_lift_completion {U : Type*} [MetricSpace U]
    {z : Completion U} (hz : ¬ Subsingleton (HomotopyGroup.Pi 1 (Completion U) z)) :
    ∃ z' : Completion (ULift.{u} U), ¬ Subsingleton
      (HomotopyGroup.Pi 1 (Completion (ULift.{u} U)) z') := by
  let e : U ≃ᵤ ULift.{u} U := (UniformEquiv.ulift U).symm
  let E := (Completion.mapEquiv e).toHomeomorph
  exact ⟨E z, piOne_not_subsingleton_of_homeomorph E hz⟩

end MO275492

end

-- MO275492TowerSummary
section

namespace MO275492.Tower

open OMA.S_mo_275492 Set Topology UniformSpace

universe u

theorem tower_summary
    (hπ : ∃ z : Completion U, ¬ Subsingleton (HomotopyGroup.Pi 1 (Completion U) z)) :
    ¬ (∀ (X : ℕ → Type u) [∀ i, MetricSpace (X i)] [∀ i, CWComplex (univ : Set (X i))]
      (f : ∀ i, X i → X (i + 1)) (V : Type u) [MetricSpace V] (j : ∀ i, X i → V),
      (∀ i, stage (i + 1) (X i)) →
      (∀ i, nextStage (i + 1) (f i)) →
      metricUnion f j → weaklyContractible (Completion V)) := by
  intro h
  let X : ℕ → Type u := fun i => ULift.{u} (P i)
  let m : ∀ i, MetricSpace (X i) := fun i => by
    let := origMetric i
    exact inferInstanceAs (MetricSpace (ULift.{u} (P i)))
  letI : ∀ i, MetricSpace (X i) := m
  letI : ∀ i, CWComplex (univ : Set (X i)) := liftCW.{u}
  let f : ∀ i, X i → X (i+1) := fun i => ULift.map (step i)
  let j : ∀ i, X i → ULift.{u} U := fun i => ULift.map (into i)
  have hStage : ∀ i, stage (i+1) (X i) := stage_data.{u}
  have hNext (i : ℕ) : nextStage (i+1) (f i) :=
    ⟨skeleton_data.{u} i, connectivity_data.{u} i, lifted_dist_nonexpanding.{u} i,
      lifted_quasi.{u} i, lifted_rigid.{u} i⟩
  have hUnion : metricUnion f j := lifted_metricUnion.{u}
  have hc := h X f (ULift.{u} U) j hStage hNext hUnion
  obtain ⟨z, hz⟩ := hπ
  obtain ⟨z', hz'⟩ := piOne_not_subsingleton_lift_completion.{u} hz
  exact hz' (hc.2 1 z')

end MO275492.Tower

end

-- MO275492Height
section

namespace MO275492.Susp

variable {A : Type}

/-- Extend a height detector through a signed unit suspension. -/
noncomputable def extendHeight (a₀ : A) (h : A → ℝ) (x : Susp A) : ℝ :=
  max (h (x.base a₀)) |x.height|

theorem abs_height_le_one (x : Susp A) : |x.height| ≤ 1 :=
  abs_le.mpr ⟨by linarith [x.height_nonneg_succ], x.height_le_one⟩

theorem extendHeight_nonneg (a₀ : A) (h : A → ℝ) (x : Susp A) :
    0 ≤ extendHeight a₀ h x :=
  (abs_nonneg _).trans (le_max_right _ _)

theorem extendHeight_le_one (a₀ : A) (h : A → ℝ) (hh : ∀ a, h a ≤ 1) (x : Susp A) :
    extendHeight a₀ h x ≤ 1 :=
  max_le (hh _) (abs_height_le_one _)

theorem extendHeight_ge_base (a₀ : A) (h : A → ℝ) (x : Susp A) :
    h (x.base a₀) ≤ extendHeight a₀ h x :=
  le_max_left _ _

theorem extendHeight_ge_abs (a₀ : A) (h : A → ℝ) (x : Susp A) :
    |x.height| ≤ extendHeight a₀ h x :=
  le_max_right _ _

theorem extendHeight_eq_eqtr (a₀ : A) (h : A → ℝ) (a : A) (ha : 0 ≤ h a) :
    extendHeight a₀ h (eqtr a) = h a := by
  simp [extendHeight, eqtr, base, height, max_eq_left ha]

theorem extendHeight_north (a₀ : A) (h : A → ℝ) (hh : h a₀ ≤ 1) :
    extendHeight a₀ h north = 1 := by
  simp [extendHeight, base, height, max_eq_right hh]

theorem extendHeight_south (a₀ : A) (h : A → ℝ) (hh : h a₀ ≤ 1) :
    extendHeight a₀ h south = 1 := by
  simp [extendHeight, base, height, max_eq_right hh]

variable [MetricSpace A]

theorem abs_sub_extendHeight_le_rho (a₀ : A) (h : A → ℝ) (hh : ∀ a, h a ≤ 1)
    (hLip : ∀ a b, |h a - h b| ≤ dist a b) (x y : Susp A) :
    |extendHeight a₀ h x - extendHeight a₀ h y| ≤ rho a₀ 1 x y := by
  have hdir (z w : Susp A) :
      extendHeight a₀ h z - extendHeight a₀ h w ≤ direct a₀ 1 z w := by
    have hh' := (abs_le.mp (hLip (z.base a₀) (w.base a₀))).2
    have hha := hh'.trans (show
        dist (z.base a₀) (w.base a₀) ≤ direct a₀ 1 z w from le_max_left _ _)
    have hz : |z.height| - |w.height| ≤ |z.height - w.height| := by
      have ht := abs_sub_le z.height w.height 0
      simp only [sub_zero] at ht
      linarith
    have hhb := hz.trans (show |z.height - w.height| ≤ direct a₀ 1 z w from
      by simpa only [direct, one_mul] using
        le_max_right (dist (z.base a₀) (w.base a₀)) |z.height - w.height|)
    unfold extendHeight
    apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith [le_max_left (h (w.base a₀)) |w.height|]
    · linarith [le_max_right (h (w.base a₀)) |w.height|]
  have hx := extendHeight_le_one a₀ h hh x
  have hy := extendHeight_le_one a₀ h hh y
  have hax := extendHeight_ge_abs a₀ h x
  have hay := extendHeight_ge_abs a₀ h y
  unfold rho
  refine le_min (abs_le.mpr ⟨?_, hdir x y⟩) (le_min (abs_le.mpr ⟨?_, ?_⟩)
    (abs_le.mpr ⟨?_, ?_⟩))
  · linarith [hdir y x, direct_comm a₀ 1 x y]
  · simp only [up, one_mul]
    linarith [le_abs_self x.height, y.height_le_one]
  · simp only [up, one_mul]
    linarith [le_abs_self y.height, x.height_le_one]
  · simp only [down, one_mul]
    linarith [neg_le_abs x.height, y.height_nonneg_succ]
  · simp only [down, one_mul]
    linarith [neg_le_abs y.height, x.height_nonneg_succ]

theorem lipschitz_extendHeight (a₀ : A) (h : A → ℝ) (hh : ∀ a, h a ≤ 1)
    (hLip : LipschitzWith 1 h) (hdiam : ∀ a b : A, dist a b ≤ 2 * (1 : ℝ)) :
    letI := metric a₀ 1 zero_lt_one hdiam
    LipschitzWith 1 (extendHeight a₀ h) := by
  letI := metric a₀ 1 zero_lt_one hdiam
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |extendHeight a₀ h x - extendHeight a₀ h y| ≤ (1 : ℝ) * rho a₀ 1 x y
  rw [one_mul]
  apply abs_sub_extendHeight_le_rho a₀ h hh _ x y
  intro a b
  simpa [Real.dist_eq] using hLip.dist_le_mul a b

/-- A distance controlled by the base and by one stays controlled on the half-height part. -/
theorem le_rho_of_abs_height_le_half (a₀ : A) {x y : Susp A} {d : ℝ}
    (hx : |x.height| ≤ 1 / 2) (hy : |y.height| ≤ 1 / 2)
    (hdBase : d ≤ dist (x.base a₀) (y.base a₀)) (hdOne : d ≤ 1) :
    d ≤ rho a₀ 1 x y := by
  unfold rho
  refine le_min (hdBase.trans (le_max_left _ _)) (le_min ?_ ?_)
  · simp only [up, one_mul]
    linarith [(abs_le.mp hx).2, (abs_le.mp hy).2]
  · simp only [down, one_mul]
    linarith [(abs_le.mp hx).1, (abs_le.mp hy).1]

/-- The low part projects to the low part of the base. A further low projection of
diameter at most one remains nonexpanding when lifted through the suspension. -/
theorem dist_forget_on_low (a₀ : A) (h : A → ℝ) {B : Type*} [MetricSpace B]
    (f : {a : A // h a ≤ 1 / 2} → B)
    (hLip : ∀ a b, dist (f a) (f b) ≤ dist a.val b.val)
    (hdiam : ∀ a b, dist (f a) (f b) ≤ 1)
    {x y : Susp A} (hx : extendHeight a₀ h x ≤ 1 / 2)
    (hy : extendHeight a₀ h y ≤ 1 / 2) :
    dist (f ⟨x.base a₀, (extendHeight_ge_base a₀ h x).trans hx⟩)
      (f ⟨y.base a₀, (extendHeight_ge_base a₀ h y).trans hy⟩) ≤ rho a₀ 1 x y :=
  le_rho_of_abs_height_le_half a₀
    ((extendHeight_ge_abs a₀ h x).trans hx) ((extendHeight_ge_abs a₀ h y).trans hy)
    (hLip _ _) (hdiam _ _)

end MO275492.Susp

end

-- MO275492BaseCircle
section

namespace MO275492.BaseCircle

open Set Topology
open Susp

noncomputable def turns (b : Bool) (s : ℝ) : ℝ :=
  if b then 1 / 2 - s / 4 else s / 4

noncomputable def rotation (x : ℝ) : Circle := Circle.exp (2 * Real.pi * x)

theorem rotation_add_one (x : ℝ) : rotation (x + 1) = rotation x := by
  unfold rotation
  rw [show 2 * Real.pi * (x+1) = 2 * Real.pi * x + 2 * Real.pi by ring]
  exact Circle.exp_add_two_pi _

noncomputable def angular (x : Susp Bool) : Circle :=
  rotation (turns (x.base false) x.height)

theorem angular_q (b : Bool) (s : Set.Icc (-1 : ℝ) 1) :
    angular (q b s) = rotation (turns b s) := by
  by_cases hs₁ : (s : ℝ) = -1
  · have eq : q b s = south := height_eq_south ((height_q b s).trans hs₁)
    rw [eq, hs₁]
    cases b
    · rfl
    · change rotation (turns false (-1)) = rotation (turns true (-1))
      rw [show turns true (-1) = turns false (-1) + 1 by norm_num [turns]]
      exact (rotation_add_one _).symm
  · by_cases hs₂ : (s : ℝ) = 1
    · have eq : q b s = north := height_eq_north ((height_q b s).trans hs₂)
      rw [eq, hs₂]
      cases b
      · rfl
      · change rotation (turns false 1) = rotation (turns true 1)
        norm_num [turns]
    · simp [angular, q, hs₁, hs₂, base, height]

theorem angular_eqtr_false : angular (eqtr false) = 1 := by
  unfold angular rotation
  simp [eqtr, turns, height, base]

section Metric

variable [MetricSpace Bool]

theorem continuous_angular {R : ℝ} (hR : 0 < R)
    (hd : ∀ a b : Bool, dist a b ≤ 2 * R) :
    let := metric false R hR hd
    Continuous angular := by
  let := metric false R hR hd
  let : TopologicalSpace Bool := (inferInstance : MetricSpace Bool).toUniformSpace.toTopologicalSpace
  let F : Bool × Set.Icc (-1 : ℝ) 1 → Susp Bool := fun p => q p.1 p.2
  have hF : Continuous F := (lipschitz_q false hR hd).continuous
  have hQuot : IsQuotientMap F := hF.isClosedMap.isQuotientMap hF q_surjective
  apply hQuot.continuous_iff.mpr
  have h1 : Continuous (fun b : Bool => if b then (1/2 : ℝ) else 0) :=
    continuous_of_discreteTopology
  have h2 : Continuous (fun b : Bool => if b then (-1 : ℝ) else 1) :=
    continuous_of_discreteTopology
  have hx : Continuous (fun p : Bool × Set.Icc (-1 : ℝ) 1 => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hC := (h1.comp continuous_fst).add (((h2.comp continuous_fst).mul hx).div_const 4)
  have eql : (angular ∘ F) = fun p : Bool × Set.Icc (-1 : ℝ) 1 =>
      rotation ((if p.1 then 1/2 else 0) + ((if p.1 then -1 else 1) * (p.2 : ℝ)) / 4) := by
    funext p
    obtain ⟨b,s⟩ := p
    rw [Function.comp_apply, show F (b, s) = q b s from rfl, angular_q]
    apply congrArg rotation
    cases b <;> simp [turns] <;> try ring
  rw [eql]
  exact Circle.exp.continuous.comp (continuous_const.mul hC)

end Metric

/-- Height of an upward two-edge traversal at constant parameter speed. -/
noncomputable def arcHeight (t : unitInterval) : Set.Icc (-1 : ℝ) 1 :=
  ⟨1 - |2 * (t : ℝ) - 1|, by
    have h : |2 * (t : ℝ) - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
    constructor <;> linarith [abs_nonneg (2 * (t : ℝ) - 1)]⟩

theorem val_arcHeight_left (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    (arcHeight t : ℝ) = 2 * (t : ℝ) := by
  change 1 - |2 * (t : ℝ) - 1| = _
  rw [abs_of_nonpos (by linarith)]
  ring

theorem val_arcHeight_right (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) :
    (arcHeight t : ℝ) = 2 - 2 * (t : ℝ) := by
  change 1 - |2 * (t : ℝ) - 1| = _
  rw [abs_of_nonneg (by linarith)]
  ring

noncomputable def northArc (a b : Bool) (t : unitInterval) : Susp Bool :=
  q (if (t : ℝ) ≤ 1/2 then a else b) (arcHeight t)

theorem northArc_zero (a b : Bool) : northArc a b 0 = eqtr a := by
  norm_num [northArc, arcHeight, q, eqtr]

theorem northArc_one (a b : Bool) : northArc a b 1 = eqtr b := by
  norm_num [northArc, arcHeight, q, eqtr]

noncomputable def southArc (a b : Bool) (t : unitInterval) : Susp Bool :=
  flip (northArc a b t)

theorem flip_eqtr (a : Bool) : flip (eqtr a) = eqtr a := by
  have h : (⟨-(0 : ℝ), by constructor <;> norm_num⟩ : Set.Ioo (-1 : ℝ) 1) =
      ⟨0, by constructor <;> norm_num⟩ := Subtype.ext (show -(0 : ℝ) = 0 from neg_zero)
  exact congrArg (Susp.mid a) h

theorem southArc_zero (a b : Bool) : southArc a b 0 = eqtr a := by
  rw [southArc, northArc_zero, flip_eqtr]

theorem southArc_one (a b : Bool) : southArc a b 1 = eqtr b := by
  rw [southArc, northArc_one, flip_eqtr]

theorem flip_q (b : Bool) (s : Set.Icc (-1 : ℝ) 1) :
    flip (q b s) = q b ⟨-(s : ℝ), by constructor <;> linarith [s.property.1,s.property.2]⟩ := by
  by_cases h1 : (s : ℝ) = -1
  · norm_num [q, h1, Susp.flip]
  · by_cases h2 : (s : ℝ) = 1
    · norm_num [q, h2, Susp.flip]
    · have hn1 : -(s : ℝ) ≠ -1 := by intro h; exact h2 (by linarith)
      have hn2 : -(s : ℝ) ≠ 1 := by intro h; exact h1 (by linarith)
      simp [q, h1, h2, hn1, hn2, Susp.flip]

theorem angular_northArc (t : unitInterval) :
    angular (northArc false true t) = rotation ((t : ℝ) / 2) := by
  unfold northArc
  rw [angular_q]
  split_ifs with h
  · rw [val_arcHeight_left t h]
    congr 1
    simp [turns]
    ring
  · rw [val_arcHeight_right t (le_of_lt (not_le.mp h))]
    congr 1
    simp [turns]
    ring

theorem angular_southArc (t : unitInterval) :
    angular (southArc true false t) = rotation ((1 + (t : ℝ)) / 2) := by
  unfold southArc northArc
  rw [flip_q, angular_q]
  change rotation (turns (if (t : ℝ) ≤ 1/2 then true else false) (-(arcHeight t : ℝ))) = _
  split_ifs with h
  · rw [val_arcHeight_left t h]
    congr 1
    simp [turns]
    ring
  · rw [val_arcHeight_right t (le_of_lt (not_le.mp h))]
    rw [← show turns false (-(2 - 2 * (t : ℝ))) + 1 = (1 + (t : ℝ)) / 2 by simp [turns]; ring]
    exact (rotation_add_one _).symm

section Metric

variable [MetricSpace Bool]

theorem northArc_le {R : ℝ} (hR : 0 ≤ R) (a b : Bool) (s t : unitInterval) :
    rho false R (northArc a b s) (northArc a b t) ≤ dist s t * (2 * R) := by
  have aux (s t : unitInterval) (hst : (s : ℝ) ≤ t) :
      rho false R (northArc a b s) (northArc a b t) ≤ dist s t * (2 * R) := by
    have hd : dist s t = (t : ℝ) - s := by
      change |(s : ℝ) - t| = _
      rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    rw [hd]
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · by_cases ht : (t : ℝ) ≤ 1 / 2
      · have hQ := rho_q_le false hR a a (arcHeight s) (arcHeight t)
        simp only [northArc, if_pos hs, if_pos ht]
        refine hQ.trans ?_
        rw [val_arcHeight_left s hs, val_arcHeight_left t ht,
          abs_of_nonpos (by linarith : 2 * (s : ℝ) - 2 * (t : ℝ) ≤ 0), dist_self,
          max_eq_right (mul_nonneg hR (by linarith))]
        ring_nf; exact le_rfl
      · have hTip := rho_north_le_direct_tip false (northArc a b s) (northArc a b t) (R := R)
        refine hTip.trans ?_
        simp only [up, northArc, height_q, val_arcHeight_left s hs,
          val_arcHeight_right t (le_of_lt (not_le.mp ht))]
        ring_nf; exact le_rfl
    · have ht : ¬ (t : ℝ) ≤ 1 / 2 := fun h => hs (hst.trans h)
      have hQ := rho_q_le false hR b b (arcHeight s) (arcHeight t)
      simp only [northArc, if_neg hs, if_neg ht]
      refine hQ.trans ?_
      rw [val_arcHeight_right s (le_of_lt (not_le.mp hs)),
        val_arcHeight_right t (le_of_lt (not_le.mp ht)),
        abs_of_nonneg (by linarith : 0 ≤ (2 - 2 * (s : ℝ)) - (2 - 2 * (t : ℝ))),
        dist_self, max_eq_right (mul_nonneg hR (by linarith))]
      ring_nf; exact le_rfl
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · exact aux s t hst
  · rw [rho_comm, dist_comm s]
    exact aux t s hts

theorem northArc_segment {R : ℝ} (hR : 0 < R)
    (hd : ∀ a b : Bool, dist a b ≤ 2 * R) (a b : Bool) (hab : dist a b = 2 * R) :
    let := metric false R hR hd
    Segment (eqtr a) (eqtr b) (northArc a b) := by
  let := metric false R hR hd
  apply Segment.of_le (northArc_zero a b) (northArc_one a b)
  intro s t
  change rho false R (northArc a b s) (northArc a b t) ≤
    dist s t * rho false R (eqtr a) (eqtr b)
  rw [rho_eqtr false hd, hab]
  exact northArc_le hR.le a b s t

theorem southArc_segment {R : ℝ} (hR : 0 < R)
    (hd : ∀ a b : Bool, dist a b ≤ 2 * R) (a b : Bool) (hab : dist a b = 2 * R) :
    let := metric false R hR hd
    Segment (eqtr a) (eqtr b) (southArc a b) := by
  let := metric false R hR hd
  apply Segment.of_le (southArc_zero a b) (southArc_one a b)
  intro s t
  change rho false R (flip (northArc a b s)) (flip (northArc a b t)) ≤
    dist s t * rho false R (eqtr a) (eqtr b)
  rw [rho_flip, rho_eqtr false hd, hab]
  exact northArc_le hR.le a b s t

end Metric
end MO275492.BaseCircle

end

-- MO275492SphereSensor
section

namespace MO275492

/-- A point of the original circle has zero detector value; each higher suspension adds
the absolute outer coordinate. -/
noncomputable def detector : (d : ℕ) → RawSphere (d+1) → ℝ
  | 0 => fun _ => 0
  | d+1 => Susp.extendHeight (lPole (d+1)) (detector d)

theorem detector_nonneg (d : ℕ) (x : RawSphere (d+1)) : 0 ≤ detector d x := by
  cases d with
  | zero => exact le_rfl
  | succ d => exact Susp.extendHeight_nonneg _ _ x

theorem detector_le_one (d : ℕ) (x : RawSphere (d+1)) : detector d x ≤ 1 := by
  induction d with
  | zero => exact zero_le_one
  | succ d ih => exact Susp.extendHeight_le_one _ _ ih x

@[simp] theorem detector_level (d : ℕ) (x : RawSphere (d+1)) :
    detector (d+1) (level (d+1) x) = detector d x :=
  Susp.extendHeight_eq_eqtr _ _ _ (detector_nonneg _ _)

@[simp] theorem detector_left (d : ℕ) : detector d (lPole (d+1)) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => exact (detector_level _ _).trans ih

@[simp] theorem detector_right (d : ℕ) : detector d (rPole (d+1)) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => exact (detector_level _ _).trans ih

theorem detector_lip (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (d : ℕ) :
    letI := (sphereData w hw hw1 (d+1)).met
    LipschitzWith 1 (detector d) := by
  induction d with
  | zero =>
    let := (sphereData w hw hw1 1).met
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (0 : ℝ) 0 ≤ _
    rw [dist_self]
    positivity
  | succ d ih =>
    let := (sphereData w hw hw1 (d+1)).met
    rw [sphereData]
    exact Susp.lipschitz_extendHeight (lPole (d+1)) (detector d)
      (detector_le_one d) ih (sphereData w hw hw1 (d+1)).diam

/-- The pole-to-pole distance is the diameter in the base circle metric. -/
theorem sphereData_one_diam (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1)
    (a b : RawSphere 1) :
    @dist _ (sphereData w hw hw1 1).met.toDist a b ≤ w := by
  let := (sphereData w hw hw1 0).met
  rw [sphereData]
  change Susp.rho (lPole 0) (radius w 0) a b ≤ w
  refine (min_le_left _ _).trans ((Susp.direct_le_twice _ _ (radius_pos hw 0).le
    (sphereData w hw hw1 0).diam a b).trans_eq ?_)
  simp [radius]
  ring

/-- Forget all non-base suspension heights on the closed half-height part. -/
noncomputable def lowForget : (d : ℕ) →
    {x : RawSphere (d+1) // detector d x ≤ 1/2} → RawSphere 1
  | 0, x => x.1
  | d+1, x =>
      lowForget d ⟨x.1.base (lPole (d+1)),
        (Susp.extendHeight_ge_base _ _ x.1).trans x.2⟩

@[simp] theorem lowForget_level (d : ℕ) (x : RawSphere (d+1)) (hx : detector d x ≤ 1/2) :
    lowForget (d+1) ⟨level (d+1) x, by simpa only [detector_level] using hx⟩ =
      lowForget d ⟨x, hx⟩ := rfl

@[simp] theorem lowForget_left (d : ℕ) (hx : detector d (lPole (d+1)) ≤ 1/2) :
    lowForget d ⟨lPole (d+1), hx⟩ = lPole 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change lowForget d ⟨lPole (d+1), _⟩ = _
    exact ih _

@[simp] theorem lowForget_right (d : ℕ) (hx : detector d (rPole (d+1)) ≤ 1/2) :
    lowForget d ⟨rPole (d+1), hx⟩ = rPole 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change lowForget d ⟨rPole (d+1), _⟩ = _
    exact ih _

theorem lowForget_nonexpanding (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1)
    (d : ℕ) (x y : {x : RawSphere (d+1) // detector d x ≤ 1/2}) :
    @dist _ (sphereData w hw hw1 1).met.toDist (lowForget d x) (lowForget d y) ≤
      @dist _ (sphereData w hw hw1 (d+1)).met.toDist x.1 y.1 := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    let md := (sphereData w hw hw1 (d+1)).met
    let mb := (sphereData w hw hw1 1).met
    let := md
    have hF := @Susp.dist_forget_on_low (RawSphere (d+1)) md (lPole (d+1)) (detector d)
      (RawSphere 1) mb (lowForget d) ih
      (fun a b => (sphereData_one_diam w hw hw1 _ _).trans hw1) x.1 y.1 x.2 y.2
    conv_rhs => rw [sphereData]
    exact hF

theorem sphereData_one_angular_cont (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) :
    @Continuous (RawSphere 1) Circle (sphereData w hw hw1 1).met.toUniformSpace.toTopologicalSpace
      inferInstance BaseCircle.angular := by
  let : MetricSpace Bool := (sphereData w hw hw1 0).met
  rw [sphereData]
  exact BaseCircle.continuous_angular (radius_pos hw 0) (sphereData w hw hw1 0).diam

theorem sphereData_one_north_segment (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) :
    @Segment _ (sphereData w hw hw1 1).met
      (lPole 1) (rPole 1) (BaseCircle.northArc false true) := by
  let : MetricSpace Bool := (sphereData w hw hw1 0).met
  have h : dist false true = 2 * radius w 0 := by
    have h0 : dist false true = w := (sphereData w hw hw1 0).endpointDist
    rw [h0]
    simp [radius]
    ring
  rw [sphereData]
  exact BaseCircle.northArc_segment (radius_pos hw 0)
    (sphereData w hw hw1 0).diam false true h

theorem sphereData_one_south_segment (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) :
    @Segment _ (sphereData w hw hw1 1).met
      (rPole 1) (lPole 1) (BaseCircle.southArc true false) := by
  let : MetricSpace Bool := (sphereData w hw hw1 0).met
  have h : dist true false = 2 * radius w 0 := by
    rw [dist_comm]
    have h0 : dist false true = w := (sphereData w hw hw1 0).endpointDist
    rw [h0]
    simp [radius]
    ring
  rw [sphereData]
  exact BaseCircle.southArc_segment (radius_pos hw 0)
    (sphereData w hw hw1 0).diam true false h

end MO275492

end

-- MO275492LimitMaps
section

namespace MO275492.LimitMaps

open Set Function
open Metric

universe u v
variable {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {f : ∀ n, X n → X (n+1)}
variable (I : ∀ n, Isometry (f n))

theorem exists_stage (z : InductiveLimit I) :
    ∃ p : Σ n, X n, toInductiveLimit I p.1 p.2 = z := by
  rcases z with ⟨i,x⟩
  exact ⟨⟨i,x⟩, rfl⟩

theorem toLimit_leRec {i j : ℕ} (h : i ≤ j) (x : X i) :
    toInductiveLimit I j (Nat.leRecOn h (f _) x) = toInductiveLimit I i x := by
  induction j with
  | zero =>
    have e : i = 0 := Nat.eq_zero_of_le_zero h
    subst i
    rw [Nat.leRecOn_self]
  | succ j ih =>
    by_cases hi : i ≤ j
    · rw [Nat.leRecOn_succ hi]
      change (toInductiveLimit I (j+1) ∘ f j) (Nat.leRecOn hi (f _) x) = _
      rw [toInductiveLimit_commute I, ih hi]
    · have e : i = j + 1 := by omega
      subst i
      rw [Nat.leRecOn_self]

theorem dist_toLimit_leRec {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) (x : X i) (y : X j) :
    dist (toInductiveLimit I i x) (toInductiveLimit I j y) =
      dist (Nat.leRecOn hi (f _) x : X k) (Nat.leRecOn hj (f _) y : X k) := by
  change inductiveLimitDist f ⟨i,x⟩ ⟨j,y⟩ = _
  exact inductiveLimitDist_eq_dist I ⟨i,x⟩ ⟨j,y⟩ k hi hj

variable (S : Set (InductiveLimit I))

def stageIn (n : ℕ) : Set (X n) := toInductiveLimit I n ⁻¹' S

def stepIn (n : ℕ) (x : stageIn I S n) : stageIn I S (n+1) :=
  ⟨f n x.val, by
    change (toInductiveLimit I (n+1) ∘ f n) x.val ∈ S
    rw [toInductiveLimit_commute I]
    exact x.property⟩

def stageTo (n : ℕ) (x : stageIn I S n) : S :=
  ⟨toInductiveLimit I n x.val, x.property⟩

def liftStage {i j : ℕ} (h : i ≤ j) (x : stageIn I S i) : stageIn I S j :=
  ⟨Nat.leRecOn h (f _) x.val, by
    change toInductiveLimit I j (Nat.leRecOn h (f _) x.val) ∈ S
    rw [toLimit_leRec I]
    exact x.property⟩

theorem liftStage_self {i : ℕ} (x : stageIn I S i) :
    liftStage I S (le_refl i) x = x := by
  apply Subtype.ext
  exact Nat.leRecOn_self _

theorem liftStage_succ {i j : ℕ} (h : i ≤ j) (x : stageIn I S i) :
    liftStage I S (h.trans (Nat.le_succ j)) x = stepIn I S j (liftStage I S h x) := by
  apply Subtype.ext
  exact Nat.leRecOn_succ h _

theorem stageTo_liftStage {i j : ℕ} (h : i ≤ j) (x : stageIn I S i) :
    stageTo I S j (liftStage I S h x) = stageTo I S i x :=
  Subtype.ext (toLimit_leRec I h x.val)

theorem dist_stageTo_liftStage {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (x : stageIn I S i) (y : stageIn I S j) :
    dist (stageTo I S i x) (stageTo I S j y) =
      dist (liftStage I S hi x) (liftStage I S hj y) :=
  dist_toLimit_leRec I hi hj x.val y.val

theorem exists_stageIn (z : S) :
    ∃ p : Σ n, stageIn I S n, stageTo I S p.1 p.2 = z := by
  obtain ⟨⟨i,x⟩, hi⟩ := exists_stage I z.val
  refine ⟨⟨i,⟨x,?_⟩⟩, Subtype.ext hi⟩
  change toInductiveLimit I i x ∈ S
  rw [hi]
  exact z.property

variable {B : Type v} [MetricSpace B]

omit [MetricSpace B] in
theorem map_liftStage (g : ∀ n, stageIn I S n → B)
    (hg : ∀ n x, g (n+1) (stepIn I S n x) = g n x)
    {i j : ℕ} (h : i ≤ j) (x : stageIn I S i) :
    g j (liftStage I S h x) = g i x := by
  induction j with
  | zero =>
    have e : i = 0 := Nat.eq_zero_of_le_zero h
    subst i
    rw [liftStage_self]
  | succ j ih =>
    by_cases hi : i ≤ j
    · rw [liftStage_succ I S hi, hg, ih hi]
    · have e : i = j + 1 := by omega
      subst i
      rw [liftStage_self]

/-- Two representatives can be tested in a common stage; a common Lipschitz constant passes
to the inductive-limit subset. The target need not be complete at this step. -/
theorem dist_map_stageTo_le (g : ∀ n, stageIn I S n → B)
    (hg : ∀ n x, g (n+1) (stepIn I S n x) = g n x)
    {L : NNReal} (hLip : ∀ n, LipschitzWith L (g n))
    {i j : ℕ} (x : stageIn I S i) (y : stageIn I S j) :
    dist (g i x) (g j y) ≤ L * dist (stageTo I S i x) (stageTo I S j y) := by
  let k := max i j
  have hi : i ≤ k := le_max_left _ _
  have hj : j ≤ k := le_max_right _ _
  rw [dist_stageTo_liftStage I S hi hj, ← map_liftStage I S g hg hi x,
    ← map_liftStage I S g hg hj y]
  exact (hLip k).dist_le_mul _ _

noncomputable def descendOn (g : ∀ n, stageIn I S n → B) (z : S) : B :=
  let p := Classical.choose (exists_stageIn I S z)
  g p.1 p.2

theorem descendOn_stageTo (g : ∀ n, stageIn I S n → B)
    (hg : ∀ n x, g (n+1) (stepIn I S n x) = g n x)
    {L : NNReal} (hLip : ∀ n, LipschitzWith L (g n)) (i : ℕ) (x : stageIn I S i) :
    descendOn I S g (stageTo I S i x) = g i x := by
  let z := stageTo I S i x
  let p := Classical.choose (exists_stageIn I S z)
  have hp : stageTo I S p.1 p.2 = z := Classical.choose_spec (exists_stageIn I S z)
  have h := dist_map_stageTo_le I S g hg hLip p.2 x
  rw [hp, show stageTo I S i x = z from rfl, dist_self, mul_zero] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

theorem lipschitz_descendOn (g : ∀ n, stageIn I S n → B)
    (hg : ∀ n x, g (n+1) (stepIn I S n x) = g n x)
    {L : NNReal} (hLip : ∀ n, LipschitzWith L (g n)) :
    LipschitzWith L (descendOn I S g) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  obtain ⟨⟨i,x⟩, rfl⟩ := exists_stageIn I S a
  obtain ⟨⟨j,y⟩, rfl⟩ := exists_stageIn I S b
  rw [descendOn_stageTo I S g hg hLip, descendOn_stageTo I S g hg hLip]
  exact dist_map_stageTo_le I S g hg hLip x y

/-- Descent on the full limit is the same construction with every stage-point admitted. -/
noncomputable def descend (g : ∀ n, X n → B) (z : InductiveLimit I) : B :=
  descendOn I univ (fun n x => g n x.val) ⟨z, mem_univ _⟩

theorem descend_toInductiveLimit (g : ∀ n, X n → B)
    (hg : ∀ n x, g (n+1) (f n x) = g n x)
    {L : NNReal} (hLip : ∀ n, LipschitzWith L (g n)) (i : ℕ) (x : X i) :
    descend I g (toInductiveLimit I i x) = g i x := by
  have hg' (n : ℕ) : LipschitzWith L (fun x : stageIn I univ n => g n x.val) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (hLip n).dist_le_mul x.val y.val
  exact descendOn_stageTo I univ (fun n x => g n x.val) (fun n x => hg n x.val)
    hg' i ⟨x, mem_univ _⟩

theorem lipschitz_descend (g : ∀ n, X n → B)
    (hg : ∀ n x, g (n+1) (f n x) = g n x)
    {L : NNReal} (hLip : ∀ n, LipschitzWith L (g n)) :
    LipschitzWith L (descend I g) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have hg' (n : ℕ) : LipschitzWith L (fun x : stageIn I univ n => g n x.val) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (hLip n).dist_le_mul x.val y.val
  exact (lipschitz_descendOn I univ (fun n x => g n x.val) (fun n x => hg n x.val)
    hg').dist_le_mul ⟨a, mem_univ _⟩ ⟨b, mem_univ _⟩

end MO275492.LimitMaps

end

-- MO275492TowerSensor
section

namespace MO275492.Tower

open Set

/-- Only the designated sphere's suspension height is recorded. Other spheres project
to one of its marked equatorial poles and have detector value zero. -/
noncomputable def stageDetector (k : ℤ) (i : ℕ) (x : P i) : ℝ :=
  detector i (x.proj k)

theorem stageDetector_comm (k : ℤ) (i : ℕ) (x : P i) :
    stageDetector k (i+1) (step i x) = stageDetector k i x := by
  simp only [stageDetector, step_proj, detector_level]

theorem stageDetector_lip (k : ℤ) (i : ℕ) :
    letI := finalMetric i
    LipschitzWith 1 (stageDetector k i) := by
  let := finalMetric i
  let := locFinal i k
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  change dist (detector i (x.proj k)) (detector i (y.proj k)) ≤
    Chain.distance (locFinal i) x y
  refine le_trans ?_ (Chain.component_le_distance (locFinal i) k x y)
  have hd := (detector_lip (finalWidth k) (finalWidth_pos k) (finalWidth_le k) i).dist_le_mul
    (x.proj k) (y.proj k)
  change _ ≤ @dist _ (sphereData (finalWidth k) (finalWidth_pos k) (finalWidth_le k) (i+1)).met.toDist
    (x.proj k) (y.proj k)
  simpa only [NNReal.coe_one, one_mul] using hd

noncomputable def limitDetector (k : ℤ) : U → ℝ := by
  letI : ∀ i, MetricSpace (P i) := finalMetric
  exact LimitMaps.descend (f := step) step_isometry_final (stageDetector k)

@[simp] theorem limitDetector_into (k : ℤ) (i : ℕ) (x : P i) :
    limitDetector k (into i x) = stageDetector k i x := by
  let : ∀ i, MetricSpace (P i) := finalMetric
  exact LimitMaps.descend_toInductiveLimit (f := step) step_isometry_final _ (stageDetector_comm k)
    (stageDetector_lip k) i x

theorem limitDetector_lip (k : ℤ) : LipschitzWith 1 (limitDetector k) := by
  let : ∀ i, MetricSpace (P i) := finalMetric
  exact LimitMaps.lipschitz_descend (f := step) step_isometry_final _ (stageDetector_comm k)
    (stageDetector_lip k)

theorem limitDetector_nonneg (k : ℤ) (z : U) : 0 ≤ limitDetector k z := by
  obtain ⟨i, x, rfl⟩ := into_exhausts z
  rw [limitDetector_into]
  exact detector_nonneg _ _

theorem limitDetector_le_one (k : ℤ) (z : U) : limitDetector k z ≤ 1 := by
  obtain ⟨i, x, rfl⟩ := into_exhausts z
  rw [limitDetector_into]
  exact detector_le_one _ _

@[simp] theorem limitDetector_into_zero (k : ℤ) (x : P 0) :
    limitDetector k (into 0 x) = 0 := by
  rw [limitDetector_into]
  rfl

theorem eq_index_of_stageDetector_pos (k : ℤ) (i : ℕ) (x : P i)
    (h : 0 < stageDetector k i x) : k = x.index := by
  rcases lt_trichotomy k x.index with hk | hk | hk
  · rw [stageDetector, Chain.proj_lt_index hk, detector_right] at h
    exact (lt_irrefl _ h).elim
  · exact hk
  · rw [stageDetector, Chain.proj_index_lt hk, detector_left] at h
    exact (lt_irrefl _ h).elim

theorem limitDetector_disjoint {k j : ℤ} (hkj : k ≠ j) (x : U)
    (hk : 0 < limitDetector k x) : limitDetector j x = 0 := by
  obtain ⟨i, a, rfl⟩ := into_exhausts x
  rw [limitDetector_into] at hk ⊢
  apply le_antisymm _ (detector_nonneg _ _)
  by_contra! hj
  exact hkj ((eq_index_of_stageDetector_pos k i a hk).trans
    (eq_index_of_stageDetector_pos j i a hj).symm)

def lowSet (k : ℤ) : Set U := {z | limitDetector k z ≤ 1/2}

def stageLow (k : ℤ) (i : ℕ) : Set (P i) := into i ⁻¹' lowSet k

theorem stageLow_of_zero (k : ℤ) (x : P 0) : x ∈ stageLow k 0 := by
  change limitDetector k (into 0 x) ≤ 1/2
  rw [limitDetector_into_zero]
  norm_num

noncomputable abbrev circleMetric (k : ℤ) : MetricSpace (RawSphere 1) :=
  (sphereData (finalWidth k) (finalWidth_pos k) (finalWidth_le k) 1).met

noncomputable def stageProjection (k : ℤ) (i : ℕ) (x : stageLow k i) : RawSphere 1 :=
  lowForget i ⟨x.val.proj k, by
    have hx : limitDetector k (into i x.val) ≤ 1/2 := x.property
    simpa only [limitDetector_into, stageDetector] using hx⟩

theorem stageProjection_lip (k : ℤ) (i : ℕ) :
    letI := finalMetric i
    letI := circleMetric k
    LipschitzWith 1 (stageProjection k i) := by
  let := finalMetric i
  let := circleMetric k
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  have hF := lowForget_nonexpanding (finalWidth k) (finalWidth_pos k) (finalWidth_le k) i
    ⟨x.val.proj k, by
      have hx : limitDetector k (into i x.val) ≤ 1/2 := x.property
      simpa only [limitDetector_into, stageDetector] using hx⟩
    ⟨y.val.proj k, by
      have hy : limitDetector k (into i y.val) ≤ 1/2 := y.property
      simpa only [limitDetector_into, stageDetector] using hy⟩
  exact hF.trans (Chain.component_le_distance (locFinal i) k x.val y.val)

theorem stageProjection_comm (k : ℤ) (i : ℕ) (x : stageLow k i)
    (hx : step i x.val ∈ stageLow k (i+1)) :
    stageProjection k (i+1) ⟨step i x.val, hx⟩ = stageProjection k i x := by
  let h : detector i (x.val.proj k) ≤ 1/2 := by
    have h' : limitDetector k (into i x.val) ≤ 1/2 := x.property
    simpa only [limitDetector_into, stageDetector] using h'
  unfold stageProjection
  -- All certification terms are propositions, so only the projected coordinates matter.
  have hh : ∀ (a : RawSphere (i+2)) (ha : detector (i+1) a ≤ 1/2),
      a = level (i+1) (x.val.proj k) →
      lowForget (i+1) ⟨a, ha⟩ = lowForget i ⟨x.val.proj k, h⟩ := by
    intro a ha eq
    subst a
    exact lowForget_level _ _ h
  exact hh _ _ (step_proj i k x.val)

noncomputable def limitProjection (k : ℤ) : lowSet k → RawSphere 1 := by
  letI : ∀ i, MetricSpace (P i) := finalMetric
  letI := circleMetric k
  exact LimitMaps.descendOn (f := step) step_isometry_final (lowSet k) (stageProjection k)

theorem limitProjection_into (k : ℤ) (i : ℕ) (x : stageLow k i) :
    limitProjection k ⟨into i x.val, x.property⟩ = stageProjection k i x := by
  let : ∀ i, MetricSpace (P i) := finalMetric
  let := circleMetric k
  exact LimitMaps.descendOn_stageTo (f := step) step_isometry_final (lowSet k) _
    (fun n z => stageProjection_comm k n z _) (stageProjection_lip k) i x

theorem limitProjection_lip (k : ℤ) :
    letI := circleMetric k
    LipschitzWith 1 (limitProjection k) := by
  let : ∀ i, MetricSpace (P i) := finalMetric
  let := circleMetric k
  exact LimitMaps.lipschitz_descendOn (f := step) step_isometry_final (lowSet k) _
    (fun n z => stageProjection_comm k n z _) (stageProjection_lip k)

@[simp] theorem limitProjection_into_zero (k : ℤ) (x : P 0) :
    limitProjection k ⟨into 0 x, stageLow_of_zero k x⟩ = x.proj k := by
  exact limitProjection_into k 0 ⟨x, stageLow_of_zero k x⟩

@[simp] theorem limitDetector_into_inc_zero (k j : ℤ) (a : RawSphere 1) :
    limitDetector k (into 0 (Chain.inc j a)) = 0 :=
  limitDetector_into_zero _ _

theorem limitProjection_into_inc_zero (k j : ℤ) (a : RawSphere 1) :
    limitProjection k ⟨into 0 (Chain.inc j a), stageLow_of_zero k _⟩ =
      if j < k then lPole 1 else if k < j then rPole 1 else a := by
  rw [limitProjection_into_zero]
  rcases lt_trichotomy j k with h | h | h
  · rw [if_pos h, Chain.proj_inc_right h]
  · subst j
    simp [Chain.proj_inc_same (lPole_ne_rPole 1)]
  · rw [if_neg (not_lt_of_ge h.le), if_pos h, Chain.proj_inc_left h]

theorem circleMetric_compact (k : ℤ) : @CompactSpace (RawSphere 1)
    (circleMetric k).toUniformSpace.toTopologicalSpace :=
  (sphereData (finalWidth k) (finalWidth_pos k) (finalWidth_le k) 1).compact

theorem circleMetric_complete (k : ℤ) : @CompleteSpace (RawSphere 1)
    (circleMetric k).toUniformSpace := by
  let : MetricSpace (RawSphere 1) := circleMetric k
  let : CompactSpace (RawSphere 1) := circleMetric_compact k
  infer_instance

theorem circleMetric_angular_cont (k : ℤ) :
    @Continuous (RawSphere 1) Circle (circleMetric k).toUniformSpace.toTopologicalSpace
      inferInstance BaseCircle.angular :=
  sphereData_one_angular_cont (finalWidth k) (finalWidth_pos k) (finalWidth_le k)

end MO275492.Tower

end

-- MO275492ChainLoop
section

namespace MO275492

open Set Metric Filter Topology
open scoped unitInterval

noncomputable def dyadicStart (k : ℕ) : ℝ := 1 - (1 / 2 : ℝ)^k

noncomputable def dyadicWidth (k : ℕ) : ℝ := (1 / 2 : ℝ)^(k+1)

theorem dyadicStart_zero : dyadicStart 0 = 0 := by simp [dyadicStart]

theorem dyadicWidth_pos (k : ℕ) : 0 < dyadicWidth k := by unfold dyadicWidth; positivity

theorem dyadicStart_succ (k : ℕ) : dyadicStart (k + 1) = dyadicStart k + dyadicWidth k := by
  unfold dyadicStart dyadicWidth
  rw [pow_succ]
  ring

theorem dyadicStart_nonneg (k : ℕ) : 0 ≤ dyadicStart k := by
  unfold dyadicStart
  exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

theorem dyadicStart_lt_one (k : ℕ) : dyadicStart k < 1 := by
  unfold dyadicStart
  have h : 0 < (1 / 2 : ℝ)^k := by positivity
  linarith

theorem dyadicStart_tendsto : Tendsto dyadicStart atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => (1 / 2 : ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold dyadicStart
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h

noncomputable def dyadicSlot (k : ℕ) (s : I) : I :=
  ⟨dyadicStart k + (s : ℝ) * dyadicWidth k,
    add_nonneg (dyadicStart_nonneg _) (mul_nonneg s.2.1 (dyadicWidth_pos _).le),
    (calc
      _ ≤ dyadicStart k + dyadicWidth k :=
        add_le_add le_rfl (mul_le_of_le_one_left (dyadicWidth_pos _).le s.2.2)
      _ = dyadicStart (k + 1) := (dyadicStart_succ k).symm
      _ ≤ 1 := (dyadicStart_lt_one _).le)⟩

theorem dyadicSlot_lt_one (k : ℕ) (s : I) : (dyadicSlot k s : ℝ) < 1 := by
  change dyadicStart k + (s : ℝ) * dyadicWidth k < 1
  linarith [mul_le_of_le_one_left (dyadicWidth_pos k).le s.2.2,
    dyadicStart_succ k, dyadicStart_lt_one (k + 1)]

theorem exists_dyadicSlot (t : I) (ht : (t : ℝ) < 1) : ∃ k s, dyadicSlot k s = t := by
  classical
  have he : ∃ N, (t : ℝ) < dyadicStart N :=
    ((dyadicStart_tendsto.eventually (eventually_gt_nhds ht))).exists
  have hN := Nat.find_spec he
  have hNpos : 0 < Nat.find he := by
    by_contra! h
    rw [show Nat.find he = 0 by omega, dyadicStart_zero] at hN
    exact not_lt_of_ge t.2.1 hN
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
  have hlt : (t : ℝ) < dyadicStart (k + 1) := by simpa only [hk] using hN
  have hge : dyadicStart k ≤ (t : ℝ) := le_of_not_gt (Nat.find_min he (by omega))
  obtain ⟨s, hs⟩ := Segment.reach (D := dyadicWidth k) (d := (t : ℝ) - dyadicStart k)
    (by linarith) (by linarith [dyadicStart_succ k])
  refine ⟨k, s, Subtype.ext ?_⟩
  change dyadicStart k + (s : ℝ) * dyadicWidth k = t.val
  linarith

theorem dyadicSlot_zero_tendsto : Tendsto (fun k => dyadicSlot k 0) atTop (𝓝 1) := by
  apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  simpa [dyadicSlot, Function.comp_def] using dyadicStart_tendsto

namespace Chain

variable {A : Type} {l r : A}

private theorem ray_inc_left (j : ℤ) : inc (l := l) (r := r) j l = vertex j := by
  classical
  simp [inc]

private theorem ray_inc_right (hlr : l ≠ r) (j : ℤ) : inc (l := l) (r := r) j r = vertex (j + 1) := by
  classical
  simp [inc, hlr.symm]

private theorem ray_vertex_dist (m : ℤ → MetricSpace A) (hlr : l ≠ r)
    (width : ∀ k : ℕ, @dist A (m (k : ℤ)).toDist l r = dyadicWidth k) (k : ℕ) :
    distance m (vertex (0 : ℤ) : Chain A l r) (vertex (k : ℤ)) = dyadicStart k := by
  induction k with
  | zero => simp [distance_self, dyadicStart_zero]
  | succ k ih =>
    have hs : distance m (vertex (k : ℤ) : Chain A l r) (vertex (↑(k + 1) : ℤ)) =
        dyadicWidth k := by
      have h := inc_distance m hlr (k : ℤ) l r
      rw [ray_inc_left, ray_inc_right hlr, width k] at h
      simpa only [Nat.cast_add, Nat.cast_one] using h
    rw [dyadicStart_succ, ← ih, ← hs]
    cases k with
    | zero => simp [distance_self]
    | succ k =>
      exact distance_split_vertex m _ _ _ (by change (0 : ℤ) < ↑(k + 1); omega)
        (by change (↑(k + 1) : ℤ) ≤ ↑(k + 1 + 1); omega)

private theorem ray_arc_dist (m : ℤ → MetricSpace A) (hlr : l ≠ r)
    (width : ∀ k : ℕ, @dist A (m (k : ℤ)).toDist l r = dyadicWidth k)
    (a : ℕ → I → A) (ha : ∀ k : ℕ, @Segment A (m (k : ℤ)) l r (a k)) (k : ℕ) (s : I) :
    distance m (vertex (0 : ℤ) : Chain A l r) (inc (k : ℤ) (a k s)) =
      (dyadicSlot k s : ℝ) := by
  have hh : distance m (vertex (k : ℤ) : Chain A l r) (inc (k : ℤ) (a k s)) =
      (s : ℝ) * dyadicWidth k := by
    rw [← ray_inc_left (r := r), inc_distance m hlr]
    have h := (ha k).2.2 0 s
    rw [(ha k).1, width k] at h
    change _ = |0 - (s : ℝ)| * _ at h
    rwa [zero_sub, abs_neg, abs_of_nonneg s.2.1] at h
  change distance m _ _ = dyadicStart k + (s : ℝ) * dyadicWidth k
  rw [← ray_vertex_dist m hlr width k, ← hh]
  cases k with
  | zero => simp [distance_self]
  | succ k =>
    exact distance_split_vertex m _ _ _ (by change (0 : ℤ) < ↑(k + 1); omega)
      (by rcases index_inc (l := l) (r := r) (↑(k + 1)) (a (k + 1) s) with h | h <;> omega)

private theorem ray_prefix (m : ℤ → MetricSpace A) (hlr : l ≠ r)
    (a : ℕ → I → A) (ha : ∀ k : ℕ, @Segment A (m (k : ℤ)) l r (a k)) (K : ℕ) :
    let := metric m hlr
    ∃ g : I → Chain A l r, Segment (vertex 0) (vertex (K : ℤ)) g ∧
      ∀ j : ℕ, j < K → range (inc (j : ℤ) ∘ a j) ⊆ range g := by
  let := metric m hlr
  induction K with
  | zero =>
    refine ⟨fun _ => vertex 0, ⟨rfl, rfl, by simp⟩, ?_⟩
    intro j hj
    omega
  | succ K ih =>
    obtain ⟨g, hg, hprev⟩ := ih
    have h := segment_inc m hlr (K : ℤ) (ha K)
    rw [ray_inc_left, ray_inc_right hlr, ← Nat.cast_one (R := ℤ), ← Nat.cast_add] at h
    have he : distance m (vertex 0 : Chain A l r) (vertex (↑(K + 1) : ℤ)) =
        distance (l := l) (r := r) m (vertex 0) (vertex (K : ℤ)) +
          distance (l := l) (r := r) m (vertex (K : ℤ)) (vertex (↑(K + 1) : ℤ)) := by
      cases K with
      | zero => simp [distance_self]
      | succ K =>
        exact distance_split_vertex m _ _ _ (by change (0 : ℤ) < ↑(K + 1); omega)
          (by change (↑(K + 1) : ℤ) ≤ ↑(K + 1 + 1); omega)
    obtain ⟨p, hp, hgp, hap⟩ := hg.join h he
    refine ⟨p, hp, fun j hj => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact (hprev j hj').trans hgp
    · exact hap

private theorem ray_arc_pair_dist (m : ℤ → MetricSpace A) (hlr : l ≠ r)
    (width : ∀ k : ℕ, @dist A (m (k : ℤ)).toDist l r = dyadicWidth k)
    (a : ℕ → I → A) (ha : ∀ k : ℕ, @Segment A (m (k : ℤ)) l r (a k)) (j k : ℕ) (s t : I) :
    distance m (inc (l := l) (r := r) (j : ℤ) (a j s)) (inc (k : ℤ) (a k t)) =
      dist (dyadicSlot j s) (dyadicSlot k t) := by
  let := metric m hlr
  let K := max j k + 1
  obtain ⟨g, hg, hprev⟩ := ray_prefix m hlr a ha K
  have hj : j < K := (le_max_left _ _).trans_lt (Nat.lt_succ_self _)
  have hk : k < K := (le_max_right _ _).trans_lt (Nat.lt_succ_self _)
  obtain ⟨u, hu⟩ := hprev j hj ⟨s, rfl⟩
  obtain ⟨v, hv⟩ := hprev k hk ⟨t, rfl⟩
  simp only [Function.comp_apply] at hu hv
  have hheight (w : I) :
      dist (vertex 0 : Chain A l r) (g w) =
        (w : ℝ) * dist (vertex 0 : Chain A l r) (vertex (K : ℤ)) := by
    have hh := hg.2.2 0 w
    rw [hg.1] at hh
    change _ = |0 - (w : ℝ)| * _ at hh
    rwa [zero_sub, abs_neg, abs_of_nonneg w.2.1] at hh
  have hjs := ray_arc_dist m hlr width a ha j s
  have hkt := ray_arc_dist m hlr width a ha k t
  change dist (inc (l := l) (r := r) (j : ℤ) (a j s)) (inc (k : ℤ) (a k t)) = _
  rw [← hu, ← hv]
  -- Match the prescribed arc points, then use their distances from the common source.
  rw [hg.2.2, Segment.rescale_dist _ _ dist_nonneg, ← hheight u, ← hheight v]
  rw [hu, hv]
  change |distance (l := l) (r := r) m (vertex 0) (inc (j : ℤ) (a j s)) -
    distance (l := l) (r := r) m (vertex 0) (inc (k : ℤ) (a k t))| = _
  rw [hjs, hkt]
  rfl

theorem exists_isometric_ray {X : Type} [MetricSpace X] [CompleteSpace X]
    (m : ℤ → MetricSpace A) (hlr : l ≠ r)
    (width : ∀ k : ℕ, @dist A (m (k : ℤ)).toDist l r = dyadicWidth k)
    (a : ℕ → I → A) (ha : ∀ k : ℕ, @Segment A (m (k : ℤ)) l r (a k))
    (e : Chain A l r → X) (he : let := metric m hlr; Isometry e) :
    ∃ f : I → X, Isometry f ∧ ∀ k s, f (dyadicSlot k s) = e (inc (k : ℤ) (a k s)) := by
  classical
  let := metric m hlr
  let S : Set I := {t | (t : ℝ) < 1}
  have hIm : Subtype.val '' S = Ico (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2.1, hz⟩
    · intro hx
      exact ⟨⟨x, hx.1, hx.2.le⟩, hx.2, rfl⟩
  have hd : Dense S := by
    intro t
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, hIm, closure_Ico zero_ne_one]
    exact t.2
  have hex (t : S) : ∃ (k : ℕ) (s : I), dyadicSlot k s = t.val := exists_dyadicSlot _ t.2
  choose ind par hpar using hex
  let f₀ (t : S) : X := e (inc (ind t : ℤ) (a (ind t) (par t)))
  have hf₀ (t u : S) : dist (f₀ t) (f₀ u) = dist t u := by
    dsimp only [f₀]
    rw [he.dist_eq]
    change distance m _ _ = _
    rw [ray_arc_pair_dist m hlr width a ha, hpar, hpar]
    rfl
  have hi₀ : Isometry f₀ := Isometry.of_dist_eq hf₀
  let f := hd.extend f₀
  have hf : Continuous f := (hd.uniformContinuous_extend hi₀.uniformContinuous).continuous
  have hfe (t : S) : f t = f₀ t := hd.extend_of_ind hi₀.uniformContinuous t
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro t u
    have eqf : (fun p : I × I => dist (f p.1) (f p.2)) = fun p : I × I => dist p.1 p.2 := by
      apply (hd.denseRange_val.prodMap hd.denseRange_val).equalizer
        ((hf.comp continuous_fst).dist (hf.comp continuous_snd)) continuous_dist
      funext x
      change dist (f x.1) (f x.2) = _
      rw [hfe, hfe, hf₀]
      rfl
    exact congrFun eqf (t, u)
  refine ⟨f, hi, fun k s => ?_⟩
  let t : S := ⟨dyadicSlot k s, dyadicSlot_lt_one _ _⟩
  change f t = _
  rw [hfe]
  apply dist_le_zero.mp
  dsimp only [f₀]
  rw [he.dist_eq]
  change distance m _ _ ≤ 0
  rw [ray_arc_pair_dist m hlr width a ha, hpar]
  exact le_of_eq (dist_self _)

end Chain
noncomputable def loopForwardTime (t : I) : I :=
  ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩

noncomputable def loopReturnTime (t : I) : I :=
  ⟨1 - (t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩

theorem loop_forward_point {X : Type} [TopologicalSpace X] {x y : X}
    (p q : Path x y) (t : I) :
    (p.trans q.symm) (loopForwardTime t) = p t := by
  rw [Path.trans_apply, dif_pos (by change (t : ℝ) / 2 ≤ 1 / 2; linarith [t.2.2])]
  congr 1
  apply Subtype.ext
  change 2 * ((t : ℝ) / 2) = (t : ℝ)
  ring

theorem loop_return_point {X : Type} [TopologicalSpace X] {x y : X}
    (p q : Path x y) (t : I) :
    (p.trans q.symm) (loopReturnTime t) = q t := by
  rw [Path.trans_apply]
  split
  · rename_i ht
    change (1 - (t : ℝ) / 2) ≤ 1 / 2 at ht
    have h1 : t = 1 := Subtype.ext (by change (t : ℝ) = 1; linarith [t.2.2])
    subst t
    calc
      _ = p 1 := congrArg p (Subtype.ext (by norm_num [loopReturnTime]))
      _ = q 1 := p.target.trans q.target.symm
  · change q (unitInterval.symm _) = q t
    apply congrArg q
    apply Subtype.ext
    change 1 - (2 * (1 - (t : ℝ) / 2) - 1) = (t : ℝ)
    ring

theorem exists_chain_loop {X : Type} [MetricSpace X] [CompleteSpace X]
    {A : Type} {l r : A} (m : ℤ → MetricSpace A) (hlr : l ≠ r)
    (width : ∀ k : ℕ, @dist A (m (k : ℤ)).toDist l r = dyadicWidth k)
    (a b : ℕ → I → A)
    (ha : ∀ k : ℕ, @Segment A (m (k : ℤ)) l r (a k))
    (hb : ∀ k : ℕ, @Segment A (m (k : ℤ)) l r (b k))
    (e : Chain A l r → X) (he : let := Chain.metric m hlr; Isometry e) :
    ∃ loop : Path (e (Chain.vertex 0)) (e (Chain.vertex 0)),
      (∀ k s, loop (loopForwardTime (dyadicSlot k s)) = e (Chain.inc (k : ℤ) (a k s))) ∧
      (∀ k s, loop (loopReturnTime (dyadicSlot k s)) = e (Chain.inc (k : ℤ) (b k s))) := by
  obtain ⟨f, hf, hp⟩ := Chain.exists_isometric_ray m hlr width a ha e he
  obtain ⟨g, hg, hq⟩ := Chain.exists_isometric_ray m hlr width b hb e he
  have first (k : ℕ) : f (dyadicSlot k 0) = e (Chain.vertex (k : ℤ)) := by
    rw [hp, (ha k).1, Chain.ray_inc_left]
  have second (k : ℕ) : g (dyadicSlot k 0) = e (Chain.vertex (k : ℤ)) := by
    rw [hq, (hb k).1, Chain.ray_inc_left]
  have h₀ : dyadicSlot 0 0 = 0 := Subtype.ext (by simp [dyadicSlot, dyadicStart_zero])
  have hf0 : f 0 = e (Chain.vertex 0) := by simpa [h₀] using first 0
  have hg0 : g 0 = e (Chain.vertex 0) := by simpa [h₀] using second 0
  have hend : f 1 = g 1 := by
    have heq (k : ℕ) : f (dyadicSlot k 0) = g (dyadicSlot k 0) := (first k).trans (second k).symm
    have hlast : Tendsto (fun k => f (dyadicSlot k 0)) atTop (𝓝 (f 1)) :=
      (hf.continuous.tendsto 1).comp dyadicSlot_zero_tendsto
    have hlast' : Tendsto (fun k => g (dyadicSlot k 0)) atTop (𝓝 (g 1)) :=
      (hg.continuous.tendsto 1).comp dyadicSlot_zero_tendsto
    simp_rw [← heq] at hlast'
    exact tendsto_nhds_unique hlast hlast'
  let p : Path (e (Chain.vertex 0)) (f 1) := ⟨⟨f, hf.continuous⟩, hf0, rfl⟩
  let q : Path (e (Chain.vertex 0)) (f 1) := ⟨⟨g, hg.continuous⟩, hg0, hend.symm⟩
  exact ⟨p.trans q.symm, fun k s => (loop_forward_point p q _).trans (hp k s),
    fun k s => (loop_return_point p q _).trans (hq k s)⟩

end MO275492

end

-- MO275492Winding
section

namespace MO275492.Winding

open Set
open scoped unitInterval

/- The principal angle has a globally continuous substitute on the circle that agrees
   with it on the right half-plane. All sampled ratios lie in that half-plane. -/
private noncomputable def phase (z : Circle) : ℝ := Real.arcsin ((z : ℂ).im)

private theorem continuous_phase : Continuous phase :=
  Real.continuous_arcsin.comp (Complex.continuous_im.comp continuous_subtype_val)

private theorem phase_div_eq_arg (u v : Circle) (hv : dist u v < 1) :
    phase (u / v) = Complex.arg ((u / v : Circle) : ℂ) := by
  have hd : ‖((u / v : Circle) : ℂ) - 1‖ = dist u v := by
    change ‖((u / v : Circle) : ℂ) - 1‖ = dist (u : ℂ) (v : ℂ)
    rw [Circle.coe_div, div_sub_one v.coe_ne_zero, norm_div, v.norm_coe, div_one, dist_eq_norm]
  have hab := Complex.abs_re_le_norm (((u / v : Circle) : ℂ) - 1)
  have hh := (neg_abs_le (((u / v : Circle) : ℂ) - 1).re)
  rw [hd] at hab
  simp only [Complex.sub_re, Complex.one_re] at hab hh
  have hp : 0 ≤ ((u / v : Circle) : ℂ).re := by linarith
  rw [Complex.arg_of_re_nonneg hp, (u / v).norm_coe, div_one]
  rfl

private noncomputable def mesh (n i : ℕ) : unitInterval :=
  ⟨min ((i : ℝ) / ((n : ℝ) + 1)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

private theorem mesh_val {n i : ℕ} (hi : i ≤ n + 1) :
    (mesh n i : ℝ) = (i : ℝ) / ((n : ℝ) + 1) := by
  change min _ 1 = _
  apply min_eq_left
  apply (div_le_iff₀ (show (0:ℝ) < (n:ℝ) + 1 by positivity)).2
  simpa using (show (i:ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast hi)

private theorem mesh_zero (n : ℕ) : mesh n 0 = 0 := by
  apply Subtype.ext
  rw [mesh_val (Nat.zero_le _)]
  simp

private theorem mesh_end (n : ℕ) : mesh n (n+1) = 1 := by
  apply Subtype.ext
  rw [mesh_val (Nat.le_refl _)]
  change ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) = 1
  push_cast
  exact div_self (by positivity)

private theorem mesh_dist {n i : ℕ} (hi : i < n+1) :
    dist (mesh n (i+1)) (mesh n i) = 1 / ((n : ℝ) + 1) := by
  change dist (mesh n (i+1) : ℝ) (mesh n i : ℝ) = _
  rw [mesh_val (Nat.succ_le_of_lt hi), mesh_val hi.le, Real.dist_eq, ← sub_div]
  have hsub : (((i + 1 : ℕ) : ℝ) - (i : ℝ)) = 1 := by push_cast; ring
  rw [hsub, abs_of_nonneg (by positivity)]

/-- A cylinder of circle loops cannot interpolate from a loop with a real lift
    increasing by one full turn to a constant loop. -/
theorem circle_obstruction (F : C(unitInterval × unitInterval, Circle))
    (hloop : ∀ s, F (s, 1) = F (s, 0))
    (w : C(unitInterval, ℝ))
    (hw : w 1 = w 0 + 1)
    (hzero : ∀ t, F (0, t) = Circle.exp (2 * Real.pi * w t))
    (c : Circle) (hone : ∀ t, F (1, t) = c) : False := by
  have hπ : 0 < Real.pi := Real.pi_pos
  let v : unitInterval → ℝ := fun t => 2 * Real.pi * w t
  have hv : Continuous v := continuous_const.mul w.continuous
  obtain ⟨a, ha, hA⟩ := Metric.uniformContinuous_iff.1 
    (CompactSpace.uniformContinuous_of_continuous F.continuous) 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha
  let q := mesh n
  let A (i : ℕ) (t : unitInterval) := phase (F (q (i+1), t) / F (q i, t))
  let W (t : unitInterval) : ℝ := v t + ∑ i ∈ Finset.range (n+1), A i t
  have hWC : Continuous W := hv.add <| continuous_finsetSum _ fun i _ =>
    continuous_phase.comp <|
      (F.continuous.comp (continuous_const.prodMk continuous_id)).div'
      (F.continuous.comp (continuous_const.prodMk continuous_id))
  have hphase {i : ℕ} (hi : i < n+1) (t : unitInterval) :
      A i t = Complex.arg ((F (q (i+1), t) / F (q i, t) : Circle) : ℂ) := by
    apply phase_div_eq_arg
    apply hA
    rw [dist_prod_same_right, mesh_dist hi]
    exact hn
  have hExp (t : unitInterval) (k : ℕ) (hk : k ≤ n+1) :
      Circle.exp (v t + ∑ i ∈ Finset.range k, A i t) = F (q k, t) := by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      change Circle.exp (v t) = F (mesh n 0, t)
      rw [mesh_zero, hzero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, Circle.exp_add, ih (Nat.le_of_succ_le hk),
        hphase (Nat.lt_of_succ_le hk), Circle.exp_arg]
      rw [mul_comm, div_mul_cancel]
  have hCircle (t : unitInterval) : Circle.exp (W t) = c := by
    have h := hExp t (n+1) le_rfl
    change Circle.exp (W t) = F (mesh n (n+1), t) at h
    rwa [mesh_end, hone] at h
  have hW : W 1 = W 0 + 2 * Real.pi := by
    have he (i : ℕ) : A i 1 = A i 0 := by simp only [A, hloop]
    simp only [W, he, v, hw]
    ring
  obtain ⟨s, hs⟩ := intermediate_value_univ (0 : unitInterval) 1 hWC
    (show W 0 + Real.pi ∈ Icc (W 0) (W 1) by rw [hW]; constructor <;> linarith)
  have hC := hCircle s
  rw [hs, Circle.exp_add, hCircle 0] at hC
  exact Circle.exp_pi_ne_one (mul_left_cancel (show c * Circle.exp Real.pi = c * 1 by simpa using hC))

private theorem compact_avoids_high {X : Type*} [MetricSpace X] (K : Set X)
    (hK : IsCompact K) (h : ℕ → X → ℝ)
    (hl : ∀ i, LipschitzWith 1 (h i))
    (hn : ∀ i x, 0 ≤ h i x)
    (hd : ∀ i j, i ≠ j → ∀ x, 0 < h i x → ¬ 0 < h j x) :
    ∃ i, ∀ x ∈ K, h i x < 1/2 := by
  classical
  by_contra! H
  choose x hx hhigh using H
  have hsep (i j : ℕ) (hij : i ≠ j) : (1/2 : ℝ) ≤ dist (x i) (x j) := by
    have hz : h i (x j) = 0 := le_antisymm (le_of_not_gt (hd j i hij.symm (x j) (by linarith [hhigh j]))) (hn i (x j))
    have hf := (hl i).dist_le_mul (x i) (x j)
    rw [Real.dist_eq, hz, sub_zero, abs_of_nonneg (hn i (x i)), NNReal.coe_one, one_mul] at hf
    exact (hhigh i).trans hf
  obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (1/4) (by norm_num)
  have hnet (i : ℕ) : ∃ c : T, dist (x i) c < 1/4 := by
    obtain ⟨c,hc⟩ := Set.mem_iUnion.1 (hcover (hx i))
    obtain ⟨hcT,hball⟩ := Set.mem_iUnion.1 hc
    exact ⟨⟨c,hcT⟩, hball⟩
  choose c hc using hnet
  have hi : Function.Injective c := by
    intro i j he
    by_contra hij
    have htr := dist_triangle (x i) (c i : X) (x j)
    rw [he, dist_comm (c j : X)] at htr
    have hci := hc i
    rw [he] at hci
    linarith [hsep i j hij, hc j]
  letI : Finite T := hT
  letI : Finite ℕ := Finite.of_injective c hi
  exact not_finite ℕ

/-- A based loop remains nontrivial when a nullhomotopy is forced to miss some
    separated high set and thus admits one of the low-set circle maps. -/
theorem piOne_not_subsingleton {X : Type*} [MetricSpace X] {z : X} (γ : Path z z)
    (h : ℕ → X → ℝ) (hl : ∀ i, LipschitzWith 1 (h i))
    (hn : ∀ i x, 0 ≤ h i x)
    (hd : ∀ i j, i ≠ j → ∀ x, 0 < h i x → ¬ 0 < h j x)
    (hγ : ∀ i t, h i (γ t) = 0)
    (p : ∀ i : ℕ, C({x : X // h i x < 1/2}, Circle))
    (w : ℕ → C(unitInterval, ℝ)) (hw : ∀ i, w i 1 = w i 0 + 1)
    (hp : ∀ i t, p i ⟨γ t, by rw [hγ]; norm_num⟩ = Circle.exp (2 * Real.pi * w i t)) :
    ¬ Subsingleton (HomotopyGroup.Pi 1 X z) := by
  intro hS
  let E := HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := z)
  have he : (Path.Homotopic.Quotient.mk γ) = Path.Homotopic.Quotient.mk (Path.refl z) := by
    exact E.symm.injective (@Subsingleton.elim _ hS (E.symm (FundamentalGroup.fromPath _))
      (E.symm (FundamentalGroup.fromPath _)))
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact he
  obtain ⟨i,hi⟩ := compact_avoids_high (range H) (isCompact_range H.continuous) h hl hn hd
  let Hlow : C(unitInterval × unitInterval, {x : X // h i x < 1/2}) :=
    ⟨fun t => ⟨H t, hi _ (mem_range_self t)⟩, H.continuous.subtype_mk _⟩
  let F := (p i).comp Hlow
  have hf {t : unitInterval × unitInterval} : F t = p i ⟨H t, hi _ (mem_range_self t)⟩ := rfl
  have hz : h i z < 1/2 := by simpa using hi (H (0, 0)) (mem_range_self (0, 0))
  refine circle_obstruction F ?_ (w i) (hw i) ?_ (p i ⟨z,hz⟩) ?_
  · intro s
    simp [hf]
  · intro t
    rw [hf]
    exact (congrArg (p i) (Subtype.ext (H.apply_zero t))).trans (hp i t)
  · intro t
    rw [hf]
    exact congrArg (p i) (Subtype.ext (H.apply_one t))

end MO275492.Winding

end

-- MO275492LoopPhase
section

namespace MO275492

open Set Filter Topology
open scoped unitInterval

private noncomputable def clampTurn (x : ℝ) : ℝ := max 0 (min x 1)

private theorem clampTurn_of_le {x : ℝ} (h : x ≤ 0) : clampTurn x = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

private theorem clampTurn_of_ge {x : ℝ} (h : 1 ≤ x) : clampTurn x = 1 := by
  simp [clampTurn, min_eq_right h]

private theorem clampTurn_of_mem {x : ℝ} (ha : 0 ≤ x) (hb : x ≤ 1) :
    clampTurn x = x := by
  simp [clampTurn, min_eq_left hb, max_eq_right ha]

private theorem clampTurn_cont : Continuous clampTurn :=
  continuous_const.max (continuous_id.min continuous_const)

noncomputable def loopLift (k : ℕ) : C(I, ℝ) :=
  ⟨fun t => (clampTurn ((2 * (t : ℝ) - dyadicStart k) / dyadicWidth k) +
     clampTurn ((2 * (t : ℝ) - (2 - dyadicStart (k + 1))) / dyadicWidth k)) / 2,
   ((clampTurn_cont.comp
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).div_const _)).add
    (clampTurn_cont.comp
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).div_const _))).div_const _⟩

noncomputable def forwardTurn (k j : ℕ) (s : I) : ℝ :=
  if j < k then 0 else if j = k then (s : ℝ) / 2 else 1 / 2

noncomputable def returnTurn (k j : ℕ) (s : I) : ℝ :=
  if j < k then 1 else if j = k then 1 - (s : ℝ) / 2 else 1 / 2

theorem dyadicStart_mono : Monotone dyadicStart := by
  apply monotone_nat_of_le_succ
  intro k
  linarith [dyadicStart_succ k, dyadicWidth_pos k]

theorem dyadicSlot_bounds (k : ℕ) (s : I) :
    dyadicStart k ≤ (dyadicSlot k s : ℝ) ∧ (dyadicSlot k s : ℝ) ≤ dyadicStart (k + 1) := by
  change _ ≤ dyadicStart k + (s : ℝ) * dyadicWidth k ∧
    dyadicStart k + (s : ℝ) * dyadicWidth k ≤ _
  constructor
  · linarith [mul_nonneg s.2.1 (dyadicWidth_pos k).le]
  · linarith [dyadicStart_succ k, mul_le_of_le_one_left (dyadicWidth_pos k).le s.2.2]

theorem loopLift_forward (k j : ℕ) (s : I) :
    loopLift k (loopForwardTime (dyadicSlot j s)) = forwardTurn k j s := by
  let u : ℝ := dyadicSlot j s
  have hu : u ≤ 1 := (dyadicSlot j s).2.2
  have hD := dyadicWidth_pos k
  have hb : (2 * (u / 2) - (2 - dyadicStart (k + 1))) / dyadicWidth k ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [dyadicStart_lt_one (k + 1)]) hD.le
  change (clampTurn ((2 * (u / 2) - dyadicStart k) / dyadicWidth k) +
    clampTurn ((2 * (u / 2) - (2 - dyadicStart (k + 1))) / dyadicWidth k)) / 2 = _
  rw [clampTurn_of_le hb, add_zero, show 2 * (u / 2) = u by ring]
  rcases lt_trichotomy j k with hj | rfl | hj
  · have hh := (dyadicSlot_bounds j s).2.trans (dyadicStart_mono (Nat.succ_le_of_lt hj))
    rw [clampTurn_of_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hD.le)]
    simp [forwardTurn, hj]
  · have hh : (u - dyadicStart j) / dyadicWidth j = (s : ℝ) := by
      apply (div_eq_iff hD.ne').2
      change dyadicStart j + (s : ℝ) * dyadicWidth j - dyadicStart j = _
      ring
    rw [hh, clampTurn_of_mem s.2.1 s.2.2]
    simp [forwardTurn]
  · have hh := (dyadicStart_mono (Nat.succ_le_of_lt hj)).trans (dyadicSlot_bounds j s).1
    have hh' : 1 ≤ (u - dyadicStart k) / dyadicWidth k := by
      apply (le_div_iff₀ hD).2
      linarith [dyadicStart_succ k]
    rw [clampTurn_of_ge hh']
    simp [forwardTurn, not_lt.mpr hj.le, hj.ne.symm]

theorem loopLift_return (k j : ℕ) (s : I) :
    loopLift k (loopReturnTime (dyadicSlot j s)) = returnTurn k j s := by
  let u : ℝ := dyadicSlot j s
  have hu : u ≤ 1 := (dyadicSlot j s).2.2
  have hD := dyadicWidth_pos k
  have hb : 1 ≤ (2 * (1 - u / 2) - dyadicStart k) / dyadicWidth k := by
    apply (le_div_iff₀ hD).2
    linarith [dyadicStart_succ k, dyadicStart_lt_one (k + 1)]
  change (clampTurn ((2 * (1 - u / 2) - dyadicStart k) / dyadicWidth k) +
    clampTurn ((2 * (1 - u / 2) - (2 - dyadicStart (k + 1))) / dyadicWidth k)) / 2 = _
  rw [clampTurn_of_ge hb,
    show 2 * (1 - u / 2) - (2 - dyadicStart (k + 1)) = dyadicStart (k + 1) - u by ring]
  rcases lt_trichotomy j k with hj | rfl | hj
  · have hh := (dyadicSlot_bounds j s).2.trans (dyadicStart_mono (Nat.succ_le_of_lt hj))
    have hh' : 1 ≤ (dyadicStart (k + 1) - u) / dyadicWidth k := by
      apply (le_div_iff₀ hD).2
      linarith [dyadicStart_succ k]
    rw [clampTurn_of_ge hh']
    simp [returnTurn, hj]
  · have hh : (dyadicStart (j + 1) - u) / dyadicWidth j = 1 - (s : ℝ) := by
      apply (div_eq_iff hD.ne').2
      change dyadicStart (j + 1) - (dyadicStart j + (s : ℝ) * dyadicWidth j) = _
      rw [dyadicStart_succ]
      ring
    rw [hh, clampTurn_of_mem (sub_nonneg.mpr s.2.2) (by linarith [s.2.1])]
    simp [returnTurn]
    ring
  · have hh := (dyadicStart_mono (Nat.succ_le_of_lt hj)).trans (dyadicSlot_bounds j s).1
    rw [clampTurn_of_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hD.le)]
    simp [returnTurn, not_lt.mpr hj.le, hj.ne.symm]

theorem loopLift_endpoints (k : ℕ) : loopLift k 1 = loopLift k 0 + 1 := by
  have hslot : dyadicSlot 0 0 = 0 := Subtype.ext (by simp [dyadicSlot, dyadicStart_zero])
  have h0 : loopForwardTime (dyadicSlot 0 0) = 0 := by
    rw [hslot]
    exact Subtype.ext (by simp [loopForwardTime])
  have h1 : loopReturnTime (dyadicSlot 0 0) = 1 := by
    rw [hslot]
    exact Subtype.ext (by simp [loopReturnTime])
  rw [← h0, ← h1, loopLift_forward, loopLift_return]
  by_cases h : 0 < k
  · simp [forwardTurn, returnTurn, h]
  · have hk : k = 0 := by omega
    simp [hk, forwardTurn, returnTurn]

theorem exists_loop_lift (k : ℕ) (z : C(I, Circle))
    (hzF : ∀ j s, z (loopForwardTime (dyadicSlot j s)) =
      Circle.exp (2 * Real.pi * forwardTurn k j s))
    (hzR : ∀ j s, z (loopReturnTime (dyadicSlot j s)) =
      Circle.exp (2 * Real.pi * returnTurn k j s)) :
    ∃ w : C(I, ℝ), w 1 = w 0 + 1 ∧ ∀ t, z t = Circle.exp (2 * Real.pi * w t) := by
  refine ⟨loopLift k, loopLift_endpoints k, ?_⟩
  let v (t : I) := Circle.exp (2 * Real.pi * loopLift k t)
  have hv : Continuous v := Circle.exp.continuous.comp
    (continuous_const.mul (loopLift k).continuous)
  have hF (j : ℕ) (s : I) : z (loopForwardTime (dyadicSlot j s)) =
      v (loopForwardTime (dyadicSlot j s)) := by
    dsimp only [v]
    rw [loopLift_forward]
    exact hzF j s
  have hR (j : ℕ) (s : I) : z (loopReturnTime (dyadicSlot j s)) =
      v (loopReturnTime (dyadicSlot j s)) := by
    dsimp only [v]
    rw [loopLift_return]
    exact hzR j s
  intro t
  change z t = v t
  rcases lt_trichotomy (t : ℝ) (1 / 2) with ht | ht | ht
  · let u : I := ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩
    obtain ⟨j, s, hs⟩ := exists_dyadicSlot u (by change 2 * (t : ℝ) < 1; linarith)
    have ht' : loopForwardTime (dyadicSlot j s) = t := by
      rw [hs]
      exact Subtype.ext (by change 2 * (t : ℝ) / 2 = (t : ℝ); ring)
    simpa only [ht'] using hF j s
  · have hc : Continuous loopForwardTime :=
      (continuous_subtype_val.div_const _).subtype_mk _
    have ht' : loopForwardTime 1 = t := Subtype.ext (by simpa [loopForwardTime] using ht.symm)
    have hg : Tendsto (fun j => loopForwardTime (dyadicSlot j 0)) atTop (𝓝 t) := by
      rw [← ht']
      exact (hc.tendsto _).comp dyadicSlot_zero_tendsto
    have hzlim : Tendsto (fun j => z (loopForwardTime (dyadicSlot j 0))) atTop (𝓝 (z t)) :=
      (z.continuous.tendsto _).comp hg
    have hvlim : Tendsto (fun j => v (loopForwardTime (dyadicSlot j 0))) atTop (𝓝 (v t)) :=
      (hv.tendsto _).comp hg
    simp_rw [← hF] at hvlim
    exact tendsto_nhds_unique hzlim hvlim
  · let u : I := ⟨2 - 2 * (t : ℝ), by constructor <;> linarith [t.2.2]⟩
    obtain ⟨j, s, hs⟩ := exists_dyadicSlot u (by change 2 - 2 * (t : ℝ) < 1; linarith)
    have ht' : loopReturnTime (dyadicSlot j s) = t := by
      rw [hs]
      exact Subtype.ext (by change 1 - (2 - 2 * (t : ℝ)) / 2 = (t : ℝ); ring)
    simpa only [ht'] using hR j s

theorem piOne_not_subsingleton_of_phaseSlots {X : Type*} [MetricSpace X] {x : X}
    (γ : Path x x) (h : ℕ → X → ℝ)
    (hl : ∀ k, LipschitzWith 1 (h k)) (hn : ∀ k y, 0 ≤ h k y)
    (hd : ∀ i j, i ≠ j → ∀ y, 0 < h i y → ¬ 0 < h j y)
    (hz : ∀ k t, h k (γ t) = 0)
    (p : ∀ k, C({y : X // h k y < 1/2}, Circle))
    (hForward : ∀ k j s,
      p k ⟨γ (loopForwardTime (dyadicSlot j s)), by rw [hz]; norm_num⟩ =
        Circle.exp (2 * Real.pi * forwardTurn k j s))
    (hReturn : ∀ k j s,
      p k ⟨γ (loopReturnTime (dyadicSlot j s)), by rw [hz]; norm_num⟩ =
        Circle.exp (2 * Real.pi * returnTurn k j s)) :
    ¬ Subsingleton (HomotopyGroup.Pi 1 X x) := by
  classical
  have hlow (k : ℕ) (t : I) : h k (γ t) < 1/2 := by
    rw [hz]
    norm_num
  let γlow (k : ℕ) : C(I, {y : X // h k y < 1/2}) :=
    ⟨fun t => ⟨γ t, hlow k t⟩, γ.continuous.subtype_mk (hlow k)⟩
  let z (k : ℕ) : C(I, Circle) := (p k).comp (γlow k)
  have liftK (k : ℕ) : ∃ w : C(I, ℝ), w 1 = w 0 + 1 ∧
      ∀ t, z k t = Circle.exp (2 * Real.pi * w t) :=
    exists_loop_lift k (z k) (hForward k) (hReturn k)
  choose w hw hphase using liftK
  apply Winding.piOne_not_subsingleton γ h hl hn hd hz p w hw
  intro k t
  exact hphase k t

end MO275492

end

-- MO275492LoopGeometry
section

namespace MO275492.Tower

open Set Filter Topology UniformSpace
open scoped unitInterval

noncomputable def atZero (x : P 0) : Completion U := into 0 x

noncomputable def alongNorth (_ : ℕ) : I → RawSphere 1 :=
  BaseCircle.northArc false true

noncomputable def alongSouth (_ : ℕ) (s : I) : RawSphere 1 :=
  BaseCircle.southArc true false (unitInterval.symm s)

theorem winding_loop :
    ∃ γ : Path (atZero (Chain.vertex 0)) (atZero (Chain.vertex 0)),
      (∀ k s, γ (loopForwardTime (dyadicSlot k s)) =
        atZero (Chain.inc (k : ℤ) (alongNorth k s))) ∧
      (∀ k s, γ (loopReturnTime (dyadicSlot k s)) =
        atZero (Chain.inc (k : ℤ) (alongSouth k s))) := by
  letI := finalMetric 0
  have he : Isometry atZero := Completion.coe_isometry.comp (into_isometry 0)
  apply exists_chain_loop (locFinal 0) (lPole_ne_rPole 1) _ alongNorth alongSouth _ _ atZero he
  · intro k
    change @dist _ (locFinal 0 (k : ℤ)).toDist (lPole 1) (rPole 1) = _
    rw [show @dist _ (locFinal 0 (k : ℤ)).toDist (lPole 1) (rPole 1) = finalWidth (k : ℤ)
      from (sphereData _ (finalWidth_pos _) (finalWidth_le _) 1).endpointDist]
    simp [finalWidth, dyadicWidth]
  · intro k
    exact sphereData_one_north_segment _ (finalWidth_pos _) (finalWidth_le _)
  · intro k
    letI := locFinal 0 (k : ℤ)
    have hb := sphereData_one_south_segment (finalWidth (k : ℤ)) (finalWidth_pos _) (finalWidth_le _)
    refine ⟨?_, ?_, ?_⟩
    · show BaseCircle.southArc true false _ = _
      rw [unitInterval.symm_zero]
      exact hb.2.1
    · show BaseCircle.southArc true false _ = _
      rw [unitInterval.symm_one]
      exact hb.1
    · intro s t
      have hst : dist (unitInterval.symm s) (unitInterval.symm t) = dist s t := by
        change dist (1 - (s : ℝ)) (1 - (t : ℝ)) = dist (s : ℝ) (t : ℝ)
        rw [Real.dist_eq, Real.dist_eq, show 1 - (s : ℝ) - (1 - (t : ℝ)) = -((s : ℝ) - (t : ℝ)) by ring,
          abs_neg]
      calc
        _ = dist (unitInterval.symm s) (unitInterval.symm t) * dist (rPole 1) (lPole 1) :=
          hb.2.2 _ _
        _ = _ := by rw [hst, dist_comm (rPole 1) (lPole 1)]

noncomputable def rawAngle (x : RawSphere 1) : Circle := BaseCircle.angular x

theorem angle_left : rawAngle (lPole 1) = Circle.exp (2 * Real.pi * 0) := by
  change BaseCircle.angular (Susp.eqtr false) = _
  simpa [BaseCircle.rotation] using BaseCircle.angular_eqtr_false

theorem angle_right : rawAngle (rPole 1) = Circle.exp (2 * Real.pi * (1/2)) := by
  change BaseCircle.angular (Susp.eqtr true) = _
  simpa [BaseCircle.northArc_one, BaseCircle.rotation] using BaseCircle.angular_northArc 1

theorem angle_forward (k j : ℕ) (s : I) :
    rawAngle
      (if (j : ℤ) < k then lPole 1 else if (k : ℤ) < j then rPole 1 else alongNorth j s) =
      Circle.exp (2 * Real.pi * forwardTurn k j s) := by
  rcases lt_trichotomy j k with h | rfl | h
  · simpa [forwardTurn, h] using angle_left
  · simpa [forwardTurn, alongNorth, BaseCircle.rotation] using (show rawAngle (alongNorth j s) = _ from BaseCircle.angular_northArc s)
  · simpa [forwardTurn, h, not_lt.mpr h.le, h.ne.symm] using angle_right

theorem angle_return (k j : ℕ) (s : I) :
    rawAngle
      (if (j : ℤ) < k then lPole 1 else if (k : ℤ) < j then rPole 1 else alongSouth j s) =
      Circle.exp (2 * Real.pi * returnTurn k j s) := by
  rcases lt_trichotomy j k with h | rfl | h
  · rw [if_pos (Int.ofNat_lt.mpr h), returnTurn, if_pos h, angle_left,
      mul_zero, Circle.exp_zero, mul_one, Circle.exp_two_pi]
  · rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), returnTurn, if_neg (lt_irrefl _), if_pos rfl]
    change BaseCircle.angular (BaseCircle.southArc true false (unitInterval.symm s)) = _
    rw [BaseCircle.angular_southArc, BaseCircle.rotation, unitInterval.coe_symm_eq]
    congr 2
    ring
  · simpa [returnTurn, h, not_lt.mpr h.le, h.ne.symm] using angle_right

theorem height_zero_on_loop
    (h : Completion U → ℝ) (hc : Continuous h)
    (h0 : ∀ x, h (atZero x) = 0)
    (γ : Path (atZero (Chain.vertex 0)) (atZero (Chain.vertex 0)))
    (hF : ∀ k s, γ (loopForwardTime (dyadicSlot k s)) =
      atZero (Chain.inc (k : ℤ) (alongNorth k s)))
    (hR : ∀ k s, γ (loopReturnTime (dyadicSlot k s)) =
      atZero (Chain.inc (k : ℤ) (alongSouth k s))) :
    ∀ t, h (γ t) = 0 := by
  intro t
  rcases lt_trichotomy (t : ℝ) (1/2) with ht | ht | ht
  · let u : I := ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩
    obtain ⟨j,s,hs⟩ := exists_dyadicSlot u (by change 2 * (t : ℝ) < 1; linarith)
    have ht' : loopForwardTime (dyadicSlot j s) = t := by
      rw [hs]
      exact Subtype.ext (by change 2 * (t : ℝ) / 2 = (t : ℝ); ring)
    rw [← ht', hF, h0]
  · have ht' : loopForwardTime 1 = t := Subtype.ext (by simpa [loopForwardTime] using ht.symm)
    have hcont : Continuous loopForwardTime := (continuous_subtype_val.div_const 2).subtype_mk _
    have hx : Tendsto (fun k => h (γ (loopForwardTime (dyadicSlot k 0))))
        atTop (𝓝 (h (γ t))) := by
      rw [← ht']
      exact (((hc.comp γ.continuous).comp hcont).tendsto 1).comp dyadicSlot_zero_tendsto
    simp only [hF, h0] at hx
    exact tendsto_nhds_unique hx tendsto_const_nhds
  · let u : I := ⟨2 - 2 * (t : ℝ), by constructor <;> linarith [t.2.2]⟩
    obtain ⟨j,s,hs⟩ := exists_dyadicSlot u (by change 2 - 2 * (t : ℝ) < 1; linarith)
    have ht' : loopReturnTime (dyadicSlot j s) = t := by
      rw [hs]
      exact Subtype.ext (by change 1 - (2 - 2 * (t : ℝ)) / 2 = (t : ℝ); ring)
    rw [← ht', hR, h0]

end MO275492.Tower

end

-- MO275492WindingCompletion
section

namespace MO275492.Tower

open Set Filter Topology UniformSpace

noncomputable def completedDetector (k : ℕ) : Completion U → ℝ :=
  Completion.extension (limitDetector (k : ℤ))

theorem completedDetector_lip (k : ℕ) : LipschitzWith 1 (completedDetector k) :=
  (limitDetector_lip (k : ℤ)).completion_extension

theorem completedDetector_coe (k : ℕ) (x : U) :
    completedDetector k (x : Completion U) = limitDetector (k : ℤ) x :=
  Completion.extension_coe (limitDetector_lip (k : ℤ)).uniformContinuous x

theorem completedDetector_nonneg (k : ℕ) (x : Completion U) :
    0 ≤ completedDetector k x :=
  Completion.induction_on x
    (p := fun x => 0 ≤ completedDetector k x)
    (isClosed_le continuous_const (completedDetector_lip k).continuous)
    (fun y => by rw [completedDetector_coe]; exact limitDetector_nonneg _ _)

theorem completedDetector_disjoint (k j : ℕ) (hkj : k ≠ j) (x : Completion U)
    (hx : 0 < completedDetector k x) :
    ¬ 0 < completedDetector j x := by
  have hd : completedDetector k x = 0 ∨ completedDetector j x = 0 := by
    apply Completion.induction_on x (p := fun y =>
      completedDetector k y = 0 ∨ completedDetector j y = 0)
    · exact (isClosed_eq (completedDetector_lip k).continuous continuous_const).union
        (isClosed_eq (completedDetector_lip j).continuous continuous_const)
    · intro y
      rw [completedDetector_coe, completedDetector_coe]
      by_cases hp : 0 < limitDetector (k : ℤ) y
      · right
        exact limitDetector_disjoint (fun he => hkj (Int.ofNat.inj he)) y hp
      · exact Or.inl (le_antisymm (le_of_not_gt hp) (limitDetector_nonneg _ _))
  rcases hd with h | h
  · exact (hx.ne' h).elim
  · rw [h]
    exact lt_irrefl 0

private def lowOpen (k : ℕ) : Set (Completion U) :=
  {x | completedDetector k x < 1/2}

private def lowPreimage (k : ℕ) : Set U :=
  ((↑) : U → Completion U) ⁻¹' lowOpen k

private noncomputable def coeLow (k : ℕ) : lowPreimage k → lowOpen k :=
  (lowOpen k).restrictPreimage ((↑) : U → Completion U)

private theorem coeLow_iso (k : ℕ) : Isometry (coeLow k) :=
  Isometry.of_dist_eq fun a b => Completion.dist_eq (a : U) (b : U)

/-- A dense isometric embedding into a completion restricts densely over the
    strict open low region. The strict threshold is essential here. -/
private theorem coeLow_dense (k : ℕ) : DenseRange (coeLow k) := by
  have hopen : IsOpen (lowOpen k) :=
    isOpen_lt (completedDetector_lip k).continuous continuous_const
  rw [Metric.denseRange_iff]
  intro x r hr
  obtain ⟨a, ha, hball⟩ := Metric.isOpen_iff.mp hopen (x : Completion U) x.property
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp
    (Completion.denseRange_coe (α := U)) (x : Completion U) (min a r) (lt_min ha hr)
  have hy' : (y : Completion U) ∈ lowOpen k := by
    apply hball
    exact Metric.mem_ball.mpr ((dist_comm (y : Completion U) (x : Completion U)).le.trans_lt
      (hy.trans_le (min_le_left _ _)))
  exact ⟨⟨y,hy'⟩, hy.trans_le (min_le_right _ _)⟩

private theorem coeLow_inducing (k : ℕ) : IsUniformInducing (coeLow k) :=
  (coeLow_iso k).isUniformInducing

private theorem coeLow_di (k : ℕ) : IsDenseInducing (coeLow k) :=
  (coeLow_inducing k).isDenseInducing (coeLow_dense k)

private def lowInput (k : ℕ) (x : lowPreimage k) : lowSet (k : ℤ) :=
  ⟨x, by
    change limitDetector (k : ℤ) x ≤ 1/2
    rw [← completedDetector_coe]
    exact (show completedDetector k x < 1/2 from x.property).le⟩

private noncomputable def lowProj (k : ℕ) (x : lowPreimage k) : RawSphere 1 :=
  limitProjection (k : ℤ) (lowInput k x)

private theorem lowProj_lip (k : ℕ) :
    letI := circleMetric (k : ℤ)
    LipschitzWith 1 (lowProj k) := by
  let := circleMetric (k : ℤ)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (limitProjection_lip (k : ℤ)).dist_le_mul (lowInput k x) (lowInput k y)

private noncomputable def completedRawProjection (k : ℕ) : lowOpen k → RawSphere 1 := by
  let := circleMetric (k : ℤ)
  exact (coeLow_di k).extend (lowProj k)

private theorem completedRawProjection_cont (k : ℕ) :
    letI := circleMetric (k : ℤ)
    Continuous (completedRawProjection k) := by
  let := circleMetric (k : ℤ)
  let : CompleteSpace (RawSphere 1) := circleMetric_complete (k : ℤ)
  exact (uniformContinuous_uniformly_extend (coeLow_inducing k) (coeLow_dense k)
    (lowProj_lip k).uniformContinuous).continuous

noncomputable def completedProjection (k : ℕ) :
    C({x : Completion U // completedDetector k x < 1/2}, Circle) := by
  let := circleMetric (k : ℤ)
  exact ⟨fun x => rawAngle (completedRawProjection k x),
    (circleMetric_angular_cont (k : ℤ)).comp (completedRawProjection_cont k)⟩

theorem completedProjection_coe (k : ℕ) (x : U) (hx : completedDetector k x < 1/2) :
    completedProjection k ⟨x, hx⟩ =
      rawAngle (limitProjection (k : ℤ)
        ⟨x, by
          change limitDetector (k : ℤ) x ≤ 1/2
          rw [← completedDetector_coe]
          exact hx.le⟩) := by
  let := circleMetric (k : ℤ)
  let a : lowPreimage k := ⟨x, hx⟩
  change rawAngle ((coeLow_di k).extend (lowProj k) (coeLow k a)) = _
  rw [(coeLow_di k).extend_eq (lowProj_lip k).continuous a]
  rfl

end MO275492.Tower

end

-- MO275492WindingBridge
section

namespace MO275492.Tower

open Set Filter Topology UniformSpace
open scoped unitInterval

theorem winding_of_extended_sensors
    (H : ℕ → Completion U → ℝ)
    (hL : ∀ k, LipschitzWith 1 (H k))
    (hN : ∀ k x, 0 ≤ H k x)
    (hD : ∀ k j, k ≠ j → ∀ x, 0 < H k x → ¬ 0 < H j x)
    (hE : ∀ (k : ℕ) (x : U), H k x = limitDetector (k : ℤ) x)
    (p : ∀ k, C({x : Completion U // H k x < 1/2}, Circle))
    (pE : ∀ (k : ℕ) (x : U) (hx : H k x < 1/2),
      p k ⟨x, hx⟩ = rawAngle (limitProjection (k : ℤ) ⟨x, by change limitDetector (k : ℤ) x ≤ 1/2; rw [← hE]; exact hx.le⟩)) :
    ∃ z : Completion U, ¬ Subsingleton (HomotopyGroup.Pi 1 (Completion U) z) := by
  obtain ⟨γ, hF, hR⟩ := winding_loop
  have hZero (k : ℕ) (x : P 0) : H k (atZero x) = 0 :=
    (hE k (into 0 x)).trans (limitDetector_into_zero _ _)
  have hAll (k : ℕ) (t : I) : H k (γ t) = 0 :=
    height_zero_on_loop (H k) (hL k).continuous (hZero k) γ hF hR t
  refine ⟨_, piOne_not_subsingleton_of_phaseSlots γ H hL hN hD hAll p ?_ ?_⟩
  · intro k j s
    have hx : H k (atZero (Chain.inc (j : ℤ) (alongNorth j s))) < 1/2 := by
      rw [hZero]
      norm_num
    have hSub :
        (⟨γ (loopForwardTime (dyadicSlot j s)), by rw [hAll]; norm_num⟩ :
          {x : Completion U // H k x < 1/2}) =
        ⟨atZero (Chain.inc (j : ℤ) (alongNorth j s)), hx⟩ :=
      Subtype.ext (hF j s)
    rw [hSub]
    calc
      _ = rawAngle (limitProjection (k : ℤ) ⟨into 0 (Chain.inc (j : ℤ) (alongNorth j s)),
            stageLow_of_zero _ _⟩) := pE _ _ hx
      _ = _ := (congrArg rawAngle (limitProjection_into_inc_zero _ _ _)).trans (angle_forward k j s)
  · intro k j s
    have hx : H k (atZero (Chain.inc (j : ℤ) (alongSouth j s))) < 1/2 := by
      rw [hZero]
      norm_num
    have hSub :
        (⟨γ (loopReturnTime (dyadicSlot j s)), by rw [hAll]; norm_num⟩ :
          {x : Completion U // H k x < 1/2}) =
        ⟨atZero (Chain.inc (j : ℤ) (alongSouth j s)), hx⟩ :=
      Subtype.ext (hR j s)
    rw [hSub]
    calc
      _ = rawAngle (limitProjection (k : ℤ) ⟨into 0 (Chain.inc (j : ℤ) (alongSouth j s)),
            stageLow_of_zero _ _⟩) := pE _ _ hx
      _ = _ := (congrArg rawAngle (limitProjection_into_inc_zero _ _ _)).trans (angle_return k j s)

end MO275492.Tower

end

-- MO275492ActualWinding
section

open UniformSpace

namespace MO275492.Tower

theorem completion_obstruction :
    ∃ z : Completion U, ¬ Subsingleton (HomotopyGroup.Pi 1 (Completion U) z) :=
  winding_of_extended_sensors completedDetector completedDetector_lip completedDetector_nonneg
    completedDetector_disjoint completedDetector_coe completedProjection completedProjection_coe

end MO275492.Tower

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275492.main) :=
  MO275492.Tower.tower_summary MO275492.Tower.completion_obstruction
