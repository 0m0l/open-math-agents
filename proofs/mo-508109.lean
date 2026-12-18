import OMAStatements.S_mo_508109

-- Credit: @damred

/-!
# Periodic expansion implies uniform expansion for the two-slope map

Use the increasing real lift and cut the circle at all points of period
at most M. A branch returning to a gap covers the whole gap and closes
at a periodic orbit. For a first return, the strips between the two
orbits are pairwise disjoint modulo one. Thus discrepancies of slopes
cost at most two factors of the slope ratio. This loss is harmless for
long cycles. To suppress it altogether for short cycles, put additional
periodic cuts close to each point of those cycles, by increasing M.

This yields a uniform first-return gain greater than one. An induction
on the number of cells gives uniform divergence, hence exponential
growth by taking products in fixed-length blocks.
-/

open Set Function Filter
open scoped Topology
open OMA.S_mo_508109

namespace TwoSlope
noncomputable section

variable {a b x y : ℝ} {n k : ℕ}

/-- An increasing lift, written as doubling plus a continuous periodic tent. -/
def F (a b x : ℝ) : ℝ :=
  2 * x + a - b/2 + 2*b * min (Int.fract x) (1 - Int.fract x)

def w (b x : ℝ) : ℝ := slope b (Int.fract x)

def P (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.range n, w b ((F a b)^[i] x)

def regular (x : ℝ) : Prop := Int.fract x ≠ 0 ∧ Int.fract x ≠ 1/2

def good (a b x : ℝ) : Prop := ∀ j : ℕ, regular ((F a b)^[j] x)

def returns (a b : ℝ) (n : ℕ) (x : ℝ) : Prop :=
  Int.fract ((F a b)^[n] x) = Int.fract x

structure Dynamics (a b : ℝ) : Prop where
  lower : 1/2 ≤ b
  upper : b < 1
  repels : ∀ {n x}, 0 < n → returns a b n x → good a b x ∧ 1 < P a b n x
  large : ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ,
      0 < n → minimalPeriod (circleMap a b) (Int.fract x) = n → R ≤ P a b n x

lemma regular_fract (x : ℝ) : regular (Int.fract x) ↔ regular x := by
  simp [regular]

lemma continuous_F (a b : ℝ) : Continuous (F a b) := by
  have ht : Continuous ((fun t : ℝ => min t (1-t)) ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (by fun_prop) (by norm_num)
  exact (by fun_prop : Continuous (fun x : ℝ => 2 * x + a - b/2)).add
    (continuous_const.mul ht)

lemma F_shift (a b x : ℝ) (m : ℤ) :
    F a b (x + m) = F a b x + (↑(2*m : ℤ) : ℝ) := by
  unfold F
  rw [Int.fract_add_intCast]
  push_cast
  ring

lemma F_diff (a b : ℝ) (h : Int.fract x = Int.fract y) (t : ℝ) :
    F a b (x + t) - F a b x = F a b (y + t) - F a b y := by
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp h
  rw [show x = y + m by linarith, add_right_comm, F_shift, F_shift]; ring

lemma branch (a b x : ℝ) :
    F a b x =
      (if Int.fract x ≤ 1 / 2 then 2 * (1 + b) * Int.fract x + a - b / 2
       else 2 * (1 - b) * Int.fract x + a + 3 * b / 2) +
      (↑(2 * ⌊x⌋ : ℤ) : ℝ) := by
  unfold F
  push_cast
  split_ifs with h
  · rw [min_eq_left (by linarith : Int.fract x ≤ 1 - Int.fract x)]
    linarith [Int.fract_add_floor x]
  · rw [min_eq_right (by linarith : 1 - Int.fract x ≤ Int.fract x)]
    linarith [Int.fract_add_floor x]

lemma fract_iter (a b : ℝ) (n : ℕ) (x : ℝ) :
    Int.fract ((F a b)^[n] x) = (circleMap a b)^[n] (Int.fract x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', branch, Int.fract_add_intCast, ih]
    rfl

lemma iter_eq (a b : ℝ) (n : ℕ) (h : Int.fract x = Int.fract y) :
    Int.fract ((F a b)^[n] x) = Int.fract ((F a b)^[n] y) := by
  rw [fract_iter, fract_iter, h]

lemma iter_diff (a b : ℝ) (n : ℕ) (h : Int.fract x = Int.fract y) (t : ℝ) :
    (F a b)^[n] (x + t) - (F a b)^[n] x =
      (F a b)^[n] (y + t) - (F a b)^[n] y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', iterate_succ_apply']
    have hh := F_diff a b (iter_eq a b n h) ((F a b)^[n] (y + t) - (F a b)^[n] y)
    rwa [show (F a b)^[n] x + ((F a b)^[n] (y + t) - (F a b)^[n] y) =
        (F a b)^[n] (x + t) by linarith, add_sub_cancel] at hh

lemma returns_iff (a b : ℝ) (n : ℕ) (x : ℝ) :
    returns a b n x ↔ IsPeriodicPt (circleMap a b) n (Int.fract x) := by
  rw [returns, fract_iter]; rfl

lemma returns_apply (hr : returns a b n x) (i : ℕ) :
    returns a b n ((F a b)^[i] x) := by
  rw [returns_iff, fract_iter]
  exact ((returns_iff a b n x).mp hr).apply_iterate i

lemma P_eq (a b : ℝ) (n : ℕ) (x : ℝ) : P a b n x = slopeProduct a b n (Int.fract x) := by
  simp only [P, w, fract_iter, slopeProduct]

lemma P_eq_of_fract (a b : ℝ) (n : ℕ) (h : Int.fract x = Int.fract y) : P a b n x = P a b n y := by
  rw [P_eq, P_eq, h]

lemma good_iter (hx : good a b x) (m : ℕ) : good a b ((F a b)^[m] x) := by
  intro i
  rw [← iterate_add_apply]
  exact hx _

lemma P_add (a b : ℝ) (n m : ℕ) (x : ℝ) :
    P a b (n+m) x = P a b n x * P a b m ((F a b)^[n] x) := by
  unfold P
  rw [Finset.prod_range_add]
  simp_rw [← iterate_add_apply, Nat.add_comm n]

lemma P_succ (a b : ℝ) (n : ℕ) (x : ℝ) :
    P a b (n+1) x = P a b n x * w b ((F a b)^[n] x) := by
  exact Finset.prod_range_succ _ _

lemma P_mul (hr : returns a b n x) (k : ℕ) : P a b (n*k) x = P a b n x ^ k := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, P_add, P_eq_of_fract a b (n*k) hr, ih, pow_succ']

lemma slope_bounds (h : Dynamics a b) (x : ℝ) :
    2*(1-b) ≤ w b x ∧ w b x ≤ 2*(1+b) := by
  unfold w OMA.S_mo_508109.slope
  split <;> constructor <;> linarith [h.lower]

lemma w_pos (h : Dynamics a b) (x : ℝ) : 0 < w b x :=
  lt_of_lt_of_le (by linarith [h.upper]) (slope_bounds h x).1

lemma P_pos (h : Dynamics a b) (n : ℕ) (x : ℝ) : 0 < P a b n x :=
  Finset.prod_pos (fun _ _ => w_pos h _)

lemma F_mono (h : Dynamics a b) : StrictMono (F a b) := by
  intro x y he
  have hb : 0 ≤ b := by linarith [h.lower]
  have hl := mul_pos (sub_pos.mpr h.upper) (sub_pos.mpr he)
  have ht : min (Int.fract x) (1-Int.fract x) - min (Int.fract y) (1-Int.fract y) ≤ y - x := by
    rcases (Int.floor_mono he.le).eq_or_lt with hh | hh
    · have hxy : Int.fract y - Int.fract x = y-x := by
        unfold Int.fract; rw [hh]; ring
      have hx := min_le_left (Int.fract x) (1 - Int.fract x)
      have hx' := min_le_right (Int.fract x) (1 - Int.fract x)
      rcases le_total (Int.fract y) (1 - Int.fract y) with l | l
      · rw [min_eq_left l]; linarith
      · rw [min_eq_right l]; linarith
    · have hg : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast Int.add_one_le_of_lt hh
      have hn : 0 ≤ min (Int.fract y) (1 - Int.fract y) :=
        le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one y).le)
      linarith [min_le_right (Int.fract x) (1-Int.fract x), Int.fract_add_floor x, Int.floor_le y]
  unfold F
  linarith [mul_le_mul_of_nonneg_left ht hb]

/-- No differentiability or smoothing is needed. The lift is exactly affine near
each regular point, and hence so is the return map at a periodic point. -/
lemma affine_F (a b : ℝ) (hx : regular x) :
    ∀ᶠ y in 𝓝 x, F a b y - F a b x = w b x * (y - x) := by
  have hf : (⌊x⌋ : ℝ) < x := by
    exact (Int.floor_le x).lt_of_ne (by
      intro he; exact hx.1 (by rw [Int.fract, ← he, Int.floor_intCast, sub_self]))
  have hi : ∀ᶠ y in 𝓝 x, Int.fract y - Int.fract x = y - x := by
    filter_upwards [Ioo_mem_nhds hf (Int.lt_floor_add_one x)] with y hy
    have hh := Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
    rw [Int.fract, Int.fract, hh]; ring
  have hc : ContinuousAt Int.fract x := continuousAt_fract (ne_of_gt hf)
  rcases lt_or_gt_of_ne hx.2 with he | he
  · filter_upwards [hi, hc.eventually (gt_mem_nhds he)] with y h1 h2
    change Int.fract y < 1 / 2 at h2
    unfold F w OMA.S_mo_508109.slope
    rw [if_pos he, min_eq_left (by linarith : Int.fract x ≤ 1 - Int.fract x),
      min_eq_left (by linarith : Int.fract y ≤ 1 - Int.fract y)]
    linarith [congrArg (fun t : ℝ => b*t) h1]
  · filter_upwards [hi, hc.eventually (lt_mem_nhds he)] with y h1 h2
    change 1 / 2 < Int.fract y at h2
    unfold F w OMA.S_mo_508109.slope
    rw [if_neg he.not_gt, min_eq_right (by linarith : 1 - Int.fract x ≤ Int.fract x),
      min_eq_right (by linarith : 1 - Int.fract y ≤ Int.fract y)]
    linarith [congrArg (fun t : ℝ => b*t) h1]

lemma affine_iter (hx : good a b x) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, (F a b)^[n] y - (F a b)^[n] x = P a b n x * (y - x) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    filter_upwards [ih, ((continuous_F a b).iterate n).continuousAt.eventually
      (affine_F a b (hx n))] with y h1 h2
    rw [iterate_succ_apply', iterate_succ_apply', h2, h1, P_succ]
    ring

/-- A continuous real function whose zeros all cross upwards is positive
everywhere to the right of any zero. -/
lemma cross {g : ℝ → ℝ} (hc : Continuous g) (hr : ∀ z, g z = 0 →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in 𝓝 z, g u = c * (u-z))
    (hx : g x = 0) (hy : x < y) : 0 < g y := by
  obtain ⟨c,hc0,hs⟩ := hr x hx
  obtain ⟨d,hd,hds⟩ := Metric.eventually_nhds_iff.mp hs
  obtain ⟨u,hxu,huy⟩ := exists_between (lt_min hy (show x < x+d by linarith))
  rw [lt_min_iff] at huy
  have hu : 0 < g u := by
    rw [hds (show dist u x < d by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)]
    exact mul_pos hc0 (sub_pos.mpr hxu)
  by_contra! h
  obtain ⟨z,⟨⟨hz,hzy⟩,hg⟩,hm⟩ :=
    (isCompact_Icc.inter_right (isClosed_le hc (continuous_const (y := 0)))).exists_isLeast
      (show (Icc u y ∩ {v | g v ≤ 0}).Nonempty from ⟨y,⟨huy.1.le,le_rfl⟩,h⟩)
  change g z ≤ 0 at hg
  have huz : u < z := hz.lt_of_ne (by rintro rfl; linarith)
  have he : g z = 0 := by
    obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc' huz.le hc.continuousOn ⟨hg,hu.le⟩
    have hlt : z ≤ v := hm ⟨⟨hv.1,hv.2.trans hzy⟩,hv0.le⟩
    exact (hlt.antisymm hv.2) ▸ hv0
  obtain ⟨c',hc',hs'⟩ := hr z he
  obtain ⟨d',hd',hds'⟩ := Metric.eventually_nhds_iff.mp hs'
  obtain ⟨v,hv,hvz⟩ := exists_between (max_lt huz (show z - d' < z by linarith))
  rw [max_lt_iff] at hv
  have hvg : g v ≤ 0 := by
    rw [hds' (show dist v z < d' by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)]
    exact (mul_neg_of_pos_of_neg hc' (sub_neg.mpr hvz)).le
  exact hvz.not_ge (hm ⟨⟨hv.1.le, hvz.le.trans hzy⟩, hvg⟩)

lemma displacement (h : Dynamics a b) (hn : 0 < n) (m : ℤ)
    (hx : (F a b)^[n] x - x = (m : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in 𝓝 x, (F a b)^[n] u - u - m = c*(u-x) := by
  have hr : returns a b n x := Int.fract_eq_fract.mpr ⟨m, hx⟩
  obtain ⟨hg,hp⟩ := h.repels hn hr
  refine ⟨P a b n x - 1, sub_pos.mpr hp, ?_⟩
  filter_upwards [affine_iter hg n] with y hy
  linarith

lemma disp_lt (h : Dynamics a b) (hn : 0 < n) (m : ℤ)
    (hx : (F a b)^[n] x - x = (m : ℝ)) (hlt : x < y) :
    (m : ℝ) < (F a b)^[n] y - y := by
  apply sub_pos.mp
  apply cross (g := fun z => (F a b)^[n] z - z - m)
      ((((continuous_F a b).iterate n).sub continuous_id).sub continuous_const)
      _ (sub_eq_zero.mpr hx) hlt
  exact fun z hz => displacement h hn m (sub_eq_zero.mp hz)

def pts (a b : ℝ) (n : ℕ) : Set ℝ := {x | x ∈ Ico 0 1 ∧ returns a b n x}

lemma finite_pts (h : Dynamics a b) (hn : 0 < n) : (pts a b n).Finite := by
  let d (u : ℝ) := (F a b)^[n] u - u
  let T (u : ℝ) := ⌊d u⌋
  have e {x : ℝ} (hx : x ∈ pts a b n) : (F a b)^[n] x - x = ↑(T x) := by
    obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp hx.2
    change d x = (k : ℝ) at hk
    change d x = ↑⌊d x⌋
    rw [hk, Int.floor_intCast]
  refine Set.Finite.of_finite_image (f := T) ?_ ?_
  · refine (Set.finite_Icc ⌊(F a b)^[n] 0 - 1⌋ ⌊(F a b)^[n] 1⌋).subset ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨Int.floor_mono (sub_le_sub ((F_mono h).iterate n |>.monotone <| hx.1.1) hx.1.2.le),
      Int.floor_mono ((sub_le_self _ hx.1.1).trans (((F_mono h).iterate n).monotone hx.1.2.le))⟩
  · intro x hx y hy he
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · have hlt := disp_lt h hn (T x) (e hx) hxy
      rw [e hy, he] at hlt
      exact False.elim (lt_irrefl _ hlt)
    · exact hxy
    · have hlt := disp_lt h hn (T y) (e hy) hxy
      rw [e hx, he] at hlt
      exact False.elim (lt_irrefl _ hlt)

lemma fixed_exists (a b : ℝ) : (pts a b 1).Nonempty := by
  let g (t : ℝ) := F a b t - t
  have hc : Continuous g := (continuous_F _ _).sub continuous_id
  have hg : g 1 = g 0 + 1 := by
    simp [g, F]; ring
  have h0 := Int.le_ceil (g 0)
  have h1 := Int.ceil_lt_add_one (g 0)
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (↑⌈g 0⌉ : ℝ) ∈ Icc (g 0) (g 1) from ⟨h0,hg.symm ▸ h1.le⟩)
  refine ⟨Int.fract x, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  have hh : returns a b 1 x := Int.fract_eq_fract.mpr ⟨⌈g 0⌉,hx⟩
  rw [returns, iter_eq a b 1 (Int.fract_fract x), Int.fract_fract]
  exact hh

/-- An upward-crossing continuous map has iterates escaping every bounded
interval on the right of a fixed point at the origin. -/
lemma drift {g : ℝ → ℝ} (hc : Continuous g) (h0 : g 0 = 0)
    (hgt : ∀ t : ℝ, 0 < t → t < g t) (hx : 0 < x) (hx1 : x < 1) :
    ∃ m : ℕ, 0 < m ∧ ∃ t ∈ Ioo 0 x, g^[m] t - t = 1 := by
  obtain ⟨z,hz,hzmin⟩ :=
    (isCompact_Icc : IsCompact (Icc x (2:ℝ))).exists_isMinOn
      ⟨x,le_rfl,by linarith⟩ (hc.sub continuous_id).continuousOn
  have he : 0 < g z - z := sub_pos.mpr (hgt z (hx.trans_le hz.1))
  obtain ⟨m,hm⟩ := exists_nat_gt ((2-x)/(g z - z))
  rw [div_lt_iff₀ he] at hm
  have hm0 : 0 < m := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hm
    linarith
  have hbd (k : ℕ) : 2 < g^[k] x ∨
      x + k * (g z - z) ≤ g^[k] x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply']
      rcases lt_or_ge 2 (g^[k] x) with h2 | h2
      · exact Or.inl (h2.trans (hgt _ (by linarith)))
      have hi := ih.resolve_left h2.not_gt
      have hb : x ≤ g^[k] x := le_trans (le_add_of_nonneg_right (by positivity)) hi
      have hinc : g z - z ≤ g (g^[k] x) - g^[k] x := hzmin (show g^[k] x ∈ Icc x 2 from ⟨hb,h2⟩)
      right
      push_cast
      linarith
  have hlarge : 2 < g^[m] x := (hbd m).elim id (by intro h; linarith)
  have he0 : g^[m] 0 = 0 := (show IsFixedPt g 0 from h0).isPeriodicPt m
  have hmid := intermediate_value_Ioo hx.le ((hc.iterate m).sub continuous_id).continuousOn
  obtain ⟨t,ht,hte⟩ := hmid
    (show (1:ℝ) ∈ Ioo (g^[m] 0 - 0) (g^[m] x - x) from ⟨by linarith, by linarith⟩)
  exact ⟨m,hm0,t,ht,hte⟩

/-- On either side of any periodic point there is an arbitrarily close
periodic point. We use this only at finitely many short cycles. -/
lemma periodic_neighbor (h : Dynamics a b) (hn : 0 < n) (hr : returns a b n x)
    {d t : ℝ} (hd : d = 1 ∨ d = -1) (ht : 0 < t) (ht1 : t < 1) :
    ∃ m : ℕ, 0 < m ∧ ∃ u ∈ Ioo 0 t, returns a b m (x + d*u) := by
  have hd2 : d*d = 1 := by rcases hd with e | e <;> rw [e] <;> norm_num
  have eg (z : ℝ) : d*(d*z) = z := by rw [← mul_assoc,hd2,one_mul]
  let g (s : ℝ) := d*((F a b)^[n] (x+d*s) - (F a b)^[n] x)
  have hc : Continuous g :=
    continuous_const.mul ((((continuous_F a b).iterate n).comp
      (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const)
  have h0 : g 0 = 0 := by simp [g]
  have hgt (s : ℝ) (hs : 0 < s) : s < g s := by
    apply sub_pos.mp
    refine cross (g := fun z => g z - z) (hc.sub continuous_id) ?_
      (by simp [h0]) hs
    intro z hz
    have hh : (F a b)^[n] (x+d*z) - (F a b)^[n] x = d*z := by
      have e : g z = z := sub_eq_zero.mp hz
      exact (eg _).symm.trans (congrArg (d * ·) e)
    have hret : returns a b n (x+d*z) := by
      obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp hr
      exact Int.fract_eq_fract.mpr ⟨k,by linarith⟩
    obtain ⟨hg,hp⟩ := h.repels hn hret
    refine ⟨P a b n (x+d*z)-1,sub_pos.mpr hp,?_⟩
    have hct : Continuous (fun u : ℝ => x+d*u) := by fun_prop
    filter_upwards [hct.continuousAt.eventually (affine_iter hg n)] with v hv
    change (F a b)^[n] (x+d*v) - (F a b)^[n] (x+d*z) =
      P a b n (x+d*z) * ((x+d*v) - (x+d*z)) at hv
    unfold g
    rw [show (F a b)^[n] (x+d*v) - (F a b)^[n] x =
      d*(P a b n (x+d*z)*(v-z)+z) by linarith, eg]
    ring
  have hg (k : ℕ) (u : ℝ) :
      (F a b)^[n*k] (x+d*u) - (F a b)^[n*k] x = d*g^[k] u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,iterate_add_apply,
        show (F a b)^[n*k] (x+d*u) = (F a b)^[n*k] x + d*g^[k] u by linarith]
      have hret := (returns_iff a b (n*k) x).mpr (((returns_iff a b n x).mp hr).mul_const k)
      rw [iter_diff a b n hret, iterate_succ_apply']
      exact (eg _).symm
  obtain ⟨k,hk,u,hu,hu'⟩ := drift hc h0 hgt ht ht1
  refine ⟨n*k,by positivity,u,hu,?_⟩
  have hret := (returns_iff a b (n*k) x).mpr (((returns_iff a b n x).mp hr).mul_const k)
  obtain ⟨m,hm⟩ := Int.fract_eq_fract.mp hret
  have he := hg k u
  rw [show g^[k] u = u+1 by linarith] at he
  apply Int.fract_eq_fract.mpr
  rcases hd with hd | hd
  · refine ⟨m+1, ?_⟩
    rw [hd] at he ⊢
    push_cast; linarith
  · refine ⟨m-1, ?_⟩
    rw [hd] at he ⊢
    push_cast; linarith

def short (a b : ℝ) (N : ℕ) : Set ℝ := ⋃ k ∈ Icc 1 N, pts a b k

lemma short_def {N : ℕ} : x ∈ short a b N ↔
    ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ x ∈ Ico 0 1 ∧ returns a b n x := by
  simp only [short,mem_iUnion,mem_Icc,pts,mem_ofPred_eq]
  exact ⟨fun ⟨k,⟨hp,hle⟩,h⟩ => ⟨k,hp,hle,h⟩,fun ⟨k,hp,hle,h⟩ => ⟨k,⟨hp,hle⟩,h⟩⟩

lemma finite_short (h : Dynamics a b) (N : ℕ) : (short a b N).Finite :=
  (Set.finite_Icc (1:ℕ) N).biUnion fun _ hn => finite_pts h hn.1

lemma short_mono {M N : ℕ} (hmn : M ≤ N) : short a b M ⊆ short a b N := by
  intro t ht
  obtain ⟨k,hk,hle,he⟩ := short_def.mp ht
  exact short_def.mpr ⟨k,hk,hle.trans hmn,he⟩

lemma short_fract (hn : 0 < n) (hr : returns a b n x) :
    Int.fract x ∈ short a b n := by
  refine short_def.mpr ⟨n,hn,le_rfl,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
  rw [returns, iter_eq a b n (Int.fract_fract x), Int.fract_fract]
  exact hr

lemma short_iter {N : ℕ} (hx : Int.fract x ∈ short a b N) (i : ℕ) :
    Int.fract ((F a b)^[i] x) ∈ short a b N := by
  obtain ⟨k,hk,hle,_,he⟩ := short_def.mp hx
  rw [returns, iter_eq a b k (Int.fract_fract x), Int.fract_fract] at he
  exact short_mono hle (short_fract hk (returns_apply (show returns a b k x from he) i))

def ratio (b : ℝ) : ℝ := 2*(1+b) / (2*(1-b))

lemma one_le_ratio (h : Dynamics a b) : 1 ≤ ratio b := by
  rw [ratio,le_div_iff₀ (by linarith [h.upper] : 0 < 2*(1-b))]
  linarith [h.lower]

lemma w_ratio (h : Dynamics a b) (x y : ℝ) : w b y ≤ w b x * ratio b := by
  have he : 0 < 2 * (1-b) := by linarith [h.upper]
  have hp := one_le_ratio h
  refine (slope_bounds h y).2.trans ?_
  calc
    _ = 2*(1-b)*ratio b := (mul_div_cancel₀ _ he.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (slope_bounds h x).1 (by linarith)

/-- There is a common factor of expansion on periodic orbits. On long
cycles we can afford to lose two factors of the slope ratio. -/
lemma periodic_bound (h : Dynamics a b) :
    ∃ (q : ℝ) (N : ℕ), 1 < q ∧
      ∀ {n x}, 0 < n → returns a b n x →
        q ≤ P a b n x ∧ (Int.fract x ∈ short a b N ∨ q * ratio b ^ 2 ≤ P a b n x) := by
  obtain ⟨N,hN⟩ := h.large (2 * ratio b ^ 2)
  let S := insert (2:ℝ) (⋃ k ∈ Icc 1 N, P a b k '' pts a b k)
  have hS : S.Finite := ((Set.finite_Icc (1:ℕ) N).biUnion fun k hk =>
    (finite_pts h (show 0 < k from hk.1)).image (P a b k)).insert _
  obtain ⟨q,hq,hqmin⟩ := hS.isCompact.exists_isLeast ⟨2,mem_insert _ _⟩
  have hq1 : 1 < q := by
    rcases mem_insert_iff.mp hq with he | he
    · linarith
    obtain ⟨k,he⟩ := mem_iUnion.mp he
    obtain ⟨hk,x,hx,rfl⟩ := mem_iUnion.mp he
    exact (h.repels hk.1 hx.2).2
  refine ⟨q,N,hq1,?_⟩
  intro n x hn hr
  have hp := (returns_iff _ _ _ _).mp hr
  let k := minimalPeriod (circleMap a b) (Int.fract x)
  have hk : 0 < k := hp.minimalPeriod_pos hn
  have hkr : returns a b k x := (returns_iff _ _ _ _).mpr (isPeriodicPt_minimalPeriod _ _)
  have hge : P a b k x ≤ P a b n x := by
    obtain ⟨m,hm⟩ := hp.minimalPeriod_dvd
    change n = k*m at hm
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun e => by simp [e] at hm; omega)
    rw [hm, P_mul hkr m]
    simpa using pow_le_pow_right₀ (h.repels hk hkr).2.le hm1
  rcases le_total k N with hle | hle
  · refine ⟨le_trans ?_ hge,Or.inl (short_mono hle (short_fract hk hkr))⟩
    rw [← P_eq_of_fract a b k (Int.fract_fract x)]
    apply hqmin
    right
    refine mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨⟨hk,hle⟩,_,?_,rfl⟩⟩
    exact ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,by
      rw [returns, iter_eq a b k (Int.fract_fract x), Int.fract_fract]; exact hkr⟩
  · have hb := (hN k hle x hk rfl).trans hge
    have hq2 : q ≤ 2 := hqmin (mem_insert _ _)
    have hD : 1 ≤ ratio b ^ 2 := one_le_pow₀ (one_le_ratio h)
    exact ⟨by linarith,Or.inr (le_trans (mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)) hb)⟩

def inside (x y z : ℝ) := (x < z ∧ z < y) ∨ (y < z ∧ z < x)

def clear (a b : ℝ) (M : ℕ) (x y : ℝ) :=
  ∀ z, inside x y z → Int.fract z ∉ short a b M

lemma local_w (b : ℝ) (hy : regular y) : ∀ᶠ z in 𝓝 y, w b z = w b y := by
  have hc := continuousAt_fract (show y ≠ ↑⌊y⌋ from sub_ne_zero.mp hy.1)
  rcases lt_or_gt_of_ne hy.2 with e | e
  · filter_upwards [hc.eventually (gt_mem_nhds e)] with z hz
    simp only [w,OMA.S_mo_508109.slope, if_true, e,show Int.fract z < 1/2 from hz]
  · filter_upwards [hc.eventually (lt_mem_nhds e)] with z hz
    simp only [w,OMA.S_mo_508109.slope, if_false, e.not_gt,(show 1/2 < Int.fract z from hz).not_gt]

/-- Bracket each short periodic point on both sides by nearby periodic
cuts. A segment with no cut in its interior and a short periodic
endpoint then sees no distortion at all. -/
lemma guards (h : Dynamics a b) (N : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ {x y : ℝ}, Int.fract y ∈ short a b N →
      clear a b M x y → w b x = w b y := by
  have ev : ∀ᶠ M : ℕ in atTop, ∀ y ∈ short a b N,
      ∀ x : ℝ, clear a b M x y → w b x = w b y := by
    refine (eventually_all_finite (finite_short h N)).mpr ?_
    intro y hy
    obtain ⟨n,hn,_,_,hr⟩ := short_def.mp hy
    obtain ⟨t,ht,htw⟩ := Metric.eventually_nhds_iff.mp (local_w b ((h.repels hn hr).1 0))
    let δ := min t (1/2)
    have hd : 0 < δ := by unfold δ; positivity
    have hd1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨k,hk,u,hu,hu'⟩ := periodic_neighbor h hn hr (Or.inl rfl : (1:ℝ) = 1 ∨ _)
      hd hd1
    obtain ⟨j,hj,v,hv,hv'⟩ := periodic_neighbor h hn hr (Or.inr rfl : (-1:ℝ) = 1 ∨ _)
      hd hd1
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j] with M hMk hMj x hx
    apply htw
    have h₁ : x ≤ y+1*u := by
      by_contra! e
      exact hx _ (Or.inr ⟨by linarith [hu.1],e⟩) (short_mono hMk (short_fract hk hu'))
    have h₂ : y+ -1*v ≤ x := by
      by_contra! e
      exact hx _ (Or.inl ⟨e,by linarith [hv.1]⟩) (short_mono hMj (short_fract hj hv'))
    rw [iterate_zero_apply,Real.dist_eq,abs_lt]
    have hdt : δ ≤ t := min_le_left _ _
    constructor <;> linarith [hu.2,hv.2]
  obtain ⟨M,hM,hM'⟩ := ((eventually_ge_atTop 1).and ev).exists
  refine ⟨M,hM,?_⟩
  intro x y hy hc
  have eq := hM' _ hy (x - ↑⌊y⌋) (by
    intro z hz
    rw [← Int.fract_add_intCast z ⌊y⌋]
    apply hc
    have he := Int.fract_add_floor y
    rcases hz with hz | hz
    · left; constructor <;> linarith
    · right; constructor <;> linarith)
  simpa only [w,Int.fract_sub_intCast,Int.fract_fract] using eq

variable {M : ℕ} {l u z : ℝ}

/-- The open arc and all of its integer translates. -/
def arc (l u : ℝ) : Set ℝ :=
  {x | ∃ m : ℤ, x ∈ Ioo (l+m) (u+m)}

structure Gap (a b : ℝ) (M : ℕ) (l u : ℝ) : Prop where
  left : Int.fract l ∈ short a b M
  right : Int.fract u ∈ short a b M
  disjoint : ∀ x ∈ Ioo l u, Int.fract x ∉ short a b M

lemma Gap.shift (g : Gap a b M l u) (m : ℤ) : Gap a b M (l+m) (u+m) := by
  refine ⟨by simpa using g.left, by simpa using g.right, ?_⟩
  intro t ht
  rw [← Int.fract_sub_intCast t m]
  exact g.disjoint _ ⟨by linarith [ht.1],by linarith [ht.2]⟩

lemma Gap.avoids (g : Gap a b M l u) (hx : x ∈ arc l u) :
    Int.fract x ∉ short a b M := by
  obtain ⟨m,hm⟩ := hx
  exact (g.shift m).disjoint _ hm

lemma arc_eq (he : Int.fract x = Int.fract y) (hy : y ∈ arc l u) : x ∈ arc l u := by
  obtain ⟨m,hm⟩ := Int.fract_eq_fract.mp he
  obtain ⟨k,hk⟩ := hy
  exact ⟨k+m,by push_cast; linarith [hk.1],by push_cast; linarith [hk.2]⟩

lemma Gap.capture (g : Gap a b M l u) (hx : Int.fract x ∉ short a b M)
    (hc : clear a b M x y) (hi : inside x y z) (hz : z ∈ arc l u) : x ∈ arc l u := by
  obtain ⟨m,hm⟩ := hz
  have ht := g.shift m
  have hn : x ≠ l + ↑m := fun e => hx (e.symm ▸ ht.left)
  have hn' : x ≠ u + ↑m := fun e => hx (e.symm ▸ ht.right)
  refine ⟨m,?_,?_⟩
  · rcases hi with h | h
    · by_contra! e
      exact hc _ (Or.inl ⟨e.lt_of_ne hn,hm.1.trans h.2⟩) ht.left
    · exact hm.1.trans h.2
  · rcases hi with h | h
    · exact h.1.trans hm.2
    · by_contra! e
      exact hc _ (Or.inr ⟨h.1.trans hm.2,e.lt_of_ne hn'.symm⟩) ht.right

def edges (a b : ℝ) (M : ℕ) : Set ℝ :=
  ⋃ k ∈ Icc (-1:ℤ) 1, (fun t : ℝ => t + k) '' short a b M

lemma edge_short (hx : x ∈ edges a b M) : Int.fract x ∈ short a b M := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  obtain ⟨_,y,hy,rfl⟩ := mem_iUnion.mp hk
  obtain ⟨_,_,_,hb,_⟩ := short_def.mp hy
  rw [Int.fract_add_intCast,Int.fract_eq_self.mpr hb]
  exact hy

lemma finite_edges (h : Dynamics a b) (M : ℕ) : (edges a b M).Finite :=
  (Set.finite_Icc (-1:ℤ) 1).biUnion fun k _ => (finite_short h M).image (fun t : ℝ => t + k)

def fiber (p : ℝ) : Set ℝ := {x | Int.fract x = p}

def gaps (a b : ℝ) (M : ℕ) : Set (ℝ × ℝ) :=
  {p | p ∈ edges a b M ×ˢ edges a b M ∧ Gap a b M p.1 p.2}

def cells (a b : ℝ) (M : ℕ) : Set (Set ℝ) :=
  (fiber '' short a b M) ∪ ((fun p : ℝ × ℝ => arc p.1 p.2) '' gaps a b M)

lemma finite_cells (h : Dynamics a b) (M : ℕ) : (cells a b M).Finite := by
  have he := finite_edges h M
  have hg : (gaps a b M).Finite := (he.prod he).subset fun _ hp => hp.1
  exact ((finite_short h M).image fiber).union (hg.image _)

lemma cover (h : Dynamics a b) (hM : 1 ≤ M) (x : ℝ) :
    ∃ I ∈ cells a b M, x ∈ I := by
  by_cases hx : Int.fract x ∈ short a b M
  · exact ⟨_,Or.inl ⟨_,hx,rfl⟩,rfl⟩
  obtain ⟨p,hp⟩ := fixed_exists a b
  have hp' : p ∈ short a b M := short_def.mpr ⟨1,by decide,hM,hp⟩
  have hm : p + (-1:ℤ) ∈ edges a b M := mem_iUnion.mpr
    ⟨-1,mem_iUnion.mpr ⟨⟨le_rfl,by norm_num⟩,_,hp',rfl⟩⟩
  have hq : p + (1:ℤ) ∈ edges a b M := mem_iUnion.mpr
    ⟨1,mem_iUnion.mpr ⟨⟨by norm_num,le_rfl⟩,_,hp',rfl⟩⟩
  have hL : p + (-1:ℤ) < Int.fract x := by
    push_cast; linarith [hp.1.2,Int.fract_nonneg x]
  have hU : Int.fract x < p + (1:ℤ) := by
    push_cast; linarith [hp.1.1,Int.fract_lt_one x]
  have he := finite_edges h M
  obtain ⟨l,⟨hl,hl'⟩,hmax⟩ := (he.inter_of_left (Iio (Int.fract x))).isCompact.exists_isGreatest
    ⟨_,hm,hL⟩
  obtain ⟨u,⟨hu,hu'⟩,hmin⟩ := (he.inter_of_left (Ioi (Int.fract x))).isCompact.exists_isLeast
    ⟨_,hq,hU⟩
  change l < Int.fract x at hl'
  change Int.fract x < u at hu'
  have hg : Gap a b M l u := by
    refine ⟨edge_short hl,edge_short hu,?_⟩
    intro z hz hzs
    have hlb : p + (-1:ℤ) ≤ l := hmax ⟨hm,hL⟩
    have hub : u ≤ p + (1:ℤ) := hmin ⟨hq,hU⟩
    have hzi : ⌊z⌋ ∈ Icc (-1:ℤ) 1 := by
      have hh : ⌊z⌋ < 2 := Int.floor_lt.mpr (by push_cast at *; linarith [hp.1.2,hz.2])
      exact ⟨Int.le_floor.mpr (by push_cast at *; linarith [hp.1.1,hz.1]),by omega⟩
    have hze : z ∈ edges a b M := mem_iUnion.mpr
      ⟨⌊z⌋,mem_iUnion.mpr ⟨hzi,_,hzs,Int.fract_add_floor z⟩⟩
    rcases lt_trichotomy z (Int.fract x) with e | e | e
    · exact hz.1.not_ge (hmax ⟨hze,e⟩)
    · apply hx
      rwa [e,Int.fract_fract] at hzs
    · exact hz.2.not_ge (hmin ⟨hze,e⟩)
  refine ⟨arc l u,Or.inr ⟨(l,u),⟨⟨hl,hu⟩,hg⟩,rfl⟩,⌊x⌋,?_,?_⟩
  · linarith [Int.fract_add_floor x]
  · linarith [Int.fract_add_floor x]

variable {i j : ℕ} {I : Set ℝ}

structure First (a b : ℝ) (I : Set ℝ) (n : ℕ) (x : ℝ) : Prop where
  pos : 0 < n
  start : x ∈ I
  finish : (F a b)^[n] x ∈ I
  earlier : ∀ i, 0 < i → i < n → (F a b)^[i] x ∉ I

/-- Since cuts are forward invariant and the lift is increasing, the
image of a returning gap covers the entire target gap. Thus this
branch closes up at a periodic point, possibly at an endpoint. -/
lemma closes (h : Dynamics a b) (g : Gap a b M l u) (v : First a b (arc l u) n x) :
    ∃ y : ℝ, returns a b n y ∧
      ∀ z, inside ((F a b)^[n] x) ((F a b)^[n] y) z → z ∈ arc l u := by
  obtain ⟨i,hi⟩ := v.start
  obtain ⟨j,hj⟩ := v.finish
  have gi := g.shift i
  have gj := g.shift j
  have hf := (F_mono h).iterate n
  have hlo : (F a b)^[n] (l+i) ≤ l+j := by
    by_contra! e
    exact gj.disjoint _ ⟨e,(hf hi.1).trans hj.2⟩ (short_iter gi.left n)
  have hhi : u+j ≤ (F a b)^[n] (u+i) := by
    by_contra! e
    exact gj.disjoint _ ⟨hj.1.trans (hf hi.2),e⟩ (short_iter gi.right n)
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc (hi.1.trans hi.2).le
    (((continuous_F a b).iterate n).sub continuous_id).continuousOn
    (show (↑j - ↑i : ℝ) ∈ Icc ((F a b)^[n] (l+i) - (l+i))
      ((F a b)^[n] (u+i) - (u+i)) from ⟨by linarith, by linarith⟩)
  change (F a b)^[n] y - y = ↑j - ↑i at he
  refine ⟨y,Int.fract_eq_fract.mpr ⟨j-i,by push_cast; exact he⟩,?_⟩
  intro z hz
  refine ⟨j,?_⟩
  rcases hz with hh | hh
  · exact ⟨hj.1.trans hh.1,by linarith [hh.2,hy.2]⟩
  · exact ⟨by linarith [hh.1,hy.1],hh.2.trans hj.2⟩

lemma inside_iter (h : Dynamics a b) {i : ℕ}
    (hi : inside ((F a b)^[i] x) ((F a b)^[i] y) z) (m : ℕ) :
    inside ((F a b)^[m+i] x) ((F a b)^[m+i] y) ((F a b)^[m] z) := by
  rw [iterate_add_apply,iterate_add_apply]
  have hf := (F_mono h).iterate m
  rcases hi with hi | hi
  · exact Or.inl ⟨hf hi.1,hf hi.2⟩
  · exact Or.inr ⟨hf hi.1,hf hi.2⟩

def closesAt (a b : ℝ) (I : Set ℝ) (n : ℕ) (x y : ℝ) : Prop :=
  ∀ z, inside ((F a b)^[n] x) ((F a b)^[n] y) z → z ∈ I

lemma enters (h : Dynamics a b) (hc : closesAt a b I n x y) (hi : i ≤ n)
    (hz : inside ((F a b)^[i] x) ((F a b)^[i] y) z) :
    (F a b)^[n-i] z ∈ I := by
  apply hc
  simpa only [Nat.sub_add_cancel hi] using inside_iter h hz (n-i)

lemma avoids_cuts (h : Dynamics a b) (g : Gap a b M l u)
    (hc : closesAt a b (arc l u) n x y) (hi : i ≤ n) :
    clear a b M ((F a b)^[i] x) ((F a b)^[i] y) := by
  intro z hz he
  exact g.avoids (enters h hc hi hz) (short_iter he (n-i))

/-- The intervening open strips at distinct times are disjoint modulo 1:
a common point would carry the earlier strip into the target too soon. -/
lemma no_overlap (h : Dynamics a b) (g : Gap a b M l u) (v : First a b (arc l u) n x)
    (hc : closesAt a b (arc l u) n x y) (hij : i < j) (hj : j < n) {t : ℝ}
    (hz : inside ((F a b)^[i] x) ((F a b)^[i] y) z)
    (ht : inside ((F a b)^[j] x) ((F a b)^[j] y) t) :
    Int.fract z ≠ Int.fract t := by
  intro he
  let k := n-j+i
  have hkn : k < n := by unfold k; omega
  have hkp : 0 < k := by unfold k; omega
  have hx : Int.fract ((F a b)^[k] x) ∉ short a b M := by
    intro hx
    have hh := short_iter hx (n-k)
    rw [← iterate_add_apply,Nat.sub_add_cancel hkn.le] at hh
    exact g.avoids v.finish hh
  apply v.earlier k hkp hkn
  exact g.capture hx (avoids_cuts h g hc hkn.le) (inside_iter h hz (n-j))
    (arc_eq (iter_eq a b (n-j) he) (enters h hc hj.le ht))

lemma w_break_lt (hy : regular y) (hlt : x < y) (hw : w b x ≠ w b y) :
    ∃ z, x < z ∧ z < y ∧ Int.fract z ∈ ({0,1/2} : Finset ℝ) := by
  rcases (Int.floor_mono hlt.le).eq_or_lt with he | he
  · have hxy : Int.fract x < Int.fract y := by
      unfold Int.fract; rw [he]; linarith
    have h₁ : Int.fract x < 1/2 := by
      by_contra! e
      exact hw (by simp only [w,OMA.S_mo_508109.slope,e.not_gt,(e.trans_lt hxy).not_gt,if_false])
    have h₂ : 1/2 < Int.fract y := by
      by_contra! e
      exact hw (by simp only [w,OMA.S_mo_508109.slope,h₁,e.lt_of_ne hy.2,if_true])
    have hf : Int.fract x + ↑⌊y⌋ = x := he ▸ Int.fract_add_floor x
    refine ⟨1/2 + ↑⌊y⌋,by linarith, by linarith [Int.fract_add_floor y],?_⟩
    rw [Int.fract_add_intCast,Int.fract_eq_self.mpr (by norm_num : (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2 < 1)]
    simp
  · have hy' : (⌊y⌋ : ℝ) < y :=
      (Int.floor_le y).lt_of_ne (Ne.symm (sub_ne_zero.mp hy.1))
    exact ⟨↑⌊y⌋,Int.floor_lt.mp he,hy',by simp⟩

lemma w_break (hx : regular x) (hy : regular y) (hw : w b x ≠ w b y) :
    ∃ z, inside x y z ∧ Int.fract z ∈ ({0,1/2} : Finset ℝ) := by
  rcases lt_or_gt_of_ne (show x ≠ y by intro e; exact hw (congrArg _ e)) with h | h
  · obtain ⟨z,h1,h2,h3⟩ := w_break_lt hy h hw
    exact ⟨z,Or.inl ⟨h1,h2⟩,h3⟩
  · obtain ⟨z,h1,h2,h3⟩ := w_break_lt hx h hw.symm
    exact ⟨z,Or.inr ⟨h1,h2⟩,h3⟩

/-- Only two slope factors can differ between a first-return segment
and its periodic shadow, one for each breakpoint. -/
lemma distortion (h : Dynamics a b) (g : Gap a b M l u) (v : First a b (arc l u) n x)
    (hx : good a b x) (hy : good a b y) (hc : closesAt a b (arc l u) n x y) :
    P a b n y ≤ P a b n x * ratio b ^ 2 := by
  classical
  let X (i : ℕ) := w b ((F a b)^[i] x)
  let Y (i : ℕ) := w b ((F a b)^[i] y)
  let B := (Finset.range n).filter (fun i => X i ≠ Y i)
  have he (i : ℕ) (hi : i ∈ B) :
      ∃ z, inside ((F a b)^[i] x) ((F a b)^[i] y) z ∧
        Int.fract z ∈ ({0,1/2} : Finset ℝ) :=
    w_break (hx i) (hy i) (show w b _ ≠ w b _ from (Finset.mem_filter.mp hi).2)
  choose! Z hZ hB using he
  have hn : ∀ i ∈ B, i < n := fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hcard : B.card ≤ 2 := by
    have hle : B.card ≤ ({0,1/2} : Finset ℝ).card := by
      refine Finset.card_le_card_of_injOn (fun i => Int.fract (Z i)) (fun i hi => hB i hi) ?_
      intro i hi j hj eq
      rcases lt_trichotomy i j with hh | hh | hh
      · exact (no_overlap h g v hc hh (hn j hj) (hZ i hi) (hZ j hj) eq).elim
      · exact hh
      · exact (no_overlap h g v hc hh (hn i hi) (hZ j hj) (hZ i hi) eq.symm).elim
    norm_num at hle
    exact hle
  calc
    _ ≤ ∏ i ∈ Finset.range n, X i * (if X i ≠ Y i then ratio b else 1) := by
      refine Finset.prod_le_prod (fun i _ => (w_pos h _).le) ?_
      intro i _
      split_ifs with hne
      · exact w_ratio h _ _
      · rw [mul_one,not_ne_iff.mp hne]
    _ = P a b n x * ratio b ^ B.card := by
      rw [Finset.prod_mul_distrib,← Finset.prod_filter, Finset.prod_const]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_ratio h) hcard) (P_pos h _ _).le

lemma expanding_cover (h : Dynamics a b) :
    ∃ (q : ℝ) (W : Finset (Set ℝ)), 1 < q ∧ (∀ t, ∃ I ∈ W, t ∈ I) ∧
      ∀ I ∈ W, ∀ {n x}, good a b x → First a b I n x → q ≤ P a b n x := by
  classical
  obtain ⟨q,N,hq,hb⟩ := periodic_bound h
  obtain ⟨M,hM,hg⟩ := guards h N
  refine ⟨q,(finite_cells h M).toFinset,hq,?_,?_⟩
  · intro t
    obtain ⟨I,hI,hi⟩ := cover h hM t
    exact ⟨I,(Set.Finite.mem_toFinset _).mpr hI,hi⟩
  intro I hI n x hx v
  rcases (Set.Finite.mem_toFinset (finite_cells h M)).mp hI with ⟨p,_,rfl⟩ | ⟨⟨l,u⟩,hp,rfl⟩
  · have hr : returns a b n x := Eq.trans (show Int.fract ((F a b)^[n] x) = p from v.finish)
      (show Int.fract x = p from v.start).symm
    exact (hb v.pos hr).1
  · have g : Gap a b M l u := hp.2
    obtain ⟨y,hr,hc⟩ := closes h g v
    obtain ⟨hy,hp⟩ := hb v.pos hr
    rcases hp with hs | hl
    · have he : P a b n x = P a b n y := by
        refine Finset.prod_congr rfl ?_
        intro i hi
        exact hg (short_iter hs i) (avoids_cuts h g hc (Finset.mem_range.mp hi).le)
      exact he.symm ▸ hy
    · have hp : 0 < ratio b := zero_lt_one.trans_le (one_le_ratio h)
      have hd := distortion h g v hx (h.repels v.pos hr).1 hc
      exact le_of_mul_le_mul_right (hl.trans hd) (sq_pos_of_pos hp)

variable {q : ℝ} {m : ℕ}

/-- A good orbit segment covered by at most `k` sets with uniformly
expanding first returns. The sets need not be disjoint. -/
def Segment (a b q : ℝ) (k n : ℕ) (x : ℝ) :=
  good a b x ∧ ∃ W : Finset (Set ℝ), W.card ≤ k ∧
    (∀ i < n, ∃ I ∈ W, (F a b)^[i] x ∈ I) ∧
    ∀ I ∈ W, ∀ {r y}, good a b y → First a b I r y → q ≤ P a b r y

lemma Segment.zero (s : Segment a b q 0 n x) : n = 0 := by
  obtain ⟨_,W,hW,hc,_⟩ := s
  by_contra! e
  obtain ⟨I,hI,_⟩ := hc 0 (Nat.pos_of_ne_zero e)
  exact (Finset.card_pos.mpr ⟨I,hI⟩).not_ge hW

lemma Segment.tail (s : Segment a b q k n x) (hj : j ≤ n) :
    Segment a b q k (n-j) ((F a b)^[j] x) := by
  obtain ⟨hg,W,hW,hc,he⟩ := s
  refine ⟨good_iter hg j,W,hW,?_,he⟩
  intro i hi
  rw [← iterate_add_apply]
  exact hc _ (by omega)

/-- Either peel off a first return of length at most `m`, or the next
`m` positions after the first one use one fewer set. -/
lemma Segment.alt (s : Segment a b q (k+1) n x) (hm : m < n) :
    (∃ j : ℕ, 0 < j ∧ j ≤ m ∧ q ≤ P a b j x) ∨ Segment a b q k m (F a b x) := by
  classical
  obtain ⟨hg,W,hW,hc,he⟩ := s
  obtain ⟨I,hI,hx⟩ := hc 0 (by omega)
  by_cases hv : ∃ j : ℕ, 0 < j ∧ j ≤ m ∧ (F a b)^[j] x ∈ I
  · have hh := Nat.find_spec hv
    refine Or.inl ⟨_,hh.1,hh.2.1,he I hI hg ⟨hh.1,hx,hh.2.2,?_⟩⟩
    intro i hi hi' hix
    exact Nat.find_min hv hi' ⟨hi,by omega,hix⟩
  · right
    refine ⟨good_iter hg 1,W.erase I,?_,?_,?_⟩
    · rw [Finset.card_erase_of_mem hI]; omega
    · intro i hi
      obtain ⟨J,hJ,hj⟩ := hc (i+1) (by omega)
      have hne : J ≠ I := by
        intro e
        exact hv ⟨i+1,by omega,by omega,e ▸ hj⟩
      exact ⟨J,Finset.mem_erase.mpr ⟨hne,hJ⟩,hj⟩
    · intro J hJ
      exact he J (Finset.mem_erase.mp hJ).2

lemma P_step (a b : ℝ) (m : ℕ) (x : ℝ) :
    P a b (m+1) x = w b x * P a b m (F a b x) := by
  rw [Nat.add_comm,P_add]
  simp [P]

lemma lower_bound (h : Dynamics a b) (hq : 1 < q) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n x}, Segment a b q k n x → c ≤ P a b n x := by
  induction k with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro n x s
    simp [s.zero,P]
  | succ k ih =>
    obtain ⟨d,hd,hprev⟩ := ih
    let c := min 1 (2*(1-b)*d)
    have hL : 0 < 2*(1-b) := by linarith [h.upper]
    have hc : 0 < c := lt_min one_pos (mul_pos hL hd)
    refine ⟨c,hc,?_⟩
    intro n x s
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      rcases n with _ | m
      · simpa only [P,Finset.range_zero,Finset.prod_empty] using (min_le_left 1 (2*(1-b)*d))
      rcases s.alt (Nat.lt_succ_self m) with ⟨j,hj,hjm,hpj⟩ | hs
      · have ht := ih (m+1-j) (by omega) (s.tail (j := j) (by omega))
        have hu := mul_le_mul (hq.le.trans hpj) ht hc.le (P_pos h _ _).le
        rw [one_mul,← P_add,Nat.add_sub_of_le (by omega : j ≤ m+1)] at hu
        exact hu
      · rw [P_step]
        exact le_trans (min_le_right _ _) (mul_le_mul (slope_bounds h x).1
          (hprev hs) hd.le (w_pos h x).le)

/-- Uniform divergence follows by induction on the number of cells.
To gain one more factor `q`, either take a short first return, or
use the divergence on a long block missing the initial cell. -/
lemma uniform_growth (h : Dynamics a b) (hq : 1 < q) (k : ℕ) (R : ℝ) :
    ∃ N : ℕ, ∀ {n x}, N ≤ n → Segment a b q k n x → R ≤ P a b n x := by
  induction k generalizing R with
  | zero =>
    refine ⟨1,?_⟩
    intro n x hn s
    have := s.zero
    omega
  | succ k ih =>
    obtain ⟨c,hc,hc'⟩ := lower_bound h hq (k+1)
    let L := 2*(1-b)
    have hL : 0 < L := by unfold L; linarith [h.upper]
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hlevels (m : ℕ) : ∃ N : ℕ, ∀ {n x}, N ≤ n → Segment a b q (k+1) n x →
        c * q^m ≤ P a b n x := by
      induction m with
      | zero =>
        refine ⟨0,?_⟩
        intro n x _ s
        simpa using hc' s
      | succ m hm =>
        obtain ⟨A,hA⟩ := hm
        obtain ⟨B,hB⟩ := ih (c*q^(m+1)/(L*c))
        refine ⟨A+B+1,?_⟩
        intro n x hn s
        rcases s.alt (by omega : B < n) with ⟨j,hj,hjB,hp⟩ | hs
        · have ht := hA (by omega : A ≤ n-j) (s.tail (j := j) (by omega))
          have hu := mul_le_mul hp ht (by positivity) (P_pos h _ _).le
          rw [← P_add,Nat.add_sub_of_le (by omega : j ≤ n)] at hu
          rw [pow_succ]
          linarith
        · have hb := (div_le_iff₀ (mul_pos hL hc)).mp (hB le_rfl hs)
          have ht := hc' (s.tail (j := B+1) (by omega))
          have hh := mul_le_mul (slope_bounds h x).1
            (le_refl (P a b B (F a b x))) (P_pos h _ _).le (w_pos h x).le
          rw [← P_step] at hh
          have hu := mul_le_mul hh ht hc.le (P_pos h _ _).le
          rw [← P_add,Nat.add_sub_of_le (by omega : B+1 ≤ n)] at hu
          exact hb.trans (by unfold L; linarith)
    obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually
      (eventually_ge_atTop (R/c))).exists
    obtain ⟨N,hN⟩ := hlevels m
    refine ⟨N,?_⟩
    intro n x hn s
    have hb := (div_le_iff₀ hc).mp (show R/c ≤ q^m from hm)
    rw [mul_comm] at hb
    exact hb.trans (hN hn s)

lemma exponential (h : Dynamics a b) :
    ∃ C lam : ℝ, 0 < C ∧ 1 < lam ∧ ∀ {x}, good a b x →
      ∀ n : ℕ, C * lam ^ n ≤ P a b n x := by
  obtain ⟨q,W,hq,hW,hret⟩ := expanding_cover h
  have seg {x : ℝ} (hx : good a b x) (n : ℕ) : Segment a b q W.card n x :=
    ⟨hx,W,le_rfl,fun _ _ => hW _,hret⟩
  obtain ⟨c,hc,hc'⟩ := lower_bound h hq W.card
  obtain ⟨N,hN⟩ := uniform_growth h hq W.card 2
  let m := N+1
  let lam := (2:ℝ) ^ (1 / (m:ℝ))
  have hm : 0 < (m:ℝ) := by unfold m; positivity
  have hlam : 1 < lam := Real.one_lt_rpow (by norm_num) (by positivity)
  have hlam' : lam^m = 2 := by
    unfold lam
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),one_div,inv_mul_cancel₀ hm.ne',
      Real.rpow_one]
  refine ⟨c/2,lam,by positivity,hlam,?_⟩
  intro x hx n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases lt_or_ge n m with hn | hn
    · have he := (pow_le_pow_right₀ hlam.le hn.le).trans_eq hlam'
      linarith [mul_le_mul_of_nonneg_left he hc.le,hc' (seg hx n)]
    · have ht := ih (n-m) (by unfold m at *; omega) (good_iter hx m)
      have hb := hN (Nat.le_succ N) (seg hx m)
      have hu := mul_le_mul hb ht (by have := zero_lt_one.trans hlam; positivity)
        (P_pos h _ _).le
      change 2 * (c/2 * lam^(n-m)) ≤ P a b m x * P a b (n-m) ((F a b)^[m] x) at hu
      rw [← P_add,Nat.add_sub_of_le hn] at hu
      refine le_trans (le_of_eq ?_) hu
      rw [show lam^n = lam^m * lam^(n-m) from by rw [← pow_add,Nat.add_sub_of_le hn],hlam']
      ring

end
end TwoSlope

open TwoSlope

theorem OMA.solution : type_of% @OMA.S_mo_508109.main := by
  intro a b hb hb' hrep hlarge
  have hd : Dynamics a b := by
    refine ⟨hb,hb',?_,?_⟩
    · intro n x hn hr
      obtain ⟨hg,hp⟩ := hrep (Int.fract x) ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ n hn
        ((returns_iff _ _ _ _).mp hr)
      rw [P_eq]
      refine ⟨?_,hp⟩
      intro i
      rw [regular,fract_iter]
      exact hg i
    · intro R
      obtain ⟨N,hN⟩ := hlarge R
      refine ⟨N,?_⟩
      intro n hn x hp hmin
      rw [P_eq]
      exact hN _ hn _ ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ hp hmin
  obtain ⟨C,lam,hC,hlam,hexp⟩ := exponential hd
  refine ⟨C,lam,hC,hlam,?_⟩
  intro x hx hg n
  have he := Int.fract_eq_self.mpr hx
  have hgood : good a b x := by
    intro i
    rw [regular,fract_iter,he]
    exact hg i
  simpa only [P_eq,he] using hexp hgood n
