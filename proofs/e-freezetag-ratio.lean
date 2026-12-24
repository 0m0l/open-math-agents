import OMAStatements.S_e_freezetag_ratio
import Mathlib

noncomputable section

namespace OMA.S_e_freezetag_ratio.Disk

open scoped Real

def embed (x : Vec) : ℂ := ⟨x.1, x.2⟩

def rad (x : Vec) : ℝ := ‖embed x‖

def pt (r a : ℝ) : Vec := (r * Real.cos a, r * Real.sin a)

def Dir (d : ℝ) : Prop := d = 1 ∨ d = -1

theorem dir_neg {d : ℝ} (h : Dir d) : Dir (-d) := by
  rcases h with h | h
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h, neg_neg])

theorem dir_abs {d : ℝ} (h : Dir d) (x : ℝ) : |d * x| = |x| := by
  rcases h with rfl | rfl <;> simp

theorem travel_eq (x y : Vec) : travel x y = ‖embed x - embed y‖ := by
  simp only [travel, Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    embed, sq]

theorem travel_nn (x y : Vec) : 0 ≤ travel x y :=
  Real.sqrt_nonneg _

theorem tri_dist (x y z : Vec) : travel x z ≤ travel x y + travel y z := by
  rw [travel_eq, travel_eq, travel_eq]
  calc
    _ = ‖(embed x - embed y) + (embed y - embed z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _

theorem rad_nn (x : Vec) : 0 ≤ rad x := norm_nonneg _

theorem rad_le {x : Vec} (h : sqV x ≤ 1) : rad x ≤ 1 := by
  rw [rad, Complex.norm_def, Real.sqrt_le_iff, one_pow]
  exact ⟨zero_le_one, by simpa only [embed, Complex.normSq_apply, sqV, sq] using h⟩

theorem pt_sq (r s a b : ℝ) :
    travel (pt r a) (pt s b) ^ 2 =
      (r - s) ^ 2 + r * s * (2 - 2 * Real.cos (a-b)) := by
  rw [travel, Real.sq_sqrt (by positivity), Real.cos_sub]
  simp only [pt]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq a + s ^ 2 * Real.sin_sq_add_cos_sq b

theorem on_ray (r s a : ℝ) : travel (pt r a) (pt s a) = |r-s| := by
  apply (sq_eq_sq₀ (travel_nn _ _) (abs_nonneg _)).mp
  rw [pt_sq, sub_self, Real.cos_zero, sq_abs]
  ring

theorem at_zero {r : ℝ} (hr : 0 ≤ r) (a : ℝ) : travel (0,0) (pt r a) = r := by
  have h := on_ray 0 r a
  simpa only [pt, zero_mul, zero_sub, abs_neg, abs_of_nonneg hr] using h

theorem along_arc {r d u : ℝ} (hr : 0 ≤ r) (hd : Dir d) (hu : 0 ≤ u) (a : ℝ) :
    travel (pt r a) (pt r (a+d*u)) ≤ r*u := by
  apply le_of_sq_le_sq _ (mul_nonneg hr hu)
  rw [pt_sq, show a - (a+d*u) = -(d*u) by ring, Real.cos_neg]
  have hcos : 2 - 2*Real.cos (d*u) ≤ u^2 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := d*u)
    rcases hd with rfl | rfl <;> linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left hcos (mul_nonneg hr hr)]

theorem turn (r a : ℝ) {d : ℝ} (hd : Dir d) :
    pt r (a - d*(2*π)) = pt r a := by
  rcases hd with rfl | rfl <;>
    simp [pt, Real.cos_sub_two_pi, Real.sin_sub_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem angle_window (x : Vec) (l : ℝ) :
    ∃ b, l ≤ b ∧ b ≤ l + 2*π ∧ x = pt (rad x) b := by
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico
    (show (0 : ℝ) < 2*π by positivity) (Complex.arg (embed x)) l
  rw [zsmul_eq_mul] at hn
  refine ⟨_, hn.1, hn.2.le, ?_⟩
  rw [pt, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi, rad,
    Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg] <;> rfl

theorem lift_angle (x : Vec) (a l : ℝ) {d : ℝ} (hd : Dir d) :
    ∃ u, l ≤ u ∧ u ≤ l + 2*π ∧ x = pt (rad x) (a+d*u) := by
  rcases hd with rfl | rfl
  · obtain ⟨b,hb,hb',e⟩ := angle_window x (a+l)
    refine ⟨b-a, by linarith, by linarith, ?_⟩
    rw [show a + 1*(b-a) = b by ring]
    exact e
  · obtain ⟨b,hb,hb',e⟩ := angle_window x (a-l-2*π)
    refine ⟨a-b, by linarith, by linarith, ?_⟩
    rw [show a + -1*(a-b) = b by ring]
    exact e

-- The time bound is preserved when a virtual waypoint is removed.
variable {n : ℕ} {p : Fin n → Vec} {S : Finset (Fin n)}

theorem move {x y : Vec} {t T : ℝ} (h : Wake p y S t) (hc : travel x y + t ≤ T) :
    Wake p x S T := by
  have hxy := travel_nn x y
  have triangle (j : Fin n) := tri_dist x y (p j)
  cases h with
  | done ht => exact .done (by linarith)
  | visit i hi A B b hd hu ht ha hb =>
    exact .visit i hi A B b hd hu (by linarith [triangle i]) ha hb

def Two (p : Fin n → Vec) (x : Vec) (S : Finset (Fin n)) (t : ℝ) : Prop :=
  ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ Wake p x A t ∧ Wake p x B t

theorem recruit {x y : Vec} {i : Fin n} {t T : ℝ} (hi : i ∈ S)
    (h : Two p y (S.erase i) t)
    (hc : travel x (p i) + travel (p i) y + t ≤ T) : Wake p x S T := by
  obtain ⟨A,B,hd,hu,ha,hb⟩ := h
  exact .visit i hi A B (travel (p i) y + t) hd hu (by linarith)
    (move ha le_rfl) (move hb le_rfl)

theorem split_work {x : Vec} {t : ℝ} (f g : Fin n → Prop)
    (cover : ∀ i ∈ S, f i ∨ g i)
    (left : ∀ A ⊆ S, (∀ i ∈ A, f i) → Wake p x A t)
    (right : ∀ A ⊆ S, (∀ i ∈ A, g i) → Wake p x A t) : Two p x S t := by
  classical
  let A := S.filter f
  let B := S.filter (fun i => ¬f i)
  refine ⟨A,B,Finset.disjoint_left.mpr ?_,?_,left A (Finset.filter_subset _ _) ?_,
    right B (Finset.filter_subset _ _) ?_⟩
  · intro i hi hj
    exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  · ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    tauto
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i hi
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hi
    exact (cover i hs).resolve_left hn

-- A law gives the two-robot costs, in units of radial width,
-- at the inner edge (i) and at the outer edge (o).
structure Law (t i o : ℝ) : Prop where
  ang : 0 ≤ t
  one : 1 ≤ i
  pos : 0 ≤ o
  ord : o ≤ i
  gap : i ≤ 1 + o
  top : i ≤ 81/50
  slope : 81/50 ≤ o + t/2
  inner : o^2 ≤ (i-1)*(1+2*o+t)
  outer : (1+i)^2 ≤ o*(1+2*i+t)

def frac (i o : ℝ) : ℝ := (1+o-i)/2
def fee (i o : ℝ) : ℝ := i + frac i o

variable {t i o : ℝ}

theorem frac_lo (h : Law t i o) : 0 ≤ frac i o := by
  unfold frac
  linarith only [h.gap]

theorem frac_hi (h : Law t i o) : frac i o ≤ 1/2 := by
  unfold frac
  linarith only [h.ord]

set_option maxHeartbeats 600000 in
theorem mix_square {a b c u v w f g : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hx : a^2 ≤ b*c) (hy : u^2 ≤ v*w) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (f*a+g*u)^2 ≤ (f*b+g*v)*(f*c+g*w) := by
  have cross : 2*a*u ≤ b*w + v*c := by
    apply le_of_sq_le_sq _ (by positivity)
    have hz := mul_le_mul hx hy (sq_nonneg u) (mul_nonneg hb hc)
    linarith only [hz, sq_nonneg (b*w-v*c)]
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg f),
    mul_le_mul_of_nonneg_left hy (sq_nonneg g),
    mul_le_mul_of_nonneg_left cross (mul_nonneg hf hg)]

set_option maxHeartbeats 2000000 in
theorem shorter {u : ℝ} (h : Law t i o) (hu : 0 ≤ u) (hut : u ≤ t) :
    ∃ j q, Law (t-u) j q ∧ j ≤ i + u/2 ∧ q ≤ o + u/2 := by
  by_cases ht : t = 0
  · have he : u = 0 := by linarith
    rw [he, sub_zero]
    exact ⟨i, o, h, by linarith, by linarith⟩
  have hp : 0 < t := lt_of_le_of_ne h.ang (Ne.symm ht)
  let b := u/t
  let a := 1-b
  have hb : 0 ≤ b := div_nonneg hu h.ang
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have hab : a+b = 1 := by unfold a; ring
  have hbt : b*t = u := div_mul_cancel₀ _ ht
  have hat : a*t = t-u := by unfold a; linarith only [hbt]
  have h1 := mul_le_mul_of_nonneg_left h.one ha
  have h2 := mul_le_mul_of_nonneg_left h.pos ha
  have h3 := mul_le_mul_of_nonneg_left h.ord ha
  have h4 := mul_le_mul_of_nonneg_left h.gap ha
  have h5 := mul_le_mul_of_nonneg_left h.top ha
  have h6 := mul_le_mul_of_nonneg_left h.slope ha
  have h7 := mul_le_mul_of_nonneg_left h.slope hb
  have h8 := mul_le_mul_of_nonneg_left h.ord hb
  refine ⟨a*i+b*(81/50), a*o+b*(81/50), ?_, ?_, ?_⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, ?_, ?_⟩
    · have hm := mix_square (sub_nonneg.mpr h.one)
        (show 0 ≤ 1+2*o+t by linarith [h.pos,h.ang])
        (show (0 : ℝ) ≤ 81/50-1 by norm_num)
        (show (0 : ℝ) ≤ 1+2*(81/50) by norm_num) h.inner
        (show (81/50 : ℝ)^2 ≤ (81/50-1)*(1+2*(81/50)) by norm_num) ha hb
      rw [show a*(i-1)+b*(81/50-1) = a*i+b*(81/50)-1 by linarith only [hab],
        show a*(1+2*o+t)+b*(1+2*(81/50)) =
          1+2*(a*o+b*(81/50))+(t-u) by linarith only [hab,hat]] at hm
      exact hm
    · have hm := mix_square h.pos
        (show 0 ≤ 1+2*i+t by linarith [h.one,h.ang])
        (show (0 : ℝ) ≤ 81/50 by norm_num)
        (show (0 : ℝ) ≤ 1+2*(81/50) by norm_num) h.outer
        (show (1+(81/50 : ℝ))^2 ≤ (81/50)*(1+2*(81/50)) by norm_num) ha hb
      rw [show a*(1+i)+b*(1+81/50) = 1+(a*i+b*(81/50)) by linarith only [hab],
        show a*(1+2*i+t)+b*(1+2*(81/50)) =
          1+2*(a*i+b*(81/50))+(t-u) by linarith only [hab,hat]] at hm
      exact hm
  · have hmi : a*i+b*i = i := by rw [← add_mul,hab,one_mul]
    linarith only [h7,h8,hbt,hmi]
  · have hmo : a*o+b*o = o := by rw [← add_mul,hab,one_mul]
    linarith only [h7,hbt,hmo]

-- For an inner start, l is the fraction of the width in the inner part.
theorem inner_cut (h : Law t i o) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ (1+o+t)*l-t ≤ i ∧ 1+o-o*l ≤ i := by
  have hpos : 0 < 1+2*o+t := by linarith [h.pos,h.ang]
  let l := (1+o+t)/(1+2*o+t)
  have eq : l*(1+2*o+t) = 1+o+t := div_mul_cancel₀ _ hpos.ne'
  have last : 1+o-o*l ≤ i := by
    apply (mul_le_mul_iff_left₀ hpos).mp
    have he : o*(l*(1+2*o+t)) = o*(1+o+t) := by rw [eq]
    linarith only [h.inner,he]
  exact ⟨l, div_nonneg (by linarith [h.pos,h.ang]) hpos.le,
    (div_le_iff₀ hpos).mpr (by linarith [h.pos]), by linarith only [last,eq], last⟩

-- For an outer start, l is the fraction in the outer part.
theorem outer_cut (h : Law t i o) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ (1+i)*l ≤ o ∧ 1+i-(t+i)*l ≤ o := by
  have hpos : 0 < 1+2*i+t := by linarith [h.one,h.ang]
  let l := (1+i)/(1+2*i+t)
  have eq : l*(1+2*i+t) = 1+i := div_mul_cancel₀ _ hpos.ne'
  have first : (1+i)*l ≤ o := by
    apply (mul_le_mul_iff_left₀ hpos).mp
    have he : (1+i)*(l*(1+2*i+t)) = (1+i)*(1+i) := by rw [eq]
    linarith only [h.outer,he]
  exact ⟨l, div_nonneg (by linarith [h.one]) hpos.le,
    (div_le_iff₀ hpos).mpr (by linarith [h.one,h.ang]), first, by linarith only [first,eq]⟩

def entry (r R i o : ℝ) : ℝ := r + frac i o * (R-r)

def Arc (a d t : ℝ) (x : Vec) : Prop :=
  ∃ u, 0 ≤ u ∧ u ≤ t ∧ x = pt (rad x) (a+d*u)

def Band (p : Fin n → Vec) (S : Finset (Fin n)) (r R a d t : ℝ) : Prop :=
  ∀ j ∈ S, r ≤ rad (p j) ∧ rad (p j) ≤ R ∧ Arc a d t (p j)

def Crown (p : Fin n → Vec) (S : Finset (Fin n)) : Prop :=
  ∀ {r R a d t i o : ℝ}, 0 ≤ r → r ≤ R → Dir d → Law t i o →
    Band p S r R a d t →
    Wake p (pt (entry r R i o) a) S (R*t + fee i o*(R-r))

variable {r R a d : ℝ}

theorem entry_mem (hr : r ≤ R) (h : Law t i o) :
    r ≤ entry r R i o ∧ entry r R i o ≤ R := by
  unfold entry
  have hw := sub_nonneg.mpr hr
  constructor
  · linarith only [mul_nonneg (frac_lo h) hw]
  · linarith only [mul_le_mul_of_nonneg_right (frac_hi h) hw,hr]

-- If the two robots are x units from the inner circle and y from the outer
-- circle, interpolate the two corner cuts. Both travel costs are convex.
set_option maxHeartbeats 1300000 in
theorem radial_cut {x y : ℝ} (h : Law t i o) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ x+y ∧
      |x-frac i o*q| + fee i o*q - (x+y-q)*t ≤ i*y+o*x ∧
      |x-(q+frac i o*(x+y-q))| + fee i o*(x+y-q) ≤ i*y+o*x := by
  obtain ⟨a,ha,ha',h1,h2⟩ := inner_cut h
  obtain ⟨b,hb,hb',h3,h4⟩ := outer_cut h
  let q := a*y+(1-b)*x
  have hk := frac_lo h
  have hk' : frac i o ≤ 1 := by linarith only [frac_hi h]
  have hq : 0 ≤ q := add_nonneg (mul_nonneg ha hy) (mul_nonneg (sub_nonneg.mpr hb') hx)
  have hq' : q ≤ x+y := by
    unfold q
    linarith only [mul_le_mul_of_nonneg_right ha' hy,mul_nonneg hb hx]
  refine ⟨q,hq,hq',?_,?_⟩
  · have hn : 0 ≤ 1-frac i o*(1-b) := by
      linarith only [hk',mul_nonneg hk hb]
    have bound : |x-frac i o*q| ≤ frac i o*a*y + (1-frac i o*(1-b))*x := by
      unfold q
      exact abs_le.mpr ⟨by linarith only [mul_nonneg hn hx],
        by linarith only [mul_nonneg (mul_nonneg hk ha) hy]⟩
    have cost : frac i o*a*y + (1-frac i o*(1-b))*x + fee i o*q - (x+y-q)*t =
        ((1+o+t)*a-t)*y + (1+i-(t+i)*b)*x := by
      unfold q fee frac
      ring
    linarith only [cost,bound,mul_le_mul_of_nonneg_right h1 hy,
      mul_le_mul_of_nonneg_right h4 hx]
  · have hn : 0 ≤ a+frac i o*(1-a) :=
      add_nonneg ha (mul_nonneg hk (sub_nonneg.mpr ha'))
    have bound : |x-(q+frac i o*(x+y-q))| ≤
        (a+frac i o*(1-a))*y+(1-frac i o)*b*x := by
      unfold q
      exact abs_le.mpr ⟨by linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hk') hb) hx],
        by linarith only [mul_nonneg hn hy]⟩
    have cost : (a+frac i o*(1-a))*y+(1-frac i o)*b*x + fee i o*(x+y-q) =
        (1+o-o*a)*y + (1+i)*b*x := by
      unfold q fee frac
      ring
    linarith only [cost,bound,mul_le_mul_of_nonneg_right h2 hy,
      mul_le_mul_of_nonneg_right h3 hx]

set_option maxHeartbeats 600000 in
theorem two_radial {s : ℝ} (ih : ∀ A ⊆ S, Crown p A)
    (h0 : 0 ≤ r) (hl : r ≤ s) (hh : s ≤ R) (hd : Dir d) (h : Law t i o)
    (hs : Band p S r R a d t) :
    Two p (pt s a) S (R*t+i*(R-s)+o*(s-r)) := by
  obtain ⟨q,hq,hq',hi,ho⟩ := radial_cut h (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)
  rw [show s-r+(R-s) = R-r by ring] at hq' hi ho
  have hm : r ≤ r+q := le_add_of_nonneg_right hq
  have hm' : r+q ≤ R := by linarith only [hq']
  apply split_work (fun j => rad (p j) ≤ r+q) (fun j => r+q ≤ rad (p j))
  · exact fun _ _ => le_total _ _
  · intro A hA hsub
    have sub : Band p A r (r+q) a d t := fun j hj =>
      ⟨(hs j (hA hj)).1,hsub j hj,(hs j (hA hj)).2.2⟩
    apply move (ih A hA h0 hm hd h sub)
    rw [on_ray,show s-entry r (r+q) i o = s-r-frac i o*q by unfold entry; ring]
    linarith only [hi]
  · intro A hA hsub
    have sub : Band p A (r+q) R a d t := fun j hj =>
      ⟨hsub j hj,(hs j (hA hj)).2⟩
    apply move (ih A hA (h0.trans hm) hm' hd h sub)
    rw [on_ray,show s-entry (r+q) R i o = s-r-(q+frac i o*(R-r-q)) by unfold entry; ring]
    linarith only [ho]

theorem first_angle (hs : Band p S r R a d t) (hne : S.Nonempty) :
    ∃ j ∈ S, ∃ u, 0 ≤ u ∧ u ≤ t ∧ p j = pt (rad (p j)) (a+d*u) ∧
      Band p (S.erase j) r R (a+d*u) d (t-u) := by
  classical
  have hrep : ∀ j, ∃ u, j ∈ S → 0 ≤ u ∧ u ≤ t ∧ p j = pt (rad (p j)) (a+d*u) := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨u,hu⟩ := (hs j hj).2.2
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose f hf using hrep
  obtain ⟨j,hj,hm⟩ := S.exists_min_image f hne
  obtain ⟨hu,hut,hx⟩ := hf j hj
  refine ⟨j,hj,f j,hu,hut,hx,?_⟩
  intro k hk
  have hks := Finset.mem_of_mem_erase hk
  obtain ⟨hl,hh,_⟩ := hs k hks
  obtain ⟨_,hkt,hkx⟩ := hf k hks
  refine ⟨hl,hh,f k - f j,sub_nonneg.mpr (hm k hks),by linarith only [hkt],?_⟩
  rw [show a+d*f j + d*(f k-f j) = a+d*f k by ring]
  exact hkx

-- A distance between points on fixed rays is convex under affine changes
-- in their two radii. This is why just two endpoints suffice per radial cell.
theorem affine_point (r s a f g : ℝ) :
    embed (pt (f*r+g*s) a) = f • embed (pt r a) + g • embed (pt s a) := by
  apply Complex.ext <;> simp [embed, pt, Complex.real_smul] <;> ring

theorem affine_travel {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (r s u v a b : ℝ) :
    travel (pt (f*r+g*s) a) (pt (f*u+g*v) b) ≤
      f*travel (pt r a) (pt u b) + g*travel (pt s a) (pt v b) := by
  rw [travel_eq, travel_eq, travel_eq, affine_point, affine_point]
  rw [show f • embed (pt r a) + g • embed (pt s a) -
        (f • embed (pt u b) + g • embed (pt v b)) =
        f • (embed (pt r a) - embed (pt u b)) +
        g • (embed (pt s a) - embed (pt v b)) by
        rw [smul_sub,smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hf,abs_of_nonneg hg] <;> exact le_rfl

theorem between {l z h : ℝ} (hl : l ≤ z) (hh : z ≤ h) :
    ∃ f g : ℝ, 0 ≤ f ∧ 0 ≤ g ∧ f+g = 1 ∧ f*l+g*h = z := by
  rcases (hl.trans hh).eq_or_lt with hlh | hlh
  · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by linarith⟩
  · have hp := sub_pos.mpr hlh
    let g := (z-l)/(h-l)
    have hg : 0 ≤ g := div_nonneg (sub_nonneg.mpr hl) hp.le
    have hg' : g ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    have he : g*(h-l) = z-l := div_mul_cancel₀ _ hp.ne'
    exact ⟨1-g,g,by linarith,hg,by ring,by linarith only [he]⟩

theorem visit_here {x : Vec} {j : Fin n} {T : ℝ} (hj : j ∈ S)
    (h : Two p (p j) (S.erase j) (T - travel x (p j))) : Wake p x S T := by
  obtain ⟨A,B,hd,hu,hA,hB⟩ := h
  exact .visit j hj A B (T - travel x (p j)) hd hu (by linarith) hA hB

-- At a fixed first angle, the travel distance is convex in the radius
-- of the first visit. The remaining two-robot bound is affine in it.
set_option maxHeartbeats 600000 in
theorem radial_price {v b s T : ℝ} (hl : r ≤ s) (hh : s ≤ R)
    (low : travel (pt v a) (pt r b) + R*t + i*(R-r) ≤ T)
    (high : travel (pt v a) (pt R b) + R*t + o*(R-r) ≤ T) :
    travel (pt v a) (pt s b) + R*t + i*(R-s) + o*(s-r) ≤ T := by
  obtain ⟨f,g,hf,hg,hs,he⟩ := between hl hh
  have hdist := affine_travel hf hg v v r R a b
  rw [← add_mul,hs,one_mul,he] at hdist
  have hi : f*(R-r) = R-s := by
    have hR : f*R+g*R = R := by rw [← add_mul,hs,one_mul]
    linarith only [he,hR]
  have ho : g*(R-r) = s-r := by
    have hr : f*r+g*r = r := by rw [← add_mul,hs,one_mul]
    linarith only [he,hr]
  have h1 : i*(f*(R-r)) = i*(R-s) := by rw [hi]
  have h2 : o*(g*(R-r)) = o*(s-r) := by rw [ho]
  have h3 : f*(R*t)+g*(R*t) = R*t := by rw [← add_mul,hs,one_mul]
  have h4 : f*T+g*T = T := by rw [← add_mul,hs,one_mul]
  linarith only [h1,h2,h3,h4,hdist,mul_le_mul_of_nonneg_left low hf,
    mul_le_mul_of_nonneg_left high hg]

theorem travel_self (x : Vec) : travel x x = 0 := by simp [travel]

theorem turn_source {v u s b : ℝ} (hv : 0 ≤ v) (hd : Dir d) (hu : 0 ≤ u) (a : ℝ) :
    travel (pt v a) (pt s (b+d*u)) ≤ v*u + travel (pt v a) (pt s b) := by
  have same : travel (pt v (a+d*u)) (pt s (b+d*u)) = travel (pt v a) (pt s b) := by
    apply (sq_eq_sq₀ (travel_nn _ _) (travel_nn _ _)).mp
    rw [pt_sq,pt_sq,show a+d*u-(b+d*u) = a-b by ring]
  exact (tri_dist _ (pt v (a+d*u)) _).trans (add_le_add (along_arc hv hd hu a) same.le)

-- The source radius v can be anywhere in the inner half of the crown.
-- Move that source along its circle through the first occupied angle.
set_option maxHeartbeats 750000 in
theorem enter_crown {v b T : ℝ} (ih : ∀ A ⊂ S, Crown p A)
    (h0 : 0 ≤ r) (hr : r ≤ R) (hd : Dir d) (h : Law t i o) (hs : Band p S r R b d t)
    (hv : 0 ≤ v) (hv' : v+(R-r)/2 ≤ R)
    (low : travel (pt v a) (pt r b) + R*t + i*(R-r) ≤ T)
    (high : travel (pt v a) (pt R b) + R*t + o*(R-r) ≤ T) :
    Wake p (pt v a) S T := by
  rcases S.eq_empty_or_nonempty with he | hne
  · subst S
    have hi : 0 ≤ i := zero_le_one.trans h.one
    refine .done ?_
    linarith only [low, travel_nn (pt v a) (pt r b),
      mul_nonneg (h0.trans hr) h.ang, mul_nonneg hi (sub_nonneg.mpr hr)]
  obtain ⟨j,hj,u,hu,hut,hx,rest⟩ := first_angle hs hne
  have hl := (hs j hj).1
  have hh := (hs j hj).2.1
  have cost := radial_price hl hh low high
  obtain ⟨i',o',h',hi',ho'⟩ := shorter h hu hut
  have sub : ∀ A ⊆ S.erase j, Crown p A := fun A hA =>
    ih A (Finset.ssubset_of_subset_of_ssubset hA (Finset.erase_ssubset hj))
  have trip := turn_source (s := rad (p j)) (b := b) hv hd hu a
  rw [← hx] at trip
  apply recruit hj (two_radial sub h0 hl hh hd h' rest)
  rw [← hx,travel_self]
  linarith only [trip,cost,mul_le_mul_of_nonneg_right hv' hu,
    mul_le_mul_of_nonneg_right hi' (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_right ho' (sub_nonneg.mpr hl)]

theorem crown_all (p : Fin n → Vec) (S : Finset (Fin n)) : Crown p S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro r R a d t i o h0 hr hd h hs
    have hm := entry_mem hr h
    have hhalf : entry r R i o+(R-r)/2 ≤ R := by
      unfold entry
      linarith only [mul_le_mul_of_nonneg_right (frac_hi h) (sub_nonneg.mpr hr)]
    apply enter_crown ih h0 hr hd h hs (h0.trans hm.1) hhalf
    · rw [on_ray,abs_of_nonneg (sub_nonneg.mpr hm.1)]
      unfold entry fee
      linarith
    · rw [on_ray,abs_of_nonpos (sub_nonpos.mpr hm.2)]
      unfold entry fee frac
      linarith

-- A direct approach checks both extreme radii for the first visit.
-- A relay recruits a sleeper who can start two opposite sweeps.
def target : ℝ := 41/10

def Direct (r e u t : ℝ) : Prop :=
  ∃ i o, Law t i o ∧ ∀ a b : ℝ, |a-b| ≤ u →
    r+e+travel (pt r a) (pt r b)+t+i*(1-r) ≤ target ∧
    r+e+travel (pt r a) (pt 1 b)+t+o*(1-r) ≤ target

def Relay (r s u t : ℝ) : Prop :=
  ∃ i o, Law t i o ∧ ∀ a b : ℝ, |a-b| ≤ u →
    r+travel (pt r a) (pt s b)+|s-entry r 1 i o|+t+fee i o*(1-r) ≤ target

def RingBand (p : Fin n → Vec) (S : Finset (Fin n)) (r : ℝ) : Prop :=
  ∀ j ∈ S, r ≤ rad (p j) ∧ rad (p j) ≤ 1

def Fan (a d t : ℝ) (x : Vec) : Prop := Arc a d t x ∨ Arc a (-d) t x

theorem direct_job {b e u : ℝ} {x : Vec}
    (plan : Direct r e u t) (h0 : 0 ≤ r) (hr : r ≤ 1)
    (hd : Dir d) (hab : |a-b| ≤ u) (hs : RingBand p S r)
    (cover : ∀ j ∈ S, Arc b d t (p j)) (hsource : x = pt r a) :
    Wake p x S (target-r-e) := by
  obtain ⟨i,o,h,hpay⟩ := plan
  have band : Band p S r 1 b d t := fun j hj =>
    ⟨(hs j hj).1,(hs j hj).2,cover j hj⟩
  rw [hsource]
  apply enter_crown (fun A _ => crown_all p A) h0 hr hd h band h0 (by linarith only [hr])
  · linarith only [(hpay a b hab).1]
  · linarith only [(hpay a b hab).2]

theorem relay_job {s u b : ℝ}
    (plan : Relay r s u t) (h0 : 0 ≤ r) (hr : r ≤ 1)
    (hd : Dir d) (hab : |a-b| ≤ u) (hs : RingBand p S r)
    (cover : ∀ j ∈ S, Fan b d t (p j)) :
    Two p (pt s b) S (target-r-travel (pt r a) (pt s b)) := by
  obtain ⟨i,o,h,hpay⟩ := plan
  have job (v : ℝ) (hv : Dir v) (A : Finset (Fin n)) (sub : A ⊆ S)
      (ha : ∀ j ∈ A, Arc b v t (p j)) :
      Wake p (pt s b) A (target-r-travel (pt r a) (pt s b)) := by
    have band : Band p A r 1 b v t := fun j hj =>
      ⟨(hs j (sub hj)).1,(hs j (sub hj)).2,ha j hj⟩
    apply move (crown_all p A h0 hr hv h band)
    rw [on_ray]
    linarith only [hpay a b hab]
  exact split_work (fun j => Arc b d t (p j)) (fun j => Arc b (-d) t (p j))
    cover (job d hd) (job (-d) (dir_neg hd))

theorem direct_fan {b e u : ℝ}
    (plan : Direct r e u t) (h0 : 0 ≤ r) (hr : r ≤ 1)
    (hd : Dir d) (hab : |a-b| ≤ u) (hs : RingBand p S r)
    (cover : ∀ j ∈ S, Fan b d t (p j)) :
    Two p (pt r a) S (target-r-e) := by
  apply split_work (fun j => Arc b d t (p j)) (fun j => Arc b (-d) t (p j)) cover
  · intro A hA hcov
    exact direct_job plan h0 hr hd hab (fun j hj => hs j (hA hj)) hcov rfl
  · intro A hA hcov
    exact direct_job plan h0 hr (dir_neg hd) hab (fun j hj => hs j (hA hj)) hcov rfl

-- Each inequality in a plan allows overlap. split_work assigns a sleeper
-- on a shared boundary to just one of the two incident regions.
def Three (r s u : ℝ) : Prop :=
  ∃ x y, 0 ≤ x ∧ 2*π ≤ 2*x+y ∧ Relay r s u x ∧ Direct r 0 |u-x| y

def Four (r s t v : ℝ) : Prop :=
  ∃ x y, 0 ≤ x ∧ π ≤ x+y ∧ Relay r s |v| x ∧
    ∀ a b : ℝ, |a-b| ≤ t →
      Direct r (travel (pt r a) (pt r b)) |π+v-t| y

def Gap (r f g : ℝ) : Prop :=
  ∃ x y, 2*π ≤ f+g+x+y ∧ Direct r 0 f x ∧ Direct r 0 g y

def Plans (r t : ℝ) : Prop :=
  Three r r t ∨
  ∃ f g, 0 ≤ f ∧ 0 ≤ g ∧ g ≤ π ∧ Gap r f g ∧
    ∀ v s : ℝ, -g ≤ v → v ≤ f → r ≤ s → s ≤ 1 →
      Three r s |v| ∨ (v < t ∧ Four r s t v)

theorem fan_mem {b u x : ℝ} {z : Vec}
    (hl : -x ≤ u) (hh : u ≤ x) (he : z = pt (rad z) (b+d*u)) : Fan b d x z := by
  rcases le_total 0 u with hu | hu
  · exact Or.inl ⟨u,hu,hh,he⟩
  · refine Or.inr ⟨-u,by linarith,by linarith,?_⟩
    rw [neg_mul_neg]
    exact he

theorem cover_three {b x y : ℝ} (hd : Dir d)
    (hw : 2*π ≤ 2*x+y) (z : Vec) :
    Fan b d x z ∨ Arc (b+d*x) d y z := by
  obtain ⟨u,hl,hh,e⟩ := lift_angle z b (-x) hd
  rcases le_total u x with h | h
  · exact Or.inl (fan_mem hl h e)
  · refine Or.inr ⟨u-x,sub_nonneg.mpr h,by linarith,?_⟩
    rw [show b+d*x+d*(u-x) = b+d*u by ring]
    exact e

theorem cover_four {b x y : ℝ} (hd : Dir d) (hw : π ≤ x+y) (z : Vec) :
    Fan b d x z ∨ Fan (b+d*π) d y z := by
  obtain ⟨u,hl,hh,e⟩ := lift_angle z b (-x) hd
  rcases le_total u x with h | h
  · exact Or.inl (fan_mem hl h e)
  · refine Or.inr (fan_mem (u := u-π) (by linarith) (by linarith) ?_)
    rw [show b+d*π+d*(u-π) = b+d*u by ring]
    exact e

theorem cover_gap {f g x y : ℝ} {z : Vec} (hd : Dir d)
    (hw : 2*π ≤ f+g+x+y)
    (he : ∃ u, f ≤ u ∧ u ≤ -g+2*π ∧ z = pt (rad z) (a+d*u)) :
    Arc (a+d*f) d x z ∨ Arc (a-d*g) (-d) y z := by
  obtain ⟨u,huf,hh,e⟩ := he
  rcases le_total u (f+x) with hu | hu
  · refine Or.inl ⟨u-f,sub_nonneg.mpr huf,by linarith,?_⟩
    rw [show a+d*f+d*(u-f) = a+d*u by ring]
    exact e
  · refine Or.inr ⟨2*π-g-u,by linarith,by linarith,?_⟩
    rw [show a-d*g + -d*(2*π-g-u) = a+d*u-d*(2*π) by ring, turn _ _ hd]
    exact e

theorem shift_abs {d : ℝ} (hd : Dir d) (a u : ℝ) : |a-(a+d*u)| = |u| := by
  rw [show a-(a+d*u) = -(d*u) by ring, abs_neg, dir_abs hd]

theorem split_leaders {x : Vec} {T : ℝ} (lf lg f g : Fin n → Prop)
    (separate : ∀ j ∈ S, lf j → lg j → False)
    (cover : ∀ j ∈ S, f j ∨ g j)
    (left : ∀ A ⊆ S, (∀ j ∈ S, lf j → j ∈ A) → (∀ j ∈ A, lf j ∨ f j) → Wake p x A T)
    (right : ∀ A ⊆ S, (∀ j ∈ S, lg j → j ∈ A) → (∀ j ∈ A, lg j ∨ g j) → Wake p x A T) :
    Two p x S T := by
  classical
  let sel := fun j => (lf j ∨ f j) ∧ ¬lg j
  let A := S.filter sel
  let B := S.filter (fun j => ¬sel j)
  refine ⟨A,B,Finset.disjoint_left.mpr ?_,?_,
    left A (Finset.filter_subset _ _) ?_ ?_,right B (Finset.filter_subset _ _) ?_ ?_⟩
  · intro j hj hk
    exact (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hj).2
  · ext j
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    tauto
  · intro j hj lead
    exact Finset.mem_filter.mpr ⟨hj,Or.inl lead,separate j hj lead⟩
  · intro j hj
    exact (Finset.mem_filter.mp hj).2.1
  · intro j hj lead
    exact Finset.mem_filter.mpr ⟨hj,fun h => h.2 lead⟩
  · intro j hj
    obtain ⟨hjS,hn⟩ := Finset.mem_filter.mp hj
    by_cases hl : lg j
    · exact Or.inl hl
    · exact Or.inr ((cover j hjS).resolve_left fun h => hn ⟨Or.inr h,hl⟩)

theorem use_three {s u : ℝ} {j : Fin n}
    (h0 : 0 ≤ r) (hr : r ≤ 1) (hd : Dir d) (hu : 0 ≤ u)
    (hs : RingBand p S r) (hj : j ∈ S) (e : p j = pt s (a+d*u))
    (plan : Three r s u) :
    Two p (pt r a) S (target-r) := by
  obtain ⟨x,y,_,hw,rel,go⟩ := plan
  let b := a+d*u
  have ab : |a-b| ≤ u := ((shift_abs hd a u).trans (abs_of_nonneg hu)).le
  have ac : |a-(b + -d*x)| ≤ |u-x| := by
    apply le_of_eq
    rw [show b + -d*x = a+d*(u-x) by unfold b; ring,shift_abs hd]
  apply split_leaders (fun k => k = j) (fun _ => False)
    (fun k => Fan b (-d) x (p k)) (fun k => Arc (b + -d*x) (-d) y (p k))
  · exact fun _ _ _ hf => hf
  · exact fun k _ => cover_three (b := b) (dir_neg hd) hw (p k)
  · intro A hA hlead hcov
    have hjA : j ∈ A := hlead j hj rfl
    apply visit_here hjA
    rw [e]
    exact relay_job (p := p) (S := A.erase j) rel h0 hr (dir_neg hd) ab
      (fun k hk => hs k (hA (Finset.mem_of_mem_erase hk)))
      (fun k hk => (hcov k (Finset.mem_of_mem_erase hk)).resolve_left
        (Finset.ne_of_mem_erase hk))
  · intro A hA _ hcov
    have hh := direct_job (p := p) (S := A) go h0 hr (dir_neg hd) ac
      (fun k hk => hs k (hA hk)) (fun k hk => (hcov k hk).resolve_left id) (rfl : pt r a = pt r a)
    simpa only [sub_zero] using hh

theorem use_four {s v : ℝ} {j k : Fin n}
    (h0 : 0 ≤ r) (hr : r ≤ 1) (hd : Dir d) (ht : 0 ≤ t)
    (hs : RingBand p S r) (hj : j ∈ S) (hk : k ∈ S) (hne : j ≠ k)
    (ej : p j = pt s (a+d*v)) (ek : p k = pt r (a+d*t))
    (plan : Four r s t v) :
    Two p (pt r a) S (target-r) := by
  obtain ⟨x,y,_,hw,rel,go⟩ := plan
  let b := a+d*v
  have ab : |a-b| ≤ |v| := (shift_abs hd a v).le
  have ak : |a-(a+d*t)| ≤ t := ((shift_abs hd a t).trans (abs_of_nonneg ht)).le
  have ac : |a+d*t-(b+d*π)| ≤ |π+v-t| := by
    apply le_of_eq
    rw [show a+d*t-(b+d*π) = -(d*(π+v-t)) by unfold b; ring,abs_neg,dir_abs hd]
  apply split_leaders (fun l => l = j) (fun l => l = k)
    (fun l => Fan b d x (p l)) (fun l => Fan (b+d*π) d y (p l))
  · intro l _ h1 h2
    exact hne (h1.symm.trans h2)
  · exact fun l _ => cover_four (b := b) hd hw (p l)
  · intro A hA lead cov
    apply visit_here (lead j hj rfl)
    rw [ej]
    exact relay_job (p := p) (S := A.erase j) rel h0 hr hd ab
      (fun l hl => hs l (hA (Finset.mem_of_mem_erase hl)))
      (fun l hl => (cov l (Finset.mem_of_mem_erase hl)).resolve_left
        (Finset.ne_of_mem_erase hl))
  · intro A hA lead cov
    apply visit_here (lead k hk rfl)
    rw [ek]
    exact direct_fan (p := p) (S := A.erase k) (go a (a+d*t) ak) h0 hr hd ac
      (fun l hl => hs l (hA (Finset.mem_of_mem_erase hl)))
      (fun l hl => (cov l (Finset.mem_of_mem_erase hl)).resolve_left
        (Finset.ne_of_mem_erase hl))

theorem use_gap {f g : ℝ} {k : Fin n} (h0 : 0 ≤ r) (hr : r ≤ 1) (hd : Dir d)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hg' : g ≤ π) (ht : 0 ≤ t) (ht' : t ≤ π)
    (hs : RingBand p S r) (ek : p k = pt (rad (p k)) (a+d*t))
    (hn : ¬∃ j ∈ S, ∃ v, -g ≤ v ∧ v ≤ f ∧ p j = pt (rad (p j)) (a+d*v) ∧ (j = k → v = t))
    (plan : Gap r f g) :
    Two p (pt r a) S (target-r) := by
  obtain ⟨x,y,hw,left,right⟩ := plan
  apply split_work (fun j => Arc (a+d*f) d x (p j)) (fun j => Arc (a-d*g) (-d) y (p j))
  · intro j hj
    apply cover_gap hd hw
    by_cases same : j = k
    · subst j
      refine ⟨t,?_,by linarith,ek⟩
      by_contra! small
      exact hn ⟨k,hj,t,by linarith,small.le,ek,fun _ => rfl⟩
    · obtain ⟨u,hl,hh,e⟩ := lift_angle (p j) a (-g) hd
      refine ⟨u,?_,hh,e⟩
      by_contra! small
      exact hn ⟨j,hj,u,hl,small.le,e,fun he => (same he).elim⟩
  · intro A hA hcov
    have h := direct_job (p := p) (S := A) left h0 hr hd
      ((shift_abs hd a f).trans (abs_of_nonneg hf)).le
      (fun k hk => hs k (hA hk)) hcov (rfl : pt r a = pt r a)
    simpa only [sub_zero] using h
  · intro A hA hcov
    have hu : |a-(a-d*g)| ≤ g := by
      apply le_of_eq
      rw [sub_sub_cancel,dir_abs hd,abs_of_nonneg hg]
    have h := direct_job (p := p) (S := A) right h0 hr (dir_neg hd) hu
      (fun k hk => hs k (hA hk)) hcov (rfl : pt r a = pt r a)
    simpa only [sub_zero] using h

theorem orient {v : ℝ} (hd : Dir d) :
    ∃ e : ℝ, Dir e ∧ d*v = e*|v| := by
  rcases le_total 0 v with hv | hv
  · exact ⟨d,hd,by rw [abs_of_nonneg hv]⟩
  · exact ⟨-d,dir_neg hd,by rw [abs_of_nonpos hv,neg_mul_neg]⟩

theorem apply_plans {k : Fin n} (h0 : 0 ≤ r) (hr : r ≤ 1) (hd : Dir d)
    (ht : 0 ≤ t) (ht' : t ≤ π) (hs : RingBand p S r) (hk : k ∈ S)
    (rk : rad (p k) = r)
    (ek : p k = pt r (a+d*t)) (plan : Plans r t) :
    Two p (pt r a) S (target-r) := by
  rcases plan with plan | ⟨f,g,hf,hg,hg',gap,nextPlan⟩
  · exact use_three h0 hr hd ht hs hk ek plan
  by_cases found : ∃ j ∈ S, ∃ v, -g ≤ v ∧ v ≤ f ∧ p j = pt (rad (p j)) (a+d*v) ∧ (j = k → v = t)
  · obtain ⟨j,hj,v,hl,hh,ev,hrep⟩ := found
    obtain ⟨hs0,hs1⟩ := hs j hj
    rcases nextPlan v (rad (p j)) hl hh hs0 hs1 with h | ⟨hlt,h⟩
    · obtain ⟨e,he,hve⟩ := orient (v := v) hd
      rw [hve] at ev
      exact use_three h0 hr he (abs_nonneg v) hs hj ev h
    · have hne : j ≠ k := by
        intro hsame
        exact hlt.ne (hrep hsame)
      exact use_four h0 hr hd ht hs hj hk hne ev ek h
  · exact use_gap (k := k) (t := t) h0 hr hd hf hg hg' ht ht' hs
      (by rw [rk]; exact ek) found gap

set_option maxHeartbeats 600000 in
theorem solve_of_plans (schedules : ∀ r t : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ t → t ≤ π → Plans r t)
    (n : ℕ) (p : Fin n → Vec) (disk : ∀ j, sqV (p j) ≤ 1) :
    Wake p (0,0) Finset.univ target := by
  classical
  let all : Finset (Fin n) := Finset.univ
  change Wake p (0,0) all target
  rcases all.eq_empty_or_nonempty with empty | ne
  · rw [empty]
    exact .done (by norm_num [target])
  obtain ⟨j,hj,min1⟩ := all.exists_min_image (fun k => rad (p k)) ne
  obtain ⟨a,_,_,ej⟩ := angle_window (p j) 0
  rcases (all.erase j).eq_empty_or_nonempty with empty | ne'
  · apply Wake.visit j hj ∅ ∅ 0 (by simp) (by simp [empty])
    · rw [ej, at_zero (rad_nn _)]
      linarith [rad_le (disk j), show target = 41/10 from rfl]
    · exact .done le_rfl
    · exact .done le_rfl
  obtain ⟨k,hk,min2⟩ := (all.erase j).exists_min_image (fun l => rad (p l)) ne'
  let r := rad (p k)
  have h0 : 0 ≤ r := rad_nn _
  have hr : r ≤ 1 := rad_le (disk k)
  have hrj : rad (p j) ≤ r := min1 k (Finset.mem_of_mem_erase hk)
  have hs : RingBand p (all.erase j) r := fun l hl => ⟨min2 l hl,rad_le (disk l)⟩
  obtain ⟨v,hl,hh,ek⟩ := lift_angle (p k) a (-π) (d := 1) (Or.inl rfl)
  obtain ⟨d,hd,eq⟩ := orient (v := v) (d := 1) (Or.inl rfl)
  rw [eq] at ek
  have hv : |v| ≤ π := abs_le.mpr ⟨hl,by linarith⟩
  have work := apply_plans h0 hr hd (abs_nonneg v) hv hs hk rfl ek
    (schedules r |v| h0 hr (abs_nonneg v) hv)
  apply recruit hj work
  rw [ej, at_zero (rad_nn _),on_ray,abs_of_nonpos (sub_nonpos.mpr hrj)]
  linarith

-- A rational bound on the square of a unit chord. The only approximation
-- needed here is the elementary sine estimate at one quarter of the angle.
def poly (u : ℝ) : ℝ := u/4 - (u/4)^3/6 + (u/4)^5/100

set_option maxHeartbeats 600000 in
theorem chord_poly {x u g : ℝ} (hx : |x| ≤ u) (hu : u ≤ π)
    (hp : 2*poly u ^ 2 ≤ 1) (hg : 16*poly u ^ 2*(1-poly u ^ 2) ≤ g) :
    2 - 2*Real.cos x ≤ g := by
  have hu0 := (abs_nonneg x).trans hx
  have hv : 0 ≤ u/4 := by linarith
  have hv' : u/4 ≤ 1 := by linarith [Real.pi_lt_four]
  have hs := Real.sin_bound (x := u/4) (by rwa [abs_of_nonneg hv])
  rw [abs_of_nonneg hv] at hs
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hv (by linarith)
  have hs1 : Real.sin (u/4) ≤ poly u := by
    unfold poly
    linarith only [(abs_le.mp hs).2]
  have hs2 := pow_le_pow_left₀ hs0 hs1 2
  have hprod := mul_nonneg (sub_nonneg.mpr hs2)
    (show 0 ≤ 1 - poly u ^ 2 - Real.sin (u/4)^2 by linarith)
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hu hx
  rw [Real.cos_abs] at hcos
  have heq : 2 - 2*Real.cos u =
      16 * Real.sin (u/4)^2 * (1 - Real.sin (u/4)^2) := by
    conv_lhs => rw [show u = 2*(2*(u/4)) by ring,Real.cos_two_mul,Real.cos_two_mul_eq_one_sub]
    ring
  linarith only [heq,hprod,hcos,hg]

def Price (z e k c t u : ℝ) : Prop :=
  ∀ a b : ℝ, |a-b| ≤ u →
    (1+e)*z + travel (pt z a) (pt (z+k*(1-z)) b) + t + c*(1-z) ≤ target

set_option maxHeartbeats 600000 in
theorem price_range {l z h e k c t u : ℝ} (hl : l ≤ z) (hh : z ≤ h)
    (low : Price l e k c t u) (high : Price h e k c t u) :
    Price z e k c t u := by
  intro a b hab
  obtain ⟨f,g,hf,hg,hs,he⟩ := between hl hh
  have htk : f*k + g*k = k := by rw [← add_mul,hs,one_mul]
  have m : f*(l+k*(1-l))+g*(h+k*(1-h)) = z+k*(1-z) := by
    rw [← he]
    linarith only [htk]
  have hdist := affine_travel hf hg l h (l+k*(1-l)) (h+k*(1-h)) a b
  rw [he,m] at hdist
  have ht : f*t+g*t = t := by rw [← add_mul,hs,one_mul]
  have hc : f*c+g*c = c := by rw [← add_mul,hs,one_mul]
  have hB : f*target+g*target = target := by rw [← add_mul,hs,one_mul]
  have he' : (1+e-c)*(f*l+g*h) = (1+e-c)*z := by rw [he]
  linarith only [hdist,ht,hc,hB,he',mul_le_mul_of_nonneg_left (low a b hab) hf,
    mul_le_mul_of_nonneg_left (high a b hab) hg]

theorem price_sq {z e k c t u G : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hk : 0 ≤ k)
    (hch : ∀ x : ℝ, |x| ≤ u → 2-2*Real.cos x ≤ G)
    (ht : 0 ≤ target-(1+e)*z-t-c*(1-z))
    (hq : (k*(1-z))^2+z*(z+k*(1-z))*G ≤ (target-(1+e)*z-t-c*(1-z))^2) :
    Price z e k c t u := by
  intro a b hab
  have hmul := mul_le_mul_of_nonneg_left (hch (a-b) hab)
    (mul_nonneg hz (add_nonneg hz (mul_nonneg hk (sub_nonneg.mpr hz1))))
  have hdist : travel (pt z a) (pt (z+k*(1-z)) b) ≤ target-(1+e)*z-t-c*(1-z) := by
    apply le_of_sq_le_sq _ ht
    rw [pt_sq]
    linarith only [hmul,hq]
  linarith only [hdist]

theorem direct_price {e u v : ℝ} (h : Law t i o)
    (hp : Price r e 0 i t u) (hp' : Price r e 1 o t u) (hv : v ≤ e*r) :
    Direct r v u t := by
  refine ⟨i,o,h,?_⟩
  intro a b hab
  have h1 := hp a b hab
  have h2 := hp' a b hab
  simp only [zero_mul,add_zero] at h1
  rw [show r+1*(1-r) = 1 by ring] at h2
  exact ⟨by linarith only [h1,hv],by linarith only [h2,hv]⟩

theorem fixed_price {u : ℝ} (h : Law t i o) (hr : r ≤ 1)
    (hp : Price r 0 0 (fee i o+frac i o) t u) : Relay r r u t := by
  refine ⟨i,o,h,?_⟩
  intro a b hab
  rw [abs_of_nonpos (sub_nonpos.mpr (entry_mem hr h).1)]
  have he := hp a b hab
  simp only [zero_mul,add_zero] at he
  unfold entry
  linarith only [he]

theorem relay_price {u s : ℝ} (h : Law t i o) (hlo : r ≤ s) (hhi : s ≤ 1)
    (hp : Price r 0 0 (fee i o+frac i o) t u)
    (hp' : Price r 0 1 (fee i o+1-frac i o) t u) : Relay r s u t := by
  refine ⟨i,o,h,?_⟩
  intro a b hab
  rcases le_total s (entry r 1 i o) with hl | hh
  · have he := hp a b hab
    simp only [zero_mul,add_zero] at he
    have hv := tri_dist (pt r a) (pt r b) (pt s b)
    rw [on_ray,abs_of_nonpos (sub_nonpos.mpr hlo)] at hv
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    unfold entry
    linarith only [he,hv]
  · have he := hp' a b hab
    rw [show r + 1*(1-r) = 1 by ring] at he
    have hv := tri_dist (pt r a) (pt 1 b) (pt s b)
    rw [on_ray,abs_of_nonneg (sub_nonneg.mpr hhi)] at hv
    rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    unfold entry
    linarith only [he,hv]

-- Integer certificates. Time, angles, radii, and squared unit chords are
-- written in units of 1/10000. The checks contain no real arithmetic.
def val (z : ℤ) : ℝ := (z : ℝ) / 10000

theorem cast_le_real {x y : ℤ} (h : x ≤ y) : (x : ℝ) ≤ (y : ℝ) :=
  Int.cast_mono h

theorem val_mono {x y : ℤ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (cast_le_real h) (by norm_num)

theorem val_lt {x y : ℤ} (h : x < y) : val x < val y :=
  div_lt_div_of_pos_right (Int.cast_strictMono h) (by norm_num)

theorem val_add (x y : ℤ) : val (x+y) = val x + val y := by
  unfold val
  push_cast
  ring

theorem val_sub (x y : ℤ) : val (x-y) = val x - val y := by
  unfold val
  push_cast
  ring

theorem val_zero : val 0 = 0 := by norm_num [val]

theorem val_one : val 10000 = 1 := by norm_num [val]

theorem val_nn {x : ℤ} (h : 0 ≤ x) : 0 ≤ val x :=
  val_zero.symm.le.trans (val_mono h)

theorem low_pi : val 31415 ≤ π := by
  norm_num [val]
  linarith [Real.pi_gt_d4]

theorem high_pi : π ≤ val 31416 := by
  norm_num [val]
  linarith [Real.pi_lt_d4]

def lawOK (t i o : ℤ) : Bool :=
  decide (0 ≤ t ∧ 10000 ≤ i ∧ 0 ≤ o ∧ o ≤ i ∧ i ≤ 10000+o ∧ i ≤ 16200 ∧
    32400 ≤ 2*o+t ∧ o^2 ≤ (i-10000)*(10000+2*o+t) ∧
    (10000+i)^2 ≤ o*(10000+2*i+t))

set_option maxHeartbeats 500000 in
theorem lawOK_sound {t i o : ℤ} (h : lawOK t i o = true) :
    Law (val t) (val i) (val o) := by
  simp only [lawOK,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hj⟩ := h
  have e := cast_le_real he
  have f := cast_le_real hf
  have g := cast_le_real hg
  have h1 := cast_le_real hh
  have h2 := cast_le_real hj
  push_cast at e f g h1 h2
  exact ⟨val_nn ha,val_one.symm.le.trans (val_mono hb),val_nn hc,val_mono hd,
    by unfold val; linarith only [e],
    by unfold val; linarith only [f],
    by unfold val; linarith only [g],
    by unfold val; linarith only [h1],
    by unfold val; linarith only [h2]⟩

def numerator (u : ℤ) : ℤ :=
   300*u*40000^4 - 50*u^3*40000^2 + 3*u^5

def denominator : ℤ := 300*40000^5

def chordOK (u g : ℤ) : Bool :=
  decide (40000 ≤ g ∨ (u ≤ 31415 ∧ 2*numerator u ^ 2 ≤ denominator ^ 2 ∧
    160000*numerator u ^ 2*(denominator^2 - numerator u ^ 2) ≤ g*denominator^4))

theorem numerator_eq (u : ℤ) :
    (numerator u : ℝ) = (denominator : ℝ) * poly (val u) := by
  unfold numerator denominator poly val
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem chordOK_sound {u g : ℤ} (h : chordOK u g = true)
    (x : ℝ) (hx : |x| ≤ val u) : 2-2*Real.cos x ≤ val g := by
  simp only [chordOK,decide_eq_true_eq] at h
  rcases h with h | ⟨hu,hs,hq⟩
  · have hg := cast_le_real h
    push_cast at hg
    unfold val
    linarith only [hg,Real.neg_one_le_cos x]
  · apply chord_poly hx ((val_mono hu).trans low_pi)
    · have he := cast_le_real hs
      push_cast at he
      rw [numerator_eq] at he
      norm_num [denominator] at he
      linarith only [he]
    · have he := cast_le_real hq
      push_cast at he
      rw [numerator_eq] at he
      norm_num [denominator] at he
      change _ ≤ (g : ℝ)/10000
      linarith only [he]

def budget (z e k c t g : ℤ) : Bool :=
  let b := 41000*10000-(10000+e)*z-t*10000-c*(10000-z)
  let v := k*(10000-z)
  decide (0 ≤ z ∧ z ≤ 10000 ∧ 0 ≤ k ∧ 0 ≤ b ∧ v^2 + z*(10000*z+v)*g ≤ b^2)

set_option maxHeartbeats 900000 in
theorem budget_sound {z e k c t u g : ℤ}
    (hq : chordOK u g = true) (h : budget z e k c t g = true) :
    Price (val z) (val e) (val k) (val c) (val t) (val u) := by
  simp only [budget,decide_eq_true_eq] at h
  obtain ⟨hz,hz1,hk,hb,hs⟩ := h
  apply price_sq (val_nn hz) ((val_mono hz1).trans val_one.le) (val_nn hk) (chordOK_sound hq)
  · have h' := cast_le_real hb
    push_cast at h'
    unfold target val
    linarith only [h']
  · have h' := cast_le_real hs
    push_cast at h'
    unfold target val
    linarith only [h']

def pairOK (l h e k c t u g : ℤ) : Bool :=
  decide (chordOK u g = true ∧ budget l e k c t g = true ∧ budget h e k c t g = true)

theorem pairOK_sound {l h e k c t u g : ℤ}
    (hl : val l ≤ r) (hh : r ≤ val h) (hp : pairOK l h e k c t u g = true) :
    Price r (val e) (val k) (val c) (val t) (val u) := by
  simp only [pairOK,decide_eq_true_eq] at hp
  exact price_range hl hh (budget_sound hp.1 hp.2.1) (budget_sound hp.1 hp.2.2)

-- A ticket records the angular width, entry fraction, radial coefficient,
-- upper bound on the initial angular displacement, and squared chord cap.
structure Ticket where
  width : ℤ
  k : ℤ
  c : ℤ
  angle : ℤ
  cap : ℤ

def Ticket.allowed (q : Ticket) : Bool :=
  lawOK q.width (q.c-q.k) (q.c+q.k-10000)

def Ticket.go (q : Ticket) (l h e : ℤ) : Bool :=
  decide (q.allowed = true ∧
    pairOK l h e 0 (q.c-q.k) q.width q.angle q.cap = true ∧
    pairOK l h e 10000 (q.c+q.k-10000) q.width q.angle q.cap = true)

def Ticket.fixed (q : Ticket) (l h : ℤ) : Bool :=
  decide (q.allowed = true ∧
    pairOK l h 0 0 (q.c+q.k) q.width q.angle q.cap = true)

def Ticket.anywhere (q : Ticket) (l h : ℤ) : Bool :=
  decide (q.fixed l h = true ∧
    pairOK l h 0 10000 (q.c+10000-q.k) q.width q.angle q.cap = true)

variable {l h e : ℤ} {q : Ticket}

theorem ticket_law (hq : q.allowed = true) :
    ∃ i o, Law (val q.width) i o ∧ frac i o = val q.k ∧ fee i o = val q.c := by
  refine ⟨_,_,lawOK_sound (t := q.width) (i := q.c-q.k) (o := q.c+q.k-10000) hq,?_,?_⟩
  · unfold frac val
    push_cast
    ring
  · unfold fee frac val
    push_cast
    ring

theorem ticket_go {v u : ℝ}
    (hl : val l ≤ r) (hh : r ≤ val h) (hq : q.go l h e = true)
    (he : v ≤ val e*r) (hu : u ≤ val q.angle) :
    Direct r v u (val q.width) := by
  simp only [Ticket.go,decide_eq_true_eq] at hq
  have law := lawOK_sound (t := q.width) (i := q.c-q.k) (o := q.c+q.k-10000) hq.1
  have hp := pairOK_sound hl hh hq.2.1
  have hp' := pairOK_sound hl hh hq.2.2
  rw [val_zero] at hp
  rw [val_one] at hp'
  obtain ⟨i',o',law',aux⟩ := direct_price law hp hp' he
  exact ⟨i',o',law',fun a b hab => aux a b (hab.trans hu)⟩

theorem ticket_free {u : ℝ}
    (hl : val l ≤ r) (hh : r ≤ val h) (hq : q.go l h 0 = true)
    (hu : u ≤ val q.angle) :
    Direct r 0 u (val q.width) :=
  ticket_go hl hh hq (by simp [val_zero]) hu

theorem ticket_fixed {u : ℝ}
    (hl : val l ≤ r) (hh : r ≤ val h) (hr : r ≤ 1) (hq : q.fixed l h = true)
    (hu : u ≤ val q.angle) :
    Relay r r u (val q.width) := by
  simp only [Ticket.fixed,decide_eq_true_eq] at hq
  obtain ⟨i,o,law,hk,hc⟩ := ticket_law hq.1
  have hp := pairOK_sound hl hh hq.2
  rw [val_zero,val_add,← hk,← hc] at hp
  obtain ⟨i',o',law',aux⟩ := fixed_price law hr hp
  exact ⟨i',o',law',fun a b hab => aux a b (hab.trans hu)⟩

theorem ticket_anywhere {s u : ℝ}
    (hl : val l ≤ r) (hh : r ≤ val h) (hs : r ≤ s) (hs' : s ≤ 1)
    (hq : q.anywhere l h = true) (hu : u ≤ val q.angle) :
    Relay r s u (val q.width) := by
  simp only [Ticket.anywhere,decide_eq_true_eq] at hq
  have fixed := hq.1
  simp only [Ticket.fixed,decide_eq_true_eq] at fixed
  obtain ⟨i,o,law,hk,hc⟩ := ticket_law fixed.1
  have hp := pairOK_sound hl hh fixed.2
  have hp' := pairOK_sound hl hh hq.2
  rw [val_zero,val_add,← hk,← hc] at hp
  rw [val_zero,val_sub,val_add,val_one,← hk,← hc] at hp'
  obtain ⟨i',o',law',aux⟩ := relay_price law hs hs' hp hp'
  exact ⟨i',o',law',fun a b hab => aux a b (hab.trans hu)⟩

def chargeOK (b g e : ℤ) : Bool :=
  decide (0 ≤ e ∧ chordOK b g = true ∧ 10000*g ≤ e^2)

theorem charge_sound {b g : ℤ} (hc : chargeOK b g e = true) (hr : 0 ≤ r)
    (x y : ℝ) (hxy : |x-y| ≤ val b) :
    travel (pt r x) (pt r y) ≤ val e*r := by
  simp only [chargeOK,decide_eq_true_eq] at hc
  have hq := cast_le_real hc.2.2
  push_cast at hq
  have he : val g ≤ (val e)^2 := by unfold val; linarith only [hq]
  have hch := (chordOK_sound hc.2.1 (x-y) hxy).trans he
  apply le_of_sq_le_sq _ (mul_nonneg (val_nn hc.1) hr)
  rw [pt_sq]
  linarith only [mul_le_mul_of_nonneg_right hch (sq_nonneg r)]


theorem val_neg (z : ℤ) : val (-z) = -val z := by
  unfold val
  push_cast
  ring

theorem two_pi : 2*π ≤ val 62832 := by
  have he : val 62832 = 2*val 31416 := by norm_num [val]
  linarith only [high_pi,he]

def Block (l h a b : ℤ) : Prop :=
  ∀ r : ℝ, val l ≤ r → r ≤ val h → 0 ≤ r → r ≤ 1 →
    ∀ t : ℝ, val a ≤ t → t ≤ val b → Plans r t

def Near (l h a b : ℤ) : Prop :=
  ∀ r : ℝ, val l ≤ r → r ≤ val h → 0 ≤ r → r ≤ 1 →
    ∀ u : ℝ, val a ≤ u → u ≤ val b → ∀ s : ℝ, r ≤ s → s ≤ 1 → Three r s u

theorem joinAngle {l h a m b : ℤ} (left : Block l h a m) (right : Block l h m b) :
    Block l h a b := by
  intro r hl hh h0 hr t ha hb
  rcases le_total t (val m) with he | he
  · exact left r hl hh h0 hr t ha he
  · exact right r hl hh h0 hr t he hb

theorem joinRadius {l m h a b : ℤ} (low : Block l m a b) (high : Block m h a b) :
    Block l h a b := by
  intro r hl hh h0 hr
  rcases le_total r (val m) with he | he
  · exact low r hl he h0 hr
  · exact high r he hh h0 hr

theorem joinNear {l h a m b : ℤ} (left : Near l h a m) (right : Near l h m b) :
    Near l h a b := by
  intro r hl hh h0 hr u ha hb
  rcases le_total u (val m) with he | he
  · exact left r hl hh h0 hr u ha he
  · exact right r hl hh h0 hr u he hb

def tripleOK (l h a b : ℤ) (x y : Ticket) : Bool :=
  decide (0 ≤ x.width ∧ 62832 ≤ x.width+x.width+y.width ∧ b ≤ x.angle ∧
    x.width-a ≤ y.angle ∧ b-x.width ≤ y.angle ∧ y.go l h 0 = true)

theorem three_fit {a b : ℤ} {x y : Ticket} {s u : ℝ}
    (hl : val l ≤ r) (hh : r ≤ val h) (ha : val a ≤ u) (hb : u ≤ val b)
    (ht : tripleOK l h a b x y = true)
    (hx : u ≤ val x.angle → Relay r s u (val x.width)) : Three r s u := by
  simp only [tripleOK,decide_eq_true_eq] at ht
  obtain ⟨hp,hw,hu,hv,hw',hy⟩ := ht
  have h1 := two_pi.trans (val_mono hw)
  rw [val_add,val_add] at h1
  have h2 := val_mono hv
  have h3 := val_mono hw'
  rw [val_sub] at h2 h3
  refine ⟨val x.width,val y.width,val_nn hp,by linarith only [h1],
    hx (hb.trans (val_mono hu)),ticket_free hl hh hy ?_⟩
  exact abs_le.mpr ⟨by linarith only [ha,h2],by linarith only [hb,h3]⟩

theorem unitBlock (l h a b : ℤ) (x y : Ticket)
    (test : tripleOK l h a b x y = true ∧ x.fixed l h = true) :
    Block l h a b := by
  intro r hl hh _ hr t ha hb
  exact Or.inl (three_fit hl hh ha hb test.1 (ticket_fixed hl hh hr test.2))

theorem nearBlock (l h a b : ℤ) (x y : Ticket)
    (test : tripleOK l h a b x y = true ∧ x.anywhere l h = true) :
    Near l h a b := by
  intro r hl hh _ _ u ha hb s hs hs'
  exact three_fit hl hh ha hb test.1 (ticket_anywhere hl hh hs hs' test.2)

def gapOK (l h f g : ℤ) (x y : Ticket) : Bool :=
  decide (0 ≤ f ∧ 0 ≤ g ∧ g ≤ 31415 ∧ 62832 ≤ f+g+x.width+y.width ∧
    f ≤ x.angle ∧ g ≤ y.angle ∧ x.go l h 0 = true ∧ y.go l h 0 = true)

theorem gap_sound {f g : ℤ} {x y : Ticket}
    (hl : val l ≤ r) (hh : r ≤ val h) (ht : gapOK l h f g x y = true) :
    0 ≤ val f ∧ 0 ≤ val g ∧ val g ≤ π ∧ Gap r (val f) (val g) := by
  simp only [gapOK,decide_eq_true_eq] at ht
  obtain ⟨hf,hg,hpi,hw,hx,hy,hx',hy'⟩ := ht
  have h1 := two_pi.trans (val_mono hw)
  rw [val_add,val_add,val_add] at h1
  exact ⟨val_nn hf,val_nn hg,(val_mono hpi).trans low_pi,val x.width,val y.width,h1,
    ticket_free hl hh hx' (val_mono hx),ticket_free hl hh hy' (val_mono hy)⟩

theorem finishNear (l h g : ℤ) (x : Ticket) (test : gapOK l h g g x x = true)
    (near : Near l h 0 g) : Block l h 0 31416 := by
  intro r hl hh h0 hr _ _ _
  obtain ⟨hf,hg,hpi,hgap⟩ := gap_sound hl hh test
  refine Or.inr ⟨val g,val g,hf,hg,hpi,hgap,?_⟩
  intro v s hv hv' hs hs'
  exact Or.inl (near r hl hh h0 hr |v| (val_zero.le.trans (abs_nonneg v))
    (abs_le.mpr ⟨hv,hv'⟩) s hs hs')

def quadOK (l h a b lo hi e : ℤ) (x y : Ticket) : Bool :=
  decide (0 ≤ x.width ∧ 31416 ≤ x.width+y.width ∧ -lo ≤ x.angle ∧ hi ≤ x.angle ∧
    31416+hi-a ≤ y.angle ∧ b-lo-31415 ≤ y.angle ∧
    x.anywhere l h = true ∧ y.go l h e = true)

theorem four_fit {a b lo hi g : ℤ} {x y : Ticket} {s v : ℝ}
    (hl : val l ≤ r) (hh : r ≤ val h) (h0 : 0 ≤ r)
    (ha : val a ≤ t) (hb : t ≤ val b) (hs : r ≤ s) (hs' : s ≤ 1)
    (hc : chargeOK b g e = true) (ht : quadOK l h a b lo hi e x y = true)
    (hlo : val lo ≤ v) (hhi : v ≤ val hi) : Four r s t v := by
  simp only [quadOK,decide_eq_true_eq] at ht
  obtain ⟨hp,hw,hu,hv,hu',hv',hx,hy⟩ := ht
  have h1 := high_pi.trans (val_mono hw)
  rw [val_add] at h1
  have h2 := val_mono hu
  rw [val_neg] at h2
  have h3 := val_mono hu'
  have h4 := val_mono hv'
  rw [val_sub,val_add] at h3
  rw [val_sub,val_sub] at h4
  have h5 : |v| ≤ val x.angle := abs_le.mpr
    ⟨by linarith only [hlo,h2],hhi.trans (val_mono hv)⟩
  have h6 : |π+v-t| ≤ val y.angle := abs_le.mpr
    ⟨by linarith only [h4,hlo,hb,low_pi],by linarith only [h3,hhi,ha,high_pi]⟩
  refine ⟨val x.width,val y.width,val_nn hp,h1,ticket_anywhere hl hh hs hs' hx h5,?_⟩
  intro c d hcd
  exact ticket_go hl hh hy (charge_sound hc h0 c d (hcd.trans hb)) h6

theorem boxBlock (l h a b f g w z e : ℤ) (u v x₁ y₁ x₂ y₂ x₃ y₃ : Ticket)
    (test : f < a ∧ chargeOK b z e = true ∧ gapOK l h f g u v = true ∧
      quadOK l h a b (-f) f e x₁ y₁ = true ∧ quadOK l h a b (-w) (-f) e x₂ y₂ = true ∧
      quadOK l h a b (-g) (-w) e x₃ y₃ = true) : Block l h a b := by
  intro r hl hh h0 _ t ha hb
  obtain ⟨hfa,hc,hj,h1,h2,h3⟩ := test
  obtain ⟨hf,hg,hpi,hgap⟩ := gap_sound hl hh hj
  refine Or.inr ⟨val f,val g,hf,hg,hpi,hgap,?_⟩
  intro q s hq hq' hs hs'
  refine Or.inr ⟨lt_of_le_of_lt hq' (lt_of_lt_of_le (val_lt hfa) ha),?_⟩
  rcases le_total (val (-f)) q with hq1 | hq1
  · exact four_fit hl hh h0 ha hb hs hs' hc h1 hq1 hq'
  rcases le_total (val (-w)) q with hq2 | hq2
  · exact four_fit hl hh h0 ha hb hs hs' hc h2 hq2 hq1
  · exact four_fit hl hh h0 ha hb hs hs' hc h3 (by rw [val_neg]; exact hq) hq2


-- BEGIN CERTIFICATE
theorem band00p00 : Block 0 1950 0 19158 :=
  unitBlock 0 1950 0 19158 ⟨20887,3529,15068,19158,26768⟩ ⟨21058,3520,15042,20887,29907⟩ (by decide +kernel)

theorem band00p01 : Block 0 1950 19158 31416 :=
  unitBlock 0 1950 19158 31416 ⟨20033,3578,15196,31416,40000⟩ ⟨22766,3427,14804,11383,11618⟩ (by decide +kernel)

theorem band00 : Block 0 1950 0 31416 :=
  (joinAngle band00p00 band00p01)

theorem band01p00 : Block 1950 2050 0 18177 :=
  unitBlock 1950 2050 0 18177 ⟨20937,3527,15060,18177,24891⟩ ⟨20958,3525,15058,20937,29994⟩ (by decide +kernel)

theorem band01p01 : Block 1950 2050 18177 31416 :=
  unitBlock 1950 2050 18177 31416 ⟨19881,3586,15220,31416,40000⟩ ⟨23070,3411,14764,11535,11895⟩ (by decide +kernel)

theorem band01 : Block 1950 2050 0 31416 :=
  (joinAngle band01p00 band01p01)

theorem band02p00 : Block 2050 2070 0 17997 :=
  unitBlock 2050 2070 0 17997 ⟨20948,3526,15058,17997,24541⟩ ⟨20936,3527,15060,20948,30013⟩ (by decide +kernel)

theorem band02p01 : Block 2050 2070 17997 31416 :=
  unitBlock 2050 2070 17997 31416 ⟨19871,3587,15221,31416,40000⟩ ⟨23090,3410,14761,11545,11913⟩ (by decide +kernel)

theorem band02 : Block 2050 2070 0 31416 :=
  (joinAngle band02p00 band02p01)

theorem band03p00 : Block 2070 2085 0 17868 :=
  unitBlock 2070 2085 0 17868 ⟨20955,3526,15057,17868,24290⟩ ⟨20922,3527,15063,20955,30025⟩ (by decide +kernel)

theorem band03p01 : Block 2070 2085 17868 31252 :=
  unitBlock 2070 2085 17868 31252 ⟨19853,3588,15224,31252,39999⟩ ⟨23126,3408,14757,11399,11647⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band03p02 : Block 2070 2085 31252 31416 :=
  boxBlock 2070 2085 31252 31416 7398 7484 7484 40000 20000
    ⟨23983,3363,14649,7398,5228⟩ ⟨23967,3364,14650,7484,5345⟩
    ⟨12395,4058,16690,7398,5228⟩ ⟨19021,3636,15358,7562,5452⟩
    ⟨12379,4059,16694,7484,5345⟩ ⟨19037,3635,15355,7485,5346⟩
    ⟨12379,4059,16694,7484,5345⟩ ⟨19037,3635,15355,7485,5346⟩
    (by decide +kernel)

theorem band03 : Block 2070 2085 0 31416 :=
  (joinAngle band03p00 (joinAngle band03p01 band03p02))

theorem band04p00 : Block 2085 2095 0 17783 :=
  unitBlock 2085 2095 0 17783 ⟨20960,3525,15057,17783,24123⟩ ⟨20912,3528,15063,20960,30034⟩ (by decide +kernel)

theorem band04p01 : Block 2085 2095 17783 31133 :=
  unitBlock 2085 2095 17783 31133 ⟨19840,3589,15226,31133,39994⟩ ⟨23152,3407,14753,11293,11455⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band04p02 : Block 2085 2095 31133 31416 :=
  boxBlock 2085 2095 31133 31416 7371 7516 7516 40000 20000
    ⟨23986,3363,14648,7371,5192⟩ ⟨23959,3364,14652,7516,5389⟩
    ⟨12432,4055,16682,7371,5192⟩ ⟨18984,3638,15364,7654,5578⟩
    ⟨12404,4057,16688,7516,5389⟩ ⟨19012,3637,15359,7517,5390⟩
    ⟨12404,4057,16688,7516,5389⟩ ⟨19012,3637,15359,7517,5390⟩
    (by decide +kernel)

theorem band04 : Block 2085 2095 0 31416 :=
  (joinAngle band04p00 (joinAngle band04p01 band04p02))

theorem band05p00 : Block 2095 2105 0 17699 :=
  unitBlock 2095 2105 0 17699 ⟨20965,3525,15056,17699,23959⟩ ⟨20902,3529,15065,20965,30042⟩ (by decide +kernel)

theorem band05p01 : Block 2095 2105 17699 31004 :=
  unitBlock 2095 2105 17699 31004 ⟨19826,3589,15230,31004,39986⟩ ⟨23180,3405,14750,11178,11247⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band05p02 : Block 2095 2105 31004 31416 :=
  boxBlock 2095 2105 31004 31416 7317 7528 7528 40000 20000
    ⟨24014,3362,14643,7317,5120⟩ ⟨23973,3364,14649,7528,5405⟩
    ⟨12465,4053,16673,7317,5120⟩ ⟨18951,3640,15369,7729,5683⟩
    ⟨12424,4056,16683,7528,5405⟩ ⟨18992,3638,15362,7529,5406⟩
    ⟨12424,4056,16683,7528,5405⟩ ⟨18992,3638,15362,7529,5406⟩
    (by decide +kernel)

theorem band05 : Block 2095 2105 0 31416 :=
  (joinAngle band05p00 (joinAngle band05p01 band05p02))

theorem band06p00 : Block 2105 2120 0 17568 :=
  unitBlock 2105 2120 0 17568 ⟨20973,3524,15056,17568,23702⟩ ⟨20886,3529,15069,20973,30056⟩ (by decide +kernel)

theorem band06p01 : Block 2105 2120 17568 30828 :=
  unitBlock 2105 2120 17568 30828 ⟨19807,3590,15233,30828,39969⟩ ⟨23218,3403,14745,11021,10966⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band06p02 : Block 2105 2120 30828 31215 :=
  boxBlock 2105 2120 30828 31215 7209 7614 7614 39998 20000
    ⟨24043,3360,14641,7209,4976⟩ ⟨23966,3364,14650,7614,5523⟩
    ⟨12508,4050,16662,7209,4976⟩ ⟨18908,3643,15376,7797,5778⟩
    ⟨12428,4055,16683,7614,5523⟩ ⟨18988,3638,15363,7414,5250⟩
    ⟨12428,4055,16683,7614,5523⟩ ⟨18988,3638,15363,7414,5250⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band06p03 : Block 2105 2120 31215 31416 :=
  boxBlock 2105 2120 31215 31416 7405 7514 7514 40000 20000
    ⟨23967,3364,14650,7405,5238⟩ ⟨23946,3365,14653,7514,5386⟩
    ⟨12468,4052,16674,7405,5238⟩ ⟨18948,3640,15370,7606,5512⟩
    ⟨12449,4054,16677,7514,5386⟩ ⟨18967,3639,15367,7515,5387⟩
    ⟨12449,4054,16677,7514,5386⟩ ⟨18967,3639,15367,7515,5387⟩
    (by decide +kernel)

theorem band06 : Block 2105 2120 0 31416 :=
  (joinAngle (joinAngle band06p00 band06p01) (joinAngle band06p02 band06p03))

theorem band07p00 : Block 2120 2145 0 17374 :=
  unitBlock 2120 2145 0 17374 ⟨20986,3524,15052,17374,23319⟩ ⟨20860,3531,15071,20986,30079⟩ (by decide +kernel)

theorem band07p01 : Block 2120 2145 17374 30545 :=
  unitBlock 2120 2145 17374 30545 ⟨19776,3592,15237,30545,39929⟩ ⟨23280,3400,14736,10769,10519⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band07p02 : Block 2120 2145 30545 30827 :=
  boxBlock 2120 2145 30545 30827 7025 7782 7782 39969 19993
    ⟨24086,3358,14635,7025,4736⟩ ⟨23939,3366,14653,7782,5757⟩
    ⟨12573,4045,16648,7025,4736⟩ ⟨18843,3646,15388,7896,5918⟩
    ⟨12426,4055,16684,7782,5757⟩ ⟨18990,3638,15362,7194,4956⟩
    ⟨12426,4055,16684,7782,5757⟩ ⟨18990,3638,15362,7194,4956⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band07p03 : Block 2120 2145 30827 31120 :=
  boxBlock 2120 2145 30827 31120 7175 7629 7629 39993 19999
    ⟨24058,3360,14638,7175,4931⟩ ⟨23970,3364,14649,7629,5544⟩
    ⟨12546,4047,16654,7175,4931⟩ ⟨18870,3645,15382,7764,5732⟩
    ⟨12457,4053,16676,7629,5544⟩ ⟨18959,3640,15368,7334,5142⟩
    ⟨12457,4053,16676,7629,5544⟩ ⟨18959,3640,15368,7334,5142⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band07p04 : Block 2120 2145 31120 31416 :=
  boxBlock 2120 2145 31120 31416 7327 7477 7477 40000 20000
    ⟨24029,3361,14642,7327,5133⟩ ⟨23999,3362,14647,7477,5335⟩
    ⟨12517,4049,16661,7327,5133⟩ ⟨18899,3643,15378,7623,5536⟩
    ⟨12488,4051,16668,7477,5335⟩ ⟨18928,3641,15374,7478,5337⟩
    ⟨12488,4051,16668,7477,5335⟩ ⟨18928,3641,15374,7478,5337⟩
    (by decide +kernel)

theorem band07 : Block 2120 2145 0 31416 :=
  (joinAngle (joinAngle band07p00 band07p01) (joinAngle band07p02 (joinAngle band07p03 band07p04)))

theorem band08p00 : Block 2145 2170 0 17174 :=
  unitBlock 2145 2170 0 17174 ⟨20999,3523,15051,17174,22924⟩ ⟨20834,3532,15076,20999,30101⟩ (by decide +kernel)

theorem band08p01 : Block 2145 2170 17174 30273 :=
  unitBlock 2145 2170 17174 30273 ⟨19746,3594,15241,30273,39876⟩ ⟨23340,3397,14729,10527,10096⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band08p02 : Block 2145 2170 30273 30709 :=
  boxBlock 2145 2170 30273 30709 6908 7871 7871 39954 19989
    ⟨24121,3356,14631,6908,4586⟩ ⟨23932,3366,14654,7871,5882⟩
    ⟨12652,4040,16628,6908,4586⟩ ⟨18764,3651,15400,8051,6140⟩
    ⟨12464,4053,16673,7871,5882⟩ ⟨18952,3640,15369,7165,4918⟩
    ⟨12464,4053,16673,7871,5882⟩ ⟨18952,3640,15369,7165,4918⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band08p03 : Block 2145 2170 30709 31149 :=
  boxBlock 2145 2170 30709 31149 7134 7643 7643 39995 19999
    ⟨24077,3359,14636,7134,4878⟩ ⟨23978,3364,14648,7643,5563⟩
    ⟨12609,4043,16638,7134,4878⟩ ⟨18807,3649,15393,7841,5840⟩
    ⟨12510,4050,16662,7643,5563⟩ ⟨18906,3643,15376,7377,5200⟩
    ⟨12510,4050,16662,7643,5563⟩ ⟨18906,3643,15376,7377,5200⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band08p04 : Block 2145 2170 31149 31416 :=
  boxBlock 2145 2170 31149 31416 7366 7504 7504 40000 20000
    ⟨23995,3363,14646,7366,5185⟩ ⟨23967,3364,14650,7504,5372⟩
    ⟨12564,4046,16649,7366,5185⟩ ⟨18852,3646,15385,7633,5549⟩
    ⟨12538,4048,16655,7504,5372⟩ ⟨18878,3644,15382,7505,5374⟩
    ⟨12538,4048,16655,7504,5372⟩ ⟨18878,3644,15382,7505,5374⟩
    (by decide +kernel)

theorem band08 : Block 2145 2170 0 31416 :=
  (joinAngle (joinAngle band08p00 band08p01) (joinAngle band08p02 (joinAngle band08p03 band08p04)))

theorem band09p00 : Block 2170 2205 0 16913 :=
  unitBlock 2170 2205 0 16913 ⟨21017,3522,15048,16913,22407⟩ ⟨20798,3534,15081,21017,30132⟩ (by decide +kernel)

theorem band09p01 : Block 2170 2205 16913 29911 :=
  unitBlock 2170 2205 16913 29911 ⟨19706,3596,15248,29911,39781⟩ ⟨23420,3392,14720,10205,9542⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band09p02 : Block 2170 2205 29911 30293 :=
  boxBlock 2170 2205 29911 30293 6691 8065 8065 39880 19970
    ⟨24174,3354,14624,6691,4313⟩ ⟨23902,3367,14659,8065,6160⟩
    ⟨12746,4033,16607,6691,4313⟩ ⟨18670,3657,15416,8196,6350⟩
    ⟨12475,4052,16671,8065,6160⟩ ⟨18941,3641,15370,6943,4630⟩
    ⟨12475,4052,16671,8065,6160⟩ ⟨18941,3641,15370,6943,4630⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band09p03 : Block 2170 2205 30293 30686 :=
  boxBlock 2170 2205 30293 30686 6893 7858 7858 39951 19988
    ⟨24136,3355,14630,6893,4567⟩ ⟨23945,3365,14653,7858,5864⟩
    ⟨12710,4036,16614,6893,4567⟩ ⟨18706,3654,15411,8016,6089⟩
    ⟨12519,4049,16660,7858,5864⟩ ⟨18897,3643,15379,7129,4871⟩
    ⟨12519,4049,16660,7858,5864⟩ ⟨18897,3643,15379,7129,4871⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band09p04 : Block 2170 2205 30686 31093 :=
  boxBlock 2170 2205 30686 31093 7099 7647 7647 39992 19998
    ⟨24097,3357,14635,7099,4832⟩ ⟨23989,3363,14647,7647,5569⟩
    ⟨12671,4039,16623,7099,4832⟩ ⟨18745,3652,15404,7829,5823⟩
    ⟨12562,4046,16650,7647,5569⟩ ⟨18854,3646,15385,7325,5130⟩
    ⟨12562,4046,16650,7647,5569⟩ ⟨18854,3646,15385,7325,5130⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band09p05 : Block 2170 2205 31093 31416 :=
  boxBlock 2170 2205 31093 31416 7308 7483 7483 40000 20000
    ⟨24038,3360,14642,7308,5108⟩ ⟨24003,3362,14646,7483,5344⟩
    ⟨12628,4042,16634,7308,5108⟩ ⟨18788,3650,15396,7631,5547⟩
    ⟨12596,4044,16641,7483,5344⟩ ⟨18820,3648,15390,7484,5345⟩
    ⟨12596,4044,16641,7483,5344⟩ ⟨18820,3648,15390,7484,5345⟩
    (by decide +kernel)

theorem band09 : Block 2170 2205 0 31416 :=
  (joinAngle (joinAngle band09p00 (joinAngle band09p01 band09p02)) (joinAngle band09p03 (joinAngle band09p04 band09p05)))

theorem band10p00 : Block 2205 2245 0 16630 :=
  unitBlock 2205 2245 0 16630 ⟨21037,3521,15045,16630,21844⟩ ⟨20758,3537,15086,21037,30167⟩ (by decide +kernel)

theorem band10p01 : Block 2205 2245 16630 29529 :=
  unitBlock 2205 2245 16630 29529 ⟨19662,3599,15254,29529,39653⟩ ⟨23508,3388,14707,9867,8972⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band10p02 : Block 2205 2245 29529 30015 :=
  boxBlock 2205 2245 29529 30015 6501 8219 8219 39811 19953
    ⟨24229,3351,14617,6501,4080⟩ ⟨23883,3369,14660,8219,6384⟩
    ⟨12861,4026,16578,6501,4080⟩ ⟨18555,3663,15436,8388,6633⟩
    ⟨12515,4049,16662,8219,6384⟩ ⟨18901,3643,15377,6819,4473⟩
    ⟨12515,4049,16662,8219,6384⟩ ⟨18901,3643,15377,6819,4473⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band10p03 : Block 2205 2245 30015 30503 :=
  boxBlock 2205 2245 30015 30503 6754 7957 7957 39922 19981
    ⟨24182,3353,14623,6754,4391⟩ ⟨23939,3366,14653,7957,6005⟩
    ⟨12814,4029,16589,6754,4391⟩ ⟨18602,3661,15427,8155,6290⟩
    ⟨12570,4046,16648,7957,6005⟩ ⟨18846,3646,15387,7045,4762⟩
    ⟨12570,4046,16648,7957,6005⟩ ⟨18846,3646,15387,7045,4762⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band10p04 : Block 2205 2245 30503 31003 :=
  boxBlock 2205 2245 30503 31003 7006 7699 7699 39986 19997
    ⟨24133,3356,14629,7006,4711⟩ ⟨23994,3363,14646,7699,5641⟩
    ⟨12764,4032,16602,7006,4711⟩ ⟨18652,3658,15418,7919,5951⟩
    ⟨12626,4042,16634,7699,5641⟩ ⟨18790,3649,15397,7287,5080⟩
    ⟨12626,4042,16634,7699,5641⟩ ⟨18790,3649,15397,7287,5080⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band10p05 : Block 2205 2245 31003 31416 :=
  boxBlock 2205 2245 31003 31416 7272 7486 7486 40000 20000
    ⟨24058,3360,14638,7272,5060⟩ ⟨24016,3362,14643,7486,5348⟩
    ⟨12713,4036,16613,7272,5060⟩ ⟨18703,3655,15410,7685,5621⟩
    ⟨12670,4039,16623,7486,5348⟩ ⟨18746,3652,15404,7487,5349⟩
    ⟨12670,4039,16623,7486,5348⟩ ⟨18746,3652,15404,7487,5349⟩
    (by decide +kernel)

theorem band10 : Block 2205 2245 0 31416 :=
  (joinAngle (joinAngle band10p00 (joinAngle band10p01 band10p02)) (joinAngle band10p03 (joinAngle band10p04 band10p05)))

theorem band11p00 : Block 2245 2290 0 16316 :=
  unitBlock 2245 2290 0 16316 ⟨21061,3520,15042,16316,21217⟩ ⟨20710,3539,15094,21061,30208⟩ (by decide +kernel)

theorem band11p01 : Block 2245 2290 16316 29105 :=
  unitBlock 2245 2290 16316 29105 ⟨19613,3602,15262,29105,39478⟩ ⟨23606,3383,14695,9492,8354⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band11p02 : Block 2245 2290 29105 29699 :=
  boxBlock 2245 2290 29105 29699 6286 8396 8396 39714 19929
    ⟨24291,3347,14611,6286,3823⟩ ⟨23859,3370,14663,8396,6645⟩
    ⟨12991,4017,16547,6286,3823⟩ ⟨18425,3671,15458,8597,6947⟩
    ⟨12558,4046,16652,8396,6645⟩ ⟨18858,3646,15384,6680,4299⟩
    ⟨12558,4046,16652,8396,6645⟩ ⟨18858,3646,15384,6680,4299⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band11p03 : Block 2245 2290 29699 30305 :=
  boxBlock 2245 2290 29699 30305 6594 8074 8074 39883 19971
    ⟨24233,3350,14618,6594,4193⟩ ⟨23931,3366,14654,8074,6173⟩
    ⟨12934,4021,16560,6594,4193⟩ ⟨18482,3668,15447,8311,6519⟩
    ⟨12629,4041,16635,8074,6173⟩ ⟨18787,3650,15396,6964,4657⟩
    ⟨12629,4041,16635,8074,6173⟩ ⟨18787,3650,15396,6964,4657⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band11p04 : Block 2245 2290 30305 30935 :=
  boxBlock 2245 2290 30305 30935 6912 7748 7748 39980 19995
    ⟨24172,3354,14624,6912,4591⟩ ⟨24000,3362,14647,7748,5709⟩
    ⟨12872,4025,16575,6912,4591⟩ ⟨18544,3664,15437,8023,6099⟩
    ⟨12701,4037,16616,7748,5709⟩ ⟨18715,3654,15408,7268,5054⟩
    ⟨12701,4037,16616,7748,5709⟩ ⟨18715,3654,15408,7268,5054⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band11p05 : Block 2245 2290 30935 31416 :=
  boxBlock 2245 2290 30935 31416 7244 7495 7495 40000 20000
    ⟨24073,3359,14636,7244,5023⟩ ⟨24020,3361,14644,7495,5360⟩
    ⟨12806,4030,16591,7244,5023⟩ ⟨18610,3660,15426,7725,5677⟩
    ⟨12753,4033,16604,7495,5360⟩ ⟨18663,3657,15417,7496,5361⟩
    ⟨12753,4033,16604,7495,5360⟩ ⟨18663,3657,15417,7496,5361⟩
    (by decide +kernel)

theorem band11 : Block 2245 2290 0 31416 :=
  (joinAngle (joinAngle band11p00 (joinAngle band11p01 band11p02)) (joinAngle band11p03 (joinAngle band11p04 band11p05)))

theorem band12p00 : Block 2290 2330 0 16055 :=
  unitBlock 2290 2330 0 16055 ⟨21082,3518,15040,16055,20696⟩ ⟨20668,3541,15101,21082,30244⟩ (by decide +kernel)

theorem band12p01 : Block 2290 2330 16055 28779 :=
  unitBlock 2290 2330 16055 28779 ⟨19573,3604,15268,28779,39319⟩ ⟨23686,3379,14685,9206,7894⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band12p02 : Block 2290 2330 28779 29646 :=
  boxBlock 2290 2330 28779 29646 6155 8478 8478 39696 19924
    ⟨24342,3345,14603,6155,3671⟩ ⟨23857,3370,14663,8478,6768⟩
    ⟨13115,4009,16518,6155,3671⟩ ⟨18301,3679,15478,8792,7245⟩
    ⟨12631,4041,16634,8478,6768⟩ ⟨18785,3650,15396,6709,4335⟩
    ⟨12631,4041,16634,8478,6768⟩ ⟨18785,3650,15396,6709,4335⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band12p03 : Block 2290 2330 29646 30538 :=
  boxBlock 2290 2330 29646 30538 6605 8008 8008 39928 19982
    ⟨24256,3349,14615,6605,4207⟩ ⟨23963,3364,14651,8008,6078⟩
    ⟨13029,4014,16539,6605,4207⟩ ⟨18387,3673,15465,8375,6614⟩
    ⟨12739,4034,16607,8008,6078⟩ ⟨18677,3656,15415,7131,4874⟩
    ⟨12739,4034,16607,8008,6078⟩ ⟨18677,3656,15415,7131,4874⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band12p04 : Block 2290 2330 30538 31416 :=
  boxBlock 2290 2330 30538 31416 7090 7548 7548 40000 20000
    ⟨24145,3355,14628,7090,4820⟩ ⟨24049,3360,14639,7548,5432⟩
    ⟨12935,4021,16560,7090,4820⟩ ⟨18481,3668,15447,7968,6021⟩
    ⟨12838,4027,16584,7548,5432⟩ ⟨18578,3662,15431,7549,5434⟩
    ⟨12838,4027,16584,7548,5432⟩ ⟨18578,3662,15431,7549,5434⟩
    (by decide +kernel)

theorem band12 : Block 2290 2330 0 31416 :=
  (joinAngle (joinAngle band12p00 band12p01) (joinAngle band12p02 (joinAngle band12p03 band12p04)))

theorem band13p00 : Block 2330 2370 0 15812 :=
  unitBlock 2330 2370 0 15812 ⟨21102,3517,15037,15812,20210⟩ ⟨20628,3544,15105,21102,30279⟩ (by decide +kernel)

theorem band13p01 : Block 2330 2370 15812 28453 :=
  unitBlock 2330 2370 15812 28453 ⟨19533,3606,15275,28453,39139⟩ ⟨23766,3375,14675,8920,7443⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band13p02 : Block 2330 2370 28453 29481 :=
  boxBlock 2330 2370 28453 29481 6000 8595 8595 39635 19909
    ⟨24394,3342,14598,6000,3494⟩ ⟨23843,3371,14665,8595,6944⟩
    ⟨13233,4000,16492,6000,3494⟩ ⟨18183,3686,15498,8963,7510⟩
    ⟨12686,4038,16620,8595,6944⟩ ⟨18730,3653,15406,6661,4276⟩
    ⟨12686,4038,16620,8595,6944⟩ ⟨18730,3653,15406,6661,4276⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band13p03 : Block 2330 2370 29481 30551 :=
  boxBlock 2330 2370 29481 30551 6538 8028 8028 39930 19983
    ⟨24291,3347,14611,6538,4125⟩ ⟨23975,3364,14648,8028,6107⟩
    ⟨13130,4007,16516,6538,4125⟩ ⟨18286,3679,15482,8473,6760⟩
    ⟨12817,4029,16588,8028,6107⟩ ⟨18599,3661,15427,7164,4917⟩
    ⟨12817,4029,16588,8028,6107⟩ ⟨18599,3661,15427,7164,4917⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band13p04 : Block 2330 2370 30551 31416 :=
  boxBlock 2330 2370 30551 31416 7116 7576 7576 40000 20000
    ⟨24119,3356,14632,7116,4854⟩ ⟨24021,3361,14644,7576,5471⟩
    ⟨13014,4015,16543,7116,4854⟩ ⟨18402,3673,15461,7981,6039⟩
    ⟨12917,4022,16565,7576,5471⟩ ⟨18499,3667,15444,7577,5472⟩
    ⟨12917,4022,16565,7576,5471⟩ ⟨18499,3667,15444,7577,5472⟩
    (by decide +kernel)

theorem band13 : Block 2330 2370 0 31416 :=
  (joinAngle (joinAngle band13p00 band13p01) (joinAngle band13p02 (joinAngle band13p03 band13p04)))

theorem band14p00 : Block 2370 2430 0 15454 :=
  unitBlock 2370 2430 0 15454 ⟨21135,3516,15031,15454,19494⟩ ⟨20562,3547,15117,21135,30335⟩ (by decide +kernel)

theorem band14p01 : Block 2370 2430 15454 27976 :=
  unitBlock 2370 2430 15454 27976 ⟨19476,3609,15285,27976,38839⟩ ⟨23880,3369,14660,8500,6801⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band14p02 : Block 2370 2430 27976 28892 :=
  boxBlock 2370 2430 27976 28892 5700 8867 8867 39376 19844
    ⟨24474,3338,14588,5700,3162⟩ ⟨23791,3373,14672,8867,7361⟩
    ⟨13380,3991,16457,5700,3162⟩ ⟨18036,3694,15525,9140,7789⟩
    ⟨12701,4037,16616,8867,7361⟩ ⟨18715,3654,15408,6344,3892⟩
    ⟨12701,4037,16616,8867,7361⟩ ⟨18715,3654,15408,6344,3892⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band14p03 : Block 2370 2430 28892 29820 :=
  boxBlock 2370 2430 28892 29820 6175 8359 8359 39753 19939
    ⟨24385,3343,14598,6175,3694⟩ ⟨23913,3367,14656,8359,6590⟩
    ⟨13292,3997,16477,6175,3694⟩ ⟨18124,3689,15509,8699,7102⟩
    ⟨12821,4028,16589,8359,6590⟩ ⟨18595,3661,15429,6764,4404⟩
    ⟨12821,4028,16589,8359,6590⟩ ⟨18595,3661,15429,6764,4404⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band14p04 : Block 2370 2430 29820 30786 :=
  boxBlock 2370 2430 29820 30786 6664 7848 7848 39964 19991
    ⟨24288,3348,14610,6664,4279⟩ ⟨24032,3361,14641,7848,5850⟩
    ⟨13194,4003,16500,6664,4279⟩ ⟨18222,3683,15493,8260,6444⟩
    ⟨12939,4020,16561,7848,5850⟩ ⟨18477,3668,15448,7219,4989⟩
    ⟨12939,4020,16561,7848,5850⟩ ⟨18477,3668,15448,7219,4989⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band14p05 : Block 2370 2430 30786 31416 :=
  boxBlock 2370 2430 30786 31416 7185 7515 7515 40000 20000
    ⟨24101,3357,14634,7185,4945⟩ ⟨24031,3361,14641,7515,5387⟩
    ⟨13085,4011,16525,7185,4945⟩ ⟨18331,3677,15473,7815,5803⟩
    ⟨13013,4015,16543,7515,5387⟩ ⟨18403,3672,15462,7516,5389⟩
    ⟨13013,4015,16543,7515,5387⟩ ⟨18403,3672,15462,7516,5389⟩
    (by decide +kernel)

theorem band14 : Block 2370 2430 0 31416 :=
  (joinAngle (joinAngle band14p00 (joinAngle band14p01 band14p02)) (joinAngle band14p03 (joinAngle band14p04 band14p05)))

theorem band15p00 : Block 2430 2500 0 15069 :=
  unitBlock 2430 2500 0 15069 ⟨21172,3513,15027,15069,18725⟩ ⟨20488,3552,15127,21172,30399⟩ (by decide +kernel)

theorem band15p01 : Block 2430 2500 15069 27474 :=
  unitBlock 2430 2500 15069 27474 ⟨19413,3613,15294,27474,38477⟩ ⟨24006,3362,14645,8061,6154⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band15p02 : Block 2430 2500 27474 28476 :=
  boxBlock 2430 2500 27474 28476 5424 9097 9097 39152 19787
    ⟨24562,3334,14576,5424,2871⟩ ⟨23749,3375,14678,9097,7721⟩
    ⟨13565,3978,16415,5424,2871⟩ ⟨17851,3706,15556,9366,8150⟩
    ⟨12761,4033,16602,9097,7721⟩ ⟨18655,3658,15418,6158,3674⟩
    ⟨12761,4033,16602,9097,7721⟩ ⟨18655,3658,15418,6158,3674⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band15p03 : Block 2430 2500 28476 29512 :=
  boxBlock 2430 2500 28476 29512 5947 8528 8528 39647 19912
    ⟨24464,3339,14588,5947,3434⟩ ⟨23893,3368,14659,8528,6843⟩
    ⟨13470,3985,16436,5947,3434⟩ ⟨17946,3700,15539,8887,7392⟩
    ⟨12902,4023,16568,8528,6843⟩ ⟨18514,3666,15442,6625,4231⟩
    ⟨12902,4023,16568,8528,6843⟩ ⟨18514,3666,15442,6625,4231⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band15p04 : Block 2430 2500 29512 30586 :=
  boxBlock 2430 2500 29512 30586 6494 7952 7952 39936 19984
    ⟨24354,3344,14603,6494,4072⟩ ⟨24032,3361,14641,7952,5998⟩
    ⟨13361,3992,16461,6494,4072⟩ ⟨18055,3693,15521,8398,6648⟩
    ⟨13040,4014,16536,7952,5998⟩ ⟨18376,3674,15466,7123,4863⟩
    ⟨13040,4014,16536,7952,5998⟩ ⟨18376,3674,15466,7123,4863⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band15p05 : Block 2430 2500 30586 31416 :=
  boxBlock 2430 2500 30586 31416 7076 7517 7517 40000 20000
    ⟨24169,3354,14624,7076,4802⟩ ⟨24070,3359,14637,7517,5390⟩
    ⟨13238,4000,16490,7076,4802⟩ ⟨18178,3686,15499,7906,5932⟩
    ⟨13141,4007,16512,7517,5390⟩ ⟨18275,3680,15483,7518,5391⟩
    ⟨13141,4007,16512,7517,5390⟩ ⟨18275,3680,15483,7518,5391⟩
    (by decide +kernel)

theorem band15 : Block 2430 2500 0 31416 :=
  (joinAngle (joinAngle band15p00 (joinAngle band15p01 band15p02)) (joinAngle band15p03 (joinAngle band15p04 band15p05)))

theorem band16p00 : Block 2500 2600 0 14567 :=
  unitBlock 2500 2600 0 14567 ⟨21225,3511,15018,14567,17724⟩ ⟨20382,3558,15143,21225,30489⟩ (by decide +kernel)

theorem band16p01 : Block 2500 2600 14567 26809 :=
  unitBlock 2500 2600 14567 26809 ⟨19330,3618,15307,26809,37926⟩ ⟨24172,3354,14624,7479,5338⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band16p02 : Block 2500 2600 26809 27701 :=
  boxBlock 2500 2600 26809 27701 5012 9470 9470 38647 19659
    ⟨24680,3328,14562,5012,2460⟩ ⟨23670,3380,14687,9470,8318⟩
    ⟨13800,3963,16361,5012,2460⟩ ⟨17616,3720,15597,9619,8561⟩
    ⟨12798,4030,16593,9470,8318⟩ ⟨18618,3660,15424,5756,3223⟩
    ⟨12798,4030,16593,9470,8318⟩ ⟨18618,3660,15424,5756,3223⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band16p03 : Block 2500 2600 27701 28593 :=
  boxBlock 2500 2600 27701 28593 5465 8965 8965 39219 19804
    ⟨24599,3332,14572,5465,2914⟩ ⟨23803,3373,14670,8965,7514⟩
    ⟨13718,3968,16380,5465,2914⟩ ⟨17698,3715,15583,9180,7852⟩
    ⟨12929,4021,16562,8965,7514⟩ ⟨18487,3667,15448,6143,3657⟩
    ⟨12929,4021,16562,8965,7514⟩ ⟨18487,3667,15448,6143,3657⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band16p04 : Block 2500 2600 28593 29505 :=
  boxBlock 2500 2600 28593 29505 5928 8463 8463 39644 19911
    ⟨24509,3337,14583,5928,3413⟩ ⟨23932,3366,14654,8463,6745⟩
    ⟨13630,3974,16399,5928,3413⟩ ⟨17786,3709,15569,8751,7182⟩
    ⟨13056,4013,16532,8463,6745⟩ ⟨18360,3675,15468,6553,4143⟩
    ⟨13056,4013,16532,8463,6745⟩ ⟨18360,3675,15468,6553,4143⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band16p05 : Block 2500 2600 29505 30451 :=
  boxBlock 2500 2600 29505 30451 6411 7953 7953 39912 19978
    ⟨24410,3342,14595,6411,3972⟩ ⟨24058,3360,14638,7953,5999⟩
    ⟨13531,3981,16422,6411,3972⟩ ⟨17885,3704,15550,8322,6536⟩
    ⟨13183,4004,16502,7953,5999⟩ ⟨18233,3683,15490,6989,4690⟩
    ⟨13183,4004,16502,7953,5999⟩ ⟨18233,3683,15490,6989,4690⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band16p06 : Block 2500 2600 30451 31416 :=
  boxBlock 2500 2600 30451 31416 6925 7445 7445 40000 20000
    ⟨24290,3348,14610,6925,4607⟩ ⟨24172,3354,14624,7445,5292⟩
    ⟨13421,3988,16447,6925,4607⟩ ⟨17995,3697,15531,7890,5909⟩
    ⟨13304,3996,16474,7445,5292⟩ ⟨18112,3690,15510,7446,5293⟩
    ⟨13304,3996,16474,7445,5292⟩ ⟨18112,3690,15510,7446,5293⟩
    (by decide +kernel)

theorem band16 : Block 2500 2600 0 31416 :=
  (joinAngle (joinAngle band16p00 (joinAngle band16p01 band16p02)) (joinAngle (joinAngle band16p03 band16p04) (joinAngle band16p05 band16p06)))

theorem band17p00 : Block 2600 2690 0 14152 :=
  unitBlock 2600 2690 0 14152 ⟨21274,3508,15010,14152,16902⟩ ⟨20284,3563,15158,21274,30572⟩ (by decide +kernel)

theorem band17p01 : Block 2600 2690 14152 26294 :=
  unitBlock 2600 2690 14152 26294 ⟨19256,3622,15320,26294,37445⟩ ⟨24320,3346,14606,7038,4753⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band17p02 : Block 2600 2690 26294 27616 :=
  boxBlock 2600 2690 26294 27616 4789 9604 9604 38584 19643
    ⟨24786,3322,14551,4789,2250⟩ ⟨23653,3380,14690,9604,8537⟩
    ⟨14069,3945,16301,4789,2250⟩ ⟨17347,3736,15646,9911,9045⟩
    ⟨12948,4020,16557,9604,8537⟩ ⟨18468,3669,15450,5805,3277⟩
    ⟨12948,4020,16557,9604,8537⟩ ⟨18468,3669,15450,5805,3277⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band17p03 : Block 2600 2690 27616 28982 :=
  boxBlock 2600 2690 27616 28982 5469 8839 8839 39420 19855
    ⟨24661,3329,14564,5469,2918⟩ ⟨23863,3369,14664,8839,7318⟩
    ⟨13943,3953,16330,5469,2918⟩ ⟨17473,3728,15625,9269,7994⟩
    ⟨13156,4006,16508,8839,7318⟩ ⟨18260,3681,15485,6406,3966⟩
    ⟨13156,4006,16508,8839,7318⟩ ⟨18260,3681,15485,6406,3966⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band17p04 : Block 2600 2690 28982 30431 :=
  boxBlock 2600 2690 28982 30431 6201 8050 8050 39908 19977
    ⟨24509,3337,14583,6201,3724⟩ ⟨24072,3359,14636,8050,6138⟩
    ⟨13795,3963,16362,6201,3724⟩ ⟨17621,3719,15598,8635,7005⟩
    ⟨13361,3992,16461,8050,6138⟩ ⟨18055,3693,15521,7066,4789⟩
    ⟨13361,3992,16461,8050,6138⟩ ⟨18055,3693,15521,7066,4789⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band17p05 : Block 2600 2690 30431 31416 :=
  boxBlock 2600 2690 30431 31416 7001 7526 7526 40000 20000
    ⟨24215,3351,14620,7001,4705⟩ ⟨24090,3358,14634,7526,5402⟩
    ⟨13617,3975,16402,7001,4705⟩ ⟨17799,3709,15565,7986,6046⟩
    ⟨13490,3983,16432,7526,5402⟩ ⟨17926,3701,15543,7527,5404⟩
    ⟨13490,3983,16432,7526,5402⟩ ⟨17926,3701,15543,7527,5404⟩
    (by decide +kernel)

theorem band17 : Block 2600 2690 0 31416 :=
  (joinAngle (joinAngle band17p00 (joinAngle band17p01 band17p02)) (joinAngle band17p03 (joinAngle band17p04 band17p05)))

theorem band18p00 : Block 2690 2815 0 13622 :=
  unitBlock 2690 2815 0 13622 ⟨21342,3504,15001,13622,15859⟩ ⟨20148,3571,15178,21342,30688⟩ (by decide +kernel)

theorem band18p01 : Block 2690 2815 13622 25604 :=
  unitBlock 2690 2815 13622 25604 ⟨19164,3628,15334,25604,36727⟩ ⟨24504,3337,14583,6440,4006⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band18p02 : Block 2690 2815 25604 26794 :=
  boxBlock 2690 2815 25604 26794 4345 10011 10011 37913 19472
    ⟨24925,3316,14533,4345,1859⟩ ⟨23551,3386,14702,10011,9213⟩
    ⟨14352,3926,16240,4345,1859⟩ ⟨17064,3753,15699,10157,9460⟩
    ⟨12995,4017,16546,10011,9213⟩ ⟨18421,3671,15459,5390,2836⟩
    ⟨12995,4017,16546,10011,9213⟩ ⟨18421,3671,15459,5390,2836⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band18p03 : Block 2690 2815 26794 28017 :=
  boxBlock 2690 2815 26794 28017 4953 9306 9306 38867 19715
    ⟨24817,3321,14546,4953,2404⟩ ⟨23756,3375,14676,9306,8054⟩
    ⟨14245,3933,16263,4953,2404⟩ ⟨17171,3747,15678,9575,8489⟩
    ⟨13197,4003,16499,9306,8054⟩ ⟨18219,3684,15492,5908,3391⟩
    ⟨13197,4003,16499,9306,8054⟩ ⟨18219,3684,15492,5908,3391⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band18p04 : Block 2690 2815 28017 29282 :=
  boxBlock 2690 2815 28017 29282 5589 8597 8597 39555 19889
    ⟨24691,3327,14562,5589,3044⟩ ⟨23955,3365,14651,8597,6947⟩
    ⟨14119,3941,16292,5589,3044⟩ ⟨17297,3739,15656,8988,7550⟩
    ⟨13394,3990,16453,8597,6947⟩ ⟨18022,3695,15527,6464,4035⟩
    ⟨13394,3990,16453,8597,6947⟩ ⟨18022,3695,15527,6464,4035⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band18p05 : Block 2690 2815 29282 30628 :=
  boxBlock 2690 2815 29282 30628 6273 7865 7865 39942 19986
    ⟨24542,3335,14579,6273,3808⟩ ⟨24152,3355,14627,7865,5874⟩
    ⟨13974,3951,16323,6273,3808⟩ ⟨17442,3730,15630,8407,6662⟩
    ⟨13589,3977,16409,7865,5874⟩ ⟨17827,3707,15560,7078,4805⟩
    ⟨13589,3977,16409,7865,5874⟩ ⟨17827,3707,15560,7078,4805⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band18p06 : Block 2690 2815 30628 31416 :=
  boxBlock 2690 2815 30628 31416 7022 7440 7440 40000 20000
    ⟨24237,3350,14617,7022,4732⟩ ⟨24133,3356,14629,7440,5285⟩
    ⟨13800,3963,16361,7022,4732⟩ ⟨17616,3720,15597,7810,5796⟩
    ⟨13696,3969,16386,7440,5285⟩ ⟨17720,3714,15579,7441,5287⟩
    ⟨13696,3969,16386,7440,5285⟩ ⟨17720,3714,15579,7441,5287⟩
    (by decide +kernel)

theorem band18 : Block 2690 2815 0 31416 :=
  (joinAngle (joinAngle band18p00 (joinAngle band18p01 band18p02)) (joinAngle (joinAngle band18p03 band18p04) (joinAngle band18p05 band18p06)))

theorem band19p00 : Block 2815 2940 0 13141 :=
  unitBlock 2815 2940 0 13141 ⟨21411,3500,14992,13141,14923⟩ ⟨20010,3579,15199,21411,30804⟩ (by decide +kernel)

theorem band19p01 : Block 2815 2940 13141 25020 :=
  unitBlock 2815 2940 13141 25020 ⟨19074,3633,15349,25020,36057⟩ ⟨24684,3328,14562,5946,3433⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band19p02 : Block 2815 2940 25020 26533 :=
  boxBlock 2815 2940 25020 26533 4051 10215 10215 37674 19410
    ⟨25064,3308,14518,4051,1619⟩ ⟨23502,3388,14709,10215,9559⟩
    ⟨14692,3904,16166,4051,1619⟩ ⟨16724,3774,15762,10447,9957⟩
    ⟨13152,4006,16510,10215,9559⟩ ⟨18264,3681,15484,5333,2778⟩
    ⟨13152,4006,16510,10215,9559⟩ ⟨18264,3681,15484,5333,2778⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band19p03 : Block 2815 2940 26533 28114 :=
  boxBlock 2815 2940 26533 28114 4826 9298 9298 38930 19731
    ⟨24924,3316,14533,4826,2285⟩ ⟨23784,3374,14672,9298,8041⟩
    ⟨14553,3913,16196,4826,2285⟩ ⟨16863,3766,15735,9709,8709⟩
    ⟨13428,3987,16447,9298,8041⟩ ⟨17988,3697,15533,5997,3490⟩
    ⟨13428,3987,16447,9298,8041⟩ ⟨17988,3697,15533,5997,3490⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band19p04 : Block 2815 2940 28114 29798 :=
  boxBlock 2815 2940 28114 29798 5666 8359 8359 39746 19937
    ⟨24748,3324,14555,5666,3126⟩ ⟨24059,3360,14638,8359,6590⟩
    ⟨14379,3924,16235,5666,3126⟩ ⟨17037,3755,15703,8968,7518⟩
    ⟨13700,3969,16385,8359,6590⟩ ⟨17716,3714,15580,6742,4376⟩
    ⟨13700,3969,16385,8359,6590⟩ ⟨17716,3714,15580,6742,4376⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band19p05 : Block 2815 2940 29798 31416 :=
  boxBlock 2815 2940 29798 31416 6606 7485 7485 40000 20000
    ⟨24484,3338,14586,6606,4208⟩ ⟨24257,3349,14615,7485,5346⟩
    ⟨14162,3939,16281,6606,4208⟩ ⟨17254,3742,15662,8224,6391⟩
    ⟨13938,3953,16332,7485,5346⟩ ⟨17478,3728,15623,7486,5348⟩
    ⟨13938,3953,16332,7485,5346⟩ ⟨17478,3728,15623,7486,5348⟩
    (by decide +kernel)

theorem band19 : Block 2815 2940 0 31416 :=
  (joinAngle (joinAngle band19p00 (joinAngle band19p01 band19p02)) (joinAngle band19p03 (joinAngle band19p04 band19p05)))

theorem band20p00 : Block 2940 3115 0 12546 :=
  unitBlock 2940 3115 0 12546 ⟨21508,3495,14977,12546,13782⟩ ⟨19816,3590,15230,21508,30967⟩ (by decide +kernel)

theorem band20p01 : Block 2940 3115 12546 23125 :=
  unitBlock 2940 3115 12546 23125 ⟨19117,3630,15343,23125,33519⟩ ⟨24598,3332,14572,6571,4165⟩ (by decide +kernel)

theorem band20p02 : Block 2940 3115 23125 24244 :=
  unitBlock 2940 3115 23125 24244 ⟨18962,3640,15367,24244,35083⟩ ⟨24908,3316,14536,5282,2726⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band20p03 : Block 2940 3115 24244 25571 :=
  boxBlock 2940 3115 24244 25571 3537 10699 10699 36691 19155
    ⟨25240,3300,14496,3537,1239⟩ ⟨23356,3396,14727,10699,10396⟩
    ⟨15065,3880,16088,3537,1239⟩ ⟨16351,3798,15831,10709,10414⟩
    ⟨13210,4002,16496,10699,10396⟩ ⟨18206,3684,15495,4855,2312⟩
    ⟨13210,4002,16496,10699,10396⟩ ⟨18206,3684,15495,4855,2312⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band20p04 : Block 2940 3115 25571 26938 :=
  boxBlock 2940 3115 25571 26938 4204 9879 9879 38039 19504
    ⟨25126,3305,14511,4204,1742⟩ ⟨23623,3382,14693,9879,8992⟩
    ⟨14954,3887,16111,4204,1742⟩ ⟨16462,3791,15810,10049,9277⟩
    ⟨13472,3984,16437,9879,8992⟩ ⟨17944,3700,15540,5402,2848⟩
    ⟨13472,3984,16437,9879,8992⟩ ⟨17944,3700,15540,5402,2848⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band20p05 : Block 2940 3115 26938 28369 :=
  boxBlock 2940 3115 26938 28369 4910 9050 9050 39089 19771
    ⟨24987,3312,14527,4910,2363⟩ ⟨23885,3368,14661,9050,7647⟩
    ⟨14817,3896,16140,4910,2363⟩ ⟨16599,3782,15785,9388,8185⟩
    ⟨13731,3967,16377,9050,7647⟩ ⟨17685,3716,15585,6004,3498⟩
    ⟨13731,3967,16377,9050,7647⟩ ⟨17685,3716,15585,6004,3498⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band20p06 : Block 2940 3115 28369 29905 :=
  boxBlock 2940 3115 28369 29905 5678 8189 8189 39779 19945
    ⟨24818,3321,14546,5678,3139⟩ ⟨24147,3355,14627,8189,6340⟩
    ⟨14649,3907,16176,5678,3139⟩ ⟨16767,3772,15752,8725,7142⟩
    ⟨13990,3950,16319,8189,6340⟩ ⟨17426,3731,15633,6679,4298⟩
    ⟨13990,3950,16319,8189,6340⟩ ⟨17426,3731,15633,6679,4298⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band20p07 : Block 2940 3115 29905 31416 :=
  boxBlock 2940 3115 29905 31416 6537 7369 7369 40000 20000
    ⟨24575,3333,14575,6537,4124⟩ ⟨24351,3345,14602,7369,5189⟩
    ⟨14441,3920,16221,6537,4124⟩ ⟨16975,3759,15714,8048,6135⟩
    ⟨14222,3935,16268,7369,5189⟩ ⟨17194,3745,15675,7370,5191⟩
    ⟨14222,3935,16268,7369,5189⟩ ⟨17194,3745,15675,7370,5191⟩
    (by decide +kernel)

theorem band20 : Block 2940 3115 0 31416 :=
  (joinAngle (joinAngle (joinAngle band20p00 band20p01) (joinAngle band20p02 band20p03)) (joinAngle (joinAngle band20p04 band20p05) (joinAngle band20p06 band20p07)))

theorem band21p00 : Block 3115 3315 0 11939 :=
  unitBlock 3115 3315 0 11939 ⟨21622,3489,14961,11939,12640⟩ ⟨19588,3603,15266,21622,31157⟩ (by decide +kernel)

theorem band21p01 : Block 3115 3315 11939 21527 :=
  unitBlock 3115 3315 11939 21527 ⟨19171,3627,15334,21527,30999⟩ ⟨24490,3337,14587,7232,5007⟩ (by decide +kernel)

theorem band21p02 : Block 3115 3315 21527 23504 :=
  unitBlock 3115 3315 21527 23504 ⟨18840,3647,15387,23504,34069⟩ ⟨25152,3304,14507,4664,2137⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band21p03 : Block 3115 3315 23504 24948 :=
  boxBlock 3115 3315 23504 24948 3101 11077 10929 35971 18967
    ⟨25440,3290,14473,3101,954⟩ ⟨23214,3403,14746,11077,11066⟩
    ⟨15540,3849,15992,3101,954⟩ ⟨15876,3828,15924,11013,10952⟩
    ⟨13415,3988,16450,10929,10802⟩ ⟨18001,3697,15530,4811,2271⟩
    ⟨13365,3992,16460,11077,11066⟩ ⟨18051,3694,15521,4610,2088⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band21p04 : Block 3115 3315 24948 26465 :=
  boxBlock 3115 3315 24948 26465 3815 10146 10146 37610 19394
    ⟨25321,3296,14487,3815,1438⟩ ⟨23550,3386,14702,10146,9441⟩
    ⟨15423,3857,16015,3815,1438⟩ ⟨15993,3820,15902,10283,9675⟩
    ⟨13683,3970,16389,10146,9441⟩ ⟨17733,3713,15577,5196,2640⟩
    ⟨13683,3970,16389,10146,9441⟩ ⟨17733,3713,15577,5196,2640⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band21p05 : Block 3115 3315 26465 28083 :=
  boxBlock 3115 3315 26465 28083 4599 9195 9195 38910 19726
    ⟨25166,3303,14506,4599,2079⟩ ⟨23872,3369,14662,9195,7876⟩
    ⟨15271,3866,16047,4599,2079⟩ ⟨16145,3811,15871,9550,8448⟩
    ⟨14001,3949,16317,9195,7876⟩ ⟨17415,3732,15634,5863,3341⟩
    ⟨14001,3949,16317,9195,7876⟩ ⟨17415,3732,15634,5863,3341⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band21p06 : Block 3115 3315 28083 29834 :=
  boxBlock 3115 3315 28083 29834 5472 8200 8200 39758 19940
    ⟨24966,3313,14530,5472,2921⟩ ⟨24194,3352,14623,8200,6356⟩
    ⟨15076,3879,16086,5472,2921⟩ ⟨16340,3798,15835,8805,7265⟩
    ⟨14317,3928,16248,8200,6356⟩ ⟨17099,3751,15692,6619,4224⟩
    ⟨14317,3928,16248,8200,6356⟩ ⟨17099,3751,15692,6619,4224⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band21p07 : Block 3115 3315 29834 31416 :=
  boxBlock 3115 3315 29834 31416 6464 7337 7337 40000 20000
    ⟨24641,3330,14567,6464,4035⟩ ⟨24390,3342,14599,7337,5146⟩
    ⟨14823,3895,16140,6464,4035⟩ ⟨16593,3783,15785,8046,6133⟩
    ⟨14577,3911,16192,7337,5146⟩ ⟨16839,3767,15740,7338,5148⟩
    ⟨14577,3911,16192,7337,5146⟩ ⟨16839,3767,15740,7338,5148⟩
    (by decide +kernel)

theorem band21 : Block 3115 3315 0 31416 :=
  (joinAngle (joinAngle (joinAngle band21p00 band21p01) (joinAngle band21p02 band21p03)) (joinAngle (joinAngle band21p04 band21p05) (joinAngle band21p06 band21p07)))

theorem band22p00 : Block 3315 3540 0 11348 :=
  unitBlock 3315 3540 0 11348 ⟨21750,3482,14943,11348,11554⟩ ⟨19332,3618,15307,21750,31369⟩ (by decide +kernel)

theorem band22p01 : Block 3315 3540 11348 20112 :=
  unitBlock 3315 3540 11348 20112 ⟨19240,3623,15322,20112,28531⟩ ⟨24352,3345,14602,7892,5912⟩ (by decide +kernel)

theorem band22p02 : Block 3315 3540 20112 22784 :=
  unitBlock 3315 3540 20112 22784 ⟨18711,3654,15410,22784,33008⟩ ⟨25410,3291,14477,4073,1637⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band22p03 : Block 3315 3540 22784 24343 :=
  boxBlock 3315 3540 22784 24343 2679 11448 10207 35212 18765
    ⟨25657,3279,14448,2679,714⟩ ⟨23048,3412,14767,11448,11736⟩
    ⟨16069,3816,15886,2679,714⟩ ⟨15347,3861,16032,11311,11487⟩
    ⟨13993,3950,16318,10207,9545⟩ ⟨17423,3732,15632,5953,3441⟩
    ⟨13538,3980,16421,11448,11736⟩ ⟨17878,3704,15551,4376,1885⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band22p04 : Block 3315 3540 24343 26027 :=
  boxBlock 3315 3540 24343 26027 3435 10394 10394 37177 19282
    ⟨25535,3285,14462,3435,1169⟩ ⟨23468,3390,14713,10394,9866⟩
    ⟨15949,3823,15910,3435,1169⟩ ⟨15467,3854,16006,10508,10063⟩
    ⟨13923,3954,16335,10394,9866⟩ ⟨17493,3727,15620,5006,2455⟩
    ⟨13923,3954,16335,10394,9866⟩ ⟨17493,3727,15620,5006,2455⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band22p05 : Block 3315 3540 26027 27856 :=
  boxBlock 3315 3540 26027 27856 4302 9304 9304 38757 19687
    ⟨25362,3294,14482,4302,1823⟩ ⟨23864,3369,14664,9304,8050⟩
    ⟨15780,3834,15943,4302,1823⟩ ⟨15636,3843,15972,9691,8680⟩
    ⟨14314,3929,16248,9304,8050⟩ ⟨17102,3751,15691,5745,3211⟩
    ⟨14314,3929,16248,9304,8050⟩ ⟨17102,3751,15691,5745,3211⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band22p06 : Block 3315 3540 27856 29885 :=
  boxBlock 3315 3540 27856 29885 5293 8146 8146 39773 19944
    ⟨25125,3305,14511,5293,2737⟩ ⟨24268,3349,14612,8146,6277⟩
    ⟨15548,3848,15991,5293,2737⟩ ⟨15868,3828,15926,8853,7339⟩
    ⟨14709,3903,16163,8146,6277⟩ ⟨16707,3776,15764,6616,4220⟩
    ⟨14709,3903,16163,8146,6277⟩ ⟨16707,3776,15764,6616,4220⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band22p07 : Block 3315 3540 29885 31416 :=
  boxBlock 3315 3540 29885 31416 6459 7304 7304 40000 20000
    ⟨24664,3329,14564,6459,4029⟩ ⟨24405,3342,14595,7304,5102⟩
    ⟨15234,3869,16053,6459,4029⟩ ⟨16182,3808,15865,7990,6052⟩
    ⟨14978,3885,16107,7304,5102⟩ ⟨16438,3792,15816,7305,5104⟩
    ⟨14978,3885,16107,7304,5102⟩ ⟨16438,3792,15816,7305,5104⟩
    (by decide +kernel)

theorem band22 : Block 3315 3540 0 31416 :=
  (joinAngle (joinAngle (joinAngle band22p00 band22p01) (joinAngle band22p02 band22p03)) (joinAngle (joinAngle band22p04 band22p05) (joinAngle band22p06 band22p07)))

theorem band23p00 : Block 3540 3840 0 10664 :=
  unitBlock 3540 3840 0 10664 ⟨21925,3472,14919,10664,10335⟩ ⟨18982,3638,15365,21925,31655⟩ (by decide +kernel)

theorem band23p01 : Block 3540 3840 10664 18562 :=
  unitBlock 3540 3840 10664 18562 ⟨19355,3617,15303,18562,25635⟩ ⟨24122,3356,14631,8691,7090⟩ (by decide +kernel)

theorem band23p02 : Block 3540 3840 18562 21931 :=
  unitBlock 3540 3840 18562 21931 ⟨18561,3663,15434,21931,31665⟩ ⟨25710,3277,14442,3370,1125⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band23p03 : Block 3540 3840 21931 23221 :=
  boxBlock 3540 3840 21931 23221 2118 12069 9024 33660 18347
    ⟨25911,3267,14419,2118,447⟩ ⟨22734,3429,14808,12069,12882⟩
    ⟨16668,3778,15771,2118,447⟩ ⟨14748,3900,16155,11603,12019⟩
    ⟨14801,3897,16143,9024,7606⟩ ⟨16615,3781,15782,7367,5187⟩
    ⟨13624,3974,16402,12069,12882⟩ ⟨17792,3709,15567,3875,1483⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band23p04 : Block 3540 3840 23221 24604 :=
  boxBlock 3540 3840 23221 24604 2718 11165 10263 35546 18854
    ⟨25824,3271,14429,2718,735⟩ ⟨23125,3408,14757,11165,11224⟩
    ⟨16584,3783,15788,2718,735⟩ ⟨14832,3895,16137,10913,10774⟩
    ⟨14330,3927,16246,10263,9641⟩ ⟨17086,3752,15694,5477,2926⟩
    ⟨13981,3951,16321,11165,11224⟩ ⟨17435,3731,15630,4354,1866⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band23p05 : Block 3540 3840 24604 26142 :=
  boxBlock 3540 3840 24604 26142 3387 10197 10197 37294 19312
    ⟨25707,3277,14442,3387,1137⟩ ⟨23541,3386,14704,10197,9528⟩
    ⟨16468,3790,15811,3387,1137⟩ ⟨14948,3887,16113,10199,9532⟩
    ⟨14357,3926,16238,10197,9528⟩ ⟨17059,3754,15698,4924,2376⟩
    ⟨14357,3926,16238,10197,9528⟩ ⟨17059,3754,15698,4924,2376⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band23p06 : Block 3540 3840 26142 27835 :=
  boxBlock 3540 3840 26142 27835 4182 9172 9172 38742 19683
    ⟨25537,3285,14462,4182,1724⟩ ⟨23941,3365,14654,9172,7840⟩
    ⟨16304,3801,15840,4182,1724⟩ ⟨15112,3876,16080,9456,8295⟩
    ⟨14744,3900,16157,9172,7840⟩ ⟨16672,3778,15770,5592,3047⟩
    ⟨14744,3900,16157,9172,7840⟩ ⟨16672,3778,15770,5592,3047⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band23p07 : Block 3540 3840 27835 29725 :=
  boxBlock 3540 3840 27835 29725 5101 8079 8079 39723 19931
    ⟨25304,3296,14490,5101,2547⟩ ⟨24348,3345,14603,8079,6180⟩
    ⟨16077,3815,15885,5101,2547⟩ ⟨15339,3862,16032,8682,7077⟩
    ⟨15143,3875,16072,8079,6180⟩ ⟨16273,3803,15847,6389,3945⟩
    ⟨15143,3875,16072,8079,6180⟩ ⟨16273,3803,15847,6389,3945⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band23p08 : Block 3540 3840 29725 31416 :=
  boxBlock 3540 3840 29725 31416 6191 7141 7141 40000 20000
    ⟨24905,3316,14537,6191,3712⟩ ⟨24595,3332,14573,7141,4887⟩
    ⟨15766,3835,15946,6191,3712⟩ ⟨15650,3842,15969,7882,5898⟩
    ⟨15464,3854,16006,7141,4887⟩ ⟨15952,3823,15909,7142,4888⟩
    ⟨15464,3854,16006,7141,4887⟩ ⟨15952,3823,15909,7142,4888⟩
    (by decide +kernel)

theorem band23 : Block 3540 3840 0 31416 :=
  (joinAngle (joinAngle (joinAngle band23p00 band23p01) (joinAngle band23p02 band23p03)) (joinAngle (joinAngle band23p04 band23p05) (joinAngle band23p06 (joinAngle band23p07 band23p08))))

theorem band24p00 : Block 3840 4190 0 9992 :=
  unitBlock 3840 4190 0 9992 ⟨22131,3461,14890,9992,9181⟩ ⟨18570,3662,15434,22131,31988⟩ (by decide +kernel)

theorem band24p01 : Block 3840 4190 9992 17137 :=
  unitBlock 3840 4190 9992 17137 ⟨19500,3608,15280,17137,22851⟩ ⟨23832,3371,14667,9508,8380⟩ (by decide +kernel)

theorem band24p02 : Block 3840 4190 17137 21135 :=
  unitBlock 3840 4190 17137 21135 ⟨18392,3673,15463,21135,30335⟩ ⟨26048,3260,14404,2743,748⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band24p03 : Block 3840 4190 21135 22408 :=
  boxBlock 3840 4190 21135 22408 1638 12575 7733 32427 18008
    ⟨26210,3252,14386,1638,268⟩ ⟨22409,3446,14852,12575,13837⟩
    ⟨17423,3732,15632,1638,268⟩ ⟨13993,3950,16318,11919,12603⟩
    ⟨15808,3832,15938,7733,5688⟩ ⟨15608,3845,15977,8643,7017⟩
    ⟨13817,3961,16359,12575,13837⟩ ⟨17599,3721,15600,3568,1260⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band24p04 : Block 3840 4190 22408 23788 :=
  boxBlock 3840 4190 22408 23788 2211 11638 9165 34467 18566
    ⟨26135,3256,14394,2211,487⟩ ⟨22848,3423,14793,11638,12084⟩
    ⟨17352,3736,15645,2211,487⟩ ⟨14064,3945,16303,11219,11321⟩
    ⟨15247,3868,16050,9165,7829⟩ ⟨16169,3809,15867,6797,4445⟩
    ⟨14216,3935,16269,11638,12084⟩ ⟨17200,3745,15673,4011,1588⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band24p05 : Block 3840 4190 23788 25339 :=
  boxBlock 3840 4190 23788 25339 2856 10627 10451 36430 19087
    ⟨26027,3261,14406,2856,811⟩ ⟨23322,3398,14731,10627,10270⟩
    ⟨17245,3742,15666,2856,811⟩ ⟨14171,3938,16279,10484,10021⟩
    ⟨14716,3902,16162,10451,9964⟩ ⟨16700,3776,15765,4772,2235⟩
    ⟨14642,3907,16178,10627,10270⟩ ⟨16774,3771,15753,4551,2036⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band24p06 : Block 3840 4190 25339 27142 :=
  boxBlock 3840 4190 25339 27142 3628 9508 9508 38212 19548
    ⟨25865,3269,14424,3628,1302⟩ ⟨23831,3371,14667,9508,8380⟩
    ⟨17089,3752,15693,3628,1302⟩ ⟨14327,3928,16245,9705,8703⟩
    ⟨15107,3877,16079,9508,8380⟩ ⟨16309,3800,15841,5235,2679⟩
    ⟨15107,3877,16079,9508,8380⟩ ⟨16309,3800,15841,5235,2679⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band24p07 : Block 3840 4190 27142 29208 :=
  boxBlock 3840 4190 27142 29208 4596 8285 8285 39524 19881
    ⟨25617,3281,14453,4596,2076⟩ ⟨24334,3345,14605,8285,6481⟩
    ⟨16848,3767,15737,4596,2076⟩ ⟨14568,3912,16193,8870,7366⟩
    ⟨15596,3846,15980,8285,6481⟩ ⟨15820,3831,15936,6078,3582⟩
    ⟨15596,3846,15980,8285,6481⟩ ⟨15820,3831,15936,6078,3582⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band24p08 : Block 3840 4190 29208 31416 :=
  boxBlock 3840 4190 29208 31416 5787 7044 7044 40000 20000
    ⟨25221,3301,14498,5787,3257⟩ ⟨24780,3323,14550,7044,4761⟩
    ⟨16493,3789,15804,5787,3257⟩ ⟨14923,3889,16118,7995,6059⟩
    ⟨16063,3816,15887,7044,4761⟩ ⟨15353,3861,16029,7045,4762⟩
    ⟨16063,3816,15887,7044,4761⟩ ⟨15353,3861,16029,7045,4762⟩
    (by decide +kernel)

theorem band24 : Block 3840 4190 0 31416 :=
  (joinAngle (joinAngle (joinAngle band24p00 band24p01) (joinAngle band24p02 band24p03)) (joinAngle (joinAngle band24p04 band24p05) (joinAngle band24p06 (joinAngle band24p07 band24p08))))

theorem band25p00 : Block 4190 4465 0 9534 :=
  unitBlock 4190 4465 0 9534 ⟨22295,3452,14868,9534,8422⟩ ⟨18242,3682,15489,22295,32249⟩ (by decide +kernel)

theorem band25p01 : Block 4190 4465 9534 16133 :=
  unitBlock 4190 4465 9534 16133 ⟨19648,3599,15258,16133,20852⟩ ⟨23536,3386,14705,10114,9387⟩ (by decide +kernel)

theorem band25p02 : Block 4190 4465 16133 20717 :=
  unitBlock 4190 4465 16133 20717 ⟨18238,3682,15490,20717,29610⟩ ⟨26356,3245,14370,2479,612⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band25p03 : Block 4190 4465 20717 22761 :=
  boxBlock 4190 4465 20717 22761 1485 12471 7105 32973 18159
    ⟨26508,3238,14353,1485,221⟩ ⟨22368,3448,14858,12471,13639⟩
    ⟨18250,3682,15487,1485,221⟩ ⟨13166,4005,16507,12184,13098⟩
    ⟨16679,3777,15770,7105,4840⟩ ⟨14737,3901,16157,9214,7906⟩
    ⟨14305,3929,16250,12471,13639⟩ ⟨17111,3751,15689,3817,1440⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band25p04 : Block 4190 4465 22761 25123 :=
  boxBlock 4190 4465 22761 25123 2414 10903 9438 36179 19021
    ⟨26369,3244,14369,2414,580⟩ ⟨23146,3407,14754,10903,10756⟩
    ⟨18115,3690,15510,2414,580⟩ ⟨13301,3996,16475,11069,11052⟩
    ⟨15685,3840,15962,9438,8266⟩ ⟨15731,3837,15953,6241,3771⟩
    ⟨15022,3882,16098,10903,10756⟩ ⟨16394,3795,15824,4611,2089⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band25p05 : Block 4190 4465 25123 28036 :=
  boxBlock 4190 4465 25123 28036 3594 9112 9112 38879 19718
    ⟨26106,3257,14398,3594,1278⟩ ⟨24020,3361,14644,9112,7745⟩
    ⟨17858,3705,15555,3594,1278⟩ ⟨13558,3979,16416,9887,9005⟩
    ⟨15829,3831,15933,9112,7745⟩ ⟨15587,3846,15982,5733,3198⟩
    ⟨15829,3831,15933,9112,7745⟩ ⟨15587,3846,15982,5733,3198⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band25p06 : Block 4190 4465 28036 31416 :=
  boxBlock 4190 4465 28036 31416 5267 7199 7199 40000 20000
    ⟨25554,3284,14460,5267,2711⟩ ⟨24812,3321,14547,7199,4963⟩
    ⟨17361,3735,15644,5267,2711⟩ ⟨14055,3946,16305,8647,7023⟩
    ⟨16642,3780,15776,7199,4963⟩ ⟨14774,3898,16151,7200,4964⟩
    ⟨16642,3780,15776,7199,4963⟩ ⟨14774,3898,16151,7200,4964⟩
    (by decide +kernel)

theorem band25 : Block 4190 4465 0 31416 :=
  (joinAngle (joinAngle band25p00 (joinAngle band25p01 band25p02)) (joinAngle (joinAngle band25p03 band25p04) (joinAngle band25p05 band25p06)))

theorem band26p00 : Block 4465 4815 0 9023 :=
  unitBlock 4465 4815 0 9023 ⟨22506,3441,14839,9023,7604⟩ ⟨17820,3707,15563,22506,32580⟩ (by decide +kernel)

theorem band26p01 : Block 4465 4815 9023 15008 :=
  unitBlock 4465 4815 9023 15008 ⟨19862,3587,15224,15008,18603⟩ ⟨23108,3409,14759,10839,10643⟩ (by decide +kernel)

theorem band26p02 : Block 4465 4815 15008 19672 :=
  unitBlock 4465 4815 15008 19672 ⟨18223,3683,15492,19672,27727⟩ ⟨26386,3243,14368,3215,1025⟩ (by decide +kernel)

theorem band26p03 : Block 4465 4815 19672 20108 :=
  unitBlock 4465 4815 19672 20108 ⟨18093,3691,15514,20108,28524⟩ ⟨26646,3231,14338,2015,405⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band26p04 : Block 4465 4815 20108 21136 :=
  boxBlock 4465 4815 20108 21136 1372 12485 6705 30337 17418
    ⟨26740,3227,14328,1372,188⟩ ⟨22235,3455,14877,12485,13666⟩
    ⟨18892,3644,15379,1372,188⟩ ⟨12524,4049,16659,12680,14037⟩
    ⟨17336,3737,15648,6705,4330⟩ ⟨14080,3944,16299,9936,9087⟩
    ⟨14632,3908,16179,12485,13666⟩ ⟨16784,3771,15749,4603,2082⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band26p05 : Block 4465 4815 21136 22975 :=
  boxBlock 4465 4815 21136 22975 1526 12197 7155 33296 18248
    ⟨26721,3227,14331,1526,233⟩ ⟨22388,3447,14855,12197,13122⟩
    ⟨18873,3645,15382,1526,233⟩ ⟨12543,4047,16656,11806,12393⟩
    ⟨17144,3749,15683,7155,4905⟩ ⟨14272,3931,16258,8754,7187⟩
    ⟨14771,3899,16150,12197,13122⟩ ⟨16645,3779,15777,3757,1395⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band26p06 : Block 4465 4815 22975 25158 :=
  boxBlock 4465 4815 22975 25158 2348 10736 9240 36220 19032
    ⟨26585,3234,14345,2348,549⟩ ⟨23163,3406,14752,10736,10461⟩
    ⟨18740,3653,15404,2348,549⟩ ⟨12676,4038,16623,10789,10555⟩
    ⟨16194,3808,15862,9240,7948⟩ ⟨15222,3869,16057,6093,3600⟩
    ⟨15477,3853,16004,10736,10461⟩ ⟨15939,3824,15912,4479,1973⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band26p07 : Block 4465 4815 25158 27956 :=
  boxBlock 4465 4815 25158 27956 3424 8996 8996 38826 19705
    ⟨26330,3246,14373,3424,1161⟩ ⟨24082,3358,14636,8996,7562⟩
    ⟨18493,3667,15446,3424,1161⟩ ⟨12923,4021,16565,9682,8665⟩
    ⟨16308,3800,15841,8996,7562⟩ ⟨15108,3877,16079,5537,2989⟩
    ⟨16308,3800,15841,8996,7562⟩ ⟨15108,3877,16079,5537,2989⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band26p08 : Block 4465 4815 27956 31416 :=
  boxBlock 4465 4815 27956 31416 5029 7020 7020 40000 20000
    ⟨25797,3272,14433,5029,2477⟩ ⟨24986,3312,14527,7020,4729⟩
    ⟨17990,3697,15532,5029,2477⟩ ⟨13426,3988,16446,8489,6784⟩
    ⟨17202,3745,15672,7020,4729⟩ ⟨14214,3935,16270,7021,4731⟩
    ⟨17202,3745,15672,7020,4729⟩ ⟨14214,3935,16270,7021,4731⟩
    (by decide +kernel)

theorem band26 : Block 4465 4815 0 31416 :=
  (joinAngle (joinAngle (joinAngle band26p00 band26p01) (joinAngle band26p02 band26p03)) (joinAngle (joinAngle band26p04 band26p05) (joinAngle band26p06 (joinAngle band26p07 band26p08))))

theorem band27p00 : Block 4815 5190 0 8548 :=
  unitBlock 4815 5190 0 8548 ⟨22733,3429,14808,8548,6873⟩ ⟨17366,3735,15643,22733,32931⟩ (by decide +kernel)

theorem band27p01 : Block 4815 5190 8548 13962 :=
  unitBlock 4815 5190 8548 13962 ⟨20114,3573,15183,13962,16527⟩ ⟨22604,3436,14826,11566,11952⟩ (by decide +kernel)

theorem band27p02 : Block 4815 5190 13962 18525 :=
  unitBlock 4815 5190 13962 18525 ⟨18295,3679,15479,18525,25563⟩ ⟨26242,3250,14384,4333,1849⟩ (by decide +kernel)

theorem band27p03 : Block 4815 5190 18525 19599 :=
  unitBlock 4815 5190 18525 19599 ⟨17931,3701,15542,19599,27592⟩ ⟨26970,3215,14305,1668,278⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band27p04 : Block 4815 5190 19599 20109 :=
  boxBlock 4815 5190 19599 20109 1346 12243 6449 28526 16890
    ⟨27019,3213,14299,1346,181⟩ ⟨22224,3456,14877,12243,13209⟩
    ⟨19687,3597,15251,1346,181⟩ ⟨11729,4104,16856,13163,14966⟩
    ⟨18066,3692,15520,6449,4017⟩ ⟨13350,3993,16464,10471,9999⟩
    ⟨15161,3873,16070,12243,13209⟩ ⟨16255,3804,15850,5368,2814⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band27p05 : Block 4815 5190 20109 21038 :=
  boxBlock 4815 5190 20109 21038 1358 12221 6507 30168 17369
    ⟨27017,3213,14299,1358,185⟩ ⟨22236,3455,14877,12221,13167⟩
    ⟨19684,3597,15252,1358,185⟩ ⟨11732,4103,16857,12665,14008⟩
    ⟨18040,3694,15524,6507,4087⟩ ⟨13376,3991,16457,9949,9109⟩
    ⟨15174,3873,16066,12221,13167⟩ ⟨16242,3805,15853,4800,2261⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band27p06 : Block 4815 5190 21038 22927 :=
  boxBlock 4815 5190 21038 22927 1404 12132 6656 33224 18228
    ⟨27011,3214,14299,1404,197⟩ ⟨22285,3453,14869,12132,13000⟩
    ⟨19679,3598,15251,1404,197⟩ ⟨11737,4103,16855,11782,12349⟩
    ⟨17972,3698,15536,6656,4270⟩ ⟨13444,3986,16443,8974,7528⟩
    ⟨15220,3870,16056,12132,13000⟩ ⟨16196,3807,15863,3722,1370⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band27p07 : Block 4815 5190 22927 25279 :=
  boxBlock 4815 5190 22927 25279 2220 10579 8818 36361 19069
    ⟨26867,3220,14316,2220,491⟩ ⟨23166,3406,14751,10579,10187⟩
    ⟨19540,3606,15273,2220,491⟩ ⟨11876,4093,16821,10709,10414⟩
    ⟨16924,3762,15724,8818,7285⟩ ⟨14492,3917,16209,6269,3804⟩
    ⟨16020,3819,15896,10579,10187⟩ ⟨15396,3858,16021,4443,1942⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band27p08 : Block 4815 5190 25279 28454 :=
  boxBlock 4815 5190 25279 28454 3378 8611 8611 39139 19784
    ⟨26565,3235,14347,3378,1131⟩ ⟨24278,3348,14612,8611,6968⟩
    ⟨19247,3623,15320,3378,1131⟩ ⟨12169,4073,16747,9515,8391⟩
    ⟨17028,3756,15704,8611,6968⟩ ⟨14388,3924,16232,5650,3109⟩
    ⟨17028,3756,15704,8611,6968⟩ ⟨14388,3924,16232,5650,3109⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band27p09 : Block 4815 5190 28454 31416 :=
  boxBlock 4815 5190 28454 31416 5241 6927 6927 40000 20000
    ⟨25712,3276,14443,5241,2685⟩ ⟨24952,3314,14530,6927,4610⟩
    ⟨18586,3662,15430,5241,2685⟩ ⟨12830,4028,16585,8203,6360⟩
    ⟨17847,3706,15556,6927,4610⟩ ⟨13569,3978,16413,6928,4611⟩
    ⟨17847,3706,15556,6927,4610⟩ ⟨13569,3978,16413,6928,4611⟩
    (by decide +kernel)

theorem band27 : Block 4815 5190 0 31416 :=
  (joinAngle (joinAngle (joinAngle band27p00 band27p01) (joinAngle band27p02 (joinAngle band27p03 band27p04))) (joinAngle (joinAngle band27p05 band27p06) (joinAngle band27p07 (joinAngle band27p08 band27p09))))

theorem band28p00 : Block 5190 5540 0 8139 :=
  unitBlock 5190 5540 0 8139 ⟨22945,3417,14782,8139,6267⟩ ⟨16942,3761,15720,22945,33251⟩ (by decide +kernel)

theorem band28p01 : Block 5190 5540 8139 13085 :=
  unitBlock 5190 5540 8139 13085 ⟨20373,3558,15145,13085,14815⟩ ⟨22086,3464,14896,12234,13192⟩ (by decide +kernel)

theorem band28p02 : Block 5190 5540 13085 17495 :=
  unitBlock 5190 5540 13085 17495 ⟨18423,3671,15458,17495,23558⟩ ⟨25986,3263,14411,5338,2783⟩ (by decide +kernel)

theorem band28p03 : Block 5190 5540 17495 19232 :=
  unitBlock 5190 5540 17495 19232 ⟨17771,3710,15571,19232,26907⟩ ⟨27290,3200,14271,1461,214⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band28p04 : Block 5190 5540 19232 19644 :=
  boxBlock 5190 5540 19232 19644 1355 11867 6241 27675 16636
    ⟨27306,3200,14268,1355,184⟩ ⟨22304,3452,14866,11867,12506⟩
    ⟨20524,3550,15121,1355,184⟩ ⟨10892,4162,17077,13539,15697⟩
    ⟨18814,3648,15392,6241,3771⟩ ⟨12602,4043,16641,10829,10625⟩
    ⟨15790,3833,15942,11867,12506⟩ ⟨15626,3844,15974,5943,3430⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band28p05 : Block 5190 5540 19644 20367 :=
  boxBlock 5190 5540 19644 20367 1355 11864 6267 28990 17027
    ⟨27307,3199,14269,1355,184⟩ ⟨22306,3452,14866,11864,12501⟩
    ⟨20524,3550,15121,1355,184⟩ ⟨10892,4162,17077,13127,14896⟩
    ⟨18802,3649,15393,6267,3801⟩ ⟨12614,4043,16637,10417,9906⟩
    ⟨15792,3833,15941,11864,12501⟩ ⟨15624,3844,15974,5505,2955⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band28p06 : Block 5190 5540 20367 21747 :=
  boxBlock 5190 5540 20367 21747 1367 11837 6333 31364 17710
    ⟨27306,3200,14268,1367,187⟩ ⟨22322,3451,14864,11837,12451⟩
    ⟨20522,3550,15121,1367,187⟩ ⟨10894,4162,17076,12416,13535⟩
    ⟨18769,3651,15399,6333,3879⟩ ⟨12647,4040,16630,9682,8665⟩
    ⟨15807,3832,15938,11837,12451⟩ ⟨15609,3845,15977,4716,2184⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band28p07 : Block 5190 5540 21747 24209 :=
  boxBlock 5190 5540 21747 24209 1645 11264 7145 35037 18719
    ⟨27259,3202,14272,1645,270⟩ ⟨22664,3432,14819,11264,11402⟩
    ⟨20475,3552,15130,1645,270⟩ ⟨10941,4159,17062,11314,11493⟩
    ⟨18359,3675,15469,7145,4892⟩ ⟨13057,4012,16533,8024,6101⟩
    ⟨16122,3812,15876,11264,11402⟩ ⟨15294,3865,16041,4058,1625⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band28p08 : Block 5190 5540 24209 27571 :=
  boxBlock 5190 5540 24209 27571 2778 9109 9109 38551 19635
    ⟨26985,3215,14301,2778,767⟩ ⟨23960,3364,14652,9109,7740⟩
    ⟨20209,3568,15169,2778,767⟩ ⟨11207,4140,16993,9985,9169⟩
    ⟨17309,3738,15654,9109,7740⟩ ⟨14107,3942,16294,5265,2709⟩
    ⟨17309,3738,15654,9109,7740⟩ ⟨14107,3942,16294,5265,2709⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band28p09 : Block 5190 5540 27571 31416 :=
  boxBlock 5190 5540 27571 31416 4705 6899 6899 40000 20000
    ⟨26146,3255,14394,4705,2174⟩ ⟨25082,3308,14515,6899,4574⟩
    ⟨19517,3607,15278,4705,2174⟩ ⟨11899,4092,16813,8550,6876⟩
    ⟨18485,3668,15447,6899,4574⟩ ⟨12931,4021,16561,6900,4576⟩
    ⟨18485,3668,15447,6899,4574⟩ ⟨12931,4021,16561,6900,4576⟩
    (by decide +kernel)

theorem band28 : Block 5190 5540 0 31416 :=
  (joinAngle (joinAngle (joinAngle band28p00 band28p01) (joinAngle band28p02 (joinAngle band28p03 band28p04))) (joinAngle (joinAngle band28p05 band28p06) (joinAngle band28p07 (joinAngle band28p08 band28p09))))

theorem band29p00 : Block 5540 5815 0 7860 :=
  unitBlock 5540 5815 0 7860 ⟨23112,3409,14758,7860,5867⟩ ⟨16608,3782,15782,23112,33500⟩ (by decide +kernel)

theorem band29p01 : Block 5540 5815 7860 12474 :=
  unitBlock 5540 5815 7860 12474 ⟨20581,3546,15114,12474,13645⟩ ⟨21670,3486,14955,12721,14115⟩ (by decide +kernel)

theorem band29p02 : Block 5540 5815 12474 16714 :=
  unitBlock 5540 5815 12474 16714 ⟨18564,3663,15433,16714,22011⟩ ⟨25704,3277,14443,6090,3596⟩ (by decide +kernel)

theorem band29p03 : Block 5540 5815 16714 19019 :=
  unitBlock 5540 5815 16714 19019 ⟨17633,3719,15594,19019,26506⟩ ⟨27566,3187,14242,1386,192⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band29p04 : Block 5540 5815 19019 19685 :=
  boxBlock 5540 5815 19019 19685 1375 11419 6056 27751 16659
    ⟨27568,3187,14241,1375,189⟩ ⟨22470,3443,14843,11419,11683⟩
    ⟨21292,3507,15008,1375,189⟩ ⟨10124,4217,17288,13772,16153⟩
    ⟨19499,3608,15281,6056,3557⟩ ⟨11917,4091,16809,11022,10968⟩
    ⟨16436,3792,15817,11419,11683⟩ ⟨14980,3885,16106,6341,3888⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band29p05 : Block 5540 5815 19685 20881 :=
  boxBlock 5540 5815 19685 20881 1370 11430 6089 29897 17291
    ⟨27569,3187,14241,1370,188⟩ ⟨22463,3443,14845,11430,11703⟩
    ⟨21293,3507,15008,1370,188⟩ ⟨10123,4217,17288,13101,14846⟩
    ⟨19482,3609,15283,6089,3595⟩ ⟨11934,4089,16806,10361,9809⟩
    ⟨16431,3793,15816,11430,11703⟩ ⟨14985,3885,16105,5642,3100⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band29p06 : Block 5540 5815 20881 23412 :=
  boxBlock 5540 5815 20881 23412 1386 11395 6191 33937 18422
    ⟨27566,3187,14242,1386,192⟩ ⟨22485,3442,14842,11395,11640⟩
    ⟨21290,3507,15008,1386,192⟩ ⟨10126,4217,17287,11921,12607⟩
    ⟨19428,3612,15292,6191,3712⟩ ⟨11988,4086,16791,9149,7803⟩
    ⟨16450,3791,15814,11395,11640⟩ ⟨14966,3886,16109,4344,1858⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band29p07 : Block 5540 5815 23412 27267 :=
  boxBlock 5540 5815 23412 27267 2401 9320 8888 38314 19574
    ⟨27325,3199,14266,2401,574⟩ ⟨23786,3374,14672,9320,8076⟩
    ⟨21055,3520,15043,2401,574⟩ ⟨10361,4200,17221,10405,9885⟩
    ⟨17915,3702,15545,8888,7394⟩ ⟨13501,3983,16429,5603,3059⟩
    ⟨17663,3717,15589,9320,8076⟩ ⟨13753,3966,16372,5172,2616⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band29p08 : Block 5540 5815 27267 31416 :=
  boxBlock 5540 5815 27267 31416 4597 6936 6936 40000 20000
    ⟨26265,3249,14381,4597,2077⟩ ⟨25034,3310,14520,6936,4622⟩
    ⟨20220,3567,15167,4597,2077⟩ ⟨11196,4141,16995,8746,7174⟩
    ⟨19025,3636,15357,6936,4622⟩ ⟨12391,4058,16691,6937,4623⟩
    ⟨19025,3636,15357,6936,4622⟩ ⟨12391,4058,16691,6937,4623⟩
    (by decide +kernel)

theorem band29 : Block 5540 5815 0 31416 :=
  (joinAngle (joinAngle (joinAngle band29p00 band29p01) (joinAngle band29p02 band29p03)) (joinAngle (joinAngle band29p04 band29p05) (joinAngle band29p06 (joinAngle band29p07 band29p08))))

theorem band30p00 : Block 5815 6065 0 7626 :=
  unitBlock 5815 6065 0 7626 ⟨23263,3401,14739,7626,5540⟩ ⟨16306,3801,15840,23263,33722⟩ (by decide +kernel)

theorem band30p01 : Block 5815 6065 7626 11961 :=
  unitBlock 5815 6065 7626 11961 ⟨20776,3535,15085,11961,12681⟩ ⟨21280,3507,15011,13150,14941⟩ (by decide +kernel)

theorem band30p02 : Block 5815 6065 11961 15981 :=
  unitBlock 5815 6065 11961 15981 ⟨18740,3653,15404,15981,20548⟩ ⟨25352,3294,14484,6779,4423⟩ (by decide +kernel)

theorem band30p03 : Block 5815 6065 15981 18739 :=
  unitBlock 5815 6065 15981 18739 ⟨17551,3724,15609,18739,25973⟩ ⟨27730,3180,14224,1570,246⟩ (by decide +kernel)

theorem band30p04 : Block 5815 6065 18739 18810 :=
  unitBlock 5815 6065 18739 18810 ⟨17522,3725,15616,18810,26109⟩ ⟨27788,3177,14218,1288,166⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band30p05 : Block 5815 6065 18810 19429 :=
  boxBlock 5815 6065 18810 19429 1391 11088 5918 27276 16516
    ⟨27768,3178,14220,1391,194⟩ ⟨22585,3437,14828,11088,11086⟩
    ⟨21888,3474,14924,1391,194⟩ ⟨9528,4261,17457,13997,16596⟩
    ⟨20028,3578,15197,5918,3402⟩ ⟨11388,4127,16946,11215,11314⟩
    ⟨16938,3761,15722,11088,11086⟩ ⟨14478,3918,16212,6688,4309⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band30p06 : Block 5815 6065 19429 20509 :=
  boxBlock 5815 6065 19429 20509 1380 11111 5937 29243 17101
    ⟨27771,3178,14219,1380,191⟩ ⟨22570,3437,14832,11111,11127⟩
    ⟨21890,3474,14924,1380,191⟩ ⟨9526,4261,17458,13367,15362⟩
    ⟨20017,3578,15200,5937,3423⟩ ⟨11399,4127,16941,10607,10235⟩
    ⟨16924,3762,15724,11111,11127⟩ ⟨14492,3917,16209,6050,3550⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band30p07 : Block 5815 6065 20509 22685 :=
  boxBlock 5815 6065 20509 22685 1379 11114 5997 32857 18127
    ⟨27771,3178,14219,1379,190⟩ ⟨22568,3437,14832,11114,11133⟩
    ⟨21891,3474,14923,1379,190⟩ ⟨9525,4261,17458,12286,13290⟩
    ⟨19984,3580,15205,5997,3490⟩ ⟨11432,4124,16934,9528,8413⟩
    ⟨16922,3762,15725,11114,11133⟩ ⟨14494,3917,16209,4910,2363⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band30p08 : Block 5815 6065 22685 26548 :=
  boxBlock 5815 6065 22685 26548 2020 9722 7791 37688 19414
    ⟨27618,3185,14235,2020,407⟩ ⟨23472,3390,14712,9722,8731⟩
    ⟨21741,3482,14945,2020,407⟩ ⟨9675,4250,17414,10751,10488⟩
    ⟨18943,3641,15370,7791,5770⟩ ⟨12473,4052,16672,6711,4338⟩
    ⟨17770,3710,15572,9722,8731⟩ ⟨13646,3973,16396,4855,2312⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band30p09 : Block 5815 6065 26548 31416 :=
  boxBlock 5815 6065 26548 31416 4150 6895 6895 40000 20000
    ⟨26648,3231,14338,4150,1698⟩ ⟨25139,3305,14508,6895,4569⟩
    ⟨20937,3527,15060,4150,1698⟩ ⟨10479,4192,17187,9018,7597⟩
    ⟨19472,3610,15284,6895,4569⟩ ⟨11944,4089,16802,6896,4571⟩
    ⟨19472,3610,15284,6895,4569⟩ ⟨11944,4089,16802,6896,4571⟩
    (by decide +kernel)

theorem band30 : Block 5815 6065 0 31416 :=
  (joinAngle (joinAngle (joinAngle band30p00 band30p01) (joinAngle band30p02 (joinAngle band30p03 band30p04))) (joinAngle (joinAngle band30p05 band30p06) (joinAngle band30p07 (joinAngle band30p08 band30p09))))

theorem band31p00 : Block 6065 6290 0 7433 :=
  unitBlock 6065 6290 0 7433 ⟨23399,3394,14721,7433,5276⟩ ⟨16034,3818,15893,23399,33919⟩ (by decide +kernel)

theorem band31p01 : Block 6065 6290 7433 11534 :=
  unitBlock 6065 6290 7433 11534 ⟨20954,3526,15057,11534,11893⟩ ⟨20924,3527,15063,13521,15662⟩ (by decide +kernel)

theorem band31p02 : Block 6065 6290 11534 15320 :=
  unitBlock 6065 6290 11534 15320 ⟨18932,3641,15373,15320,19226⟩ ⟨24968,3313,14529,7398,5228⟩ (by decide +kernel)

theorem band31p03 : Block 6065 6290 15320 18317 :=
  unitBlock 6065 6290 15320 18317 ⟨17558,3723,15609,18317,25163⟩ ⟨27716,3180,14226,2238,499⟩ (by decide +kernel)

theorem band31p04 : Block 6065 6290 18317 18642 :=
  unitBlock 6065 6290 18317 18642 ⟨17423,3732,15632,18642,25788⟩ ⟨27986,3168,14197,1219,149⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band31p05 : Block 6065 6290 18642 19240 :=
  boxBlock 6065 6290 18642 19240 1408 10770 5793 26922 16408
    ⟨27946,3170,14202,1408,198⟩ ⟨22708,3430,14812,10770,10521⟩
    ⟨22425,3445,14850,1408,198⟩ ⟨8991,4300,17616,14182,16961⟩
    ⟨20504,3551,15124,5793,3264⟩ ⟨10912,4161,17070,11366,11587⟩
    ⟨17409,3732,15636,10770,10521⟩ ⟨14007,3949,16315,6981,4679⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band31p06 : Block 6065 6290 19240 20257 :=
  boxBlock 6065 6290 19240 20257 1393 10803 5804 28793 16969
    ⟨27949,3169,14203,1393,194⟩ ⟨22687,3431,14815,10803,10579⟩
    ⟨22428,3445,14850,1393,194⟩ ⟨8988,4300,17618,13569,15756⟩
    ⟨20497,3551,15126,5804,3276⟩ ⟨10919,4161,17068,10783,10544⟩
    ⟨17389,3734,15638,10803,10579⟩ ⟨14027,3947,16312,6372,3925⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band31p07 : Block 6065 6290 20257 22240 :=
  boxBlock 6065 6290 20257 22240 1382 10828 5843 32162 17934
    ⟨27952,3169,14202,1382,191⟩ ⟨22670,3432,14817,10828,10624⟩
    ⟨22430,3445,14849,1382,191⟩ ⟨8986,4300,17619,12541,13772⟩
    ⟨20474,3552,15130,5843,3319⟩ ⟨10942,4159,17062,9777,8822⟩
    ⟨17373,3735,15641,10828,10624⟩ ⟨14043,3946,16309,5316,2761⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band31p08 : Block 6065 6290 22240 26193 :=
  boxBlock 6065 6290 22240 26193 1788 9903 7031 37345 19325
    ⟨27853,3174,14211,1788,319⟩ ⟨23288,3399,14737,9903,9032⟩
    ⟨22333,3450,14863,1788,319⟩ ⟨9083,4293,17589,10964,10865⟩
    ⟨19763,3593,15238,7031,4744⟩ ⟨11653,4109,16876,7388,5215⟩
    ⟨17956,3699,15538,9903,9032⟩ ⟨13460,3985,16439,4681,2152⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band31p09 : Block 6065 6290 26193 31416 :=
  boxBlock 6065 6290 26193 31416 3921 6853 6853 40000 20000
    ⟨26872,3220,14314,3921,1518⟩ ⟨25186,3302,14504,6853,4516⟩
    ⟨21510,3495,14977,3921,1518⟩ ⟨9906,4233,17349,9144,7795⟩
    ⟨19872,3587,15221,6853,4516⟩ ⟨11544,4117,16904,6854,4517⟩
    ⟨19872,3587,15221,6853,4516⟩ ⟨11544,4117,16904,6854,4517⟩
    (by decide +kernel)

theorem band31 : Block 6065 6290 0 31416 :=
  (joinAngle (joinAngle (joinAngle band31p00 band31p01) (joinAngle band31p02 (joinAngle band31p03 band31p04))) (joinAngle (joinAngle band31p05 band31p06) (joinAngle band31p07 (joinAngle band31p08 band31p09))))

theorem band32p00 : Block 6290 6490 0 7275 :=
  unitBlock 6290 6490 0 7275 ⟨23519,3387,14707,7275,5064⟩ ⟨15794,3833,15940,23519,34090⟩ (by decide +kernel)

theorem band32p01 : Block 6290 6490 7275 11180 :=
  unitBlock 6290 6490 7275 11180 ⟨21112,3517,15034,11180,11251⟩ ⟨20608,3545,15109,13837,16281⟩ (by decide +kernel)

theorem band32p02 : Block 6290 6490 11180 14735 :=
  unitBlock 6290 6490 11180 14735 ⟨19128,3630,15340,14735,18059⟩ ⟨24576,3333,14575,7948,5992⟩ (by decide +kernel)

theorem band32p03 : Block 6290 6490 14735 17860 :=
  unitBlock 6290 6490 14735 17860 ⟨17616,3720,15597,17860,24274⟩ ⟨27600,3186,14237,2881,825⟩ (by decide +kernel)

theorem band32p04 : Block 6290 6490 17860 18502 :=
  unitBlock 6290 6490 17860 18502 ⟨17336,3737,15648,18502,25519⟩ ⟨28160,3160,14180,1166,136⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band32p05 : Block 6290 6490 18502 19095 :=
  boxBlock 6290 6490 18502 19095 1422 10468 5677 26649 16325
    ⟨28104,3162,14187,1422,202⟩ ⟨22838,3423,14795,10468,9994⟩
    ⟨22903,3420,14786,1422,202⟩ ⟨8513,4335,17763,14336,17266⟩
    ⟨20931,3527,15060,5677,3138⟩ ⟨10485,4192,17186,11492,11816⟩
    ⟨17848,3706,15556,10468,9994⟩ ⟨13568,3978,16414,7237,5013⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band32p06 : Block 6290 6490 19095 20085 :=
  boxBlock 6290 6490 19095 20085 1406 10509 5686 28482 16877
    ⟨28107,3162,14186,1406,198⟩ ⟨22810,3425,14798,10509,10065⟩
    ⟨22906,3419,14787,1406,198⟩ ⟨8510,4335,17765,13727,16065⟩
    ⟨20925,3527,15062,5686,3147⟩ ⟨10491,4191,17185,10915,10778⟩
    ⟨17820,3707,15563,10509,10065⟩ ⟨13596,3976,16408,6635,4244⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band32p07 : Block 6290 6490 20085 21971 :=
  boxBlock 6290 6490 20085 21971 1388 10553 5713 31730 17813
    ⟨28111,3162,14185,1388,193⟩ ⟨22780,3426,14803,10553,10141⟩
    ⟨22910,3419,14786,1388,193⟩ ⟨8506,4336,17765,12719,14112⟩
    ⟨20908,3528,15065,5713,3177⟩ ⟨10508,4190,17179,9943,9099⟩
    ⟨17792,3709,15567,10553,10141⟩ ⟨13624,3974,16402,5618,3075⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band32p08 : Block 6290 6490 21971 26060 :=
  boxBlock 6290 6490 21971 26060 1644 9946 6502 37210 19290
    ⟨28046,3165,14192,1644,270⟩ ⟨23196,3404,14748,9946,9104⟩
    ⟨22847,3423,14793,1644,270⟩ ⟨8569,4331,17746,11089,11088⟩
    ⟨20421,3555,15138,6502,4081⟩ ⟨10995,4155,17049,7801,5784⟩
    ⟨18186,3685,15499,9946,9104⟩ ⟨13230,4001,16491,4591,2071⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band32p09 : Block 6290 6490 26060 31416 :=
  boxBlock 6290 6490 26060 31416 3828 6812 6812 40000 20000
    ⟨26993,3214,14302,3828,1448⟩ ⟨25199,3302,14501,6812,4464⟩
    ⟨21970,3470,14912,3828,1448⟩ ⟨9446,4267,17481,9184,7859⟩
    ⟨20224,3567,15167,6812,4464⟩ ⟨11192,4141,16997,6813,4465⟩
    ⟨20224,3567,15167,6812,4464⟩ ⟨11192,4141,16997,6813,4465⟩
    (by decide +kernel)

theorem band32 : Block 6290 6490 0 31416 :=
  (joinAngle (joinAngle (joinAngle band32p00 band32p01) (joinAngle band32p02 (joinAngle band32p03 band32p04))) (joinAngle (joinAngle band32p05 band32p06) (joinAngle band32p07 (joinAngle band32p08 band32p09))))

theorem band33p00 : Block 6490 6715 0 7099 :=
  unitBlock 6490 6715 0 7099 ⟨23654,3380,14690,7099,4832⟩ ⟨15524,3850,15995,23654,34281⟩ (by decide +kernel)

theorem band33p01 : Block 6490 6715 7099 10797 :=
  unitBlock 6490 6715 7099 10797 ⟨21297,3506,15009,10797,10569⟩ ⟨20238,3566,15164,14198,16993⟩ (by decide +kernel)

theorem band33p02 : Block 6490 6715 10797 14093 :=
  unitBlock 6490 6715 10797 14093 ⟨19369,3616,15301,14093,16785⟩ ⟨24094,3358,14634,8572,6909⟩ (by decide +kernel)

theorem band33p03 : Block 6490 6715 14093 17218 :=
  unitBlock 6490 6715 14093 17218 ⟨17762,3711,15572,17218,23011⟩ ⟨27308,3199,14269,3669,1332⟩ (by decide +kernel)

theorem band33p04 : Block 6490 6715 17218 18324 :=
  unitBlock 6490 6715 17218 18324 ⟨17254,3742,15662,18324,25176⟩ ⟨28324,3152,14164,1070,115⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band33p05 : Block 6490 6715 18324 18649 :=
  boxBlock 6490 6715 18324 18649 1442 10242 5593 25801 16063
    ⟨28238,3156,14173,1442,208⟩ ⟨22910,3419,14786,10242,9605⟩
    ⟨23322,3398,14731,1442,208⟩ ⟨8094,4366,17896,14534,17659⟩
    ⟨21295,3507,15008,5593,3048⟩ ⟨10121,4218,17287,11650,12106⟩
    ⟨18212,3684,15493,10242,9605⟩ ⟨13204,4002,16499,7499,5365⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band33p06 : Block 6490 6715 18649 19161 :=
  boxBlock 6490 6715 18649 19161 1431 10270 5595 26774 16363
    ⟨28241,3156,14172,1431,205⟩ ⟨22890,3420,14789,10270,9653⟩
    ⟨23325,3398,14731,1431,205⟩ ⟨8091,4366,17897,14198,16993⟩
    ⟨21294,3507,15008,5595,3050⟩ ⟨10122,4218,17287,11336,11533⟩
    ⟨18193,3685,15497,10270,9653⟩ ⟨13223,4001,16494,7172,4928⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band33p07 : Block 6490 6715 19161 20016 :=
  boxBlock 6490 6715 19161 20016 1415 10308 5600 28357 16840
    ⟨28245,3156,14171,1415,200⟩ ⟨22864,3422,14791,10308,9718⟩
    ⟨23329,3397,14731,1415,200⟩ ⟨8087,4367,17897,13670,15953⟩
    ⟨21291,3507,15008,5600,3055⟩ ⟨10125,4217,17287,10840,10645⟩
    ⟨18168,3687,15501,10308,9718⟩ ⟨13248,4000,16487,6655,4268⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band33p08 : Block 6490 6715 20016 21608 :=
  boxBlock 6490 6715 20016 21608 1397 10355 5618 31134 17645
    ⟨28250,3156,14171,1397,195⟩ ⟨22830,3423,14797,10355,9799⟩
    ⟨23334,3397,14730,1397,195⟩ ⟨8082,4367,17899,12797,14261⟩
    ⟨21279,3508,15010,5618,3075⟩ ⟨10137,4216,17284,10003,9200⟩
    ⟨18136,3688,15508,10355,9799⟩ ⟨13280,3997,16481,5782,3252⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band33p09 : Block 6490 6715 21608 25419 :=
  boxBlock 6490 6715 21608 25419 1431 10267 5803 36521 19111
    ⟨28241,3156,14172,1431,205⟩ ⟨22893,3420,14788,10267,9648⟩
    ⟨23325,3398,14731,1431,205⟩ ⟨8091,4366,17897,11239,11357⟩
    ⟨21162,3514,15027,5803,3275⟩ ⟨10254,4208,17250,8377,6617⟩
    ⟨18195,3685,15496,10267,9648⟩ ⟨13221,4001,16495,4271,1797⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band33p10 : Block 6490 6715 25419 31416 :=
  boxBlock 6490 6715 25419 31416 3350 6708 6708 40000 20000
    ⟨27417,3194,14257,3350,1112⟩ ⟨25357,3294,14482,6708,4334⟩
    ⟨22579,3437,14829,3350,1112⟩ ⟨8837,4311,17664,9347,8119⟩
    ⟨20578,3547,15113,6708,4334⟩ ⟨10838,4166,17091,6709,4335⟩
    ⟨20578,3547,15113,6708,4334⟩ ⟨10838,4166,17091,6709,4335⟩
    (by decide +kernel)

theorem band33 : Block 6490 6715 0 31416 :=
  (joinAngle (joinAngle (joinAngle band33p00 band33p01) (joinAngle band33p02 (joinAngle band33p03 band33p04))) (joinAngle (joinAngle band33p05 (joinAngle band33p06 band33p07)) (joinAngle band33p08 (joinAngle band33p09 band33p10))))

theorem band34p00 : Block 6715 6915 0 6960 :=
  unitBlock 6715 6915 0 6960 ⟨23773,3374,14675,6960,4652⟩ ⟨15286,3865,16044,23773,34447⟩ (by decide +kernel)

theorem band34p01 : Block 6715 6915 6960 10486 :=
  unitBlock 6715 6915 6960 10486 ⟨21457,3498,14984,10486,10025⟩ ⟨19918,3584,15214,14497,17585⟩ (by decide +kernel)

theorem band34p02 : Block 6715 6915 10486 13561 :=
  unitBlock 6715 6915 10486 13561 ⟨19586,3603,15267,13561,15740⟩ ⟨23660,3380,14688,9100,7726⟩ (by decide +kernel)

theorem band34p03 : Block 6715 6915 13561 16626 :=
  unitBlock 6715 6915 13561 16626 ⟨17928,3701,15542,16626,21836⟩ ⟨26976,3215,14303,4367,1877⟩ (by decide +kernel)

theorem band34p04 : Block 6715 6915 16626 18203 :=
  unitBlock 6715 6915 16626 18203 ⟨17169,3747,15679,18203,24942⟩ ⟨28494,3144,14148,1034,107⟩ (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band34p05 : Block 6715 6915 18203 18535 :=
  boxBlock 6715 6915 18203 18535 1460 9930 5481 25583 15995
    ⟨28385,3149,14159,1460,213⟩ ⟨23057,3412,14766,9930,9077⟩
    ⟨23790,3373,14673,1460,213⟩ ⟨7626,4401,18047,14673,17935⟩
    ⟨21712,3484,14948,5481,2930⟩ ⟨9704,4248,17406,11753,12295⟩
    ⟨18665,3657,15416,9930,9077⟩ ⟨12751,4033,16605,7732,5687⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band34p06 : Block 6715 6915 18535 19050 :=
  boxBlock 6715 6915 18535 19050 1446 9959 5480 26564 16299
    ⟨28390,3149,14158,1446,209⟩ ⟨23037,3413,14768,9959,9126⟩
    ⟨23793,3373,14672,1446,209⟩ ⟨7623,4402,18047,14327,17248⟩
    ⟨21713,3484,14948,5480,2929⟩ ⟨9703,4248,17406,11435,11713⟩
    ⟨18644,3658,15421,9959,9126⟩ ⟨12772,4032,16599,7401,5232⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band34p07 : Block 6715 6915 19050 19898 :=
  boxBlock 6715 6915 19050 19898 1429 10001 5481 28142 16776
    ⟨28396,3149,14156,1429,204⟩ ⟨23006,3414,14773,10001,9196⟩
    ⟨23799,3373,14670,1429,204⟩ ⟨7617,4402,18049,13795,16199⟩
    ⟨21712,3484,14948,5481,2930⟩ ⟨9704,4248,17406,10937,10817⟩
    ⟨18616,3660,15424,10001,9196⟩ ⟨12800,4030,16592,6885,4557⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band34p08 : Block 6715 6915 19898 21450 :=
  boxBlock 6715 6915 19898 21450 1407 10060 5495 30870 17570
    ⟨28401,3149,14156,1407,198⟩ ⟨22964,3417,14778,10060,9296⟩
    ⟨23805,3373,14670,1407,198⟩ ⟨7611,4403,18051,12925,14507⟩
    ⟨21702,3484,14951,5495,2945⟩ ⟨9714,4247,17403,10111,9382⟩
    ⟨18575,3662,15432,10060,9296⟩ ⟨12841,4027,16583,6023,3520⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band34p09 : Block 6715 6915 21450 25201 :=
  boxBlock 6715 6915 21450 25201 1392 10102 5553 36271 19045
    ⟨28405,3148,14157,1392,194⟩ ⟨22933,3418,14783,10102,9367⟩
    ⟨23808,3372,14671,1392,194⟩ ⟨7608,4403,18052,11358,11573⟩
    ⟨21664,3486,14956,5553,3006⟩ ⟨9752,4244,17393,8574,6912⟩
    ⟨18546,3664,15437,10102,9367⟩ ⟨12870,4025,16576,4413,1917⟩
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem band34p10 : Block 6715 6915 25201 31416 :=
  boxBlock 6715 6915 25201 31416 3205 6659 6659 40000 20000
    ⟨27589,3186,14239,3205,1019⟩ ⟨25379,3293,14480,6659,4273⟩
    ⟨23069,3411,14764,3205,1019⟩ ⟨8347,4347,17816,9420,8237⟩
    ⟨20924,3527,15063,6659,4273⟩ ⟨10492,4191,17184,6660,4275⟩
    ⟨20924,3527,15063,6659,4273⟩ ⟨10492,4191,17184,6660,4275⟩
    (by decide +kernel)

theorem band34 : Block 6715 6915 0 31416 :=
  (joinAngle (joinAngle (joinAngle band34p00 band34p01) (joinAngle band34p02 (joinAngle band34p03 band34p04))) (joinAngle (joinAngle band34p05 (joinAngle band34p06 band34p07)) (joinAngle band34p08 (joinAngle band34p09 band34p10))))

theorem band35p00 : Near 6915 7140 0 2254 :=
  nearBlock 6915 7140 0 2254 ⟨23906,3367,14658,2254,506⟩ ⟨15020,3882,16099,23906,34629⟩ (by decide +kernel)

theorem band35p01 : Near 6915 7140 2254 3328 :=
  nearBlock 6915 7140 2254 3328 ⟨23365,3395,14727,3328,1098⟩ ⟨16102,3813,15881,21111,30294⟩ (by decide +kernel)

theorem band35p02 : Near 6915 7140 3328 3893 :=
  nearBlock 6915 7140 3328 3893 ⟨23037,3413,14768,3893,1497⟩ ⟨16758,3772,15756,19709,27795⟩ (by decide +kernel)

theorem band35p03 : Near 6915 7140 3893 4204 :=
  nearBlock 6915 7140 3893 4204 ⟨22846,3423,14793,4204,1742⟩ ⟨17140,3749,15683,18953,26381⟩ (by decide +kernel)

theorem band35p04 : Near 6915 7140 4204 4382 :=
  nearBlock 6915 7140 4204 4382 ⟨22735,3429,14808,4382,1890⟩ ⟨17362,3735,15644,18531,25575⟩ (by decide +kernel)

theorem band35p05 : Near 6915 7140 4382 4443 :=
  nearBlock 6915 7140 4382 4443 ⟨22680,3431,14817,4443,1942⟩ ⟨17472,3728,15625,18298,25126⟩ (by decide +kernel)

theorem band35 : Block 6915 7140 0 31416 :=
  finishNear 6915 7140 4443 ⟨26973,3215,14304,4443,1942⟩ (by decide +kernel)
    (joinNear (joinNear band35p00 (joinNear band35p01 band35p02)) (joinNear band35p03 (joinNear band35p04 band35p05)))

theorem band36p00 : Near 7140 7715 0 2463 :=
  nearBlock 7140 7715 0 2463 ⟨24241,3350,14616,2463,604⟩ ⟨14350,3926,16241,24241,35079⟩ (by decide +kernel)

theorem band36p01 : Near 7140 7715 2463 3529 :=
  nearBlock 7140 7715 2463 3529 ⟨23642,3381,14690,3529,1233⟩ ⟨15548,3848,15991,21179,30410⟩ (by decide +kernel)

theorem band36p02 : Near 7140 7715 3529 4062 :=
  nearBlock 7140 7715 3529 4062 ⟨23305,3398,14735,4062,1628⟩ ⟨16222,3806,15856,19776,27918⟩ (by decide +kernel)

theorem band36p03 : Near 7140 7715 4062 4317 :=
  nearBlock 7140 7715 4062 4317 ⟨23127,3408,14756,4317,1835⟩ ⟨16578,3784,15788,19065,26593⟩ (by decide +kernel)

theorem band36 : Block 7140 7715 0 31416 :=
  finishNear 7140 7715 4317 ⟨27099,3209,14291,4317,1835⟩ (by decide +kernel)
    (joinNear (joinNear band36p00 band36p01) (joinNear band36p02 band36p03))

theorem band37p00 : Near 7715 8765 0 3183 :=
  nearBlock 7715 8765 0 3183 ⟨24831,3320,14545,3183,1005⟩ ⟨13170,4005,16505,24831,35828⟩ (by decide +kernel)

theorem band37p01 : Near 7715 8765 3183 4240 :=
  nearBlock 7715 8765 3183 4240 ⟨24048,3360,14640,4240,1771⟩ ⟨14736,3901,16157,20865,29869⟩ (by decide +kernel)

theorem band37 : Block 7715 8765 0 31416 :=
  finishNear 7715 8765 4240 ⟨27176,3206,14281,4240,1771⟩ (by decide +kernel)
    (joinNear band37p00 band37p01)

theorem band38p00 : Near 8765 9290 0 4663 :=
  nearBlock 8765 9290 0 4663 ⟨25114,3306,14511,4663,2136⟩ ⟨12604,4043,16640,25114,36169⟩ (by decide +kernel)

theorem band38p01 : Near 8765 9290 4663 6010 :=
  nearBlock 8765 9290 4663 6010 ⟨23853,3370,14664,6010,3505⟩ ⟨15126,3876,16076,19190,26828⟩ (by decide +kernel)

theorem band38 : Block 8765 9290 0 31416 :=
  finishNear 8765 9290 6010 ⟨25406,3292,14477,6010,3505⟩ (by decide +kernel)
    (joinNear band38p00 band38p01)

theorem band39p00 : Near 9290 9615 0 5105 :=
  nearBlock 9290 9615 0 5105 ⟨25284,3298,14491,5105,2550⟩ ⟨12264,4066,16724,25284,36367⟩ (by decide +kernel)

theorem band39p01 : Near 9290 9615 5105 6709 :=
  nearBlock 9290 9615 5105 6709 ⟨23810,3372,14670,6709,4335⟩ ⟨15212,3870,16058,18705,25909⟩ (by decide +kernel)

theorem band39p02 : Near 9290 9615 6709 7532 :=
  nearBlock 9290 9615 6709 7532 ⟨23067,3411,14765,7532,5410⟩ ⟨16698,3776,15766,16358,21301⟩ (by decide +kernel)

theorem band39p03 : Near 9290 9615 7532 7916 :=
  nearBlock 9290 9615 7532 7916 ⟨22668,3432,14818,7916,5946⟩ ⟨17496,3727,15619,15136,18858⟩ (by decide +kernel)

theorem band39 : Block 9290 9615 0 31416 :=
  finishNear 9290 9615 7916 ⟨23500,3388,14710,7916,5946⟩ (by decide +kernel)
    (joinNear (joinNear band39p00 band39p01) (joinNear band39p02 band39p03))

theorem band40p00 : Near 9615 9765 0 5357 :=
  nearBlock 9615 9765 0 5357 ⟨25362,3294,14482,5357,2802⟩ ⟨12108,4077,16762,25362,36456⟩ (by decide +kernel)

theorem band40p01 : Near 9615 9765 5357 7040 :=
  nearBlock 9615 9765 5357 7040 ⟨23790,3373,14673,7040,4755⟩ ⟨15252,3867,16051,18433,25386⟩ (by decide +kernel)

theorem band40p02 : Near 9615 9765 7040 7925 :=
  nearBlock 9615 9765 7040 7925 ⟨22981,3416,14776,7925,5959⟩ ⟨16870,3765,15735,15941,20468⟩ (by decide +kernel)

theorem band40p03 : Near 9615 9765 7925 8475 :=
  nearBlock 9615 9765 7925 8475 ⟨22485,3442,14842,8475,6763⟩ ⟨17862,3705,15554,14560,17711⟩ (by decide +kernel)

theorem band40p04 : Near 9615 9765 8475 8790 :=
  nearBlock 9615 9765 8475 8790 ⟨22175,3459,14884,8790,7242⟩ ⟨18482,3668,15447,13700,16012⟩ (by decide +kernel)

theorem band40 : Block 9615 9765 0 31416 :=
  finishNear 9615 9765 8790 ⟨22626,3434,14824,8790,7242⟩ (by decide +kernel)
    (joinNear (joinNear band40p00 band40p01) (joinNear band40p02 (joinNear band40p03 band40p04)))

theorem band41p00 : Near 9765 9915 0 5419 :=
  nearBlock 9765 9915 0 5419 ⟨25439,3290,14473,5419,2866⟩ ⟨11954,4088,16800,25439,36543⟩ (by decide +kernel)

theorem band41p01 : Near 9765 9915 5419 7110 :=
  nearBlock 9765 9915 5419 7110 ⟨23849,3370,14665,7110,4846⟩ ⟨15134,3875,16075,18430,25381⟩ (by decide +kernel)

theorem band41p02 : Near 9765 9915 7110 8000 :=
  nearBlock 9765 9915 7110 8000 ⟨23031,3413,14769,8000,6066⟩ ⟨16770,3772,15752,15921,20428⟩ (by decide +kernel)

theorem band41p03 : Near 9765 9915 8000 8554 :=
  nearBlock 9765 9915 8000 8554 ⟨22528,3440,14836,8554,6882⟩ ⟨17776,3710,15570,14528,17647⟩ (by decide +kernel)

theorem band41p04 : Near 9765 9915 8554 8934 :=
  nearBlock 9765 9915 8554 8934 ⟨22188,3458,14882,8934,7465⟩ ⟨18456,3669,15453,13634,15883⟩ (by decide +kernel)

theorem band41p05 : Near 9765 9915 8934 9209 :=
  nearBlock 9765 9915 8934 9209 ⟨21943,3471,14917,9209,7898⟩ ⟨18946,3640,15371,13009,14668⟩ (by decide +kernel)

theorem band41p06 : Near 9765 9915 9209 9417 :=
  nearBlock 9765 9915 9209 9417 ⟨21759,3481,14942,9417,8232⟩ ⟨19314,3619,15310,12550,13789⟩ (by decide +kernel)

theorem band41p07 : Near 9765 9915 9417 9578 :=
  nearBlock 9765 9915 9417 9578 ⟨21617,3489,14962,9578,8494⟩ ⟨19598,3602,15266,12200,13128⟩ (by decide +kernel)

theorem band41p08 : Near 9765 9915 9578 9613 :=
  nearBlock 9765 9915 9578 9613 ⟨21543,3493,14972,9613,8551⟩ ⟨19746,3594,15241,11965,12688⟩ (by decide +kernel)

theorem band41 : Block 9765 9915 0 31416 :=
  finishNear 9765 9915 9613 ⟨21803,3479,14935,9613,8551⟩ (by decide +kernel)
    (joinNear (joinNear (joinNear band41p00 band41p01) (joinNear band41p02 band41p03)) (joinNear (joinNear band41p04 band41p05) (joinNear band41p06 (joinNear band41p07 band41p08))))

theorem band42p00 : Near 9915 10000 0 5512 :=
  nearBlock 9915 10000 0 5512 ⟨25482,3288,14468,5512,2963⟩ ⟨11868,4094,16821,25482,36592⟩ (by decide +kernel)

theorem band42p01 : Near 9915 10000 5512 7231 :=
  nearBlock 9915 10000 5512 7231 ⟨23857,3370,14663,7231,5005⟩ ⟨15118,3876,16078,18345,25217⟩ (by decide +kernel)

theorem band42p02 : Near 9915 10000 7231 8141 :=
  nearBlock 9915 10000 7231 8141 ⟨23016,3414,14771,8141,6270⟩ ⟨16800,3770,15746,15785,20156⟩ (by decide +kernel)

theorem band42p03 : Near 9915 10000 8141 8715 :=
  nearBlock 9915 10000 8141 8715 ⟨22494,3441,14842,8715,7127⟩ ⟨17844,3706,15557,14353,17300⟩ (by decide +kernel)

theorem band42p04 : Near 9915 10000 8715 9115 :=
  nearBlock 9915 10000 8715 9115 ⟨22135,3461,14889,9115,7749⟩ ⟨18562,3663,15434,13420,15465⟩ (by decide +kernel)

theorem band42p05 : Near 9915 10000 9115 9409 :=
  nearBlock 9915 10000 9115 9409 ⟨21872,3475,14926,9409,8219⟩ ⟨19088,3632,15347,12757,14184⟩ (by decide +kernel)

theorem band42p06 : Near 9915 10000 9409 9635 :=
  nearBlock 9915 10000 9409 9635 ⟨21672,3486,14954,9635,8588⟩ ⟨19488,3609,15282,12263,13246⟩ (by decide +kernel)

theorem band42p07 : Near 9915 10000 9635 9815 :=
  nearBlock 9915 10000 9635 9815 ⟨21514,3495,14976,9815,8885⟩ ⟨19804,3591,15232,11879,12529⟩ (by decide +kernel)

theorem band42p08 : Near 9915 10000 9815 9962 :=
  nearBlock 9915 10000 9815 9962 ⟨21385,3502,14995,9962,9131⟩ ⟨20062,3576,15191,11570,11959⟩ (by decide +kernel)

theorem band42p09 : Near 9915 10000 9962 10055 :=
  nearBlock 9915 10000 9962 10055 ⟨21290,3507,15008,10055,9287⟩ ⟨20252,3565,15163,11328,11518⟩ (by decide +kernel)

theorem band42 : Block 9915 10000 0 31416 :=
  finishNear 9915 10000 10055 ⟨21361,3503,14998,10055,9287⟩ (by decide +kernel)
    (joinNear (joinNear (joinNear band42p00 band42p01) (joinNear band42p02 (joinNear band42p03 band42p04))) (joinNear (joinNear band42p05 band42p06) (joinNear band42p07 (joinNear band42p08 band42p09))))

theorem all_blocks : Block 0 10000 0 31416 :=
  (joinRadius (joinRadius (joinRadius (joinRadius (joinRadius band00 band01) (joinRadius band02 (joinRadius band03 band04))) (joinRadius (joinRadius band05 band06) (joinRadius band07 (joinRadius band08 band09)))) (joinRadius (joinRadius (joinRadius band10 band11) (joinRadius band12 (joinRadius band13 band14))) (joinRadius (joinRadius band15 (joinRadius band16 band17)) (joinRadius band18 (joinRadius band19 band20))))) (joinRadius (joinRadius (joinRadius (joinRadius band21 band22) (joinRadius band23 (joinRadius band24 band25))) (joinRadius (joinRadius band26 (joinRadius band27 band28)) (joinRadius band29 (joinRadius band30 band31)))) (joinRadius (joinRadius (joinRadius band32 band33) (joinRadius band34 (joinRadius band35 band36))) (joinRadius (joinRadius band37 (joinRadius band38 band39)) (joinRadius band40 (joinRadius band41 band42))))))
-- END CERTIFICATE

theorem all_plans (r t : ℝ) (h0 : 0 ≤ r) (hr : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ π) :
    Plans r t :=
  all_blocks r (val_zero.le.trans h0) (hr.trans val_one.symm.le) h0 hr t
    (val_zero.le.trans ht) (ht'.trans high_pi)

theorem result (n : ℕ) (p : Fin n → Vec) (h : ∀ j, sqV (p j) ≤ 1) :
    Wake p (0,0) Finset.univ (41/10) :=
  solve_of_plans all_plans n p h

end OMA.S_e_freezetag_ratio.Disk

end

theorem OMA.solution : type_of% @OMA.S_e_freezetag_ratio.main := by
  exact OMA.S_e_freezetag_ratio.Disk.result
