import OMAStatements.S_oeis_a220849

-- Problem: A220849
-- Credit: @NotAnonymous33
-- uses note #2397046

/-!
The product of divisor prefixes determines its input.

First we derive conditions on a hypothetical collision. We view the exponents
of the divisors as points in an integer box, and express the valuation at a
prime using an average over pairs of points. The rank projection estimate
of note 2397046 gives a simultaneous bound for the bias of all coordinates.
The upper bound on the effect of changing a different coordinate comes
from a positive kernel built out of two finite sequences. All its numerical
certificates are proved below with integer arithmetic or polynomial identities.

Multilinear interpolation transfers the one-step bounds to any two boxes.
The lower and upper bounds contradict one another unless the sides agree.
The final section identifies the box statistic with the OEIS definition.
-/

/-! ## The numerical separation inequality -/

namespace DivisorProfiles
open Finset

noncomputable def unitFloor (r : ℝ) : ℝ := (r-1)*(2*r-1)/(3*r)

noncomputable def loss (m M : ℕ) : ℝ :=
  if m = 3 then 278/1000 else if m = 4 then 24/100 else 155/1000 * M / m

noncomputable def lag (t : ℝ) : ℝ := (1138/1000)*t - t^2

theorem lag_interval {a b t c : ℝ} (ha : a ≤ t) (hb : t ≤ b)
    (h1 : c < lag a) (h2 : c < lag b) : c < lag t := by
  unfold lag at *
  by_cases h : a + t ≤ 1138/1000
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b+t-1138/1000 by linarith)]

set_option maxHeartbeats 1600000 in
theorem lag_linear {z : ℝ} (hz : 1 ≤ z) (h : z ≤ 5/3) :
    155/1000 * z < lag ((256/1000)/((1 + 1/z)/2)) := by
  have hp : 0 < z := by linarith
  have hq : 0 < z+1 := by linarith
  rw [show (256/1000)/((1+1/z)/2) = (512/1000)*z/(z+1) by field_simp; ring]
  unfold lag
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hp.le,
    mul_le_mul_of_nonneg_left h (sq_nonneg z)]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
theorem loss_lt {m M : ℕ} {R : ℝ} (hm : 3 ≤ m) (hlt : m < M) (hM : 3*M < 5*m)
    (hR3 : m = 3 → 21/64 ≤ R ∧ R ≤ 5/7)
    (hR4 : 4 ≤ m → 33/100 ≤ R ∧ R ≤ (1+(m:ℝ)/M)/2) :
    loss m M < lag ((256/1000) / R) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hM' : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  unfold loss
  split
  · rename_i h
    obtain ⟨l,u⟩ := hR3 h
    exact lag_interval (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 256/1000)
      (by linarith : 0 < R) u) (div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) l) (by norm_num [lag]) (by norm_num [lag])
  · rename_i h
    obtain ⟨l,u⟩ := hR4 (by omega)
    have p : 0 < R := by linarith
    split
    · rename_i h4
      have ha : (m:ℝ)/M ≤ 4/5 := by
        apply (div_le_iff₀ hM').mpr
        have h5 : (5:ℝ) ≤ M := by exact_mod_cast (show 5 ≤ M by omega)
        rw [h4]; norm_num; linarith
      have u' : R ≤ 9/10 := by linarith
      exact lag_interval (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 256/1000)
        p u') (div_le_div_of_nonneg_left (by norm_num) (by norm_num) l)
        (by norm_num [lag]) (by norm_num [lag])
    · have h1 : (1:ℝ) ≤ (M:ℝ)/m :=
        (one_le_div hm').mpr (by exact_mod_cast hlt.le)
      have h2 : (M:ℝ)/m ≤ 5/3 := by
        apply (div_le_iff₀ hm').mpr
        have h3 : (3:ℝ)*M < 5*m := by exact_mod_cast hM
        linarith
      have hh := lag_linear h1 h2
      rw [one_div, inv_div] at hh
      rw [mul_div_assoc]
      exact lag_interval (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 256/1000)
        p u) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) l)
        hh (by norm_num [lag]; linarith)

set_option maxHeartbeats 1600000 in
theorem separation {A h x R ρ c : ℝ} (ha : 569/1000 ≤ A) (hp : 0 < R)
    (hx : x ≠ 0) (hc : c < lag ((256/1000)/R)) :
    c*x^2 + 4*ρ*(256/1000)*h*x < (A*x+2*ρ*R*h)^2 := by
  let t := (256/1000)/R
  have ht : 0 < t := by unfold t; positivity
  have he : t*R = 256/1000 := div_mul_cancel₀ _ hp.ne'
  change c < lag t at hc
  unfold lag at hc
  have hu : c < 2*A*t-t^2 := by nlinarith
  have hv := mul_lt_mul_of_pos_right hu (sq_pos_of_ne_zero hx)
  linarith only [hv, sq_nonneg (A*x+2*ρ*R*h-t*x),
    congrArg (fun y : ℝ => 4*ρ*y*h*x) he]

end DivisorProfiles

namespace DivisorProfiles
open Finset

set_option maxHeartbeats 1600000 in
lemma floor_linear {r : ℝ} (hr : 0 < r) : 2*r/3-1 < unitFloor r := by
  unfold unitFloor
  field_simp
  linarith

lemma floor_ratio {r : ℝ} (hr : 6 ≤ r) : 1/2*r ≤ unitFloor r := by
  linarith [floor_linear (show 0 < r by linarith)]

set_option maxHeartbeats 1600000 in
theorem v_increase {a b U V W : ℝ} (ha : 3 ≤ a) (hab : a+1 ≤ b)
    (hdisc : 4 ≤ a → b = 5 ∨ 6 ≤ b) (hs : 2*b < 3*a) (hu : V ≤ U) (hv : unitFloor b ≤ V) (hw : 0 ≤ W) :
    (a = 3 → b = 4 → 21/64 ≤ (U+V+W)/2*a/b^2) ∧
    (4 ≤ a → 33/100 ≤ (U+V+W)/2*a/b^2) := by
  have ha' : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have aux : unitFloor b*a ≤ (U+V+W)/2*a :=
    mul_le_mul_of_nonneg_right (by linarith) ha'.le
  constructor
  · rintro rfl' eq
    apply (le_div_iff₀ (by positivity : 0 < b^2)).mpr
    apply le_trans _ aux
    rw [rfl',eq]; norm_num [unitFloor]
  · intro h4
    apply (le_div_iff₀ (by positivity : 0 < b^2)).mpr
    apply le_trans _ aux
    by_cases h6 : 6 ≤ b
    · nlinarith [mul_le_mul_of_nonneg_right (floor_ratio h6) ha'.le,
        mul_lt_mul_of_pos_right hs hb]
    · have he : b = 5 := (hdisc h4).resolve_right h6
      rw [he]
      norm_num [unitFloor]
      linarith

set_option maxHeartbeats 1600000 in
theorem v_decrease {a b U V W : ℝ} (ha : 3 ≤ b) (hab : b+1 ≤ a)
    (_hs : 3*a < 5*b) (hu : unitFloor a ≤ U) (hv : unitFloor b ≤ V) (hw : 0 ≤ W) :
    (b = 3 → a = 4 → 21/64 ≤ (U+V+W)/2*a/a^2) ∧
    (4 ≤ b → 33/100 ≤ (U+V+W)/2*a/a^2) := by
  have ha' : 0 < a := by linarith
  have hb : 0 < b := by linarith
  rw [show (U+V+W)/2*a/a^2 = (U+V+W)/2/a by field_simp]
  constructor
  · intro h e
    apply (le_div_iff₀ ha').mpr
    rw [h] at hv
    rw [e] at hu ⊢
    norm_num [unitFloor] at hu hv
    linarith
  · intro h
    apply (le_div_iff₀ ha').mpr
    linarith [floor_linear ha', floor_linear hb]

set_option maxHeartbeats 1600000 in
lemma v_upper {a b M m U V W : ℝ} (ha : 0 < a) (hle : a ≤ M)
    (hm : m+M=a+b) (hu : U ≤ a-1) (hv : V ≤ b-1) (hw : W ≤ 1)
    (hp : 0 ≤ U+V+W) :
    (U+V+W)/2*a/M^2 ≤ (1+m/M)/2 := by
  have hM : 0 < M := ha.trans_le hle
  calc
    _ ≤ (U+V+W)/2*M/M^2 := by gcongr
    _ = (U+V+W)/2/M := by field_simp
    _ ≤ _ := by field_simp; linarith

end DivisorProfiles

namespace DivisorProfiles
open Finset

noncomputable def floorGap (a b : ℕ) (U V D E : ℝ) : ℝ :=
  ((U + V + ((a:ℝ)+b-2)/(D+E))/2) * a / (max a b : ℕ)^2

noncomputable def drift (D E : ℝ) : ℝ := (E^2-D^2)/(E^2+D^2)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma floorGap_facts {a b : ℕ} {D E U V : ℝ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hab : a ≠ b)
    (hs : 3*max a b < 5*min a b)
    (hs' : a < b → 2*b < 3*a)
    (hD : (a : ℝ) ≤ D) (hE : (b : ℝ) ≤ E)
    (hu : unitFloor a ≤ U) (hv : unitFloor b ≤ V)
    (hU : U ≤ (a:ℝ)-1) (hV : V ≤ (b:ℝ)-1)
    (hUV : a < b → V ≤ U) :
    0 < floorGap a b U V D E ∧
    loss (min a b) (max a b) < lag ((256/1000) / floorGap a b U V D E) := by
  have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hd : 0 < D+E := by linarith
  let W := ((a:ℝ)+b-2)/(D+E)
  have hw : 0 ≤ W := div_nonneg (by linarith) hd.le
  have hw1 : W ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hp : 0 < U+V+W :=
    by linarith [floor_linear (show (0:ℝ) < a by linarith),
      floor_linear (show (0:ℝ) < b by linarith)]
  have hm : min a b + max a b = a+b := by omega
  have hM : a ≤ max a b := le_max_left _ _
  have ha0 : (0:ℝ) < a := by linarith
  have h1 : floorGap a b U V D E ≤ (1 + (min a b : ℕ)/(max a b : ℕ) : ℝ)/2 :=
    v_upper ha0 (by exact_mod_cast hM) (by exact_mod_cast hm) hU hV hw1 hp.le
  have hlow : (min a b = 3 → 21/64 ≤ floorGap a b U V D E) ∧
      (4 ≤ min a b → 33/100 ≤ floorGap a b U V D E) := by
    rcases lt_or_gt_of_ne hab with h|h
    · have hc := v_increase ha' (b := (b:ℝ))
        (by exact_mod_cast (show a+1 ≤ b by omega)) (by
          intro h4
          have h4' : 4 ≤ a := by exact_mod_cast h4
          rcases (show b = 5 ∨ 6 ≤ b by omega) with q|q
          · left; exact_mod_cast q
          · right; exact_mod_cast q)
        (by exact_mod_cast hs' h) (hUV h) hv hw
      unfold floorGap
      rw [min_eq_left h.le, max_eq_right h.le]
      refine ⟨fun h3 => hc.1 (by exact_mod_cast h3) ?_, fun h4 => hc.2 (by exact_mod_cast h4)⟩
      exact_mod_cast (show b = 4 by have := hs' h; omega)
    · have hc := v_decrease hb' (a := (a:ℝ)) (by exact_mod_cast (show b+1 ≤ a by omega))
        (by exact_mod_cast (show 3*a < 5*b by omega)) hu hv hw
      unfold floorGap
      rw [min_eq_right h.le, max_eq_left h.le]
      refine ⟨fun h3 => hc.1 (by exact_mod_cast h3) ?_, fun h4 => hc.2 (by exact_mod_cast h4)⟩
      exact_mod_cast (show a = 4 by omega)
  constructor
  · rcases (show min a b = 3 ∨ 4 ≤ min a b by omega) with h|h
    · linarith [hlow.1 h]
    · linarith [hlow.2 h]
  · apply loss_lt (by omega) (by omega) hs
    · intro h3
      refine ⟨hlow.1 h3, ?_⟩
      have h4 : max a b = 4 := by omega
      have w : W ≤ 5/7 := by
        have h7 : (a:ℝ)+b=7 := by exact_mod_cast (show a+b=7 by omega)
        exact (div_le_iff₀ hd).mpr (by linarith)
      have ub : U+V+W ≤ 5+5/7 := by
        have h7 : (a:ℝ)+b=7 := by exact_mod_cast (show a+b=7 by omega)
        linarith
      unfold floorGap
      rw [h4]
      have ha4 : (a:ℝ) ≤ 4 := by exact_mod_cast (show a ≤ 4 by omega)
      change (U+V+W)/2*a/(↑(4:ℕ):ℝ)^2 ≤ 5/7
      norm_num
      nlinarith
    · exact fun h4 => ⟨hlow.2 h4, h1⟩

end DivisorProfiles

namespace DivisorProfiles
open Finset

/-- Four times the valuation of a prefix product. -/
noncomputable def outVal (D a B : ℝ) : ℝ := D^2*(a-1-B)+D*(a-1)

set_option maxHeartbeats 1600000 in
theorem order_of_out {D E a b B C : ℝ} (hd : 0 < D) (he : D ≤ E)
    (ha : 1 ≤ a) (hb : a < b) (hc : 0 ≤ b-1-C) (h : outVal D a B = outVal E b C) :
    D^2*(a-1-B) > E^2*(b-1-C) ∧ b-1-C ≤ a-1-B := by
  have hz : D*(a-1) < E*(b-1) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith) hd)
      (mul_le_mul_of_nonneg_right he (by linarith))
  unfold outVal at h
  have hh : D^2*(a-1-B) > E^2*(b-1-C) := by linarith
  exact ⟨hh, le_of_mul_le_mul_left (le_trans
    (mul_le_mul_of_nonneg_right (show D^2 ≤ E^2 by gcongr) hc) hh.le) (by positivity)⟩

set_option maxHeartbeats 1600000 in
lemma comparison_eq {a b : ℕ} {D E B C d : ℝ}
    (ha : 0 < (a : ℝ)) (hd : 0 < D) (he : 0 < E)
    (h : outVal D a B = outVal E b C) :
    (C-B-d*((b:ℝ)-a)) / (max a b : ℕ) =
    (1+(E+D)/(E^2+D^2)-d)*(((b:ℝ)-a)/(max a b : ℕ)) +
    2*drift D E * floorGap a b (a-1-B) (b-1-C) D E * ((max a b : ℕ)/(a:ℝ)) := by
  have hm : (0:ℝ) < (max a b : ℕ) := ha.trans_le (by exact_mod_cast le_max_left a b)
  unfold outVal at h
  unfold floorGap drift
  field_simp
  linear_combination 2*(D+E) * h

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
theorem local_comparison {a b : ℕ} {D E B C d : ℝ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hab : a ≠ b)
    (hs : 3*max a b < 5*min a b)
    (hs' : a < b → 2*b < 3*a)
    (hD : (a : ℝ) ≤ D) (hE : (b : ℝ) ≤ E) (hDE : D ≤ E)
    (hu : unitFloor a ≤ a-1-B) (hv : unitFloor b ≤ b-1-C)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : d ≤ 431/1000)
    (h : outVal D a B = outVal E b C) :
    loss (min a b) (max a b)*(((b:ℝ)-a)/(max a b : ℕ))^2 +
       4*drift D E*(256/1000)*((b:ℝ)/a-1) <
    ((C-B-d*((b:ℝ)-a)) / (max a b : ℕ))^2 := by
  have h3 : (3:ℝ) ≤ a := by exact_mod_cast ha
  have h4 : (3:ℝ) ≤ b := by exact_mod_cast hb
  have ha0 : (0:ℝ) < a := by linarith
  have hb0 : (0:ℝ) < b := by linarith
  have hd0 := ha0.trans_le hD
  have he0 := hb0.trans_le hE
  have hm : (0:ℝ) < (max a b : ℕ) := ha0.trans_le (by exact_mod_cast le_max_left a b)
  have hUV : a < b → (b:ℝ)-1-C ≤ (a:ℝ)-1-B := fun hl =>
    (order_of_out hd0 hDE (by linarith) (by exact_mod_cast hl)
      (by linarith [floor_linear hb0]) h).2
  obtain ⟨hp,hc⟩ := floorGap_facts ha hb hab hs hs' hD hE hu hv (by linarith)
    (by linarith) hUV
  have hx : (((b:ℝ)-a)/(max a b : ℕ)) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hab)) hm.ne'
  have ht : 569/1000 ≤ 1+(E+D)/(E^2+D^2)-d := by
    linarith [show 0 < (E+D)/(E^2+D^2) by positivity]
  rw [comparison_eq ha0 hd0 he0 h]
  have e : (b:ℝ)/a-1 = ((max a b : ℕ)/(a:ℝ))*(((b:ℝ)-a)/(max a b : ℕ)) := by
    field_simp
  rw [e, ← mul_assoc (4*drift D E*(256/1000))]
  exact separation ht hp hx hc

end DivisorProfiles

namespace DivisorProfiles
open Finset

lemma floor_pos {a : ℝ} (h : 2 ≤ a) : 0 < unitFloor a := by
  linarith [floor_linear (show 0 < a by linarith)]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma raised_side {a b : ℕ} {D E B C : ℝ}
    (ha : 2 ≤ a) (hab : a < b)
    (hd : 0 < D) (he : D ≤ E)
    (hB : 0 ≤ B) (hC : unitFloor b ≤ (b:ℝ)-1-C)
    (h : outVal D a B = outVal E b C) :
    3 ≤ a ∧ 2*b < 3*a ∧ 2*E^2 < 3*D^2 ∧
    (10*D^2 < 9*E^2 → 3/10 + 24/10*(1-(a:ℝ)/b) ≤ 3*C/(b:ℝ)) := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hba : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
  have hb' : (3:ℝ) ≤ b := by linarith
  have hb : (0:ℝ) < b := by linarith
  have hu := floor_pos (a := (b:ℝ)) (by linarith)
  obtain ⟨h1,h2⟩ := order_of_out hd he (by linarith) (by linarith) (by linarith) h
  have h3 : 3 ≤ a := by
    by_contra! ht
    have ht' : (a:ℝ) = 2 := by exact_mod_cast (show a=2 by omega)
    linarith [floor_linear hb]
  have h4 : 2*b < 3*a := by
    have h' : (2:ℝ)*b < 3*a := by linarith [floor_linear hb]
    exact_mod_cast h'
  have hp : 0 < (b:ℝ)-1-C := by linarith
  have hf := floor_linear hb
  have h5 : 2*E^2 < 3*D^2 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    have hq : 2*((a:ℝ)-1-B) ≤ 3*((b:ℝ)-1-C) := by linarith
    nlinarith only [h1, mul_le_mul_of_nonneg_left hq (sq_nonneg D)]
  refine ⟨h3,h4,h5,fun h6 => ?_⟩
  have h7 : 10*((b:ℝ)-1-C) < 9*((a:ℝ)-1-B) := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
    linarith only [mul_lt_mul_of_pos_right h6 hp,h1]
  field_simp
  linarith

set_option maxHeartbeats 1600000 in
lemma lowered_side {a b : ℕ} {D E B C : ℝ}
    (hb : 2 ≤ b) (hab : b < a)
    (hd : 0 < D) (he : D ≤ E) (hD : 2*E^2 < 3*D^2)
    (hB : unitFloor a ≤ (a:ℝ)-1-B) (hC : 0 ≤ C)
    (h : outVal D a B = outVal E b C)
    (bad : 5*b ≤ 3*a ∨ b = 2) :
    10*D^2 < 9*E^2 ∧ 3*(b:ℝ) ≤ 2*a := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hl : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
  have ha : (0:ℝ) < a := by linarith
  have h3 : 3*(b:ℝ) ≤ 2*a := by exact_mod_cast (show 3*b ≤ 2*a by omega)
  have hu : 10*((b:ℝ)-1) ≤ 9*((a:ℝ)-1-B) := by
    by_cases hc : 5*b ≤ 3*a
    · have hh : 5*(b:ℝ) ≤ 3*a := by exact_mod_cast hc
      linarith [floor_linear ha]
    · have hb2 := bad.resolve_left hc
      have ha3 : a = 3 := by omega
      rw [ha3] at hB
      norm_num [unitFloor] at hB
      rw [ha3,hb2]
      norm_num
      linarith
  have h4 : 2*E < 3*D := by nlinarith
  have h5 : E*((b:ℝ)-1) < D*((a:ℝ)-1) := by
    linarith [mul_lt_mul_of_pos_right h4 (show (0:ℝ) < b-1 by linarith),
      mul_le_mul_of_nonneg_left h3 hd.le]
  unfold outVal at h
  refine ⟨?_,h3⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (b:ℝ)-1 by linarith)
  linarith only [h,h5,mul_le_mul_of_nonneg_left hu (sq_nonneg D),
    mul_nonneg (sq_nonneg E) hC]

end DivisorProfiles

/-! ## Restrictions on side lengths in a collision -/

namespace DivisorProfiles
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def tot (a : ι → ℕ) : ℝ := ∏ i, (a i:ℝ)

def Valid (a : ι → ℕ) : Prop := ∀ i, 2 ≤ a i

lemma Valid.pos {a : ι → ℕ} (ha : Valid a) (i : ι) : 0 < (a i : ℝ) := by
  exact_mod_cast (show 0 < a i by have := ha i; omega)

lemma Valid.pos_tot {a : ι → ℕ} (ha : Valid a) : 0 < tot a :=
  prod_pos (fun i _ => ha.pos i)

lemma Valid.le_tot {a : ι → ℕ} (ha : Valid a) (i : ι) : (a i:ℝ) ≤ tot a := by
  have hi : (1:ℝ) ≤ ∏ j ∈ univ.erase i, (a j:ℝ) :=
    one_le_prod fun j _ => by exact_mod_cast (show 1 ≤ a j by have := ha j; omega)
  unfold tot
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact le_mul_of_one_le_right (ha.pos i).le hi

structure Bounds (a : ι → ℕ) (B : ι → ℝ) : Prop where
  valid : Valid a
  nonneg : ∀ i, 0 ≤ B i
  upper : ∀ i, unitFloor (a i) ≤ (a i:ℝ)-1-B i
  energy : ∑ i, 9*(B i)^2 / ((a i:ℝ)^2-1) ≤ 1

lemma ratio_le_prod {a b : ι → ℕ} (ha : Valid a) (_hb : Valid b)
    (h : ∀ j, a j ≤ b j) (hk : ∃ k, a k < b k) : tot a < tot b := by
  obtain ⟨k, hlt⟩ := hk
  unfold tot
  exact prod_lt_prod (fun i _ => ha.pos i) (fun i _ => by exact_mod_cast h i)
    ⟨k, mem_univ k, by exact_mod_cast hlt⟩

lemma some_rising {a b : ι → ℕ} (ha : Valid a) (hb : Valid b)
    (h : tot a ≤ tot b) (hne : a ≠ b) : ∃ j, a j < b j := by
  by_contra! hh
  apply not_lt.mpr h
  apply ratio_le_prod hb ha hh
  by_contra! hr
  exact hne (funext fun i => le_antisymm (hr i) (hh i))

set_option maxHeartbeats 1600000 in
lemma prod_omit {s : Finset ι} {f : ι → ℝ} (hp : ∀ i, 0 ≤ f i) (hq : ∀ i, f i ≤ 1) :
    1 - (∑ i ∈ s, (1-f i)) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [sum_insert h, prod_insert h]
    have hr : 0 ≤ ∑ j ∈ s, (1-f j) := sum_nonneg (fun j _ => sub_nonneg.mpr (hq j))
    linarith [mul_le_mul_of_nonneg_left ih (hp i),
      mul_le_of_le_one_left hr (hq i)]

set_option maxHeartbeats 1600000 in
lemma energy_cost {a b : ℕ} {C : ℝ} (ha : 2 ≤ a) (hab : a < b)
    (hc : 3/10+24/10*(1-(a:ℝ)/b) ≤ 3*C/(b:ℝ)) :
    288/100*(1-(a:ℝ)/b) ≤ 9*C^2/((b:ℝ)^2-1) := by
  have hb : (3:ℝ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
  have hp : 0 < (b:ℝ) := by linarith
  have hu : 0 < (b:ℝ)^2-1 := by nlinarith
  have hl : 0 ≤ 1-(a:ℝ)/b :=
    sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast hab.le))
  calc
    _ ≤ (3/10+24/10*(1-(a:ℝ)/b))^2 := by
      linarith only [sq_nonneg (3/10-24/10*(1-(a:ℝ)/b))]
    _ ≤ (3*C/(b:ℝ))^2 := by gcongr
    _ = 9*C^2/(b:ℝ)^2 := by ring
    _ ≤ _ := by gcongr; linarith

end DivisorProfiles

namespace DivisorProfiles
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a b : ι → ℕ} {B C : ι → ℝ}

lemma product_ratio (ha : Valid a) (hb : Valid b) :
    ∏ i, (a i:ℝ)/b i = tot a / tot b := by
  unfold tot
  rw [prod_div_distrib]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
theorem lower_ratio (h : Bounds a B) (k : Bounds b C) (hDE : tot a ≤ tot b)
    (heq : ∀ i, outVal (tot a) (a i) (B i) = outVal (tot b) (b i) (C i))
    (hd : 10*(tot a)^2 < 9*(tot b)^2)
    (j : ι) (hj : 3*(b j:ℝ) ≤ 2*a j) :
    (47/72:ℝ)*(3/2) ≤ tot a / tot b := by
  let f : ι → ℝ := fun i => min ((a i:ℝ)/b i) 1
  have hf : ∀ i, 0 ≤ f i := fun i =>
    le_min (div_nonneg (h.valid.pos i).le (k.valid.pos i).le) zero_le_one
  have hh : ∀ i, 288/100*(1-f i) ≤ 9*(C i)^2/((b i:ℝ)^2-1) := by
    intro i
    have hp : 0 < (b i:ℝ)^2-1 := by
      have ht : (2:ℝ) ≤ b i := by exact_mod_cast k.valid i
      nlinarith
    dsimp [f]
    rcases lt_or_ge (a i) (b i) with hi|hi
    · have hg : (a i:ℝ)/b i ≤ 1 := (div_le_one (k.valid.pos i)).mpr (by exact_mod_cast hi.le)
      rw [min_eq_left hg]
      exact energy_cost (h.valid i) hi ((raised_side (h.valid i) hi h.valid.pos_tot hDE
        (h.nonneg i) (k.upper i) (heq i)).2.2.2 hd)
    · rw [min_eq_right ((one_le_div (k.valid.pos i)).mpr (by exact_mod_cast hi)), sub_self, mul_zero]
      positivity
  have hcost := (sum_le_sum (s := univ) (fun i _ => hh i)).trans k.energy
  rw [← mul_sum] at hcost
  have hl : 47/72 ≤ ∏ i, f i :=
    le_trans (by linarith : (47/72:ℝ) ≤ 1 - ∑ i, (1-f i))
      (prod_omit hf (fun i => min_le_right _ _))
  rw [← product_ratio h.valid k.valid]
  have ht : 47/72 ≤ ∏ i ∈ univ.erase j, f i := by
    rw [← mul_prod_erase _ _ (mem_univ j)] at hl
    exact hl.trans (mul_le_of_le_one_left (prod_nonneg fun i _ => hf i) (min_le_right _ _))
  rw [← mul_prod_erase _ _ (mem_univ j), mul_comm (47/72:ℝ)]
  apply mul_le_mul _ _ (by norm_num) (div_nonneg (h.valid.pos j).le (k.valid.pos j).le)
  · apply (le_div_iff₀ (k.valid.pos j)).mpr
    linarith
  · exact ht.trans (prod_le_prod (fun i _ => hf i) (fun i _ => min_le_left _ _))

set_option maxHeartbeats 1600000 in
lemma side_control (h : Bounds a B) (k : Bounds b C) (hDE : tot a ≤ tot b)
    (heq : ∀ i, outVal (tot a) (a i) (B i) = outVal (tot b) (b i) (C i))
    (i : ι) (hi : a i ≠ b i) :
    3 ≤ a i ∧ 3 ≤ b i ∧ 3*max (a i) (b i) < 5*min (a i) (b i) ∧
    (a i < b i → 2*b i < 3*a i) := by
  rcases lt_or_gt_of_ne hi with hu|hd
  · obtain ⟨h3,h4,_⟩ := raised_side (h.valid i) hu h.valid.pos_tot hDE
      (h.nonneg i) (k.upper i) (heq i)
    omega
  · obtain ⟨j,hj⟩ := some_rising h.valid k.valid hDE (fun e => hi (congrFun e i))
    have hsm := (raised_side (h.valid j) hj h.valid.pos_tot hDE
      (h.nonneg j) (k.upper j) (heq j)).2.2.1
    have hk := k.valid i
    have hf : ¬ (5*b i ≤ 3*a i ∨ b i = 2) := by
      intro bad
      obtain ⟨hs,ht⟩ := lowered_side hk hd h.valid.pos_tot hDE hsm
        (h.upper i) (k.nonneg i) (heq i) bad
      have hρ := (le_div_iff₀ k.valid.pos_tot).mp (lower_ratio h k hDE heq hs i ht)
      nlinarith [sq_le_sq₀ (by have := k.valid.pos_tot; positivity :
        0 ≤ 47/72*(3/2)*tot b) h.valid.pos_tot.le |>.mpr hρ, sq_nonneg (tot b)]
    omega

end DivisorProfiles

namespace DivisorProfiles
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a b : ι → ℕ} {B C : ι → ℝ}

set_option maxHeartbeats 1600000 in
theorem sum_ratios (ha : Valid a) (hb : Valid b) (h : tot a ≤ tot b) :
    0 ≤ ∑ i, ((b i:ℝ)/a i-1) := by
  have hp : ∀ i, 0 < (b i:ℝ)/a i := fun i => div_pos (hb.pos i) (ha.pos i)
  calc
    _ ≤ Real.log (tot b / tot a) :=
      Real.log_nonneg ((one_le_div ha.pos_tot).mpr h)
    _ = ∑ i, Real.log ((b i:ℝ)/a i) := by
      rw [← product_ratio hb ha, Real.log_prod (fun i _ => (hp i).ne')]
    _ ≤ _ := sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hp i)

noncomputable def price (a b : ℕ) : ℝ :=
  loss (min a b) (max a b)*(((b:ℝ)-a)/(max a b : ℕ))^2

noncomputable def residual (a b : ℕ) (B C d : ℝ) : ℝ :=
  (C-B-d*((b:ℝ)-a))/(max a b : ℕ)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
theorem box_separation (h : Bounds a B) (k : Bounds b C)
    (hDE : tot a ≤ tot b) (hne : a ≠ b)
    (heq : ∀ i, outVal (tot a) (a i) (B i) = outVal (tot b) (b i) (C i))
    (d : ι → ℝ) (hd : ∀ i, d i ≤ 431/1000) :
    ∑ i, price (a i) (b i) < ∑ i, (residual (a i) (b i) (B i) (C i) (d i))^2 := by
  let c := 4*drift (tot a) (tot b)*(256/1000)
  have hc : 0 ≤ c := by
    have hp := h.valid.pos_tot
    have hz : 0 ≤ tot b ^ 2 - tot a ^ 2 := sub_nonneg.mpr (by gcongr)
    unfold c drift
    positivity
  have H : ∀ i, a i ≠ b i →
      price (a i) (b i) + c*((b i:ℝ)/a i-1) <
        (residual (a i) (b i) (B i) (C i) (d i))^2 := by
    intro i hi
    obtain ⟨h1,h2,h3,h4⟩ := side_control h k hDE heq i hi
    exact local_comparison h1 h2 hi h3 h4 (h.valid.le_tot i) (k.valid.le_tot i) hDE
      (h.upper i) (k.upper i) (h.nonneg i) (k.nonneg i) (hd i) (heq i)
  calc
    _ ≤ ∑ i, (price (a i) (b i) + c*((b i:ℝ)/a i-1)) := by
      rw [sum_add_distrib, ← mul_sum]
      exact le_add_of_nonneg_right (mul_nonneg hc (sum_ratios h.valid k.valid hDE))
    _ < _ := by
      apply sum_lt_sum
      · intro i _
        by_cases hi : a i = b i
        · rw [← hi, div_self (h.valid.pos i).ne']
          simp only [price, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero, add_zero]
          exact sq_nonneg _
        exact (H i hi).le
      · obtain ⟨j,hj⟩ := some_rising h.valid k.valid hDE hne
        exact ⟨j, mem_univ _, H j hj.ne⟩

end DivisorProfiles

/-! ## Finite averages and moments in an integer box -/

namespace DivisorProfiles
open Finset

variable {α β : Type} {s : Finset α} {f g : α → ℝ}

noncomputable def av (s : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ s, f x) / s.card

theorem av_congr {s : Finset α} {f g : α → ℝ} (h : ∀ x ∈ s, f x = g x) :
    av s f = av s g := by unfold av; rw [sum_congr rfl h]

theorem av_le (h : ∀ x ∈ s, f x ≤ g x) : av s f ≤ av s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem av_nonneg (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ av s f :=
  div_nonneg (sum_nonneg h) (by positivity)

set_option maxHeartbeats 1600000 in
theorem av_const {s : Finset α} (hs : s.Nonempty) (v : ℝ) : av s (fun _ => v) = v := by
  have h : 0 < s.card := card_pos.mpr hs
  unfold av
  rw [sum_const, nsmul_eq_mul]
  field_simp

theorem av_upper {c : ℝ} (hs : s.Nonempty) (h : ∀ x ∈ s, f x ≤ c) : av s f ≤ c :=
  (av_le (g := fun _ => c) h).trans_eq (av_const hs _)

theorem av_lower {c : ℝ} (hs : s.Nonempty) (h : ∀ x ∈ s, c ≤ f x) : c ≤ av s f :=
  (av_const hs _).symm.trans_le (av_le h)

theorem av_add (s : Finset α) (f g : α → ℝ) :
    av s (fun x => f x + g x) = av s f + av s g := by
  simp only [av, sum_add_distrib, add_div]

theorem av_sub (s : Finset α) (f g : α → ℝ) :
    av s (fun x => f x - g x) = av s f - av s g := by
  simp only [av, sum_sub_distrib, sub_div]

theorem av_mul (s : Finset α) (c : ℝ) (f : α → ℝ) :
    av s (fun x => c * f x) = c * av s f := by
  simp only [av, ← mul_sum, mul_div_assoc]

theorem av_mul' (s : Finset α) (f : α → ℝ) (c : ℝ) :
    av s (fun x => f x * c) = av s f * c := by
  simp only [av, ← sum_mul, div_mul_eq_mul_div]

theorem av_div (s : Finset α) (f : α → ℝ) (c : ℝ) :
    av s (fun x => f x / c) = av s f / c := by
  simp only [div_eq_mul_inv, av_mul']

theorem av_sum (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    av s (fun x => ∑ y ∈ t, f x y) = ∑ y ∈ t, av s (fun x => f x y) := by
  simp only [av, div_eq_mul_inv, ← sum_mul]; rw [sum_comm]

theorem av_comm (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    av s (fun x => av t (f x)) = av t (fun y => av s fun x => f x y) := by
  simp only [av, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, mul_right_comm]

theorem av_CS (s : Finset α) (f g : α → ℝ) :
    av s (fun x => f x * g x) ^ 2 ≤ av s (fun x => f x ^ 2) * av s (fun x => g x ^ 2) := by
  unfold av
  rw [div_pow, div_mul_div_comm, sq (s.card : ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq s f g) (by positivity)

noncomputable def pairAv (s : Finset α) (f : α → α → ℝ) : ℝ :=
  av s fun x => av s (f x)

theorem pair_congr {f g : α → α → ℝ} (h : ∀ x ∈ s, ∀ y ∈ s, f x y = g x y) :
    pairAv s f = pairAv s g := av_congr fun x hx => av_congr (h x hx)

theorem pair_le {f g : α → α → ℝ} (h : ∀ x ∈ s, ∀ y ∈ s, f x y ≤ g x y) :
    pairAv s f ≤ pairAv s g := av_le fun x hx => av_le (h x hx)

theorem pair_add (s : Finset α) (f g : α → α → ℝ) :
    pairAv s (fun x y => f x y + g x y) = pairAv s f + pairAv s g := by
  simp only [pairAv, av_add]

theorem pair_sub (s : Finset α) (f g : α → α → ℝ) :
    pairAv s (fun x y => f x y - g x y) = pairAv s f - pairAv s g := by
  simp only [pairAv, av_sub]

theorem pair_mul (s : Finset α) (c : ℝ) (f : α → α → ℝ) :
    pairAv s (fun x y => c * f x y) = c * pairAv s f := by
  simp only [pairAv, av_mul]

theorem pair_mul' (s : Finset α) (f : α → α → ℝ) (c : ℝ) :
    pairAv s (fun x y => f x y * c) = pairAv s f * c := by
  simp only [pairAv, av_mul']

theorem pair_div (s : Finset α) (f : α → α → ℝ) (c : ℝ) :
    pairAv s (fun x y => f x y / c) = pairAv s f / c := by
  simp only [pairAv, av_div]

theorem pair_sum (s : Finset α) (t : Finset β) (f : α → α → β → ℝ) :
    pairAv s (fun x y => ∑ i ∈ t, f x y i) = ∑ i ∈ t, pairAv s (fun x y => f x y i) := by
  simp only [pairAv, av_sum]

theorem pair_swap (s : Finset α) (f : α → α → ℝ) :
    pairAv s f = pairAv s (fun x y => f y x) := av_comm s s f

end DivisorProfiles

namespace DivisorProfiles
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def box (r : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun i => range (r i)

def rest (r : ι → ℕ) (j : ι) := Function.update r j 1

lemma mem_box {x r : ι → ℕ} : x ∈ box r ↔ ∀ i, x i < r i := by
  simp [box, Fintype.mem_piFinset]

lemma card_box (r : ι → ℕ) : ((box r).card:ℝ) = tot r := by
  rw [box, Fintype.card_piFinset]
  simp [tot]

lemma box_pos {r : ι → ℕ} (h : ∀ i, 0 < r i) : (box r).Nonempty :=
  ⟨fun _ => 0, mem_box.mpr h⟩

lemma Valid.box_ne {r : ι → ℕ} (h : Valid r) : (box r).Nonempty :=
  box_pos fun i => by have := h i; omega

set_option maxHeartbeats 1600000 in
lemma mem_rest {x r : ι → ℕ} {j : ι} :
    x ∈ box (rest r j) ↔ x j = 0 ∧ ∀ i, i ≠ j → x i < r i := by
  rw [mem_box]
  constructor
  · intro h
    refine ⟨by simpa [rest] using h j, fun i hi => ?_⟩
    simpa [rest,Function.update_of_ne hi] using h i
  · rintro ⟨e,g⟩ i
    by_cases h : i = j
    · simp [h, rest, e]
    simpa [rest,Function.update_of_ne h] using g i h

set_option maxHeartbeats 1600000 in
lemma box_split_aux {r : ι → ℕ} (j : ι) (f : (ι → ℕ) → ℝ) :
    ∑ x ∈ box r, f x =
      ∑ x ∈ box (rest r j), ∑ k ∈ range (r j), f (Function.update x j k) := by
  rw [← sum_product']
  refine sum_bij' (fun x _ => (Function.update x j 0, x j))
    (fun p _ => Function.update p.1 j p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have h := mem_box.mp hx
    refine mem_product.mpr ⟨mem_rest.mpr ⟨by simp, fun i hi => ?_⟩, mem_range.mpr (h j)⟩
    simpa [Function.update_of_ne hi] using h i
  · rintro ⟨x,k⟩ hp
    obtain ⟨hx,hk⟩ := mem_product.mp hp
    apply mem_box.mpr
    intro i
    by_cases hi : i=j
    · simpa [hi] using mem_range.mp hk
    simpa [Function.update_of_ne hi] using (mem_rest.mp hx).2 i hi
  · intro x _
    simp
  · rintro ⟨x,k⟩ hp
    have e := (mem_rest.mp (mem_product.mp hp).1).1
    simp [← e]
  · intro x _
    simp

set_option maxHeartbeats 1600000 in
theorem box_split (r : ι → ℕ) (j : ι) (f : (ι → ℕ) → ℝ) :
    av (box r) f =
      av (box (rest r j)) (fun x => av (range (r j)) (fun k => f (Function.update x j k))) := by
  have e := box_split_aux (r := r) j (fun _ => 1)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at e
  unfold av
  rw [box_split_aux j, e, card_range]
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv, mul_assoc]
  ring

set_option maxHeartbeats 1600000 in
theorem pair_split (r : ι → ℕ) (j : ι) (f : (ι → ℕ) → (ι → ℕ) → ℝ) :
    pairAv (box r) f =
      pairAv (box (rest r j)) fun x y =>
        pairAv (range (r j)) fun k l => f (Function.update x j k) (Function.update y j l) := by
  unfold pairAv
  rw [box_split r j]
  apply av_congr
  intro x _
  simp only [box_split r j]
  rw [av_comm]

end DivisorProfiles

namespace DivisorProfiles
open Finset

theorem sum_first (n : ℕ) :
    ∑ k ∈ range n, (k:ℝ) = (n:ℝ)*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_second (n : ℕ) :
    ∑ k ∈ range n, (k:ℝ)^2 = (n:ℝ)*(n-1)*(2*n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma center_sum (n : ℕ) :
    ∑ k ∈ range n, ((k:ℝ)-(n-1)/2) = 0 := by
  rw [sum_sub_distrib, sum_const, sum_first, card_range, nsmul_eq_mul]
  ring

lemma center_square (n : ℕ) :
    ∑ k ∈ range n, ((k:ℝ)-(n-1)/2)^2 = (n:ℝ)*(n^2-1)/12 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_first,sum_second,sum_const,card_range,nsmul_eq_mul]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ι → ℕ}

noncomputable def cen (r x : ι → ℕ) (i : ι) : ℝ := x i - ((r i:ℝ)-1)/2

lemma rest_ne (hr : Valid r) (j : ι) : (box (rest r j)).Nonempty := by
  apply box_pos
  intro i
  by_cases h : i=j
  · simp [h,rest]
  simpa [rest,Function.update_of_ne h] using (show 0 < r i by have := hr i; omega)

set_option maxHeartbeats 1600000 in
lemma mean_coord (hr : Valid r) (j : ι) :
    av (box r) (fun x => (x j:ℝ)) = (r j - 1)/2 := by
  rw [box_split r j]
  simp only [Function.update_self, av_const (rest_ne hr j)]
  have hp := hr.pos j
  rw [av, sum_first, card_range]
  field_simp

set_option maxHeartbeats 1600000 in
lemma cen_diag (hr : Valid r) (j : ι) :
    av (box r) (fun x => cen r x j * cen r x j) = ((r j:ℝ)^2-1)/12 := by
  rw [box_split r j]
  simp only [cen,Function.update_self, ← sq, av_const (rest_ne hr j)]
  have hp := hr.pos j
  rw [av, center_square, card_range]
  field_simp

set_option maxHeartbeats 1600000 in
lemma cen_off (hr : Valid r) {i j : ι} (h : j ≠ i) :
    av (box r) (fun x => cen r x i * cen r x j) = 0 := by
  rw [box_split r i]
  simp only [cen,Function.update_self, Function.update_of_ne h,av_mul']
  have hz : av (range (r i)) (fun k => (k:ℝ)-(r i-1)/2) = 0 := by
    rw [av, center_sum, zero_div]
  simp only [hz, zero_mul, av_const (rest_ne hr i)]

noncomputable def linearStat (r : ι → ℕ) (v : ι → ℝ) (x : ι → ℕ) : ℝ :=
  ∑ i, v i * cen r x i

set_option maxHeartbeats 1600000 in
lemma stat_coord (hr : Valid r) (v : ι → ℝ) (i : ι) :
    av (box r) (fun x => cen r x i * linearStat r v x) = v i * (((r i:ℝ)^2-1)/12) := by
  simp only [linearStat, mul_sum, av_sum]
  rw [sum_eq_single i]
  · simp_rw [mul_left_comm (cen r _ i) (v i), av_mul, cen_diag hr]
  · intro j _ h
    simp_rw [mul_left_comm (cen r _ i) (v j), av_mul, cen_off hr h, mul_zero]
  · simp

set_option maxHeartbeats 1600000 in
theorem stat_sq (hr : Valid r) (v : ι → ℝ) :
    av (box r) (fun x => linearStat r v x ^ 2) =
      ∑ i, v i ^ 2 * (((r i:ℝ)^2-1)/12) := by
  calc
    _ = av (box r) (fun x => ∑ i, v i * (cen r x i * linearStat r v x)) := by
      apply av_congr
      intro x _
      simp only [← mul_assoc, ← sum_mul, linearStat, sq]
    _ = _ := by simp only [av_sum,av_mul,stat_coord hr]; apply sum_congr rfl; intros; ring

end DivisorProfiles

/-! ## The rank projection bound -/

namespace DivisorProfiles
open Finset

noncomputable def sg (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

lemma sg_neg (x : ℝ) : sg (-x) = -sg x := by
  unfold sg; split_ifs <;> first | norm_num1; done | linarith

lemma sg_rev (x y : ℝ) : sg (y-x) = -sg (x-y) := by rw [← sg_neg, neg_sub]

lemma sg_three (x y z : ℝ) :
    sg (x-y)*sg (x-z) + sg (y-x)*sg (y-z) + sg (z-x)*sg (z-y) ≤ 1 := by
  rw [sg_rev x y, sg_rev x z, sg_rev y z]
  unfold sg; split_ifs <;> norm_num <;> linarith

variable {α : Type}

noncomputable def rankMean (s : Finset α) (u : α → ℝ) (x : α) :=
  av s fun y => sg (u x - u y)

set_option maxHeartbeats 1600000 in
lemma rank_bound (s : Finset α) (hs : s.Nonempty) (u : α → ℝ) :
    av s (fun x => rankMean s u x ^ 2) ≤ 1/3 := by
  let t := fun x y z => sg (u x-u y)*sg (u x-u z)
  have h : av s (fun x => av s (fun y => av s (fun z =>
      t x y z + t y x z + t z x y))) ≤ 1 :=
    av_upper hs fun x _ => av_upper hs fun y _ => av_upper hs fun z _ =>
      sg_three (u x) (u y) (u z)
  have a : av s (fun x => av s (fun y => av s (fun z => t y x z))) =
      av s (fun x => av s (fun y => av s (fun z => t x y z))) := av_comm _ _ _
  have b : av s (fun x => av s (fun y => av s (fun z => t z x y))) =
      av s (fun x => av s (fun y => av s (fun z => t y x z))) := by
    apply av_congr; intro x _; rw [av_comm]
  simp only [av_add, b, a] at h
  have c : av s (fun x => av s (fun y => av s (fun z => t x y z))) =
      av s (fun x => rankMean s u x ^ 2) := by
    apply av_congr; intro x _
    unfold t rankMean
    simp only [av_mul, av_mul',sq]
  rw [c] at h
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ι → ℕ}

noncomputable def score (w : ι → ℝ) (x : ι → ℕ) := ∑ i, w i * (x i:ℝ)

structure Good (w : ι → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  inj : Function.Injective (score w)

noncomputable def bias (w : ι → ℝ) (r : ι → ℕ) (i : ι) : ℝ :=
  pairAv (box r) fun x y => ((x i:ℝ)-y i)*sg (score w x-score w y)

set_option maxHeartbeats 1600000 in
lemma bias_rank (w : ι → ℝ) (r : ι → ℕ) (i : ι) :
    bias w r i = 2 * av (box r) (fun x => cen r x i * rankMean (box r) (score w) x) := by
  let f := fun x y => cen r x i * sg (score w x-score w y)
  have h : bias w r i = pairAv (box r) f + pairAv (box r) (fun x y => f y x) := by
    rw [← pair_add]
    apply pair_congr; intro x _ y _
    unfold f cen
    rw [sg_rev (score w x) (score w y)]
    ring
  rw [← pair_swap (box r) f] at h
  rw [two_mul]
  simpa only [f,pairAv,av_mul,rankMean] using h

lemma valid_sq {k : ℕ} (hk : 2 ≤ k) : 0 < (k:ℝ)^2-1 := by
  have : (2:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

set_option maxHeartbeats 1600000 in
theorem bias_energy (w : ι → ℝ) (hr : Valid r) :
    ∑ i, 9 * bias w r i ^ 2 / ((r i:ℝ)^2-1) ≤ 1 := by
  let v := fun i => bias w r i / ((r i:ℝ)^2-1)
  let S := ∑ i, 9 * bias w r i ^ 2 / ((r i:ℝ)^2-1)
  let R := rankMean (box r) (score w)
  have h : av (box r) (fun x => linearStat r v x * R x) = S/18 := by
    simp only [linearStat,sum_mul,mul_assoc,av_sum,av_mul]
    unfold S
    rw [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl; intro i _
    unfold v R
    rw [bias_rank]
    ring
  have g : av (box r) (fun x => linearStat r v x ^ 2) = S/108 := by
    rw [stat_sq hr]
    unfold S
    rw [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl; intro i _
    have hp := valid_sq (hr i)
    unfold v
    field_simp
    <;> ring
  have hb := (av_CS (box r) (linearStat r v) R).trans
    (mul_le_mul_of_nonneg_left (rank_bound _ hr.box_ne (score w))
      (av_nonneg fun _ _ => sq_nonneg _))
  rw [h,g] at hb
  change S ≤ 1
  nlinarith [sq_nonneg (S-1)]

end DivisorProfiles

/-! ## Averaging one coordinate -/

namespace DivisorProfiles
open Finset

set_option maxHeartbeats 1600000 in
lemma strict_sum (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ range n, ∑ l ∈ range n, if l < k then f k l else 0) =
      ∑ d ∈ range n, ∑ l ∈ range (n-(d+1)), f (l+(d+1)) l := by
  rw [← sum_product', ← sum_filter, sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1-p.2-1,p.2⟩)
    (fun q _ => (q.2+(q.1+1),q.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k,l⟩ h
    simp only [mem_filter,mem_product,mem_range] at h
    simp only [mem_sigma,mem_range]
    omega
  · rintro ⟨d,l⟩ h
    simp only [mem_sigma,mem_range] at h
    simp only [mem_filter,mem_product,mem_range]
    omega
  · rintro ⟨k,l⟩ h
    simp only [mem_filter,mem_product,mem_range] at h
    exact Prod.ext (show l+(k-l-1+1) = k by omega) rfl
  · rintro ⟨d,l⟩ _
    have e : l+(d+1)-l-1=d := by omega
    simp only [e]
  · rintro ⟨k,l⟩ h
    simp only [mem_filter,mem_product,mem_range] at h
    change f k l = f (l+(k-l-1+1)) l
    congr 1; omega

set_option maxHeartbeats 1600000 in
theorem triangle_sum (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ range n, ∑ l ∈ range n, f k l) =
      (∑ k ∈ range n, f k k) +
        ∑ d ∈ range n, ∑ l ∈ range (n-(d+1)), (f (l+(d+1)) l + f l (l+(d+1))) := by
  simp only [sum_add_distrib]
  rw [← strict_sum n f, ← strict_sum n (fun x y => f y x)]
  rw [sum_comm (s := range n) (t := range n) (f := fun x y => if y < x then f y x else 0)]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have e : f k k = ∑ l ∈ range n, if l = k then f k l else 0 := by simp [hk]
  rw [e, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rcases lt_trichotomy k l with h|h|h
  · simp [h, not_lt.mpr h.le, h.ne']
  · simp [h]
  · simp [h,not_lt.mpr h.le,h.ne]

lemma pair_digits (n : ℕ) (f : ℕ → ℕ → ℝ) :
    pairAv (range n) f = ((∑ k ∈ range n, ∑ l ∈ range n, f k l) / (n:ℝ)^2) := by
  simp only [pairAv,av,card_range,div_eq_mul_inv,← sum_mul, mul_assoc, sq,mul_inv]

set_option maxHeartbeats 1600000 in
lemma triangular (n : ℕ) (f : ℝ → ℝ) :
    pairAv (range n) (fun k l => f ((k:ℝ)-l)) =
      ((n:ℝ) * f 0 + ∑ d ∈ range n, ((n:ℝ)-(d+1))*(f (d+1)+f (-(d+1)))) / (n:ℝ)^2 := by
  rw [pair_digits,triangle_sum]
  simp only [sub_self,sum_const,card_range,nsmul_eq_mul]
  congr 2
  apply sum_congr rfl
  intro d hd
  have e := mem_range.mp hd
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_left, sub_add_cancel_left,
     sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (show d+1 ≤ n by omega)]
  <;> ring

end DivisorProfiles

namespace DivisorProfiles
open Finset

noncomputable def tailMass (n l : ℕ) : ℝ :=
  if l ≤ n then ((n:ℝ)-l)*(n-l-1)/(n:ℝ)^2 else 0

noncomputable def gain (n l : ℕ) : ℝ :=
  if l ≤ n then ((n:ℝ)-l)*(n-l-1)*(n+2*(l:ℝ)+1)/(3*(n:ℝ)^2) else 0

noncomputable def jump (m l : ℕ) : ℝ := tailMass (m+1) l - tailMass m l

lemma gain_end {n l : ℕ} (h : n ≤ l) : gain n l = 0 := by
  rcases h.eq_or_lt with e|e
  · simp [gain,e]
  simp [gain,not_le.mpr e]

lemma tail_end {n l : ℕ} (h : n ≤ l) : tailMass n l = 0 := by
  rcases h.eq_or_lt with e|e
  · simp [tailMass,e]
  simp [tailMass,not_le.mpr e]

set_option maxHeartbeats 1600000 in
lemma weights_tail (n l : ℕ) :
    (∑ d ∈ range n, if l ≤ d then ((n:ℝ)-(d+1))*2 else 0) / (n:ℝ)^2 = tailMass n l := by
  by_cases h : l ≤ n
  · rw [tailMass,if_pos h, ← sum_filter]
    have e : (range n).filter (fun d => l ≤ d) = Ico l n := by ext; simp [and_comm]
    rw [e, sum_Ico_eq_sub _ h]
    simp only [← sum_mul,sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_first]
    ring
  · have : ∀ d ∈ range n, ¬ l ≤ d := fun d hd => by have := mem_range.mp hd; omega
    rw [tail_end (by omega : n ≤ l),sum_eq_zero (fun d hd => if_neg (this d hd)),zero_div]

set_option maxHeartbeats 1600000 in
lemma weights_first (n l : ℕ) :
    (∑ d ∈ range n, if l ≤ d then ((n:ℝ)-(d+1))*(2*(d+1)) else 0) / (n:ℝ)^2 = gain n l := by
  by_cases h : l ≤ n
  · rw [gain,if_pos h, ← sum_filter]
    have e : (range n).filter (fun d => l ≤ d) = Ico l n := by ext; simp [and_comm]
    rw [e, sum_Ico_eq_sub _ h]
    have q (d : ℕ) : ((n:ℝ)-(d+1))*(2*(d+1)) = 2*n-2+(2*n-4)*d-2*(d:ℝ)^2 := by ring
    simp only [q,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
      sum_first,sum_second]
    ring
  · have : ∀ d ∈ range n, ¬ l ≤ d := fun d hd => by have := mem_range.mp hd; omega
    rw [gain_end (by omega : n ≤ l),sum_eq_zero (fun d hd => if_neg (this d hd)),zero_div]

def Clean (u : ℝ) := ∀ k : ℕ, 0 < k → |u| ≠ (k:ℝ)

lemma sg_mul_pos {a : ℝ} (ha : 0 < a) (z : ℝ) : sg (a*z) = sg z := by
  simp [sg,mul_pos_iff_of_pos_left ha, show a*z < 0 ↔ z < 0 by constructor <;> intro h <;> nlinarith]

set_option maxHeartbeats 1600000 in
lemma sg_digits {u : ℝ} (hu : Clean u) (d : ℕ) :
    sg (u+(d+1)) + sg (u+ -(d+1)) =
      (if ⌊|u|⌋₊ ≤ d then 0 else 2*sg u) ∧
    ((d:ℝ)+1)*sg (u+(d+1)) + (-(d+1))*sg (u+ -(d+1)) =
      (if ⌊|u|⌋₊ ≤ d then 2*((d:ℝ)+1) else 0) := by
  have hn := hu (d+1) (by omega)
  push_cast at hn
  have hd : 0 < (d:ℝ)+1 := by positivity
  by_cases h : ⌊|u|⌋₊ ≤ d
  · have H : |u| < (d:ℝ)+1 := by
      exact lt_of_lt_of_le (Nat.lt_floor_add_one _) (by gcongr)
    obtain ⟨h1,h2⟩ := abs_lt.mp H
    rw [if_pos h,if_pos h]
    simp only [sg,if_pos (show 0 < u+(d+1) by linarith),
      if_neg (show ¬0 < u+ -(d+1) by linarith),if_pos (show u+ -(d+1) < 0 by linarith)]
    constructor <;> ring
  · have H : (d:ℝ)+1 < |u| := lt_of_le_of_ne (by
      have H' : d+1 ≤ ⌊|u|⌋₊ := by omega
      exact le_trans (by exact_mod_cast H') (Nat.floor_le (abs_nonneg u))) (Ne.symm hn)
    rw [if_neg h,if_neg h]
    rcases lt_abs.mp H with hp|hp
    · simp only [sg,if_pos (show 0 < u+(d+1) by linarith),
        if_pos (show 0 < u+ -(d+1) by linarith),if_pos (show 0 < u by linarith)]
      constructor <;> ring
    · have aux : ∀ z, z < 0 → sg z = -1 := fun z hz => by simp [sg,hz,hz.not_gt]
      rw [aux _ (by linarith),aux _ (by linarith),aux _ (by linarith)]
      constructor <;> ring

end DivisorProfiles

namespace DivisorProfiles
open Finset

set_option maxHeartbeats 1600000 in
lemma digit_gain {u : ℝ} (hu : Clean u) (n : ℕ) :
    pairAv (range n) (fun k l => ((k:ℝ)-l)*sg (u+((k:ℝ)-l))) = gain n ⌊|u|⌋₊ := by
  rw [triangular n (fun z => z*sg (u+z)), ← weights_first]
  simp only [zero_mul, mul_zero, zero_add]
  congr 1
  apply sum_congr rfl
  intro d _
  rw [(sg_digits hu d).2]
  split <;> simp

set_option maxHeartbeats 1600000 in
lemma digit_mean {u : ℝ} (hu : Clean u) {n : ℕ} (hn : 0 < n) :
    pairAv (range n) (fun k l => sg (u+((k:ℝ)-l))) =
      sg u * (1-tailMass n ⌊|u|⌋₊) := by
  have hp : (range n).Nonempty := nonempty_range_iff.mpr hn.ne'
  have e := triangular n (fun z => sg u - sg (u+z))
  rw [pair_sub] at e
  have ec : pairAv (range n) (fun _ _ => sg u) = sg u := by simp [pairAv,av_const hp]
  rw [ec] at e
  have hh : sg u - pairAv (range n) (fun k l => sg (u+((k:ℝ)-l))) = sg u*tailMass n ⌊|u|⌋₊ := by
    rw [e, ← weights_tail, ← mul_div_assoc, mul_sum]
    simp only [add_zero,sub_self,mul_zero,zero_add]
    congr 1
    apply sum_congr rfl
    intro d _
    have hd := (sg_digits hu d).1
    split <;> rename_i h
    · rw [if_pos h] at hd
      linear_combination -((n:ℝ)-(d+1))*hd
    · rw [if_neg h] at hd
      linear_combination -((n:ℝ)-(d+1))*hd
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {r : ι → ℕ}

set_option maxHeartbeats 1600000 in
lemma score_edit (w : ι → ℝ) (x : ι → ℕ) (j : ι) (k : ℕ) (h : x j = 0) :
    score w (Function.update x j k) = score w x + w j*k := by
  unfold score
  rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ (fun i => w i * (x i:ℝ)) (mem_univ j)]
  simp only [Function.update_self,h,Nat.cast_zero,mul_zero,add_zero]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (mem_erase.mp hi).1]

noncomputable def sep (w : ι → ℝ) (j : ι) (x y : ι → ℕ) :=
  (score w x-score w y)/w j

set_option maxHeartbeats 1600000 in
lemma clean_aux (hw : Good w) {x y : ι → ℕ} {j : ι}
    (hx : x j = 0) (hy : y j = 0) {k : ℕ} (hk : 0 < k) : sep w j x y ≠ k := by
  intro e
  have h := (div_eq_iff (hw.pos j).ne').mp e
  have he : x = Function.update y j k := hw.inj (by rw [score_edit w y j k hy]; linarith)
  have hz := congrFun he j
  simp [hx] at hz; omega

set_option maxHeartbeats 1600000 in
lemma sep_clean (hw : Good w) {x y : ι → ℕ} {j : ι}
    (hx : x j = 0) (hy : y j = 0) : Clean (sep w j x y) := by
  intro k hk
  rcases le_total 0 (sep w j x y) with h|h
  · rw [abs_of_nonneg h]; exact clean_aux hw hx hy hk
  · rw [abs_of_nonpos h, show -sep w j x y = sep w j y x by unfold sep; ring]
    exact clean_aux hw hy hx hk

set_option maxHeartbeats 1600000 in
lemma score_sign (hw : Good w) {x y : ι → ℕ} {j : ι}
    (hx : x j = 0) (hy : y j = 0) (k l : ℕ) :
    sg (score w (Function.update x j k)-score w (Function.update y j l)) =
      sg (sep w j x y+((k:ℝ)-l)) := by
  rw [score_edit w x j k hx,score_edit w y j l hy,← sg_mul_pos (hw.pos j) (sep w j x y+_)]
  congr 1
  have hp := hw.pos j
  unfold sep
  field_simp
  <;> ring

set_option maxHeartbeats 1600000 in
lemma bias_self (hw : Good w) (r : ι → ℕ) (j : ι) :
    bias w r j = pairAv (box (rest r j)) fun x y => gain (r j) ⌊|sep w j x y|⌋₊ := by
  rw [bias,pair_split r j]
  apply pair_congr
  intro x hx y hy
  have h := (mem_rest.mp hx).1
  have g := (mem_rest.mp hy).1
  simp only [Function.update_self,score_sign hw h g]
  exact digit_gain (sep_clean hw h g) _

set_option maxHeartbeats 1600000 in
lemma bias_other (hw : Good w) (hr : Valid r) {i j : ι} (hi : i ≠ j) :
    bias w r i = pairAv (box (rest r j)) fun x y =>
      ((x i:ℝ)-y i)*(sg (sep w j x y)*(1-tailMass (r j) ⌊|sep w j x y|⌋₊)) := by
  rw [bias,pair_split r j]
  apply pair_congr
  intro x hx y hy
  have h := (mem_rest.mp hx).1
  have g := (mem_rest.mp hy).1
  simp only [Function.update_of_ne hi,score_sign hw h g]
  rw [pair_mul,digit_mean (sep_clean hw h g) (by have := hr j; omega : 0 < r j)]

end DivisorProfiles

namespace DivisorProfiles
open Finset

lemma gain_pos (n l : ℕ) : 0 ≤ gain n l := by
  by_cases h : n ≤ l
  · rw [gain_end h]
  rw [gain, if_pos (by omega : l ≤ n)]
  have q : (l:ℝ)+1 ≤ n := by exact_mod_cast (show l+1 ≤ n by omega)
  have a : 0 ≤ (n:ℝ)-l := by linarith
  have b : 0 ≤ (n:ℝ)-l-1 := by linarith
  positivity

set_option maxHeartbeats 1600000 in
lemma gain_upper {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    gain n l ≤ (n:ℝ)-1-unitFloor n := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : n ≤ l
  · rw [gain_end h,unitFloor]
    field_simp
    nlinarith
  rw [gain,if_pos (by omega : l ≤ n),unitFloor]
  have hh : (l:ℝ)+1 ≤ n := by exact_mod_cast (show l+1 ≤ n by omega)
  field_simp
  have hz : 0 ≤ (l:ℝ)*(l+1)*(3*n-2*(l:ℝ)-1) :=
    mul_nonneg (by positivity) (by linarith)
  linarith only [hz]

set_option maxHeartbeats 1600000 in
lemma gain_change {m : ℕ} (hm : 3 ≤ m) (l : ℕ) :
    gain (m+1) l - gain m l ≤ 431/1000 := by
  by_cases h : m < l
  · rw [gain_end h, gain_end h.le]; norm_num
  rw [gain, gain, if_pos (by omega : l ≤ m+1), if_pos (by omega : l ≤ m)]
  rcases (show (∃ x : ℕ, m=x+3 ∧ l=0) ∨
      (∃ x y : ℕ, m=2*x+3+y ∧ l=x+1) ∨
      (∃ x y : ℕ, m=2*x+3 ∧ l=x+y+2) ∨
      (∃ x y : ℕ, m=2*x+4 ∧ l=x+y+2) from by
    by_cases hl : l=0
    · exact .inl ⟨m-3, by omega,hl⟩
    by_cases hh : 2*l < m
    · exact .inr (.inl ⟨l-1,m-2*l-1,by omega,by omega⟩)
    by_cases he : m%2=1
    · exact .inr (.inr (.inl ⟨m/2-1,l-m/2-1,by omega,by omega⟩))
    exact .inr (.inr (.inr ⟨m/2-2,l-m/2,by omega,by omega⟩))) with
    ⟨x,rfl,rfl⟩ | ⟨x,y,rfl,rfl⟩ | ⟨x,y,rfl,rfl⟩ | ⟨x,y,rfl,rfl⟩
  all_goals
    push_cast
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {r : ι → ℕ}

set_option maxHeartbeats 1600000 in
theorem bias_bounds (hw : Good w) (hr : Valid r) : Bounds r (bias w r) := by
  refine ⟨hr, ?_, ?_, bias_energy w hr⟩
  · intro i
    rw [bias_self hw]
    exact av_nonneg fun _ _ => av_nonneg fun _ _ => gain_pos _ _
  intro i
  rw [bias_self hw, le_sub_comm]
  exact av_upper (rest_ne hr i) fun _ _ =>
    av_upper (rest_ne hr i) fun _ _ => gain_upper (hr i) _

def edit (r : ι → ℕ) (j : ι) (n : ℕ) := Function.update r j n

@[simp] lemma edit_self (r : ι → ℕ) (j : ι) (n : ℕ) : edit r j n j = n := by simp [edit]

lemma edit_ne (r : ι → ℕ) {i j : ι} (hi : i ≠ j) (n : ℕ) : edit r j n i = r i :=
  Function.update_of_ne hi _ _

lemma Valid.edit_valid (hr : Valid r) (j : ι) {n : ℕ} (hn : 2 ≤ n) : Valid (edit r j n) := by
  intro i
  by_cases hi : i=j
  · simpa [hi] using hn
  rw [edit_ne r hi]
  exact hr i

@[simp] lemma rest_edit (r : ι → ℕ) (j : ι) (n : ℕ) : rest (edit r j n) j = rest r j := by
  simp [rest,edit]

noncomputable def delta (w : ι → ℝ) (r : ι → ℕ) (j : ι) (m : ℕ) (i : ι) :=
  bias w (edit r j (m+1)) i - bias w (edit r j m) i

theorem delta_diag (hw : Good w) (hr : Valid r) (j : ι) {m : ℕ} (hm : 3 ≤ m) :
    delta w r j m j ≤ 431/1000 := by
  simp only [delta,bias_self hw,rest_edit, edit_self, ← pair_sub]
  exact av_upper (rest_ne hr j) fun _ _ =>
    av_upper (rest_ne hr j) fun _ _ => gain_change hm _

set_option maxHeartbeats 1600000 in
theorem delta_other (hw : Good w) (hr : Valid r) {i j : ι} (hi : i ≠ j) {m : ℕ} (hm : 3 ≤ m) :
    delta w r j m i = pairAv (box (rest r j)) fun x y =>
      -((x i:ℝ)-y i)*sg (sep w j x y)*jump m ⌊|sep w j x y|⌋₊ := by
  rw [delta,bias_other hw (hr.edit_valid j (by omega : 2 ≤ m+1)) hi,
    bias_other hw (hr.edit_valid j (by omega : 2 ≤ m)) hi]
  simp only [rest_edit,edit_self,← pair_sub]
  apply pair_congr
  intro x _ y _
  unfold jump
  ring

end DivisorProfiles

/-! ## Conditional moments on diagonals -/

namespace DivisorProfiles
open Finset

noncomputable def spread (n k l : ℕ) : ℝ := (k:ℝ)+l-((n:ℝ)-1)

set_option maxHeartbeats 1600000 in
lemma along_sum (n d : ℕ) (hd : d ≤ n) (F : ℝ → ℝ) (C : ℝ → ℝ) :
    (∑ k ∈ range (n-d), F (spread n (k+d) k)*C (((k+d:ℕ):ℝ)-k)) =
      (∑ k ∈ range (n-d), F (2*((k:ℝ)-(((n-d:ℕ):ℝ)-1)/2))) * C d := by
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  rw [spread,Nat.cast_add,Nat.cast_sub hd,add_sub_cancel_left]
  ring_nf

set_option maxHeartbeats 1600000 in
lemma along_swap (n d : ℕ) (hd : d ≤ n) (F : ℝ → ℝ) (C : ℝ → ℝ) :
    (∑ k ∈ range (n-d), F (spread n k (k+d))*C ((k:ℝ)-((k+d:ℕ):ℝ))) =
      (∑ k ∈ range (n-d), F (2*((k:ℝ)-(((n-d:ℕ):ℝ)-1)/2))) * C (-d) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  rw [spread,Nat.cast_add,Nat.cast_sub hd]
  ring_nf

set_option maxHeartbeats 1600000 in
theorem slice_formula (n : ℕ) (F C : ℝ → ℝ) :
    pairAv (range n) (fun k l => F (spread n k l)*C ((k:ℝ)-l)) =
      ((∑ k ∈ range n, F (2*((k:ℝ)-(n-1)/2))) * C 0 +
        ∑ d ∈ range n,
          (∑ k ∈ range (n-(d+1)), F (2*((k:ℝ)-(((n-(d+1):ℕ):ℝ)-1)/2))) *
            (C (d+1)+C (-(d+1)))) / (n:ℝ)^2 := by
  rw [pair_digits,triangle_sum]
  congr 2
  · simpa using along_sum n 0 (Nat.zero_le _) F C
  apply sum_congr rfl
  intro d hd
  have he := mem_range.mp hd
  rw [sum_add_distrib,along_sum n _ he F C,along_swap n _ he F C,mul_add]
  push_cast
  rfl

theorem slice_zero (n : ℕ) (C : ℝ → ℝ) :
    pairAv (range n) (fun k l => spread n k l*C ((k:ℝ)-l)) = 0 := by
  rw [slice_formula n (fun t => t) C]
  simp only [← mul_sum,center_sum,mul_zero,zero_mul,sum_const_zero,zero_add,zero_div]

set_option maxHeartbeats 1600000 in
lemma slice_small (n d : ℕ) (h : d ≤ n) :
    (∑ k ∈ range d, ((2*((k:ℝ)-(d-1)/2))^2-(n:ℝ)^2/3)) ≤ 0 := by
  simp only [sum_sub_distrib,mul_pow,← mul_sum,center_square,sum_const,card_range,nsmul_eq_mul]
  have ht : (d:ℝ)^2 ≤ (n:ℝ)^2 := by gcongr
  linarith only [mul_le_mul_of_nonneg_left (show (d:ℝ)^2-1 ≤ (n:ℝ)^2 by linarith)
    (Nat.cast_nonneg (α:=ℝ) d)]

set_option maxHeartbeats 1600000 in
theorem slice_sq (n : ℕ) (C : ℝ → ℝ) (hC : ∀ z, 0 ≤ C z) :
    pairAv (range n) (fun k l => spread n k l ^ 2*C ((k:ℝ)-l)) ≤
      (n:ℝ)^2/3 * pairAv (range n) (fun k l => C ((k:ℝ)-l)) := by
  rw [← sub_nonpos,← pair_mul, ← pair_sub]
  simp only [← sub_mul]
  rw [slice_formula n (fun t => t^2-(n:ℝ)^2/3) C]
  exact div_nonpos_of_nonpos_of_nonneg (add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (slice_small n n le_rfl) (hC _))
    (sum_nonpos fun _ _ => mul_nonpos_of_nonpos_of_nonneg (slice_small _ _ (Nat.sub_le _ _))
      (add_nonneg (hC _) (hC _)))) (by positivity)

end DivisorProfiles

namespace DivisorProfiles
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sep_update (w : ι → ℝ) (j i : ι) {x y : ι → ℕ}
    (hx : x i = 0) (hy : y i = 0) (k l : ℕ) :
    sep w j (Function.update x i k) (Function.update y i l) =
      sep w j x y+w i/w j*((k:ℝ)-l) := by
  unfold sep
  rw [score_edit w x i k hx, score_edit w y i l hy]
  ring

set_option maxHeartbeats 1600000 in
lemma weighted_zero (r : ι → ℕ) (w : ι → ℝ) (j i : ι) (C : ℝ → ℝ)
    (T : (ι → ℕ) → (ι → ℕ) → ℝ)
    (hT : ∀ x y k l, T (Function.update x i k) (Function.update y i l) = T x y) :
    pairAv (box r) (fun x y => spread (r i) (x i) (y i) * C (sep w j x y) * T x y) = 0 := by
  rw [pair_split r i]
  have h : ∀ x ∈ box (rest r i), ∀ y ∈ box (rest r i),
      pairAv (range (r i)) (fun k l => spread (r i) (Function.update x i k i)
        (Function.update y i l i)*C (sep w j (Function.update x i k) (Function.update y i l))*
        T (Function.update x i k) (Function.update y i l)) = 0 := by
    intro x hx y hy
    simp only [Function.update_self,sep_update w j i (mem_rest.mp hx).1 (mem_rest.mp hy).1,hT,
      pair_mul']
    rw [slice_zero _ (fun z => C (sep w j x y + w i / w j * z)), zero_mul]
  rw [pair_congr (g:=fun _ _ => 0) h]
  simp [pairAv,av]

set_option maxHeartbeats 1600000 in
lemma weighted_variance (r : ι → ℕ) (w : ι → ℝ) (j i : ι) (C : ℝ → ℝ) (hc : ∀ z, 0 ≤ C z) :
    pairAv (box r) (fun x y => spread (r i) (x i) (y i)^2 * C (sep w j x y)) ≤
      (r i:ℝ)^2/3 * pairAv (box r) (fun x y => C (sep w j x y)) := by
  rw [pair_split r i,pair_split r i,← pair_mul]
  apply pair_le
  intro x hx y hy
  simp only [Function.update_self,sep_update w j i (mem_rest.mp hx).1 (mem_rest.mp hy).1]
  exact slice_sq _ (fun z => C (sep w j x y + w i / w j * z)) (fun _ => hc _)

lemma linear_add (r : ι → ℕ) (v : ι → ℝ) (x y : ι → ℕ) :
    linearStat r v x + linearStat r v y = ∑ i, v i * spread (r i) (x i) (y i) := by
  rw [linearStat,linearStat,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold cen spread
  ring

set_option maxHeartbeats 1600000 in
lemma weighted_mean (r : ι → ℕ) (w v : ι → ℝ) (j : ι) (C : ℝ → ℝ) :
    pairAv (box r) (fun x y => (linearStat r v x+linearStat r v y)*C (sep w j x y)) = 0 := by
  simp only [linear_add,sum_mul,mul_assoc,pair_sum,pair_mul]
  apply sum_eq_zero; intro i _
  have h := weighted_zero r w j i C (fun _ _ => 1) (by intros; rfl)
  simp only [mul_one] at h
  rw [h,mul_zero]

set_option maxHeartbeats 1600000 in
lemma weighted_pair (r : ι → ℕ) (w v : ι → ℝ) (j i : ι) (C : ℝ → ℝ) :
    pairAv (box r) (fun x y => spread (r i) (x i) (y i)*C (sep w j x y)*
      (linearStat r v x+linearStat r v y)) =
    v i * pairAv (box r) (fun x y => spread (r i) (x i) (y i)^2 * C (sep w j x y)) := by
  simp only [linear_add,mul_sum,pair_sum]
  rw [sum_eq_single i]
  · rw [← pair_mul]
    apply pair_congr; intros; ring
  · intro k _ hk
    apply weighted_zero r w j i C (fun x y => v k * spread (r k) (x k) (y k))
    intros; simp only [Function.update_of_ne hk]
  · simp

set_option maxHeartbeats 1600000 in
lemma weighted_bound (r : ι → ℕ) (w v : ι → ℝ) (j : ι) (C : ℝ → ℝ)
    (hc : ∀ z, 0 ≤ C z) (hv : ∑ i, ((r i:ℝ)*v i)^2 ≤ 1) :
    pairAv (box r) (fun x y => (linearStat r v x+linearStat r v y)^2*C (sep w j x y)) ≤
      (1/3) * pairAv (box r) (fun x y => C (sep w j x y)) := by
  let W := pairAv (box r) (fun x y => C (sep w j x y))
  have hw : 0 ≤ W := av_nonneg fun _ _ => av_nonneg fun _ _ => hc _
  calc
    _ = pairAv (box r) (fun x y => ∑ i, v i *
        (spread (r i) (x i) (y i)*C (sep w j x y)*(linearStat r v x+linearStat r v y))) := by
      apply pair_congr; intro x _ y _
      simp only [← mul_assoc,← sum_mul, ← linear_add]
      ring
    _ ≤ ∑ i, ((r i:ℝ)*v i)^2 * (1/3 * W) := by
      rw [pair_sum]
      apply sum_le_sum; intro i _
      rw [pair_mul,weighted_pair,← mul_assoc,← sq]
      exact (mul_le_mul_of_nonneg_left (weighted_variance r w j i C hc) (sq_nonneg (v i))).trans_eq
        (by unfold W; ring)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (by positivity) hv

end DivisorProfiles

/-! ## Positive kernels from finite autocorrelations -/

namespace DivisorProfiles
open Finset

variable {α : Type}

set_option maxHeartbeats 1600000 in
lemma gram_min (s : Finset α) (f u : α → ℝ) (b : ℝ) (h : ∀ i ∈ s, b ≤ u i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i*f j*(min (u i) (u j)-b) := by
  classical
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|hs
    · simp [e]
    obtain ⟨k,hk,hl⟩ := exists_min_image s u hs
    have ha := ih (s.erase k) (erase_ssubset hk) (u k) (fun i hi => hl i (mem_erase.mp hi).2)
    have hb : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i*f j*(min (u i) (u j)-u k) := by
      rw [← sum_erase_add _ _ hk]
      have hzero : (∑ j ∈ s, f k*f j*(min (u k) (u j)-u k)) = 0 := by
        apply sum_eq_zero; intro j hj; simp [min_eq_left (hl j hj)]
      rw [hzero,add_zero]
      apply ha.trans_eq
      apply sum_congr rfl
      intro i hi
      rw [← sum_erase_add s _ hk, min_eq_right (hl i (mem_erase.mp hi).2),sub_self,
        mul_zero,add_zero]
    have hc : 0 ≤ (∑ i ∈ s, f i)^2*(u k-b) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (h k hk))
    apply (add_nonneg hb hc).trans_eq
    rw [sq, sum_mul_sum, sum_mul]
    simp only [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring

noncomputable def tent (x : ℝ) := max 0 (1-|x|)

set_option maxHeartbeats 1600000 in
lemma tent_min (x y b : ℝ) :
    tent (x-y) =
      (min (x+1) (y+1)-b) - (min (x+1) y-b) - (min x (y+1)-b) + (min x y-b) := by
  unfold tent
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (by linarith : x-y ≤ 0),min_eq_left h,min_eq_left (by linarith : x ≤ y+1),
      min_eq_left (by linarith : x+1 ≤ y+1)]
    rcases le_total (x+1) y with g|g
    · rw [min_eq_left g,max_eq_left (by linarith)]; ring
    rw [min_eq_right g,max_eq_right (by linarith)]; ring
  rw [abs_of_nonneg (by linarith : 0 ≤ x-y),min_eq_right h,min_eq_right (by linarith : y ≤ x+1),
    min_eq_right (by linarith : y+1 ≤ x+1)]
  rcases le_total x (y+1) with g|g
  · rw [min_eq_left g,max_eq_right (by linarith)]; ring
  rw [min_eq_right g,max_eq_left (by linarith)]; ring

set_option maxHeartbeats 1600000 in
theorem tent_psd (s : Finset α) (f u : α → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i*f j*tent (u i-u j) := by
  classical
  rcases s.eq_empty_or_nonempty with e|hs
  · simp [e]
  obtain ⟨k,hk,hl⟩ := exists_min_image s u hs
  let v := fun p : α × Bool => if p.2 then u p.1 + 1 else u p.1
  let g := fun p : α × Bool => if p.2 then f p.1 else -f p.1
  have hm := gram_min (s ×ˢ ({true,false} : Finset Bool)) g v (u k) (by
    rintro ⟨i,a⟩ hi
    have := hl i (mem_product.mp hi).1
    cases a <;> simp only [v,Bool.false_eq_true, ↓reduceIte] <;> linarith)
  rw [sum_product] at hm
  simp only [sum_product,sum_insert (show true ∉ ({false} : Finset Bool) by simp),sum_singleton,
    g,v,Bool.false_eq_true, ↓reduceIte] at hm
  apply hm.trans_eq
  apply sum_congr rfl; intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro j _
  rw [tent_min _ _ (u k)]
  ring

end DivisorProfiles

namespace DivisorProfiles
open Finset

noncomputable def corr (n : ℕ) (F G : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ range (n-d), F i*G (i+d)

noncomputable def blur (n : ℕ) (F G : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, F i*G j*tent (z+i-j)

noncomputable def mix (K : ℕ → ℝ) (z : ℝ) : ℝ :=
  (1-(z-⌊z⌋₊))*K ⌊z⌋₊ + (z-⌊z⌋₊)*K (⌊z⌋₊+1)

lemma corr_out (n : ℕ) (F G : ℕ → ℝ) {d : ℕ} (h : n ≤ d) : corr n F G d = 0 := by
  simp [corr,Nat.sub_eq_zero_of_le h]

lemma blur_swap (n : ℕ) (F G : ℕ → ℝ) (z : ℝ) : blur n F G (-z) = blur n G F z := by
  unfold blur
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [show -z+j-i = -(z+i-j) by ring,tent,tent,abs_neg,mul_comm (F j)]

lemma tent_one {z : ℝ} (h : 1 ≤ z) : tent z = 0 :=
  max_eq_left (by linarith [le_abs_self z])

set_option maxHeartbeats 1600000 in
lemma blur_split (n : ℕ) (F G : ℕ → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    blur n F G z = ∑ i ∈ range (n+1), corr n F G i*tent (z-i) := by
  rw [blur,triangle_sum,sum_range_succ',add_comm (∑ _ ∈ _, _) (corr n F G 0 * _)]
  simp only [Nat.cast_zero, sub_zero]
  congr 1
  · simp only [corr,Nat.sub_zero,Nat.add_zero,sum_mul,add_sub_cancel_right]
  apply sum_congr rfl
  intro d _
  unfold corr
  rw [sum_mul]
  apply sum_congr rfl; intro i _
  have e : 1 ≤ z+((i+(d+1):ℕ):ℝ)-i := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) d]
  rw [tent_one e, mul_zero,zero_add,show z+i-((i+(d+1):ℕ):ℝ) = z-((d+1:ℕ):ℝ) by push_cast; ring]

set_option maxHeartbeats 1600000 in
lemma tent_two {z : ℝ} (hz : 0 ≤ z) (i : ℕ) :
    tent (z-i) = (if i=⌊z⌋₊ then 1-(z-⌊z⌋₊) else 0) +
      (if i=⌊z⌋₊+1 then z-⌊z⌋₊ else 0) := by
  have ha := Nat.floor_le hz
  have hb := Nat.lt_floor_add_one z
  rcases lt_trichotomy i ⌊z⌋₊ with h|rfl|h
  · have : (i:ℝ)+1 ≤ ⌊z⌋₊ := by exact_mod_cast h
    rw [tent_one (by linarith),if_neg h.ne,if_neg (by omega)]; ring
  · simp only [tent,abs_of_nonneg (sub_nonneg.mpr ha),max_eq_right (by linarith : 0 ≤ 1-(z-⌊z⌋₊)),
       if_pos, if_neg (by omega : ⌊z⌋₊ ≠ ⌊z⌋₊+1),add_zero]
  · by_cases he : i=⌊z⌋₊+1
    · subst i
      rw [if_pos rfl,if_neg (by omega), zero_add, tent,Nat.cast_add,Nat.cast_one,
        abs_of_nonpos (by linarith),max_eq_right (by linarith)]
      ring
    have : (⌊z⌋₊:ℝ)+2 ≤ i := by exact_mod_cast (show ⌊z⌋₊+2 ≤ i by omega)
    rw [if_neg h.ne',if_neg he,tent,max_eq_left (by linarith [neg_le_abs (z-i)])]; ring

set_option maxHeartbeats 1600000 in
lemma blur_pos (n : ℕ) (F G : ℕ → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    blur n F G z = mix (corr n F G) z := by
  rw [blur_split n F G hz]
  simp only [tent_two hz,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_range]
  have aux (k : ℕ) (c : ℝ) : (if k < n+1 then corr n F G k * c else 0) = c*corr n F G k := by
    split
    · ring
    · rw [corr_out n F G (show n ≤ k by omega),mul_zero]
  rw [aux,aux,mix]

lemma blur_same (n : ℕ) (F : ℕ → ℝ) (z : ℝ) :
    blur n F F z = mix (corr n F F) |z| := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h,blur_pos _ _ _ h]
  rw [abs_of_nonpos h,← blur_pos _ _ _ (neg_nonneg.mpr h),blur_swap]

end DivisorProfiles

namespace DivisorProfiles
open Finset

noncomputable def skew (n : ℕ) (F G : ℕ → ℝ) (t : ℕ) :=
  (corr n F G t-corr n G F t)/2

set_option maxHeartbeats 1600000 in
lemma blur_skew (n : ℕ) (F G : ℕ → ℝ) (z : ℝ) :
    blur n F G z - blur n G F z = 2*sg z*mix (skew n F G) |z| := by
  rcases lt_trichotomy z 0 with h|h|h
  · rw [abs_of_neg h,← blur_swap n G F z,← blur_swap n F G z,
      blur_pos _ _ _ (neg_pos.mpr h).le,blur_pos _ _ _ (neg_pos.mpr h).le]
    simp only [sg,if_neg h.not_gt,if_pos h,mix,skew]
    ring
  · subst z
    have e := blur_swap n F G 0
    rw [neg_zero] at e
    simp [e,sg]
  rw [abs_of_pos h,blur_pos _ _ _ h.le,blur_pos _ _ _ h.le]
  simp only [sg,h,if_pos,mix,skew]
  ring

set_option maxHeartbeats 1600000 in
lemma blur_expand (n : ℕ) (F G : ℕ → ℝ) (z a b : ℝ) :
    blur n (fun i => 2*a*F i+G i) (fun i => 2*b*F i+G i) z =
      ((a+b)^2-(a-b)^2)*mix (corr n F F) |z|+
      (a+b)*(blur n F G z+blur n G F z)+
      2*(a-b)*sg z*mix (skew n F G) |z|+mix (corr n G G) |z| := by
  rw [← blur_same,← blur_same,
    show 2*(a-b)*sg z*mix (skew n F G) |z| = (a-b)*(blur n F G z-blur n G F z) by
      rw [blur_skew]; ring]
  simp only [blur,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro k _
  ring

set_option maxHeartbeats 1600000 in
lemma blur_psd {α : Type} (s : Finset α) (u : α → ℝ) (n : ℕ) (D : α → ℕ → ℝ) :
    0 ≤ pairAv s (fun x y => blur n (D x) (D y) (u x-u y)) := by
  classical
  have h := tent_psd (s ×ˢ range n) (fun p => D p.1 p.2) (fun p => u p.1+p.2)
  simp only [sum_product] at h
  simp only [pairAv,av,div_eq_mul_inv,← sum_mul]
  apply mul_nonneg _ (by positivity)
  apply mul_nonneg _ (by positivity)
  apply h.trans_eq
  apply sum_congr rfl; intro x _
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  unfold blur
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro k _
  ring_nf

noncomputable def expr (K H L : ℕ → ℝ) (z Q : ℝ) :=
  (1/3-Q^2)*mix K |z|+2*Q*sg z*mix L |z|+mix H |z|

def Kernel (K H L : ℕ → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r : ι → ℕ) (w v : ι → ℝ) (j : ι),
    ∑ i, ((r i:ℝ)*v i)^2 ≤ 1 →
    0 ≤ pairAv (box r) (fun x y => expr K H L (sep w j x y) (linearStat r v x-linearStat r v y))

lemma mix_pos {F : ℕ → ℝ} (hf : ∀ i, 0 ≤ F i) (z : ℝ) (hz : 0 ≤ z) : 0 ≤ mix F z :=
  add_nonneg (mul_nonneg (by linarith [Nat.lt_floor_add_one z]) (hf _))
    (mul_nonneg (sub_nonneg.mpr (Nat.floor_le hz)) (hf _))

def RawKernel (K H L : ℕ → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r : ι → ℕ) (w v : ι → ℝ) (j : ι),
    0 ≤ pairAv (box r) (fun x y =>
      (linearStat r v x+linearStat r v y)^2*mix K |sep w j x y|-
      (linearStat r v x-linearStat r v y)^2*mix K |sep w j x y|+
      2*(linearStat r v x-linearStat r v y)*sg (sep w j x y)*mix L |sep w j x y|+
      mix H |sep w j x y|)

set_option maxHeartbeats 1600000 in
lemma raw_corr (n : ℕ) (F G : ℕ → ℝ) : RawKernel (corr n F F) (corr n G G) (skew n F G) := by
  intro ι _ _ r w v j
  have h := blur_psd (box r) (fun x => score w x / w j) n
    (fun x i => 2*linearStat r v x*F i+G i)
  have hz := weighted_mean r w v j (fun z => blur n F G z+blur n G F z)
  simp only [← sub_div,show ∀ x y, (score w x-score w y)/w j = sep w j x y from fun _ _ => rfl,
    blur_expand,sub_mul,pair_add,pair_sub,hz,add_zero] at h
  simp only [pair_add,pair_sub]
  exact h

set_option maxHeartbeats 1600000 in
lemma kernel_of_raw {K H L : ℕ → ℝ} (h : RawKernel K H L) (hK : ∀ t, 0 ≤ K t) :
    Kernel K H L := by
  intro ι _ _ r w v j hv
  have e := h ι r w v j
  have b := weighted_bound r w v j (fun z => mix K |z|) (fun z => mix_pos hK _ (abs_nonneg z)) hv
  simp only [pair_add,pair_sub] at e
  simp only [expr,sub_mul,pair_add,pair_sub,pair_mul]
  linarith only [e,b]

theorem raw_add {A B C D E F : ℕ → ℝ} (h : RawKernel A B C) (g : RawKernel D E F) :
    RawKernel (fun t => A t+D t) (fun t => B t+E t) (fun t => C t+F t) := by
  intro ι _ _ r w v j
  apply (add_nonneg (h ι r w v j) (g ι r w v j)).trans_eq
  rw [← pair_add]
  apply pair_congr
  intro x _ y _
  unfold mix
  ring

theorem raw_scale {A B C : ℕ → ℝ} (h : RawKernel A B C) {a : ℝ} (ha : 0 ≤ a) :
    RawKernel (fun t => a*A t) (fun t => a*B t) (fun t => a*C t) := by
  intro ι _ _ r w v j
  apply (mul_nonneg ha (h ι r w v j)).trans_eq
  rw [← pair_mul]
  apply pair_congr
  intro x _ y _
  unfold mix
  ring

end DivisorProfiles

/-! ## The certificate inequality -/

namespace DivisorProfiles
open Finset

def rate (m r : ℕ) : ℕ :=
  if m=3 then if r=3 then 479 else 453 else if m=4 then 405 else 390

noncomputable def coeff (m r : ℕ) : ℝ := (rate m r : ℝ)/1000

lemma coeff_ge (m r : ℕ) : 0 ≤ coeff m r := by unfold coeff; positivity

def test (m r l : ℕ) (K H L : ℝ) : Prop :=
  (L + r*jump m l)^2 ≤ K * (6*coeff m r * gain r l /r - K/3-H)

def table (m r : ℕ) (K H L : ℕ → ℝ) : Prop :=
  ∀ t, t ≤ m → 0 < K t ∧ test m r t (K t) (H t) (L t) ∧
    (0 < t → test m r (t-1) (K t) (H t) (L t))

def Cert (m r : ℕ) : Prop :=
  ∃ K H L : ℕ → ℝ, RawKernel K H L ∧ table m r K H L ∧
    ∀ t, m < t → K t = 0 ∧ H t = 0 ∧ L t = 0

lemma jump_out {m l : ℕ} (h : m ≤ l) : jump m l = 0 := by
  rcases h.eq_or_lt with e|e
  · subst l; simp [jump,tailMass]
  rw [jump,tail_end e,tail_end e.le,sub_self]

set_option maxHeartbeats 1600000 in
lemma test_bound {K H L z Q : ℝ} {m r l : ℕ} (hk : 0 < K) (h : test m r l K H L) :
    (1/3-Q^2)*K+2*Q*sg z*L+H+2*r*(Q*sg z*jump m l) ≤ 6*coeff m r * gain r l /r := by
  have e : (sg z*(L+r*jump m l))^2 ≤ (L+r*jump m l)^2 := by
    unfold sg; split_ifs <;> simp only [one_mul,neg_mul,neg_sq,zero_mul] <;> first | exact le_rfl | norm_num; positivity
  have d := e.trans h
  apply le_of_mul_le_mul_left _ hk
  linarith only [d,sq_nonneg (K*Q-sg z*(L+r*jump m l))]

set_option maxHeartbeats 1600000 in
lemma cert_local {K H L : ℕ → ℝ} {m r : ℕ} (a : table m r K H L)
    (b : ∀ t, m < t → K t = 0 ∧ H t = 0 ∧ L t = 0) (z Q : ℝ) :
    expr K H L z Q + 2*r*(Q*sg z*jump m ⌊|z|⌋₊) ≤ 6*coeff m r*gain r ⌊|z|⌋₊/r := by
  let l := ⌊|z|⌋₊
  have h : ∀ t, l ≤ t → t ≤ l+1 →
      (1/3-Q^2)*K t+2*Q*sg z*L t+H t+2*r*(Q*sg z*jump m l) ≤ 6*coeff m r*gain r l/r := by
    intro t ht hg
    by_cases hm : t ≤ m
    · obtain ⟨hk,h0,h1⟩ := a t hm
      apply test_bound hk
      rcases ht.eq_or_lt with e|e
      · rw [e]; exact h0
      rw [show l = t-1 by omega]; exact h1 (by omega)
    obtain ⟨hk,hh,hl⟩ := b t (by omega)
    rw [hk,hh,hl,jump_out (by omega : m ≤ l)]
    simp only [mul_zero,add_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (coeff_ge _ _)) (gain_pos _ _))
      (Nat.cast_nonneg _)
  have q : 0 ≤ |z|-(l:ℝ) := sub_nonneg.mpr (Nat.floor_le (abs_nonneg z))
  have p : 0 ≤ 1-(|z|-(l:ℝ)) := by unfold l; linarith [Nat.lt_floor_add_one |z|]
  unfold expr mix
  change (1/3-Q^2)*((1-(|z|-l))*K l+(|z|-l)*K (l+1))+
    2*Q*sg z*((1-(|z|-l))*L l+(|z|-l)*L (l+1))+
    ((1-(|z|-l))*H l+(|z|-l)*H (l+1))+2*r*(Q*sg z*jump m l) ≤ 6*coeff m r*gain r l/r
  linarith only [mul_le_mul_of_nonneg_left (h l le_rfl (by omega)) p,
    mul_le_mul_of_nonneg_left (h (l+1) (by omega) le_rfl) q]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1600000 in
theorem cert_bound (s : ι → ℕ) (w v : ι → ℝ) (j : ι) {m r : ℕ} (hr : 0 < r)
    (h : Cert m r) (hv : ∑ i, ((s i:ℝ)*v i)^2 ≤ 1) :
    pairAv (box s) (fun x y =>
        (linearStat s v x-linearStat s v y)*sg (sep w j x y)*jump m ⌊|sep w j x y|⌋₊) ≤
      coeff m r * 3 * (pairAv (box s) (fun x y => gain r ⌊|sep w j x y|⌋₊)) / (r:ℝ)^2 := by
  obtain ⟨K,H,L,hp,ha,hb⟩ := h
  have hK : ∀ t, 0 ≤ K t := fun t => by
    rcases le_or_gt t m with h|h
    · exact (ha t h).1.le
    exact (hb t h).1.ge
  have h0 := kernel_of_raw hp hK ι s w v j hv
  have hu := pair_le (s:=box s) (fun x _ y _ => cert_local ha hb (sep w j x y)
    (linearStat s v x-linearStat s v y))
  rw [pair_add,pair_mul,pair_div,pair_mul] at hu
  have ht : (0:ℝ) < r := by exact_mod_cast hr
  have he := (le_add_of_nonneg_left h0).trans hu
  field_simp at he ⊢
  linarith only [he]

end DivisorProfiles

/-! ## Integer certificates for the small sizes -/

namespace DivisorProfiles
open Finset

def ztest (m r l : ℕ) (k h a : ℤ) : Prop :=
  let x : ℤ := m
  let y : ℤ := r
  let z : ℤ := l
  let M := x^2*(x+1)^2
  let N := (x+1-z)*(x-z)*x^2-(x-z)*(x-z-1)*(x+1)^2
  let R := 2*(rate m r:ℤ)*(y-z)*(y-z-1)*(y+2*z+1)
  let S := 1000*y^3
  (a*M+2000000*y*N)^2*(3*S) ≤ 4*k*M^2*(3000000*R-(k+3*h)*S)

instance (m r l : ℕ) (k h a : ℤ) : Decidable (ztest m r l k h a) := by
  unfold ztest
  infer_instance

set_option maxHeartbeats 1600000 in
lemma clear_test (k h a M N R S y : ℝ) (hm : 0 < M) (hs : 0 < S)
    (e : (a*M+2000000*y*N)^2*(3*S) ≤ 4*k*M^2*(3000000*R-(k+3*h)*S)) :
    (a/2000000+y*(N/M))^2 ≤ k/1000000 * (R/S - k/1000000/3 - h/1000000) := by
  field_simp
  linarith only [e]

set_option maxHeartbeats 1600000 in
lemma ztest_real {m r l : ℕ} (hm : 3 ≤ m) (hr : m ≤ r) (hl : l ≤ m)
    {k h a : ℤ} (e : ztest m r l k h a) :
    test m r l ((k:ℝ)/1000000) ((h:ℝ)/1000000) ((a:ℝ)/2000000) := by
  have p : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have q : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let x : ℝ := m
  let z : ℝ := l
  let y : ℝ := r
  have a1 : jump m l =
      ((x+1-z)*(x-z)*x^2-(x-z)*(x-z-1)*(x+1)^2)/(x^2*(x+1)^2) := by
    rw [jump,tailMass,tailMass,if_pos (show l ≤ m+1 by omega),if_pos hl]
    unfold x z; push_cast; field_simp; ring
  have a2 : 6*coeff m r*gain r l/r =
      (2*(rate m r:ℝ)*(y-z)*(y-z-1)*(y+2*z+1))/(1000*y^3) := by
    rw [gain,if_pos (by omega : l ≤ r)]
    unfold y z coeff; ring
  rw [test,a1,a2]
  apply clear_test
  · unfold x; positivity
  · unfold y; positivity
  unfold x y z
  unfold ztest at e
  have g := (Int.cast_le (R:=ℝ)).mpr e
  push_cast at g
  exact g

def isum : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => isum n f+f n

def icorr (n : ℕ) (F G : List ℤ) (t : ℕ) : ℤ :=
  isum (n-t) fun i => F.getD i 0 * G.getD (i+t) 0

def iK (m : ℕ) (F P : List ℤ) (t : ℕ) : ℤ :=
  icorr (m+1) F F t + icorr (m+1) P P t

def iL (m : ℕ) (F G P Q : List ℤ) (t : ℕ) : ℤ :=
  icorr (m+1) F G t - icorr (m+1) G F t +
    (icorr (m+1) P Q t - icorr (m+1) Q P t)

def validData (m r : ℕ) (F G P Q : List ℤ) :=
  ∀ i : Fin (m+1),
    let t := i.val
    let k := iK m F P t
    let h := iK m G Q t
    let a := iL m F G P Q t
    0 < k ∧ ztest m r t k h a ∧ (0 < t → ztest m r (t-1) k h a)

instance (m r : ℕ) (F G P Q : List ℤ) : Decidable (validData m r F G P Q) := by
  unfold validData
  infer_instance

lemma isum_eq (n : ℕ) (f : ℕ → ℤ) :
    (isum n f:ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum, Int.cast_add,ih,sum_range_succ]

noncomputable def dataRow (F : List ℤ) (t : ℕ) : ℝ := (F.getD t 0:ℤ)

lemma icorr_eq (n : ℕ) (F G : List ℤ) (t : ℕ) :
    (icorr n F G t : ℝ) = corr n (dataRow F) (dataRow G) t := by
  simp only [icorr,isum_eq,Int.cast_mul,corr,dataRow]

end DivisorProfiles

namespace DivisorProfiles
open Finset

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma validData_cert {m r : ℕ} (hm : 3 ≤ m) (hr : m ≤ r) {F G P Q : List ℤ}
    (hd : validData m r F G P Q) : Cert m r := by
  let K := fun t => (iK m F P t:ℝ)/1000000
  let H := fun t => (iK m G Q t:ℝ)/1000000
  let L := fun t => (iL m F G P Q t:ℝ)/2000000
  refine ⟨K,H,L,?_,?_,?_⟩
  · have h := raw_scale (raw_add (raw_corr (m+1) (dataRow F) (dataRow G))
        (raw_corr (m+1) (dataRow P) (dataRow Q))) (show (0:ℝ) ≤ 1/1000000 by norm_num)
    simp only [K,H,L,iK,iL,Int.cast_add,Int.cast_sub,icorr_eq]
    convert h using 1 <;> funext t <;> (try unfold skew) <;> ring
  · intro t ht
    obtain ⟨hk,h0,h1⟩ := hd ⟨t,by omega⟩
    refine ⟨?_, ztest_real hm hr ht h0, fun hp => ztest_real hm hr (by omega : t-1 ≤ m) (h1 hp)⟩
    change 0 < iK m F P t at hk
    unfold K; positivity
  intro t ht
  simp only [K,H,L,iK,iL,Int.cast_add,Int.cast_sub,icorr_eq,
    corr_out (m+1) _ _ (show m+1 ≤ t by omega),sub_zero,add_zero,zero_div,and_self]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
theorem tiny3 : Cert 3 3 :=
  validData_cert (by decide) (by decide)
    (show validData 3 3 [-212,129,129,-212] [83,19,-19,-83] [-435,-393,-393,-435] [-471,-150,150,471] from by decide +kernel)

end DivisorProfiles

namespace DivisorProfiles
open Finset

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
theorem cert_small {m r : ℕ} (hm : 3 ≤ m) (hu : m < 12) (hr : r=m ∨ r=m+1) :
    Cert m r := by
  rcases (show m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 ∨ m=11 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hr with rfl|rfl
  · exact tiny3
  · exact validData_cert (by decide) (by decide)
      (show validData 3 4 [-213,86,86,-213] [182,7,-7,-182] [-516,-407,-407,-516] [-406,-86,86,406] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 4 4 [-174,11,111,11,-174] [108,-2,0,2,-108] [-415,-292,-416,-292,-415] [-431,-169,0,169,431] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 4 5 [-180,8,94,8,-180] [158,-3,0,3,-158] [-463,-371,-413,-371,-463] [-390,-143,0,143,390] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 5 5 [-180,10,60,60,10,-180] [120,0,0,0,0,-120] [-390,-330,-310,-310,-330,-390] [-410,-180,-80,80,180,410] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 5 6 [-180,10,50,50,10,-180] [140,0,0,0,0,-140] [-420,-380,-330,-330,-380,-420] [-380,-170,-60,60,170,380] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 6 6 [-190,20,30,40,30,20,-190] [120,0,0,0,0,0,-120] [-370,-350,-240,-290,-240,-350,-370] [-400,-190,-130,0,130,190,400] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 6 7 [-190,20,30,40,30,20,-190] [140,0,0,0,0,0,-140] [-390,-380,-260,-330,-260,-380,-390] [-370,-180,-110,0,110,180,370] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 7 7 [-200,30,20,30,30,20,30,-200] [130,0,0,0,0,0,0,-130] [-350,-350,-240,-260,-260,-240,-350,-350] [-390,-190,-130,-60,60,130,190,390] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 7 8 [-200,20,10,30,30,10,20,-200] [150,0,0,0,0,0,0,-150] [-370,-380,-270,-280,-280,-270,-380,-370] [-370,-180,-130,-50,50,130,180,370] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 8 8 [-200,30,10,20,20,20,10,30,-200] [130,0,0,0,0,0,0,0,-130] [-330,-350,-260,-220,-240,-220,-260,-350,-330] [-380,-190,-140,-100,0,100,140,190,380] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 8 9 [-200,20,10,20,30,20,10,20,-200] [140,0,0,0,0,0,0,0,-140] [-350,-370,-280,-230,-260,-230,-280,-370,-350] [-360,-180,-140,-90,0,90,140,180,360] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 9 9 [-210,30,10,20,10,10,20,10,30,-210] [120,0,0,0,0,0,0,0,0,-120] [-310,-340,-270,-200,-220,-220,-200,-270,-340,-310] [-370,-190,-150,-110,-40,40,110,150,190,370] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 9 10 [-210,20,10,10,20,20,10,10,20,-210] [140,0,0,0,0,0,0,0,0,-140] [-330,-360,-290,-210,-240,-240,-210,-290,-360,-330] [-350,-180,-140,-110,-40,40,110,140,180,350] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 10 10 [-210,20,20,10,10,10,10,10,20,20,-210] [120,0,0,0,0,0,0,0,0,0,-120] [-300,-330,-270,-200,-200,-200,-200,-200,-270,-330,-300] [-360,-190,-150,-110,-80,0,80,110,150,190,360] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 10 11 [-210,20,20,10,10,20,10,10,20,20,-210] [140,0,0,0,0,0,0,0,0,0,-140] [-310,-350,-290,-220,-210,-220,-210,-220,-290,-350,-310] [-350,-180,-140,-110,-70,0,70,110,140,180,350] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 11 11 [-210,20,20,10,10,10,10,10,10,20,20,-210] [120,0,0,0,0,0,0,0,0,0,0,-120] [-290,-320,-280,-220,-180,-190,-190,-180,-220,-280,-320,-290] [-350,-190,-150,-110,-90,-30,30,90,110,150,190,350] from by decide +kernel)
  · exact validData_cert (by decide) (by decide)
      (show validData 11 12 [-210,20,20,10,10,10,10,10,10,20,20,-210] [130,0,0,0,0,0,0,0,0,0,0,-130] [-300,-340,-290,-230,-190,-210,-210,-190,-230,-290,-340,-300] [-340,-180,-150,-110,-90,-30,30,90,110,150,180,340] from by decide +kernel)

end DivisorProfiles

/-! ## Polynomial certificates for the remaining sizes -/

namespace DivisorProfiles
open Finset

noncomputable def longK (m t : ℝ) := 17/20*(1-t/(m+1))
noncomputable def longL (m t : ℝ) := -(5/4)*(t/(m+1))*longK m t
noncomputable def longH (m t e : ℝ) :=
  (25/16)*longK m t*((1-t/(m+1))^2/3-(t/(m+1))^2-1/(3*(m+1)^2))+
    17/(60*(m+1))*e

noncomputable def lineG (m : ℕ) (i : ℕ) : ℝ :=
  (5/4)*(1-(2*(i:ℝ)+1)/((m:ℝ)+1))

noncomputable def ends (m i : ℕ) : ℝ :=
  (if i=0 then 1 else 0) - (if i=m then 1 else 0)

noncomputable def edge (m t : ℕ) : ℝ :=
  if t=0 then 2 else if t=m then -1 else 0

lemma corr_ends {m t : ℕ} (hm : 0 < m) (ht : t ≤ m) :
    corr (m+1) (ends m) (ends m) t = edge m t := by
  unfold corr
  simp only [ends,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_range,
    zero_add,edge]
  split_ifs <;> first | omega | norm_num <;> omega

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma corr_one {m t : ℕ} (ht : t ≤ m) :
    17/(20*((m:ℝ)+1))*corr (m+1) (fun _ => 1) (fun _ => 1) t = longK m t := by
  simp only [corr,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one,
    Nat.cast_sub (by omega : t ≤ m+1),Nat.cast_add,Nat.cast_one,longK]
  field_simp
  <;> ring

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma skew_one {m t : ℕ} (ht : t ≤ m) :
    17/(20*((m:ℝ)+1))*skew (m+1) (fun _ => 1) (lineG m) t = longL m t := by
  rw [skew,corr,corr,← sum_sub_distrib]
  have e (i : ℕ) : 1*lineG m (i+t)-lineG m i*1 =
      -(5/2)*((t:ℝ)/((m:ℝ)+1)) := by
    unfold lineG; push_cast; ring
  simp only [e,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega : t ≤ m+1),
    Nat.cast_add,Nat.cast_one,longL,longK]
  field_simp
  <;> ring

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma corr_line {m t : ℕ} (ht : t ≤ m) :
    17/(20*((m:ℝ)+1))*corr (m+1) (lineG m) (lineG m) t +
      17/(60*((m:ℝ)+1))*edge m t = longH m t (edge m t) := by
  have e (i : ℕ) : lineG m i*lineG m (i+t) =
      25/(16*((m:ℝ)+1)^2)*((m:ℝ)*(m-2*(t:ℝ))+(4*(t:ℝ)-4*(m:ℝ))*i+4*(i:ℝ)^2) := by
    unfold lineG; push_cast; field_simp; ring
  simp only [corr,e,← mul_sum,sum_add_distrib,sum_first,sum_second,sum_const,card_range,
    nsmul_eq_mul,Nat.cast_sub (by omega : t ≤ m+1),Nat.cast_add,Nat.cast_one,longH,longK]
  field_simp
  <;> ring

noncomputable def largeK (m t : ℕ) := if t ≤ m then longK m t else 0
noncomputable def largeH (m t : ℕ) := if t ≤ m then longH m t (edge m t) else 0
noncomputable def largeL (m t : ℕ) := if t ≤ m then longL m t else 0

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma raw_large {m : ℕ} (hm : 0 < m) : RawKernel (largeK m) (largeH m) (largeL m) := by
  have h := raw_add
    (raw_scale (raw_corr (m+1) (fun _ => 1) (lineG m))
      (show (0:ℝ) ≤ 17/(20*((m:ℝ)+1)) by positivity))
    (raw_scale (raw_corr (m+1) (fun _ => 0) (ends m))
      (show (0:ℝ) ≤ 17/(60*((m:ℝ)+1)) by positivity))
  have hz (F : ℕ → ℝ) (t : ℕ) : corr (m+1) (fun _ => 0) F t = 0 := by simp [corr]
  have hg (F : ℕ → ℝ) (t : ℕ) : skew (m+1) (fun _ => 0) F t = 0 := by simp [skew,corr]
  simp only [hz,hg,mul_zero,add_zero] at h
  convert h using 1 <;> funext t <;> by_cases ht : t ≤ m
  · rw [largeK,if_pos ht,corr_one ht]
  · rw [largeK,if_neg ht,corr_out _ _ _ (by omega : m+1 ≤ t),mul_zero]
  · rw [largeH,if_pos ht,corr_ends hm ht,corr_line ht]
  · simp only [largeH,if_neg ht,corr_out (m+1) _ _ (by omega : m+1 ≤ t),mul_zero,add_zero]
  · rw [largeL,if_pos ht,skew_one ht]
  · simp only [largeL,if_neg ht,skew,corr_out (m+1) _ _ (by omega : m+1 ≤ t),sub_zero,zero_div,mul_zero]

def polyTest (m r t l e : ℝ) : Prop :=
  let g := (m+1-l)*(m+1-l-1)/(m+1)^2 - (m-l)*(m-l-1)/m^2
  let b := (r-l)*(r-l-1)*(r+2*l+1)/(3*r^2)
  (longL m t + r*g)^2 ≤ longK m t * (6*(390/1000)*b/r-longK m t/3-longH m t e)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma long_test {m r t l : ℕ} (hm : 12 ≤ m) (hr : m ≤ r) (hl : l ≤ m)
    (hp : polyTest m r t l (edge m t)) :
    test m r l (longK m t) (longH m t (edge m t)) (longL m t) := by
  have e : rate m r = 390 := by simp [rate,show m ≠ 3 by omega,show m ≠ 4 by omega]
  rw [test,coeff,e,jump,gain,if_pos (by omega : l ≤ r),tailMass,tailMass,
    if_pos (by omega : l ≤ m+1),if_pos hl]
  push_cast
  exact hp

end DivisorProfiles

namespace DivisorProfiles
open Finset

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma poly3 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) {r l : ℝ}
    (hr : r=(4+x+y) ∨ r=(4+x+y)+1) (hl : l=(3+x) ∨ l=(3+x)-1) :
    polyTest (4+x+y) r (3+x) l 0 := by
  rcases hr with rfl|rfl <;> rcases hl with rfl|rfl
  all_goals
    unfold polyTest longH longL longK
    dsimp only
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity

end DivisorProfiles

namespace DivisorProfiles
open Finset

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma poly0 (y : ℝ) (hy : 0 ≤ y) {r : ℝ}
    (hr : r=(12+y) ∨ r=(12+y)+1)  :
    polyTest (12+y) r 0 0 2 := by
  rcases hr with rfl|rfl
  all_goals
    unfold polyTest longH longL longK
    dsimp only
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma poly1 (y : ℝ) (hy : 0 ≤ y) {r l : ℝ}
    (hr : r=(12+y) ∨ r=(12+y)+1) (hl : l=1 ∨ l=1-1) :
    polyTest (12+y) r 1 l 0 := by
  rcases hr with rfl|rfl <;> rcases hl with rfl|rfl
  all_goals
    unfold polyTest longH longL longK
    dsimp only
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma poly2 (y : ℝ) (hy : 0 ≤ y) {r l : ℝ}
    (hr : r=(12+y) ∨ r=(12+y)+1) (hl : l=2 ∨ l=2-1) :
    polyTest (12+y) r 2 l 0 := by
  rcases hr with rfl|rfl <;> rcases hl with rfl|rfl
  all_goals
    unfold polyTest longH longL longK
    dsimp only
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma poly4 (y : ℝ) (hy : 0 ≤ y) {r l : ℝ}
    (hr : r=(12+y) ∨ r=(12+y)+1) (hl : l=(12+y) ∨ l=(12+y)-1) :
    polyTest (12+y) r (12+y) l (-1) := by
  rcases hr with rfl|rfl <;> rcases hl with rfl|rfl
  all_goals
    unfold polyTest longH longL longK
    dsimp only
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
theorem poly_all {m r t l : ℕ} (hm : 12 ≤ m) (hr : r=m ∨ r=m+1) (ht : t ≤ m)
    (hl : l ≤ t) (hg : t ≤ l+1) :
    polyTest m r t l (edge m t) := by
  have hy : (0:ℝ) ≤ m-12 := by
    have : (12:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hr' : (r:ℝ) = m ∨ (r:ℝ) = m+1 := by exact_mod_cast hr
  have hl' : (l:ℝ) = t ∨ (l:ℝ) = t-1 := by
    by_cases he : l=t
    · exact .inl (by rw [he])
    have : (t:ℝ) = l+1 := by exact_mod_cast (show t=l+1 by omega)
    right; linarith
  have h0 : (12:ℝ)+(m-12)=m := by ring
  have ha : (r:ℝ) = 12+(m-12) ∨ (r:ℝ) = 12+(m-12)+1 := by rw [h0]; exact hr'
  by_cases e : t=0
  · subst t
    have : l=0 := by omega
    subst l
    simpa only [h0,Nat.cast_zero,edge,if_pos] using poly0 _ hy ha
  by_cases g : t=m
  · subst t
    have hh := poly4 _ hy ha (l:=l) (by rw [h0]; exact hl')
    rw [h0] at hh
    rw [edge,if_neg e,if_pos rfl]; exact hh
  rw [edge,if_neg e,if_neg g]
  by_cases h1 : t=1
  · subst t
    rw [Nat.cast_one] at hl' ⊢
    simpa only [h0] using poly1 _ hy ha hl'
  by_cases h2 : t=2
  · subst t
    push_cast at hl' ⊢
    simpa only [h0] using poly2 _ hy ha hl'
  have hx : (3:ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
  have hu : (t:ℝ)+1 ≤ m := by exact_mod_cast (show t+1 ≤ m by omega)
  have hb : (4:ℝ)+(t-3)+(m-t-1)=m := by ring
  have hc : (3:ℝ)+(t-3)=t := by ring
  have h := poly3 (t-3) (m-t-1) (by linarith) (by linarith) (l:=l) (r:=r)
    (by rw [hb]; exact hr') (by rw [hc]; exact hl')
  rw [hb,hc] at h
  exact h

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
theorem certificates {m r : ℕ} (hm : 3 ≤ m) (hr : r=m ∨ r=m+1) : Cert m r := by
  by_cases h : m < 12
  · exact cert_small hm h hr
  refine ⟨largeK m,largeH m,largeL m,raw_large (by omega),?_,?_⟩
  · intro t ht
    simp only [largeK,largeH,largeL,if_pos ht]
    refine ⟨?_,long_test (by omega) (by omega) ht (poly_all (by omega) hr ht le_rfl (by omega)),
      fun hp => long_test (by omega) (by omega) (by omega)
        (poly_all (by omega) hr ht (by omega) (by omega))⟩
    have hs : (t:ℝ) < m+1 := by exact_mod_cast (show t < m+1 by omega)
    exact mul_pos (by norm_num) (sub_pos.mpr ((div_lt_one (by positivity)).mpr hs))
  intro t ht
  simp [largeK,largeH,largeL,ht.not_ge]

end DivisorProfiles

/-! ## Changing a single side -/

namespace DivisorProfiles
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {r : ι → ℕ}

lemma linear_diff (s : ι → ℕ) (v : ι → ℝ) (x y : ι → ℕ) :
    linearStat s v x - linearStat s v y = ∑ i, v i*((x i:ℝ)-y i) := by
  rw [linearStat,linearStat,← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  unfold cen
  ring

set_option maxHeartbeats 1600000 in
lemma coord_projection (hw : Good w) (hr : Valid r) (j : ι) {m : ℕ} (hm : 3 ≤ m)
    (hj : r j=m ∨ r j=m+1) (v : ι → ℝ) (hj0 : v j = 0) (hv : ∑ i, ((r i:ℝ)*v i)^2 ≤ 1) :
    ∑ i, v i * (-delta w r j m i) ≤ coeff m (r j) * 3 * bias w r j / (r j:ℝ)^2 := by
  have hv' : ∑ i, (((rest r j i):ℝ)*v i)^2 ≤ 1 := by
    apply le_trans _ hv
    apply sum_le_sum; intro i _
    by_cases hi : i=j
    · simp [hi,hj0]
    simp [rest,Function.update_of_ne hi]
  rw [bias_self hw]
  apply le_trans _ (cert_bound (rest r j) w v j (by omega : 0 < r j) (certificates hm hj) hv')
  simp only [linear_diff,sum_mul,pair_sum]
  apply sum_le_sum; intro i _
  by_cases hi : i=j
  · simp [hi,hj0,pairAv,av]
  rw [delta_other hw hr hi hm,mul_neg,← neg_mul]
  rw [← pair_mul]
  apply le_of_eq
  apply pair_congr; intro x _ y _
  ring

noncomputable def lateral (w : ι → ℝ) (r : ι → ℕ) (j : ι) (m : ℕ)
    (v : ι → ℝ) (M : ι → ℕ) :=
  ∑ i, if i=j then 0 else v i / (M i:ℝ) * delta w r j m i

set_option maxHeartbeats 1600000 in
lemma projection_scaled (hw : Good w) (hr : Valid r) (j : ι) {m : ℕ} (hm : 3 ≤ m)
    (hj : r j=m ∨ r j=m+1) (v : ι → ℝ) (M : ι → ℕ) (hM : ∀ i, r i ≤ M i)
    {c : ℝ} (hc : c^2 * (∑ i, v i^2) ≤ 1) :
    c * lateral w r j m v M ≤ coeff m (r j) * 3 * bias w r j / (r j:ℝ)^2 := by
  let u := fun i => if i=j then 0 else -(c*v i)/(M i:ℝ)
  have hu : ∑ i, ((r i:ℝ)*u i)^2 ≤ 1 := by
    apply le_trans _ hc
    rw [mul_sum]
    apply sum_le_sum; intro i _
    dsimp [u]
    split
    · rw [mul_zero,zero_pow (by decide : 2 ≠ 0)]; positivity
    have h1 := hr.pos i
    have h2 : (r i:ℝ) ≤ M i := by exact_mod_cast hM i
    have h3 := h1.trans_le h2
    rw [mul_pow,div_pow,neg_sq,mul_pow,← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < (M i:ℝ)^2)).mpr
    rw [mul_comm (_ * _) ((M i:ℝ)^2)]
    exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)
  apply le_trans _ (coord_projection hw hr j hm hj u (by simp [u]) hu)
  rw [lateral,mul_sum]
  apply sum_le_sum; intro i _
  dsimp [u]; split <;> exact le_of_eq (by ring)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma projection_sq (hw : Good w) (hr : Valid r) (j : ι) {m : ℕ} (hm : 3 ≤ m)
    (hj : r j=m ∨ r j=m+1) (v : ι → ℝ) (M : ι → ℕ) (hM : ∀ i, r i ≤ M i) :
    lateral w r j m v M ^ 2 ≤
      (∑ i, v i^2) * (coeff m (r j) * 3 * bias w r j / (r j:ℝ)^2)^2 := by
  let S := ∑ i, v i^2
  have hs : 0 ≤ S := sum_nonneg (fun _ _ => sq_nonneg _)
  rcases hs.eq_or_lt with h|h
  · have h0 : ∀ i, v i=0 := by
      intro i
      have hh : (v i)^2 ≤ S := single_le_sum (f:=fun i => v i^2) (fun _ _ => sq_nonneg _) (mem_univ i)
      nlinarith
    simp [lateral,h0]
  have hp := Real.sqrt_pos.2 h
  have he := Real.sq_sqrt hs
  have ha : (1/Real.sqrt S)^2*S ≤ 1 := by rw [div_pow,he]; field_simp; exact le_rfl
  have hb : (- (1/Real.sqrt S))^2*S ≤ 1 := by rw [neg_sq]; exact ha
  have f := projection_scaled hw hr j hm hj v M hM ha
  have g := projection_scaled hw hr j hm hj v M hM hb
  let A := coeff m (r j) * 3 * bias w r j / (r j:ℝ)^2
  have h1 : lateral w r j m v M ≤ Real.sqrt S*A := by
    change 1/Real.sqrt S * _ ≤ A at f
    field_simp at f; linarith
  have h2 : -lateral w r j m v M ≤ Real.sqrt S*A := by
    change -(1/Real.sqrt S) * _ ≤ A at g
    field_simp at g; linarith
  have e := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  change _ ≤ S * A^2
  linarith only [e,congrArg (fun z => z*A^2) he]

end DivisorProfiles

namespace DivisorProfiles
open Finset

noncomputable def fee (m r : ℕ) := coeff m r ^ 2 * ((r:ℝ)^2-1) / (r:ℝ)^4

lemma fee_pos {r : ℕ} (hr : 2 ≤ r) (m : ℕ) : 0 ≤ fee m r :=
  div_nonneg (mul_nonneg (sq_nonneg _) (valid_sq hr).le) (by positivity)

lemma pay {s e f u d : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (hf : 0 ≤ f) (h : u^2 ≤ s*e*f) :
    d*(2*u) ≤ s*e+d^2*f := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [sq_nonneg (s*e-d^2*f),mul_le_mul_of_nonneg_left h (sq_nonneg d)]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {r : ι → ℕ}

noncomputable def probe (w v : ι → ℝ) (M r : ι → ℕ) :=
  ∑ i, 2*(v i/(M i:ℝ))*(bias w r i-431/1000*r i)

noncomputable def partialDiff (f : (ι → ℕ) → ℝ) (r : ι → ℕ) (j : ι) (m : ℕ) :=
  f (edit r j (m+1)) - f (edit r j m)

set_option maxHeartbeats 1600000 in
lemma probe_diff (w v : ι → ℝ) (M r : ι → ℕ) (j : ι) (m : ℕ) :
    partialDiff (probe w v M) r j m = 2*lateral w r j m v M +
      2*(v j / (M j:ℝ)) * (delta w r j m j-431/1000) := by
  rw [partialDiff,probe,probe,← sum_sub_distrib,lateral,mul_sum]
  rw [← sum_erase_add _ _ (mem_univ j)]
  conv_rhs => lhs; rw [← sum_erase_add _ _ (mem_univ j)]
  simp only [↓reduceIte, mul_zero,add_zero]
  congr 1
  · apply sum_congr rfl; intro i hi
    have he := (mem_erase.mp hi).1
    rw [if_neg he,edit_ne _ he,edit_ne _ he,delta]
    ring
  · rw [edit_self,edit_self,delta]
    push_cast
    ring

set_option maxHeartbeats 1600000 in
lemma probe_pay (hw : Good w) (hr : Valid r) (j : ι) (m : ℕ)
    (hj : r j=m ∨ r j=m+1) (v : ι → ℝ) (M : ι → ℕ) (hM : ∀ i, r i ≤ M i)
    (d : ℝ) (hm : d ≠ 0 → 3 ≤ m) (hv : 0 ≤ d*v j) :
    d * partialDiff (probe w v M) r j m ≤
      (∑ i, v i^2)*(9*bias w r j ^ 2 / ((r j:ℝ)^2-1)) + d^2*fee m (r j) := by
  have hu := valid_sq (hr j)
  have hE : 0 ≤ 9*bias w r j ^ 2 / ((r j:ℝ)^2-1) := by positivity
  have hs : 0 ≤ ∑ i, v i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hf := fee_pos (hr j) m
  by_cases hd : d=0
  · rw [hd,zero_mul]; positivity
  have hm' := hm hd
  rw [probe_diff,mul_add]
  apply le_trans (add_le_of_nonpos_right (show d*(2*(v j/(M j:ℝ))*(delta w r j m j-431/1000)) ≤ 0 by
    rw [show d*(2*(v j/(M j:ℝ))*(delta w r j m j-431/1000)) =
      2*(d*v j)/(M j:ℝ)*(delta w r j m j-431/1000) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (delta_diag hw hr j hm'))))
  apply pay hs hE hf
  apply (projection_sq hw hr j hm' hj v M hM).trans_eq
  unfold fee
  have hp := hr.pos j
  field_simp
  <;> ring

set_option maxHeartbeats 1600000 in
lemma probe_total (hw : Good w) (hr : Valid r) (k : ι → ℕ)
    (hj : ∀ j, r j=k j ∨ r j=k j+1) (v : ι → ℝ) (M : ι → ℕ) (hM : ∀ i, r i ≤ M i)
    (d : ι → ℝ) (hm : ∀ j, d j ≠ 0 → 3 ≤ k j) (hv : ∀ j, 0 ≤ d j*v j) :
    ∑ j, d j * partialDiff (probe w v M) r j (k j) ≤
      (∑ i, v i^2) + ∑ j, d j^2*fee (k j) (r j) := by
  have h := sum_le_sum (s:=univ) (fun j _ => probe_pay hw hr j _ (hj j) v M hM (d j) (hm j) (hv j))
  rw [sum_add_distrib,← mul_sum] at h
  exact h.trans (add_le_add_left (mul_le_of_le_one_right
    (sum_nonneg fun _ _ => sq_nonneg _) (bias_energy w hr)) _)

end DivisorProfiles

/-! ## Interpolation across unit cells -/

namespace DivisorProfiles
open Finset

variable {ι : Type} [DecidableEq ι]

noncomputable def blend (k : ι → ℕ) (u : ι → ℝ) :
    List ι → ((ι → ℕ) → ℝ) → (ι → ℕ) → ℝ
  | [], f, x => f x
  | i::l, f, x =>
    (1-(u i-k i))*blend k u l f (edit x i (k i)) +
      (u i-k i)*blend k u l f (edit x i (k i+1))

variable (k : ι → ℕ) (u : ι → ℝ) (l : List ι) (f g : (ι → ℕ) → ℝ) (x : ι → ℕ)

lemma blend_const (c : ℝ) : blend k u l (fun _ => c) x = c := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [blend,ih,ih]; ring

lemma blend_add : blend k u l (fun y => f y+g y) x = blend k u l f x + blend k u l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [blend,blend,blend,ih,ih]; ring

lemma blend_sub : blend k u l (fun y => f y-g y) x = blend k u l f x - blend k u l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [blend,blend,blend,ih,ih]; ring

lemma blend_mul (c : ℝ) : blend k u l (fun y => c*f y) x = c*blend k u l f x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [blend,blend,ih,ih]; ring

lemma blend_sum {α : Type} (s : Finset α) (F : (ι → ℕ) → α → ℝ) :
    blend k u l (fun y => ∑ j ∈ s, F y j) x = ∑ j ∈ s, blend k u l (fun y => F y j) x := by
  induction l generalizing x with
  | nil => simp [blend]
  | cons i l ih =>
    rw [blend,ih,ih,mul_sum,mul_sum,← sum_add_distrib]
    simp only [blend]

set_option maxHeartbeats 1600000 in
lemma blend_edit {j : ι} (hj : j ∉ l) (n : ℕ) :
    blend k u l (fun y => f (edit y j n)) x = blend k u l f (edit x j n) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at hj
    rw [blend,blend,ih _ hj.2,ih _ hj.2]
    unfold edit
    rw [Function.update_comm hj.1,Function.update_comm hj.1]

lemma blend_fix {j : ι} (hj : j ∉ l) (F : ℕ → ℝ) :
    blend k u l (fun y => F (y j)) x = F (x j) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at hj
    rw [blend,ih _ hj.2,ih _ hj.2]
    simp only [edit,Function.update_of_ne hj.1]
    ring

set_option maxHeartbeats 1600000 in
lemma blend_coord {j : ι} (hj : j ∈ l) (hl : l.Nodup) (F : ℕ → ℝ) :
    blend k u l (fun y => F (y j)) x =
      (1-(u j-k j))*F (k j)+(u j-k j)*F (k j+1) := by
  induction l generalizing x with
  | nil => simp at hj
  | cons i l ih =>
    rw [blend]
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hj with e|e
    · subst i
      rw [blend_fix _ _ _ _ hi,blend_fix _ _ _ _ hi]
      simp [edit]
    rw [ih _ e hn,ih _ e hn]
    ring

lemma blend_step (i : ι) (hi : i ∉ l) :
    blend k u (i::l) (fun y => partialDiff f y i (k i)) x =
      blend k u l f (edit x i (k i+1)) - blend k u l f (edit x i (k i)) := by
  rw [blend]
  simp only [partialDiff,blend_sub,blend_edit _ _ _ _ _ hi]
  simp only [edit,Function.update_idem]
  ring

end DivisorProfiles

namespace DivisorProfiles
open Finset

variable {ι : Type} [DecidableEq ι]

set_option maxHeartbeats 1600000 in
theorem blend_deriv (k : ι → ℕ) (u : ℝ → ι → ℝ) (d : ι → ℝ) (t : ℝ)
    (hu : ∀ i, HasDerivAt (fun z => u z i) (d i) t)
    (l : List ι) (hl : l.Nodup) (f : (ι → ℕ) → ℝ) (x : ι → ℕ) :
    HasDerivAt (fun z => blend k (u z) l f x)
      (∑ j ∈ l.toFinset, d j * blend k (u t) l (fun y => partialDiff f y j (k j)) x) t := by
  induction l generalizing x with
  | nil => simpa [blend] using hasDerivAt_const t (f x)
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have h := (hu i).sub_const (k i:ℝ)
    have h' := ((h.const_sub 1).mul (ih hn (edit x i (k i)))).add
      (h.mul (ih hn (edit x i (k i+1))))
    rw [List.toFinset_cons,sum_insert (by simpa using hi),blend_step _ _ _ _ _ i hi]
    convert h' using 1 <;> try rfl
    simp only [blend,mul_add,sum_add_distrib,mul_sum]
    simp only [mul_left_comm (d _) (1-(u t i-k i)),mul_left_comm (d _) (u t i-k i)]
    ring

def Cell (k : ι → ℕ) (u : ι → ℝ) : Prop := ∀ i, (k i:ℝ) ≤ u i ∧ u i ≤ (k i:ℝ)+1

set_option maxHeartbeats 1600000 in
lemma blend_order (k : ι → ℕ) (u : ι → ℝ) (h : Cell k u)
    (l : List ι) (f g : (ι → ℕ) → ℝ) (x : ι → ℕ)
    (H : ∀ y : ι → ℕ, (∀ i ∈ l, y i=k i ∨ (y i=k i+1 ∧ (k i:ℝ) < u i)) →
      (∀ i ∉ l, y i=x i) → f y ≤ g y) (hl : l.Nodup) :
    blend k u l f x ≤ blend k u l g x := by
  induction l generalizing x with
  | nil => exact H x (by simp) (by simp)
  | cons i l ih =>
    have ha := h i
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    rw [blend,blend]
    have aux (a : ℕ) (ha : a=k i ∨ (a=k i+1 ∧ (k i:ℝ) < u i)) :
        blend k u l f (edit x i a) ≤ blend k u l g (edit x i a) := by
      apply ih _ _ hn
      intro y hy hz
      apply H y
      · intro j hj; rcases List.mem_cons.mp hj with e|e
        · subst j; rw [hz i hi,edit,Function.update_self]; exact ha
        exact hy j e
      intro j hj
      simp only [List.mem_cons,not_or] at hj
      rw [hz j hj.2,edit,Function.update_of_ne hj.1]
    apply add_le_add (mul_le_mul_of_nonneg_left (aux _ (.inl rfl)) (by linarith))
    rcases ha.1.eq_or_lt with e|e
    · rw [e,sub_self,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (aux _ (.inr ⟨rfl,e⟩)) (by linarith)

lemma cell_alternative {a : ℕ} {z : ℝ} (h : (a:ℝ) ≤ z ∧ z ≤ (a:ℝ)+1) :
    ⌊z⌋₊=a ∨ (z=(a:ℝ)+1 ∧ ⌊z⌋₊=a+1) := by
  rcases h.2.eq_or_lt with e|e
  · right; refine ⟨e,?_⟩; rw [e,← Nat.cast_add_one,Nat.floor_natCast]
  exact .inl (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) h.1) |>.mpr ⟨h.1,e⟩)

set_option maxHeartbeats 1600000 in
lemma blend_canonical (k : ι → ℕ) (u : ι → ℝ) (h : Cell k u)
    (l : List ι) (f : (ι → ℕ) → ℝ) (x : ι → ℕ) :
    blend k u l f x = blend (fun i => ⌊u i⌋₊) u l f x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [blend,blend,ih,ih]
    rcases cell_alternative (h i) with e|⟨e,q⟩
    · rw [e]
    rw [q]
    push_cast
    rw [show u i-(k i:ℝ) = 1 by linarith,show u i-((k i:ℝ)+1)=0 by linarith]
    ring

set_option maxHeartbeats 1600000 in
lemma blend_integer (a : ι → ℕ) (l : List ι) (f : (ι → ℕ) → ℝ) (x : ι → ℕ)
    (hx : ∀ i ∉ l, x i=a i) : blend a (fun i => (a i:ℝ)) l f x = f a := by
  induction l generalizing x with
  | nil =>
    have : x=a := funext fun i => hx i (by simp)
    rw [this];rfl
  | cons i l ih =>
    simp only [blend,sub_self,sub_zero,one_mul,zero_mul,add_zero]
    apply ih
    intro j hj
    by_cases he : j=i
    · simp [edit,he]
    rw [edit,Function.update_of_ne he]
    exact hx j (by simp [he,hj])

end DivisorProfiles

namespace DivisorProfiles
open Finset

set_option maxHeartbeats 1600000 in
lemma stitch (F : ℝ → ℝ) (s : Finset ℝ)
    (h : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 →
      (∀ t ∈ s, t ≤ p ∨ q ≤ t) → F p ≤ F q) :
    ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → F p ≤ F q := by
  classical
  suffices aux : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ z : Finset ℝ, (∀ t ∈ s, a < t → t < b → t ∈ z) → F a ≤ F b from
    fun p q hp hq hr => aux p q hp hq hr s (fun _ ht _ _ => ht)
  intro a b ha hb hc z
  induction z using Finset.induction_on generalizing a b with
  | empty =>
    intro hz
    apply h a b ha hb hc
    intro t ht
    by_contra! he
    exact notMem_empty t (hz t ht he.1 he.2)
  | @insert t z ht ih =>
    intro hz
    by_cases e : a < t ∧ t < b
    · apply le_trans (b:=F t)
      · apply ih a t ha e.1 (e.2.le.trans hc)
        intro u hu hu1 hu2
        exact (mem_insert.mp (hz u hu hu1 (hu2.trans e.2))).resolve_left hu2.ne
      apply ih t b (ha.trans e.1.le) e.2 hc
      intro u hu hu1 hu2
      exact (mem_insert.mp (hz u hu (e.1.trans hu1) hu2)).resolve_left hu1.ne'
    apply ih a b ha hb hc
    intro u hu hu1 hu2
    rcases mem_insert.mp (hz u hu hu1 hu2) with rfl|h'
    · exact False.elim (e ⟨hu1,hu2⟩)
    exact h'

variable {ι : Type}

noncomputable def speed (a b : ι → ℕ) (i : ι) := (b i:ℝ)-a i

noncomputable def posAt (a b : ι → ℕ) (t : ℝ) (i : ι) := (a i:ℝ)+t*speed a b i

lemma pos_deriv (a b : ι → ℕ) (t : ℝ) (i : ι) :
    HasDerivAt (fun z => posAt a b z i) (speed a b i) t := by
  simpa [posAt] using ((hasDerivAt_id' t).mul_const (speed a b i)).const_add (a i:ℝ)

set_option maxHeartbeats 1600000 in
lemma pos_bounds (a b : ι → ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    ((min (a i) (b i) : ℕ):ℝ) ≤ posAt a b t i ∧ posAt a b t i ≤ (max (a i) (b i) : ℕ) := by
  obtain ⟨ht,hu⟩ := ht
  unfold posAt speed
  push_cast
  rcases le_total (a i:ℝ) (b i:ℝ) with h|h
  · rw [min_eq_left h,max_eq_right h]
    constructor <;> nlinarith
  rw [min_eq_right h,max_eq_left h]
  constructor <;> nlinarith

set_option maxHeartbeats 1600000 in
lemma pos_between (a b : ι → ℕ) {p q t : ℝ} (ht : t ∈ Set.Icc p q) (i : ι) :
    min (posAt a b p i) (posAt a b q i) ≤ posAt a b t i ∧
    posAt a b t i ≤ max (posAt a b p i) (posAt a b q i) := by
  obtain ⟨ht,hu⟩ := ht
  unfold posAt
  rcases le_total 0 (speed a b i) with e|e
  · exact ⟨min_le_of_left_le (by nlinarith),le_max_of_le_right (by nlinarith)⟩
  exact ⟨min_le_of_right_le (by nlinarith),le_max_of_le_left (by nlinarith)⟩

variable [Fintype ι]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma stitch_cells (a b : ι → ℕ) (F : ℝ → ℝ)
    (h : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 →
      ∀ k : ι → ℕ, (∀ i, min (a i) (b i) ≤ k i) → (∀ t ∈ Set.Icc p q, Cell k (posAt a b t)) → F p ≤ F q) :
    F 0 ≤ F 1 := by
  classical
  let grid := univ.biUnion (fun i => (range (max (a i) (b i)+1)).image
    (fun n : ℕ => ((n:ℝ)-a i)/speed a b i))
  apply stitch F grid _ 0 1 le_rfl zero_lt_one le_rfl
  intro p q hp hpq hq hg
  let k := fun i => ⌊min (posAt a b p i) (posAt a b q i)⌋₊
  apply h p q hp hpq hq k
  · intro i
    apply Nat.le_floor
    exact le_min (pos_bounds a b (t:=p) ⟨hp,hpq.le.trans hq⟩ i).1
      (pos_bounds a b (t:=q) ⟨hp.trans hpq.le,hq⟩ i).1
  intro t ht i
  have ha := pos_bounds a b (t:=p) ⟨hp,hpq.le.trans hq⟩ i
  have hb := pos_bounds a b (t:=q) ⟨hp.trans hpq.le,hq⟩ i
  have ht' := pos_between a b ht i
  have hl : 0 ≤ min (posAt a b p i) (posAt a b q i) :=
    le_min ((Nat.cast_nonneg _).trans ha.1) ((Nat.cast_nonneg _).trans hb.1)
  refine ⟨(Nat.floor_le hl).trans ht'.1,ht'.2.trans ?_⟩
  by_contra! he
  have hf : min (posAt a b p i) (posAt a b q i) < (k i:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : k i+1 < max (a i) (b i)+1 := by
    have hz := he.trans_le (max_le ha.2 hb.2)
    have hu : k i+1 < max (a i) (b i) := by exact_mod_cast hz
    omega
  have hh := hg _ (mem_biUnion.mpr ⟨i,mem_univ i,mem_image.mpr ⟨k i+1,mem_range.mpr hj,rfl⟩⟩)
  push_cast at hh
  unfold posAt at he hf
  rcases le_total 0 (speed a b i) with e|e
  · have h0 := mul_le_mul_of_nonneg_right hpq.le e
    rw [min_eq_left (by linarith)] at hf
    rw [max_eq_right (by linarith)] at he
    have e' : 0 < speed a b i := lt_of_le_of_ne e (by intro hn; rw [← hn] at he hf; linarith)
    rw [div_le_iff₀ e',le_div_iff₀ e'] at hh
    rcases hh with hh|hh <;> linarith
  have h0 := mul_le_mul_of_nonpos_right hpq.le e
  rw [min_eq_right (by linarith)] at hf
  rw [max_eq_left (by linarith)] at he
  have e' : speed a b i < 0 := lt_of_le_of_ne e (by intro hn; rw [hn] at he hf; linarith)
  rw [div_le_iff_of_neg e',le_div_iff_of_neg e'] at hh
  rcases hh with hh|hh <;> linarith

end DivisorProfiles

namespace DivisorProfiles
open Finset

noncomputable def avgFee (m : ℕ) := (fee m m + fee m (m+1))/2

noncomputable def baseFee (n : ℕ) := ∑ k ∈ range n, avgFee k

noncomputable def charge (m : ℕ) (z : ℝ) :=
  baseFee m + (z-m)*fee m m + (z-m)^2*((fee m (m+1)-fee m m)/2)

noncomputable def slopeFee (m : ℕ) (z : ℝ) :=
  (1-(z-m))*fee m m+(z-m)*fee m (m+1)

lemma charge_cast (n : ℕ) : charge n n = baseFee n := by simp [charge]

lemma charge_floor {m : ℕ} {z : ℝ} (h : (m:ℝ) ≤ z ∧ z ≤ (m:ℝ)+1) :
    charge m z = charge ⌊z⌋₊ z := by
  rcases cell_alternative h with e|⟨e,g⟩
  · rw [e]
  rw [g,e]
  unfold charge baseFee
  rw [sum_range_succ]
  unfold avgFee
  push_cast; ring

set_option maxHeartbeats 1600000 in
lemma charge_deriv {u : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt u d t) (m : ℕ) :
    HasDerivAt (fun z => charge m (u z)) (d*slopeFee m (u t)) t := by
  have h1 := h.sub_const (m:ℝ)
  have h2 := (((h1.mul_const (fee m m)).const_add (baseFee m)).add
    ((h1.mul h1).mul_const ((fee m (m+1)-fee m m)/2)))
  simp only [charge,sq]
  convert h2 using 1 <;> try rfl
  unfold slopeFee
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def credit (a b k : ι → ℕ) (v : ι → ℝ) (t : ℝ) :=
  t*(∑ i, v i^2)+∑ i, speed a b i * charge (k i) (posAt a b t i)

set_option maxHeartbeats 1600000 in
lemma credit_deriv (a b k : ι → ℕ) (v : ι → ℝ) (t : ℝ) :
    HasDerivAt (credit a b k v)
      ((∑ i, v i^2)+∑ i, speed a b i ^ 2 * slopeFee (k i) (posAt a b t i)) t := by
  have h (i : ι) : HasDerivAt (fun z => speed a b i * charge (k i) (posAt a b z i))
      (speed a b i ^ 2 * slopeFee (k i) (posAt a b t i)) t := by
    rw [sq,mul_assoc]
    exact (charge_deriv (pos_deriv a b t i) (k i)).const_mul _
  have g := (hasDerivAt_id' t).mul_const (∑ i, v i^2)
  rw [one_mul] at g
  exact g.add (HasDerivAt.fun_sum (u:=univ) (fun i _ => h i))

def Allowed (a b : ι → ℕ) := Valid a ∧ Valid b ∧
  ∀ i, a i ≠ b i → 3 ≤ min (a i) (b i) ∧ 3*max (a i) (b i) < 5*min (a i) (b i)

noncomputable def cap (a b : ι → ℕ) (i : ι) := max (a i) (b i)


end DivisorProfiles

namespace DivisorProfiles
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a b k : ι → ℕ} {v w : ι → ℝ}

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
lemma derivative_bound (hw : Good w) (hab : Allowed a b) (hv : ∀ i, 0 ≤ speed a b i*v i)
    (hk : ∀ i, min (a i) (b i) ≤ k i) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : Cell k (posAt a b t)) :
    ∑ j, speed a b j * blend k (posAt a b t) univ.toList
      (fun y => partialDiff (probe w v (cap a b)) y j (k j)) a ≤
    (∑ i, v i^2)+∑ i, speed a b i ^ 2 * slopeFee (k i) (posAt a b t i) := by
  let f := fun y => ∑ j, speed a b j * partialDiff (probe w v (cap a b)) y j (k j)
  let g := fun y : ι → ℕ => (∑ i, v i^2)+∑ j, speed a b j ^ 2 * fee (k j) (y j)
  have aux : ∀ y : ι → ℕ,
      (∀ i ∈ univ.toList, y i=k i ∨ (y i=k i+1 ∧ (k i:ℝ) < posAt a b t i)) →
      (∀ i ∉ univ.toList, y i=a i) → f y ≤ g y := by
    intro y hy _
    have hq (i : ι) := hy i (by simp)
    have hh : ∀ i, y i=k i ∨ y i=k i+1 := fun i => (hq i).imp_right And.left
    have h1 : Valid y := by
      intro i
      have := le_trans (le_min (hab.1 i) (hab.2.1 i)) (hk i)
      rcases hh i with h|h <;> omega
    have h2 : ∀ i, y i ≤ cap a b i := by
      intro i
      have h := (pos_bounds a b ht i).2
      unfold cap
      rcases hq i with he|⟨he,hl⟩
      · rw [he]; exact_mod_cast (hc i).1.trans h
      rw [he]
      exact_mod_cast (hl.trans_le h)
    have h3 : ∀ i, speed a b i ≠ 0 → 3 ≤ k i := by
      intro i he
      have hne : a i ≠ b i := fun e => he (by simp [speed,e])
      exact (hab.2.2 i hne).1.trans (hk i)
    exact probe_total hw h1 k hh v (cap a b) h2 (speed a b) h3 hv
  have he := blend_order _ _ hc univ.toList f g a aux (nodup_toList _)
  simp only [f,g,blend_add,blend_sum,blend_mul,blend_const] at he
  apply he.trans_eq
  congr 1
  apply sum_congr rfl; intro i _
  rw [blend_coord _ _ _ _ (j:=i) (by simp) (nodup_toList _) (fee (k i))]
  rfl

noncomputable def net (a b k : ι → ℕ) (w v : ι → ℝ) (t : ℝ) :=
  credit a b k v t - blend k (posAt a b t) univ.toList (probe w v (cap a b)) a

set_option maxHeartbeats 1600000 in
lemma net_mono (hw : Good w) (hab : Allowed a b) (hv : ∀ i, 0 ≤ speed a b i*v i)
    (hk : ∀ i, min (a i) (b i) ≤ k i) {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1)
    (hc : ∀ t ∈ Set.Icc p q, Cell k (posAt a b t)) :
    MonotoneOn (net a b k w v) (Set.Icc p q) := by
  let D := fun t => ((∑ i, v i^2)+∑ i, speed a b i ^ 2 * slopeFee (k i) (posAt a b t i)) -
    ∑ j, speed a b j * blend k (posAt a b t) univ.toList
      (fun y => partialDiff (probe w v (cap a b)) y j (k j)) a
  have hd (t : ℝ) : HasDerivAt (net a b k w v) (D t) t := by
    have H := blend_deriv k (posAt a b) (speed a b) t (pos_deriv a b t)
      univ.toList (nodup_toList _) (probe w v (cap a b)) a
    rw [toList_toFinset] at H
    exact (credit_deriv a b k v t).sub H
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p q)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
  intro t ht
  have h := interior_subset ht
  exact sub_nonneg.mpr (derivative_bound hw hab hv hk ⟨hp.trans h.1,h.2.trans hq⟩ (hc t h))

set_option maxHeartbeats 1600000 in
lemma path_estimate (hw : Good w) (hab : Allowed a b) (hv : ∀ i, 0 ≤ speed a b i*v i) :
    probe w v (cap a b) b - probe w v (cap a b) a ≤
      (∑ i, v i^2)+∑ i, speed a b i * (baseFee (b i)-baseFee (a i)) := by
  let F := fun t => net a b (fun i => ⌊posAt a b t i⌋₊) w v t
  have hn {k : ι → ℕ} {t : ℝ} (h : Cell k (posAt a b t)) :
      net a b k w v t = F t := by
    unfold F net credit
    rw [blend_canonical _ _ h]
    congr 2
    apply sum_congr rfl; intro i _
    rw [charge_floor (h i)]
  have he : F 0 ≤ F 1 := by
    apply stitch_cells a b
    intro p q hp hpq hq k hk hc
    have hu : p ∈ Set.Icc p q := ⟨le_rfl,hpq.le⟩
    have ht : q ∈ Set.Icc p q := ⟨hpq.le,le_rfl⟩
    rw [← hn (hc p hu),← hn (hc q ht)]
    exact net_mono hw hab hv hk hp hq hc hu ht hpq.le
  have h0 : posAt a b 0 = fun i => (a i:ℝ) := by funext i; simp [posAt]
  have h1 : posAt a b 1 = fun i => (b i:ℝ) := by funext i; simp [posAt,speed]
  simp only [F,net,credit,h0,h1,Nat.floor_natCast,charge_cast,
    blend_integer _ univ.toList _ a (by simp),zero_mul,zero_add,one_mul] at he
  simp only [mul_sub,sum_sub_distrib]
  linarith only [he]

end DivisorProfiles

/-! ## The accumulated cost and the contradiction -/

namespace DivisorProfiles
open Finset

set_option maxHeartbeats 1600000 in
lemma fee_step {m : ℕ} (hm : 5 ≤ m) :
    avgFee m ≤ 155/1000*(1/(m:ℝ)-1/((m:ℝ)+1)) := by
  have e : ∀ n, rate m n=390 := by
    intro n; simp [rate,show m ≠ 3 by omega,show m ≠ 4 by omega]
  simp only [avgFee,fee,coeff,e]
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hm
  rw [hx]
  push_cast
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 1600000 in
lemma fee_total {m M : ℕ} (hm : 5 ≤ m) (h : m ≤ M) :
    baseFee M - baseFee m ≤ 155/1000*(1/(m:ℝ)-1/(M:ℝ)) := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have e : baseFee (n+1) = baseFee n+avgFee n := sum_range_succ _ _
    rw [e,Nat.cast_add,Nat.cast_one]
    linarith only [ih,fee_step (hm.trans hn)]

set_option maxHeartbeats 1600000 in
theorem budget_rise {m M : ℕ} (hm : 3 ≤ m) (h : m < M) (hb : 3*M < 5*m) :
    ((M:ℝ)-m)*(baseFee M-baseFee m) ≤ loss m M*(((M:ℝ)-m)/M)^2 := by
  by_cases he : m=3
  · have : M=4 := by omega
    rw [he,this]
    norm_num [loss,baseFee,sum_range_succ,avgFee,fee,coeff,rate]
  by_cases hf : m=4
  · rcases (show M=5 ∨ M=6 by omega) with rfl|rfl <;>
      rw [hf] <;> norm_num [loss,baseFee,sum_range_succ,avgFee,fee,coeff,rate]
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hq : (m:ℝ) < M := by exact_mod_cast h
  have hr := hp.trans hq
  apply (mul_le_mul_of_nonneg_left (fee_total (by omega : 5 ≤ m) h.le) (sub_nonneg.mpr hq.le)).trans_eq
  rw [loss,if_neg he,if_neg hf]
  field_simp
  <;> ring

set_option maxHeartbeats 1600000 in
theorem budget_one {a b : ℕ}
    (h : a ≠ b → 3 ≤ min a b ∧ 3*max a b < 5*min a b) :
    ((b:ℝ)-a)*(baseFee b-baseFee a) ≤ price a b := by
  rcases lt_trichotomy a b with e|e|e
  · obtain ⟨hl,hr⟩ := h e.ne
    simp only [price,min_eq_left e.le,max_eq_right e.le] at *
    exact budget_rise hl e hr
  · simp [price,e]
  obtain ⟨hl,hr⟩ := h e.ne'
  simp only [price,min_eq_right e.le,max_eq_left e.le] at *
  rw [show (b:ℝ)-a = -((a:ℝ)-b) by ring,show baseFee b-baseFee a = -(baseFee a-baseFee b) by ring,
    neg_mul_neg,neg_div,neg_sq]
  exact budget_rise hl e hr

noncomputable def clip (a b : ℕ) (B C : ℝ) :=
  min (431/1000) ((C-B)/((b:ℝ)-a))

set_option maxHeartbeats 1600000 in
lemma clip_facts (a b : ℕ) (B C : ℝ) :
    let d := clip a b B C
    let v := residual a b B C d
    0 ≤ ((b:ℝ)-a)*v ∧
      2*(v/(max a b : ℕ))*(C-431/1000*b) - 2*(v/(max a b : ℕ))*(B-431/1000*a) = 2*v^2 := by
  dsimp only
  by_cases e : (b:ℝ)-a=0
  · have he : (b:ℝ)=a := sub_eq_zero.mp e
    simp only [residual,he,sub_self,mul_zero,sub_zero,zero_mul]
    constructor
    · exact le_rfl
    ring
  have h : 0 ≤ ((b:ℝ)-a)^2*((C-B)/((b:ℝ)-a)-clip a b B C) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (min_le_right _ _))
  have hz : ((b:ℝ)-a)^2*((C-B)/((b:ℝ)-a)-clip a b B C) =
      ((b:ℝ)-a)*(C-B-clip a b B C*((b:ℝ)-a)) := by field_simp
  refine ⟨?_,?_⟩
  · rw [residual,← mul_div_assoc,← hz]
    exact div_nonneg h (by positivity)
  unfold clip residual
  rcases le_total (431/1000) ((C-B)/((b:ℝ)-a)) with hl|hl
  · rw [min_eq_left hl]; ring
  rw [min_eq_right hl,div_mul_cancel₀ _ e]
  simp

end DivisorProfiles

namespace DivisorProfiles
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a b : ι → ℕ} {w : ι → ℝ}

set_option maxHeartbeats 1600000 in
lemma separate_sorted (hw : Good w) (ha : Valid a) (hb : Valid b)
    (hDE : tot a ≤ tot b)
    (heq : ∀ i, outVal (tot a) (a i) (bias w a i) = outVal (tot b) (b i) (bias w b i)) :
    a=b := by
  by_contra hn
  have h := bias_bounds hw ha
  have g := bias_bounds hw hb
  have hab : Allowed a b := by
    refine ⟨ha,hb,fun i hi => ?_⟩
    obtain ⟨h1,h2,h3,_⟩ := side_control h g hDE heq i hi
    exact ⟨le_min h1 h2,h3⟩
  let d := fun i => clip (a i) (b i) (bias w a i) (bias w b i)
  let v := fun i => residual (a i) (b i) (bias w a i) (bias w b i) (d i)
  have hl : ∑ i, price (a i) (b i) < ∑ i, v i^2 :=
    box_separation h g hDE hn heq d (fun _ => min_le_left _ _)
  have hv : ∀ i, 0 ≤ speed a b i*v i := fun i => (clip_facts _ _ _ _).1
  have hu := path_estimate hw hab hv
  have hc : probe w v (cap a b) b-probe w v (cap a b) a = 2*∑ i, v i^2 := by
    rw [probe,probe,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl; intro i _
    exact (clip_facts _ _ _ _).2
  rw [hc] at hu
  have hh : ∑ i, speed a b i*(baseFee (b i)-baseFee (a i)) ≤ ∑ i, price (a i) (b i) :=
    sum_le_sum fun i _ => budget_one (hab.2.2 i)
  linarith only [hh,hl,hu]

theorem profile_inj (hw : Good w) (ha : Valid a) (hb : Valid b)
    (heq : ∀ i, outVal (tot a) (a i) (bias w a i) = outVal (tot b) (b i) (bias w b i)) :
    a=b := by
  rcases le_total (tot a) (tot b) with h|h
  · exact separate_sorted hw ha hb h heq
  exact (separate_sorted hw hb ha h (fun i => (heq i).symm)).symm

end DivisorProfiles

/-! ## The ordered pairs of divisors -/

namespace DivisorProfiles
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def firstOf (w : ι → ℝ) (i : ι) (x y : ι → ℕ) : ℝ :=
  if score w x ≤ score w y then (x i:ℝ) else 0

set_option maxHeartbeats 1600000 in
lemma order_pair {w : ι → ℝ} (hw : Good w) (i : ι) (x y : ι → ℕ) :
    2*(firstOf w i x y+firstOf w i y x) =
      ((x i:ℝ)+y i) - ((x i:ℝ)-y i)*sg (score w x-score w y) +
        (if y=x then 2*(x i:ℝ) else 0) := by
  rcases lt_trichotomy (score w x) (score w y) with e|e|e
  · have en : y ≠ x := fun h => e.ne (by rw [h])
    rw [firstOf,firstOf,if_pos e.le,if_neg e.not_ge,if_neg en,sg,
      if_neg (not_lt.mpr (sub_nonpos.mpr e.le)),if_pos (sub_neg.mpr e)]
    ring
  · have he := hw.inj e; subst y
    simp [firstOf,sg]; ring
  have en : y ≠ x := fun h => e.ne (by rw [h])
  rw [firstOf,firstOf,if_neg e.not_ge,if_pos e.le,if_neg en,sg,if_pos (sub_pos.mpr e)]
  ring

set_option maxHeartbeats 1600000 in
lemma pair_total {α : Type} (s : Finset α) (hs : s.Nonempty) (f : α → α → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, f x y = (s.card:ℝ)^2*pairAv s f := by
  have h := card_pos.mpr hs
  simp only [pairAv,av,div_eq_mul_inv,← sum_mul]
  field_simp

set_option maxHeartbeats 1600000 in
lemma order_total {w : ι → ℝ} {r : ι → ℕ} (hw : Good w) (hr : Valid r) (i : ι) :
    4 * (∑ x ∈ box r, ∑ y ∈ box r, firstOf w i x y) = outVal (tot r) (r i) (bias w r i) := by
  have h := hr.box_ne
  have hx : pairAv (box r) (fun x _ => (x i:ℝ)) = ((r i:ℝ)-1)/2 := by
    simp only [pairAv,av_const h,mean_coord hr]
  have hy : pairAv (box r) (fun _ y => (y i:ℝ)) = ((r i:ℝ)-1)/2 := by
    simp only [pairAv,av_const h,mean_coord hr]
  have hd : pairAv (box r) (fun x y => if y=x then 2*(x i:ℝ) else 0) =
      ((r i:ℝ)-1)/tot r := by
    have e : pairAv (box r) (fun x y => if y=x then 2*(x i:ℝ) else 0) =
        av (box r) (fun x => 2*(x i:ℝ) / tot r) := by
      apply av_congr
      intro x hx'
      simp [av,hx',card_box]
    rw [e,av_div,av_mul,mean_coord hr]; ring
  have hh := pair_congr (s:=box r) (fun x _ y _ => order_pair hw i x y)
  rw [pair_mul,pair_add,← pair_swap (box r) (firstOf w i),pair_add,pair_sub,pair_add,hx,hy,hd] at hh
  rw [pair_total (box r) h (firstOf w i),card_box,outVal]
  have hp := hr.pos_tot
  unfold bias
  field_simp at hh
  linear_combination tot r / 2 * hh

end DivisorProfiles

/-! ## Prime exponents as box coordinates -/

namespace DivisorProfiles
open Finset

def PrimeSet (S : Finset ℕ) := ∀ i : S, Nat.Prime i.val

def encode (S : Finset ℕ) (x : S → ℕ) : ℕ := ∏ i : S, i.val ^ x i

def digits (S : Finset ℕ) (d : ℕ) (i : S) := d.factorization i.val

def sides (S : Finset ℕ) (n : ℕ) (i : S) := digits S n i+1

noncomputable def weights (S : Finset ℕ) (i : S) := Real.log (i.val:ℝ)

variable {S : Finset ℕ} {n d : ℕ}

lemma prime_set (hs : S=n.primeFactors) : PrimeSet S := fun i =>
  Nat.prime_of_mem_primeFactors (n:=n) (by rw [← hs]; exact i.property)

lemma sides_valid (hs : S=n.primeFactors) : Valid (sides S n) := by
  intro i
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp (show i.val ∈ n.primeFactors from by rw [← hs]; exact i.property)
  have := hp.factorization_pos_of_dvd hn hd
  unfold sides digits;omega

lemma encode_pos (hp : PrimeSet S) (x : S → ℕ) : 0 < encode S x :=
  prod_pos (fun i _ => pow_pos (hp i).pos _)

set_option maxHeartbeats 1600000 in
lemma encode_factor (hp : PrimeSet S) (x : S → ℕ) (i : S) :
    (encode S x).factorization i.val = x i := by
  rw [encode,Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
  rw [sum_eq_single i]
  · exact Nat.factorization_pow_self (hp i)
  · intro j _ hji
    rw [(hp j).factorization_pow,Finsupp.single_apply,if_neg (show j.val ≠ i.val by
      exact fun e => hji (Subtype.ext e))]
  · simp

set_option maxHeartbeats 1600000 in
lemma encode_outside (hp : PrimeSet S) (x : S → ℕ) {p : ℕ} (he : p ∉ S) :
    (encode S x).factorization p = 0 := by
  rw [encode,Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
  apply sum_eq_zero; intro j _
  rw [(hp j).factorization_pow,Finsupp.single_apply,if_neg (show j.val ≠ p by
    intro e;exact he (e ▸ j.property))]

lemma encode_inj (hp : PrimeSet S) : Function.Injective (encode S) := by
  intro x y h
  funext i
  rw [← encode_factor hp x i,← encode_factor hp y i,h]

lemma score_encode (hp : PrimeSet S) (x : S → ℕ) :
    score (weights S) x = Real.log (encode S x : ℝ) := by
  unfold score weights encode
  push_cast
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hp i).ne_zero))]
  apply sum_congr rfl
  intro i _
  rw [Real.log_pow,mul_comm]

lemma score_order (hp : PrimeSet S) (x y : S → ℕ) :
    score (weights S) x ≤ score (weights S) y ↔ encode S x ≤ encode S y := by
  rw [score_encode hp,score_encode hp,Real.log_le_log_iff
    (by exact_mod_cast encode_pos hp x) (by exact_mod_cast encode_pos hp y)]
  exact Nat.cast_le

lemma weights_good (hp : PrimeSet S) : Good (weights S) := by
  constructor
  · intro i
    exact Real.log_pos (by exact_mod_cast (hp i).one_lt)
  intro x y h
  exact encode_inj hp (le_antisymm ((score_order hp x y).mp h.le) ((score_order hp y x).mp h.ge))

lemma outside_zero (hs : S=n.primeFactors) {p : ℕ} (he : p ∉ S) : n.factorization p = 0 := by
  rw [← Finsupp.notMem_support_iff,Nat.support_factorization,← hs]; exact he

set_option maxHeartbeats 1600000 in
lemma reconstruct (hs : S=n.primeFactors) (hd : d ∈ n.divisors) :
    encode S (digits S d) = d := by
  have hp := prime_set hs
  have h0 := (encode_pos hp (digits S d)).ne'
  have h1 := (Nat.pos_of_mem_divisors hd).ne'
  obtain ⟨ha,hb⟩ := Nat.mem_divisors.mp hd
  have hz := (Nat.factorization_le_iff_dvd h1 hb).mpr ha
  have he : (encode S (digits S d)).factorization = d.factorization := by
    ext p
    by_cases h : p ∈ S
    · exact encode_factor hp (digits S d) ⟨p,h⟩
    rw [encode_outside hp _ h]
    exact (Nat.eq_zero_of_le_zero ((hz p).trans_eq (outside_zero hs h))).symm
  exact Nat.dvd_antisymm ((Nat.factorization_le_iff_dvd h0 h1).mp he.le)
    ((Nat.factorization_le_iff_dvd h1 h0).mp he.ge)

lemma digit_mem (hs : S=n.primeFactors) (hd : d ∈ n.divisors) :
    digits S d ∈ box (sides S n) := by
  apply mem_box.mpr
  intro i
  obtain ⟨ha,hb⟩ := Nat.mem_divisors.mp hd
  exact Nat.lt_succ_of_le (((Nat.factorization_le_iff_dvd (Nat.pos_of_mem_divisors hd).ne' hb).mpr ha)
    i.val)

set_option maxHeartbeats 1600000 in
lemma encode_mem (hn : 0 < n) (hs : S=n.primeFactors) {x : S → ℕ} (hx : x ∈ box (sides S n)) :
    encode S x ∈ n.divisors := by
  have hp := prime_set hs
  refine Nat.mem_divisors.mpr ⟨(Nat.factorization_le_iff_dvd (encode_pos hp x).ne' hn.ne').mp ?_,hn.ne'⟩
  intro p
  by_cases h : p ∈ S
  · have he := encode_factor hp x ⟨p,h⟩
    exact he.trans_le (Nat.le_of_lt_succ (mem_box.mp hx ⟨p,h⟩))
  rw [encode_outside hp _ h]
  exact Nat.zero_le _

set_option maxHeartbeats 1600000 in
theorem divisors_sum (hn : 0 < n) (hs : S=n.primeFactors) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d = ∑ x ∈ box (sides S n), f (encode S x) := by
  symm
  exact sum_bij' (fun x _ => encode S x) (fun d _ => digits S d)
    (fun _ hx => encode_mem hn hs hx) (fun _ hd => digit_mem hs hd)
    (fun x _ => funext (encode_factor (prime_set hs) x))
    (fun _ hd => reconstruct hs hd) (fun _ _ => rfl)

end DivisorProfiles

/-! ## Valuations of the original divisor product -/

namespace DivisorProfiles
open Finset

open OMA.S_oeis_a220849

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a220849.R1.lean#L29-L30 (via LTS Wiki)
lemma prefix_pos (n d : ℕ) : 0 < (∏ e ∈ n.divisors.filter (· ≤ d), e) :=
  prod_pos fun _ he => Nat.pos_of_mem_divisors (mem_filter.mp he).1 

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a220849.R1.lean#L32-L33 (via LTS Wiki)
lemma value_pos (n : ℕ) : 0 < a n :=
  prod_pos fun d _ => prefix_pos n d 

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a220849.R1.lean#L35-L36 (via LTS Wiki)
lemma self_dvd_prefix {n : ℕ} (hn : 0 < n) : n ∣ (∏ e ∈ n.divisors.filter (· ≤ n), e) :=
  dvd_prod_of_mem id (mem_filter.mpr ⟨Nat.mem_divisors_self n hn.ne', le_rfl⟩) 

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a220849.R1.lean#L38-L46 (via LTS Wiki)
set_option maxHeartbeats 1600000 in
lemma support {n : ℕ} (hn : 0 < n) : (a n).primeFactors = n.primeFactors := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (value_pos n).ne', Nat.mem_primeFactors_of_ne_zero hn.ne']
  refine and_congr_right fun hp => ⟨fun hd => ?_, fun hd => ?_⟩
  · obtain ⟨d, _, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨e, he, hpe⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    exact hpe.trans (Nat.dvd_of_mem_divisors (mem_filter.mp he).1)
  · exact hd.trans ((self_dvd_prefix hn).trans
      (dvd_prod_of_mem (fun d => ∏ e ∈ n.divisors.filter (· ≤ d), e) (Nat.mem_divisors_self n hn.ne'))) 


set_option maxHeartbeats 1600000 in
lemma valuation_order {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hs : S=n.primeFactors) (i : S) :
    4*((a n).factorization i.val:ℝ) =
      outVal (tot (sides S n)) (sides S n i) (bias (weights S) (sides S n) i) := by
  have hp := prime_set hs
  rw [← order_total (weights_good hp) (sides_valid hs)]
  have e : ((a n).factorization i.val:ℝ) =
      ∑ d ∈ n.divisors, ∑ c ∈ n.divisors, if c ≤ d then (c.factorization i.val:ℝ) else 0 := by
    rw [a,Nat.factorization_prod_apply (fun d _ => (prefix_pos n d).ne'),Nat.cast_sum]
    apply sum_congr rfl
    intro d _
    rw [Nat.factorization_prod_apply (fun x hx =>
      (Nat.pos_of_mem_divisors (mem_filter.mp hx).1).ne'), Nat.cast_sum, sum_filter]
  rw [e,divisors_sum hn hs]
  conv_rhs => arg 2; rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [divisors_sum hn hs]
  apply sum_congr rfl
  intro x _
  simp only [firstOf,score_order hp,encode_factor hp]

set_option maxHeartbeats 1600000 in
theorem injective_prefix {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (he : a m=a n) : m=n := by
  have hs : m.primeFactors = n.primeFactors := by rw [← support hm,he,support hn]
  have ht : m.primeFactors=m.primeFactors := rfl
  have h := profile_inj (weights_good (prime_set ht)) (sides_valid ht) (sides_valid hs) (by
    intro i
    rw [← valuation_order hm ht,← valuation_order hn hs,he])
  have hd : digits m.primeFactors m = digits m.primeFactors n := by
    funext i; exact Nat.succ.inj (congrFun h i)
  exact (reconstruct ht (Nat.mem_divisors_self m hm.ne')).symm.trans
    ((congrArg (encode m.primeFactors) hd).trans (reconstruct hs (Nat.mem_divisors_self n hn.ne')))

end DivisorProfiles

theorem OMA.solution : type_of% @OMA.S_oeis_a220849.main := by
  intro m n hm hn he
  exact DivisorProfiles.injective_prefix hm hn he
