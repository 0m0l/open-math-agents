import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2
-- Credit: @para1lel

/-! After pairing the two signs of the height and the two orthogonal
angles, the parameter in the table is an absolute sine. Integrate on a
period centered at a zero of that sine, adding two bins at a time. -/

open Set MeasureTheory
open scoped ENNReal

namespace AngularBins

private def weight (i : ℕ) :=
  ([0,0,0,39,109,224,284,334,369,399,429,454,474,489,514,529,579,609,644,684,739,779,
    804,834,854,874,894,909,929,949,959,974,989,999,1014,1019,1034,1039,1049,1054,1064,1069,
    1079,1084,1094,1094,1099,1114,1119,1119,1124,1134,1134,1134,1134,1144,1149,1149,1149,
    1149,1149,1149,1149,1149] : List ℕ)[i]!

private def total : ℕ → ℕ
  | 0 => 0
  | n+1 => total n + weight n

private lemma total_value : total 64 = 52789 := by decide +kernel

noncomputable section

private def D (α β f θ h : ℝ) :=
  (1:ℝ)^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
  4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
  2*h*f*(1:ℝ)*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
  h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
  4*h^3*(1:ℝ)*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
  4*h^4*f*Real.cos (2*θ) - 4*h^6

private def hit (x : ℝ) := if 0 < x then (1:ℝ≥0∞) else 0

private def F (α β f θ : ℝ) := ∫⁻ h : ℝ, hit (D α β f θ h)

private def W (α f r θ : ℝ) := ∫⁻ h in Ioi (0:ℝ),
  let E := 4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
    h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) + 4*h^4*f*Real.cos (2*θ)-4*h^6
  let y := Real.sin (5*θ+α)
  let b := |2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)+4*h^3*Real.cos (5*θ+α)|
  hit (E+r^2*y^2+r*b) + hit (E+r^2*y^2-r*b)

private lemma measurable_hit : Measurable hit :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

private lemma measurable_F (α β f : ℝ) : Measurable (F α β f) := by
  unfold F
  apply Measurable.lintegral_prod_right
  exact measurable_hit.comp (show Continuous (fun p : ℝ × ℝ => D α β f p.1 p.2) by
    unfold D; fun_prop).measurable

private lemma negate (g : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioi (0:ℝ), g (-h)) = ∫⁻ h in Iio (0:ℝ), g h := by
  rw [← lintegral_indicator measurableSet_Iio, ← lintegral_neg_eq_self ((Iio (0:ℝ)).indicator g),
    ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro h
  simp only [Set.indicator_apply, mem_Ioi, mem_Iio, neg_lt_zero]

private lemma periodic_F (α β f : ℝ) : Function.Periodic (F α β f) Real.pi := by
  intro θ
  unfold F
  rw [← lintegral_neg_eq_self (fun h => hit (D α β f θ h))]
  apply lintegral_congr
  intro h
  congr 1
  have e5 : 5*(θ+Real.pi)+α = (5*θ+α)+(5:ℕ)*Real.pi := by push_cast; ring
  have e3 : 3*(θ+Real.pi)+α = (3*θ+α)+(3:ℕ)*Real.pi := by push_cast; ring
  have e2 : 2*(θ+Real.pi) = 2*θ+(2:ℕ)*Real.pi := by push_cast; ring
  have e2' : 2*(θ+Real.pi)+α+β = (2*θ+α+β)+(2:ℕ)*Real.pi := by push_cast; ring
  unfold D
  rw [e5,e3,e2',e2]
  simp only [Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
  ring

private lemma hit_pair (a b s : ℝ) :
    hit (a + |s| * |b|) + hit (a - |s| * |b|) = hit (a+s*b) + hit (a-s*b) := by
  rw [← abs_mul]
  rcases le_total 0 (s*b) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

private lemma pair (α β f θ : ℝ) : W α f |Real.sin (2*θ+α+β)| θ ≤ F α β f θ := by
  let g (h : ℝ) := hit (D α β f θ h)
  have hg : Measurable g := measurable_hit.comp (show Continuous (D α β f θ) by
    unfold D; fun_prop).measurable
  have he : W α f |Real.sin (2*θ+α+β)| θ = ∫⁻ h in Ioi (0:ℝ), g h + g (-h) := by
    unfold W g
    apply lintegral_congr
    intro h
    dsimp only
    rw [hit_pair, sq_abs]
    unfold D
    congr 2 <;> ring
  rw [he, lintegral_add_left hg, negate]
  have hd : Disjoint (Ioi (0:ℝ)) (Iio 0) := disjoint_left.mpr fun _ ha hb =>
    (not_lt_of_ge (mem_Ioi.mp ha).le) (mem_Iio.mp hb)
  rw [← lintegral_union measurableSet_Iio hd]
  exact setLIntegral_le_lintegral _ _

private def band (G : ℝ → ℝ≥0∞) (a b : ℝ) := ∫⁻ θ in Ioc a b, G θ

private lemma split_band (G : ℝ → ℝ≥0∞) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    band G a c = band G a b + band G b c := by
  have hd : Disjoint (Ioc a b) (Ioc b c) := disjoint_left.mpr fun _ hl hr =>
    (not_lt_of_ge hl.2) hr.1
  unfold band
  rw [← lintegral_union measurableSet_Ioc hd, Ioc_union_Ioc_eq_Ioc hab hbc]

private lemma translate (G : ℝ → ℝ≥0∞) (a b t : ℝ) :
    band (fun θ => G (θ+t)) a b = band G (a+t) (b+t) := by
  unfold band
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_right_eq_self ((Ioc (a+t) (b+t)).indicator G) t]
  apply lintegral_congr
  intro θ
  simp only [Set.indicator_apply, mem_Ioc, add_lt_add_iff_right, add_le_add_iff_right]

/-- Use any half-period that starts between −π and 0. -/
private lemma pair_angles {G : ℝ → ℝ≥0∞} (hg : Measurable G) (hp : Function.Periodic G Real.pi)
    {a : ℝ} (ha : -Real.pi ≤ a) (hb : a ≤ 0) :
    band (fun θ => G θ + G (θ+Real.pi/2)) a (a+Real.pi/2) = band G 0 Real.pi := by
  have sh : band G a 0 = band G (a+Real.pi) Real.pi := by
    have ht := translate G a 0 Real.pi
    simpa only [show (fun θ => G (θ+Real.pi)) = G from funext hp, zero_add] using ht
  have h := Real.pi_pos
  have eq : band (fun θ => G θ + G (θ+Real.pi/2)) a (a+Real.pi/2) =
      band G a (a+Real.pi/2) + band (fun θ => G (θ+Real.pi/2)) a (a+Real.pi/2) :=
    lintegral_add_left hg _
  rw [eq, translate, show a+Real.pi/2+Real.pi/2 = a+Real.pi by ring,
    ← split_band G (by linarith : a ≤ a+Real.pi/2) (by linarith : a+Real.pi/2 ≤ a+Real.pi),
    split_band G hb (by linarith : 0 ≤ a+Real.pi), sh, add_comm,
    ← split_band G (by linarith : 0 ≤ a+Real.pi) (by linarith : a+Real.pi ≤ Real.pi)]

private def d (i : ℕ) : ℝ := i * (Real.pi/256)

private lemma width (i : ℕ) : d (i+1) = d i + Real.pi/256 := by
  unfold d
  push_cast
  ring

private lemma bin_sine {i : ℕ} (hi : i < 64) {x : ℝ} (hl : d i ≤ |x|) (hr : |x| ≤ d (i+1)) :
    |Real.sin (2*x)| ∈ Icc (Real.sin ((i:ℝ)*(Real.pi/128)))
      (Real.sin ((i+1:ℕ)*(Real.pi/128))) := by
  have he : |Real.sin (2*x)| = |Real.sin (2*|x|)| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, abs_neg]
  have hp := Real.pi_pos
  have hb : ((i+1:ℕ):ℝ)*(Real.pi/128) ≤ Real.pi/2 := by
    have : ((i+1:ℕ):ℝ) ≤ 64 := by exact_mod_cast (show i+1 ≤ 64 from hi)
    linarith [mul_le_mul_of_nonneg_right this hp.le]
  unfold d at hl hr
  rw [he, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))]
  constructor
  · apply Real.sin_le_sin_of_le_of_le_pi_div_two _ (by linarith) (by linarith)
    exact le_trans (by linarith : -(Real.pi/2) ≤ 0) (by positivity)
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (le_trans (by linarith : -(Real.pi/2) ≤ 0) (by positivity)) hb (by linarith)

private lemma constant_bound {G : ℝ → ℝ≥0∞} {a b : ℝ} {i : ℕ}
    (hw : b - a = Real.pi/256)
    (h : ∀ x ∈ Ioc a b, ENNReal.ofReal ((weight i:ℝ)/512) ≤ G x) :
    ENNReal.ofReal ((weight i:ℝ)*Real.pi/131072) ≤ band G a b := by
  have he : (weight i:ℝ)*Real.pi/131072 = (weight i:ℝ)/512 * (Real.pi/256) := by ring
  unfold band
  rw [he, ENNReal.ofReal_mul (by positivity), ← hw, ← Real.volume_Ioc,
    ← setLIntegral_const]
  exact setLIntegral_mono' measurableSet_Ioc h

private lemma aggregate {G : ℝ → ℝ≥0∞} {c : ℝ}
    (h : ∀ i < 64, ∀ θ : ℝ, d i ≤ |θ-c| → |θ-c| ≤ d (i+1) →
      ENNReal.ofReal ((weight i:ℝ)/512) ≤ G θ) :
    ∀ n ≤ 64, ENNReal.ofReal ((total n:ℝ)*Real.pi/65536) ≤ band G (c-d n) (c+d n) := by
  intro n hn
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hp := Real.pi_pos
    have hd : 0 ≤ d n := by unfold d; positivity
    have hd' : d n ≤ d (n+1) := by rw [width]; linarith
    have hl : ENNReal.ofReal ((weight n:ℝ)*Real.pi/131072) ≤ band G (c-d (n+1)) (c-d n) := by
      apply constant_bound (by rw [width]; ring)
      rintro θ ⟨ha,hb⟩
      apply h n hn
      · rw [abs_of_nonpos (by linarith : θ-c ≤ 0)]
        linarith
      · rw [abs_of_nonpos (by linarith : θ-c ≤ 0)]
        linarith
    have hr : ENNReal.ofReal ((weight n:ℝ)*Real.pi/131072) ≤ band G (c+d n) (c+d (n+1)) := by
      apply constant_bound (by rw [width]; ring)
      rintro θ ⟨ha,hb⟩
      apply h n hn
      · rw [abs_of_nonneg (by linarith : 0 ≤ θ-c)]
        linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ θ-c)]
        linarith
    have he : (total (n+1):ℝ)*Real.pi/65536 =
        (weight n:ℝ)*Real.pi/131072 + ((total n:ℝ)*Real.pi/65536 + (weight n:ℝ)*Real.pi/131072) := by
      rw [total, Nat.cast_add]
      ring
    rw [he, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      split_band G (by linarith : c-d (n+1) ≤ c-d n) (by linarith : c-d n ≤ c+d (n+1)),
      split_band G (by linarith : c-d n ≤ c+d n) (by linarith : c+d n ≤ c+d (n+1))]
    exact add_le_add hl (add_le_add (ih (by omega)) hr)

private lemma integrate {α β f : ℝ} (ha : α ∈ Icc 0 (Real.pi/2)) (hb : β ∈ Icc 0 Real.pi)
    (table : ∀ i : ℕ, i < 64 → ∀ θ r : ℝ, r ∈ Icc 0 1 →
      r ∈ Icc (Real.sin ((i:ℝ)*(Real.pi/128))) (Real.sin ((i+1:ℕ)*(Real.pi/128))) →
      ENNReal.ofReal ((weight i:ℝ)/512) ≤ W α f r θ + W α f r (θ+Real.pi/2)) :
    ENNReal.ofReal (36/17) < ∫⁻ θ in Icc 0 Real.pi, F α β f θ := by
  let c := -(α+β)/2
  let G := fun θ => F α β f θ + F α β f (θ+Real.pi/2)
  have h (i : ℕ) (hi : i < 64) (θ : ℝ) (hl : d i ≤ |θ-c|) (hr : |θ-c| ≤ d (i+1)) :
      ENNReal.ofReal ((weight i:ℝ)/512) ≤ G θ := by
    have hs := bin_sine hi hl hr
    rw [show 2*(θ-c) = 2*θ+α+β by unfold c; ring] at hs
    refine (table i hi θ _ ⟨abs_nonneg _,Real.abs_sin_le_one _⟩ hs).trans
      (add_le_add (pair α β f θ) ?_)
    have ht := pair α β f (θ+Real.pi/2)
    rw [show 2*(θ+Real.pi/2)+α+β = (2*θ+α+β)+Real.pi by ring, Real.sin_add_pi, abs_neg] at ht
    exact ht
  have hsum := aggregate h 64 le_rfl
  have hc : d 64 = Real.pi/4 := by unfold d; norm_num; ring
  have hp := Real.pi_pos
  have ha' : -Real.pi ≤ c-Real.pi/4 := by unfold c; linarith [ha.2,hb.2]
  have hb' : c-Real.pi/4 ≤ 0 := by unfold c; linarith [ha.1,hb.1]
  unfold G at hsum
  rw [total_value, hc, show c+Real.pi/4 = c-Real.pi/4+Real.pi/2 by ring,
    pair_angles (measurable_F α β f) (periodic_F α β f) ha' hb'] at hsum
  apply lt_of_lt_of_le _ (hsum.trans (lintegral_mono_set Ioc_subset_Icc_self))
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.pi_gt_d4]

end
end AngularBins

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro tab α ha β hb f hf hf'
  exact AngularBins.integrate (f := f) ha hb fun i hi θ r =>
    tab i (Nat.zero_le _) hi α θ f r ⟨hf,hf'⟩
