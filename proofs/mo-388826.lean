import OMAStatements.S_mo_388826
import Mathlib.Tactic.Positivity

-- Credit: @NotAnonymous33

/-!
# A sharp period obstruction and its converse on warped tori

Source: geometricK, https://mathoverflow.net/questions/388826.

Integrate b(t) times the horizontal coefficient over a unit square.
This is b(t)c and is bounded in absolute value by any upper bound for
the pointwise norm on that slice. A Lipschitz norm grows at most
linearly in height. For sufficiency pick a positive smooth envelope R
strictly above |bc| and add sqrt(R² - (bc)²) dy∧dt. This does not change
the period or closedness and realizes exactly the prescribed norm R.
Taking R constant or a multiple of sqrt(1+t²) gives the two criteria.
-/

namespace Warping

open OMA.S_mo_388826 MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section

variable {b : ℝ → ℝ} {c : ℝ} {w : Form} {d : Space → Space → ℝ}

lemma area : volume tile = 1 := by
  rw [tile, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma areaReal : volume.real tile = 1 := by
  simp [Measure.real, area]

set_option maxHeartbeats 650000 in
lemma slice_bound (hw : represents c w) (t K : ℝ)
    (h : ∀ z ∈ tile, sizeAt b w (z,t) ≤ K) : |b t * c| ≤ K := by
  have hv : volume tile < ⊤ := by rw [area]; simp
  have hp : ∀ z ∈ tile, ‖b t * w.C (z,t)‖ ≤ K := by
    intro z hz
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (h z hz)
    unfold sizeAt
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have he := norm_setIntegral_le_of_norm_le_const (f := fun z => b t * w.C (z,t)) hv hp
  rw [integral_const_mul, hw.2.2.2.2 t, areaReal, mul_one, Real.norm_eq_abs] at he
  exact he

lemma rho_smooth : ContDiff ℝ ∞ rho := by
  apply ContDiff.sqrt (by fun_prop)
  intro x
  positivity

lemma rho_sq (x : ℝ) : (rho x)^2 = 1 + x^2 := Real.sq_sqrt (by positivity)

lemma rho_ge (x : ℝ) : 1 ≤ rho x := by
  have hn : 0 ≤ rho x := Real.sqrt_nonneg _
  nlinarith [rho_sq x, sq_nonneg x]

lemma rho_abs (x : ℝ) : |x| ≤ rho x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)

lemma rho_pos (x : ℝ) : 0 < rho x := lt_of_lt_of_le zero_lt_one (rho_ge x)

set_option maxHeartbeats 650000 in
lemma rho_inc (x y : ℝ) : rho x ≤ rho y + |x-y| := by
  have h : y * (x-y) ≤ rho y * |x-y| := by
    calc
      _ ≤ |y * (x-y)| := le_abs_self _
      _ = |y| * |x-y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (rho_abs y) (abs_nonneg _)
  have hr := rho_pos y
  have ha := abs_nonneg (x-y)
  nlinarith [rho_sq x, rho_sq y, sq_abs (x-y)]

lemma rho_lip (x y : ℝ) : |rho x - rho y| ≤ |x-y| := by
  have h := rho_inc y x
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith, by linarith [rho_inc x y]⟩

set_option maxHeartbeats 650000 in
lemma make_form (hb : ContDiff ℝ ∞ b) {R : ℝ → ℝ} (hr : ContDiff ℝ ∞ R)
    (h : ∀ t, |b t * c| < R t) :
    ∃ w, represents c w ∧ ∀ u, sizeAt b w u = R u.2 := by
  let a := fun t => Real.sqrt ((R t)^2 - (b t*c)^2)
  have hpos (t : ℝ) : 0 < (R t)^2 - (b t*c)^2 := by
    have hl := abs_lt.mp (h t)
    nlinarith [mul_pos (sub_pos.mpr hl.2) (show 0 < R t + b t*c by linarith [hl.1])]
  have ha : ContDiff ℝ ∞ a := by
    apply ContDiff.sqrt (by fun_prop)
    exact fun t => (hpos t).ne'
  let v : Form := ⟨fun u => a u.2, fun _ => 0, fun _ => c⟩
  refine ⟨v, ⟨⟨ha.comp contDiff_snd, fun _ _ _ => ⟨rfl,rfl⟩⟩,
    ⟨contDiff_const, fun _ _ _ => ⟨rfl,rfl⟩⟩,
    ⟨contDiff_const, fun _ _ _ => ⟨rfl,rfl⟩⟩, ?_, ?_⟩, ?_⟩
  · intro x y t
    simp [v]
  · intro t
    simp [v, areaReal]
  · intro u
    have ht := le_trans (abs_nonneg _) (h u.2).le
    simp [sizeAt, v, a, Real.sq_sqrt (hpos u.2).le, Real.sqrt_sq ht]

lemma bounded_iff (hb : ContDiff ℝ ∞ b) (c : ℝ) :
    boundedRep b c ↔ ∃ K : ℝ, ∀ t, |b t * c| ≤ K := by
  constructor
  · rintro ⟨w,hw,K,hK⟩
    exact ⟨K, fun t => slice_bound hw t K (fun z _ => hK (z,t))⟩
  · rintro ⟨K,hK⟩
    obtain ⟨w,hw,h⟩ := make_form (c := c) (R := fun _ => K+1) hb contDiff_const
      (fun t => lt_of_le_of_lt (hK t) (lt_add_one _))
    exact ⟨w,hw,K+1,fun u => (h u).le⟩

set_option maxHeartbeats 650000 in
lemma lip_iff (hd : distances d) (hb : ContDiff ℝ ∞ b) (c : ℝ) :
    lipRep d b c ↔ ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |b t * c| ≤ K * rho t := by
  constructor
  · rintro ⟨w,hw,K,hK,h⟩
    obtain ⟨D,hD,h₀⟩ := hd.2
    let M := sizeAt b w 0
    have hp : 0 ≤ M := Real.sqrt_nonneg _
    refine ⟨M+K*D+K, by positivity, ?_⟩
    intro t
    apply slice_bound hw
    intro z hz
    have hi : sizeAt b w (z,t) - M ≤ K * (D + |t|) :=
      (le_abs_self _).trans ((h (z,t) 0).trans (mul_le_mul_of_nonneg_left (h₀ z hz t) hK))
    calc
      sizeAt b w (z,t) ≤ M + K * D + K * |t| := by linarith
      _ ≤ (M + K * D) * rho t + K * rho t :=
        add_le_add (le_mul_of_one_le_right (by positivity) (rho_ge t))
          (mul_le_mul_of_nonneg_left (rho_abs t) hK)
      _ = _ := by ring
  · rintro ⟨K,hK,h⟩
    have hk : 0 < K + 1 := by positivity
    have hr : ContDiff ℝ ∞ (fun t => (K+1) * rho t) := contDiff_const.mul rho_smooth
    obtain ⟨w,hw,he⟩ := make_form (c := c) hb hr
      (fun t => lt_of_le_of_lt (h t) (mul_lt_mul_of_pos_right (lt_add_one _) (rho_pos t)))
    refine ⟨w,hw,K+1,hk.le,?_⟩
    intro u v
    rw [he,he,← mul_sub,abs_mul,abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left ((rho_lip _ _).trans (hd.1 u v)) hk.le

lemma unbounded (K : ℝ) : ∃ t, K < rho t :=
  ⟨K+1, (lt_add_one K).trans_le ((le_abs_self _).trans (rho_abs _))⟩

set_option maxHeartbeats 650000 in
lemma fast (d : Space → Space → ℝ) (hd : distances d) :
    ¬ boundedRep (fun t => 1+t^2) 1 ∧ ¬ lipRep d (fun t => 1+t^2) 1 := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => 1+t^2) := by fun_prop
  rw [bounded_iff hs,lip_iff hd hs]
  constructor
  · rintro ⟨K,hK⟩
    obtain ⟨t,ht⟩ := unbounded K
    have h := hK t
    rw [mul_one, ← rho_sq t, abs_of_nonneg (sq_nonneg _)] at h
    nlinarith [rho_ge t]
  · rintro ⟨K,_,hK⟩
    obtain ⟨t,ht⟩ := unbounded K
    have h := hK t
    rw [mul_one, ← rho_sq t, abs_of_nonneg (sq_nonneg _), sq] at h
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right ht (rho_pos t))

lemma middle (hd : distances d) : ¬ boundedRep rho 1 ∧ lipRep d rho 1 := by
  rw [bounded_iff rho_smooth, lip_iff hd rho_smooth]
  constructor
  · rintro ⟨K,hK⟩
    obtain ⟨t,ht⟩ := unbounded K
    exact (not_lt_of_ge (by simpa [abs_of_pos (rho_pos t)] using hK t : rho t ≤ K)) ht
  · exact ⟨1,zero_le_one,fun t => by simp [abs_of_pos (rho_pos t)]⟩

lemma flat (hd : distances d) :
    boundedRep (fun _ => 1) 1 ∧ lipRep d (fun _ => 1) 1 := by
  have hs : ContDiff ℝ ∞ (fun _ : ℝ => (1:ℝ)) := contDiff_const
  rw [bounded_iff hs,lip_iff hd hs]
  exact ⟨⟨1,fun t => by simp⟩, ⟨1,zero_le_one,fun t => by simpa using rho_ge t⟩⟩

end
end Warping

open Warping in
theorem OMA.solution : type_of% @OMA.S_mo_388826.main := by
  intro d hd
  exact ⟨fun _ c hb _ => ⟨bounded_iff hb c, lip_iff hd hb c⟩, flat hd, middle hd, fast d hd⟩
