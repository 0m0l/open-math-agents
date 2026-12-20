import OMAReductions.R_mo_402126_R1
import Mathlib

/-!
Two stars start at `(1, 0)` and `(-1, 0)` and move outward at unit speed unless carried.
If the guardian's speed `g` is at most `1`, then for each star the gap
`d_i · (star_i - guardian)` (with `d_i = ±(1,0)` its direction) never decreases from its initial
value `1`: when the star is carried its integrand is `0`, otherwise it is `1 - d_i · v ≥ 0` because
`|v.1| ≤ g ≤ 1`. So the guardian never meets a star, no star is ever carried, and at time `T` the
stars are at `±(1 + T, 0)`, which differ. Conversely, for `g > 1` the guardian runs right at
speed `g` until it meets star 0 at time `t₁ = 1/(g-1)`, then carries it left at speed `g` and
catches star 1 at `T = (2 + t₁ + g t₁)/(g - 1)`; all integrals are of piecewise constant velocities.
-/

open MeasureTheory intervalIntegral Set OMA.S_mo_402126

theorem st_dir0 : outwardDirection (0 : Fin 2) = ((1 : ℝ), (0 : ℝ)) := by
  simp [outwardDirection]

theorem st_dir1 : outwardDirection (1 : Fin 2) = ((-1 : ℝ), (0 : ℝ)) := by
  have h : 2 * Real.pi * (((1 : Fin 2) : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    ring
  simp only [outwardDirection, h, Real.cos_pi, Real.sin_pi]

theorem st_fst_int {f : ℝ → Plane} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ s in a..b, f s).1 = ∫ s in a..b, (f s).1 := by
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hf
  simpa using h.symm

theorem st_fst_ii {f : ℝ → Plane} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s => (f s).1) volume a b :=
  ⟨hf.1.fst, hf.2.fst⟩

/-- A function equal to `p` up to `t` and to `q` after `t` is interval integrable. -/
theorem st_pw_ii (f : ℝ → Plane) (p q : Plane) (t a b : ℝ)
    (h1 : ∀ s, s ≤ t → f s = p) (h2 : ∀ s, t < s → f s = q) (hat : a ≤ t) (htb : t ≤ b) :
    IntervalIntegrable f volume a b := by
  have hA : IntervalIntegrable f volume a t := by
    refine ⟨?_, ?_⟩
    · exact ((Continuous.integrableOn_Icc (continuous_const : Continuous fun _ : ℝ => p) : IntegrableOn (fun _ => p) (Icc a t) volume)).mono_set
        Ioc_subset_Icc_self |>.congr_fun (fun s hs => (h1 s hs.2).symm) measurableSet_Ioc
    · rw [Ioc_eq_empty (not_lt.mpr hat)]
      exact integrableOn_empty
  have hB : IntervalIntegrable f volume t b := by
    refine ⟨?_, ?_⟩
    · exact ((Continuous.integrableOn_Icc (continuous_const : Continuous fun _ : ℝ => q) : IntegrableOn (fun _ => q) (Icc t b) volume)).mono_set
        Ioc_subset_Icc_self |>.congr_fun (fun s hs => (h2 s hs.1).symm) measurableSet_Ioc
    · rw [Ioc_eq_empty (not_lt.mpr htb)]
      exact integrableOn_empty
  exact hA.trans hB

/-- Integral of such a piecewise constant function from `0` to `x ≥ t ≥ 0`. -/
theorem st_pw_int (f : ℝ → Plane) (p q : Plane) (t x : ℝ)
    (h1 : ∀ s, s ≤ t → f s = p) (h2 : ∀ s, t < s → f s = q) (ht : 0 ≤ t) (hx : t ≤ x) :
    ∫ s in (0 : ℝ)..x, f s = t • p + (x - t) • q := by
  rw [← integral_add_adjacent_intervals (st_pw_ii f p q t 0 t h1 h2 ht le_rfl)
    (st_pw_ii f p q t t x h1 h2 le_rfl hx)]
  have e1 : ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, p := by
    apply integral_congr_ae'
    · exact Filter.Eventually.of_forall fun s hs => h1 s hs.2
    · exact Filter.Eventually.of_forall fun s hs => absurd hs.1 (not_lt.mpr (hs.2.trans ht))
  have e2 : ∫ s in t..x, f s = ∫ s in t..x, q := by
    apply integral_congr_ae'
    · exact Filter.Eventually.of_forall fun s hs => h2 s hs.1
    · exact Filter.Eventually.of_forall fun s hs => absurd hs.1 (not_lt.mpr (hs.2.trans hx))
  rw [e1, e2, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp

/-- Integral of the same function from `0` to `x ≤ t`. -/
theorem st_pw_int_le (f : ℝ → Plane) (p : Plane) (t x : ℝ)
    (h1 : ∀ s, s ≤ t → f s = p) (hx0 : 0 ≤ x) (hx : x ≤ t) :
    ∫ s in (0 : ℝ)..x, f s = x • p := by
  have e1 : ∫ s in (0 : ℝ)..x, f s = ∫ s in (0 : ℝ)..x, p := by
    apply integral_congr_ae'
    · exact Filter.Eventually.of_forall fun s hs => h1 s (hs.2.trans hx)
    · exact Filter.Eventually.of_forall fun s hs => absurd hs.1 (not_lt.mpr (hs.2.trans hx0))
  rw [e1, intervalIntegral.integral_const]
  simp

theorem st_forward (g : ℝ) (h : canReunite 2 g) : 1 < g := by
  obtain ⟨hg0, T, v, c, hT, hvI, hsI, hspeed, hcarry, m, hmeet⟩ := h
  by_contra hle
  push Not at hle
  have hvb : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), |(v t).1| ≤ 1 := by
    filter_upwards [hspeed] with t ht
    have hsq : (v t).1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v t).2]
    rw [abs_le]
    constructor <;> nlinarith
  have hsub : ∀ t ∈ Set.Icc 0 T, uIcc 0 t ⊆ uIcc 0 T := fun t ht => by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
    exact Icc_subset_Icc le_rfl ht.2
  -- the guardian never reaches a star
  have key : ∀ i : Fin 2, ∀ t ∈ Set.Icc 0 T,
      1 ≤ (outwardDirection i).1 * ((starPosition v c i t).1 - (guardianPosition v t).1) := by
    intro i t ht
    have hIs := ((hsI i).mono_set (hsub t ht))
    have hIv := (hvI.mono_set (hsub t ht))
    have hd : (outwardDirection i).1 = 1 ∨ (outwardDirection i).1 = -1 := by
      fin_cases i
      · left; simp [st_dir0]
      · right; simp [st_dir1]
    simp only [starPosition, guardianPosition, Prod.fst_add]
    rw [st_fst_int hIs, st_fst_int hIv]
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t,
        (outwardDirection i).1 * ((starVelocity v c i s).1 - (v s).1) := by
      apply integral_nonneg_of_ae_restrict ht.1
      have hsub' : Set.Icc 0 t ⊆ Set.Icc 0 T := Icc_subset_Icc le_rfl ht.2
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub' hvb] with s hs
      simp only [Pi.zero_apply, starVelocity]
      split_ifs
      · simp
      · have h1 := (abs_le.mp hs)
        rcases hd with h | h
        · rw [h]; nlinarith [h1.1, h1.2]
        · rw [h]; nlinarith [h1.1, h1.2]
    have hlin : ∫ s in (0 : ℝ)..t, (outwardDirection i).1 * ((starVelocity v c i s).1 - (v s).1) =
        (outwardDirection i).1 * ((∫ s in (0 : ℝ)..t, (starVelocity v c i s).1) -
          ∫ s in (0 : ℝ)..t, (v s).1) := by
      rw [intervalIntegral.integral_const_mul, integral_sub (st_fst_ii hIs) (st_fst_ii hIv)]
    rw [hlin] at hnn
    rcases hd with h | h <;> rw [h] at hnn ⊢ <;> linarith
  have nc : ∀ i : Fin 2, ∀ t ∈ Set.Icc 0 T, c t ≠ some i := by
    intro i t ht hct
    have h1 := key i t ht
    rw [hcarry t ht i hct, sub_self, mul_zero] at h1
    linarith
  have hend : ∀ i : Fin 2, (starPosition v c i T).1 = (outwardDirection i).1 * (1 + T) := by
    intro i
    simp only [starPosition, Prod.fst_add]
    rw [st_fst_int (hsI i)]
    have : ∫ s in (0 : ℝ)..T, (starVelocity v c i s).1 = ∫ s in (0 : ℝ)..T, (outwardDirection i).1 := by
      apply integral_congr
      intro s hs
      rw [uIcc_of_le hT.le] at hs
      simp [starVelocity, nc i s hs]
    rw [this, intervalIntegral.integral_const]
    simp
    ring
  have h01 := congrArg Prod.fst ((hmeet 0).trans (hmeet 1).symm)
  rw [hend 0, hend 1, st_dir0, st_dir1] at h01
  simp at h01
  linarith

theorem st_backward (g : ℝ) (hg : 1 < g) : canReunite 2 g := by
  have hg1 : 0 < g - 1 := by linarith
  set t1 : ℝ := 1 / (g - 1) with ht1
  have ht1pos : 0 < t1 := by positivity
  have hgt1 : g * t1 = 1 + t1 := by rw [ht1]; field_simp; ring
  set T : ℝ := (2 + t1 + g * t1) / (g - 1) with hTdef
  have hTt1 : t1 < T := by
    rw [hTdef, lt_div_iff₀ hg1]
    nlinarith
  have hTpos : 0 < T := ht1pos.trans hTt1
  have hTeq : (g - 1) * T = 2 + t1 + g * t1 := by rw [hTdef]; field_simp
  let v : ℝ → Plane := fun s => if s ≤ t1 then ((g : ℝ), (0 : ℝ)) else ((-g : ℝ), (0 : ℝ))
  let c : ℝ → Option (Fin 2) := fun s => if t1 < s then some 0 else none
  have hv1 : ∀ s, s ≤ t1 → v s = ((g : ℝ), (0 : ℝ)) := fun s hs => by simp [v, hs]
  have hv2 : ∀ s, t1 < s → v s = ((-g : ℝ), (0 : ℝ)) := fun s hs => by
    simp [v, not_le.mpr hs]
  have hs01 : ∀ s, s ≤ t1 → starVelocity v c 0 s = ((1 : ℝ), (0 : ℝ)) := fun s hs => by
    simp [starVelocity, c, not_lt.mpr hs, st_dir0]
  have hs02 : ∀ s, t1 < s → starVelocity v c 0 s = ((-g : ℝ), (0 : ℝ)) := fun s hs => by
    simp [starVelocity, c, hs, hv2 s hs]
  have hs1 : ∀ s, starVelocity v c 1 s = ((-1 : ℝ), (0 : ℝ)) := fun s => by
    by_cases hs : t1 < s
    · simp [starVelocity, c, hs, st_dir1]
    · simp [starVelocity, c, hs, st_dir1]
  have hG : ∀ x, t1 ≤ x → guardianPosition v x = t1 • ((g : ℝ), (0 : ℝ)) + (x - t1) • ((-g : ℝ), (0 : ℝ)) :=
    fun x hx => st_pw_int v _ _ t1 x hv1 hv2 ht1pos.le hx
  have hS0 : ∀ x, t1 ≤ x → starPosition v c 0 x =
      ((1 : ℝ), (0 : ℝ)) + (t1 • ((1 : ℝ), (0 : ℝ)) + (x - t1) • ((-g : ℝ), (0 : ℝ))) := by
    intro x hx
    simp only [starPosition, st_dir0]
    rw [st_pw_int _ _ _ t1 x hs01 hs02 ht1pos.le hx]
  have hS1 : ∀ x, starPosition v c 1 x = ((-1 : ℝ), (0 : ℝ)) + x • ((-1 : ℝ), (0 : ℝ)) := by
    intro x
    simp only [starPosition, st_dir1]
    have : ∫ s in (0 : ℝ)..x, starVelocity v c 1 s = ∫ s in (0 : ℝ)..x, ((-1 : ℝ), (0 : ℝ)) :=
      integral_congr fun s _ => hs1 s
    rw [this, intervalIntegral.integral_const]
    simp
  refine ⟨by linarith, T, v, c, hTpos, st_pw_ii v _ _ t1 0 T hv1 hv2 ht1pos.le hTt1.le, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact st_pw_ii _ _ _ t1 0 T hs01 hs02 ht1pos.le hTt1.le
    · exact st_pw_ii _ ((-1 : ℝ), (0 : ℝ)) ((-1 : ℝ), (0 : ℝ)) t1 0 T (fun s _ => hs1 s)
        (fun s _ => hs1 s) ht1pos.le hTt1.le
  · refine Filter.Eventually.of_forall fun t => ?_
    by_cases ht : t ≤ t1
    · rw [hv1 t ht]; ring
    · rw [hv2 t (not_le.mp ht)]; ring
  · intro t ht i hct
    have htt1 : t1 < t := by
      by_contra h
      simp [c, h] at hct
    have hi : i = 0 := by
      simp [c, htt1] at hct
      exact hct.symm
    subst hi
    rw [hS0 t htt1.le, hG t htt1.le]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith [hgt1]
    · simp
  · refine ⟨starPosition v c 1 T, fun i => ?_⟩
    fin_cases i
    · show starPosition v c 0 T = starPosition v c 1 T
      rw [hS0 T hTt1.le, hS1 T]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        nlinarith [hTeq, hgt1]
      · simp
    · rfl

theorem st_two_stars : ∀ g : ℝ, canReunite 2 g ↔ 1 < g :=
  fun g => ⟨st_forward g, st_backward g⟩

theorem OMA.solution : OMA.R_mo_402126_R1.H1 := st_two_stars
