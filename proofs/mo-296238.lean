import OMAStatements.S_mo_296238
import Mathlib

open Set

lemma W15o_p1a (n : ℕ) (hn : 2 ≤ n) :
    let chi : ℚ := 2 - (1 - (n : ℚ)⁻¹)
    0 < chi ∧ ¬ ∃ N : ℕ, 1 ≤ N ∧ chi = 2 / (N : ℚ) := by
  intro chi
  have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℚ) < (n : ℚ)⁻¹ := by positivity
  have hle : (n : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨by simp only [chi]; linarith, ?_⟩
  rintro ⟨N, hN, h⟩
  simp only [chi] at h
  rcases Nat.lt_or_ge N 2 with h2 | h2
  · have h1 : N = 1 := by omega
    subst h1
    rw [Nat.cast_one, div_one] at h
    linarith
  · have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast h2
    have : 2 / (N : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith

lemma W15o_p1b (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    let chi : ℚ := 2 - (1 - (p : ℚ)⁻¹) - (1 - (q : ℚ)⁻¹)
    0 < chi ∧ ((∃ N : ℕ, 1 ≤ N ∧ p ∣ N ∧ q ∣ N ∧ chi = 2 / (N : ℚ)) ↔ p = q) := by
  intro chi
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hchi : chi = (p : ℚ)⁻¹ + (q : ℚ)⁻¹ := by simp only [chi]; ring
  refine ⟨by rw [hchi]; positivity, ?_⟩
  constructor
  · rintro ⟨N, hN, hpN, hqN, h⟩
    rw [hchi] at h
    have hpN' : p ≤ N := Nat.le_of_dvd (by omega) hpN
    have hqN' : q ≤ N := Nat.le_of_dvd (by omega) hqN
    have h1 : (N : ℚ)⁻¹ ≤ (p : ℚ)⁻¹ := inv_anti₀ hp0 (by exact_mod_cast hpN')
    have h2 : (N : ℚ)⁻¹ ≤ (q : ℚ)⁻¹ := inv_anti₀ hq0 (by exact_mod_cast hqN')
    have h3 : 2 / (N : ℚ) = (N : ℚ)⁻¹ + (N : ℚ)⁻¹ := by ring
    have e1 : (p : ℚ)⁻¹ = (N : ℚ)⁻¹ := by linarith
    have e2 : (q : ℚ)⁻¹ = (N : ℚ)⁻¹ := by linarith
    have e3 : (p : ℚ) = (q : ℚ) := inv_injective (e1.trans e2.symm)
    exact_mod_cast e3
  · rintro rfl
    refine ⟨p, by omega, dvd_rfl, dvd_rfl, ?_⟩
    rw [hchi]; ring

lemma W15o_key (L : List ℕ) (hL : ∀ n ∈ L, 2 ≤ n) :
    (L.length : ℚ) / 2 ≤ (L.map fun n : ℕ => (1 : ℚ) - (n : ℚ)⁻¹).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha : (2 : ℚ) ≤ a := by exact_mod_cast hL a (by simp)
    have h2 : (a : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) ha
    have ih' := ih (fun n hn => hL n (by simp [hn]))
    push_cast
    norm_num at h2
    linarith

lemma W15o_p1c (g : ℕ) (L : List ℕ) (hL : ∀ n ∈ L, 2 ≤ n)
    (h : (0 : ℚ) < (2 - 2 * (g : ℚ)) - (L.map fun n : ℕ => (1 : ℚ) - (n : ℚ)⁻¹).sum) :
    g = 0 ∧ L.length ≤ 3 := by
  have key := W15o_key L hL
  have hg : (0 : ℚ) ≤ g := by positivity
  have hlen : (0 : ℚ) ≤ L.length := by positivity
  constructor
  · by_contra hne
    have : (1 : ℚ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    linarith
  · by_contra hlt
    have hlt' : 4 ≤ L.length := by omega
    have : (4 : ℚ) ≤ L.length := by exact_mod_cast hlt'
    linarith

lemma W15o_p2 (L K : ℝ) (p q : ℕ) (f f' f'' : ℝ → ℝ)
    (hL : 0 < L) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hd : ∀ r ∈ Set.Icc 0 L, HasDerivAt f (f' r) r ∧ HasDerivAt f' (f'' r) r ∧ f'' r + K * f r = 0)
    (h0 : f 0 = 0) (hL0 : f L = 0) (hpos : ∀ r ∈ Set.Ioo 0 L, 0 < f r)
    (hf0 : f' 0 = (p : ℝ)⁻¹) (hfL : f' L = -(q : ℝ)⁻¹) : 0 < K ∧ p = q := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hpi : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hqi : (0 : ℝ) < (q : ℝ)⁻¹ := by positivity
  have hfnn : ∀ r ∈ Set.Icc 0 L, 0 ≤ f r := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · rw [← h, h0]
    rcases eq_or_lt_of_le hr.2 with h' | h'
    · rw [h', hL0]
    exact (hpos r ⟨h, h'⟩).le
  constructor
  · by_contra hK
    push Not at hK
    have hmono : MonotoneOn f' (Set.Icc 0 L) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 L)
      · intro r hr
        exact (hd r hr).2.1.continuousAt.continuousWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        exact (hd r (Ioo_subset_Icc_self hr)).2.1.differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        have hr' := hd r (Ioo_subset_Icc_self hr)
        rw [hr'.2.1.deriv]
        have h1 := hfnn r (Ioo_subset_Icc_self hr)
        have h2 : f'' r = -K * f r := by linarith [hr'.2.2]
        rw [h2]
        nlinarith
    have := hmono ⟨le_refl 0, hL.le⟩ ⟨hL.le, le_refl L⟩ hL.le
    rw [hf0, hfL] at this
    linarith
  · let E : ℝ → ℝ := fun r => f' r * f' r + K * (f r * f r)
    have hE : ∀ r ∈ Set.Icc 0 L, HasDerivAt E 0 r := by
      intro r hr
      obtain ⟨h1, h2, h3⟩ := hd r hr
      have hh : HasDerivAt E (f'' r * f' r + f' r * f'' r + K * (f' r * f r + f r * f' r)) r :=
        (h2.mul h2).add ((h1.mul h1).const_mul K)
      have h3' : f'' r = -K * f r := by linarith
      refine hh.congr_deriv ?_
      rw [h3']
      ring
    have hconst := constant_of_has_deriv_right_zero (f := E) (a := 0) (b := L)
      (fun r hr => (hE r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hE r (Ico_subset_Icc_self hr)).hasDerivWithinAt) L ⟨hL.le, le_refl L⟩
    simp only [E, hf0, hfL, h0, hL0] at hconst
    have e1 : (q : ℝ)⁻¹ ^ 2 = (p : ℝ)⁻¹ ^ 2 := by nlinarith
    have e2 : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ := (pow_left_inj₀ hqi.le hpi.le (by norm_num)).mp e1
    have e3 : (q : ℝ) = (p : ℝ) := inv_injective e2
    exact_mod_cast e3.symm

lemma W15o_p3 (K : ℝ) (p : ℕ) (hK : 0 < K) (hp : 1 ≤ p) :
    ∃ (L : ℝ) (f f' f'' : ℝ → ℝ),
        0 < L ∧
        (∀ r ∈ Set.Icc 0 L, HasDerivAt f (f' r) r ∧ HasDerivAt f' (f'' r) r ∧ f'' r + K * f r = 0) ∧
        f 0 = 0 ∧ f L = 0 ∧
        (∀ r ∈ Set.Ioo 0 L, 0 < f r) ∧
        f' 0 = (p : ℝ)⁻¹ ∧ f' L = -(p : ℝ)⁻¹ := by
  obtain ⟨w, hw0, hww⟩ : ∃ w : ℝ, 0 < w ∧ w * w = K :=
    ⟨Real.sqrt K, Real.sqrt_pos.mpr hK, Real.mul_self_sqrt hK.le⟩
  subst hww
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hwne : w ≠ 0 := hw0.ne'
  have hpi : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  refine ⟨Real.pi / w, fun r => (p : ℝ)⁻¹ / w * Real.sin (w * r),
    fun r => (p : ℝ)⁻¹ * Real.cos (w * r),
    fun r => -((p : ℝ)⁻¹ * w) * Real.sin (w * r), by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r _
    refine ⟨?_, ?_, ?_⟩
    · refine ((((hasDerivAt_id' r).const_mul w).sin).const_mul ((p : ℝ)⁻¹ / w)).congr_deriv ?_
      field_simp
    · refine ((((hasDerivAt_id' r).const_mul w).cos).const_mul ((p : ℝ)⁻¹)).congr_deriv ?_
      ring
    · field_simp
      ring
  · simp
  · have : w * (Real.pi / w) = Real.pi := by field_simp
    simp only [this, Real.sin_pi, mul_zero]
  · intro r hr
    have h1 : 0 < w * r := mul_pos hw0 hr.1
    have h2 : w * r < Real.pi := by
      have := hr.2
      rw [lt_div_iff₀ hw0] at this
      linarith
    have := Real.sin_pos_of_pos_of_lt_pi h1 h2
    show 0 < (p : ℝ)⁻¹ / w * Real.sin (w * r)
    positivity
  · simp
  · have : w * (Real.pi / w) = Real.pi := by field_simp
    simp only [this, Real.cos_pi, mul_neg, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_296238.main := by
  refine ⟨⟨fun n hn => W15o_p1a n hn, fun p q hp hq => W15o_p1b p q hp hq,
    fun g L hL h => W15o_p1c g L hL h⟩,
    fun L K p q f f' f'' hL hp hq hd h0 hL0 hpos hf0 hfL =>
      W15o_p2 L K p q f f' f'' hL hp hq hd h0 hL0 hpos hf0 hfL,
    fun K p hK hp => W15o_p3 K p hK hp⟩
