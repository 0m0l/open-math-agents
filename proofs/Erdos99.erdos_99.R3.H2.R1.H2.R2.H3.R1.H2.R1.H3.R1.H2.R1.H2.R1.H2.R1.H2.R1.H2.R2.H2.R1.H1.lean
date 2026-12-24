import OMAReductions.R_Erdos99_erdos_99_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H2.R1.H2.R2.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2.R1.H1)
-- Credit: @Stratkoss

/-!
# Proof of `RimSmoothness`: quantitative `O(D^(-1/4))` exterior turn bound on closed equilateral rims

Elementary Fourier-free proof using the parametrized odd double-tent Wirtinger inequality
with tent width `δ = min(τ/2, 1/100)`: every closed equilateral rim in the sub-Thue window
satisfies `(1 - ⟪v - a, b - v⟫_ℝ) ^ 2 * D ≤ 5 * 10 ^ 7` at every vertex `v ∈ V` for all `n ≥ 10^34`.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace BigTurnProof

open OMA.R_Erdos99_erdos_99_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

lemma succ_exists_V (A V : Finset ℝ²)
    (hVA : V ⊆ A)
    (hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (v u1 u2 : ℝ²) (hv : v ∈ V) (hu1 : u1 ∈ V) (hu2 : u2 ∈ V)
    (d1 : dist v u1 = 1) (d2 : dist v u2 = 1) (hne : u1 ≠ u2) :
    ∃ a, (a = u1 ∨ a = u2) ∧ ∀ r ∈ A, r ≠ v → r ≠ a →
      0 < (a 0 - v 0) * (r 1 - v 1) - (a 1 - v 1) * (r 0 - v 0) := by
  have hu1v : u1 ≠ v := by intro h; rw [h, dist_self] at d1; norm_num at d1
  have hu2v : u2 ≠ v := by intro h; rw [h, dist_self] at d2; norm_num at d2
  have s := side A hsep hD v u1 (hVA hv) (hVA hu1) d1 (hWV v hv) (hWV u1 hu1) u2 u2
    (hVA hu2) (hVA hu2) hu2v (Ne.symm hne) hu2v (Ne.symm hne)
  rcases lt_trichotomy ((u1 0 - v 0) * (u2 1 - v 1) - (u1 1 - v 1) * (u2 0 - v 0)) 0 with
    h | h | h
  · exact ⟨u2, Or.inr rfl,
      left_all A hsep hD v u2 (hVA hv) (hVA hu2) d2 (hWV v hv) (hWV u2 hu2) u1 (hVA hu1) hu1v hne
        (by linarith)⟩
  · rw [h] at s; simp at s
  · exact ⟨u1, Or.inl rfl,
      left_all A hsep hD v u1 (hVA hv) (hVA hu1) d1 (hWV v hv) (hWV u1 hu1) u2 (hVA hu2) hu2v
        (Ne.symm hne) h⟩

lemma rim_cycle_V (A V : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (hVne : V.Nonempty)
    (htwo : ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card) :
    3 ≤ V.card ∧ ∃ c : ℕ → ℝ², (∀ i, c (i + V.card) = c i) ∧
      (∀ i < V.card, ∀ j < V.card, c i = c j → i = j) ∧
      (Finset.range V.card).image c = V ∧
      ∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
        0 < (c (i + 1) 0 - c i 0) * (r 1 - c i 1) - (c (i + 1) 1 - c i 1) * (r 0 - c i 0) := by
  classical
  have hVA : V ⊆ A := fun x hx => ((hV x).mp hx).1
  have hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²) := fun v hv => ((hV v).mp hv).2
  have hne1 : ∀ x y : ℝ², dist x y = 1 → x ≠ y := by
    intro x y h e; rw [e, dist_self] at h; norm_num at h
  have hsp : ∀ v ∈ V, ∃ a ∈ V, dist v a = 1 ∧ ∀ r ∈ A, r ≠ v → r ≠ a →
      0 < (a 0 - v 0) * (r 1 - v 1) - (a 1 - v 1) * (r 0 - v 0) := by
    intro v hv
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) (htwo v hv))
    obtain ⟨hu1V, d1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨hu2V, d2⟩ := Finset.mem_filter.mp hu2
    obtain ⟨a, ha, Pa⟩ := succ_exists_V A V hVA hWV hsep hD v u1 u2 hv hu1V hu2V d1 d2 hne
    rcases ha with rfl | rfl
    · exact ⟨a, hu1V, d1, Pa⟩
    · exact ⟨a, hu2V, d2, Pa⟩
  choose! f hfV hf1 hfP using hsp
  have hfinj : ∀ v ∈ V, ∀ w ∈ V, f v = f w → v = w := by
    intro v hv w hw e
    have Pw := hfP w hw; have dw := hf1 w hw
    rw [← e] at Pw dw
    exact pred_unique A (f v) v w (hVA hv) (hVA hw) (hne1 _ _ (hf1 v hv)) (hne1 _ _ dw)
      (hfP v hv) Pw
  obtain ⟨v0, hv0⟩ := hVne
  have hV3 : 3 ≤ V.card := by
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) (htwo v0 hv0))
    obtain ⟨hu1V, d1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨hu2V, d2⟩ := Finset.mem_filter.mp hu2
    have hsub : ({v0, u1, u2} : Finset ℝ²) ⊆ V := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc : ({v0, u1, u2} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [hne1 _ _ d1, hne1 _ _ d2]
    exact hc ▸ Finset.card_le_card hsub
  obtain ⟨p, hp0, hper, hinj⟩ := cycle_enum V f hfV hfinj v0 hv0
  let c : ℕ → ℝ² := fun n => f^[n] v0
  have hcper : ∀ n, c (n + p) = c n := fun n => hper n
  have hcs : ∀ n, c (n + 1) = f (c n) := fun n => Function.iterate_succ_apply' f n v0
  have hcV : ∀ n, c n ∈ V := by
    intro n; induction n with
    | zero => exact hv0
    | succ n ih => rw [hcs]; exact hfV _ ih
  have hcmod : ∀ n, c n = c (n % p) := by
    have key : ∀ t m, c (m + t * p) = c m := by
      intro t; induction t with
      | zero => intro m; simp
      | succ t ih => intro m; rw [show m + (t + 1) * p = (m + t * p) + p by ring, hcper, ih]
    intro n; have h := key (n / p) (n % p); rw [Nat.mod_add_div'] at h; exact h
  have hcO : ∀ n, c n ∈ (Finset.range p).image c := fun n => by
    rw [hcmod n]; exact Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt _ hp0))
  have hOV : (Finset.range p).image c ⊆ V := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hcV i
  have hprev : ∀ i, f (c (i + (p - 1))) = c i := fun i => by
    rw [← hcs, show i + (p - 1) + 1 = i + p by omega, hcper]
  have hVO : V ⊆ (Finset.range p).image c := by
    intro v hv
    obtain ⟨v', hv'A, hvv'⟩ := hWV v hv
    refine closed_all A _ (hOV.trans hVA) ⟨c 0, hcO 0⟩ ?_ v (hVA hv) _ _
      (expose_all A v v' hv'A hvv')
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨c (i + 1), hcO _, c (i + (p - 1)), hcO _, ?_, ?_, ?_, ?_⟩
    · rw [hcs]; exact Ne.symm (hne1 _ _ (hf1 _ (hcV i)))
    · have h := hf1 _ (hcV (i + (p - 1))); rw [hprev] at h; exact hne1 _ _ h
    · rw [hcs]; exact hfP _ (hcV i)
    · have h := hfP _ (hcV (i + (p - 1))); rw [hprev] at h; exact h
  have hOeq : (Finset.range p).image c = V := Finset.Subset.antisymm hOV hVO
  have hcard : V.card = p := by
    rw [← hOeq, Finset.card_image_of_injOn, Finset.card_range]
    exact fun i hi j hj h => hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  refine ⟨hV3, c, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hcard]; exact hper i
  · intro i hi j hj h; rw [hcard] at hi hj; exact hinj i hi j hj h
  · rw [hcard]; exact hOeq
  · intro i; rw [hcs]; exact ⟨hf1 _ (hcV i), hfP _ (hcV i)⟩

-- ## Angle helpers and RimBridge (`¬OpenRim ∧ ¬BigTurn → HasRim`)

lemma unit_cos_sin_arg (v : ℝ²) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    Real.cos (Complex.arg ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)) = v 0 ∧
    Real.sin (Complex.arg ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)) = v 1 := by
  let z : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  have hre : z.re = v 0 := by simp [z]
  have him : z.im = v 1 := by simp [z]
  have hnsq : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply, hre, him]; linarith
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, hnsq, Real.sqrt_one]
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  have hc := Complex.cos_arg hz0
  have hs := Complex.sin_arg z
  rw [hre, hnorm, div_one] at hc
  rw [him, hnorm, div_one] at hs
  exact ⟨hc, hs⟩

lemma angle_eq_of_cos_sin {x y : ℝ} (hc : Real.cos x = Real.cos y) (hs : Real.sin x = Real.sin y) :
    (x : Real.Angle) = (y : Real.Angle) := by
  have h1 : Real.cos (x - y) = 1 := by
    rw [Real.cos_sub, hc, hs]; nlinarith [Real.sin_sq_add_cos_sq y]
  have h2 : Real.Angle.cos ((x - y : ℝ) : Real.Angle) = Real.Angle.cos (0 : Real.Angle) := by
    rw [Real.Angle.cos_coe, Real.Angle.cos_zero, h1]
  have h3 : ((x - y : ℝ) : Real.Angle) = 0 := by
    rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.mp h2 with h | h <;> simpa using h
  rw [Real.Angle.coe_sub, sub_eq_zero] at h3
  exact h3

lemma rot_step_of_pos_cross (e1 e2 : ℝ²)
    (h1 : e1 0 ^ 2 + e1 1 ^ 2 = 1) (h2 : e2 0 ^ 2 + e2 1 ^ 2 = 1)
    (hcr : 0 < e1 0 * e2 1 - e1 1 * e2 0) :
    let θ := Real.arccos (e1 0 * e2 0 + e1 1 * e2 1)
    0 < θ ∧ θ < Real.pi ∧
    Real.cos θ = e1 0 * e2 0 + e1 1 * e2 1 ∧
    Real.sin θ = e1 0 * e2 1 - e1 1 * e2 0 ∧
    e2 0 = e1 0 * Real.cos θ - e1 1 * Real.sin θ ∧
    e2 1 = e1 0 * Real.sin θ + e1 1 * Real.cos θ := by
  intro θ
  have hid : (e1 0 * e2 0 + e1 1 * e2 1) ^ 2 + (e1 0 * e2 1 - e1 1 * e2 0) ^ 2 = 1 := by
    linear_combination (e2 0 ^ 2 + e2 1 ^ 2) * h1 + h2
  have hlt1 : e1 0 * e2 0 + e1 1 * e2 1 < 1 := by nlinarith [sq_pos_of_pos hcr]
  have hgt1 : -1 < e1 0 * e2 0 + e1 1 * e2 1 := by nlinarith [sq_pos_of_pos hcr]
  have hcos : Real.cos θ = e1 0 * e2 0 + e1 1 * e2 1 :=
    Real.cos_arccos hgt1.le hlt1.le
  have hsin_sq : Real.sin θ ^ 2 = (e1 0 * e2 1 - e1 1 * e2 0) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, hcos, hid]
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hsin : Real.sin θ = e1 0 * e2 1 - e1 1 * e2 0 := by nlinarith
  have hθ_pos : 0 < θ := by
    rw [show (0 : ℝ) = Real.arccos 1 from Real.arccos_one.symm]
    exact Real.arccos_lt_arccos hgt1.le hlt1 le_rfl
  have hθ_lt : θ < Real.pi := by
    rw [show Real.pi = Real.arccos (-1) from Real.arccos_neg_one.symm]
    exact Real.arccos_lt_arccos le_rfl hgt1 hlt1.le
  refine ⟨hθ_pos, hθ_lt, hcos, hsin, ?_, ?_⟩
  · rw [hcos, hsin]; linear_combination -e2 0 * h1
  · rw [hcos, hsin]; linear_combination -e2 1 * h1

lemma sin_pos_iff_of_Ioo {δ : ℝ} (hlo : -Real.pi < δ) (hhi : δ < 2 * Real.pi)
    (hs : 0 < Real.sin δ) : 0 < δ ∧ δ < Real.pi := by
  constructor
  · by_contra hle; push Not at hle
    have hneg : Real.sin δ ≤ 0 := by
      have : Real.sin (-δ) ≥ 0 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith
    linarith
  · by_contra hge; push Not at hge
    have hneg : Real.sin δ ≤ 0 := by
      have : Real.sin (δ - Real.pi) ≥ 0 :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    linarith



-- ## Section 1: Elementary vectors, piecewise integration, and Wirtinger for odd functions

noncomputable def uVec (θ : ℝ) : ℝ² := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
noncomputable def tVec (θ : ℝ) : ℝ² := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

lemma inner_uVec (v : ℝ²) (θ : ℝ) : ⟪v, uVec θ⟫_ℝ = v 0 * Real.cos θ + v 1 * Real.sin θ := by
  rw [inner_coord]; simp [uVec]

lemma inner_tVec (v : ℝ²) (θ : ℝ) : ⟪v, tVec θ⟫_ℝ = v 0 * (-Real.sin θ) + v 1 * Real.cos θ := by
  rw [inner_coord]; simp [tVec]

lemma norm_uVec (θ : ℝ) : ‖uVec θ‖ = 1 := by
  have hsq : ‖uVec θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_coord]
    simp only [uVec, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (uVec θ)]

lemma norm_tVec (θ : ℝ) : ‖tVec θ‖ = 1 := by
  have hsq : ‖tVec θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_coord]
    simp only [tVec, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (tVec θ)]

lemma uVec_add_two_pi (θ : ℝ) : uVec (θ + 2 * Real.pi) = uVec θ := by
  ext i; fin_cases i <;> simp [uVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma tVec_add_two_pi (θ : ℝ) : tVec (θ + 2 * Real.pi) = tVec θ := by
  ext i; fin_cases i <;> simp [tVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma uVec_add_pi (θ : ℝ) : uVec (θ + Real.pi) = -uVec θ := by
  ext i; fin_cases i <;> simp [uVec, Real.cos_add_pi, Real.sin_add_pi]

lemma tVec_add_pi (θ : ℝ) : tVec (θ + Real.pi) = -tVec θ := by
  ext i; fin_cases i <;> simp [tVec, Real.cos_add_pi, Real.sin_add_pi]

lemma hasDerivAt_inner_uVec (v : ℝ²) (θ : ℝ) :
    HasDerivAt (fun τ => ⟪v, uVec τ⟫_ℝ) (⟪v, tVec θ⟫_ℝ) θ := by
  have hfun : (fun τ => ⟪v, uVec τ⟫_ℝ) = fun τ => v 0 * Real.cos τ + v 1 * Real.sin τ := by
    ext τ; exact inner_uVec v τ
  rw [hfun, inner_tVec]
  exact ((Real.hasDerivAt_cos θ).const_mul (v 0)).add ((Real.hasDerivAt_sin θ).const_mul (v 1))

lemma hasDerivAt_inner_tVec (v : ℝ²) (θ : ℝ) :
    HasDerivAt (fun τ => ⟪v, tVec τ⟫_ℝ) (-⟪v, uVec θ⟫_ℝ) θ := by
  have hfun : (fun τ => ⟪v, tVec τ⟫_ℝ) = fun τ => v 0 * (-Real.sin τ) + v 1 * Real.cos τ := by
    ext τ; exact inner_tVec v τ
  rw [hfun, inner_uVec]
  have h1 := ((Real.hasDerivAt_sin θ).neg.const_mul (v 0)).add ((Real.hasDerivAt_cos θ).const_mul (v 1))
  have h2 : v 0 * -Real.cos θ + v 1 * -Real.sin θ = -(v 0 * Real.cos θ + v 1 * Real.sin θ) := by ring
  rwa [h2] at h1

lemma continuous_inner_uVec (v : ℝ²) : Continuous (fun θ => ⟪v, uVec θ⟫_ℝ) :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_inner_uVec v θ).continuousAt

lemma continuous_inner_tVec (v : ℝ²) : Continuous (fun θ => ⟪v, tVec θ⟫_ℝ) :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_inner_tVec v θ).continuousAt

lemma integral_inner_uVec (v : ℝ²) (a b : ℝ) :
    ∫ θ in a..b, ⟪v, uVec θ⟫_ℝ = ⟪v, tVec a⟫_ℝ - ⟪v, tVec b⟫_ℝ := by
  have hd : ∀ θ ∈ Set.uIcc a b, HasDerivAt (fun τ => -⟪v, tVec τ⟫_ℝ) (⟪v, uVec θ⟫_ℝ) θ := by
    intro θ _
    have h := (hasDerivAt_inner_tVec v θ).neg
    rwa [neg_neg] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_inner_uVec v).intervalIntegrable a b)]
  ring

lemma integral_sq_sub_deriv_sq_uVec (v : ℝ²) (a b : ℝ) :
    ∫ θ in a..b, (⟪v, uVec θ⟫_ℝ ^ 2 - ⟪v, tVec θ⟫_ℝ ^ 2) =
      ⟪v, uVec a⟫_ℝ * ⟪v, tVec a⟫_ℝ - ⟪v, uVec b⟫_ℝ * ⟪v, tVec b⟫_ℝ := by
  have hd : ∀ θ ∈ Set.uIcc a b,
      HasDerivAt (fun τ => -(⟪v, uVec τ⟫_ℝ * ⟪v, tVec τ⟫_ℝ))
        (⟪v, uVec θ⟫_ℝ ^ 2 - ⟪v, tVec θ⟫_ℝ ^ 2) θ := by
    intro θ _
    have h := ((hasDerivAt_inner_uVec v θ).mul (hasDerivAt_inner_tVec v θ)).neg
    have h2 : -(⟪v, tVec θ⟫_ℝ * ⟪v, tVec θ⟫_ℝ + ⟪v, uVec θ⟫_ℝ * -⟪v, uVec θ⟫_ℝ) =
        ⟪v, uVec θ⟫_ℝ ^ 2 - ⟪v, tVec θ⟫_ℝ ^ 2 := by ring
    rwa [h2] at h
  have hc : Continuous (fun θ => ⟪v, uVec θ⟫_ℝ ^ 2 - ⟪v, tVec θ⟫_ℝ ^ 2) :=
    ((continuous_inner_uVec v).pow 2).sub ((continuous_inner_tVec v).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)]
  ring

lemma sum_intervalIntegral_range {m : ℕ} (α : ℕ → ℝ) (f : ℝ → ℝ)
    (hf : ∀ i < m, IntervalIntegrable f volume (α i) (α (i + 1))) :
    ∑ i ∈ Finset.range m, ∫ θ in α i..α (i + 1), f θ = ∫ θ in α 0..α m, f θ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => hf i (by omega))]
    have hchain : IntervalIntegrable f volume (α 0) (α k) := by
      clear ih
      induction k with
      | zero => exact IntervalIntegrable.refl
      | succ j ihj =>
        exact (ihj (fun i hi => hf i (by omega))).trans (hf j (by omega))
    exact intervalIntegral.integral_add_adjacent_intervals hchain (hf k (by omega))

lemma norm_uVec_sub_le (θ₁ θ₂ : ℝ) : ‖uVec θ₁ - uVec θ₂‖ ≤ |θ₁ - θ₂| := by
  have h1 : ‖uVec θ₁ - uVec θ₂‖ ^ 2 = 2 - 2 * Real.cos (θ₁ - θ₂) := by
    rw [← real_inner_self_eq_norm_sq, inner_coord]
    simp only [uVec, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]
  have h2 : 2 - 2 * Real.cos (θ₁ - θ₂) ≤ (θ₁ - θ₂) ^ 2 := by
    have hsin : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |(θ₁ - θ₂) / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ ((θ₁ - θ₂) / 2) ^ 2 := by
      simpa [sq_abs] using sq_le_sq.mpr hsin
    have hcos : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have := Real.cos_two_mul' ((θ₁ - θ₂) / 2)
      have hsq2 := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
      rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at this
      linarith
    nlinarith
  have h3 : ‖uVec θ₁ - uVec θ₂‖ ^ 2 ≤ |θ₁ - θ₂| ^ 2 := by rw [sq_abs]; linarith
  nlinarith [norm_nonneg (uVec θ₁ - uVec θ₂), abs_nonneg (θ₁ - θ₂)]

-- ## Section 2: Elementary Wirtinger inequality on `[0, π]` for piecewise-C¹ functions with `g 0 = g π = 0`

/-- On any subinterval `[a, b] ⊆ (0, π)` where `g` has continuous derivative `g'`,
`∫_a^b (g'² - g²) ≥ g(b)² cot(b) - g(a)² cot(a)`. -/
lemma wirtinger_subinterval {g g' : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi)
    (hg : ContinuousOn g (Set.Icc a b))
    (hg' : ContinuousOn g' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) :
    g b ^ 2 * (Real.cos b / Real.sin b) - g a ^ 2 * (Real.cos a / Real.sin a) ≤
      ∫ x in a..b, (g' x ^ 2 - g x ^ 2) := by
  let F : ℝ → ℝ := fun x => g x ^ 2 * (Real.cos x / Real.sin x)
  have hsin_pos : ∀ x ∈ Set.Icc a b, 0 < Real.sin x := fun x hx =>
    Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha hx.1) (lt_of_le_of_lt hx.2 hb)
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    refine (hg.pow 2).mul (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn ?_)
    exact fun x hx => (hsin_pos x hx).ne'
  have hF_deriv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt F (2 * g x * g' x * (Real.cos x / Real.sin x) - g x ^ 2 / Real.sin x ^ 2) x := by
    intro x hx
    have hsne : Real.sin x ≠ 0 := (hsin_pos x ⟨hx.1.le, hx.2.le⟩).ne'
    have hd1 : HasDerivAt (fun t => g t ^ 2) (2 * g x * g' x) x := by
      have h := (hderiv x hx).pow 2
      have h2 : (2 : ℕ) * g x ^ (2 - 1) * g' x = 2 * g x * g' x := by ring
      rw [h2] at h; exact h
    have hd2 : HasDerivAt (fun t => Real.cos t / Real.sin t) (-1 / Real.sin x ^ 2) x := by
      have hq := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hsne
      have h2 : (-Real.sin x * Real.sin x - Real.cos x * Real.cos x) / Real.sin x ^ 2 =
          -1 / Real.sin x ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq x
        field_simp [hsne]; linarith
      rw [h2] at hq; exact hq
    have hm := hd1.mul hd2
    have h3 : 2 * g x * g' x * (Real.cos x / Real.sin x) + g x ^ 2 * (-1 / Real.sin x ^ 2) =
        2 * g x * g' x * (Real.cos x / Real.sin x) - g x ^ 2 / Real.sin x ^ 2 := by ring
    rw [h3] at hm; exact hm
  let dF : ℝ → ℝ := fun x => 2 * g x * g' x * (Real.cos x / Real.sin x) - g x ^ 2 / Real.sin x ^ 2
  have hdF_cont : ContinuousOn dF (Set.Icc a b) := by
    have hcot : ContinuousOn (fun x => Real.cos x / Real.sin x) (Set.Icc a b) :=
      Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn (fun x hx => (hsin_pos x hx).ne')
    have hinv : ContinuousOn (fun x => g x ^ 2 / Real.sin x ^ 2) (Set.Icc a b) :=
      (hg.pow 2).div (Real.continuous_sin.continuousOn.pow 2) (fun x hx => pow_ne_zero 2 (hsin_pos x hx).ne')
    exact (((continuousOn_const.mul hg).mul hg').mul hcot).sub hinv
  have hftc : ∫ x in a..b, dF x = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv
      (hdF_cont.intervalIntegrable_of_Icc hab)
  have hle : ∀ x ∈ Set.Icc a b, dF x ≤ g' x ^ 2 - g x ^ 2 := by
    intro x hx
    have hsne : Real.sin x ≠ 0 := (hsin_pos x hx).ne'
    have hsq : 0 ≤ (g' x - g x * (Real.cos x / Real.sin x)) ^ 2 := sq_nonneg _
    have hid : (g' x ^ 2 - g x ^ 2) - dF x = (g' x - g x * (Real.cos x / Real.sin x)) ^ 2 := by
      dsimp only [dF]
      have h1 := Real.sin_sq_add_cos_sq x
      field_simp [hsne]; linear_combination -g x ^ 2 * h1
    linarith
  have hint_rhs : IntervalIntegrable (fun x => g' x ^ 2 - g x ^ 2) volume a b :=
    ((hg'.pow 2).sub (hg.pow 2)).intervalIntegrable_of_Icc hab
  have hint_mono := intervalIntegral.integral_mono_on hab (hdF_cont.intervalIntegrable_of_Icc hab) hint_rhs hle
  linarith

/-- Telescoping version of `wirtinger_subinterval` over a finite sorted partition `P` of `[a, b] ⊆ (0, π)`:
if `g` is continuous on `[a, b]` and on each piece `(P k, P (k+1))` has a continuous derivative
matching `g'`, then `∫_a^b (g'² - g²) ≥ g(b)² cot(b) - g(a)² cot(a)`. -/
lemma wirtinger_partition {r : ℕ} (P : ℕ → ℝ) (hP_mono : ∀ k < r, P k ≤ P (k + 1))
    (hP_lo : 0 < P 0) (hP_hi : P r < Real.pi)
    (g g' : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (P 0) (P r)))
    (hpiece : ∀ k < r, ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc (P k) (P (k + 1))) ∧
      (∀ x ∈ Set.Ioo (P k) (P (k + 1)), HasDerivAt g (d x) x ∧ g' x = d x)) :
    IntervalIntegrable (fun x => g' x ^ 2 - g x ^ 2) volume (P 0) (P r) ∧
    g (P r) ^ 2 * (Real.cos (P r) / Real.sin (P r)) - g (P 0) ^ 2 * (Real.cos (P 0) / Real.sin (P 0)) ≤
      ∫ x in P 0..P r, (g' x ^ 2 - g x ^ 2) := by
  have hP_le : ∀ i j, i ≤ j → j ≤ r → P i ≤ P j := by
    intro i j hij hjr
    induction j with
    | zero => have hi0 : i = 0 := by omega
              rw [hi0]
    | succ k ih =>
      by_cases hik : i ≤ k
      · exact (ih hik (by omega)).trans (hP_mono k (by omega))
      · have hik1 : i = k + 1 := by omega
        rw [hik1]
  let F : ℝ → ℝ := fun x => g x ^ 2 * (Real.cos x / Real.sin x)
  have hstep : ∀ k < r, IntervalIntegrable (fun x => g' x ^ 2 - g x ^ 2) volume (P k) (P (k + 1)) ∧
      F (P (k + 1)) - F (P k) ≤ ∫ x in P k..P (k + 1), (g' x ^ 2 - g x ^ 2) := by
    intro k hk
    obtain ⟨d, hd_cont, hd_eq⟩ := hpiece k hk
    have hle_k := hP_mono k hk
    have ha_pos : 0 < P k := lt_of_lt_of_le hP_lo (hP_le 0 k (Nat.zero_le _) (by omega))
    have hb_lt : P (k + 1) < Real.pi := lt_of_le_of_lt (hP_le (k + 1) r (by omega) le_rfl) hP_hi
    have hsub : Set.Icc (P k) (P (k + 1)) ⊆ Set.Icc (P 0) (P r) := fun x hx =>
      ⟨(hP_le 0 k (Nat.zero_le _) (by omega)).trans hx.1, hx.2.trans (hP_le (k + 1) r (by omega) le_rfl)⟩
    have hg_k : ContinuousOn g (Set.Icc (P k) (P (k + 1))) := hg.mono hsub
    have hw := wirtinger_subinterval ha_pos hle_k hb_lt hg_k hd_cont (fun x hx => (hd_eq x hx).1)
    have hint_d : IntervalIntegrable (fun x => d x ^ 2 - g x ^ 2) volume (P k) (P (k + 1)) :=
      ((hd_cont.pow 2).sub (hg_k.pow 2)).intervalIntegrable_of_Icc hle_k
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (P k) (P (k + 1)) →
        (g' x ^ 2 - g x ^ 2) = (d x ^ 2 - g x ^ 2) := by
      have hne : ∀ᵐ x ∂volume, x ≠ P (k + 1) := by
        rw [ae_iff]; simp
      filter_upwards [hne] with x hxne hxmem
      rw [Set.uIoc_of_le hle_k] at hxmem
      have hxoo : x ∈ Set.Ioo (P k) (P (k + 1)) := ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hxne⟩
      rw [(hd_eq x hxoo).2]
    have hint_g' : IntervalIntegrable (fun x => g' x ^ 2 - g x ^ 2) volume (P k) (P (k + 1)) :=
      hint_d.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun x hx hmem => (hx hmem).symm))
    have heq_int : ∫ x in P k..P (k + 1), (g' x ^ 2 - g x ^ 2) =
        ∫ x in P k..P (k + 1), (d x ^ 2 - g x ^ 2) :=
      intervalIntegral.integral_congr_ae hae
    exact ⟨hint_g', by rw [heq_int]; exact hw⟩
  have hchain : ∀ k ≤ r, IntervalIntegrable (fun x => g' x ^ 2 - g x ^ 2) volume (P 0) (P k) := by
    intro k hk
    induction k with
    | zero => exact IntervalIntegrable.refl
    | succ j ih => exact (ih (by omega)).trans (hstep j (by omega)).1
  have hint_all := hchain r le_rfl
  have hsum_int : ∑ k ∈ Finset.range r, ∫ x in P k..P (k + 1), (g' x ^ 2 - g x ^ 2) =
      ∫ x in P 0..P r, (g' x ^ 2 - g x ^ 2) :=
    sum_intervalIntegral_range P (fun x => g' x ^ 2 - g x ^ 2) (fun k hk => (hstep k hk).1)
  have htel : ∑ k ∈ Finset.range r, (F (P (k + 1)) - F (P k)) = F (P r) - F (P 0) :=
    Finset.sum_range_sub (fun k => F (P k)) r
  have hsum_le : ∑ k ∈ Finset.range r, (F (P (k + 1)) - F (P k)) ≤
      ∑ k ∈ Finset.range r, ∫ x in P k..P (k + 1), (g' x ^ 2 - g x ^ 2) :=
    Finset.sum_le_sum fun k hk => (hstep k (Finset.mem_range.mp hk)).2
  rw [htel, hsum_int] at hsum_le
  exact ⟨hint_all, hsum_le⟩

/-- Sorting a finite set of interior breakpoints inside `[a, b]` produces a monotone partition
whose open subintervals avoid all breakpoints. -/
lemma exists_partition_avoiding (S : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ (r : ℕ) (P : ℕ → ℝ), P 0 = a ∧ P r = b ∧ (∀ k < r, P k < P (k + 1)) ∧
      ∀ k < r, ∀ x ∈ Set.Ioo (P k) (P (k + 1)), x ∉ S := by
  classical
  let T : Finset ℝ := insert a (insert b (S.filter (fun x => a < x ∧ x < b)))
  let L : List ℝ := T.sort (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := T.pairwise_sort (· ≤ ·)
  have hnodup : L.Pairwise (· ≠ ·) := T.sort_nodup (· ≤ ·)
  have hmemL : ∀ x, x ∈ L ↔ x ∈ T := fun x => T.mem_sort (· ≤ ·)
  have haL : a ∈ L := (hmemL a).mpr (Finset.mem_insert_self _ _)
  have hbL : b ∈ L := (hmemL b).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hlen : 2 ≤ L.length := by
    have hcard : 2 ≤ T.card := by
      have hsub : ({a, b} : Finset ℝ) ⊆ T := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have h2 : ({a, b} : Finset ℝ).card = 2 := by
        rw [Finset.card_pair hab.ne]
      exact h2 ▸ Finset.card_le_card hsub
    rw [Finset.length_sort]; exact hcard
  have hbounds : ∀ x ∈ L, a ≤ x ∧ x ≤ b := by
    intro x hx
    have hxT := (hmemL x).mp hx
    simp only [T, Finset.mem_insert, Finset.mem_filter] at hxT
    rcases hxT with rfl | rfl | ⟨_, h1, h2⟩
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact ⟨h1.le, h2.le⟩
  let r : ℕ := L.length - 1
  have hr1 : r + 1 = L.length := by omega
  let P : ℕ → ℝ := fun k => if h : k < L.length then L[k] else b
  have hP_lt : ∀ i j, i < j → j < L.length → P i < P j := by
    intro i j hij hj
    simp only [P, dif_pos (lt_trans hij hj), dif_pos hj]
    have hle := List.pairwise_iff_getElem.mp hsorted i j (lt_trans hij hj) hj hij
    have hne := List.pairwise_iff_getElem.mp hnodup i j (lt_trans hij hj) hj hij
    exact lt_of_le_of_ne hle hne
  have hP0 : P 0 = a := by
    have h0mem : P 0 ∈ L := by simp only [P, dif_pos (by omega : 0 < L.length)]; exact List.getElem_mem _
    have hle1 : a ≤ P 0 := (hbounds _ h0mem).1
    obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp haL
    by_cases h0 : idx = 0
    · subst h0; simp only [P, dif_pos (by omega : 0 < L.length)]; exact hidx_eq
    · have := hP_lt 0 idx (by omega) hidx
      simp only [P, dif_pos hidx] at this
      linarith
  have hPr : P r = b := by
    have hrmem : P r ∈ L := by simp only [P, dif_pos (by omega : r < L.length)]; exact List.getElem_mem _
    have hle2 : P r ≤ b := (hbounds _ hrmem).2
    obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hbL
    by_cases hr' : idx = r
    · subst hr'; simp only [P, dif_pos (by omega : r < L.length)]; exact hidx_eq
    · have := hP_lt idx r (by omega) (by omega)
      simp only [P, dif_pos hidx] at this
      linarith
  refine ⟨r, P, hP0, hPr, fun k hk => hP_lt k (k + 1) (by omega) (by omega), ?_⟩
  intro k hk x hx hxS
  have hax : a < x := by
    have h0k : P 0 ≤ P k := by
      by_cases hk0 : k = 0
      · subst hk0; exact le_rfl
      · exact (hP_lt 0 k (by omega) (by omega)).le
    linarith [hP0, hx.1]
  have hxb : x < b := by
    have hkr : P (k + 1) ≤ P r := by
      by_cases hkr' : k + 1 = r
      · rw [hkr']
      · exact (hP_lt (k + 1) r (by omega) (by omega)).le
    linarith [hPr, hx.2]
  have hxL : x ∈ L := (hmemL x).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxS, hax, hxb⟩)))
  obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hxL
  have hPidx : P idx = x := by simp only [P, dif_pos hidx]; exact hidx_eq
  rcases lt_or_ge idx (k + 1) with hlt | hge
  · by_cases hle : idx ≤ k
    · rcases eq_or_lt_of_le hle with rfl | hlt2
      · linarith [hx.1]
      · have := hP_lt idx k hlt2 (by omega); linarith [hx.1]
    · omega
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith [hx.2]
    · have := hP_lt (k + 1) idx hgt hidx; linarith [hx.2]

/-- Elementary Wirtinger inequality on `[0, π]`: if `g` is `L`-Lipschitz on `[0, π]` with
`g 0 = 0`, `g π = 0`, and on every open subinterval disjoint from a finite set `S` has a
continuous derivative matching `g'` (with `|g'| ≤ M` everywhere), then `0 ≤ ∫_0^π (g'² - g²)`. -/
lemma wirtinger_zero_pi {g g' : ℝ → ℝ} {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hg0 : g 0 = 0) (hgpi : g Real.pi = 0)
    (hlip : ∀ x y, |g x - g y| ≤ L * |x - y|)
    (hg'_bdd : ∀ x, |g' x| ≤ M)
    (S : Finset ℝ)
    (hpiece : ∀ a b, 0 ≤ a → a < b → b ≤ Real.pi → (∀ x ∈ Set.Ioo a b, x ∉ S) →
      ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc a b) ∧
        ∀ x ∈ Set.Ioo a b, HasDerivAt g (d x) x ∧ g' x = d x) :
    IntervalIntegrable (fun x => g' x ^ 2 - g x ^ 2) volume 0 Real.pi ∧
    0 ≤ ∫ x in (0 : ℝ)..Real.pi, (g' x ^ 2 - g x ^ 2) := by
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 := hlip y x
    have h2 : L * |y - x| < (L + 1) * (ε / (L + 1)) := by
      have : L * |y - x| ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have : (L + 1) * |y - x| < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
      linarith
    have h3 : (L + 1) * (ε / (L + 1)) = ε := mul_div_cancel₀ ε (by linarith)
    linarith
  -- Integrability on [0, π] by partitioning [0, π] avoiding S
  obtain ⟨r0, P0, hP0a, hP0b, hP0lt, hP0av⟩ := exists_partition_avoiding S Real.pi_pos
  have hint_piece : ∀ k < r0, IntervalIntegrable (fun x => g' x ^ 2 - g x ^ 2) volume (P0 k) (P0 (k + 1)) := by
    intro k hk
    have hP0_mono : ∀ i j, i ≤ j → j ≤ r0 → P0 i ≤ P0 j := by
      intro i j hij hjr; induction j with
      | zero => have hi0 : i = 0 := by omega
                rw [hi0]
      | succ t iht =>
        by_cases hit : i ≤ t
        · exact (iht hit (by omega)).trans (hP0lt t (by omega)).le
        · have hit1 : i = t + 1 := by omega
          rw [hit1]
    have ha0 : 0 ≤ P0 k := hP0a ▸ hP0_mono 0 k (Nat.zero_le _) (by omega)
    have hbpi : P0 (k + 1) ≤ Real.pi := hP0b ▸ hP0_mono (k + 1) r0 (by omega) le_rfl
    obtain ⟨d, hd_cont, hd_eq⟩ := hpiece (P0 k) (P0 (k + 1)) ha0 (hP0lt k hk) hbpi (hP0av k hk)
    have hle := (hP0lt k hk).le
    have hint_d : IntervalIntegrable (fun x => d x ^ 2 - g x ^ 2) volume (P0 k) (P0 (k + 1)) :=
      ((hd_cont.pow 2).sub (hg_cont.continuousOn.pow 2)).intervalIntegrable_of_Icc hle
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (P0 k) (P0 (k + 1)) →
        (g' x ^ 2 - g x ^ 2) = (d x ^ 2 - g x ^ 2) := by
      have hne : ∀ᵐ x ∂volume, x ≠ P0 (k + 1) := by rw [ae_iff]; simp
      filter_upwards [hne] with x hxne hxmem
      rw [Set.uIoc_of_le hle] at hxmem
      rw [(hd_eq x ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hxne⟩).2]
    exact hint_d.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun x hx hm => (hx hm).symm))
  have hint_full : IntervalIntegrable (fun x => g' x ^ 2 - g x ^ 2) volume 0 Real.pi := by
    have hch : ∀ k ≤ r0, IntervalIntegrable (fun x => g' x ^ 2 - g x ^ 2) volume (P0 0) (P0 k) := by
      intro k hk; induction k with
      | zero => exact IntervalIntegrable.refl
      | succ j ih => exact (ih (by omega)).trans (hint_piece j (by omega))
    simpa [hP0a, hP0b] using hch r0 le_rfl
  refine ⟨hint_full, ?_⟩
  -- Bound g on [0, π]
  have hg_bdd : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, |g x| ≤ L * Real.pi := by
    intro x hx
    have h := hlip x 0
    rw [hg0, sub_zero, sub_zero, abs_of_nonneg hx.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx.2 hL)
  let B : ℝ := M ^ 2 + (L * Real.pi) ^ 2 + 1
  have hB_pos : 0 < B := by positivity
  have hf_bdd : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, |g' x ^ 2 - g x ^ 2| ≤ B := by
    intro x hx
    have h1 : g' x ^ 2 ≤ M ^ 2 := by simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hg'_bdd x)
    have h2 : g x ^ 2 ≤ (L * Real.pi) ^ 2 := by
      simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hL Real.pi_pos.le)]; exact hg_bdd x hx)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (g' x), sq_nonneg (g x)]
  -- For every ε ∈ (0, π/4), ∫_0^π (g'² - g²) ≥ - (2 B + 2 π L²) * ε
  have hge_eps : ∀ ε : ℝ, 0 < ε → ε < Real.pi / 4 →
      -(2 * B + 2 * Real.pi * L ^ 2) * ε ≤ ∫ x in (0 : ℝ)..Real.pi, (g' x ^ 2 - g x ^ 2) := by
    intro ε hε hεpi
    have hεlt : ε < Real.pi - ε := by linarith
    obtain ⟨r, P, hPa, hPb, hPlt, hPav⟩ := exists_partition_avoiding S hεlt
    have hP_mono : ∀ i j, i ≤ j → j ≤ r → P i ≤ P j := by
      intro i j hij hjr; induction j with
      | zero => have hi0 : i = 0 := by omega
                rw [hi0]
      | succ t iht =>
        by_cases hit : i ≤ t
        · exact (iht hit (by omega)).trans (hPlt t (by omega)).le
        · have hit1 : i = t + 1 := by omega
          rw [hit1]
    have hw := (wirtinger_partition P (fun k hk => (hPlt k hk).le) (by linarith) (by linarith)
      g g' hg_cont.continuousOn (fun k hk => hpiece (P k) (P (k + 1))
        (by linarith [hPa, hP_mono 0 k (Nat.zero_le _) (by omega)])
        (hPlt k hk)
        (by linarith [hPb, hP_mono (k + 1) r (by omega) le_rfl])
        (hPav k hk))).2
    rw [hPa, hPb] at hw
    -- Split ∫_0^π = ∫_0^ε + ∫_ε^{π-ε} + ∫_{π-ε}^π
    have hI1 : IntervalIntegrable (fun x => g' x ^ 2 - g x ^ 2) volume 0 ε :=
      hint_full.mono_set (by rw [Set.uIcc_of_le hε.le, Set.uIcc_of_le Real.pi_pos.le]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
    have hI2 : IntervalIntegrable (fun x => g' x ^ 2 - g x ^ 2) volume ε (Real.pi - ε) :=
      hint_full.mono_set (by rw [Set.uIcc_of_le hεlt.le, Set.uIcc_of_le Real.pi_pos.le]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hI3 : IntervalIntegrable (fun x => g' x ^ 2 - g x ^ 2) volume (Real.pi - ε) Real.pi :=
      hint_full.mono_set (by rw [Set.uIcc_of_le (by linarith : Real.pi - ε ≤ Real.pi), Set.uIcc_of_le Real.pi_pos.le]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
    have hsplit : ∫ x in (0 : ℝ)..Real.pi, (g' x ^ 2 - g x ^ 2) =
        (∫ x in (0 : ℝ)..ε, (g' x ^ 2 - g x ^ 2)) +
        (∫ x in ε..(Real.pi - ε), (g' x ^ 2 - g x ^ 2)) +
        (∫ x in (Real.pi - ε)..Real.pi, (g' x ^ 2 - g x ^ 2)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
        intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3]
    -- Bound tail integrals by B * ε each
    have htail1 : -B * ε ≤ ∫ x in (0 : ℝ)..ε, (g' x ^ 2 - g x ^ 2) := by
      have hm := intervalIntegral.integral_mono_on hε.le intervalIntegrable_const hI1
        (fun x hx => (abs_le.mp (hf_bdd x ⟨hx.1, by linarith [hx.2]⟩)).1)
      simpa [mul_comm] using hm
    have htail3 : -B * ε ≤ ∫ x in (Real.pi - ε)..Real.pi, (g' x ^ 2 - g x ^ 2) := by
      have hm := intervalIntegral.integral_mono_on (by linarith : Real.pi - ε ≤ Real.pi)
        intervalIntegrable_const hI3
        (fun x hx => (abs_le.mp (hf_bdd x ⟨by linarith [hx.1], hx.2⟩)).1)
      simpa [sub_sub_cancel, mul_comm] using hm
    -- Bound boundary terms: |g(ε)| ≤ L ε, |g(π-ε)| ≤ L ε, sin ε ≥ (2/π) ε
    have hsin_ge : 2 / Real.pi * ε ≤ Real.sin ε := by
      have h := Real.mul_le_sin hε.le (by linarith : ε ≤ Real.pi / 2)
      linarith
    have hsin_pos : 0 < Real.sin ε := lt_of_lt_of_le (by positivity) hsin_ge
    have hgε : g ε ^ 2 ≤ (L * ε) ^ 2 := by
      have h := hlip ε 0; rw [hg0, sub_zero, sub_zero, abs_of_nonneg hε.le] at h
      simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hL hε.le)]; exact h)
    have hgpiε : g (Real.pi - ε) ^ 2 ≤ (L * ε) ^ 2 := by
      have h := hlip (Real.pi - ε) Real.pi
      rw [hgpi, sub_zero, show Real.pi - ε - Real.pi = -ε by ring, abs_neg, abs_of_nonneg hε.le] at h
      simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hL hε.le)]; exact h)
    have hcos_le1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
    have hcos_nn : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hcot_le : Real.cos ε / Real.sin ε ≤ Real.pi / (2 * ε) := by
      rw [div_le_div_iff₀ hsin_pos (by positivity)]
      have : 2 * ε * Real.cos ε ≤ 2 * ε := by nlinarith
      have : Real.pi * (2 / Real.pi * ε) = 2 * ε := by field_simp [Real.pi_pos.ne']
      nlinarith [Real.pi_pos]
    have hbd1 : g ε ^ 2 * (Real.cos ε / Real.sin ε) ≤ Real.pi / 2 * L ^ 2 * ε := by
      have h1 : g ε ^ 2 * (Real.cos ε / Real.sin ε) ≤ (L * ε) ^ 2 * (Real.pi / (2 * ε)) :=
        mul_le_mul hgε hcot_le (div_nonneg hcos_nn hsin_pos.le) (sq_nonneg _)
      have h2 : (L * ε) ^ 2 * (Real.pi / (2 * ε)) = Real.pi / 2 * L ^ 2 * ε := by field_simp [hε.ne']
      linarith
    have hbd2 : -(Real.pi / 2 * L ^ 2 * ε) ≤ g (Real.pi - ε) ^ 2 * (Real.cos (Real.pi - ε) / Real.sin (Real.pi - ε)) := by
      rw [Real.cos_pi_sub, Real.sin_pi_sub]
      have h1 : g (Real.pi - ε) ^ 2 * (Real.cos ε / Real.sin ε) ≤ (L * ε) ^ 2 * (Real.pi / (2 * ε)) :=
        mul_le_mul hgpiε hcot_le (div_nonneg hcos_nn hsin_pos.le) (sq_nonneg _)
      have h2 : (L * ε) ^ 2 * (Real.pi / (2 * ε)) = Real.pi / 2 * L ^ 2 * ε := by field_simp [hε.ne']
      have h3 : g (Real.pi - ε) ^ 2 * (-Real.cos ε / Real.sin ε) = -(g (Real.pi - ε) ^ 2 * (Real.cos ε / Real.sin ε)) := by ring
      linarith
    nlinarith [Real.pi_pos]
  by_contra hlt; push Not at hlt
  let C : ℝ := 2 * B + 2 * Real.pi * L ^ 2
  have hC : 0 < C := by positivity
  let ε : ℝ := min (Real.pi / 8) (-(∫ x in (0 : ℝ)..Real.pi, (g' x ^ 2 - g x ^ 2)) / (2 * C))
  have hε_pos : 0 < ε := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hε_lt : ε < Real.pi / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  have hε_le : ε ≤ -(∫ x in (0 : ℝ)..Real.pi, (g' x ^ 2 - g x ^ 2)) / (2 * C) := min_le_right _ _
  have h1 := hge_eps ε hε_pos hε_lt
  have h2 : C * ε ≤ -(∫ x in (0 : ℝ)..Real.pi, (g' x ^ 2 - g x ^ 2)) / 2 := by
    have := mul_le_mul_of_nonneg_left hε_le hC.le
    have hsimp : C * (-(∫ x in (0 : ℝ)..Real.pi, (g' x ^ 2 - g x ^ 2)) / (2 * C)) =
        -(∫ x in (0 : ℝ)..Real.pi, (g' x ^ 2 - g x ^ 2)) / 2 := by field_simp [hC.ne']
    linarith
  linarith

/-- Odd periodic Wirtinger inequality: if `f` is `L`-Lipschitz, odd (`f (x + π) = -f x`),
and piecewise `C¹` with bounded derivative `f'` (`f' (x + π) = -f' x`) off a finite `2π`-periodic
set of breakpoints `S`, then `0 ≤ ∫_0^{2π} (f'² - f²)`. -/
lemma wirtinger_odd_periodic {f f' : ℝ → ℝ} {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hodd : ∀ x, f (x + Real.pi) = -f x) (hodd' : ∀ x, f' (x + Real.pi) = -f' x)
    (hlip : ∀ x y, |f x - f y| ≤ L * |x - y|)
    (hf'_bdd : ∀ x, |f' x| ≤ M)
    (S : Finset ℝ)
    (hpiece : ∀ a b, a < b → (∀ x ∈ Set.Ioo a b, ∀ k : ℤ, x - k * Real.pi ∉ S) →
      ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc a b) ∧
        ∀ x ∈ Set.Ioo a b, HasDerivAt f (d x) x ∧ f' x = d x) :
    IntervalIntegrable (fun x => f' x ^ 2 - f x ^ 2) volume 0 (2 * Real.pi) ∧
    0 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), (f' x ^ 2 - f x ^ 2) := by
  classical
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]; intro x ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 := hlip y x
    have h2 : L * |y - x| ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : (L + 1) * |y - x| < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    rw [mul_div_cancel₀ ε (by linarith)] at h3; linarith
  -- Find a zero θ₀ ∈ [0, π] of f by IVT since f π = -f 0
  have hzero : ∃ θ₀ ∈ Set.Icc (0 : ℝ) Real.pi, f θ₀ = 0 := by
    rcases le_total (f 0) 0 with h0 | h0
    · have hpi : 0 ≤ f Real.pi := by have := hodd 0; rw [zero_add] at this; linarith
      exact intermediate_value_Icc Real.pi_pos.le hf_cont.continuousOn ⟨h0, hpi⟩
    · have hpi : f Real.pi ≤ 0 := by have := hodd 0; rw [zero_add] at this; linarith
      exact intermediate_value_Icc' Real.pi_pos.le hf_cont.continuousOn ⟨hpi, h0⟩
  obtain ⟨θ₀, hθ₀, hfθ₀⟩ := hzero
  -- Define shifted function g t = f (t + θ₀) on [0, π]
  let g : ℝ → ℝ := fun t => f (t + θ₀)
  let g' : ℝ → ℝ := fun t => f' (t + θ₀)
  have hg0 : g 0 = 0 := by simp [g, hfθ₀]
  have hgpi : g Real.pi = 0 := by
    dsimp only [g]; rw [show Real.pi + θ₀ = θ₀ + Real.pi by ring, hodd, hfθ₀, neg_zero]
  -- Collect all shifted breakpoints in [0, π] into a Finset
  -- Any k : ℤ with t + θ₀ - k * π ∈ S and t ∈ [0, π] satisfies |k| ≤ K0
  have hS_bdd : ∃ K : ℕ, ∀ s ∈ S, |s| ≤ K * Real.pi := by
    by_cases hSne : S.Nonempty
    · obtain ⟨s0, _, hs0⟩ := S.exists_max_image (fun s => |s|) hSne
      obtain ⟨K, hK⟩ := exists_nat_gt (|s0| / Real.pi)
      refine ⟨K, fun s hs => ?_⟩
      have hle : |s| ≤ |s0| := hs0 s hs
      have := (div_lt_iff₀ Real.pi_pos).mp hK
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne; exact ⟨0, by simp⟩
  obtain ⟨K, hK⟩ := hS_bdd
  let ks : Finset ℤ := Finset.Icc (-(K : ℤ) - 3) ((K : ℤ) + 3)
  let S_shift : Finset ℝ := (S ×ˢ ks).image (fun p => p.1 + (p.2 : ℝ) * Real.pi - θ₀)
  have hpiece_g : ∀ a b, 0 ≤ a → a < b → b ≤ Real.pi → (∀ x ∈ Set.Ioo a b, x ∉ S_shift) →
      ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc a b) ∧
        ∀ x ∈ Set.Ioo a b, HasDerivAt g (d x) x ∧ g' x = d x := by
    intro a b ha0 hab hbpi hav
    have hav_f : ∀ y ∈ Set.Ioo (a + θ₀) (b + θ₀), ∀ k : ℤ, y - k * Real.pi ∉ S := by
      intro y hy k hkS
      have hs_bdd := hK _ hkS
      have hy_lo : 0 ≤ y := by linarith [hy.1, ha0, hθ₀.1]
      have hy_hi : y ≤ 2 * Real.pi := by linarith [hy.2, hbpi, hθ₀.2]
      have hk_lo : (-(K : ℤ) - 3 : ℤ) ≤ k := by
        by_contra hlt; push Not at hlt
        have hk' : (k : ℝ) ≤ -(K : ℝ) - 4 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
        have h1 : y - (k : ℝ) * Real.pi ≥ ((K : ℝ) + 4) * Real.pi := by nlinarith [Real.pi_pos]
        have h2 := (abs_le.mp hs_bdd).2
        nlinarith [Real.pi_pos]
      have hk_hi : k ≤ ((K : ℤ) + 3 : ℤ) := by
        by_contra hgt; push Not at hgt
        have hk' : (K : ℝ) + 4 ≤ (k : ℝ) := by exact_mod_cast (by omega : ((K : ℤ) + 4 : ℤ) ≤ k)
        have h1 : y - (k : ℝ) * Real.pi ≤ -((K : ℝ) + 2) * Real.pi := by nlinarith [Real.pi_pos]
        have h2 := (abs_le.mp hs_bdd).1
        nlinarith [Real.pi_pos]
      have hkmem : k ∈ ks := Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩
      have hxm : y - θ₀ ∈ S_shift := by
        refine Finset.mem_image.mpr ⟨(y - k * Real.pi, k), Finset.mem_product.mpr ⟨hkS, hkmem⟩, ?_⟩
        ring
      exact hav (y - θ₀) ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxm
    obtain ⟨d, hd_cont, hd_eq⟩ := hpiece (a + θ₀) (b + θ₀) (by linarith) hav_f
    refine ⟨fun x => d (x + θ₀), ?_, ?_⟩
    · refine hd_cont.comp (continuous_id.add continuous_const).continuousOn ?_
      intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro x hx
      obtain ⟨hder, heq⟩ := hd_eq (x + θ₀) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      constructor
      · exact hder.comp_add_const x θ₀
      · exact heq
  have hlip_g : ∀ x y, |g x - g y| ≤ L * |x - y| := fun x y => by
    have h := hlip (x + θ₀) (y + θ₀)
    simpa [g, show (x + θ₀) - (y + θ₀) = x - y by ring] using h
  have hg'_bdd : ∀ x, |g' x| ≤ M := fun x => hf'_bdd (x + θ₀)
  obtain ⟨hint_g, hge_g⟩ := wirtinger_zero_pi hL hM hg0 hgpi hlip_g hg'_bdd S_shift hpiece_g
  -- Periodicity of q x = f' x ^ 2 - f x ^ 2 with period π
  let q : ℝ → ℝ := fun x => f' x ^ 2 - f x ^ 2
  have hq_per : Function.Periodic q Real.pi := fun x => by
    simp only [q, hodd x, hodd' x, neg_sq]
  have hint_shift : IntervalIntegrable q volume θ₀ (θ₀ + Real.pi) := by
    have h := hint_g.comp_sub_right θ₀
    rw [show Real.pi + θ₀ = θ₀ + Real.pi by ring] at h
    simpa [q, g, g', sub_add_cancel] using h
  have hint_0_pi : IntervalIntegrable q volume 0 Real.pi := by
    -- q is π-periodic and integrable on [θ₀, θ₀ + π] with 0 ≤ θ₀ ≤ π
    have h1 : IntervalIntegrable q volume θ₀ Real.pi :=
      hint_shift.mono_set (by rw [Set.uIcc_of_le hθ₀.2, Set.uIcc_of_le (by linarith [Real.pi_pos])]; intro x hx; exact ⟨hx.1, by linarith [hx.2, hθ₀.1]⟩)
    have h2 : IntervalIntegrable q volume Real.pi (θ₀ + Real.pi) :=
      hint_shift.mono_set (by rw [Set.uIcc_of_le (by linarith [hθ₀.1]), Set.uIcc_of_le (by linarith [Real.pi_pos])]; intro x hx; exact ⟨by linarith [hx.1, hθ₀.2], hx.2⟩)
    have h3 : IntervalIntegrable q volume 0 θ₀ := by
      have hcomp := h2.comp_add_right Real.pi
      have hfun : (fun x => q (x + Real.pi)) = q := funext hq_per
      rw [hfun] at hcomp
      simpa [zero_add] using hcomp
    exact h3.trans h1
  have hint_pi_2pi : IntervalIntegrable q volume Real.pi (2 * Real.pi) := by
    have hcomp := hint_0_pi.comp_sub_right Real.pi
    have hfun : (fun x => q (x - Real.pi)) = q := funext fun x => by
      have := hq_per (x - Real.pi); rw [sub_add_cancel] at this; exact this.symm
    rw [hfun, zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
    exact hcomp
  have hint_full : IntervalIntegrable q volume 0 (2 * Real.pi) := hint_0_pi.trans hint_pi_2pi
  have heq_shift : ∫ x in (0 : ℝ)..Real.pi, q x = ∫ x in (0 : ℝ)..Real.pi, (g' x ^ 2 - g x ^ 2) := by
    have h1 : ∫ x in (0 : ℝ)..Real.pi, (g' x ^ 2 - g x ^ 2) = ∫ x in (0 + θ₀)..(Real.pi + θ₀), q x :=
      intervalIntegral.integral_comp_add_right q θ₀
    rw [h1, zero_add, show Real.pi + θ₀ = θ₀ + Real.pi by ring]
    simpa [zero_add] using (hq_per.intervalIntegral_add_eq θ₀ 0).symm
  have heq_double : ∫ x in (0 : ℝ)..(2 * Real.pi), q x = 2 * ∫ x in (0 : ℝ)..Real.pi, q x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_pi hint_pi_2pi]
    have h2 : ∫ x in Real.pi..(2 * Real.pi), q x = ∫ x in (0 : ℝ)..Real.pi, q x := by
      have := hq_per.intervalIntegral_add_eq Real.pi 0
      simpa [show Real.pi + Real.pi = 2 * Real.pi by ring, zero_add] using this
    linarith
  exact ⟨hint_full, by rw [heq_double, heq_shift]; linarith⟩

-- ## Section 3: Support function, Cauchy perimeter, Blaschke area, and even/odd deficit bounds

lemma uVec_combo_on_arc {a b θ : ℝ} (hlt : b - a < Real.pi)
    (hpos : 0 < b - a) :
    uVec θ = (Real.sin (b - θ) / Real.sin (b - a)) • uVec a +
             (Real.sin (θ - a) / Real.sin (b - a)) • uVec b := by
  have hspos : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  ext i; fin_cases i
  · simp only [uVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change Real.cos θ = Real.sin (b - θ) / Real.sin (b - a) * Real.cos a +
      Real.sin (θ - a) / Real.sin (b - a) * Real.cos b
    field_simp [hspos.ne']
    rw [Real.sin_sub b a, Real.sin_sub b θ, Real.sin_sub θ a]; ring
  · simp only [uVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change Real.sin θ = Real.sin (b - θ) / Real.sin (b - a) * Real.sin a +
      Real.sin (θ - a) / Real.sin (b - a) * Real.sin b
    field_simp [hspos.ne']
    rw [Real.sin_sub b a, Real.sin_sub b θ, Real.sin_sub θ a]; ring

/-- Support function of the closed cycle `c` of length `m`. -/
noncomputable def suppFun (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (θ : ℝ) : ℝ :=
  (Finset.range m).sup' (Finset.nonempty_range_iff.mpr hm.ne') (fun i => ⟪c i, uVec θ⟫_ℝ)

noncomputable def widthFun (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (θ : ℝ) : ℝ :=
  suppFun c m hm θ + suppFun c m hm (θ + Real.pi)

noncomputable def polyArea (c : ℕ → ℝ²) (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ Finset.range m, (c i 0 * c (i + 1) 1 - c i 1 * c (i + 1) 0)

lemma suppFun_add_two_pi (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (θ : ℝ) :
    suppFun c m hm (θ + 2 * Real.pi) = suppFun c m hm θ := by
  simp only [suppFun, uVec_add_two_pi]

lemma widthFun_add_pi (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (θ : ℝ) :
    widthFun c m hm (θ + Real.pi) = widthFun c m hm θ := by
  simp only [widthFun]
  rw [show θ + Real.pi + Real.pi = θ + 2 * Real.pi by ring, suppFun_add_two_pi, add_comm]

lemma suppFun_le_of_mem (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (hper : ∀ i, c (i + m) = c i)
    (i : ℕ) (θ : ℝ) : ⟪c i, uVec θ⟫_ℝ ≤ suppFun c m hm θ := by
  have hcmod : ∀ n, c n = c (n % m) := by
    have key : ∀ t s, c (s + t * m) = c s := by
      intro t; induction t with
      | zero => intro s; simp
      | succ t ih => intro s; rw [show s + (t + 1) * m = (s + t * m) + m by ring, hper, ih]
    intro n; have h := key (n / m) (n % m); rw [Nat.mod_add_div'] at h; exact h
  rw [hcmod i]
  exact Finset.le_sup' (fun j => ⟪c j, uVec θ⟫_ℝ) (Finset.mem_range.mpr (Nat.mod_lt i hm))

lemma suppFun_exists_attainer (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (θ : ℝ) :
    ∃ i < m, suppFun c m hm θ = ⟪c i, uVec θ⟫_ℝ := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup'
    (Finset.nonempty_range_iff.mpr hm.ne') (fun j => ⟪c j, uVec θ⟫_ℝ)
  exact ⟨i, Finset.mem_range.mp hi, hmax⟩

lemma widthFun_le_diam (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (D : ℝ)
    (hdiam : ∀ i < m, ∀ j < m, dist (c i) (c j) ≤ D) (θ : ℝ) :
    widthFun c m hm θ ≤ D := by
  obtain ⟨i, hi, h1⟩ := suppFun_exists_attainer c m hm θ
  obtain ⟨j, hj, h2⟩ := suppFun_exists_attainer c m hm (θ + Real.pi)
  rw [widthFun, h1, h2, uVec_add_pi, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
  calc ⟪c i - c j, uVec θ⟫_ℝ ≤ ‖c i - c j‖ * ‖uVec θ‖ := real_inner_le_norm _ _
    _ = dist (c i) (c j) := by rw [norm_uVec, mul_one, ← dist_eq_norm]
    _ ≤ D := hdiam i hi j hj

lemma widthFun_lipschitz (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (D : ℝ)
    (hdiam : ∀ i < m, ∀ j < m, dist (c i) (c j) ≤ D) (θ₁ θ₂ : ℝ) :
    |widthFun c m hm θ₁ - widthFun c m hm θ₂| ≤ D * |θ₁ - θ₂| := by
  have hone : ∀ a b, widthFun c m hm a - widthFun c m hm b ≤ D * |a - b| := by
    intro a b
    obtain ⟨i, hi, h1⟩ := suppFun_exists_attainer c m hm a
    obtain ⟨j, hj, h2⟩ := suppFun_exists_attainer c m hm (a + Real.pi)
    have hle1 : ⟪c i, uVec b⟫_ℝ ≤ suppFun c m hm b :=
      Finset.le_sup' (fun k => ⟪c k, uVec b⟫_ℝ) (Finset.mem_range.mpr hi)
    have hle2 : ⟪c j, uVec (b + Real.pi)⟫_ℝ ≤ suppFun c m hm (b + Real.pi) :=
      Finset.le_sup' (fun k => ⟪c k, uVec (b + Real.pi)⟫_ℝ) (Finset.mem_range.mpr hj)
    have hdiff : widthFun c m hm a - widthFun c m hm b ≤ ⟪c i - c j, uVec a - uVec b⟫_ℝ := by
      rw [widthFun, widthFun, h1, h2]
      rw [uVec_add_pi, inner_neg_right] at hle2 ⊢
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      linarith
    calc widthFun c m hm a - widthFun c m hm b
        ≤ ⟪c i - c j, uVec a - uVec b⟫_ℝ := hdiff
      _ ≤ ‖c i - c j‖ * ‖uVec a - uVec b‖ := real_inner_le_norm _ _
      _ ≤ D * |a - b| := by
          rw [← dist_eq_norm]
          exact mul_le_mul (hdiam i hi j hj) (norm_uVec_sub_le a b) (norm_nonneg _)
            (le_trans dist_nonneg (hdiam i hi j hj))
  rw [abs_le]
  exact ⟨by have := hone θ₂ θ₁; rw [abs_sub_comm] at this; linarith, hone θ₁ θ₂⟩

lemma suppFun_lipschitz (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ θ₁ θ₂, |suppFun c m hm θ₁ - suppFun c m hm θ₂| ≤ L * |θ₁ - θ₂| := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.range m) (fun i => ‖c i‖)
    (Finset.nonempty_range_iff.mpr hm.ne')
  refine ⟨‖c k‖, norm_nonneg _, fun θ₁ θ₂ => ?_⟩
  have hone : ∀ a b, suppFun c m hm a - suppFun c m hm b ≤ ‖c k‖ * |a - b| := by
    intro a b
    obtain ⟨i, hi, h1⟩ := suppFun_exists_attainer c m hm a
    have h2 : ⟪c i, uVec b⟫_ℝ ≤ suppFun c m hm b :=
      Finset.le_sup' (fun j => ⟪c j, uVec b⟫_ℝ) (Finset.mem_range.mpr hi)
    calc suppFun c m hm a - suppFun c m hm b
        ≤ ⟪c i, uVec a - uVec b⟫_ℝ := by rw [h1, inner_sub_right]; linarith
      _ ≤ ‖c i‖ * ‖uVec a - uVec b‖ := real_inner_le_norm _ _
      _ ≤ ‖c k‖ * |a - b| := mul_le_mul (hk i (Finset.mem_range.mpr hi)) (norm_uVec_sub_le a b)
            (norm_nonneg _) (norm_nonneg _)
  rw [abs_le]
  exact ⟨by have := hone θ₂ θ₁; rw [abs_sub_comm] at this; linarith, hone θ₁ θ₂⟩

/-- On each arc `[α i, α (i + 1)]`, the support function equals `⟪c (i + 1), uVec θ⟫`. -/
lemma suppFun_eq_on_arc (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (hper : ∀ i, c (i + m) = c i)
    (α : ℕ → ℝ) (hα_step : ∀ i, 0 < α (i + 1) - α i ∧ α (i + 1) - α i < Real.pi)
    (hα_edge : ∀ i, c (i + 1) - c i = tVec (α i))
    (hleft : ∀ i j, 0 ≤ (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) -
      (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (i : ℕ) {θ : ℝ} (h1 : α i ≤ θ) (h2 : θ ≤ α (i + 1)) :
    suppFun c m hm θ = ⟪c (i + 1), uVec θ⟫_ℝ := by
  have hnorm_le : ∀ r j, ⟪c j - c r, uVec (α r)⟫_ℝ ≤ 0 := by
    intro r j
    have he := hα_edge r
    have h0 : c (r + 1) 0 - c r 0 = -Real.sin (α r) := by
      have := congrArg (fun v : ℝ² => v 0) he; simpa [tVec] using this
    have h1' : c (r + 1) 1 - c r 1 = Real.cos (α r) := by
      have := congrArg (fun v : ℝ² => v 1) he; simpa [tVec] using this
    have hcr := hleft r j
    rw [h0, h1'] at hcr
    rw [inner_uVec]
    simp only [PiLp.sub_apply]
    linarith
  have hedge_orth : ∀ r, ⟪c (r + 1) - c r, uVec (α r)⟫_ℝ = 0 := by
    intro r
    rw [hα_edge r, inner_uVec]
    simp only [tVec, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hle_all : ∀ j, ⟪c j, uVec θ⟫_ℝ ≤ ⟪c (i + 1), uVec θ⟫_ℝ := by
    intro j
    have hcomb := uVec_combo_on_arc (θ := θ) (hα_step i).2 (hα_step i).1
    have hspos : 0 < Real.sin (α (i + 1) - α i) :=
      Real.sin_pos_of_pos_of_lt_pi (hα_step i).1 (hα_step i).2
    have ha_nn : 0 ≤ Real.sin (α (i + 1) - θ) / Real.sin (α (i + 1) - α i) :=
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(hα_step i).2])) hspos.le
    have hb_nn : 0 ≤ Real.sin (θ - α i) / Real.sin (α (i + 1) - α i) :=
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(hα_step i).2])) hspos.le
    have hi_le : ⟪c j - c (i + 1), uVec (α i)⟫_ℝ ≤ 0 := by
      have h1' := hnorm_le i j
      have h2' := hedge_orth i
      have hsub : c j - c (i + 1) = (c j - c i) - (c (i + 1) - c i) := by abel
      rw [hsub, inner_sub_left]; linarith
    have hi1_le : ⟪c j - c (i + 1), uVec (α (i + 1))⟫_ℝ ≤ 0 := hnorm_le (i + 1) j
    have hdot : ⟪c j - c (i + 1), uVec θ⟫_ℝ ≤ 0 := by
      rw [hcomb, inner_add_right, inner_smul_right, inner_smul_right]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha_nn hi_le,
        mul_nonpos_of_nonneg_of_nonpos hb_nn hi1_le]
    rw [inner_sub_left] at hdot; linarith
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun j _ => hle_all j
  · exact suppFun_le_of_mem c m hm hper (i + 1) θ

/-- Cauchy's perimeter identity `∫_{α 0}^{α m} suppFun = m` and Barbier bound `m ≤ π * D`. -/
lemma cauchy_perim_and_barbier (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (hper : ∀ i, c (i + m) = c i)
    (α : ℕ → ℝ) (hα_step : ∀ i, 0 < α (i + 1) - α i ∧ α (i + 1) - α i < Real.pi)
    (hα_wrap : α m = α 0 + 2 * Real.pi)
    (hα_edge : ∀ i, c (i + 1) - c i = tVec (α i))
    (hleft : ∀ i j, 0 ≤ (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) -
      (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (D : ℝ) (hdiam : ∀ i < m, ∀ j < m, dist (c i) (c j) ≤ D) :
    (∫ θ in α 0..α m, suppFun c m hm θ) = (m : ℝ) ∧ (m : ℝ) ≤ Real.pi * D := by
  obtain ⟨L, hL, hlip⟩ := suppFun_lipschitz c m hm
  have hcont : Continuous (suppFun c m hm) := by
    rw [Metric.continuous_iff]; intro x ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 := hlip y x
    have h2 : L * |y - x| ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : (L + 1) * |y - x| < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    rw [mul_div_cancel₀ ε (by linarith)] at h3; linarith
  have hsum := sum_intervalIntegral_range (m := m) α (suppFun c m hm) (fun i _ => hcont.intervalIntegrable _ _)
  have hpiece : ∀ i < m, ∫ θ in α i..α (i + 1), suppFun c m hm θ =
      ⟪c (i + 1), tVec (α i)⟫_ℝ - ⟪c (i + 1), tVec (α (i + 1))⟫_ℝ := by
    intro i _
    have hle : α i ≤ α (i + 1) := by linarith [(hα_step i).1]
    have hcongr : ∫ θ in α i..α (i + 1), suppFun c m hm θ =
        ∫ θ in α i..α (i + 1), ⟪c (i + 1), uVec θ⟫_ℝ := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le hle] at hθ
      exact suppFun_eq_on_arc c m hm hper α hα_step hα_edge hleft i hθ.1 hθ.2
    rw [hcongr, integral_inner_uVec]
  have hint_eq : ∫ θ in α 0..α m, suppFun c m hm θ = (m : ℝ) := by
    rw [← hsum]
    have h1 : ∑ i ∈ Finset.range m, ∫ θ in α i..α (i + 1), suppFun c m hm θ =
        ∑ i ∈ Finset.range m, (⟪c (i + 1), tVec (α i)⟫_ℝ - ⟪c (i + 1), tVec (α (i + 1))⟫_ℝ) :=
      Finset.sum_congr rfl fun i hi => hpiece i (Finset.mem_range.mp hi)
    rw [h1, Finset.sum_sub_distrib]
    have hshift : ∑ i ∈ Finset.range m, ⟪c (i + 1), tVec (α (i + 1))⟫_ℝ =
        ∑ i ∈ Finset.range m, ⟪c i, tVec (α i)⟫_ℝ := by
      have htel : ∑ i ∈ Finset.range m, (⟪c (i + 1), tVec (α (i + 1))⟫_ℝ - ⟪c i, tVec (α i)⟫_ℝ) =
          ⟪c m, tVec (α m)⟫_ℝ - ⟪c 0, tVec (α 0)⟫_ℝ :=
        Finset.sum_range_sub (fun i => ⟪c i, tVec (α i)⟫_ℝ) m
      have hcm : c m = c 0 := by simpa using hper 0
      rw [Finset.sum_sub_distrib, hcm, hα_wrap, tVec_add_two_pi, sub_self] at htel
      linarith
    rw [hshift, ← Finset.sum_sub_distrib]
    have hterm : ∀ i ∈ Finset.range m, ⟪c (i + 1), tVec (α i)⟫_ℝ - ⟪c i, tVec (α i)⟫_ℝ = 1 := by
      intro i _
      rw [← inner_sub_left, hα_edge i, real_inner_self_eq_norm_sq, norm_tVec]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  refine ⟨hint_eq, ?_⟩
  have hper_h : Function.Periodic (suppFun c m hm) (2 * Real.pi) := suppFun_add_two_pi c m hm
  have hshift_pi : ∫ θ in α 0..α m, suppFun c m hm (θ + Real.pi) = ∫ θ in α 0..α m, suppFun c m hm θ := by
    rw [hα_wrap]
    have h1 := intervalIntegral.integral_comp_add_right (suppFun c m hm) Real.pi (a := α 0) (b := α 0 + 2 * Real.pi)
    rw [h1, show α 0 + 2 * Real.pi + Real.pi = (α 0 + Real.pi) + 2 * Real.pi by ring]
    exact hper_h.intervalIntegral_add_eq (α 0 + Real.pi) (α 0)
  have hwidth_int : ∫ θ in α 0..α m, widthFun c m hm θ = 2 * (m : ℝ) := by
    have hint1 : IntervalIntegrable (suppFun c m hm) volume (α 0) (α m) := hcont.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun θ => suppFun c m hm (θ + Real.pi)) volume (α 0) (α m) :=
      (hcont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    change ∫ θ in α 0..α m, (suppFun c m hm θ + suppFun c m hm (θ + Real.pi)) = 2 * (m : ℝ)
    rw [intervalIntegral.integral_add hint1 hint2, hshift_pi, hint_eq]; ring
  have hwidth_le : ∫ θ in α 0..α m, widthFun c m hm θ ≤ 2 * Real.pi * D := by
    have hle_ab : α 0 ≤ α m := by rw [hα_wrap]; linarith [Real.pi_pos]
    have hcont_w : Continuous (widthFun c m hm) :=
      hcont.add (hcont.comp (continuous_id.add continuous_const))
    have hm_int := intervalIntegral.integral_mono_on hle_ab (hcont_w.intervalIntegrable (μ := volume) _ _)
      intervalIntegrable_const (fun θ _ => widthFun_le_diam c m hm D hdiam θ)
    rw [intervalIntegral.integral_const, hα_wrap, add_sub_cancel_left, smul_eq_mul] at hm_int
    rw [hα_wrap]; exact hm_int
  linarith

/-- Piecewise smooth `2π`-periodic derivative of `suppFun`. -/
noncomputable def suppDeriv (c : ℕ → ℝ²) (m : ℕ) (α : ℕ → ℝ) (θ : ℝ) : ℝ :=
  let θ₀ := θ - (⌊(θ - α 0) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
  ∑ i ∈ Finset.range m, Set.indicator (Set.Ico (α i) (α (i + 1))) (fun τ => ⟪c (i + 1), tVec τ⟫_ℝ) θ₀

lemma suppDeriv_add_two_pi (c : ℕ → ℝ²) (m : ℕ) (α : ℕ → ℝ) (θ : ℝ) :
    suppDeriv c m α (θ + 2 * Real.pi) = suppDeriv c m α θ := by
  unfold suppDeriv
  have hdiv : (θ + 2 * Real.pi - α 0) / (2 * Real.pi) = (θ - α 0) / (2 * Real.pi) + 1 := by
    field_simp [Real.pi_pos.ne']; ring
  rw [hdiv, Int.floor_add_one]
  have heq : θ + 2 * Real.pi - ((⌊(θ - α 0) / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) * (2 * Real.pi) =
      θ - (⌊(θ - α 0) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [heq]

lemma suppDeriv_eq_on_Ico (c : ℕ → ℝ²) (m : ℕ) (α : ℕ → ℝ)
    (hα_step : ∀ i, 0 < α (i + 1) - α i ∧ α (i + 1) - α i < Real.pi)
    (hα_wrap : α m = α 0 + 2 * Real.pi)
    {i : ℕ} (hi : i < m) {θ : ℝ} (hθ : θ ∈ Set.Ico (α i) (α (i + 1))) :
    suppDeriv c m α θ = ⟪c (i + 1), tVec θ⟫_ℝ := by
  have hα_mono : ∀ a b, a ≤ b → α a ≤ α b := by
    intro a b hab; induction b with
    | zero => have ha0 : a = 0 := by omega
              rw [ha0]
    | succ k ih =>
      by_cases hak : a ≤ k
      · exact (ih hak).trans (by linarith [(hα_step k).1])
      · have hak1 : a = k + 1 := by omega
        rw [hak1]
  have hθ_lo : α 0 ≤ θ := (hα_mono 0 i (Nat.zero_le _)).trans hθ.1
  have hθ_hi : θ < α 0 + 2 * Real.pi := by
    calc θ < α (i + 1) := hθ.2
      _ ≤ α m := hα_mono (i + 1) m (by omega)
      _ = α 0 + 2 * Real.pi := hα_wrap
  have hfl : ⌊(θ - α 0) / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff, Set.mem_Ico]
    exact ⟨div_nonneg (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  unfold suppDeriv
  rw [hfl]; simp only [Int.cast_zero, zero_mul, sub_zero]
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hθ _
  · intro j _ hji
    refine Set.indicator_of_notMem (fun hmem => ?_) _
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have : α (j + 1) ≤ α i := hα_mono (j + 1) i (by omega)
      linarith [hmem.2, hθ.1]
    · have : α (i + 1) ≤ α j := hα_mono (i + 1) j (by omega)
      linarith [hmem.1, hθ.2]
  · intro hni; exact absurd (Finset.mem_range.mpr hi) hni

lemma suppDeriv_bdd (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (hper : ∀ i, c (i + m) = c i)
    (α : ℕ → ℝ) (hα_step : ∀ i, 0 < α (i + 1) - α i ∧ α (i + 1) - α i < Real.pi) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ, |suppDeriv c m α θ| ≤ M := by
  have hα_mono : ∀ a b, a ≤ b → α a ≤ α b := by
    intro a b hab; induction b with
    | zero => have ha0 : a = 0 := by omega
              rw [ha0]
    | succ k ih =>
      by_cases hak : a ≤ k
      · exact (ih hak).trans (by linarith [(hα_step k).1])
      · have hak1 : a = k + 1 := by omega
        rw [hak1]
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.range m) (fun i => ‖c i‖)
    (Finset.nonempty_range_iff.mpr hm.ne')
  refine ⟨‖c k‖, norm_nonneg _, fun θ => ?_⟩
  unfold suppDeriv
  set θ₀ := θ - (⌊(θ - α 0) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
  by_cases hex : ∃ i ∈ Finset.range m, θ₀ ∈ Set.Ico (α i) (α (i + 1))
  · obtain ⟨i, hi, hθi⟩ := hex
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hθi]
      have h1 : |⟪c (i + 1), tVec θ₀⟫_ℝ| ≤ ‖c (i + 1)‖ * ‖tVec θ₀‖ := abs_real_inner_le_norm _ _
      rw [norm_tVec, mul_one] at h1
      have hmod : c (i + 1) = c ((i + 1) % m) := by
        have key : ∀ t s, c (s + t * m) = c s := by
          intro t; induction t with
          | zero => intro s; simp
          | succ t ih => intro s; rw [show s + (t + 1) * m = (s + t * m) + m by ring, hper, ih]
        have h := key ((i + 1) / m) ((i + 1) % m); rw [Nat.mod_add_div'] at h; exact h
      rw [hmod] at h1 ⊢
      exact h1.trans (hk _ (Finset.mem_range.mpr (Nat.mod_lt _ hm)))
    · intro j _ hji
      refine Set.indicator_of_notMem (fun hmem => ?_) _
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have : α (j + 1) ≤ α i := hα_mono (j + 1) i (by omega)
        linarith [hmem.2, hθi.1]
      · have : α (i + 1) ≤ α j := hα_mono (i + 1) j (by omega)
        linarith [hmem.1, hθi.2]
    · intro hni; exact absurd hi hni
  · push Not at hex
    have h0 : ∑ i ∈ Finset.range m,
        Set.indicator (Set.Ico (α i) (α (i + 1))) (fun τ => ⟪c (i + 1), tVec τ⟫_ℝ) θ₀ = 0 :=
      Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hex i hi) _
    rw [h0, abs_zero]; exact norm_nonneg _

lemma suppFun_piecewise_deriv (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (hper : ∀ i, c (i + m) = c i)
    (α : ℕ → ℝ) (hα_step : ∀ i, 0 < α (i + 1) - α i ∧ α (i + 1) - α i < Real.pi)
    (hα_wrap : α m = α 0 + 2 * Real.pi)
    (hα_edge : ∀ i, c (i + 1) - c i = tVec (α i))
    (hleft : ∀ i j, 0 ≤ (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) -
      (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    {a b : ℝ} (hab : a < b)
    (hav : ∀ x ∈ Set.Ioo a b, ∀ k : ℤ, ∀ i < m, x - k * (2 * Real.pi) ≠ α i) :
    ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc a b) ∧
      ∀ x ∈ Set.Ioo a b, HasDerivAt (suppFun c m hm) (d x) x ∧ suppDeriv c m α x = d x := by
  have hα_mono : ∀ u v, u ≤ v → α u ≤ α v := by
    intro u v huv; induction v with
    | zero => have hu0 : u = 0 := by omega
              rw [hu0]
    | succ k ih =>
      by_cases huk : u ≤ k
      · exact (ih huk).trans (by linarith [(hα_step k).1])
      · have huk1 : u = k + 1 := by omega
        rw [huk1]
  let mid : ℝ := (a + b) / 2
  have hmid : mid ∈ Set.Ioo a b := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
  let q : ℤ := ⌊(mid - α 0) / (2 * Real.pi)⌋
  let mid0 : ℝ := mid - (q : ℝ) * (2 * Real.pi)
  have hmid0_lo : α 0 ≤ mid0 := by
    have hfl := Int.floor_le ((mid - α 0) / (2 * Real.pi))
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hfl
    dsimp only [mid0, q]; linarith
  have hmid0_hi : mid0 < α m := by
    rw [hα_wrap]
    have hfl := Int.lt_floor_add_one ((mid - α 0) / (2 * Real.pi))
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hfl
    dsimp only [mid0, q]; linarith
  -- Find the unique i < m with mid0 ∈ (α i, α (i + 1))
  have hex_i : ∃ i < m, α i < mid0 ∧ mid0 < α (i + 1) := by
    -- Induction on m to locate mid0 ∈ [α 0, α m)
    have hloc : ∀ k ≤ m, α 0 ≤ mid0 → mid0 < α k → ∃ i < k, α i ≤ mid0 ∧ mid0 < α (i + 1) := by
      intro k hk hlo hhi
      induction k with
      | zero => linarith
      | succ j ih =>
        by_cases hj : mid0 < α j
        · obtain ⟨i, hi, h1, h2⟩ := ih (by omega) hj
          exact ⟨i, by omega, h1, h2⟩
        · push Not at hj
          exact ⟨j, by omega, hj, hhi⟩
    obtain ⟨i, hi, h1, h2⟩ := hloc m le_rfl hmid0_lo hmid0_hi
    have hne : mid0 ≠ α i := hav mid hmid q i hi
    exact ⟨i, hi, lt_of_le_of_ne h1 hne.symm, h2⟩
  obtain ⟨i, hi, hmi1, hmi2⟩ := hex_i
  -- Every x ∈ (a, b) lies in (α i + 2π q, α (i+1) + 2π q) by connectivity (no α i or α (i+1) inside (a,b))
  have hall : ∀ x ∈ Set.Ioo a b, α i < x - (q : ℝ) * (2 * Real.pi) ∧ x - (q : ℝ) * (2 * Real.pi) < α (i + 1) := by
    intro x hx
    constructor
    · by_contra hle; push Not at hle
      have hbd : α i + (q : ℝ) * (2 * Real.pi) ∈ Set.Ioo a b :=
        ⟨lt_of_lt_of_le hx.1 (by linarith), lt_of_lt_of_le (by linarith) hmid.2.le⟩
      exact hav (α i + (q : ℝ) * (2 * Real.pi)) hbd q i hi (by ring)
    · by_contra hge; push Not at hge
      have hbd : α (i + 1) + (q : ℝ) * (2 * Real.pi) ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_lt hmid.1.le (by linarith), lt_of_le_of_lt (by linarith) hx.2⟩
      by_cases hi1 : i + 1 < m
      · exact hav (α (i + 1) + (q : ℝ) * (2 * Real.pi)) hbd q (i + 1) hi1 (by ring)
      · have him : i + 1 = m := by omega
        rw [him, hα_wrap] at hbd
        exact hav (α 0 + 2 * Real.pi + (q : ℝ) * (2 * Real.pi)) hbd (q + 1) 0 hm (by push_cast; ring)
  refine ⟨fun x => ⟪c (i + 1), tVec x⟫_ℝ, (continuous_inner_tVec (c (i + 1))).continuousOn, fun x hx => ?_⟩
  have hper_h : ∀ y : ℝ, suppFun c m hm (y + (q : ℝ) * (2 * Real.pi)) = suppFun c m hm y := by
    intro y
    have h := (show Function.Periodic (suppFun c m hm) (2 * Real.pi) from suppFun_add_two_pi c m hm).int_mul q y
    simpa [zsmul_eq_mul, add_comm] using h
  have hper_d : ∀ y : ℝ, suppDeriv c m α (y + (q : ℝ) * (2 * Real.pi)) = suppDeriv c m α y := by
    intro y
    have h := (show Function.Periodic (suppDeriv c m α) (2 * Real.pi) from suppDeriv_add_two_pi c m α).int_mul q y
    simpa [zsmul_eq_mul, add_comm] using h
  have ht_per : tVec (x - (q : ℝ) * (2 * Real.pi)) = tVec x := by
    have h := (show Function.Periodic tVec (2 * Real.pi) from tVec_add_two_pi).int_mul (-q) x
    simpa [zsmul_eq_mul, sub_eq_add_neg, add_comm] using h
  have hu_per : ∀ y : ℝ, uVec (y - (q : ℝ) * (2 * Real.pi)) = uVec y := fun y => by
    have h := (show Function.Periodic uVec (2 * Real.pi) from uVec_add_two_pi).int_mul (-q) y
    simpa [zsmul_eq_mul, sub_eq_add_neg, add_comm] using h
  constructor
  · have hloc_eq : suppFun c m hm =ᶠ[𝓝 x] fun y => ⟪c (i + 1), uVec y⟫_ℝ := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      obtain ⟨hy1, hy2⟩ := hall y hy
      have h1 := hper_h (y - (q : ℝ) * (2 * Real.pi))
      rw [sub_add_cancel] at h1
      rw [h1, suppFun_eq_on_arc c m hm hper α hα_step hα_edge hleft i hy1.le hy2.le, hu_per]
    exact (hasDerivAt_inner_uVec (c (i + 1)) x).congr_of_eventuallyEq hloc_eq
  · obtain ⟨hx1, hx2⟩ := hall x hx
    have h1 := hper_d (x - (q : ℝ) * (2 * Real.pi))
    rw [sub_add_cancel] at h1
    rw [h1, suppDeriv_eq_on_Ico c m α hα_step hα_wrap hi ⟨hx1.le, hx2⟩, ht_per]

/-- Blaschke's area identity: `polyArea c m = (1/2) ∫_0^{2π} (h² - h'²)`. -/
lemma blaschke_area_eq (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (hper : ∀ i, c (i + m) = c i)
    (α : ℕ → ℝ) (hα_step : ∀ i, 0 < α (i + 1) - α i ∧ α (i + 1) - α i < Real.pi)
    (hα_wrap : α m = α 0 + 2 * Real.pi)
    (hα_edge : ∀ i, c (i + 1) - c i = tVec (α i))
    (hleft : ∀ i j, 0 ≤ (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) -
      (c (i + 1) 1 - c i 1) * (c j 0 - c i 0)) :
    IntervalIntegrable (fun θ => suppFun c m hm θ ^ 2 - suppDeriv c m α θ ^ 2) volume 0 (2 * Real.pi) ∧
    polyArea c m = (1 / 2 : ℝ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (suppFun c m hm θ ^ 2 - suppDeriv c m α θ ^ 2) := by
  let F : ℝ → ℝ := fun θ => suppFun c m hm θ ^ 2 - suppDeriv c m α θ ^ 2
  have hF_per : Function.Periodic F (2 * Real.pi) := fun θ => by
    simp only [F, suppFun_add_two_pi, suppDeriv_add_two_pi]
  have hpiece : ∀ i < m, IntervalIntegrable F volume (α i) (α (i + 1)) ∧
      ∫ θ in α i..α (i + 1), F θ =
        ⟪c (i + 1), uVec (α i)⟫_ℝ * ⟪c (i + 1), tVec (α i)⟫_ℝ -
        ⟪c (i + 1), uVec (α (i + 1))⟫_ℝ * ⟪c (i + 1), tVec (α (i + 1))⟫_ℝ := by
    intro i hi
    have hle : α i ≤ α (i + 1) := by linarith [(hα_step i).1]
    have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (α i) (α (i + 1)) →
        F θ = ⟪c (i + 1), uVec θ⟫_ℝ ^ 2 - ⟪c (i + 1), tVec θ⟫_ℝ ^ 2 := by
      have hne : ∀ᵐ θ ∂volume, θ ≠ α (i + 1) := by rw [ae_iff]; simp
      filter_upwards [hne] with θ hne hmem
      rw [Set.uIoc_of_le hle] at hmem
      have hico : θ ∈ Set.Ico (α i) (α (i + 1)) := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hne⟩
      simp only [F, suppFun_eq_on_arc c m hm hper α hα_step hα_edge hleft i hico.1 hico.2.le,
        suppDeriv_eq_on_Ico c m α hα_step hα_wrap hi hico]
    have hcont : Continuous (fun θ => ⟪c (i + 1), uVec θ⟫_ℝ ^ 2 - ⟪c (i + 1), tVec θ⟫_ℝ ^ 2) :=
      ((continuous_inner_uVec _).pow 2).sub ((continuous_inner_tVec _).pow 2)
    have hint_rhs := hcont.intervalIntegrable (μ := volume) (α i) (α (i + 1))
    have hint_F : IntervalIntegrable F volume (α i) (α (i + 1)) :=
      hint_rhs.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun x hx hm' => (hx hm').symm))
    have heq := (intervalIntegral.integral_congr_ae hae).trans (integral_sq_sub_deriv_sq_uVec (c (i + 1)) (α i) (α (i + 1)))
    exact ⟨hint_F, heq⟩
  have hint_α : IntervalIntegrable F volume (α 0) (α m) := by
    have hch : ∀ k ≤ m, IntervalIntegrable F volume (α 0) (α k) := by
      intro k hk; induction k with
      | zero => exact IntervalIntegrable.refl
      | succ j ih => exact (ih (by omega)).trans (hpiece j (by omega)).1
    exact hch m le_rfl
  -- Transfer IntervalIntegrable from [α 0, α 0 + 2π] to [0, 2π] by periodicity
  have hint_0 : IntervalIntegrable F volume 0 (2 * Real.pi) := by
    rw [hα_wrap] at hint_α
    let q : ℤ := ⌊(0 - α 0) / (2 * Real.pi)⌋
    have hq_lo : α 0 + (q : ℝ) * (2 * Real.pi) ≤ 0 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp (Int.floor_le ((0 - α 0) / (2 * Real.pi)))
      dsimp only [q]; linarith
    have hq_hi : 0 < α 0 + ((q : ℝ) + 1) * (2 * Real.pi) := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp (Int.lt_floor_add_one ((0 - α 0) / (2 * Real.pi)))
      dsimp only [q]; linarith
    have hshift : ∀ r : ℤ, IntervalIntegrable F volume (α 0 + (r : ℝ) * (2 * Real.pi)) (α 0 + ((r : ℝ) + 1) * (2 * Real.pi)) := by
      intro r
      have hc := hint_α.comp_sub_right ((r : ℝ) * (2 * Real.pi))
      have hfun : (fun x => F (x - (r : ℝ) * (2 * Real.pi))) = F := funext fun x => by
        have h := hF_per.int_mul (-r) x
        simpa [zsmul_eq_mul, sub_eq_add_neg, add_comm] using h
      rw [hfun, show α 0 + 2 * Real.pi + (r : ℝ) * (2 * Real.pi) = α 0 + ((r : ℝ) + 1) * (2 * Real.pi) by ring] at hc
      exact hc
    have h1 := (hshift q).mono_set (by
      rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ α 0 + ((q : ℝ) + 1) * (2 * Real.pi)),
        Set.uIcc_of_le (by linarith [Real.pi_pos])]
      intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
    have h2 := (hshift (q + 1)).mono_set (by
      rw [Set.uIcc_of_le (by linarith [hq_lo, Real.pi_pos] : α 0 + ((q : ℝ) + 1) * (2 * Real.pi) ≤ 2 * Real.pi),
        Set.uIcc_of_le (by push_cast; linarith [Real.pi_pos])]
      intro x hx; exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2, hq_hi]⟩)
    exact h1.trans h2
  refine ⟨hint_0, ?_⟩
  have hshift_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ = ∫ θ in α 0..α m, F θ := by
    rw [hα_wrap]
    simpa [zero_add] using (hF_per.intervalIntegral_add_eq (α 0) 0).symm
  rw [hshift_eq, ← sum_intervalIntegral_range (m := m) α F (fun i hi => (hpiece i hi).1)]
  have hsum : ∑ i ∈ Finset.range m, ∫ θ in α i..α (i + 1), F θ =
      ∑ i ∈ Finset.range m, (⟪c (i + 1), uVec (α i)⟫_ℝ * ⟪c (i + 1), tVec (α i)⟫_ℝ -
        ⟪c (i + 1), uVec (α (i + 1))⟫_ℝ * ⟪c (i + 1), tVec (α (i + 1))⟫_ℝ) :=
    Finset.sum_congr rfl fun i hi => (hpiece i (Finset.mem_range.mp hi)).2
  rw [hsum, Finset.sum_sub_distrib]
  have htel_shift : ∑ i ∈ Finset.range m, ⟪c (i + 1), uVec (α (i + 1))⟫_ℝ * ⟪c (i + 1), tVec (α (i + 1))⟫_ℝ =
      ∑ i ∈ Finset.range m, ⟪c i, uVec (α i)⟫_ℝ * ⟪c i, tVec (α i)⟫_ℝ := by
    have htel := Finset.sum_range_sub (fun i => ⟪c i, uVec (α i)⟫_ℝ * ⟪c i, tVec (α i)⟫_ℝ) m
    have hcm : c m = c 0 := by simpa using hper 0
    rw [Finset.sum_sub_distrib, hcm, hα_wrap, uVec_add_two_pi, tVec_add_two_pi, sub_self] at htel
    linarith
  rw [htel_shift, ← Finset.sum_sub_distrib]
  unfold polyArea
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := hα_edge i
  have hu_eq : ⟪c (i + 1), uVec (α i)⟫_ℝ = ⟪c i, uVec (α i)⟫_ℝ := by
    have horth : ⟪c (i + 1) - c i, uVec (α i)⟫_ℝ = 0 := by
      rw [he, inner_uVec]; simp [tVec]; ring
    rw [inner_sub_left] at horth; linarith
  have ht_diff : ⟪c (i + 1), tVec (α i)⟫_ℝ - ⟪c i, tVec (α i)⟫_ℝ = 1 := by
    rw [← inner_sub_left, he, real_inner_self_eq_norm_sq, norm_tVec]; norm_num
  have hdet : ⟪c i, uVec (α i)⟫_ℝ = c i 0 * c (i + 1) 1 - c i 1 * c (i + 1) 0 := by
    have h0 : Real.sin (α i) = -(c (i + 1) 0 - c i 0) := by
      have := congrArg (fun v : ℝ² => v 0) he; simp [tVec] at this; linarith
    have h1 : Real.cos (α i) = c (i + 1) 1 - c i 1 := by
      have := congrArg (fun v : ℝ² => v 1) he; simp [tVec] at this; linarith
    rw [inner_uVec, h0, h1]; ring
  rw [hu_eq, ← mul_sub, ht_diff, mul_one, hdet]

/-- Helper: if `F` is `π`-antiperiodic (`F (x + π) = -F x`) and integrable on `[0, 2π]`, then
`∫_0^{2π} F = 0`. -/
lemma integral_zero_of_antiperiodic {F : ℝ → ℝ} (hanti : ∀ x, F (x + Real.pi) = -F x)
    (hint : IntervalIntegrable F volume 0 (2 * Real.pi)) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), F x = 0 := by
  have h1 : IntervalIntegrable F volume 0 Real.pi :=
    hint.mono_set (by rw [Set.uIcc_of_le Real.pi_pos.le, Set.uIcc_of_le (by linarith [Real.pi_pos])]; intro x hx; exact ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩)
  have h2 : IntervalIntegrable F volume Real.pi (2 * Real.pi) :=
    hint.mono_set (by rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.uIcc_of_le (by linarith [Real.pi_pos])]; intro x hx; exact ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hshift : ∫ x in Real.pi..(2 * Real.pi), F x = -∫ x in (0 : ℝ)..Real.pi, F x := by
    have hcomp := intervalIntegral.integral_comp_add_right F Real.pi (a := (0 : ℝ)) (b := Real.pi)
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
    rw [← hcomp]
    have hneg : (fun x => F (x + Real.pi)) = fun x => -F x := funext hanti
    rw [hneg, intervalIntegral.integral_neg]
  linarith

/-- Helper: integrability on `[a, b]` of any bounded piecewise-continuous function. -/
lemma integrable_of_bounded_piecewise {F : ℝ → ℝ} {B : ℝ} (hF : ∀ x, |F x| ≤ B)
    (S : Finset ℝ) {a b : ℝ} (hab : a < b)
    (hcont : ∀ u w, a ≤ u → u < w → w ≤ b → (∀ x ∈ Set.Ioo u w, x ∉ S) → ContinuousOn F (Set.Ioo u w)) :
    IntervalIntegrable F volume a b := by
  obtain ⟨r, P, hPa, hPb, hPlt, hPav⟩ := exists_partition_avoiding S hab
  have hP_mono : ∀ i j, i ≤ j → j ≤ r → P i ≤ P j := by
    intro i j hij hjr; induction j with
    | zero => have hi0 : i = 0 := by omega
              rw [hi0]
    | succ t iht =>
      by_cases hit : i ≤ t
      · exact (iht hit (by omega)).trans (hPlt t (by omega)).le
      · have hit1 : i = t + 1 := by omega
        rw [hit1]
  have hstep : ∀ k < r, IntervalIntegrable F volume (P k) (P (k + 1)) := by
    intro k hk
    have hlt := hPlt k hk
    have ha_k : a ≤ P k := hPa ▸ hP_mono 0 k (Nat.zero_le _) (by omega)
    have hb_k : P (k + 1) ≤ b := hPb ▸ hP_mono (k + 1) r (by omega) le_rfl
    have hc : ContinuousOn F (Set.Ioo (P k) (P (k + 1))) := hcont (P k) (P (k + 1)) ha_k hlt hb_k (hPav k hk)
    have hmeas : AEStronglyMeasurable F (volume.restrict (Set.Ioc (P k) (P (k + 1)))) := by
      have hae : Set.Ioo (P k) (P (k + 1)) =ᵐ[volume] Set.Ioc (P k) (P (k + 1)) :=
        MeasureTheory.Ioo_ae_eq_Ioc
      have hm1 : AEStronglyMeasurable F (volume.restrict (Set.Ioo (P k) (P (k + 1)))) :=
        hc.aestronglyMeasurable measurableSet_Ioo
      rwa [Measure.restrict_congr_set hae] at hm1
    have hbdd : ∀ᵐ x ∂(volume.restrict (Set.Ioc (P k) (P (k + 1)))), ‖F x‖ ≤ B :=
      Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hF x
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr
      (MeasureTheory.Integrable.of_bound hmeas B hbdd)
  have hch : ∀ k ≤ r, IntervalIntegrable F volume (P 0) (P k) := by
    intro k hk; induction k with
    | zero => exact IntervalIntegrable.refl
    | succ j ih => exact (ih (by omega)).trans (hstep j (by omega))
  simpa [hPa, hPb] using hch r le_rfl

/-- Integration by parts of `h' ξ' - h ξ` on `[α i, α (i + 1)]` for any Lipschitz piecewise-C¹
function `(ξ, ξ')` with finite breakpoint set `S_ξ`. -/
lemma ibp_suppFun_arc (v : ℝ²) {a b : ℝ} (hab : a < b)
    {ξ ξ' : ℝ → ℝ} {Lξ : ℝ} (hLξ : 0 ≤ Lξ)
    (hlip : ∀ x y, |ξ x - ξ y| ≤ Lξ * |x - y|)
    (S : Finset ℝ)
    (hpiece : ∀ u w, a ≤ u → u < w → w ≤ b → (∀ x ∈ Set.Ioo u w, x ∉ S) →
      ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc u w) ∧
        ∀ x ∈ Set.Ioo u w, HasDerivAt ξ (d x) x ∧ ξ' x = d x) :
    IntervalIntegrable (fun θ => ⟪v, tVec θ⟫_ℝ * ξ' θ - ⟪v, uVec θ⟫_ℝ * ξ θ) volume a b ∧
    ∫ θ in a..b, (⟪v, tVec θ⟫_ℝ * ξ' θ - ⟪v, uVec θ⟫_ℝ * ξ θ) =
      ⟪v, tVec b⟫_ℝ * ξ b - ⟪v, tVec a⟫_ℝ * ξ a := by
  have hξ_cont : Continuous ξ := by
    rw [Metric.continuous_iff]; intro x ε hε
    refine ⟨ε / (Lξ + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 := hlip y x
    have h2 : Lξ * |y - x| ≤ (Lξ + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : (Lξ + 1) * |y - x| < (Lξ + 1) * (ε / (Lξ + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    rw [mul_div_cancel₀ ε (by linarith)] at h3; linarith
  obtain ⟨r, P, hPa, hPb, hPlt, hPav⟩ := exists_partition_avoiding S hab
  have hP_mono : ∀ i j, i ≤ j → j ≤ r → P i ≤ P j := by
    intro i j hij hjr; induction j with
    | zero => have hi0 : i = 0 := by omega
              rw [hi0]
    | succ t iht =>
      by_cases hit : i ≤ t
      · exact (iht hit (by omega)).trans (hPlt t (by omega)).le
      · have hit1 : i = t + 1 := by omega
        rw [hit1]
  have hstep : ∀ k < r,
      IntervalIntegrable (fun θ => ⟪v, tVec θ⟫_ℝ * ξ' θ - ⟪v, uVec θ⟫_ℝ * ξ θ) volume (P k) (P (k + 1)) ∧
      ∫ θ in P k..P (k + 1), (⟪v, tVec θ⟫_ℝ * ξ' θ - ⟪v, uVec θ⟫_ℝ * ξ θ) =
        ⟪v, tVec (P (k + 1))⟫_ℝ * ξ (P (k + 1)) - ⟪v, tVec (P k)⟫_ℝ * ξ (P k) := by
    intro k hk
    have ha_k : a ≤ P k := hPa ▸ hP_mono 0 k (Nat.zero_le _) (by omega)
    have hb_k : P (k + 1) ≤ b := hPb ▸ hP_mono (k + 1) r (by omega) le_rfl
    obtain ⟨d, hd_cont, hd_eq⟩ := hpiece (P k) (P (k + 1)) ha_k (hPlt k hk) hb_k (hPav k hk)
    have hle := (hPlt k hk).le
    have hcont_F : ContinuousOn (fun θ => ⟪v, tVec θ⟫_ℝ * ξ θ) (Set.Icc (P k) (P (k + 1))) :=
      ((continuous_inner_tVec v).mul hξ_cont).continuousOn
    have hcont_rhs : ContinuousOn (fun θ => ⟪v, tVec θ⟫_ℝ * d θ - ⟪v, uVec θ⟫_ℝ * ξ θ) (Set.Icc (P k) (P (k + 1))) :=
      ((continuous_inner_tVec v).continuousOn.mul hd_cont).sub ((continuous_inner_uVec v).continuousOn.mul hξ_cont.continuousOn)
    have hderiv : ∀ θ ∈ Set.Ioo (P k) (P (k + 1)),
        HasDerivAt (fun τ => ⟪v, tVec τ⟫_ℝ * ξ τ) (⟪v, tVec θ⟫_ℝ * d θ - ⟪v, uVec θ⟫_ℝ * ξ θ) θ := by
      intro θ hθ
      have hm := (hasDerivAt_inner_tVec v θ).mul (hd_eq θ hθ).1
      have h2 : -⟪v, uVec θ⟫_ℝ * ξ θ + ⟪v, tVec θ⟫_ℝ * d θ =
          ⟪v, tVec θ⟫_ℝ * d θ - ⟪v, uVec θ⟫_ℝ * ξ θ := by ring
      rwa [h2] at hm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont_F hderiv
      (hcont_rhs.intervalIntegrable_of_Icc hle)
    have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (P k) (P (k + 1)) →
        (⟪v, tVec θ⟫_ℝ * ξ' θ - ⟪v, uVec θ⟫_ℝ * ξ θ) = (⟪v, tVec θ⟫_ℝ * d θ - ⟪v, uVec θ⟫_ℝ * ξ θ) := by
      have hne : ∀ᵐ θ ∂volume, θ ≠ P (k + 1) := by rw [ae_iff]; simp
      filter_upwards [hne] with θ hne hmem
      rw [Set.uIoc_of_le hle] at hmem
      rw [(hd_eq θ ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩).2]
    have hint_k := (hcont_rhs.intervalIntegrable_of_Icc hle).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun x hx hm' => (hx hm').symm))
    exact ⟨hint_k, (intervalIntegral.integral_congr_ae hae).trans hftc⟩
  have hch : ∀ k ≤ r,
      IntervalIntegrable (fun θ => ⟪v, tVec θ⟫_ℝ * ξ' θ - ⟪v, uVec θ⟫_ℝ * ξ θ) volume (P 0) (P k) := by
    intro k hk; induction k with
    | zero => exact IntervalIntegrable.refl
    | succ j ih => exact (ih (by omega)).trans (hstep j (by omega)).1
  have hsum := sum_intervalIntegral_range (m := r) P
    (fun θ => ⟪v, tVec θ⟫_ℝ * ξ' θ - ⟪v, uVec θ⟫_ℝ * ξ θ) (fun k hk => (hstep k hk).1)
  have htel := Finset.sum_range_sub (fun k => ⟪v, tVec (P k)⟫_ℝ * ξ (P k)) r
  have hsum_eq : ∑ k ∈ Finset.range r, ∫ θ in P k..P (k + 1), (⟪v, tVec θ⟫_ℝ * ξ' θ - ⟪v, uVec θ⟫_ℝ * ξ θ) =
      ⟪v, tVec (P r)⟫_ℝ * ξ (P r) - ⟪v, tVec (P 0)⟫_ℝ * ξ (P 0) := by
    rw [Finset.sum_congr rfl fun k hk => (hstep k (Finset.mem_range.mp hk)).2, htel]
  rw [hPa, hPb] at hsum hsum_eq
  exact ⟨by simpa [hPa, hPb] using hch r le_rfl, hsum.symm.trans hsum_eq⟩

/-- Even width-deficit bound and upper bound on the odd Wirtinger energy `Q(h_-)`. -/
lemma even_area_bound_and_odd_Q (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (hper : ∀ i, c (i + m) = c i)
    (α : ℕ → ℝ) (hα_step : ∀ i, 0 < α (i + 1) - α i ∧ α (i + 1) - α i < Real.pi)
    (hα_wrap : α m = α 0 + 2 * Real.pi)
    (hα_edge : ∀ i, c (i + 1) - c i = tVec (α i))
    (hleft : ∀ i j, 0 ≤ (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) -
      (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (D : ℝ) (hdiam : ∀ i < m, ∀ j < m, dist (c i) (c j) ≤ D) :
    ((1 / 8 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (D ^ 2 - widthFun c m hm θ ^ 2) ≤
      Real.pi * D ^ 2 / 4 - polyArea c m) ∧
    (IntervalIntegrable (fun θ =>
      ((suppDeriv c m α θ - suppDeriv c m α (θ + Real.pi)) / 2) ^ 2 -
      ((suppFun c m hm θ - suppFun c m hm (θ + Real.pi)) / 2) ^ 2) volume 0 (2 * Real.pi)) ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((suppDeriv c m α θ - suppDeriv c m α (θ + Real.pi)) / 2) ^ 2 -
       ((suppFun c m hm θ - suppFun c m hm (θ + Real.pi)) / 2) ^ 2) ≤
      2 * (Real.pi * D ^ 2 / 4 - polyArea c m)) := by
  classical
  let h := suppFun c m hm
  let h' := suppDeriv c m α
  let hp : ℝ → ℝ := fun θ => (h θ + h (θ + Real.pi)) / 2
  let hm_ : ℝ → ℝ := fun θ => (h θ - h (θ + Real.pi)) / 2
  let hp' : ℝ → ℝ := fun θ => (h' θ + h' (θ + Real.pi)) / 2
  let hm' : ℝ → ℝ := fun θ => (h' θ - h' (θ + Real.pi)) / 2
  obtain ⟨Lh, hLh, hlip_h⟩ := suppFun_lipschitz c m hm
  obtain ⟨Mh, hMh, hbdd_h'⟩ := suppDeriv_bdd c m hm hper α hα_step
  have hper_h : ∀ x, h (x + 2 * Real.pi) = h x := suppFun_add_two_pi c m hm
  have hper_h' : ∀ x, h' (x + 2 * Real.pi) = h' x := suppDeriv_add_two_pi c m α
  have hodd_hm : ∀ x, hm_ (x + Real.pi) = -hm_ x := fun x => by
    dsimp only [hm_]; rw [show x + Real.pi + Real.pi = x + 2 * Real.pi by ring, hper_h]; ring
  have hodd_hm' : ∀ x, hm' (x + Real.pi) = -hm' x := fun x => by
    dsimp only [hm']; rw [show x + Real.pi + Real.pi = x + 2 * Real.pi by ring, hper_h']; ring
  have heven_hp : ∀ x, hp (x + Real.pi) = hp x := fun x => by
    dsimp only [hp]; rw [show x + Real.pi + Real.pi = x + 2 * Real.pi by ring, hper_h]; ring
  have heven_hp' : ∀ x, hp' (x + Real.pi) = hp' x := fun x => by
    dsimp only [hp']; rw [show x + Real.pi + Real.pi = x + 2 * Real.pi by ring, hper_h']; ring
  have hlip_hm : ∀ x y, |hm_ x - hm_ y| ≤ Lh * |x - y| := fun x y => by
    have h1 := hlip_h x y
    have h2 := hlip_h (x + Real.pi) (y + Real.pi)
    rw [show x + Real.pi - (y + Real.pi) = x - y by ring] at h2
    have h3 : hm_ x - hm_ y = ((h x - h y) - (h (x + Real.pi) - h (y + Real.pi))) / 2 := by dsimp only [hm_]; ring
    rw [h3, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub (h x - h y) (h (x + Real.pi) - h (y + Real.pi))
    linarith
  have hbdd_hm' : ∀ x, |hm' x| ≤ Mh := fun x => by
    have h1 := hbdd_h' x; have h2 := hbdd_h' (x + Real.pi)
    dsimp only [hm']; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub (h' x) (h' (x + Real.pi)); linarith
  have hbdd_hp' : ∀ x, |hp' x| ≤ Mh := fun x => by
    have h1 := hbdd_h' x; have h2 := hbdd_h' (x + Real.pi)
    dsimp only [hp']; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le (h' x) (h' (x + Real.pi)); linarith
  -- Breakpoint set Sh = image of range m under α
  let Sh : Finset ℝ := (Finset.range m).image α
  have hpiece_h : ∀ a b, a < b → (∀ x ∈ Set.Ioo a b, ∀ k : ℤ, x - k * Real.pi ∉ Sh) →
      ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc a b) ∧
        ∀ x ∈ Set.Ioo a b, HasDerivAt h (d x) x ∧ h' x = d x := by
    intro a b hab hav
    refine suppFun_piecewise_deriv c m hm hper α hα_step hα_wrap hα_edge hleft hab ?_
    intro x hx k i hi heq
    have hmem : α i ∈ Sh := Finset.mem_image_of_mem α (Finset.mem_range.mpr hi)
    have h1 := hav x hx (2 * k)
    rw [show x - ((2 * k : ℤ) : ℝ) * Real.pi = x - (k : ℝ) * (2 * Real.pi) by push_cast; ring, heq] at h1
    exact h1 hmem
  have hpiece_hm : ∀ a b, a < b → (∀ x ∈ Set.Ioo a b, ∀ k : ℤ, x - k * Real.pi ∉ Sh) →
      ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc a b) ∧
        ∀ x ∈ Set.Ioo a b, HasDerivAt hm_ (d x) x ∧ hm' x = d x := by
    intro a b hab hav
    obtain ⟨d1, hd1c, hd1⟩ := hpiece_h a b hab hav
    have hav2 : ∀ y ∈ Set.Ioo (a + Real.pi) (b + Real.pi), ∀ k : ℤ, y - k * Real.pi ∉ Sh := by
      intro y hy k hmem
      have := hav (y - Real.pi) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (k - 1)
      rw [show y - Real.pi - ((k - 1 : ℤ) : ℝ) * Real.pi = y - (k : ℝ) * Real.pi by push_cast; ring] at this
      exact this hmem
    obtain ⟨d2, hd2c, hd2⟩ := hpiece_h (a + Real.pi) (b + Real.pi) (by linarith) hav2
    refine ⟨fun x => (d1 x - d2 (x + Real.pi)) / 2, ?_, ?_⟩
    · refine (hd1c.sub (hd2c.comp (continuous_add_const Real.pi).continuousOn ?_)).div_const 2
      intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro x hx
      obtain ⟨hder1, heq1⟩ := hd1 x hx
      obtain ⟨hder2, heq2⟩ := hd2 (x + Real.pi) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact ⟨(hder1.sub (hder2.comp_add_const x Real.pi)).div_const 2, by dsimp only [hm']; rw [heq1, heq2]⟩
  -- Apply Wirtinger to hm_
  obtain ⟨hint_hm, hQ_hm_nn⟩ := wirtinger_odd_periodic hLh hMh hodd_hm hodd_hm' hlip_hm hbdd_hm' Sh hpiece_hm
  -- Also collect integrability of hp^2, hp'^2, cross term on [0, 2π]
  have hcont_h : Continuous h := by
    rw [Metric.continuous_iff]; intro x ε hε
    refine ⟨ε / (Lh + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 := hlip_h y x
    have h2 : Lh * |y - x| ≤ (Lh + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : (Lh + 1) * |y - x| < (Lh + 1) * (ε / (Lh + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    rw [mul_div_cancel₀ ε (by linarith)] at h3; linarith
  have hcont_hp : Continuous hp := (hcont_h.add (hcont_h.comp (continuous_id.add continuous_const))).div_const 2
  have hcont_hm : Continuous hm_ := (hcont_h.sub (hcont_h.comp (continuous_id.add continuous_const))).div_const 2
  -- Build a finite breakpoint set on [0, 2π] for Sh + k * π
  have hSh_bdd : ∃ K : ℕ, ∀ s ∈ Sh, |s| ≤ K * Real.pi := by
    obtain ⟨s0, _, hs0⟩ := Sh.exists_max_image (fun s => |s|) (Finset.image_nonempty.mpr (Finset.nonempty_range_iff.mpr hm.ne'))
    obtain ⟨K, hK⟩ := exists_nat_gt (|s0| / Real.pi)
    refine ⟨K, fun s hs => ?_⟩
    have := (div_lt_iff₀ Real.pi_pos).mp hK; linarith [hs0 s hs]
  obtain ⟨Kh, hKh⟩ := hSh_bdd
  let ksh : Finset ℤ := Finset.Icc (-(Kh : ℤ) - 4) ((Kh : ℤ) + 4)
  let Sh_loc : Finset ℝ := (Sh ×ˢ ksh).image (fun p => p.1 + (p.2 : ℝ) * Real.pi)
  have hSh_loc_av : ∀ a b, 0 ≤ a → a < b → b ≤ 2 * Real.pi → (∀ x ∈ Set.Ioo a b, x ∉ Sh_loc) →
      ∀ x ∈ Set.Ioo a b, ∀ k : ℤ, x - k * Real.pi ∉ Sh := by
    intro a b ha0 hab hb2 hav x hx k hkS
    have hsb := hKh _ hkS
    have hk_lo : (-(Kh : ℤ) - 4 : ℤ) ≤ k := by
      by_contra hlt; push Not at hlt
      have hk' : (k : ℝ) ≤ -(Kh : ℝ) - 5 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
      nlinarith [Real.pi_pos, (abs_le.mp hsb).2, hx.1]
    have hk_hi : k ≤ ((Kh : ℤ) + 4 : ℤ) := by
      by_contra hgt; push Not at hgt
      have hk' : (Kh : ℝ) + 5 ≤ (k : ℝ) := by exact_mod_cast (by omega : ((Kh : ℤ) + 5 : ℤ) ≤ k)
      nlinarith [Real.pi_pos, (abs_le.mp hsb).1, hx.2]
    have hmem : x ∈ Sh_loc := Finset.mem_image.mpr ⟨(x - k * Real.pi, k),
      Finset.mem_product.mpr ⟨hkS, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩⟩, by ring⟩
    exact hav x hx hmem
  have hpiece_hp' : ∀ a b, 0 ≤ a → a < b → b ≤ 2 * Real.pi → (∀ x ∈ Set.Ioo a b, x ∉ Sh_loc) →
      ContinuousOn hp' (Set.Ioo a b) ∧ ContinuousOn hm' (Set.Ioo a b) := by
    intro a b ha0 hab hb2 hav
    have hav0 := hSh_loc_av a b ha0 hab hb2 hav
    obtain ⟨d1, hd1c, hd1⟩ := hpiece_h a b hab hav0
    have hav2 : ∀ y ∈ Set.Ioo (a + Real.pi) (b + Real.pi), ∀ k : ℤ, y - k * Real.pi ∉ Sh := by
      intro y hy k hkS
      have := hav0 (y - Real.pi) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (k - 1)
      rw [show y - Real.pi - ((k - 1 : ℤ) : ℝ) * Real.pi = y - (k : ℝ) * Real.pi by push_cast; ring] at this
      exact this hkS
    obtain ⟨d2, hd2c, hd2⟩ := hpiece_h (a + Real.pi) (b + Real.pi) (by linarith) hav2
    have hc1 : ContinuousOn h' (Set.Ioo a b) :=
      (hd1c.mono Set.Ioo_subset_Icc_self).congr fun x hx => (hd1 x hx).2
    have hc2 : ContinuousOn (fun x => h' (x + Real.pi)) (Set.Ioo a b) := by
      refine ((hd2c.mono Set.Ioo_subset_Icc_self).comp (continuous_add_const Real.pi).continuousOn ?_).congr ?_
      · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · intro x hx; exact (hd2 (x + Real.pi) ⟨by linarith [hx.1], by linarith [hx.2]⟩).2
    exact ⟨(hc1.add hc2).div_const 2, (hc1.sub hc2).div_const 2⟩
  -- Bound |h| ≤ Rh on [0, 2π]
  obtain ⟨Rh, hRh⟩ : ∃ Rh : ℝ, 0 ≤ Rh ∧ ∀ x, |h x| ≤ Rh := by
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.range m) (fun i => ‖c i‖)
      (Finset.nonempty_range_iff.mpr hm.ne')
    refine ⟨‖c k‖, norm_nonneg _, fun x => ?_⟩
    obtain ⟨i, hi, heq⟩ := suppFun_exists_attainer c m hm x
    change |suppFun c m hm x| ≤ ‖c k‖
    rw [heq]
    calc |⟪c i, uVec x⟫_ℝ| ≤ ‖c i‖ * ‖uVec x‖ := abs_real_inner_le_norm _ _
      _ = ‖c i‖ := by rw [norm_uVec, mul_one]
      _ ≤ ‖c k‖ := hk i (Finset.mem_range.mpr hi)
  have hbdd_hp : ∀ x, |hp x| ≤ Rh := fun x => by
    dsimp only [hp]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (h x) (h (x + Real.pi)), hRh.2 x, hRh.2 (x + Real.pi)]
  have hbdd_hm : ∀ x, |hm_ x| ≤ Rh := fun x => by
    dsimp only [hm_]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub (h x) (h (x + Real.pi)), hRh.2 x, hRh.2 (x + Real.pi)]
  -- Integrability on [0, 2π] of hp'^2 and cross term G
  let G : ℝ → ℝ := fun θ => hp θ * hm_ θ - hp' θ * hm' θ
  have hint_hp'sq : IntervalIntegrable (fun θ => hp' θ ^ 2) volume 0 (2 * Real.pi) := by
    refine integrable_of_bounded_piecewise (B := Mh ^ 2) (fun x => ?_) Sh_loc (by positivity) ?_
    · rw [abs_of_nonneg (sq_nonneg _)]; simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hMh]; exact hbdd_hp' x)
    · intro a b ha0 hab hb2 hav
      exact (hpiece_hp' a b ha0 hab hb2 hav).1.pow 2
  have hint_G : IntervalIntegrable G volume 0 (2 * Real.pi) := by
    refine integrable_of_bounded_piecewise (B := Rh * Rh + Mh * Mh) (fun x => ?_) Sh_loc (by positivity) ?_
    · dsimp only [G]
      have h1 : |hp x * hm_ x| ≤ Rh * Rh := by rw [abs_mul]; exact mul_le_mul (hbdd_hp x) (hbdd_hm x) (abs_nonneg _) hRh.1
      have h2 : |hp' x * hm' x| ≤ Mh * Mh := by rw [abs_mul]; exact mul_le_mul (hbdd_hp' x) (hbdd_hm' x) (abs_nonneg _) hMh
      linarith [abs_sub (hp x * hm_ x) (hp' x * hm' x)]
    · intro a b ha0 hab hb2 hav
      obtain ⟨hcp, hcm⟩ := hpiece_hp' a b ha0 hab hb2 hav
      exact (hcont_hp.continuousOn.mul hcont_hm.continuousOn).sub (hcp.mul hcm)
  have hG_anti : ∀ x, G (x + Real.pi) = -G x := fun x => by
    dsimp only [G]; rw [heven_hp, hodd_hm, heven_hp', hodd_hm']; ring
  have hG_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ = 0 := integral_zero_of_antiperiodic hG_anti hint_G
  have hblaschke := blaschke_area_eq c m hm hper α hα_step hα_wrap hα_edge hleft
  have hint_D_w : IntervalIntegrable (fun θ => D ^ 2 - widthFun c m hm θ ^ 2) volume 0 (2 * Real.pi) := by
    have hcw : Continuous (widthFun c m hm) := hcont_h.add (hcont_h.comp (continuous_id.add continuous_const))
    exact (continuous_const.sub (hcw.pow 2)).intervalIntegrable (μ := volume) _ _
  have hpt_decomp : ∀ θ,
      (D ^ 2 / 4 - (h θ ^ 2 - h' θ ^ 2)) =
      (1 / 4 : ℝ) * (D ^ 2 - widthFun c m hm θ ^ 2) + hp' θ ^ 2 + (hm' θ ^ 2 - hm_ θ ^ 2) - 2 * G θ := by
    intro θ
    have hw : widthFun c m hm θ = 2 * hp θ := by dsimp only [widthFun, hp, h]; ring
    rw [hw]
    dsimp only [hp, hm_, hp', hm', G]
    ring
  have hint_decomp :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (D ^ 2 / 4 - (h θ ^ 2 - h' θ ^ 2)) =
      (1 / 4 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (D ^ 2 - widthFun c m hm θ ^ 2)) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), hp' θ ^ 2) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (hm' θ ^ 2 - hm_ θ ^ 2)) := by
    have hfun : (fun θ => D ^ 2 / 4 - (h θ ^ 2 - h' θ ^ 2)) =
        fun θ => ((1 / 4 : ℝ) * (D ^ 2 - widthFun c m hm θ ^ 2) + hp' θ ^ 2 + (hm' θ ^ 2 - hm_ θ ^ 2)) - 2 * G θ :=
      funext hpt_decomp
    rw [hfun]
    have hI1 : IntervalIntegrable (fun θ => (1 / 4 : ℝ) * (D ^ 2 - widthFun c m hm θ ^ 2)) volume 0 (2 * Real.pi) :=
      hint_D_w.const_mul _
    have hI12 : IntervalIntegrable (fun θ => (1 / 4 : ℝ) * (D ^ 2 - widthFun c m hm θ ^ 2) + hp' θ ^ 2) volume 0 (2 * Real.pi) :=
      hI1.add hint_hp'sq
    have hI123 := hI12.add hint_hm
    rw [intervalIntegral.integral_sub hI123 (hint_G.const_mul 2),
      intervalIntegral.integral_add hI12 hint_hm,
      intervalIntegral.integral_add hI1 hint_hp'sq,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hG_zero]
    ring
  have hlhs_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), (D ^ 2 / 4 - (h θ ^ 2 - h' θ ^ 2)) =
      2 * (Real.pi * D ^ 2 / 4 - polyArea c m) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hblaschke.1, hblaschke.2]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hhp'sq_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), hp' θ ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ => sq_nonneg _
  have hDw_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (D ^ 2 - widthFun c m hm θ ^ 2) := by
    refine intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_
    have hwle := widthFun_le_diam c m hm D hdiam θ
    have hwnn : 0 ≤ widthFun c m hm θ := by
      have h1 : ⟪c 0, uVec θ⟫_ℝ ≤ suppFun c m hm θ := Finset.le_sup' (fun j => ⟪c j, uVec θ⟫_ℝ) (Finset.mem_range.mpr hm)
      have h2 : ⟪c 0, uVec (θ + Real.pi)⟫_ℝ ≤ suppFun c m hm (θ + Real.pi) := Finset.le_sup' (fun j => ⟪c j, uVec (θ + Real.pi)⟫_ℝ) (Finset.mem_range.mpr hm)
      rw [uVec_add_pi, inner_neg_right] at h2
      dsimp only [widthFun]; linarith
    nlinarith
  have hQ_hm_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), (hm' θ ^ 2 - hm_ θ ^ 2) ≤
      2 * (Real.pi * D ^ 2 / 4 - polyArea c m) := by linarith
  exact ⟨by linarith, hint_hm, hQ_hm_le⟩

/-- Odd test-function bound: for any odd Lipschitz piecewise-C¹ `(ξ, ξ')`,
`(∑_{i < m} ξ(α_i))² ≤ 2 (π D² / 4 - polyArea) ∫_0^{2π} (ξ'² - ξ²)`. -/
lemma odd_test_bound (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m) (hper : ∀ i, c (i + m) = c i)
    (α : ℕ → ℝ) (hα_step : ∀ i, 0 < α (i + 1) - α i ∧ α (i + 1) - α i < Real.pi)
    (hα_wrap : α m = α 0 + 2 * Real.pi)
    (hα_edge : ∀ i, c (i + 1) - c i = tVec (α i))
    (hleft : ∀ i j, 0 ≤ (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) -
      (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (D : ℝ) (hdiam : ∀ i < m, ∀ j < m, dist (c i) (c j) ≤ D)
    (ξ ξ' : ℝ → ℝ) (Lξ Mξ : ℝ) (hLξ : 0 ≤ Lξ) (hMξ : 0 ≤ Mξ)
    (hodd_ξ : ∀ x, ξ (x + Real.pi) = -ξ x) (hodd_ξ' : ∀ x, ξ' (x + Real.pi) = -ξ' x)
    (hlip_ξ : ∀ x y, |ξ x - ξ y| ≤ Lξ * |x - y|) (hbdd_ξ' : ∀ x, |ξ' x| ≤ Mξ)
    (Sξ : Finset ℝ)
    (hpiece_ξ : ∀ a b, a < b → (∀ x ∈ Set.Ioo a b, ∀ k : ℤ, x - k * Real.pi ∉ Sξ) →
      ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc a b) ∧
        ∀ x ∈ Set.Ioo a b, HasDerivAt ξ (d x) x ∧ ξ' x = d x) :
    (∑ i ∈ Finset.range m, ξ (α i)) ^ 2 ≤
      2 * (Real.pi * D ^ 2 / 4 - polyArea c m) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (ξ' θ ^ 2 - ξ θ ^ 2) := by
  classical
  have ⟨_, hint_hm, hQ_hm_le⟩ := even_area_bound_and_odd_Q c m hm hper α hα_step hα_wrap hα_edge hleft D hdiam
  let h := suppFun c m hm
  let h' := suppDeriv c m α
  let hp : ℝ → ℝ := fun θ => (h θ + h (θ + Real.pi)) / 2
  let hm_ : ℝ → ℝ := fun θ => (h θ - h (θ + Real.pi)) / 2
  let hp' : ℝ → ℝ := fun θ => (h' θ + h' (θ + Real.pi)) / 2
  let hm' : ℝ → ℝ := fun θ => (h' θ - h' (θ + Real.pi)) / 2
  obtain ⟨Lh, hLh, hlip_h⟩ := suppFun_lipschitz c m hm
  obtain ⟨Mh, hMh, hbdd_h'⟩ := suppDeriv_bdd c m hm hper α hα_step
  have hper_h : ∀ x, h (x + 2 * Real.pi) = h x := suppFun_add_two_pi c m hm
  have hper_h' : ∀ x, h' (x + 2 * Real.pi) = h' x := suppDeriv_add_two_pi c m α
  have hodd_hm : ∀ x, hm_ (x + Real.pi) = -hm_ x := fun x => by
    dsimp only [hm_]; rw [show x + Real.pi + Real.pi = x + 2 * Real.pi by ring, hper_h]; ring
  have hodd_hm' : ∀ x, hm' (x + Real.pi) = -hm' x := fun x => by
    dsimp only [hm']; rw [show x + Real.pi + Real.pi = x + 2 * Real.pi by ring, hper_h']; ring
  have heven_hp : ∀ x, hp (x + Real.pi) = hp x := fun x => by
    dsimp only [hp]; rw [show x + Real.pi + Real.pi = x + 2 * Real.pi by ring, hper_h]; ring
  have heven_hp' : ∀ x, hp' (x + Real.pi) = hp' x := fun x => by
    dsimp only [hp']; rw [show x + Real.pi + Real.pi = x + 2 * Real.pi by ring, hper_h']; ring
  have hlip_hm : ∀ x y, |hm_ x - hm_ y| ≤ Lh * |x - y| := fun x y => by
    have h1 := hlip_h x y
    have h2 := hlip_h (x + Real.pi) (y + Real.pi)
    rw [show x + Real.pi - (y + Real.pi) = x - y by ring] at h2
    have h3 : hm_ x - hm_ y = ((h x - h y) - (h (x + Real.pi) - h (y + Real.pi))) / 2 := by dsimp only [hm_]; ring
    rw [h3, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub (h x - h y) (h (x + Real.pi) - h (y + Real.pi))]
  have hbdd_hm' : ∀ x, |hm' x| ≤ Mh := fun x => by
    dsimp only [hm']; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub (h' x) (h' (x + Real.pi)), hbdd_h' x, hbdd_h' (x + Real.pi)]
  have hbdd_hp' : ∀ x, |hp' x| ≤ Mh := fun x => by
    dsimp only [hp']; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (h' x) (h' (x + Real.pi)), hbdd_h' x, hbdd_h' (x + Real.pi)]
  have hcont_h : Continuous h := by
    rw [Metric.continuous_iff]; intro x ε hε
    refine ⟨ε / (Lh + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 := hlip_h y x
    have h2 : Lh * |y - x| ≤ (Lh + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : (Lh + 1) * |y - x| < (Lh + 1) * (ε / (Lh + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    rw [mul_div_cancel₀ ε (by linarith)] at h3; linarith
  have hcont_hp : Continuous hp := (hcont_h.add (hcont_h.comp (continuous_add_const Real.pi))).div_const 2
  obtain ⟨Rh, hRh1, hRh2⟩ : ∃ Rh : ℝ, 0 ≤ Rh ∧ ∀ x, |h x| ≤ Rh := by
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.range m) (fun i => ‖c i‖)
      (Finset.nonempty_range_iff.mpr hm.ne')
    refine ⟨‖c k‖, norm_nonneg _, fun x => ?_⟩
    obtain ⟨i, hi, heq⟩ := suppFun_exists_attainer c m hm x
    change |suppFun c m hm x| ≤ ‖c k‖
    rw [heq]
    calc |⟪c i, uVec x⟫_ℝ| ≤ ‖c i‖ * ‖uVec x‖ := abs_real_inner_le_norm _ _
      _ = ‖c i‖ := by rw [norm_uVec, mul_one]
      _ ≤ ‖c k‖ := hk i (Finset.mem_range.mpr hi)
  have hbdd_hp : ∀ x, |hp x| ≤ Rh := fun x => by
    dsimp only [hp]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (h x) (h (x + Real.pi)), hRh2 x, hRh2 (x + Real.pi)]
  let Sh : Finset ℝ := (Finset.range m).image α
  have hpiece_h : ∀ a b, a < b → (∀ x ∈ Set.Ioo a b, ∀ k : ℤ, x - k * Real.pi ∉ Sh) →
      ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc a b) ∧
        ∀ x ∈ Set.Ioo a b, HasDerivAt h (d x) x ∧ h' x = d x := by
    intro a b hab hav
    refine suppFun_piecewise_deriv c m hm hper α hα_step hα_wrap hα_edge hleft hab ?_
    intro x hx k i hi heq
    have hmem : α i ∈ Sh := Finset.mem_image_of_mem α (Finset.mem_range.mpr hi)
    have h1 := hav x hx (2 * k)
    rw [show x - ((2 * k : ℤ) : ℝ) * Real.pi = x - (k : ℝ) * (2 * Real.pi) by push_cast; ring, heq] at h1
    exact h1 hmem
  have hpiece_hm : ∀ a b, a < b → (∀ x ∈ Set.Ioo a b, ∀ k : ℤ, x - k * Real.pi ∉ Sh) →
      ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc a b) ∧
        ∀ x ∈ Set.Ioo a b, HasDerivAt hm_ (d x) x ∧ hm' x = d x := by
    intro a b hab hav
    obtain ⟨d1, hd1c, hd1⟩ := hpiece_h a b hab hav
    have hav2 : ∀ y ∈ Set.Ioo (a + Real.pi) (b + Real.pi), ∀ k : ℤ, y - k * Real.pi ∉ Sh := by
      intro y hy k hmem
      have := hav (y - Real.pi) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (k - 1)
      rw [show y - Real.pi - ((k - 1 : ℤ) : ℝ) * Real.pi = y - (k : ℝ) * Real.pi by push_cast; ring] at this
      exact this hmem
    obtain ⟨d2, hd2c, hd2⟩ := hpiece_h (a + Real.pi) (b + Real.pi) (by linarith) hav2
    refine ⟨fun x => (d1 x - d2 (x + Real.pi)) / 2, ?_, ?_⟩
    · refine (hd1c.sub (hd2c.comp (continuous_add_const Real.pi).continuousOn ?_)).div_const 2
      intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro x hx
      obtain ⟨hder1, heq1⟩ := hd1 x hx
      obtain ⟨hder2, heq2⟩ := hd2 (x + Real.pi) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact ⟨(hder1.sub (hder2.comp_add_const x Real.pi)).div_const 2, by dsimp only [hm']; rw [heq1, heq2]⟩
  have hξ_cont : Continuous ξ := by
    rw [Metric.continuous_iff]; intro x ε hε
    refine ⟨ε / (Lξ + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 := hlip_ξ y x
    have h2 : Lξ * |y - x| ≤ (Lξ + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : (Lξ + 1) * |y - x| < (Lξ + 1) * (ε / (Lξ + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    rw [mul_div_cancel₀ ε (by linarith)] at h3; linarith
  have hξ_per : ∀ x, ξ (x + 2 * Real.pi) = ξ x := fun x => by
    rw [show x + 2 * Real.pi = (x + Real.pi) + Real.pi by ring, hodd_ξ, hodd_ξ, neg_neg]
  have hξ'_per : ∀ x, ξ' (x + 2 * Real.pi) = ξ' x := fun x => by
    rw [show x + 2 * Real.pi = (x + Real.pi) + Real.pi by ring, hodd_ξ', hodd_ξ', neg_neg]
  have hξ_bdd : ∃ Rξ : ℝ, 0 ≤ Rξ ∧ ∀ x, |ξ x| ≤ Rξ := by
    have h0 : ∃ θ0 ∈ Set.Icc (0 : ℝ) Real.pi, ξ θ0 = 0 := by
      rcases le_total (ξ 0) 0 with h0 | h0
      · exact intermediate_value_Icc Real.pi_pos.le hξ_cont.continuousOn ⟨h0, by have := hodd_ξ 0; rw [zero_add] at this; linarith⟩
      · exact intermediate_value_Icc' Real.pi_pos.le hξ_cont.continuousOn ⟨by have := hodd_ξ 0; rw [zero_add] at this; linarith, h0⟩
    obtain ⟨θ0, hθ0, hξ0⟩ := h0
    refine ⟨Lξ * (2 * Real.pi), by positivity, fun x => ?_⟩
    let q : ℤ := ⌊(x - θ0) / (2 * Real.pi)⌋
    let x0 : ℝ := x - (q : ℝ) * (2 * Real.pi)
    have hx_eq : ξ x = ξ x0 := by
      have h := (show Function.Periodic ξ (2 * Real.pi) from hξ_per).int_mul q x0
      rw [show x0 + (q : ℝ) * (2 * Real.pi) = x by dsimp only [x0]; ring] at h
      exact h
    have hx0_lo : θ0 ≤ x0 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp (Int.floor_le ((x - θ0) / (2 * Real.pi)))
      dsimp only [x0, q]; linarith
    have hx0_hi : x0 ≤ θ0 + 2 * Real.pi := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp (Int.lt_floor_add_one ((x - θ0) / (2 * Real.pi)))
      dsimp only [x0, q]; linarith
    rw [hx_eq]
    have hlip0 := hlip_ξ x0 θ0
    rw [hξ0, sub_zero, abs_of_nonneg (sub_nonneg.mpr hx0_lo)] at hlip0
    exact hlip0.trans (mul_le_mul_of_nonneg_left (by linarith) hLξ)
  obtain ⟨Rξ, hRξ, hbdd_ξ⟩ := hξ_bdd
  let Sboth : Finset ℝ := Sh ∪ Sξ
  have hQ_comb : ∀ t : ℝ,
      IntervalIntegrable (fun θ => (hm' θ - t * ξ' θ) ^ 2 - (hm_ θ - t * ξ θ) ^ 2) volume 0 (2 * Real.pi) ∧
      0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ((hm' θ - t * ξ' θ) ^ 2 - (hm_ θ - t * ξ θ) ^ 2) := by
    intro t
    refine wirtinger_odd_periodic (by positivity : 0 ≤ Lh + |t| * Lξ) (by positivity : 0 ≤ Mh + |t| * Mξ)
      (fun x => by rw [hodd_hm, hodd_ξ]; ring) (fun x => by rw [hodd_hm', hodd_ξ']; ring)
      (fun x y => ?_) (fun x => ?_) Sboth ?_
    · have h1 := hlip_hm x y; have h2 := hlip_ξ x y
      have heq : (hm_ x - t * ξ x) - (hm_ y - t * ξ y) = (hm_ x - hm_ y) - t * (ξ x - ξ y) := by ring
      rw [heq]
      have htri := abs_sub (hm_ x - hm_ y) (t * (ξ x - ξ y))
      rw [abs_mul] at htri
      nlinarith [abs_nonneg t]
    · have h1 := hbdd_hm' x; have h2 := hbdd_ξ' x
      have htri := abs_sub (hm' x) (t * ξ' x); rw [abs_mul] at htri; nlinarith [abs_nonneg t]
    · intro a b hab hav
      obtain ⟨d1, hd1c, hd1⟩ := hpiece_hm a b hab (fun x hx k hkS => hav x hx k (Finset.mem_union_left _ hkS))
      obtain ⟨d2, hd2c, hd2⟩ := hpiece_ξ a b hab (fun x hx k hkS => hav x hx k (Finset.mem_union_right _ hkS))
      refine ⟨fun x => d1 x - t * d2 x, hd1c.sub (continuousOn_const.mul hd2c), fun x hx => ?_⟩
      exact ⟨(hd1 x hx).1.sub ((hd2 x hx).1.const_mul t), by rw [(hd1 x hx).2, (hd2 x hx).2]⟩
  obtain ⟨hint_ξ, hQ_ξ_nn⟩ := wirtinger_odd_periodic hLξ hMξ hodd_ξ hodd_ξ' hlip_ξ hbdd_ξ' Sξ hpiece_ξ
  have hint_B_hm : IntervalIntegrable (fun θ => hm' θ * ξ' θ - hm_ θ * ξ θ) volume 0 (2 * Real.pi) := by
    have h1 := (hQ_comb 1).1
    have hfun : (fun θ => hm' θ * ξ' θ - hm_ θ * ξ θ) =
        fun θ => ((hm' θ ^ 2 - hm_ θ ^ 2) + (ξ' θ ^ 2 - ξ θ ^ 2) - ((hm' θ - 1 * ξ' θ) ^ 2 - (hm_ θ - 1 * ξ θ) ^ 2)) / 2 := by
      ext θ; ring
    rw [hfun]
    exact ((hint_hm.add hint_ξ).sub h1).div_const 2
  let Qhm := ∫ θ in (0 : ℝ)..(2 * Real.pi), (hm' θ ^ 2 - hm_ θ ^ 2)
  let Qξ := ∫ θ in (0 : ℝ)..(2 * Real.pi), (ξ' θ ^ 2 - ξ θ ^ 2)
  let Bhm := ∫ θ in (0 : ℝ)..(2 * Real.pi), (hm' θ * ξ' θ - hm_ θ * ξ θ)
  have hquad : ∀ t : ℝ, 0 ≤ Qhm - 2 * t * Bhm + t ^ 2 * Qξ := by
    intro t
    have hge := (hQ_comb t).2
    have hfun : (fun θ => (hm' θ - t * ξ' θ) ^ 2 - (hm_ θ - t * ξ θ) ^ 2) =
        fun θ => ((hm' θ ^ 2 - hm_ θ ^ 2) - (2 * t) * (hm' θ * ξ' θ - hm_ θ * ξ θ)) + t ^ 2 * (ξ' θ ^ 2 - ξ θ ^ 2) := by
      ext θ; ring
    rw [hfun, intervalIntegral.integral_add (hint_hm.sub (hint_B_hm.const_mul (2 * t))) (hint_ξ.const_mul (t ^ 2)),
      intervalIntegral.integral_sub hint_hm (hint_B_hm.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hge
    exact hge
  have hcs : Bhm ^ 2 ≤ Qhm * Qξ := by
    rcases eq_or_lt_of_le hQ_ξ_nn with h0 | hpos
    · have hQ0 : Qξ = 0 := h0.symm
      have hB0 : Bhm = 0 := by
        by_contra hne
        have h1 := hquad (Qhm / (2 * Bhm) + 1)
        have h2 := hquad (Qhm / (2 * Bhm) - 1)
        rw [hQ0, mul_zero, add_zero] at h1 h2
        have he1 : Qhm - 2 * (Qhm / (2 * Bhm) + 1) * Bhm = -2 * Bhm := by field_simp [hne]; ring
        have he2 : Qhm - 2 * (Qhm / (2 * Bhm) - 1) * Bhm = 2 * Bhm := by field_simp [hne]; ring
        exact hne (by linarith)
      rw [hB0, hQ0]; norm_num
    · have h1 := hquad (Bhm / Qξ)
      have hsimp : Qhm - 2 * (Bhm / Qξ) * Bhm + (Bhm / Qξ) ^ 2 * Qξ = Qhm - Bhm ^ 2 / Qξ := by
        field_simp [hpos.ne']; ring
      rw [hsimp] at h1
      have := (div_le_iff₀ hpos).mp (by linarith : Bhm ^ 2 / Qξ ≤ Qhm)
      linarith
  have hSboth_bdd : ∃ Kb : ℕ, ∀ s ∈ Sboth, |s| ≤ Kb * Real.pi := by
    have hne : Sboth.Nonempty := (Finset.image_nonempty.mpr (Finset.nonempty_range_iff.mpr hm.ne')).mono Finset.subset_union_left
    obtain ⟨s0, _, hs0⟩ := Sboth.exists_max_image (fun s => |s|) hne
    obtain ⟨Kb, hKb⟩ := exists_nat_gt (|s0| / Real.pi)
    exact ⟨Kb, fun s hs => by have := (div_lt_iff₀ Real.pi_pos).mp hKb; linarith [hs0 s hs]⟩
  obtain ⟨Kb, hKb⟩ := hSboth_bdd
  let ksb : Finset ℤ := Finset.Icc (-(Kb : ℤ) - 4) ((Kb : ℤ) + 4)
  let Sboth_loc : Finset ℝ := (Sboth ×ˢ ksb).image (fun p => p.1 + (p.2 : ℝ) * Real.pi)
  have hint_B_hp : IntervalIntegrable (fun θ => hp' θ * ξ' θ - hp θ * ξ θ) volume 0 (2 * Real.pi) := by
    refine integrable_of_bounded_piecewise (B := Mh * Mξ + Rh * Rξ) (fun x => ?_) Sboth_loc (by positivity) ?_
    · have h1 : |hp' x * ξ' x| ≤ Mh * Mξ := by rw [abs_mul]; exact mul_le_mul (hbdd_hp' x) (hbdd_ξ' x) (abs_nonneg _) hMh
      have h2 : |hp x * ξ x| ≤ Rh * Rξ := by rw [abs_mul]; exact mul_le_mul (hbdd_hp x) (hbdd_ξ x) (abs_nonneg _) hRh1
      linarith [abs_sub (hp' x * ξ' x) (hp x * ξ x)]
    · intro a b ha0 hab hb2 hav
      have hav_both : ∀ x ∈ Set.Ioo a b, ∀ k : ℤ, x - k * Real.pi ∉ Sboth := by
        intro x hx k hkS
        have hsb := hKb _ hkS
        have hk_lo : (-(Kb : ℤ) - 4 : ℤ) ≤ k := by
          by_contra hlt; push Not at hlt
          have hk' : (k : ℝ) ≤ -(Kb : ℝ) - 5 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
          nlinarith [Real.pi_pos, (abs_le.mp hsb).2, hx.1]
        have hk_hi : k ≤ ((Kb : ℤ) + 4 : ℤ) := by
          by_contra hgt; push Not at hgt
          have hk' : (Kb : ℝ) + 5 ≤ (k : ℝ) := by exact_mod_cast (by omega : ((Kb : ℤ) + 5 : ℤ) ≤ k)
          nlinarith [Real.pi_pos, (abs_le.mp hsb).1, hx.2]
        exact hav x hx (Finset.mem_image.mpr ⟨(x - k * Real.pi, k),
          Finset.mem_product.mpr ⟨hkS, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩⟩, by ring⟩)
      obtain ⟨dξ, hdξc, hdξ⟩ := hpiece_ξ a b hab (fun x hx k hkS => hav_both x hx k (Finset.mem_union_right _ hkS))
      have hcξ' : ContinuousOn ξ' (Set.Ioo a b) := (hdξc.mono Set.Ioo_subset_Icc_self).congr fun x hx => (hdξ x hx).2
      have hav_h : ∀ x ∈ Set.Ioo a b, ∀ k : ℤ, x - k * Real.pi ∉ Sh := fun x hx k hkS => hav_both x hx k (Finset.mem_union_left _ hkS)
      obtain ⟨d1, hd1c, hd1⟩ := hpiece_h a b hab hav_h
      have hav2 : ∀ y ∈ Set.Ioo (a + Real.pi) (b + Real.pi), ∀ k : ℤ, y - k * Real.pi ∉ Sh := by
        intro y hy k hkS
        have := hav_h (y - Real.pi) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (k - 1)
        rw [show y - Real.pi - ((k - 1 : ℤ) : ℝ) * Real.pi = y - (k : ℝ) * Real.pi by push_cast; ring] at this
        exact this hkS
      obtain ⟨d2, hd2c, hd2⟩ := hpiece_h (a + Real.pi) (b + Real.pi) (by linarith) hav2
      have hc1 : ContinuousOn h' (Set.Ioo a b) := (hd1c.mono Set.Ioo_subset_Icc_self).congr fun x hx => (hd1 x hx).2
      have hc2 : ContinuousOn (fun x => h' (x + Real.pi)) (Set.Ioo a b) := by
        refine ((hd2c.mono Set.Ioo_subset_Icc_self).comp (continuous_add_const Real.pi).continuousOn ?_).congr ?_
        · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        · intro x hx; exact (hd2 (x + Real.pi) ⟨by linarith [hx.1], by linarith [hx.2]⟩).2
      exact (((hc1.add hc2).div_const 2).mul hcξ').sub (hcont_hp.continuousOn.mul hξ_cont.continuousOn)
  have hBhp_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), (hp' θ * ξ' θ - hp θ * ξ θ) = 0 :=
    integral_zero_of_antiperiodic (fun x => by rw [heven_hp, heven_hp', hodd_ξ, hodd_ξ']; ring) hint_B_hp
  have hBhm_eq_Bh : Bhm = ∫ θ in (0 : ℝ)..(2 * Real.pi), (h' θ * ξ' θ - h θ * ξ θ) := by
    have hfun : (fun θ => h' θ * ξ' θ - h θ * ξ θ) =
        fun θ => (hp' θ * ξ' θ - hp θ * ξ θ) + (hm' θ * ξ' θ - hm_ θ * ξ θ) := by
      ext θ; dsimp only [hp, hm_, hp', hm']; ring
    rw [hfun, intervalIntegral.integral_add hint_B_hp hint_B_hm, hBhp_zero, zero_add]
  have hBh_per : Function.Periodic (fun θ => h' θ * ξ' θ - h θ * ξ θ) (2 * Real.pi) := fun θ => by
    simp only [hper_h, hper_h', hξ_per, hξ'_per]
  have hBh_shift : ∫ θ in (0 : ℝ)..(2 * Real.pi), (h' θ * ξ' θ - h θ * ξ θ) =
      ∫ θ in α 0..α m, (h' θ * ξ' θ - h θ * ξ θ) := by
    rw [hα_wrap]; simpa [zero_add] using (hBh_per.intervalIntegral_add_eq (α 0) 0).symm
  have hSξ_bdd : ∃ Kξ : ℕ, ∀ s ∈ Sξ, |s| ≤ Kξ * Real.pi := by
    by_cases hne : Sξ.Nonempty
    · obtain ⟨s0, _, hs0⟩ := Sξ.exists_max_image (fun s => |s|) hne
      obtain ⟨Kξ, hKξ⟩ := exists_nat_gt (|s0| / Real.pi)
      exact ⟨Kξ, fun s hs => by have := (div_lt_iff₀ Real.pi_pos).mp hKξ; linarith [hs0 s hs]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨0, by simp⟩
  obtain ⟨Kξ, hKξ⟩ := hSξ_bdd
  obtain ⟨Ka, hKa⟩ := exists_nat_gt (|α 0| / Real.pi)
  have hα0_bdd : |α 0| ≤ Ka * Real.pi := by have := (div_lt_iff₀ Real.pi_pos).mp hKa; linarith
  let ksξ : Finset ℤ := Finset.Icc (-(Kξ : ℤ) - (Ka : ℤ) - 4) ((Kξ : ℤ) + (Ka : ℤ) + 4)
  let Sξ_loc : Finset ℝ := (Sξ ×ˢ ksξ).image (fun p => p.1 + (p.2 : ℝ) * Real.pi)
  have hα_mono : ∀ u v, u ≤ v → α u ≤ α v := by
    intro u v huv; induction v with
    | zero => have hu0 : u = 0 := by omega
              rw [hu0]
    | succ k ih =>
      by_cases huk : u ≤ k
      · exact (ih huk).trans (by linarith [(hα_step k).1])
      · have huk1 : u = k + 1 := by omega
        rw [huk1]
  have hpiece_ibp : ∀ i < m,
      IntervalIntegrable (fun θ => h' θ * ξ' θ - h θ * ξ θ) volume (α i) (α (i + 1)) ∧
      ∫ θ in α i..α (i + 1), (h' θ * ξ' θ - h θ * ξ θ) =
        ⟪c (i + 1), tVec (α (i + 1))⟫_ℝ * ξ (α (i + 1)) - ⟪c (i + 1), tVec (α i)⟫_ℝ * ξ (α i) := by
    intro i hi
    have hlt : α i < α (i + 1) := by linarith [(hα_step i).1]
    have hlo_i : α 0 ≤ α i := hα_mono 0 i (Nat.zero_le _)
    have hhi_i : α (i + 1) ≤ α 0 + 2 * Real.pi := hα_wrap ▸ hα_mono (i + 1) m (by omega)
    have hpiece_loc : ∀ u w, α i ≤ u → u < w → w ≤ α (i + 1) → (∀ x ∈ Set.Ioo u w, x ∉ Sξ_loc) →
        ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc u w) ∧
          ∀ x ∈ Set.Ioo u w, HasDerivAt ξ (d x) x ∧ ξ' x = d x := by
      intro u w hu huw hw hav
      refine hpiece_ξ u w huw fun x hx k hkS => ?_
      have hsb := hKξ _ hkS
      have hx_lo : -(Ka : ℝ) * Real.pi ≤ x := by linarith [hx.1, hu, hlo_i, (abs_le.mp hα0_bdd).1]
      have hx_hi : x ≤ ((Ka : ℝ) + 2) * Real.pi := by linarith [hx.2, hw, hhi_i, (abs_le.mp hα0_bdd).2]
      have hk_lo : (-(Kξ : ℤ) - (Ka : ℤ) - 4 : ℤ) ≤ k := by
        by_contra hlt'; push Not at hlt'
        have hk' : (k : ℝ) ≤ -(Kξ : ℝ) - (Ka : ℝ) - 5 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
        nlinarith [Real.pi_pos, (abs_le.mp hsb).2]
      have hk_hi : k ≤ ((Kξ : ℤ) + (Ka : ℤ) + 4 : ℤ) := by
        by_contra hgt'; push Not at hgt'
        have hk' : (Kξ : ℝ) + (Ka : ℝ) + 5 ≤ (k : ℝ) := by exact_mod_cast (by omega : ((Kξ : ℤ) + (Ka : ℤ) + 5 : ℤ) ≤ k)
        nlinarith [Real.pi_pos, (abs_le.mp hsb).1]
      exact hav x hx (Finset.mem_image.mpr ⟨(x - k * Real.pi, k),
        Finset.mem_product.mpr ⟨hkS, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩⟩, by ring⟩)
    have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (α i) (α (i + 1)) →
        (h' θ * ξ' θ - h θ * ξ θ) = (⟪c (i + 1), tVec θ⟫_ℝ * ξ' θ - ⟪c (i + 1), uVec θ⟫_ℝ * ξ θ) := by
      have hne : ∀ᵐ θ ∂volume, θ ≠ α (i + 1) := by rw [ae_iff]; simp
      filter_upwards [hne] with θ hne hmem
      rw [Set.uIoc_of_le hlt.le] at hmem
      have hico : θ ∈ Set.Ico (α i) (α (i + 1)) := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hne⟩
      simp only [h, h', suppFun_eq_on_arc c m hm hper α hα_step hα_edge hleft i hico.1 hico.2.le,
        suppDeriv_eq_on_Ico c m α hα_step hα_wrap hi hico]
    have hibp := ibp_suppFun_arc (c (i + 1)) hlt hLξ hlip_ξ Sξ_loc hpiece_loc
    exact ⟨hibp.1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun x hx hm' => (hx hm').symm)),
      (intervalIntegral.integral_congr_ae hae).trans hibp.2⟩
  have hB_sum : Bhm = -∑ i ∈ Finset.range m, ξ (α i) := by
    rw [hBhm_eq_Bh, hBh_shift, ← sum_intervalIntegral_range (m := m) α _ (fun i hi => (hpiece_ibp i hi).1)]
    rw [Finset.sum_congr rfl fun i hi => (hpiece_ibp i (Finset.mem_range.mp hi)).2, Finset.sum_sub_distrib]
    have hshift : ∑ i ∈ Finset.range m, ⟪c (i + 1), tVec (α (i + 1))⟫_ℝ * ξ (α (i + 1)) =
        ∑ i ∈ Finset.range m, ⟪c i, tVec (α i)⟫_ℝ * ξ (α i) := by
      have htel := Finset.sum_range_sub (fun i => ⟪c i, tVec (α i)⟫_ℝ * ξ (α i)) m
      have hcm : c m = c 0 := by simpa using hper 0
      rw [Finset.sum_sub_distrib, hcm, hα_wrap, tVec_add_two_pi, hξ_per, sub_self] at htel
      linarith
    rw [hshift, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ⟪c (i + 1), tVec (α i)⟫_ℝ - ⟪c i, tVec (α i)⟫_ℝ = 1 := by
      rw [← inner_sub_left, hα_edge i, real_inner_self_eq_norm_sq, norm_tVec]; norm_num
    linear_combination -ξ (α i) * h1
  have hsq_eq : (∑ i ∈ Finset.range m, ξ (α i)) ^ 2 = Bhm ^ 2 := by rw [hB_sum]; ring
  rw [hsq_eq]
  exact hcs.trans (mul_le_mul_of_nonneg_right hQ_hm_le hQ_ξ_nn)

-- ## Section 4: Tent test function and two-case Corner Area Deficit lower bound

noncomputable def tent0 (a δ x : ℝ) : ℝ := max 0 (1 - |2 * (x - a) / δ - 1|)

noncomputable def tent0' (a δ x : ℝ) : ℝ :=
  if a < x ∧ x < a + δ / 2 then 2 / δ
  else if a + δ / 2 < x ∧ x < a + δ then -(2 / δ)
  else 0

lemma tent0_nonneg (a δ x : ℝ) : 0 ≤ tent0 a δ x := le_max_left _ _

lemma tent0_le_one (a δ x : ℝ) : tent0 a δ x ≤ 1 := by
  unfold tent0; exact max_le (by norm_num) (by linarith [abs_nonneg (2 * (x - a) / δ - 1)])

lemma tent0_eq_zero_of_le (a δ x : ℝ) (hδ : 0 < δ) (hx : x ≤ a) : tent0 a δ x = 0 := by
  unfold tent0
  have h1 : 2 * (x - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [abs_of_nonpos (by linarith)]
  exact max_eq_left (by linarith)

lemma tent0_eq_zero_of_ge (a δ x : ℝ) (hδ : 0 < δ) (hx : a + δ ≤ x) : tent0 a δ x = 0 := by
  unfold tent0
  have h1 : 2 ≤ 2 * (x - a) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [abs_of_nonneg (by linarith)]
  exact max_eq_left (by linarith)

lemma tent0_ge_half (a δ x : ℝ) (hδ : 0 < δ) (h1 : a + δ / 4 ≤ x) (h2 : x ≤ a + 3 * δ / 4) :
    (1 / 2 : ℝ) ≤ tent0 a δ x := by
  unfold tent0
  have hlo : (1 / 2 : ℝ) ≤ 2 * (x - a) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hhi : 2 * (x - a) / δ ≤ 3 / 2 := by rw [div_le_iff₀ hδ]; linarith
  have habs : |2 * (x - a) / δ - 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact le_trans (by linarith) (le_max_right _ _)

lemma tent0_lipschitz (a δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    |tent0 a δ x - tent0 a δ y| ≤ (2 / δ) * |x - y| := by
  unfold tent0
  let u := 1 - |2 * (x - a) / δ - 1|
  let v := 1 - |2 * (y - a) / δ - 1|
  have h1 : |max (0 : ℝ) u - max 0 v| ≤ |u - v| := by
    rcases le_total 0 u with hx | hx <;> rcases le_total 0 v with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  have h2 : |u - v| = |(|2 * (x - a) / δ - 1| - |2 * (y - a) / δ - 1|)| := by
    dsimp only [u, v]
    rw [show (1 - |2 * (x - a) / δ - 1|) - (1 - |2 * (y - a) / δ - 1|) =
      -(|2 * (x - a) / δ - 1| - |2 * (y - a) / δ - 1|) by ring, abs_neg]
  have h3 := abs_abs_sub_abs_le_abs_sub (2 * (x - a) / δ - 1) (2 * (y - a) / δ - 1)
  have h4 : (2 * (x - a) / δ - 1) - (2 * (y - a) / δ - 1) = (2 / δ) * (x - y) := by
    field_simp [hδ.ne']; ring
  rw [h4, abs_mul, abs_of_pos (by positivity : 0 < 2 / δ)] at h3
  change |max (0 : ℝ) u - max 0 v| ≤ (2 / δ) * |x - y|
  linarith

noncomputable def tentPer (a δ x : ℝ) : ℝ :=
  tent0 a δ (x - (⌊(x - a) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi))

noncomputable def tentPer' (a δ x : ℝ) : ℝ :=
  tent0' a δ (x - (⌊(x - a) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi))

lemma tentPer_add_two_pi (a δ x : ℝ) : tentPer a δ (x + 2 * Real.pi) = tentPer a δ x := by
  unfold tentPer
  have hdiv : (x + 2 * Real.pi - a) / (2 * Real.pi) = (x - a) / (2 * Real.pi) + 1 := by
    field_simp [Real.pi_pos.ne']; ring
  rw [hdiv, Int.floor_add_one]
  congr 1; push_cast; ring

lemma tentPer'_add_two_pi (a δ x : ℝ) : tentPer' a δ (x + 2 * Real.pi) = tentPer' a δ x := by
  unfold tentPer'
  have hdiv : (x + 2 * Real.pi - a) / (2 * Real.pi) = (x - a) / (2 * Real.pi) + 1 := by
    field_simp [Real.pi_pos.ne']; ring
  rw [hdiv, Int.floor_add_one]
  congr 1; push_cast; ring

lemma tentPer_eq_on_Ico (a δ x : ℝ) (h1 : a ≤ x) (h2 : x < a + 2 * Real.pi) :
    tentPer a δ x = tent0 a δ x := by
  unfold tentPer
  have hfl : ⌊(x - a) / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff, Set.mem_Ico]
    exact ⟨div_nonneg (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  rw [hfl]; simp

lemma tentPer'_eq_on_Ico (a δ x : ℝ) (h1 : a ≤ x) (h2 : x < a + 2 * Real.pi) :
    tentPer' a δ x = tent0' a δ x := by
  unfold tentPer'
  have hfl : ⌊(x - a) / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff, Set.mem_Ico]
    exact ⟨div_nonneg (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  rw [hfl]; simp


lemma tentPer_lipschitz (a δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) (x y : ℝ) :
    |tentPer a δ x - tentPer a δ y| ≤ (2 / δ) * |x - y| := by
  have hper : ∀ z : ℝ, ∀ k : ℤ, tentPer a δ (z + (k : ℝ) * (2 * Real.pi)) = tentPer a δ z := by
    intro z k
    have h := (show Function.Periodic (tentPer a δ) (2 * Real.pi) from tentPer_add_two_pi a δ).int_mul k z
    simpa [zsmul_eq_mul] using h
  have h01 : ∀ z, 0 ≤ tentPer a δ z ∧ tentPer a δ z ≤ 1 := fun z =>
    ⟨tent0_nonneg _ _ _, tent0_le_one _ _ _⟩
  by_cases hfar : (1 : ℝ) ≤ |x - y|
  · have h1 : |tentPer a δ x - tentPer a δ y| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(h01 x).1, (h01 y).2], by linarith [(h01 x).2, (h01 y).1]⟩
    have h2 : (1 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    nlinarith [h1, h2, hfar]
  · push Not at hfar
    let q : ℤ := ⌊(x - a) / (2 * Real.pi)⌋
    let x0 : ℝ := x - (q : ℝ) * (2 * Real.pi)
    let y0 : ℝ := y - (q : ℝ) * (2 * Real.pi)
    have hx_eq : tentPer a δ x = tent0 a δ x0 := rfl
    have hx0_lo : a ≤ x0 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp (Int.floor_le ((x - a) / (2 * Real.pi)))
      dsimp only [x0, q]; linarith
    have hx0_hi : x0 < a + 2 * Real.pi := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp (Int.lt_floor_add_one ((x - a) / (2 * Real.pi)))
      dsimp only [x0, q]; linarith
    have hxy0 : y0 - x0 = y - x := by dsimp only [x0, y0]; ring
    have hhy : tentPer a δ y = tentPer a δ y0 := by
      have := hper y0 q
      rw [show y0 + (q : ℝ) * (2 * Real.pi) = y by dsimp only [y0]; ring] at this
      exact this
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hxy_abs : |y0 - x0| < 1 := by rw [hxy0, abs_sub_comm]; exact hfar
    have hxy_lo : x0 - 1 < y0 := by linarith [(abs_lt.mp hxy_abs).1]
    have hxy_hi : y0 < x0 + 1 := by linarith [(abs_lt.mp hxy_abs).2]
    rw [hx_eq, hhy]
    by_cases h1 : y0 < a
    · have hy_shift : tentPer a δ y0 = tent0 a δ (y0 + 2 * Real.pi) := by
        rw [← tentPer_add_two_pi a δ y0]
        exact tentPer_eq_on_Ico a δ (y0 + 2 * Real.pi) (by linarith) (by linarith)
      have hy0_zero : tent0 a δ (y0 + 2 * Real.pi) = 0 :=
        tent0_eq_zero_of_ge a δ (y0 + 2 * Real.pi) hδ0 (by linarith)
      have hy0_zero' : tent0 a δ y0 = 0 := tent0_eq_zero_of_le a δ y0 hδ0 h1.le
      rw [hy_shift, hy0_zero, ← hy0_zero']
      have hlip := tent0_lipschitz a δ hδ0 x0 y0
      rwa [show x0 - y0 = x - y by dsimp only [x0, y0]; ring] at hlip
    · push Not at h1
      by_cases h2 : y0 < a + 2 * Real.pi
      · rw [tentPer_eq_on_Ico a δ y0 h1 h2]
        have hlip := tent0_lipschitz a δ hδ0 x0 y0
        rwa [show x0 - y0 = x - y by dsimp only [x0, y0]; ring] at hlip
      · push Not at h2
        have hy_shift : tentPer a δ y0 = tent0 a δ (y0 - 2 * Real.pi) := by
          have := tentPer_add_two_pi a δ (y0 - 2 * Real.pi)
          rw [sub_add_cancel] at this; rw [this]
          exact tentPer_eq_on_Ico a δ (y0 - 2 * Real.pi) (by linarith) (by linarith)
        have hx0_zero : tent0 a δ x0 = 0 :=
          tent0_eq_zero_of_ge a δ x0 hδ0 (by linarith)
        have hx0_zero' : tent0 a δ (x0 - 2 * Real.pi) = 0 :=
          tent0_eq_zero_of_le a δ (x0 - 2 * Real.pi) hδ0 (by linarith)
        rw [hy_shift, hx0_zero, ← hx0_zero']
        have hlip := tent0_lipschitz a δ hδ0 (x0 - 2 * Real.pi) (y0 - 2 * Real.pi)
        rwa [show (x0 - 2 * Real.pi) - (y0 - 2 * Real.pi) = x - y by dsimp only [x0, y0]; ring] at hlip

lemma tentPer'_bdd (a δ : ℝ) (hδ0 : 0 < δ) (x : ℝ) : |tentPer' a δ x| ≤ 2 / δ := by
  unfold tentPer' tent0'
  split_ifs
  · rw [abs_of_pos (by positivity)]
  · rw [abs_neg, abs_of_pos (by positivity)]
  · rw [abs_zero]; positivity

lemma tentPer_piecewise_deriv (a δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) {u w : ℝ} (huw : u < w)
    (hav : ∀ x ∈ Set.Ioo u w, ∀ k : ℤ,
      x - k * (2 * Real.pi) ≠ a ∧
      x - k * (2 * Real.pi) ≠ a + δ / 2 ∧
      x - k * (2 * Real.pi) ≠ a + δ) :
    ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc u w) ∧
      ∀ x ∈ Set.Ioo u w, HasDerivAt (tentPer a δ) (d x) x ∧ tentPer' a δ x = d x := by
  let mid : ℝ := (u + w) / 2
  have hmid : mid ∈ Set.Ioo u w := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
  let q : ℤ := ⌊(mid - a) / (2 * Real.pi)⌋
  let mid0 : ℝ := mid - (q : ℝ) * (2 * Real.pi)
  have hmid0_lo : a ≤ mid0 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp (Int.floor_le ((mid - a) / (2 * Real.pi)))
    dsimp only [mid0, q]; linarith
  have hmid0_hi : mid0 < a + 2 * Real.pi := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp (Int.lt_floor_add_one ((mid - a) / (2 * Real.pi)))
    dsimp only [mid0, q]; linarith
  have hne_mid := hav mid hmid q
  have hper_t : ∀ y : ℝ, tentPer a δ (y + (q : ℝ) * (2 * Real.pi)) = tentPer a δ y := fun y => by
    have h := (show Function.Periodic (tentPer a δ) (2 * Real.pi) from tentPer_add_two_pi a δ).int_mul q y
    simpa [zsmul_eq_mul] using h
  have hper_t' : ∀ y : ℝ, tentPer' a δ (y + (q : ℝ) * (2 * Real.pi)) = tentPer' a δ y := fun y => by
    have h := (show Function.Periodic (tentPer' a δ) (2 * Real.pi) from tentPer'_add_two_pi a δ).int_mul q y
    simpa [zsmul_eq_mul] using h
  have hall_strip : ∀ x ∈ Set.Ioo u w,
      a < x - (q : ℝ) * (2 * Real.pi) ∧ x - (q : ℝ) * (2 * Real.pi) < a + 2 * Real.pi := by
    intro x hx
    have hmid_gt : a < mid0 := lt_of_le_of_ne hmid0_lo hne_mid.1.symm
    constructor
    · by_contra hle; push Not at hle
      have hbd : a + (q : ℝ) * (2 * Real.pi) ∈ Set.Ioo u w :=
        ⟨lt_of_lt_of_le hx.1 (by linarith), lt_of_lt_of_le (by linarith) hmid.2.le⟩
      exact (hav _ hbd q).1 (by ring)
    · by_contra hge; push Not at hge
      have hbd : a + 2 * Real.pi + (q : ℝ) * (2 * Real.pi) ∈ Set.Ioo u w :=
        ⟨lt_of_le_of_lt hmid.1.le (by linarith), lt_of_le_of_lt (by linarith) hx.2⟩
      exact (hav _ hbd (q + 1)).1 (by push_cast; ring)
  by_cases h1 : mid0 < a + δ / 2
  · have hall : ∀ x ∈ Set.Ioo u w,
        a < x - (q : ℝ) * (2 * Real.pi) ∧ x - (q : ℝ) * (2 * Real.pi) < a + δ / 2 := by
      intro x hx
      refine ⟨(hall_strip x hx).1, ?_⟩
      by_contra hge; push Not at hge
      have hbd : a + δ / 2 + (q : ℝ) * (2 * Real.pi) ∈ Set.Ioo u w :=
        ⟨lt_of_le_of_lt hmid.1.le (by linarith), lt_of_le_of_lt (by linarith) hx.2⟩
      exact (hav _ hbd q).2.1 (by ring)
    refine ⟨fun _ => 2 / δ, continuousOn_const, fun x hx => ?_⟩
    have hloc : tentPer a δ =ᶠ[𝓝 x] fun y => (2 / δ) * (y - (q : ℝ) * (2 * Real.pi) - a) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      obtain ⟨hy1, hy2⟩ := hall y hy
      have hpe := hper_t (y - (q : ℝ) * (2 * Real.pi)); rw [sub_add_cancel] at hpe
      rw [hpe, tentPer_eq_on_Ico a δ _ hy1.le (by linarith [Real.pi_gt_three])]
      unfold tent0
      have ha1 : 2 * (y - (q : ℝ) * (2 * Real.pi) - a) / δ - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hδ0]; linarith
      have ha2 : 0 ≤ 2 * (y - (q : ℝ) * (2 * Real.pi) - a) / δ := div_nonneg (by linarith) hδ0.le
      rw [abs_of_nonpos ha1, max_eq_right (by linarith)]; field_simp [hδ0.ne']; ring
    have hder : HasDerivAt (fun y => (2 / δ) * (y - (q : ℝ) * (2 * Real.pi) - a)) (2 / δ) x := by
      have hd := (((hasDerivAt_id x).sub_const ((q : ℝ) * (2 * Real.pi))).sub_const a).const_mul (2 / δ)
      simpa using hd
    refine ⟨hder.congr_of_eventuallyEq hloc, ?_⟩
    obtain ⟨hx1, hx2⟩ := hall x hx
    have hpe' := hper_t' (x - (q : ℝ) * (2 * Real.pi)); rw [sub_add_cancel] at hpe'
    rw [hpe', tentPer'_eq_on_Ico a δ _ hx1.le (by linarith [Real.pi_gt_three])]
    unfold tent0'; rw [if_pos ⟨hx1, hx2⟩]
  · push Not at h1
    have h1' : a + δ / 2 < mid0 := lt_of_le_of_ne h1 hne_mid.2.1.symm
    by_cases h2 : mid0 < a + δ
    · have hall : ∀ x ∈ Set.Ioo u w,
          a + δ / 2 < x - (q : ℝ) * (2 * Real.pi) ∧ x - (q : ℝ) * (2 * Real.pi) < a + δ := by
        intro x hx
        constructor
        · by_contra hle; push Not at hle
          have hbd : a + δ / 2 + (q : ℝ) * (2 * Real.pi) ∈ Set.Ioo u w :=
            ⟨lt_of_lt_of_le hx.1 (by linarith), lt_of_lt_of_le (by linarith) hmid.2.le⟩
          exact (hav _ hbd q).2.1 (by ring)
        · by_contra hge; push Not at hge
          have hbd : a + δ + (q : ℝ) * (2 * Real.pi) ∈ Set.Ioo u w :=
            ⟨lt_of_le_of_lt hmid.1.le (by linarith), lt_of_le_of_lt (by linarith) hx.2⟩
          exact (hav _ hbd q).2.2 (by ring)
      refine ⟨fun _ => -(2 / δ), continuousOn_const, fun x hx => ?_⟩
      have hloc : tentPer a δ =ᶠ[𝓝 x] fun y => 2 - (2 / δ) * (y - (q : ℝ) * (2 * Real.pi) - a) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        obtain ⟨hy1, hy2⟩ := hall y hy
        have hpe := hper_t (y - (q : ℝ) * (2 * Real.pi)); rw [sub_add_cancel] at hpe
        rw [hpe, tentPer_eq_on_Ico a δ _ (by linarith) (by linarith [Real.pi_gt_three])]
        unfold tent0
        have ha1 : 0 ≤ 2 * (y - (q : ℝ) * (2 * Real.pi) - a) / δ - 1 := by
          rw [sub_nonneg, one_le_div hδ0]; linarith
        have ha2 : 2 * (y - (q : ℝ) * (2 * Real.pi) - a) / δ ≤ 2 := by
          rw [div_le_iff₀ hδ0]; linarith
        rw [abs_of_nonneg ha1, max_eq_right (by linarith)]; field_simp [hδ0.ne']; ring
      have hder : HasDerivAt (fun y => 2 - (2 / δ) * (y - (q : ℝ) * (2 * Real.pi) - a)) (-(2 / δ)) x := by
        have hd := (hasDerivAt_const x (2 : ℝ)).sub
          ((((hasDerivAt_id x).sub_const ((q : ℝ) * (2 * Real.pi))).sub_const a).const_mul (2 / δ))
        have heq : (0 : ℝ) - (2 / δ) * 1 = -(2 / δ) := by ring
        rw [← heq]; exact hd
      refine ⟨hder.congr_of_eventuallyEq hloc, ?_⟩
      obtain ⟨hx1, hx2⟩ := hall x hx
      have hpe' := hper_t' (x - (q : ℝ) * (2 * Real.pi)); rw [sub_add_cancel] at hpe'
      rw [hpe', tentPer'_eq_on_Ico a δ _ (by linarith) (by linarith [Real.pi_gt_three])]
      unfold tent0'
      rw [if_neg (by intro h; linarith [h.2]), if_pos ⟨hx1, hx2⟩]
    · push Not at h2
      have h2' : a + δ < mid0 := lt_of_le_of_ne h2 hne_mid.2.2.symm
      have hall : ∀ x ∈ Set.Ioo u w,
          a + δ < x - (q : ℝ) * (2 * Real.pi) ∧ x - (q : ℝ) * (2 * Real.pi) < a + 2 * Real.pi := by
        intro x hx
        refine ⟨?_, (hall_strip x hx).2⟩
        by_contra hle; push Not at hle
        have hbd : a + δ + (q : ℝ) * (2 * Real.pi) ∈ Set.Ioo u w :=
          ⟨lt_of_lt_of_le hx.1 (by linarith), lt_of_lt_of_le (by linarith) hmid.2.le⟩
        exact (hav _ hbd q).2.2 (by ring)
      refine ⟨fun _ => 0, continuousOn_const, fun x hx => ?_⟩
      have hloc : tentPer a δ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        obtain ⟨hy1, hy2⟩ := hall y hy
        have hpe := hper_t (y - (q : ℝ) * (2 * Real.pi)); rw [sub_add_cancel] at hpe
        rw [hpe, tentPer_eq_on_Ico a δ _ (by linarith) hy2]
        exact tent0_eq_zero_of_ge a δ _ hδ0 hy1.le
      refine ⟨(hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hloc, ?_⟩
      obtain ⟨hx1, hx2⟩ := hall x hx
      have hpe' := hper_t' (x - (q : ℝ) * (2 * Real.pi)); rw [sub_add_cancel] at hpe'
      rw [hpe', tentPer'_eq_on_Ico a δ _ (by linarith) hx2]
      unfold tent0'
      rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2])]

lemma tentPer_nonneg (a δ x : ℝ) : 0 ≤ tentPer a δ x := tent0_nonneg _ _ _

lemma tentPer_le_one (a δ x : ℝ) : tentPer a δ x ≤ 1 := tent0_le_one _ _ _

lemma tent0_shift (a δ s y : ℝ) : tent0 (a + s) δ (y + s) = tent0 a δ y := by
  unfold tent0; ring_nf

lemma tent0'_shift (a δ s y : ℝ) : tent0' (a + s) δ (y + s) = tent0' a δ y := by
  unfold tent0'
  have h1 : (a + s < y + s ∧ y + s < a + s + δ / 2) ↔ (a < y ∧ y < a + δ / 2) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have h2 : (a + s + δ / 2 < y + s ∧ y + s < a + s + δ) ↔ (a + δ / 2 < y ∧ y < a + δ) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases c1 : a < y ∧ y < a + δ / 2
  · rw [if_pos (h1.mpr c1), if_pos c1]
  · rw [if_neg (mt h1.mp c1), if_neg c1]
    by_cases c2 : a + δ / 2 < y ∧ y < a + δ
    · rw [if_pos (h2.mpr c2), if_pos c2]
    · rw [if_neg (mt h2.mp c2), if_neg c2]

lemma tentPer_shift (a δ s x : ℝ) : tentPer (a + s) δ (x + s) = tentPer a δ x := by
  unfold tentPer
  have heq : (x + s - (a + s)) / (2 * Real.pi) = (x - a) / (2 * Real.pi) := by ring
  rw [heq, show x + s - (⌊(x - a) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) =
    (x - (⌊(x - a) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) + s by ring]
  exact tent0_shift a δ s _

lemma tentPer'_shift (a δ s x : ℝ) : tentPer' (a + s) δ (x + s) = tentPer' a δ x := by
  unfold tentPer'
  have heq : (x + s - (a + s)) / (2 * Real.pi) = (x - a) / (2 * Real.pi) := by ring
  rw [heq, show x + s - (⌊(x - a) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) =
    (x - (⌊(x - a) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) + s by ring]
  exact tent0'_shift a δ s _

lemma odd_tent_energy_le (a₀ δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    let ξ : ℝ → ℝ := fun x => tentPer (a₀ + Real.pi) δ x - tentPer a₀ δ x
    let ξ' : ℝ → ℝ := fun x => tentPer' (a₀ + Real.pi) δ x - tentPer' a₀ δ x
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (ξ' θ ^ 2 - ξ θ ^ 2) ≤ 8 / δ := by
  intro ξ ξ'
  have hper_f : Function.Periodic (fun θ => ξ' θ ^ 2 - ξ θ ^ 2) (2 * Real.pi) := fun θ => by
    simp only [ξ, ξ', tentPer_add_two_pi, tentPer'_add_two_pi]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), (ξ' θ ^ 2 - ξ θ ^ 2) =
      ∫ θ in a₀..(a₀ + 2 * Real.pi), (ξ' θ ^ 2 - ξ θ ^ 2) := by
    simpa [zero_add] using (hper_f.intervalIntegral_add_eq a₀ 0).symm
  rw [hshift]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  let S_loc : Finset ℝ := {a₀, a₀ + δ / 2, a₀ + δ, a₀ + Real.pi, a₀ + Real.pi + δ / 2, a₀ + Real.pi + δ}
  let Bnd : ℝ := (4 / δ) ^ 2 + 1
  have hbdd_f : ∀ θ, |ξ' θ ^ 2 - ξ θ ^ 2| ≤ Bnd := by
    intro θ
    have h1 : |ξ' θ| ≤ 4 / δ := by
      dsimp only [ξ']
      have := abs_sub (tentPer' (a₀ + Real.pi) δ θ) (tentPer' a₀ δ θ)
      have hb1 := tentPer'_bdd (a₀ + Real.pi) δ hδ0 θ
      have hb2 := tentPer'_bdd a₀ δ hδ0 θ
      have h4 : 2 / δ + 2 / δ = 4 / δ := by ring
      linarith
    have h2 : |ξ θ| ≤ 1 := by
      dsimp only [ξ]
      exact abs_le.mpr ⟨by linarith [tentPer_nonneg (a₀ + Real.pi) δ θ, tentPer_le_one a₀ δ θ],
        by linarith [tentPer_le_one (a₀ + Real.pi) δ θ, tentPer_nonneg a₀ δ θ]⟩
    have h1s : ξ' θ ^ 2 ≤ (4 / δ) ^ 2 := by nlinarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
    have h2s : ξ θ ^ 2 ≤ 1 := by nlinarith [(abs_le.mp h2).1, (abs_le.mp h2).2]
    dsimp only [Bnd]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ξ' θ), sq_nonneg (ξ θ)]
  have hcont_ξ : Continuous ξ := by
    have hlip : ∀ x y, |ξ x - ξ y| ≤ (4 / δ) * |x - y| := fun x y => by
      dsimp only [ξ]
      have h1 := tentPer_lipschitz (a₀ + Real.pi) δ hδ0 hδ1 x y
      have h2 := tentPer_lipschitz a₀ δ hδ0 hδ1 x y
      have heq : (tentPer (a₀ + Real.pi) δ x - tentPer a₀ δ x) -
          (tentPer (a₀ + Real.pi) δ y - tentPer a₀ δ y) =
          (tentPer (a₀ + Real.pi) δ x - tentPer (a₀ + Real.pi) δ y) -
          (tentPer a₀ δ x - tentPer a₀ δ y) := by ring
      rw [heq]
      have htri := abs_sub (tentPer (a₀ + Real.pi) δ x - tentPer (a₀ + Real.pi) δ y)
        (tentPer a₀ δ x - tentPer a₀ δ y)
      have hsum : (2 / δ) * |x - y| + (2 / δ) * |x - y| = (4 / δ) * |x - y| := by ring
      linarith
    rw [Metric.continuous_iff]; intro x ε hε
    have hpos : 0 < 4 / δ + 1 := by positivity
    refine ⟨ε / (4 / δ + 1), div_pos hε hpos, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 := hlip y x
    have h2 : (4 / δ) * |y - x| ≤ (4 / δ + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : (4 / δ + 1) * |y - x| < (4 / δ + 1) * (ε / (4 / δ + 1)) := mul_lt_mul_of_pos_left hy hpos
    rw [mul_div_cancel₀ ε hpos.ne'] at h3; linarith
  have hint_piece : ∀ u w, a₀ ≤ u → u < w → w ≤ a₀ + 2 * Real.pi →
      IntervalIntegrable (fun θ => ξ' θ ^ 2 - ξ θ ^ 2) volume u w := by
    intro u w hu huw hw
    refine integrable_of_bounded_piecewise (B := Bnd) hbdd_f S_loc huw ?_
    intro s t hs hst ht hav
    have hav1 : ∀ x ∈ Set.Ioo s t, ∀ k : ℤ,
        x - k * (2 * Real.pi) ≠ a₀ ∧ x - k * (2 * Real.pi) ≠ a₀ + δ / 2 ∧ x - k * (2 * Real.pi) ≠ a₀ + δ := by
      intro x hx k
      have hk0 : k ≠ 0 → x - k * (2 * Real.pi) ∉ Set.Icc a₀ (a₀ + δ) := by
        intro hkn hmem
        rcases lt_or_gt_of_ne hkn with hneg | hpos
        · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
          nlinarith [hx.1, hs, hu, hmem.2, Real.pi_gt_three, hδ1]
        · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
          nlinarith [hx.2, ht, hw, hmem.1, Real.pi_gt_three, hδ1]
      by_cases hk : k = 0
      · subst hk; simp only [Int.cast_zero, zero_mul, sub_zero]
        exact ⟨fun he => hav x hx (by rw [he]; simp [S_loc]),
          fun he => hav x hx (by rw [he]; simp [S_loc]),
          fun he => hav x hx (by rw [he]; simp [S_loc])⟩
      · exact ⟨fun he => hk0 hk ⟨by linarith, by linarith⟩,
          fun he => hk0 hk ⟨by linarith, by linarith⟩,
          fun he => hk0 hk ⟨by linarith, by linarith⟩⟩
    have hav2 : ∀ x ∈ Set.Ioo s t, ∀ k : ℤ,
        x - k * (2 * Real.pi) ≠ a₀ + Real.pi ∧
        x - k * (2 * Real.pi) ≠ a₀ + Real.pi + δ / 2 ∧
        x - k * (2 * Real.pi) ≠ a₀ + Real.pi + δ := by
      intro x hx k
      have hk0 : k ≠ 0 → x - k * (2 * Real.pi) ∉ Set.Icc (a₀ + Real.pi) (a₀ + Real.pi + δ) := by
        intro hkn hmem
        rcases lt_or_gt_of_ne hkn with hneg | hpos
        · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
          nlinarith [hx.1, hs, hu, hmem.2, Real.pi_gt_three, hδ1]
        · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
          nlinarith [hx.2, ht, hw, hmem.1, Real.pi_gt_three, hδ1]
      by_cases hk : k = 0
      · subst hk; simp only [Int.cast_zero, zero_mul, sub_zero]
        exact ⟨fun he => hav x hx (by rw [he]; simp [S_loc]),
          fun he => hav x hx (by rw [he]; simp [S_loc]),
          fun he => hav x hx (by rw [he]; simp [S_loc])⟩
      · exact ⟨fun he => hk0 hk ⟨by linarith, by linarith⟩,
          fun he => hk0 hk ⟨by linarith, by linarith⟩,
          fun he => hk0 hk ⟨by linarith, by linarith⟩⟩
    obtain ⟨d1, hd1c, hd1⟩ := tentPer_piecewise_deriv a₀ δ hδ0 hδ1 hst hav1
    obtain ⟨d2, hd2c, hd2⟩ := tentPer_piecewise_deriv (a₀ + Real.pi) δ hδ0 hδ1 hst hav2
    have hc1 : ContinuousOn (tentPer' a₀ δ) (Set.Ioo s t) :=
      (hd1c.mono Set.Ioo_subset_Icc_self).congr fun x hx => (hd1 x hx).2
    have hc2 : ContinuousOn (tentPer' (a₀ + Real.pi) δ) (Set.Ioo s t) :=
      (hd2c.mono Set.Ioo_subset_Icc_self).congr fun x hx => (hd2 x hx).2
    exact ((hc2.sub hc1).pow 2).sub (hcont_ξ.continuousOn.pow 2)
  have hI0 := hint_piece a₀ (a₀ + δ) le_rfl (by linarith) (by linarith)
  have hI1 := hint_piece (a₀ + δ) (a₀ + Real.pi) (by linarith) (by linarith) (by linarith)
  have hI2 := hint_piece (a₀ + Real.pi) (a₀ + Real.pi + δ) (by linarith) (by linarith) (by linarith)
  have hI3 := hint_piece (a₀ + Real.pi + δ) (a₀ + 2 * Real.pi) (by linarith) (by linarith) le_rfl
  have hsplit : ∫ θ in a₀..(a₀ + 2 * Real.pi), (ξ' θ ^ 2 - ξ θ ^ 2) =
      (∫ θ in a₀..(a₀ + δ), (ξ' θ ^ 2 - ξ θ ^ 2)) +
      (∫ θ in (a₀ + δ)..(a₀ + Real.pi), (ξ' θ ^ 2 - ξ θ ^ 2)) +
      (∫ θ in (a₀ + Real.pi)..(a₀ + Real.pi + δ), (ξ' θ ^ 2 - ξ θ ^ 2)) +
      (∫ θ in (a₀ + Real.pi + δ)..(a₀ + 2 * Real.pi), (ξ' θ ^ 2 - ξ θ ^ 2)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hI0 hI1,
      intervalIntegral.integral_add_adjacent_intervals (hI0.trans hI1) hI2,
      intervalIntegral.integral_add_adjacent_intervals ((hI0.trans hI1).trans hI2) hI3]
  have hzero_a : ∀ θ, a₀ + δ ≤ θ → θ < a₀ + 2 * Real.pi → tentPer' a₀ δ θ = 0 := by
    intro θ h1 h2
    rw [tentPer'_eq_on_Ico a₀ δ θ (by linarith) h2]
    unfold tent0'; rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2])]
  have hzero_b : ∀ θ, a₀ ≤ θ → θ ≤ a₀ + Real.pi → tentPer' (a₀ + Real.pi) δ θ = 0 := by
    intro θ h1 h2
    have heq : tentPer' (a₀ + Real.pi) δ θ = tentPer' (a₀ + Real.pi) δ (θ + 2 * Real.pi) :=
      (tentPer'_add_two_pi _ _ _).symm
    by_cases hlt : θ < a₀ + Real.pi
    · rw [heq, tentPer'_eq_on_Ico (a₀ + Real.pi) δ (θ + 2 * Real.pi) (by linarith) (by linarith)]
      unfold tent0'; rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2])]
    · have hθ : θ = a₀ + Real.pi := by linarith
      rw [hθ, tentPer'_eq_on_Ico (a₀ + Real.pi) δ (a₀ + Real.pi) le_rfl (by linarith)]
      unfold tent0'; rw [if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.1])]
  have hzero_b2 : ∀ θ, a₀ + Real.pi + δ ≤ θ → θ < a₀ + 2 * Real.pi →
      tentPer' (a₀ + Real.pi) δ θ = 0 := by
    intro θ h1 h2
    rw [tentPer'_eq_on_Ico (a₀ + Real.pi) δ θ (by linarith) (by linarith)]
    unfold tent0'; rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2])]
  have hB0 : ∫ θ in a₀..(a₀ + δ), (ξ' θ ^ 2 - ξ θ ^ 2) ≤ 4 / δ := by
    have hm := intervalIntegral.integral_mono_on (by linarith : a₀ ≤ a₀ + δ) hI0
      (intervalIntegrable_const (c := ((2 / δ) ^ 2 : ℝ)))
      (fun θ hθ => by
        have hb0 := hzero_b θ hθ.1 (by linarith [hθ.2])
        have ha := tentPer'_bdd a₀ δ hδ0 θ
        have hsq : tentPer' a₀ δ θ ^ 2 ≤ (2 / δ) ^ 2 := by
          nlinarith [(abs_le.mp ha).1, (abs_le.mp ha).2]
        dsimp only [ξ']; rw [hb0, zero_sub, neg_sq]; nlinarith [sq_nonneg (ξ θ)])
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hm
    have hmul : δ * (2 / δ) ^ 2 = 4 / δ := by field_simp [hδ0.ne']; ring
    linarith
  have hB1 : ∫ θ in (a₀ + δ)..(a₀ + Real.pi), (ξ' θ ^ 2 - ξ θ ^ 2) ≤ 0 := by
    have hm := intervalIntegral.integral_mono_on (by linarith : a₀ + δ ≤ a₀ + Real.pi) hI1
      (intervalIntegrable_const (c := (0 : ℝ)))
      (fun θ hθ => by
        have ha0 := hzero_a θ hθ.1 (by linarith [hθ.2])
        have hb0 := hzero_b θ (by linarith [hθ.1]) hθ.2
        dsimp only [ξ']; rw [ha0, hb0, sub_self]; nlinarith [sq_nonneg (ξ θ)])
    simpa using hm
  have hB2 : ∫ θ in (a₀ + Real.pi)..(a₀ + Real.pi + δ), (ξ' θ ^ 2 - ξ θ ^ 2) ≤ 4 / δ := by
    have hm := intervalIntegral.integral_mono_on (by linarith : a₀ + Real.pi ≤ a₀ + Real.pi + δ) hI2
      (intervalIntegrable_const (c := ((2 / δ) ^ 2 : ℝ)))
      (fun θ hθ => by
        have ha0 := hzero_a θ (by linarith [hθ.1]) (by linarith [hθ.2])
        have hb := tentPer'_bdd (a₀ + Real.pi) δ hδ0 θ
        have hsq : tentPer' (a₀ + Real.pi) δ θ ^ 2 ≤ (2 / δ) ^ 2 := by
          nlinarith [(abs_le.mp hb).1, (abs_le.mp hb).2]
        dsimp only [ξ']; rw [ha0, sub_zero]; nlinarith [sq_nonneg (ξ θ)])
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hm
    have hmul : δ * (2 / δ) ^ 2 = 4 / δ := by field_simp [hδ0.ne']; ring
    linarith
  have hB3 : ∫ θ in (a₀ + Real.pi + δ)..(a₀ + 2 * Real.pi), (ξ' θ ^ 2 - ξ θ ^ 2) ≤ 0 := by
    have hcongr : ∫ θ in (a₀ + Real.pi + δ)..(a₀ + 2 * Real.pi), (ξ' θ ^ 2 - ξ θ ^ 2) ≤
        ∫ θ in (a₀ + Real.pi + δ)..(a₀ + 2 * Real.pi), (0 : ℝ) := by
      refine intervalIntegral.integral_mono_ae_restrict (by linarith) hI3
        (intervalIntegrable_const (c := (0 : ℝ))) ?_
      change ∀ᵐ θ ∂volume.restrict (Set.Icc (a₀ + Real.pi + δ) (a₀ + 2 * Real.pi)),
        ξ' θ ^ 2 - ξ θ ^ 2 ≤ 0
      have hne : ∀ᵐ θ ∂volume, θ ≠ a₀ + 2 * Real.pi := by rw [ae_iff]; simp
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hne] with θ hne hmem
      have hlt : θ < a₀ + 2 * Real.pi := lt_of_le_of_ne hmem.2 hne
      have ha0 := hzero_a θ (by linarith [hmem.1]) hlt
      have hb0 := hzero_b2 θ hmem.1 hlt
      dsimp only [ξ']; rw [ha0, hb0, sub_self]; nlinarith [sq_nonneg (ξ θ)]
    simpa using hcongr
  have hsum8 : 4 / δ + 4 / δ = 8 / δ := by ring
  linarith

lemma odd_double_tent_props (a₀ δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    let ξ : ℝ → ℝ := fun x => tentPer (a₀ + Real.pi) δ x - tentPer a₀ δ x
    let ξ' : ℝ → ℝ := fun x => tentPer' (a₀ + Real.pi) δ x - tentPer' a₀ δ x
    let Sξ : Finset ℝ := {a₀, a₀ + δ / 2, a₀ + δ}
    (∀ x, ξ (x + Real.pi) = -ξ x) ∧
    (∀ x, ξ' (x + Real.pi) = -ξ' x) ∧
    (∀ x y, |ξ x - ξ y| ≤ (4 / δ) * |x - y|) ∧
    (∀ x, |ξ' x| ≤ 4 / δ) ∧
    (∀ u w, u < w → (∀ x ∈ Set.Ioo u w, ∀ k : ℤ, x - k * Real.pi ∉ Sξ) →
      ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc u w) ∧
        ∀ x ∈ Set.Ioo u w, HasDerivAt ξ (d x) x ∧ ξ' x = d x) := by
  intro ξ ξ' Sξ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x; dsimp only [ξ]
    have h1 := tentPer_shift a₀ δ Real.pi x
    have h2 : tentPer a₀ δ (x + Real.pi) = tentPer (a₀ + Real.pi) δ x := by
      rw [← tentPer_add_two_pi (a₀ + Real.pi) δ x,
        show x + 2 * Real.pi = (x + Real.pi) + Real.pi by ring]
      exact (tentPer_shift a₀ δ Real.pi (x + Real.pi)).symm
    rw [h1, h2]; ring
  · intro x; dsimp only [ξ']
    have h1 := tentPer'_shift a₀ δ Real.pi x
    have h2 : tentPer' a₀ δ (x + Real.pi) = tentPer' (a₀ + Real.pi) δ x := by
      rw [← tentPer'_add_two_pi (a₀ + Real.pi) δ x,
        show x + 2 * Real.pi = (x + Real.pi) + Real.pi by ring]
      exact (tentPer'_shift a₀ δ Real.pi (x + Real.pi)).symm
    rw [h1, h2]; ring
  · intro x y; dsimp only [ξ]
    have h1 := tentPer_lipschitz (a₀ + Real.pi) δ hδ0 hδ1 x y
    have h2 := tentPer_lipschitz a₀ δ hδ0 hδ1 x y
    have heq : (tentPer (a₀ + Real.pi) δ x - tentPer a₀ δ x) -
        (tentPer (a₀ + Real.pi) δ y - tentPer a₀ δ y) =
        (tentPer (a₀ + Real.pi) δ x - tentPer (a₀ + Real.pi) δ y) -
        (tentPer a₀ δ x - tentPer a₀ δ y) := by ring
    rw [heq]
    have htri := abs_sub (tentPer (a₀ + Real.pi) δ x - tentPer (a₀ + Real.pi) δ y)
      (tentPer a₀ δ x - tentPer a₀ δ y)
    have hsum : (2 / δ) * |x - y| + (2 / δ) * |x - y| = (4 / δ) * |x - y| := by ring
    linarith
  · intro x; dsimp only [ξ']
    have h1 := tentPer'_bdd (a₀ + Real.pi) δ hδ0 x
    have h2 := tentPer'_bdd a₀ δ hδ0 x
    have htri := abs_sub (tentPer' (a₀ + Real.pi) δ x) (tentPer' a₀ δ x)
    have hsum : 2 / δ + 2 / δ = 4 / δ := by ring
    linarith
  · intro u w huw hav
    have hav1 : ∀ x ∈ Set.Ioo u w, ∀ k : ℤ,
        x - k * (2 * Real.pi) ≠ a₀ ∧ x - k * (2 * Real.pi) ≠ a₀ + δ / 2 ∧ x - k * (2 * Real.pi) ≠ a₀ + δ := by
      intro x hx k
      have h := hav x hx (2 * k)
      rw [show x - ((2 * k : ℤ) : ℝ) * Real.pi = x - (k : ℝ) * (2 * Real.pi) by push_cast; ring] at h
      refine ⟨fun he => h ?_, fun he => h ?_, fun he => h ?_⟩
      · rw [he]; simp only [Sξ, Finset.mem_insert, Finset.mem_singleton, true_or]
      · rw [he]; simp only [Sξ, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · rw [he]; simp only [Sξ, Finset.mem_insert, Finset.mem_singleton, or_true]
    have hav2 : ∀ x ∈ Set.Ioo u w, ∀ k : ℤ,
        x - k * (2 * Real.pi) ≠ a₀ + Real.pi ∧ x - k * (2 * Real.pi) ≠ a₀ + Real.pi + δ / 2 ∧
        x - k * (2 * Real.pi) ≠ a₀ + Real.pi + δ := by
      intro x hx k
      have h := hav x hx (2 * k + 1)
      have heq : x - ((2 * k + 1 : ℤ) : ℝ) * Real.pi = x - (k : ℝ) * (2 * Real.pi) - Real.pi := by
        push_cast; ring
      rw [heq] at h
      refine ⟨fun he => h ?_, fun he => h ?_, fun he => h ?_⟩
      · rw [he, add_sub_cancel_right]; simp only [Sξ, Finset.mem_insert, Finset.mem_singleton, true_or]
      · rw [he, show a₀ + Real.pi + δ / 2 - Real.pi = a₀ + δ / 2 by ring]
        simp only [Sξ, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · rw [he, show a₀ + Real.pi + δ - Real.pi = a₀ + δ by ring]
        simp only [Sξ, Finset.mem_insert, Finset.mem_singleton, or_true]
    obtain ⟨d1, hd1c, hd1⟩ := tentPer_piecewise_deriv a₀ δ hδ0 hδ1 huw hav1
    obtain ⟨d2, hd2c, hd2⟩ := tentPer_piecewise_deriv (a₀ + Real.pi) δ hδ0 hδ1 huw hav2
    refine ⟨fun x => d2 x - d1 x, hd2c.sub hd1c, fun x hx => ?_⟩
    exact ⟨(hd2 x hx).1.sub (hd1 x hx).1, by dsimp only [ξ']; rw [(hd2 x hx).2, (hd1 x hx).2]⟩

lemma norm_uVec_sub_ge_of_gap {δ θ₁ θ₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hgap : θ₂ - θ₁ = δ / 2) :
    (4 / 10 : ℝ) * δ ≤ ‖uVec θ₂ - uVec θ₁‖ := by
  have hsq : ‖uVec θ₂ - uVec θ₁‖ ^ 2 = 2 - 2 * Real.cos (δ / 2) := by
    rw [← real_inner_self_eq_norm_sq, inner_coord]
    simp only [uVec, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc := Real.cos_sub θ₂ θ₁; rw [hgap] at hc
    nlinarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂, hc]
  have hsin : (2 / 10 : ℝ) * δ ≤ Real.sin (δ / 4) := by
    have h1 := Real.sin_gt_sub_cube (by linarith : (0 : ℝ) < δ / 4)
    have hδ2 : δ ^ 2 ≤ 1 / 10000 := by nlinarith only [hδ0, hδ1]
    have h2 : (δ / 4) ^ 3 / 6 ≤ (1 / 20 : ℝ) * δ := by nlinarith only [hδ0, hδ2]
    linarith
  have hcos : Real.cos (δ / 2) = 1 - 2 * Real.sin (δ / 4) ^ 2 := by
    have h1 := Real.cos_two_mul' (δ / 4)
    rw [show 2 * (δ / 4 : ℝ) = δ / 2 by ring] at h1
    linarith [Real.sin_sq_add_cos_sq (δ / 4)]
  have hge_sq : ((4 / 10 : ℝ) * δ) ^ 2 ≤ ‖uVec θ₂ - uVec θ₁‖ ^ 2 := by
    nlinarith only [hsq, hcos, hsin, hδ0]
  nlinarith [norm_nonneg (uVec θ₂ - uVec θ₁), hδ0]

lemma corner_deficit_of_long_arc (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m)
    (hper : ∀ i, c (i + m) = c i)
    (α : ℕ → ℝ) (hα_step : ∀ i, 0 < α (i + 1) - α i ∧ α (i + 1) - α i < Real.pi)
    (hα_wrap : α m = α 0 + 2 * Real.pi)
    (hα_per : ∀ i, α (i + m) = α i + 2 * Real.pi)
    (hα_edge : ∀ i, c (i + 1) - c i = tVec (α i))
    (hleft : ∀ i j, 0 ≤ (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) -
      (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (D : ℝ) (hDpos : 0 < D) (hdiam : ∀ i < m, ∀ j < m, dist (c i) (c j) ≤ D)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (k₀ i₁ i₂ : ℕ) (hk₀ : k₀ < m)
    (hbig : δ < α (k₀ + 1) - α k₀)
    (hi₁_lo : k₀ + 1 ≤ i₁) (hi₁_lt_i₂ : i₁ < i₂) (hi₂_hi : i₂ < k₀ + m)
    (hθ₁_hi : α k₀ + Real.pi + δ / 4 < α (i₁ + 1))
    (hθ₂_lo : α i₂ ≤ α k₀ + Real.pi + 3 * δ / 4)
    (hcnt : δ * D / 10 ≤ ((i₂ - i₁ : ℕ) : ℝ)) :
    δ ^ 4 * D ^ 2 / 160000 ≤ Real.pi * D ^ 2 / 4 - polyArea c m := by
  have hα_mono : ∀ u v, u ≤ v → α u ≤ α v := by
    intro u v huv
    have hgen : ∀ d, α u ≤ α (u + d) := fun d => by
      induction d with
      | zero => simp
      | succ s ih => rw [← Nat.add_assoc]; linarith [(hα_step (u + s)).1]
    have := hgen (v - u); rwa [Nat.add_sub_cancel' huv] at this
  let a₀ : ℝ := α k₀
  let θ₁ : ℝ := a₀ + Real.pi + δ / 4
  let θ₂ : ℝ := a₀ + Real.pi + 3 * δ / 4
  let ξ : ℝ → ℝ := fun x => tentPer (a₀ + Real.pi) δ x - tentPer a₀ δ x
  let ξ' : ℝ → ℝ := fun x => tentPer' (a₀ + Real.pi) δ x - tentPer' a₀ δ x
  let Sξ : Finset ℝ := {a₀, a₀ + δ / 2, a₀ + δ}
  obtain ⟨hodd_ξ, hodd_ξ', hlip_ξ, hbdd_ξ', hpiece_ξ⟩ := odd_double_tent_props a₀ δ hδ0 hδ1
  have htest := odd_test_bound c m hm hper α hα_step hα_wrap hα_edge hleft D hdiam
    ξ ξ' (4 / δ) (4 / δ) (by positivity) (by positivity) hodd_ξ hodd_ξ' hlip_ξ hbdd_ξ' Sξ hpiece_ξ
  have henergy : ∫ θ in (0 : ℝ)..(2 * Real.pi), (ξ' θ ^ 2 - ξ θ ^ 2) ≤ 8 / δ :=
    odd_tent_energy_le a₀ δ hδ0 hδ1
  have hξ_per : ∀ x, ξ (x + 2 * Real.pi) = ξ x := fun x => by
    dsimp only [ξ]
    rw [show x + 2 * Real.pi = (x + Real.pi) + Real.pi by ring]
    have h1 := hodd_ξ (x + Real.pi)
    have h2 := hodd_ξ x
    linarith
  have hsum_shift : ∑ i ∈ Finset.range m, ξ (α i) = ∑ j ∈ Finset.Ico k₀ (k₀ + m), ξ (α j) := by
    have h1 : ∑ j ∈ Finset.Ico k₀ (k₀ + m), ξ (α j) = ∑ t ∈ Finset.range m, ξ (α (k₀ + t)) := by
      rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
    rw [h1]
    refine Finset.sum_bij (fun i _ => (i + m - k₀) % m) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
    · intro i hi j hj heq
      have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
      by_cases h1' : k₀ ≤ i <;> by_cases h2' : k₀ ≤ j
      · rw [show i + m - k₀ = (i - k₀) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show j + m - k₀ = (j - k₀) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [show i + m - k₀ = (i - k₀) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega),
          show j + m - k₀ = (j - k₀) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      refine ⟨(k₀ + t) % m, Finset.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
      by_cases hlt : k₀ + t < m
      · rw [Nat.mod_eq_of_lt hlt, show k₀ + t + m - k₀ = t + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht']
      · have hrem : (k₀ + t) % m = k₀ + t - m := by
          have heq : k₀ + t = (k₀ + t - m) + m := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hrem, show k₀ + t - m + m - k₀ = t by omega, Nat.mod_eq_of_lt ht']
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      by_cases h1' : k₀ ≤ i
      · rw [show i + m - k₀ = (i - k₀) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show k₀ + (i - k₀) = i by omega]
      · rw [Nat.mod_eq_of_lt (by omega), show k₀ + (i + m - k₀) = i + m by omega, hα_per i, hξ_per]
  have hξ_nn : ∀ j ∈ Finset.Ico k₀ (k₀ + m), 0 ≤ ξ (α j) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    have hα_lo : a₀ ≤ α j := hα_mono k₀ j hj1
    have hα_hi : α j < a₀ + 2 * Real.pi := by
      have hlt : α j < α (k₀ + m) := by
        have := hα_mono (j + 1) (k₀ + m) (by omega)
        linarith [(hα_step j).1]
      rwa [hα_per k₀] at hlt
    have hneg0 : tentPer a₀ δ (α j) = 0 := by
      rw [tentPer_eq_on_Ico a₀ δ (α j) hα_lo hα_hi]
      rcases eq_or_lt_of_le hj1 with rfl | hgt
      · exact tent0_eq_zero_of_le a₀ δ a₀ hδ0 le_rfl
      · have hge : α (k₀ + 1) ≤ α j := hα_mono (k₀ + 1) j (by omega)
        exact tent0_eq_zero_of_ge a₀ δ (α j) hδ0 (by linarith)
    dsimp only [ξ]; rw [hneg0, sub_zero]; exact tentPer_nonneg _ _ _
  have hξ_half : ∀ j ∈ Finset.Ico (i₁ + 1) (i₂ + 1), (1 / 2 : ℝ) ≤ ξ (α j) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    have hlo : θ₁ ≤ α j := hθ₁_hi.le.trans (hα_mono (i₁ + 1) j hj1)
    have hhi : α j ≤ θ₂ := (hα_mono j i₂ (by omega)).trans hθ₂_lo
    have hα_hi : α j < a₀ + 2 * Real.pi := by dsimp only [θ₂] at hhi; linarith [Real.pi_gt_three]
    have hneg0 : tentPer a₀ δ (α j) = 0 := by
      rw [tentPer_eq_on_Ico a₀ δ (α j) (by dsimp only [θ₁] at hlo; linarith [Real.pi_gt_three]) hα_hi]
      exact tent0_eq_zero_of_ge a₀ δ (α j) hδ0 (by dsimp only [θ₁] at hlo; linarith [Real.pi_gt_three])
    have hpos_half : (1 / 2 : ℝ) ≤ tentPer (a₀ + Real.pi) δ (α j) := by
      rw [tentPer_eq_on_Ico (a₀ + Real.pi) δ (α j)
        (by dsimp only [θ₁] at hlo; linarith) (by dsimp only [θ₂] at hhi; linarith [Real.pi_gt_three])]
      exact tent0_ge_half (a₀ + Real.pi) δ (α j) hδ0
        (by dsimp only [θ₁] at hlo; linarith) (by dsimp only [θ₂] at hhi; linarith)
    dsimp only [ξ]; rw [hneg0, sub_zero]; exact hpos_half
  have hsub_ico : Finset.Ico (i₁ + 1) (i₂ + 1) ⊆ Finset.Ico k₀ (k₀ + m) := by
    intro j hj; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hsum_ge : δ * D / 20 ≤ ∑ i ∈ Finset.range m, ξ (α i) := by
    rw [hsum_shift]
    calc δ * D / 20 ≤ ((i₂ - i₁ : ℕ) : ℝ) / 2 := by linarith
      _ = ∑ _j ∈ Finset.Ico (i₁ + 1) (i₂ + 1), (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, show i₂ + 1 - (i₁ + 1) = i₂ - i₁ by omega, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ Finset.Ico (i₁ + 1) (i₂ + 1), ξ (α j) := Finset.sum_le_sum hξ_half
      _ ≤ ∑ j ∈ Finset.Ico k₀ (k₀ + m), ξ (α j) := Finset.sum_le_sum_of_subset_of_nonneg hsub_ico (fun j hj _ => hξ_nn j hj)
  have hdef_nn : 0 ≤ Real.pi * D ^ 2 / 4 - polyArea c m := by
    have heven := (even_area_bound_and_odd_Q c m hm hper α hα_step hα_wrap hα_edge hleft D hdiam).1
    have hDw_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (D ^ 2 - widthFun c m hm θ ^ 2) := by
      refine intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_
      have hwle := widthFun_le_diam c m hm D hdiam θ
      have hwnn : 0 ≤ widthFun c m hm θ := by
        have h1 : ⟪c 0, uVec θ⟫_ℝ ≤ suppFun c m hm θ := Finset.le_sup' (fun j => ⟪c j, uVec θ⟫_ℝ) (Finset.mem_range.mpr hm)
        have h2 : ⟪c 0, uVec (θ + Real.pi)⟫_ℝ ≤ suppFun c m hm (θ + Real.pi) := Finset.le_sup' (fun j => ⟪c j, uVec (θ + Real.pi)⟫_ℝ) (Finset.mem_range.mpr hm)
        rw [uVec_add_pi, inner_neg_right] at h2; dsimp only [widthFun]; linarith
      nlinarith
    linarith
  have hsq_ge : (δ * D / 20) ^ 2 ≤ (∑ i ∈ Finset.range m, ξ (α i)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum_ge 2
  have hup : 2 * (Real.pi * D ^ 2 / 4 - polyArea c m) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (ξ' θ ^ 2 - ξ θ ^ 2) ≤
      2 * (Real.pi * D ^ 2 / 4 - polyArea c m) * (8 / δ) :=
    mul_le_mul_of_nonneg_left henergy (by linarith)
  have hcomb : (δ * D / 20) ^ 2 ≤ 2 * (Real.pi * D ^ 2 / 4 - polyArea c m) * (8 / δ) := by linarith
  have hmul_δ : δ * (δ * D / 20) ^ 2 ≤ δ * (2 * (Real.pi * D ^ 2 / 4 - polyArea c m) * (8 / δ)) :=
    mul_le_mul_of_nonneg_left hcomb hδ0.le
  have hrhs : δ * (2 * (Real.pi * D ^ 2 / 4 - polyArea c m) * (8 / δ)) =
      16 * (Real.pi * D ^ 2 / 4 - polyArea c m) := by field_simp [hδ0.ne']; ring
  rw [hrhs] at hmul_δ
  have hδ_le1 : δ ^ 4 * D ^ 2 / 160000 ≤ δ ^ 3 * D ^ 2 / 6400 := by
    have hdiff : δ ^ 3 * D ^ 2 / 6400 - δ ^ 4 * D ^ 2 / 160000 =
        δ ^ 3 * D ^ 2 * (25 - δ) / 160000 := by ring
    have hnn : 0 ≤ δ ^ 3 * D ^ 2 * (25 - δ) / 160000 := by
      have : 0 ≤ 25 - δ := by linarith
      positivity
    linarith
  have hlhs : δ * (δ * D / 20) ^ 2 = 16 * (δ ^ 3 * D ^ 2 / 6400) := by ring
  linarith

theorem corner_area_deficit_lower_bound (c : ℕ → ℝ²) (m : ℕ) (hm : 0 < m)
    (hper : ∀ i, c (i + m) = c i)
    (α : ℕ → ℝ) (hα_step : ∀ i, 0 < α (i + 1) - α i ∧ α (i + 1) - α i < Real.pi)
    (hα_wrap : α m = α 0 + 2 * Real.pi)
    (hα_per : ∀ i, α (i + m) = α i + 2 * Real.pi)
    (hα_edge : ∀ i, c (i + 1) - c i = tVec (α i))
    (hleft : ∀ i j, 0 ≤ (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) -
      (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (D : ℝ) (hDpos : 0 < D) (hdiam : ∀ i < m, ∀ j < m, dist (c i) (c j) ≤ D)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (k₀ : ℕ) (hk₀ : k₀ < m) (hbig : δ < α (k₀ + 1) - α k₀) :
    δ ^ 4 * D ^ 2 / 160000 ≤ Real.pi * D ^ 2 / 4 - polyArea c m := by
  have hcmod : ∀ n, c n = c (n % m) := by
    have key : ∀ t s, c (s + t * m) = c s := by
      intro t; induction t with
      | zero => intro s; simp
      | succ t ih => intro s; rw [show s + (t + 1) * m = (s + t * m) + m by ring, hper, ih]
    intro n; have h := key (n / m) (n % m); rw [Nat.mod_add_div'] at h; exact h
  have hdiam_all : ∀ i j, dist (c i) (c j) ≤ D := fun i j => by
    rw [hcmod i, hcmod j]; exact hdiam _ (Nat.mod_lt i hm) _ (Nat.mod_lt j hm)
  have hα_mono : ∀ u v, u ≤ v → α u ≤ α v := by
    intro u v huv; induction v with
    | zero => have hu0 : u = 0 := by omega
              rw [hu0]
    | succ k ih =>
      by_cases huk : u ≤ k
      · exact (ih huk).trans (by linarith [(hα_step k).1])
      · have huk1 : u = k + 1 := by omega
        rw [huk1]
  let a₀ : ℝ := α k₀
  let θ₁ : ℝ := a₀ + Real.pi + δ / 4
  let θ₂ : ℝ := a₀ + Real.pi + 3 * δ / 4
  let eps : ℝ := δ ^ 2 / 100
  have heps_pos : 0 < eps := by dsimp only [eps]; positivity
  have heps_lt1 : eps < 1 / 2 := by dsimp only [eps]; nlinarith only [hδ0, hδ1]
  by_cases hcase1 : ∃ θs ∈ Set.Icc θ₁ θ₂, widthFun c m hm θs ≤ (1 - eps) * D
  · obtain ⟨θs, _, hw_drop⟩ := hcase1
    have heven := (even_area_bound_and_odd_Q c m hm hper α hα_step hα_wrap hα_edge hleft D hdiam).1
    let F : ℝ → ℝ := fun θ => D ^ 2 - widthFun c m hm θ ^ 2
    have hF_nn : ∀ θ, 0 ≤ F θ := fun θ => by
      have hwle := widthFun_le_diam c m hm D hdiam θ
      have hwnn : 0 ≤ widthFun c m hm θ := by
        have h1 : ⟪c 0, uVec θ⟫_ℝ ≤ suppFun c m hm θ := Finset.le_sup' (fun j => ⟪c j, uVec θ⟫_ℝ) (Finset.mem_range.mpr hm)
        have h2 : ⟪c 0, uVec (θ + Real.pi)⟫_ℝ ≤ suppFun c m hm (θ + Real.pi) := Finset.le_sup' (fun j => ⟪c j, uVec (θ + Real.pi)⟫_ℝ) (Finset.mem_range.mpr hm)
        rw [uVec_add_pi, inner_neg_right] at h2; dsimp only [widthFun]; linarith
      dsimp only [F]; nlinarith
    have hF_per : Function.Periodic F (2 * Real.pi) := fun θ => by
      dsimp only [F]; rw [show θ + 2 * Real.pi = (θ + Real.pi) + Real.pi by ring, widthFun_add_pi, widthFun_add_pi]
    have hF_cont : Continuous F := by
      have hcw : Continuous (widthFun c m hm) := by
        rw [Metric.continuous_iff]; intro x ε hε
        refine ⟨ε / (D + 1), div_pos hε (by linarith), fun y hy => ?_⟩
        rw [Real.dist_eq] at hy ⊢
        have h1 := widthFun_lipschitz c m hm D hdiam y x
        have h2 : D * |y - x| ≤ (D + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        have h3 : (D + 1) * |y - x| < (D + 1) * (ε / (D + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
        rw [mul_div_cancel₀ ε (by linarith)] at h3; linarith
      exact continuous_const.sub (hcw.pow 2)
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ = ∫ θ in (θs - Real.pi)..(θs + Real.pi), F θ := by
      have h1 := hF_per.intervalIntegral_add_eq (θs - Real.pi) 0
      rw [zero_add, show θs - Real.pi + 2 * Real.pi = θs + Real.pi by ring] at h1
      exact h1.symm
    let η : ℝ := eps / 2
    have hη_pos : 0 < η := by dsimp only [η]; linarith
    have hη_lt : η < Real.pi := by dsimp only [η]; linarith [Real.pi_gt_three]
    have hsub_int : ∫ θ in (θs - η)..(θs + η), F θ ≤ ∫ θ in (θs - Real.pi)..(θs + Real.pi), F θ := by
      have hI1 := hF_cont.intervalIntegrable (μ := volume) (θs - Real.pi) (θs - η)
      have hI2 := hF_cont.intervalIntegrable (μ := volume) (θs - η) (θs + η)
      have hI3 := hF_cont.intervalIntegrable (μ := volume) (θs + η) (θs + Real.pi)
      have hsp : ∫ θ in (θs - Real.pi)..(θs + Real.pi), F θ =
          (∫ θ in (θs - Real.pi)..(θs - η), F θ) +
          (∫ θ in (θs - η)..(θs + η), F θ) +
          (∫ θ in (θs + η)..(θs + Real.pi), F θ) := by
        rw [intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
          intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3]
      have hnn1 : 0 ≤ ∫ θ in (θs - Real.pi)..(θs - η), F θ :=
        intervalIntegral.integral_nonneg (by linarith) fun θ _ => hF_nn θ
      have hnn3 : 0 ≤ ∫ θ in (θs + η)..(θs + Real.pi), F θ :=
        intervalIntegral.integral_nonneg (by linarith) fun θ _ => hF_nn θ
      linarith
    have hlower : eps ^ 2 * D ^ 2 / 2 ≤ ∫ θ in (θs - η)..(θs + η), F θ := by
      have hm_int := intervalIntegral.integral_mono_on (by linarith : θs - η ≤ θs + η)
        intervalIntegrable_const (hF_cont.intervalIntegrable (μ := volume) _ _) (fun θ hθ => by
          have hlip := widthFun_lipschitz c m hm D hdiam θ θs
          have habs : |θ - θs| ≤ η := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          have hw_le : widthFun c m hm θ ≤ (1 - η) * D := by
            have h1 := (abs_le.mp hlip).2
            have h2 : D * |θ - θs| ≤ D * η := mul_le_mul_of_nonneg_left habs hDpos.le
            dsimp only [η] at h2 ⊢; linarith
          have hwnn : 0 ≤ widthFun c m hm θ := by
            have h1 : ⟪c 0, uVec θ⟫_ℝ ≤ suppFun c m hm θ := Finset.le_sup' (fun j => ⟪c j, uVec θ⟫_ℝ) (Finset.mem_range.mpr hm)
            have h2 : ⟪c 0, uVec (θ + Real.pi)⟫_ℝ ≤ suppFun c m hm (θ + Real.pi) := Finset.le_sup' (fun j => ⟪c j, uVec (θ + Real.pi)⟫_ℝ) (Finset.mem_range.mpr hm)
            rw [uVec_add_pi, inner_neg_right] at h2; dsimp only [widthFun]; linarith
          have hgoal : η * D ^ 2 ≤ F θ := by
            dsimp only [F]
            have hsqw : widthFun c m hm θ ^ 2 ≤ ((1 - η) * D) ^ 2 :=
              pow_le_pow_left₀ hwnn hw_le 2
            have halg : D ^ 2 - ((1 - η) * D) ^ 2 - η * D ^ 2 = η * (1 - η) * D ^ 2 := by ring
            have hnn : 0 ≤ η * (1 - η) * D ^ 2 := by
              have : 0 ≤ 1 - η := by dsimp only [η]; linarith
              positivity
            linarith
          exact hgoal)
      rw [intervalIntegral.integral_const, show θs + η - (θs - η) = 2 * η by ring, smul_eq_mul] at hm_int
      have hval : 2 * η * (η * D ^ 2) = eps ^ 2 * D ^ 2 / 2 := by dsimp only [η]; ring
      linarith
    have heven' : (1 / 8 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ ≤
        Real.pi * D ^ 2 / 4 - polyArea c m := heven
    have hcoeff : δ ^ 4 * D ^ 2 / 160000 = (1 / 8 : ℝ) * (eps ^ 2 * D ^ 2 / 2) := by
      dsimp only [eps]; ring
    calc δ ^ 4 * D ^ 2 / 160000
        = (1 / 8 : ℝ) * (eps ^ 2 * D ^ 2 / 2) := hcoeff
      _ ≤ (1 / 8 : ℝ) * ∫ θ in (θs - η)..(θs + η), F θ := mul_le_mul_of_nonneg_left hlower (by norm_num)
      _ ≤ (1 / 8 : ℝ) * ∫ θ in (θs - Real.pi)..(θs + Real.pi), F θ := mul_le_mul_of_nonneg_left hsub_int (by norm_num)
      _ = (1 / 8 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ := by rw [hshift]
      _ ≤ Real.pi * D ^ 2 / 4 - polyArea c m := heven'
  · push Not at hcase1
    have hw1 : (1 - eps) * D < widthFun c m hm θ₁ := hcase1 θ₁ ⟨le_rfl, by dsimp only [θ₁, θ₂]; linarith⟩
    have hw2 : (1 - eps) * D < widthFun c m hm θ₂ := hcase1 θ₂ ⟨by dsimp only [θ₁, θ₂]; linarith, le_rfl⟩
    have hloc : ∀ θ : ℝ, α (k₀ + 1) ≤ θ → θ < α (k₀ + m) →
        ∃ i, k₀ + 1 ≤ i ∧ i < k₀ + m ∧ α i ≤ θ ∧ θ < α (i + 1) := by
      intro θ hlo hhi
      have hgen : ∀ d, α (k₀ + 1) ≤ θ → θ < α (k₀ + 1 + d) →
          ∃ i, k₀ + 1 ≤ i ∧ i < k₀ + 1 + d ∧ α i ≤ θ ∧ θ < α (i + 1) := by
        intro d; induction d with
        | zero => intro h1 h2; linarith
        | succ s ih =>
          intro h1 h2
          by_cases hs : θ < α (k₀ + 1 + s)
          · obtain ⟨i, hi1, hi2, h3, h4⟩ := ih h1 hs
            exact ⟨i, hi1, by omega, h3, h4⟩
          · push Not at hs
            exact ⟨k₀ + 1 + s, by omega, by omega, hs, by simpa [Nat.add_assoc] using h2⟩
      have hm_eq : k₀ + 1 + (m - 1) = k₀ + m := by omega
      obtain ⟨i, hi1, hi2, h3, h4⟩ := hgen (m - 1) hlo (by rwa [hm_eq])
      exact ⟨i, hi1, by omega, h3, h4⟩
    have hα_k1_lt : α (k₀ + 1) < θ₁ := by dsimp only [θ₁, a₀]; linarith [(hα_step k₀).2]
    have hθ2_lt : θ₂ < α (k₀ + m) := by rw [hα_per k₀]; dsimp only [θ₂, a₀]; linarith [Real.pi_gt_three]
    obtain ⟨i₁, hi₁_lo, hi₁_hi, hθ₁_lo, hθ₁_hi⟩ := hloc θ₁ hα_k1_lt.le (by dsimp only [θ₁, θ₂] at *; linarith)
    obtain ⟨i₂, hi₂_lo, hi₂_hi, hθ₂_lo, hθ₂_hi⟩ := hloc θ₂ (by dsimp only [θ₁, θ₂] at *; linarith) hθ2_lt
    have hs1 : suppFun c m hm θ₁ = ⟪c (i₁ + 1), uVec θ₁⟫_ℝ :=
      suppFun_eq_on_arc c m hm hper α hα_step hα_edge hleft i₁ hθ₁_lo hθ₁_hi.le
    have hs2 : suppFun c m hm θ₂ = ⟪c (i₂ + 1), uVec θ₂⟫_ℝ :=
      suppFun_eq_on_arc c m hm hper α hα_step hα_edge hleft i₂ hθ₂_lo hθ₂_hi.le
    have hs1_opp : suppFun c m hm (θ₁ + Real.pi) = -⟪c (k₀ + 1), uVec θ₁⟫_ℝ := by
      have heq : θ₁ + Real.pi = (θ₁ - Real.pi) + 2 * Real.pi := by ring
      rw [heq, suppFun_add_two_pi,
        suppFun_eq_on_arc c m hm hper α hα_step hα_edge hleft k₀ (by dsimp only [θ₁, a₀]; linarith) (by dsimp only [θ₁, a₀]; linarith)]
      have hu : uVec (θ₁ - Real.pi) = -uVec θ₁ := by
        have := uVec_add_pi (θ₁ - Real.pi); rw [sub_add_cancel] at this; rw [this, neg_neg]
      rw [hu, inner_neg_right]
    have hs2_opp : suppFun c m hm (θ₂ + Real.pi) = -⟪c (k₀ + 1), uVec θ₂⟫_ℝ := by
      have heq : θ₂ + Real.pi = (θ₂ - Real.pi) + 2 * Real.pi := by ring
      rw [heq, suppFun_add_two_pi,
        suppFun_eq_on_arc c m hm hper α hα_step hα_edge hleft k₀ (by dsimp only [θ₂, a₀]; linarith) (by dsimp only [θ₂, a₀]; linarith)]
      have hu : uVec (θ₂ - Real.pi) = -uVec θ₂ := by
        have := uVec_add_pi (θ₂ - Real.pi); rw [sub_add_cancel] at this; rw [this, neg_neg]
      rw [hu, inner_neg_right]
    let p₁ := c (i₁ + 1) - c (k₀ + 1)
    let p₂ := c (i₂ + 1) - c (k₀ + 1)
    have hp₁_err : ‖p₁ - D • uVec θ₁‖ ≤ (3 / 20 : ℝ) * δ * D := by
      have hdot : (1 - eps) * D < ⟪p₁, uVec θ₁⟫_ℝ := by
        rw [inner_sub_left]; dsimp only [widthFun] at hw1; linarith [hs1, hs1_opp]
      have hn : ‖p₁‖ ≤ D := by rw [← dist_eq_norm]; exact hdiam_all _ _
      have hsq : ‖p₁ - D • uVec θ₁‖ ^ 2 ≤ ((3 / 20 : ℝ) * δ * D) ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hDpos.le, norm_uVec, mul_one, inner_smul_right]
        have hnsq : ‖p₁‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        have h2dot : 2 * (1 - eps) * D ^ 2 < 2 * (D * ⟪p₁, uVec θ₁⟫_ℝ) := by nlinarith only [hdot, hDpos]
        have hbound : 2 * eps * D ^ 2 ≤ ((3 / 20 : ℝ) * δ * D) ^ 2 := by
          have hid : ((3 / 20 : ℝ) * δ * D) ^ 2 - 2 * eps * D ^ 2 = (1 / 400 : ℝ) * δ ^ 2 * D ^ 2 := by
            dsimp only [eps]; ring
          have hnn : 0 ≤ (1 / 400 : ℝ) * δ ^ 2 * D ^ 2 := by positivity
          linarith
        linarith
      have h320 : 0 ≤ (3 / 20 : ℝ) * δ * D := by positivity
      nlinarith [norm_nonneg (p₁ - D • uVec θ₁), h320]
    have hp₂_err : ‖p₂ - D • uVec θ₂‖ ≤ (3 / 20 : ℝ) * δ * D := by
      have hdot : (1 - eps) * D < ⟪p₂, uVec θ₂⟫_ℝ := by
        rw [inner_sub_left]; dsimp only [widthFun] at hw2; linarith [hs2, hs2_opp]
      have hn : ‖p₂‖ ≤ D := by rw [← dist_eq_norm]; exact hdiam_all _ _
      have hsq : ‖p₂ - D • uVec θ₂‖ ^ 2 ≤ ((3 / 20 : ℝ) * δ * D) ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hDpos.le, norm_uVec, mul_one, inner_smul_right]
        have hnsq : ‖p₂‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        have h2dot : 2 * (1 - eps) * D ^ 2 < 2 * (D * ⟪p₂, uVec θ₂⟫_ℝ) := by nlinarith only [hdot, hDpos]
        have hbound : 2 * eps * D ^ 2 ≤ ((3 / 20 : ℝ) * δ * D) ^ 2 := by
          have hid : ((3 / 20 : ℝ) * δ * D) ^ 2 - 2 * eps * D ^ 2 = (1 / 400 : ℝ) * δ ^ 2 * D ^ 2 := by
            dsimp only [eps]; ring
          have hnn : 0 ≤ (1 / 400 : ℝ) * δ ^ 2 * D ^ 2 := by positivity
          linarith
        linarith
      have h320 : 0 ≤ (3 / 20 : ℝ) * δ * D := by positivity
      nlinarith [norm_nonneg (p₂ - D • uVec θ₂), h320]
    have hsep_p : δ * D / 10 ≤ ‖c (i₂ + 1) - c (i₁ + 1)‖ := by
      have hgap_u : (4 / 10 : ℝ) * δ ≤ ‖uVec θ₂ - uVec θ₁‖ :=
        norm_uVec_sub_ge_of_gap hδ0 hδ1 (by dsimp only [θ₁, θ₂]; ring)
      have hDu : (4 / 10 : ℝ) * δ * D ≤ ‖D • uVec θ₂ - D • uVec θ₁‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hDpos.le]
        nlinarith only [hgap_u, hDpos]
      have htri : ‖D • uVec θ₂ - D • uVec θ₁‖ ≤
          ‖p₂ - D • uVec θ₂‖ + ‖p₂ - p₁‖ + ‖p₁ - D • uVec θ₁‖ := by
        have hid : D • uVec θ₂ - D • uVec θ₁ =
            -(p₂ - D • uVec θ₂) + (p₂ - p₁) + (p₁ - D • uVec θ₁) := by abel
        rw [hid]
        calc ‖-(p₂ - D • uVec θ₂) + (p₂ - p₁) + (p₁ - D • uVec θ₁)‖
            ≤ ‖-(p₂ - D • uVec θ₂) + (p₂ - p₁)‖ + ‖p₁ - D • uVec θ₁‖ := norm_add_le _ _
          _ ≤ ‖-(p₂ - D • uVec θ₂)‖ + ‖p₂ - p₁‖ + ‖p₁ - D • uVec θ₁‖ := by linarith [norm_add_le (-(p₂ - D • uVec θ₂)) (p₂ - p₁)]
          _ = ‖p₂ - D • uVec θ₂‖ + ‖p₂ - p₁‖ + ‖p₁ - D • uVec θ₁‖ := by rw [norm_neg]
      have hp_eq : p₂ - p₁ = c (i₂ + 1) - c (i₁ + 1) := by dsimp only [p₁, p₂]; abel
      rw [hp_eq] at htri
      linarith
    have hi₁_lt_i₂ : i₁ < i₂ := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · rw [sub_self, norm_zero] at hsep_p; nlinarith only [hsep_p, hδ0, hDpos]
      · have hα_le : α (i₂ + 1) ≤ α i₁ := hα_mono (i₂ + 1) i₁ (by omega)
        dsimp only [θ₁, θ₂] at hθ₁_lo hθ₂_hi; linarith
    have hstep_cnt : ‖c (i₂ + 1) - c (i₁ + 1)‖ ≤ ((i₂ - i₁ : ℕ) : ℝ) := by
      have hgen : ∀ d, ‖c (i₁ + 1 + d) - c (i₁ + 1)‖ ≤ (d : ℝ) := by
        intro d; induction d with
        | zero => simp
        | succ s ih =>
          have hid : c (i₁ + 1 + (s + 1)) - c (i₁ + 1) =
              (c (i₁ + 1 + s + 1) - c (i₁ + 1 + s)) + (c (i₁ + 1 + s) - c (i₁ + 1)) := by
            rw [Nat.add_assoc]; abel
          rw [hid]
          have he1 : ‖c (i₁ + 1 + s + 1) - c (i₁ + 1 + s)‖ = 1 := by
            rw [hα_edge, norm_tVec]
          calc ‖(c (i₁ + 1 + s + 1) - c (i₁ + 1 + s)) + (c (i₁ + 1 + s) - c (i₁ + 1))‖
              ≤ ‖c (i₁ + 1 + s + 1) - c (i₁ + 1 + s)‖ + ‖c (i₁ + 1 + s) - c (i₁ + 1)‖ := norm_add_le _ _
            _ = 1 + ‖c (i₁ + 1 + s) - c (i₁ + 1)‖ := by rw [he1]
            _ ≤ ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
      have heq : i₁ + 1 + (i₂ - i₁) = i₂ + 1 := by omega
      simpa [heq] using hgen (i₂ - i₁)
    exact corner_deficit_of_long_arc c m hm hper α hα_step hα_wrap hα_per hα_edge hleft
      D hDpos hdiam δ hδ0 hδ1 k₀ i₁ i₂ hk₀ hbig hi₁_lo hi₁_lt_i₂ hi₂_hi hθ₁_hi hθ₂_lo (by linarith)

end BigTurnProof

namespace BigTurnFejesToth

lemma nonneg_of_deriv_nonneg (f f' : ℝ → ℝ) (h0 : 0 ≤ f 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hpos y (interior_subset hy))
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

lemma hasDerivAt_congr_deriv {f : ℝ → ℝ} {d d' x : ℝ} (h : HasDerivAt f d x) (heq : d = d') :
    HasDerivAt f d' x :=
  heq ▸ h

lemma cos_ge_poly6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => z - Real.sin z) (fun z => 1 - Real.cos z) (by simp)
      (fun y => (hasDerivAt_id y).sub (Real.hasDerivAt_sin y))
      (fun y _ => sub_nonneg.mpr (Real.cos_le_one y)) ht
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => Real.cos z - (1 - z ^ 2 / 2))
      (fun z => z - Real.sin z) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((Real.hasDerivAt_cos y).sub
          (((hasDerivAt_pow 2 y).div_const (2 : ℝ)).const_sub (1 : ℝ)))
        (by norm_num; ring))
      (fun y hy => h1 y hy) ht
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => Real.sin z - (z - z ^ 3 / 6))
      (fun z => Real.cos z - (1 - z ^ 2 / 2)) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((Real.hasDerivAt_sin y).sub
          ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const (6 : ℝ))))
        (by norm_num; ring))
      (fun y hy => h2 y hy) ht
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => (1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z)
      (fun z => Real.sin z - (z - z ^ 3 / 6)) (by simp)
      (fun y => hasDerivAt_congr_deriv
        (((((hasDerivAt_pow 2 y).div_const (2 : ℝ)).const_sub (1 : ℝ)).add
          ((hasDerivAt_pow 4 y).div_const (24 : ℝ))).sub (Real.hasDerivAt_cos y))
        (by norm_num; ring))
      (fun y hy => h3 y hy) ht
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => (z - z ^ 3 / 6 + z ^ 5 / 120) - Real.sin z)
      (fun z => (1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const (6 : ℝ))).add
          ((hasDerivAt_pow 5 y).div_const (120 : ℝ))).sub (Real.hasDerivAt_sin y))
        (by norm_num; ring))
      (fun y hy => h4 y hy) ht
  have h6 : 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    nonneg_of_deriv_nonneg (fun z => Real.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720))
      (fun z => (z - z ^ 3 / 6 + z ^ 5 / 120) - Real.sin z) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((Real.hasDerivAt_cos y).sub
          (((((hasDerivAt_pow 2 y).div_const (2 : ℝ)).const_sub (1 : ℝ)).add
            ((hasDerivAt_pow 4 y).div_const (24 : ℝ))).sub
            ((hasDerivAt_pow 6 y).div_const (720 : ℝ))))
        (by norm_num; ring))
      (fun y hy => h5 y hy) hx
  linarith

lemma cos_895_gt : (5 : ℝ) / 8 < Real.cos (895 / 1000) := by
  have h := cos_ge_poly6 (by norm_num : (0 : ℝ) ≤ 895 / 1000)
  norm_num at h ⊢
  linarith

lemma cos_917_gt : (608 : ℝ) / 1000 < Real.cos (917 / 1000) := by
  have h := cos_ge_poly6 (by norm_num : (0 : ℝ) ≤ 917 / 1000)
  norm_num at h ⊢
  linarith

/- ### Part 2: Biconcave law-of-cosines bounds on normalized direction vectors -/

lemma biconcave_box_nonneg {c d A B a b : ℝ} (hd : 0 ≤ d)
    (ha1 : 1 ≤ a) (haA : a ≤ A) (hb1 : 1 ≤ b) (hbB : b ≤ B)
    (hc11 : 0 ≤ c * 1 * 1 - d * (1 ^ 2 + 1 ^ 2 - 1))
    (hcA1 : 0 ≤ c * A * 1 - d * (A ^ 2 + 1 ^ 2 - 1))
    (hc1B : 0 ≤ c * 1 * B - d * (1 ^ 2 + B ^ 2 - 1))
    (hcAB : 0 ≤ c * A * B - d * (A ^ 2 + B ^ 2 - 1)) :
    0 ≤ c * a * b - d * (a ^ 2 + b ^ 2 - 1) := by
  let f : ℝ → ℝ → ℝ := fun x y => c * x * y - d * (x ^ 2 + y ^ 2 - 1)
  have hlin_y : ∀ x : ℝ, 0 ≤ f x 1 → 0 ≤ f x B → 0 ≤ f x b := by
    intro x hx1 hxB
    by_cases hB1 : B = 1
    · have hb_eq : b = 1 := by linarith
      rwa [hb_eq]
    · have hB_gt : 0 < B - 1 := by
        have : 1 ≤ B := hb1.trans hbB
        exact lt_of_le_of_ne (sub_nonneg.mpr this) (sub_ne_zero.mpr hB1).symm
      let s : ℝ := (b - 1) / (B - 1)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hb1) hB_gt.le
      have hs1 : 0 ≤ 1 - s := by
        dsimp only [s]; rw [sub_nonneg, div_le_one hB_gt]; linarith
      have hb_comb : (1 - s) * 1 + s * B = b := by
        dsimp only [s]; field_simp [hB_gt.ne']; ring
      have h_quad : (1 - s) * 1 ^ 2 + s * B ^ 2 - b ^ 2 = (b - 1) * (B - b) := by
        dsimp only [s]; field_simp [hB_gt.ne']; ring
      have h_lin : (1 - s) * 1 + s * B - b = 0 := by linarith [hb_comb]
      have hdiff : f x b = (1 - s) * f x 1 + s * f x B + d * ((1 - s) * 1 ^ 2 + s * B ^ 2 - b ^ 2) -
          c * x * ((1 - s) * 1 + s * B - b) - d * (x ^ 2 - 1) * ((1 - s) + s - 1) := by
        dsimp only [f]; ring
      rw [hdiff, h_quad, h_lin]
      have h1s : (1 - s) + s - 1 = 0 := by ring
      rw [h1s, mul_zero, mul_zero, sub_zero, sub_zero]
      have hnonneg_quad : 0 ≤ d * ((b - 1) * (B - b)) :=
        mul_nonneg hd (mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hbB))
      nlinarith [mul_nonneg hs1 hx1, mul_nonneg hs0 hxB]
  have hf1b : 0 ≤ f 1 b := hlin_y 1 hc11 hc1B
  have hfAb : 0 ≤ f A b := hlin_y A hcA1 hcAB
  by_cases hA1 : A = 1
  · have ha_eq : a = 1 := by linarith
    change 0 ≤ f a b; rwa [ha_eq]
  · have hA_gt : 0 < A - 1 := by
      have : 1 ≤ A := ha1.trans haA
      exact lt_of_le_of_ne (sub_nonneg.mpr this) (sub_ne_zero.mpr hA1).symm
    let t : ℝ := (a - 1) / (A - 1)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha1) hA_gt.le
    have ht1 : 0 ≤ 1 - t := by
      dsimp only [t]; rw [sub_nonneg, div_le_one hA_gt]; linarith
    have h_quad : (1 - t) * 1 ^ 2 + t * A ^ 2 - a ^ 2 = (a - 1) * (A - a) := by
      dsimp only [t]; field_simp [hA_gt.ne']; ring
    have h_lin : (1 - t) * 1 + t * A - a = 0 := by
      dsimp only [t]; field_simp [hA_gt.ne']; ring
    have hdiff : f a b = (1 - t) * f 1 b + t * f A b + d * ((1 - t) * 1 ^ 2 + t * A ^ 2 - a ^ 2) -
        c * b * ((1 - t) * 1 + t * A - a) - d * (b ^ 2 - 1) * ((1 - t) + t - 1) := by
      dsimp only [f]; ring
    change 0 ≤ f a b
    rw [hdiff, h_quad, h_lin]
    have h1t : (1 - t) + t - 1 = 0 := by ring
    rw [h1t, mul_zero, mul_zero, sub_zero, sub_zero]
    have hnonneg_quad : 0 ≤ d * ((a - 1) * (A - a)) :=
      mul_nonneg hd (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr haA))
    nlinarith [mul_nonneg ht1 hf1b, mul_nonneg ht0 hfAb]

lemma dir_inner_le_five_eighths {p q r : ℝ²}
    (hpq1 : 1 ≤ dist p q) (hpq_hi : dist p q ≤ 2 / Real.sqrt 3)
    (hpr1 : 1 ≤ dist p r) (hpr_hi : dist p r ≤ 2 / Real.sqrt 3)
    (hqr1 : 1 ≤ dist q r) :
    ⟪(dist p q)⁻¹ • (q - p), (dist p r)⁻¹ • (r - p)⟫_ℝ ≤ 5 / 8 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let a : ℝ := dist p q
  let b : ℝ := dist p r
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one hpq1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hpr1
  have hbox : 0 ≤ 5 * a * b - 4 * (a ^ 2 + b ^ 2 - 1) := by
    have hB2 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, hs3_sq]; norm_num
    have h10 : 16 / 3 < 10 / Real.sqrt 3 := by
      have hm : (16 : ℝ) / 3 * Real.sqrt 3 < 10 := by
        have : ((16 : ℝ) / 3 * Real.sqrt 3) ^ 2 < 10 ^ 2 := by nlinarith [hs3_sq]
        nlinarith
      have hd := div_lt_div_of_pos_right hm hs3_pos
      rwa [mul_div_cancel_right₀ _ hs3_pos.ne'] at hd
    refine biconcave_box_nonneg (c := 5) (d := 4) (A := 2 / Real.sqrt 3) (B := 2 / Real.sqrt 3)
      (by norm_num) hpq1 hpq_hi hpr1 hpr_hi (by norm_num) ?_ ?_ ?_
    · rw [hB2]
      have heq : 5 * (2 / Real.sqrt 3) * 1 - 4 * (4 / 3 + 1 ^ 2 - 1) =
          10 / Real.sqrt 3 - 16 / 3 := by ring
      linarith
    · rw [hB2]
      have heq : 5 * 1 * (2 / Real.sqrt 3) - 4 * (1 ^ 2 + 4 / 3 - 1) =
          10 / Real.sqrt 3 - 16 / 3 := by ring
      linarith
    · have hp2 : 5 * (2 / Real.sqrt 3) * (2 / Real.sqrt 3) = 20 / 3 := by
        calc 5 * (2 / Real.sqrt 3) * (2 / Real.sqrt 3) = 5 * (2 / Real.sqrt 3) ^ 2 := by ring
          _ = 20 / 3 := by rw [hB2]; norm_num
      rw [hp2, hB2]; norm_num
  have hcos_law : 2 * ⟪q - p, r - p⟫_ℝ ≤ a ^ 2 + b ^ 2 - 1 := by
    have hqr_sq : 1 ≤ dist q r ^ 2 := by nlinarith [dist_nonneg (x := q) (y := r)]
    have hsub : q - r = (q - p) - (r - p) := by abel
    rw [dist_eq_norm, hsub, norm_sub_sq_real] at hqr_sq
    have ha2 : ‖q - p‖ ^ 2 = a ^ 2 := by rw [← dist_eq_norm, dist_comm]
    have hb2 : ‖r - p‖ ^ 2 = b ^ 2 := by rw [← dist_eq_norm, dist_comm]
    linarith
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have h8 : 8 * ⟪q - p, r - p⟫_ℝ ≤ 5 * a * b := by linarith
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hdiv : ⟪q - p, r - p⟫_ℝ / (a * b) ≤ 5 / 8 := by
    rw [div_le_iff₀ hab_pos]; linarith
  calc a⁻¹ * (b⁻¹ * ⟪q - p, r - p⟫_ℝ) = ⟪q - p, r - p⟫_ℝ / (a * b) := by ring
    _ ≤ 5 / 8 := hdiv

lemma dir_inner_le_608_of_short {p q r : ℝ²}
    (hpq1 : 1 ≤ dist p q) (hpq_hi : dist p q ≤ 11 / 10)
    (hpr1 : 1 ≤ dist p r) (hpr_hi : dist p r ≤ 2 / Real.sqrt 3)
    (hqr1 : 1 ≤ dist q r) :
    ⟪(dist p q)⁻¹ • (q - p), (dist p r)⁻¹ • (r - p)⟫_ℝ ≤ 608 / 1000 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let a : ℝ := dist p q
  let b : ℝ := dist p r
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one hpq1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hpr1
  have hbox : 0 ≤ 608 * a * b - 500 * (a ^ 2 + b ^ 2 - 1) := by
    have hB2 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, hs3_sq]; norm_num
    refine biconcave_box_nonneg (c := 608) (d := 500) (A := 11 / 10) (B := 2 / Real.sqrt 3)
      (by norm_num) hpq1 hpq_hi hpr1 hpr_hi (by norm_num) (by norm_num) ?_ ?_
    · rw [hB2]
      have hm : (2000 : ℝ) / 3 * Real.sqrt 3 < 1216 := by
        have : ((2000 : ℝ) / 3 * Real.sqrt 3) ^ 2 < 1216 ^ 2 := by nlinarith [hs3_sq]
        nlinarith
      have hd := div_lt_div_of_pos_right hm hs3_pos
      rw [mul_div_cancel_right₀ _ hs3_pos.ne'] at hd
      have heq : 608 * 1 * (2 / Real.sqrt 3) - 500 * (1 ^ 2 + 4 / 3 - 1) =
          1216 / Real.sqrt 3 - 2000 / 3 := by ring
      linarith
    · rw [hB2]
      have hm : (2315 : ℝ) / 3 * Real.sqrt 3 < 6688 / 5 := by
        have : ((2315 : ℝ) / 3 * Real.sqrt 3) ^ 2 < (6688 / 5) ^ 2 := by nlinarith [hs3_sq]
        nlinarith
      have hd := div_lt_div_of_pos_right hm hs3_pos
      rw [mul_div_cancel_right₀ _ hs3_pos.ne'] at hd
      have heq : 608 * (11 / 10) * (2 / Real.sqrt 3) - 500 * ((11 / 10) ^ 2 + 4 / 3 - 1) =
          6688 / 5 / Real.sqrt 3 - 2315 / 3 := by ring
      linarith
  have hcos_law : 2 * ⟪q - p, r - p⟫_ℝ ≤ a ^ 2 + b ^ 2 - 1 := by
    have hqr_sq : 1 ≤ dist q r ^ 2 := by nlinarith [dist_nonneg (x := q) (y := r)]
    have hsub : q - r = (q - p) - (r - p) := by abel
    rw [dist_eq_norm, hsub, norm_sub_sq_real] at hqr_sq
    have ha2 : ‖q - p‖ ^ 2 = a ^ 2 := by rw [← dist_eq_norm, dist_comm]
    have hb2 : ‖r - p‖ ^ 2 = b ^ 2 := by rw [← dist_eq_norm, dist_comm]
    linarith
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have h1000 : 1000 * ⟪q - p, r - p⟫_ℝ ≤ 608 * a * b := by linarith
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hdiv : ⟪q - p, r - p⟫_ℝ / (a * b) ≤ 608 / 1000 := by
    rw [div_le_iff₀ hab_pos]; linarith
  calc a⁻¹ * (b⁻¹ * ⟪q - p, r - p⟫_ℝ) = ⟪q - p, r - p⟫_ℝ / (a * b) := by ring
    _ ≤ 608 / 1000 := hdiv

/- ### Part 3: Cyclic angular gap bounds, `|N_{<}(p)| <= 7`, and `dist >= 11/10` for `|N_{<}| = 7` -/

lemma arg_gap_gt_of_inner_le {u v : ℝ²} {c α : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hinner : ⟪u, v⟫_ℝ ≤ c)
    (_hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hcos : c < Real.cos α) :
    let θu := (⟨u 0, u 1⟩ : ℂ).arg
    let θv := (⟨v 0, v 1⟩ : ℂ).arg
    (θu < θv → α < θv - θu) ∧ (θu < θv → α < (θu + 2 * Real.pi) - θv) := by
  dsimp only
  set θu := (⟨u 0, u 1⟩ : ℂ).arg
  set θv := (⟨v 0, v 1⟩ : ℂ).arg
  have hcos_uv : ⟪u, v⟫_ℝ = Real.cos (θu - θv) :=
    OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff hu hv rfl rfl
  constructor
  · intro hlt
    by_contra! hle
    have hdiff_nonneg : 0 ≤ θv - θu := sub_nonneg.mpr hlt.le
    have hc_ge : Real.cos α ≤ Real.cos (θv - θu) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hdiff_nonneg hαpi hle
    have hsymm : Real.cos (θv - θu) = Real.cos (θu - θv) := by
      rw [← Real.cos_neg]; congr 1; ring
    linarith [hcos_uv]
  · intro hlt
    by_contra! hle
    have hbd_u : -Real.pi < θu ∧ θu ≤ Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have hbd_v : -Real.pi < θv ∧ θv ≤ Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have hwrap_nonneg : 0 ≤ (θu + 2 * Real.pi) - θv := by linarith
    have hc_ge : Real.cos α ≤ Real.cos ((θu + 2 * Real.pi) - θv) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hwrap_nonneg hαpi hle
    have hper : Real.cos ((θu + 2 * Real.pi) - θv) = Real.cos (θu - θv) := by
      rw [show (θu + 2 * Real.pi) - θv = (θu - θv) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    linarith [hcos_uv]

lemma near_degree_le_seven (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (p : ℝ²) (hp : p ∈ A) :
    ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card ≤ 7 := by
  classical
  let N : Finset ℝ² := (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
  by_contra! hgt
  have h8 : 8 ≤ N.card := by dsimp only [N] at hgt ⊢; omega
  let dir : ℝ² → ℝ² := fun q => (dist p q)⁻¹ • (q - p)
  let ang : ℝ² → ℝ := fun q => (⟨(dir q) 0, (dir q) 1⟩ : ℂ).arg
  have hdir_norm : ∀ q ∈ N, ‖dir q‖ = 1 := by
    intro q hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
    have hd1 : 1 ≤ dist p q := hsep p hp q hqA hq_ne.symm
    have hd_pos : 0 < dist p q := lt_of_lt_of_le zero_lt_one hd1
    dsimp only [dir]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm q p,
      inv_mul_cancel₀ hd_pos.ne']
  have hinner_pair : ∀ q ∈ N, ∀ r ∈ N, q ≠ r → ⟪dir q, dir r⟫_ℝ ≤ 5 / 8 := by
    intro q hq r hr hqr
    obtain ⟨hq_er, hq_hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp hq_er
    obtain ⟨hr_er, hr_hi⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp hr_er
    exact dir_inner_le_five_eighths (hsep p hp q hqA hq_ne.symm) hq_hi.le
      (hsep p hp r hrA hr_ne.symm) hr_hi.le (hsep q hqA r hrA hqr)
  have hang_inj : Set.InjOn ang N := by
    intro q hq r hr heq
    by_contra hne
    have hc := OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff
      (hdir_norm q hq) (hdir_norm r hr) rfl rfl
    change ⟪dir q, dir r⟫_ℝ = Real.cos (ang q - ang r) at hc
    rw [heq, sub_self, Real.cos_zero] at hc
    linarith [hinner_pair q hq r hr hne]
  let θs : Finset ℝ := N.image ang
  have hθcard : 8 ≤ θs.card := by rwa [Finset.card_image_of_injOn hang_inj]
  let L : List ℝ := θs.sort (· ≤ ·)
  have hLlen : 8 ≤ L.length := by simpa [L, Finset.length_sort] using hθcard
  have hLle : L.Pairwise (· ≤ ·) := θs.pairwise_sort (· ≤ ·)
  have hLnodup : L.Nodup := θs.sort_nodup (· ≤ ·)
  let x : Fin 8 → ℝ := fun i => L[i.val]'(lt_of_lt_of_le i.isLt hLlen)
  have hLmem : ∀ i : Fin 8, x i ∈ θs := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hLlt : ∀ (i j : Fin 8), i < j → x i < x j := by
    intro i j hij
    have hi : i.val < L.length := lt_of_lt_of_le i.isLt hLlen
    have hj : j.val < L.length := lt_of_lt_of_le j.isLt hLlen
    have hle' : x i ≤ x j := List.pairwise_iff_getElem.mp hLle i.val j.val hi hj hij
    have hne' : x i ≠ x j := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.mp hLnodup
      have := hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq
      have hval : i.val = j.val := congrArg (fun t : Fin L.length => t.val) this
      omega
    exact lt_of_le_of_ne hle' hne'
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_gap : ∀ (i j : Fin 8), i < j → (895 : ℝ) / 1000 < x j - x i := by
    intro i j hij
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem i)
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem j)
    have hlt := hLlt i j hij
    have hqr : q ≠ r := fun h => by rw [← hxq, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm r hr)
      (hinner_pair q hq r hr hqr) (by norm_num) (by linarith) cos_895_gt).1
    change (ang q < ang r → 895 / 1000 < ang r - ang q) at hg
    rw [hxq, hxr] at hg
    exact hg hlt
  have hwrap : (895 : ℝ) / 1000 < (x 0 + 2 * Real.pi) - x 7 := by
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem 0)
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem 7)
    have hlt : x 0 < x 7 := hLlt 0 7 (by decide)
    have hqr : q ≠ r := fun h => by rw [← hxq, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm r hr)
      (hinner_pair q hq r hr hqr) (by norm_num) (by linarith) cos_895_gt).2
    change (ang q < ang r → 895 / 1000 < (ang q + 2 * Real.pi) - ang r) at hg
    rw [hxq, hxr] at hg
    exact hg hlt
  have g0 := hx_gap 0 1 (by decide)
  have g1 := hx_gap 1 2 (by decide)
  have g2 := hx_gap 2 3 (by decide)
  have g3 := hx_gap 3 4 (by decide)
  have g4 := hx_gap 4 5 (by decide)
  have g5 := hx_gap 5 6 (by decide)
  have g6 := hx_gap 6 7 (by decide)
  linarith

lemma seven_near_neighbors_ge_11_div_10 (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (p : ℝ²) (hp : p ∈ A)
    (hcard7 : ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card = 7) :
    ∀ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3),
      (11 : ℝ) / 10 ≤ dist p q := by
  classical
  let N : Finset ℝ² := (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
  intro q_star hq_star
  by_contra! hshort
  let dir : ℝ² → ℝ² := fun q => (dist p q)⁻¹ • (q - p)
  let ang : ℝ² → ℝ := fun q => (⟨(dir q) 0, (dir q) 1⟩ : ℂ).arg
  have hdir_norm : ∀ q ∈ N, ‖dir q‖ = 1 := by
    intro q hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
    have hd1 : 1 ≤ dist p q := hsep p hp q hqA hq_ne.symm
    have hd_pos : 0 < dist p q := lt_of_lt_of_le zero_lt_one hd1
    dsimp only [dir]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm q p,
      inv_mul_cancel₀ hd_pos.ne']
  have hinner_pair : ∀ q ∈ N, ∀ r ∈ N, q ≠ r → ⟪dir q, dir r⟫_ℝ ≤ 5 / 8 := by
    intro q hq r hr hqr
    obtain ⟨hq_er, hq_hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp hq_er
    obtain ⟨hr_er, hr_hi⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp hr_er
    exact dir_inner_le_five_eighths (hsep p hp q hqA hq_ne.symm) hq_hi.le
      (hsep p hp r hrA hr_ne.symm) hr_hi.le (hsep q hqA r hrA hqr)
  have hinner_short : ∀ r ∈ N, q_star ≠ r → ⟪dir q_star, dir r⟫_ℝ ≤ 608 / 1000 := by
    intro r hr hqr
    obtain ⟨hq_er, _⟩ := Finset.mem_filter.mp hq_star
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp hq_er
    obtain ⟨hr_er, hr_hi⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp hr_er
    exact dir_inner_le_608_of_short (hsep p hp q_star hqA hq_ne.symm) hshort.le
      (hsep p hp r hrA hr_ne.symm) hr_hi.le (hsep q_star hqA r hrA hqr)
  have hang_inj : Set.InjOn ang N := by
    intro q hq r hr heq
    by_contra hne
    have hc := OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff
      (hdir_norm q hq) (hdir_norm r hr) rfl rfl
    change ⟪dir q, dir r⟫_ℝ = Real.cos (ang q - ang r) at hc
    rw [heq, sub_self, Real.cos_zero] at hc
    linarith [hinner_pair q hq r hr hne]
  let θs : Finset ℝ := N.image ang
  have hθcard : θs.card = 7 := (Finset.card_image_of_injOn hang_inj).trans hcard7
  let L : List ℝ := θs.sort (· ≤ ·)
  have hLlen : L.length = 7 := by simpa [L, Finset.length_sort] using hθcard
  have hLle : L.Pairwise (· ≤ ·) := θs.pairwise_sort (· ≤ ·)
  have hLnodup : L.Nodup := θs.sort_nodup (· ≤ ·)
  let x : Fin 7 → ℝ := fun i => L[i.val]'(by omega)
  have hLmem : ∀ i : Fin 7, x i ∈ θs := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hLlt : ∀ (i j : Fin 7), i < j → x i < x j := by
    intro i j hij
    have hi : i.val < L.length := by omega
    have hj : j.val < L.length := by omega
    have hle' : x i ≤ x j := List.pairwise_iff_getElem.mp hLle i.val j.val hi hj hij
    have hne' : x i ≠ x j := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.mp hLnodup
      have := hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq
      have hval : i.val = j.val := congrArg (fun t : Fin L.length => t.val) this
      omega
    exact lt_of_le_of_ne hle' hne'
  have hq_star_θ : ang q_star ∈ θs := Finset.mem_image_of_mem ang hq_star
  have hq_star_L : ang q_star ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hq_star_θ
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hq_star_L
  obtain ⟨k0, hk0_ang⟩ : ∃ k0 : Fin 7, ang q_star = x k0 := ⟨⟨idx, by omega⟩, hidx_eq.symm⟩
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_gap_base : ∀ (i j : Fin 7), i < j → (895 : ℝ) / 1000 < x j - x i := by
    intro i j hij
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem i)
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem j)
    have hlt := hLlt i j hij
    have hqr : q ≠ r := fun h => by rw [← hxq, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm r hr)
      (hinner_pair q hq r hr hqr) (by norm_num) (by linarith) cos_895_gt).1
    change (ang q < ang r → 895 / 1000 < ang r - ang q) at hg
    rw [hxq, hxr] at hg
    exact hg hlt
  have hwrap_base : (895 : ℝ) / 1000 < (x 0 + 2 * Real.pi) - x 6 := by
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem 0)
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem 6)
    have hlt : x 0 < x 6 := hLlt 0 6 (by decide)
    have hqr : q ≠ r := fun h => by rw [← hxq, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm r hr)
      (hinner_pair q hq r hr hqr) (by norm_num) (by linarith) cos_895_gt).2
    change (ang q < ang r → 895 / 1000 < (ang q + 2 * Real.pi) - ang r) at hg
    rw [hxq, hxr] at hg
    exact hg hlt
  have hx_gap_short_left : ∀ (j : Fin 7), k0 < j → (917 : ℝ) / 1000 < x j - x k0 := by
    intro j hj
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem j)
    have hlt : x k0 < x j := hLlt k0 j hj
    have hqr : q_star ≠ r := fun h => by rw [← hk0_ang, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q_star hq_star) (hdir_norm r hr)
      (hinner_short r hr hqr) (by norm_num) (by linarith) cos_917_gt).1
    change (ang q_star < ang r → 917 / 1000 < ang r - ang q_star) at hg
    rw [hk0_ang, hxr] at hg
    exact hg hlt
  have hx_gap_short_right : ∀ (i : Fin 7), i < k0 → (917 : ℝ) / 1000 < x k0 - x i := by
    intro i hi
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem i)
    have hlt : x i < x k0 := hLlt i k0 hi
    have hqr : q_star ≠ q := fun h => by rw [← hxq, ← hk0_ang, h] at hlt; exact lt_irrefl _ hlt
    have hcomm_in : ⟪dir q, dir q_star⟫_ℝ ≤ 608 / 1000 := by
      rw [real_inner_comm]; exact hinner_short q hq hqr
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm q_star hq_star)
      hcomm_in (by norm_num) (by linarith) cos_917_gt).1
    change (ang q < ang q_star → 917 / 1000 < ang q_star - ang q) at hg
    rw [hxq, hk0_ang] at hg
    exact hg hlt
  have hwrap_short_0 : k0 = 0 → (917 : ℝ) / 1000 < (x 0 + 2 * Real.pi) - x 6 := by
    intro hk0
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem 6)
    have hlt : x 0 < x 6 := hLlt 0 6 (by decide)
    have hx0 : ang q_star = x 0 := by rwa [hk0] at hk0_ang
    have hqr : q_star ≠ r := fun h => by rw [← hx0, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q_star hq_star) (hdir_norm r hr)
      (hinner_short r hr hqr) (by norm_num) (by linarith) cos_917_gt).2
    change (ang q_star < ang r → 917 / 1000 < (ang q_star + 2 * Real.pi) - ang r) at hg
    rw [hx0, hxr] at hg
    exact hg hlt
  have hwrap_short_6 : k0 = 6 → (917 : ℝ) / 1000 < (x 0 + 2 * Real.pi) - x 6 := by
    intro hk6
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem 0)
    have hlt : x 0 < x 6 := hLlt 0 6 (by decide)
    have hx6 : ang q_star = x 6 := by rwa [hk6] at hk0_ang
    have hqr : q_star ≠ q := fun h => by rw [← hxq, ← hx6, h] at hlt; exact lt_irrefl _ hlt
    have hcomm_in : ⟪dir q, dir q_star⟫_ℝ ≤ 608 / 1000 := by
      rw [real_inner_comm]; exact hinner_short q hq hqr
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm q_star hq_star)
      hcomm_in (by norm_num) (by linarith) cos_917_gt).2
    change (ang q < ang q_star → 917 / 1000 < (ang q + 2 * Real.pi) - ang q_star) at hg
    rw [hxq, hx6] at hg
    exact hg hlt
  have g0 := hx_gap_base 0 1 (by decide)
  have g1 := hx_gap_base 1 2 (by decide)
  have g2 := hx_gap_base 2 3 (by decide)
  have g3 := hx_gap_base 3 4 (by decide)
  have g4 := hx_gap_base 4 5 (by decide)
  have g5 := hx_gap_base 5 6 (by decide)
  fin_cases k0
  · have s1 := hx_gap_short_left 1 (by decide)
    have s2 := hwrap_short_0 rfl
    linarith
  · have s1 := hx_gap_short_right 0 (by decide)
    have s2 := hx_gap_short_left 2 (by decide)
    linarith
  · have s1 := hx_gap_short_right 1 (by decide)
    have s2 := hx_gap_short_left 3 (by decide)
    linarith
  · have s1 := hx_gap_short_right 2 (by decide)
    have s2 := hx_gap_short_left 4 (by decide)
    linarith
  · have s1 := hx_gap_short_right 3 (by decide)
    have s2 := hx_gap_short_left 5 (by decide)
    linarith
  · have s1 := hx_gap_short_right 4 (by decide)
    have s2 := hx_gap_short_left 6 (by decide)
    linarith
  · have s1 := hx_gap_short_right 5 (by decide)
    have s2 := hwrap_short_6 rfl
    linarith

/- ### Part 4: Rectangular cap volume bound for `dist p q >= 11 / 10` -/

lemma far_neighbor_cap_volume_le {p q : ℝ²} (hd : (11 : ℝ) / 10 ≤ dist p q) :
    volume (Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p}) ≤
      ENNReal.ofReal (108 / 10000) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let d : ℝ := dist p q
  have hd_pos : 0 < d := by linarith
  let u : ℝ² := d⁻¹ • (q - p)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm q p,
      inv_mul_cancel₀ hd_pos.ne']
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  let rotInvLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun z => WithLp.toLp 2 ![u 0 * z 0 + u 1 * z 1, -u 1 * z 0 + u 0 * z 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let rotLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun y => WithLp.toLp 2 ![u 0 * y 0 - u 1 * y 1, u 1 * y 0 + u 0 * y 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let rotInv : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
    { rotInvLin with
      invFun := rotLin
      left_inv := fun z => by
        ext i; fin_cases i <;> simp [rotInvLin, rotLin]
        · linear_combination z 0 * hu_sq
        · linear_combination z 1 * hu_sq
      right_inv := fun y => by
        ext i; fin_cases i <;> simp [rotInvLin, rotLin]
        · linear_combination y 0 * hu_sq
        · linear_combination y 1 * hu_sq
      norm_map' := fun z => by
        change ‖rotInvLin z‖ = ‖z‖
        have hsq : ‖rotInvLin z‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [rotInvLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          linear_combination (z 0 ^ 2 + z 1 ^ 2) * hu_sq
        nlinarith [norm_nonneg (rotInvLin z), norm_nonneg z] }
  let fromEuc : ℝ² → ℝ × ℝ :=
    MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp ∘ rotInv ∘ (fun x : ℝ² => x - p)
  have hmp : MeasurePreserving fromEuc volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      ((PiLp.volume_preserving_ofLp (Fin 2)).comp
        (rotInv.measurePreserving.comp (measurePreserving_sub_right volume p)))
  let rect : Set (ℝ × ℝ) := Set.Icc (11 / 20 : ℝ) (58 / 100) ×ˢ Set.Icc (-18 / 100 : ℝ) (18 / 100)
  have hrect_meas : MeasurableSet rect := measurableSet_Icc.prod measurableSet_Icc
  have hsub : Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p} ⊆ fromEuc ⁻¹' rect := by
    intro x ⟨hxb, hxd⟩
    change fromEuc x ∈ rect
    have hnorm_lt : ‖x - p‖ < 1 / Real.sqrt 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hxb
    have hrot_norm : ‖rotInv (x - p)‖ = ‖x - p‖ := rotInv.norm_map (x - p)
    have hw_sq : (fromEuc x).1 ^ 2 + (fromEuc x).2 ^ 2 < 1 / 3 := by
      have h1 : (fromEuc x).1 ^ 2 + (fromEuc x).2 ^ 2 = ‖rotInv (x - p)‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        simp [fromEuc, Real.norm_eq_abs, sq_abs]
      have h13 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
      rw [h1, hrot_norm]
      nlinarith [norm_nonneg (x - p)]
    have hw1_lo : (11 : ℝ) / 20 ≤ (fromEuc x).1 := by
      have hdsq : dist x q ^ 2 ≤ dist x p ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]) hxd
      have hsplit : x - q = (x - p) - (q - p) := by abel
      rw [dist_eq_norm, dist_eq_norm, hsplit, norm_sub_sq_real] at hdsq
      have hqp_sq : ‖q - p‖ ^ 2 = d ^ 2 := by rw [← dist_eq_norm, dist_comm]
      have hinner_ge : d ^ 2 ≤ 2 * ⟪x - p, q - p⟫_ℝ := by linarith
      have hqp_eq : q - p = d • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [hqp_eq, inner_smul_right] at hinner_ge
      have hdot_ge : d / 2 ≤ ⟪x - p, u⟫_ℝ := by nlinarith
      have h_w1 : (fromEuc x).1 = ⟪x - p, u⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [fromEuc, rotInv, rotInvLin, dotProduct, Fin.sum_univ_two, mul_comm]
      linarith
    have hw1_hi : (fromEuc x).1 ≤ 58 / 100 := by
      have h1 : (fromEuc x).1 ^ 2 < (58 / 100 : ℝ) ^ 2 := by
        have : (1 / 3 : ℝ) < (58 / 100) ^ 2 := by norm_num
        nlinarith [sq_nonneg (fromEuc x).2]
      nlinarith
    have hw2_sq : (fromEuc x).2 ^ 2 ≤ (18 / 100 : ℝ) ^ 2 := by
      have h11 : (11 / 20 : ℝ) ^ 2 ≤ (fromEuc x).1 ^ 2 := by nlinarith
      nlinarith
    have hw2_abs : |(fromEuc x).2| ≤ 18 / 100 := by
      have h := Real.sqrt_le_sqrt hw2_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num)] at h
    have hw2_bds := abs_le.mp hw2_abs
    exact ⟨⟨hw1_lo, hw1_hi⟩, ⟨by linarith [hw2_bds.1], hw2_bds.2⟩⟩
  have hvol_rect : volume rect = ENNReal.ofReal (108 / 10000) := by
    dsimp only [rect]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  calc volume (Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p})
      ≤ volume (fromEuc ⁻¹' rect) := measure_mono hsub
    _ = volume rect := hmp.measure_preimage hrect_meas.nullMeasurableSet
    _ = ENNReal.ofReal (108 / 10000) := hvol_rect

end BigTurnFejesToth

lemma BigTurnFejesToth.hexagon_voronoi_bound : OMA.R_Erdos99_erdos_99_R3_H2_R1.H1 := by
  classical
  intro A hsep p hp
  let Nlt : Finset ℝ² := (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
  by_cases hle6 : Nlt.card ≤ 6
  · have hft := OMA.R_Erdos99_erdos_99_R3_H2_R1.fejes_toth_cap_voronoi_bound A hsep p hp
    have hcap_nonneg : 0 ≤ Real.pi / 18 - Real.sqrt 3 / 12 := by
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hs3_lt : Real.sqrt 3 < 174 / 100 := by
        have : (174 / 100 : ℝ) ^ 2 > 3 := by norm_num
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    have hc6 : (Nlt.card : ℝ) ≤ 6 := by exact_mod_cast hle6
    have hmul : (Nlt.card : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12) ≤
        6 * (Real.pi / 18 - Real.sqrt 3 / 12) :=
      mul_le_mul_of_nonneg_right hc6 hcap_nonneg
    change Real.pi / 3 - (Nlt.card : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12) ≤ _ at hft
    linarith
  · have hle7 : Nlt.card ≤ 7 := BigTurnFejesToth.near_degree_le_seven A hsep p hp
    have hcard7 : Nlt.card = 7 := by omega
    have hall_far : ∀ q ∈ Nlt, (11 : ℝ) / 10 ≤ dist p q :=
      BigTurnFejesToth.seven_near_neighbors_ge_11_div_10 A hsep p hp hcard7
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let B0 : Set ℝ² := Metric.ball p (1 / Real.sqrt 3)
    let Vp : Set ℝ² := B0 ∩ ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q}
    let cap : ℝ² → Set ℝ² := fun q => B0 ∩ {x : ℝ² | dist x q ≤ dist x p}
    have hcover : B0 ⊆ Vp ∪ ⋃ q ∈ Nlt, cap q := by
      intro x hxB
      by_cases hxV : x ∈ Vp
      · exact Or.inl hxV
      · right
        have hxp : dist x p < 1 / Real.sqrt 3 := Metric.mem_ball.mp hxB
        have hnot_all : ¬ ∀ q ∈ A.erase p, dist x p < dist x q := fun hall =>
          hxV ⟨hxB, Set.mem_iInter₂.mpr (fun q hq => hall q hq)⟩
        push Not at hnot_all
        obtain ⟨q, hq_er, hq_le⟩ := hnot_all
        have hpq_lt : dist p q < 2 / Real.sqrt 3 := by
          have htri : dist p q ≤ dist p x + dist x q := dist_triangle p x q
          rw [dist_comm p x] at htri
          have htwo : 1 / Real.sqrt 3 + 1 / Real.sqrt 3 = 2 / Real.sqrt 3 := by ring
          linarith
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hq_er, hpq_lt⟩) ⟨hxB, hq_le⟩
    have hVp_fin : volume Vp ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hB0_vol : volume B0 = ENNReal.ofReal (Real.pi / 3) := by
      rw [OMA.R_Erdos99_erdos_99_R3.planar_ball_volume (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 3)]
      congr 1
      have : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
      rw [this]; ring
    have hcap_le : ∀ q ∈ Nlt, volume (cap q) ≤ ENNReal.ofReal (108 / 10000) := fun q hq =>
      BigTurnFejesToth.far_neighbor_cap_volume_le (hall_far q hq)
    have hvol_le : ENNReal.ofReal (Real.pi / 3) ≤
        volume Vp + ENNReal.ofReal (7 * (108 / 10000 : ℝ)) := by
      calc ENNReal.ofReal (Real.pi / 3)
          = volume B0 := hB0_vol.symm
        _ ≤ volume (Vp ∪ ⋃ q ∈ Nlt, cap q) := measure_mono hcover
        _ ≤ volume Vp + volume (⋃ q ∈ Nlt, cap q) := measure_union_le _ _
        _ ≤ volume Vp + ∑ q ∈ Nlt, volume (cap q) := by
            gcongr; exact MeasureTheory.measure_biUnion_finset_le Nlt cap
        _ ≤ volume Vp + ∑ _q ∈ Nlt, ENNReal.ofReal (108 / 10000) := by
            gcongr with q hq; exact hcap_le q hq
        _ = volume Vp + ENNReal.ofReal (7 * (108 / 10000 : ℝ)) := by
            rw [Finset.sum_const, hcard7, nsmul_eq_mul]
            congr 1
            rw [Nat.cast_ofNat, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    have hrhs_fin : volume Vp + ENNReal.ofReal (7 * (108 / 10000 : ℝ)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hVp_fin, ENNReal.ofReal_ne_top⟩
    have htr := ENNReal.toReal_mono hrhs_fin hvol_le
    rw [ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add hVp_fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)] at htr
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hs3_lt : Real.sqrt 3 < 174 / 100 := by
      have : (174 / 100 : ℝ) ^ 2 > 3 := by norm_num
      nlinarith
    change Real.sqrt 3 / 2 ≤ (volume Vp).toReal
    linarith

-- ## Section 5b: Polygon triangulation, Voronoi cover, and rim angle construction

namespace BigTurnProof

open OMA.R_Erdos99_erdos_99_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Area upper bound for a positively oriented planar triangle `{p + s•a + t•b | s,t ≥ 0, s+t ≤ 1}`. -/
lemma triangle_volume_le (p a b : ℝ²) (hpos : 0 < a 0 * b 1 - a 1 * b 0) :
    volume {y : ℝ² | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ y = p + s • a + t • b} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (a 0 * b 1 - a 1 * b 0)) := by
  have ha_ne : a ≠ 0 := by
    intro h; rw [h] at hpos; simp at hpos
  let L : ℝ := ‖a‖
  have hL_pos : 0 < L := norm_pos_iff.mpr ha_ne
  let u : ℝ² := L⁻¹ • a
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h1 : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
    have h2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith
  let rotInvLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun z => WithLp.toLp 2 ![u 0 * z 0 + u 1 * z 1, -u 1 * z 0 + u 0 * z 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  let rotInv : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
    LinearIsometryEquiv.ofLinearIsometry
      { toLinearMap := rotInvLin
        norm_map' := fun z => by
          have hsq : ‖rotInvLin z‖ ^ 2 = ‖z‖ ^ 2 := by
            rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
              Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
              Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [rotInvLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
              Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            linear_combination (z 0 ^ 2 + z 1 ^ 2) * hu_sq
          nlinarith [norm_nonneg (rotInvLin z), norm_nonneg z] }
      { toFun := fun z => WithLp.toLp 2 ![u 0 * z 0 - u 1 * z 1, u 1 * z 0 + u 0 * z 1]
        map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
      (by ext z i; fin_cases i <;> simp [rotInvLin]
          · linear_combination z 0 * hu_sq
          · linear_combination z 1 * hu_sq)
      (by ext z i; fin_cases i <;> simp [rotInvLin]
          · linear_combination z 0 * hu_sq
          · linear_combination z 1 * hu_sq)
  let fromEuc : ℝ² → ℝ × ℝ :=
    MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp ∘ rotInv ∘ (fun x : ℝ² => x - p)
  have hmp : MeasurePreserving fromEuc volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      ((PiLp.volume_preserving_ofLp (Fin 2)).comp
        (rotInv.measurePreserving.comp (measurePreserving_sub_right volume p)))
  let bx : ℝ := u 0 * b 0 + u 1 * b 1
  let h : ℝ := -u 1 * b 0 + u 0 * b 1
  have hh_eq : h = (a 0 * b 1 - a 1 * b 0) / L := by
    dsimp only [h, u]
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hL_pos.ne']; ring
  have hh_pos : 0 < h := by rw [hh_eq]; exact div_pos hpos hL_pos
  have ha_dot : u 0 * a 0 + u 1 * a 1 = L := by
    have ha_sq : a 0 ^ 2 + a 1 ^ 2 = L ^ 2 := by
      dsimp only [L]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    dsimp only [u]; simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hL_pos.ne']; linarith
  have ha_orth : -u 1 * a 0 + u 0 * a 1 = 0 := by
    dsimp only [u]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  let T' : Set (ℝ × ℝ) :=
    {z : ℝ × ℝ | 0 ≤ z.2 ∧ z.2 ≤ h ∧ (bx / h) * z.2 ≤ z.1 ∧ z.1 ≤ L + ((bx - L) / h) * z.2}
  have hT'_meas : MeasurableSet T' := by
    have h1 : MeasurableSet {z : ℝ × ℝ | (0 : ℝ) ≤ z.2} := measurableSet_le measurable_const measurable_snd
    have h2 : MeasurableSet {z : ℝ × ℝ | z.2 ≤ h} := measurableSet_le measurable_snd measurable_const
    have h3 : MeasurableSet {z : ℝ × ℝ | (bx / h) * z.2 ≤ z.1} :=
      measurableSet_le (measurable_const.mul measurable_snd) measurable_fst
    have h4 : MeasurableSet {z : ℝ × ℝ | z.1 ≤ L + ((bx - L) / h) * z.2} :=
      measurableSet_le measurable_fst (measurable_const.add (measurable_const.mul measurable_snd))
    exact h1.inter (h2.inter (h3.inter h4))
  have hsub : {y : ℝ² | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ y = p + s • a + t • b} ⊆
      fromEuc ⁻¹' T' := by
    rintro y ⟨s, t, hs, ht, hst, rfl⟩
    change fromEuc (p + s • a + t • b) ∈ T'
    have hdiff : p + s • a + t • b - p = s • a + t • b := by abel
    have hf1 : (fromEuc (p + s • a + t • b)).1 = s * L + t * bx := by
      simp only [fromEuc, Function.comp_apply, MeasurableEquiv.finTwoArrow_apply, hdiff]
      change u 0 * (s • a + t • b) 0 + u 1 * (s • a + t • b) 1 = s * L + t * bx
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination s * ha_dot
    have hf2 : (fromEuc (p + s • a + t • b)).2 = t * h := by
      simp only [fromEuc, Function.comp_apply, MeasurableEquiv.finTwoArrow_apply, hdiff]
      change -u 1 * (s • a + t • b) 0 + u 0 * (s • a + t • b) 1 = t * h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination s * ha_orth
    change (0 : ℝ) ≤ (fromEuc (p + s • a + t • b)).2 ∧ (fromEuc (p + s • a + t • b)).2 ≤ h ∧
      (bx / h) * (fromEuc (p + s • a + t • b)).2 ≤ (fromEuc (p + s • a + t • b)).1 ∧
      (fromEuc (p + s • a + t • b)).1 ≤ L + ((bx - L) / h) * (fromEuc (p + s • a + t • b)).2
    rw [hf1, hf2]
    refine ⟨mul_nonneg ht hh_pos.le, by nlinarith, ?_, ?_⟩
    · have : bx / h * (t * h) = t * bx := by field_simp [hh_pos.ne']
      rw [this]; nlinarith
    · have : L + (bx - L) / h * (t * h) = (1 - t) * L + t * bx := by field_simp [hh_pos.ne']; ring
      rw [this]; nlinarith
  have hvol_T' : volume T' = ENNReal.ofReal ((1 / 2 : ℝ) * (a 0 * b 1 - a 1 * b 0)) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT'_meas]
    have hslice : ∀ y : ℝ, volume ((fun x => (x, y)) ⁻¹' T') =
        (Set.Icc (0 : ℝ) h).indicator (fun y => ENNReal.ofReal (L * (1 - y / h))) y := by
      intro y
      by_cases hy : y ∈ Set.Icc (0 : ℝ) h
      · rw [Set.indicator_of_mem hy]
        have hpre : (fun x => (x, y)) ⁻¹' T' = Set.Icc ((bx / h) * y) (L + ((bx - L) / h) * y) := by
          ext x; simp only [Set.mem_preimage, T', Set.mem_ofPred_eq, Set.mem_Icc]
          exact ⟨fun ⟨_, _, h3, h4⟩ => ⟨h3, h4⟩, fun ⟨h3, h4⟩ => ⟨hy.1, hy.2, h3, h4⟩⟩
        rw [hpre, Real.volume_Icc]
        congr 1; field_simp [hh_pos.ne']; ring
      · rw [Set.indicator_of_notMem hy]
        have hpre : (fun x => (x, y)) ⁻¹' T' = ∅ := by
          ext x; simp only [Set.mem_preimage, T', Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, _, _⟩; exact hy ⟨h1, h2⟩
        rw [hpre, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc]
    have hrestrict : volume.restrict (Set.Icc (0 : ℝ) h) = volume.restrict (Set.Ioc (0 : ℝ) h) :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
    rw [hrestrict]
    have hcont : Continuous (fun y : ℝ => L * (1 - y / h)) :=
      continuous_const.mul (continuous_const.sub (continuous_id.div_const h))
    have hint : IntegrableOn (fun y : ℝ => L * (1 - y / h)) (Set.Ioc 0 h) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hh_pos.le).mp
        (hcont.intervalIntegrable (μ := volume) 0 h)
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) h)] fun y : ℝ => L * (1 - y / h) := by
      change ∀ᵐ y ∂volume.restrict (Set.Ioc (0 : ℝ) h), 0 ≤ L * (1 - y / h)
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun y hy => mul_nonneg hL_pos.le (sub_nonneg.mpr ((div_le_one hh_pos).mpr hy.2))
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le hh_pos.le]
    have hftc : ∫ y in (0 : ℝ)..h, L * (1 - y / h) = (1 / 2 : ℝ) * (a 0 * b 1 - a 1 * b 0) := by
      have hd : ∀ y ∈ Set.uIcc (0 : ℝ) h,
          HasDerivAt (fun z => L * (z - z ^ 2 / (2 * h))) (L * (1 - y / h)) y := fun y _ => by
        have h1 := ((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const (2 * h))).const_mul L
        have hder : L * (1 - ↑(2 : ℕ) * y ^ (2 - 1) / (2 * h)) = L * (1 - y / h) := by
          rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
          field_simp [hh_pos.ne']
        rwa [hder] at h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (μ := volume) 0 h)]
      rw [hh_eq]; field_simp [hL_pos.ne', hpos.ne']; ring
    rw [hftc]
  calc volume {y : ℝ² | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ y = p + s • a + t • b}
      ≤ volume (fromEuc ⁻¹' T') := measure_mono hsub
    _ = volume T' := hmp.measure_preimage hT'_meas.nullMeasurableSet
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * (a 0 * b 1 - a 1 * b 0)) := hvol_T'

/-- Every point in the half-space intersection of a strictly convex CCW cycle lies in one of the
fan triangles `Δ(c 0, c j, c (j+1))` for `1 ≤ j ≤ m - 2`. -/
lemma poly_triangulation (c : ℕ → ℝ²) (m : ℕ) (hm3 : 3 ≤ m)
    (hper : ∀ i, c (i + m) = c i)
    (hstrict : ∀ i < m, ∀ j < m, j ≠ i → j ≠ (i + 1) % m →
      0 < (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) - (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (y : ℝ²)
    (hy : ∀ i < m, 0 ≤ (c (i + 1) 0 - c i 0) * (y 1 - c i 1) - (c (i + 1) 1 - c i 1) * (y 0 - c i 0)) :
    ∃ j ∈ Finset.Ico 1 (m - 1), ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
      y = c 0 + s • (c j - c 0) + t • (c (j + 1) - c 0) := by
  let cr : ℝ² → ℝ² → ℝ := fun u v => u 0 * v 1 - u 1 * v 0
  let S : Finset ℕ := (Finset.Ico 1 (m - 1)).filter (fun k => 0 ≤ cr (c k - c 0) (y - c 0))
  have h1_mem : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
    simpa [cr] using hy 0 (by omega)
  have hSne : S.Nonempty := ⟨1, h1_mem⟩
  let j : ℕ := S.max' hSne
  have hj_mem : j ∈ S := Finset.max'_mem S hSne
  have hj_ico : j ∈ Finset.Ico 1 (m - 1) := (Finset.mem_filter.mp hj_mem).1
  have hj_lo : 1 ≤ j := (Finset.mem_Ico.mp hj_ico).1
  have hj_hi : j < m - 1 := (Finset.mem_Ico.mp hj_ico).2
  have hcr_j : 0 ≤ cr (c j - c 0) (y - c 0) := (Finset.mem_filter.mp hj_mem).2
  have hcr_j1 : cr (c (j + 1) - c 0) (y - c 0) ≤ 0 := by
    by_cases hlast : j + 1 = m - 1
    · have hcm : c m = c 0 := by simpa using hper 0
      have hm1 : (m - 1) + 1 = m := by omega
      have hlast_hy := hy (m - 1) (by omega)
      rw [hm1, hcm] at hlast_hy
      rw [hlast]
      dsimp only [cr]; simp only [PiLp.sub_apply]; linarith
    · have hlt : j + 1 < m - 1 := by omega
      have hnot : j + 1 ∉ S := fun h => by
        have := Finset.le_max' S (j + 1) h; omega
      have hmem_ico : j + 1 ∈ Finset.Ico 1 (m - 1) := Finset.mem_Ico.mpr ⟨by omega, hlt⟩
      have hneg : ¬ 0 ≤ cr (c (j + 1) - c 0) (y - c 0) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨hmem_ico, h⟩)
      linarith
  have hcr_edge : 0 ≤ cr (c (j + 1) - c j) (y - c j) := by
    simpa [cr] using hy j (by omega)
  have hdet_pos : 0 < cr (c j - c 0) (c (j + 1) - c 0) := by
    have h0_ne1 : 0 ≠ j := by omega
    have h0_ne2 : 0 ≠ (j + 1) % m := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hst := hstrict j (by omega) 0 (by omega) h0_ne1 h0_ne2
    have hid : cr (c j - c 0) (c (j + 1) - c 0) =
        (c (j + 1) 0 - c j 0) * (c 0 1 - c j 1) - (c (j + 1) 1 - c j 1) * (c 0 0 - c j 0) := by
      dsimp only [cr]; simp only [PiLp.sub_apply]; ring
    linarith
  let det : ℝ := cr (c j - c 0) (c (j + 1) - c 0)
  have hdet_ne : det ≠ 0 := hdet_pos.ne'
  let s : ℝ := -cr (c (j + 1) - c 0) (y - c 0) / det
  let t : ℝ := cr (c j - c 0) (y - c 0) / det
  refine ⟨j, hj_ico, s, t, div_nonneg (by linarith) hdet_pos.le,
    div_nonneg hcr_j hdet_pos.le, ?_, ?_⟩
  · have hsum : 1 - (s + t) = cr (c (j + 1) - c j) (y - c j) / det := by
      rw [eq_div_iff hdet_ne]
      dsimp only [s, t]
      rw [sub_mul, one_mul, add_mul, div_mul_cancel₀ _ hdet_ne, div_mul_cancel₀ _ hdet_ne]
      dsimp only [det, cr]; simp only [PiLp.sub_apply]; ring
    have hnn : 0 ≤ cr (c (j + 1) - c j) (y - c j) / det := div_nonneg hcr_edge hdet_pos.le
    linarith
  · ext idx; fin_cases idx
    · change y 0 = (c 0 + s • (c j - c 0) + t • (c (j + 1) - c 0)) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      apply mul_right_cancel₀ hdet_ne
      dsimp only [s, t]
      rw [add_mul, add_mul, mul_right_comm _ (c j 0 - c 0 0) det, div_mul_cancel₀ _ hdet_ne,
        mul_right_comm _ (c (j + 1) 0 - c 0 0) det, div_mul_cancel₀ _ hdet_ne]
      dsimp only [det, cr]; simp only [PiLp.sub_apply]; ring
    · change y 1 = (c 0 + s • (c j - c 0) + t • (c (j + 1) - c 0)) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      apply mul_right_cancel₀ hdet_ne
      dsimp only [s, t]
      rw [add_mul, add_mul, mul_right_comm _ (c j 1 - c 0 1) det, div_mul_cancel₀ _ hdet_ne,
        mul_right_comm _ (c (j + 1) 1 - c 0 1) det, div_mul_cancel₀ _ hdet_ne]
      dsimp only [det, cr]; simp only [PiLp.sub_apply]; ring

/-- `polyArea c m` equals the sum of areas of the fan triangles `Δ(c 0, c j, c (j+1))` for `1 ≤ j ≤ m - 2`. -/
lemma polyArea_eq_sum_triangles (c : ℕ → ℝ²) (m : ℕ) (hm3 : 3 ≤ m)
    (hper : ∀ i, c (i + m) = c i) :
    polyArea c m = (1 / 2 : ℝ) * ∑ j ∈ Finset.Ico 1 (m - 1),
      ((c j 0 - c 0 0) * (c (j + 1) 1 - c 0 1) - (c j 1 - c 0 1) * (c (j + 1) 0 - c 0 0)) := by
  unfold polyArea
  congr 1
  have htel : ∑ i ∈ Finset.range m, (c 0 0 * c (i + 1) 1 - c 0 1 * c (i + 1) 0) =
      ∑ i ∈ Finset.range m, (c 0 0 * c i 1 - c 0 1 * c i 0) := by
    have hcm : c m = c 0 := by simpa using hper 0
    have h1 := Finset.sum_range_succ (fun i => c 0 0 * c i 1 - c 0 1 * c i 0) m
    have h2 := Finset.sum_range_succ' (fun i => c 0 0 * c i 1 - c 0 1 * c i 0) m
    rw [hcm] at h1; linarith
  have hshift : ∑ i ∈ Finset.range m, (c i 0 * c (i + 1) 1 - c i 1 * c (i + 1) 0) =
      ∑ i ∈ Finset.range m,
        ((c i 0 - c 0 0) * (c (i + 1) 1 - c 0 1) - (c i 1 - c 0 1) * (c (i + 1) 0 - c 0 0)) := by
    have hexp : ∀ i, (c i 0 - c 0 0) * (c (i + 1) 1 - c 0 1) - (c i 1 - c 0 1) * (c (i + 1) 0 - c 0 0) =
        (c i 0 * c (i + 1) 1 - c i 1 * c (i + 1) 0) -
        (c 0 0 * c (i + 1) 1 - c 0 1 * c (i + 1) 0) +
        (c 0 0 * c i 1 - c 0 1 * c i 0) := fun i => by ring
    have hsum_eq : ∑ i ∈ Finset.range m,
        ((c i 0 - c 0 0) * (c (i + 1) 1 - c 0 1) - (c i 1 - c 0 1) * (c (i + 1) 0 - c 0 0)) =
        (∑ i ∈ Finset.range m, (c i 0 * c (i + 1) 1 - c i 1 * c (i + 1) 0) -
         ∑ i ∈ Finset.range m, (c 0 0 * c (i + 1) 1 - c 0 1 * c (i + 1) 0)) +
        ∑ i ∈ Finset.range m, (c 0 0 * c i 1 - c 0 1 * c i 0) := by
      simp_rw [hexp]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  rw [hshift]
  -- Drop i = 0 and i = m - 1 (both contribute 0)
  have hsplit : Finset.range m = insert 0 (insert (m - 1) (Finset.Ico 1 (m - 1))) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
  have hz0 : (c 0 0 - c 0 0) * (c (0 + 1) 1 - c 0 1) - (c 0 1 - c 0 1) * (c (0 + 1) 0 - c 0 0) = 0 := by ring
  have hzm : (c (m - 1) 0 - c 0 0) * (c (m - 1 + 1) 1 - c 0 1) -
      (c (m - 1) 1 - c 0 1) * (c (m - 1 + 1) 0 - c 0 0) = 0 := by
    have hcm : c (m - 1 + 1) = c 0 := by rw [show m - 1 + 1 = m by omega]; simpa using hper 0
    rw [hcm]; ring
  rw [hz0, hzm, zero_add, zero_add]

/-- Coarse Steiner-type volume upper bound: the union of radius-`1/√3` balls around `A` has volume
at most `polyArea c m + 4 * π * m`. -/
lemma voronoi_union_volume_le_polyArea_add (A : Finset ℝ²) (c : ℕ → ℝ²) (m : ℕ) (hm3 : 3 ≤ m)
    (hper : ∀ i, c (i + m) = c i)
    (hcinj : ∀ i < m, ∀ j < m, c i = c j → i = j)
    (hcA : ∀ i, c i ∈ A)
    (hcedge : ∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
      0 < (c (i + 1) 0 - c i 0) * (r 1 - c i 1) - (c (i + 1) 1 - c i 1) * (r 0 - c i 0))
    (α : ℕ → ℝ) (hα_edge : ∀ i, c (i + 1) - c i = tVec (α i)) :
    (volume (⋃ p ∈ A, Metric.ball p (1 / Real.sqrt 3))).toReal ≤
      polyArea c m + 4 * Real.pi * (m : ℝ) := by
  classical
  have hcmod : ∀ n, c n = c (n % m) := by
    have key : ∀ t s, c (s + t * m) = c s := by
      intro t; induction t with
      | zero => intro s; simp
      | succ t ih => intro s; rw [show s + (t + 1) * m = (s + t * m) + m by ring, hper, ih]
    intro n; have h := key (n / m) (n % m); rw [Nat.mod_add_div'] at h; exact h
  have hcross_eq : ∀ i (z : ℝ²),
      (c (i + 1) 0 - c i 0) * (z 1 - c i 1) - (c (i + 1) 1 - c i 1) * (z 0 - c i 0) =
      -⟪z - c i, uVec (α i)⟫_ℝ := fun i z => by
    have he := hα_edge i
    have hx : c (i + 1) 0 - c i 0 = -Real.sin (α i) := by
      have := congrArg (fun v : ℝ² => v 0) he; simpa [tVec] using this
    have hy : c (i + 1) 1 - c i 1 = Real.cos (α i) := by
      have := congrArg (fun v : ℝ² => v 1) he; simpa [tVec] using this
    rw [inner_uVec, PiLp.sub_apply, PiLp.sub_apply, hx, hy]; ring
  have hstrict : ∀ i < m, ∀ j < m, j ≠ i → j ≠ (i + 1) % m →
      0 < (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) - (c (i + 1) 1 - c i 1) * (c j 0 - c i 0) := by
    intro i hi j hj hji hji1
    refine (hcedge i).2 (c j) (hcA j) (fun h => hji (hcinj j hj i hi h)) (fun h => ?_)
    rw [hcmod (i + 1)] at h
    exact hji1 (hcinj j hj ((i + 1) % m) (Nat.mod_lt _ (by omega)) h)
  have hA_in_P : ∀ p ∈ A, ∀ i < m, ⟪p - c i, uVec (α i)⟫_ℝ ≤ 0 := by
    intro p hp i _
    by_cases h1 : p = c i
    · rw [h1, sub_self, inner_zero_left]
    · by_cases h2 : p = c (i + 1)
      · have := hcross_eq i (c (i + 1))
        rw [h2]; linarith
      · have hpos := (hcedge i).2 p hp h1 h2
        linarith [hcross_eq i p]
  let tri : ℕ → Set ℝ² := fun j =>
    {y : ℝ² | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ y = c 0 + s • (c j - c 0) + t • (c (j + 1) - c 0)}
  have hcover : (⋃ p ∈ A, Metric.ball p (1 / Real.sqrt 3)) ⊆
      (⋃ j ∈ Finset.Ico 1 (m - 1), tri j) ∪ (⋃ i ∈ Finset.range m, Metric.ball (c i) 2) := by
    intro x hx
    obtain ⟨p, hpA, hxp⟩ := Set.mem_iUnion₂.mp hx
    have hxp_lt : dist x p < 1 / Real.sqrt 3 := Metric.mem_ball.mp hxp
    have h1s3_lt : 1 / Real.sqrt 3 < (1 : ℝ) := by
      have hs3_gt : (1 : ℝ) < Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact (div_lt_one (by linarith)).mpr hs3_gt
    by_cases hxP : ∀ i < m, ⟪x - c i, uVec (α i)⟫_ℝ ≤ 0
    · left
      have hxcr : ∀ i < m, 0 ≤ (c (i + 1) 0 - c i 0) * (x 1 - c i 1) - (c (i + 1) 1 - c i 1) * (x 0 - c i 0) :=
        fun i hi => by linarith [hcross_eq i x, hxP i hi]
      obtain ⟨j, hj, s, t, hs, ht, hst, hxeq⟩ := poly_triangulation c m hm3 hper hstrict x hxcr
      exact Set.mem_biUnion hj ⟨s, t, hs, ht, hst, hxeq⟩
    · right
      push Not at hxP
      let B : Finset ℕ := (Finset.range m).filter (fun i => 0 < ⟪x - c i, uVec (α i)⟫_ℝ)
      have hBne : B.Nonempty := by
        obtain ⟨i, hi, hpos⟩ := hxP
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hpos⟩⟩
      let τ : ℕ → ℝ := fun i => (-⟪p - c i, uVec (α i)⟫_ℝ) / ⟪x - p, uVec (α i)⟫_ℝ
      obtain ⟨i₀, hi₀B, hi₀_min⟩ := Finset.exists_min_image B τ hBne
      have hi₀_lt : i₀ < m := Finset.mem_range.mp (Finset.mem_filter.mp hi₀B).1
      have hxp_pos : ∀ i ∈ B, 0 < ⟪x - p, uVec (α i)⟫_ℝ := fun i hi => by
        have h1 := (Finset.mem_filter.mp hi).2
        have h2 := hA_in_P p hpA i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        have hsub : x - p = (x - c i) - (p - c i) := by abel
        rw [hsub, inner_sub_left]; linarith
      let t : ℝ := τ i₀
      have ht_nn : 0 ≤ t := div_nonneg (by linarith [hA_in_P p hpA i₀ hi₀_lt]) (hxp_pos i₀ hi₀B).le
      have ht_lt1 : t < 1 := by
        dsimp only [t, τ]
        rw [div_lt_one (hxp_pos i₀ hi₀B)]
        have h1 := (Finset.mem_filter.mp hi₀B).2
        have hsub : x - p = (x - c i₀) - (p - c i₀) := by abel
        have hdot : ⟪x - p, uVec (α i₀)⟫_ℝ = ⟪x - c i₀, uVec (α i₀)⟫_ℝ - ⟪p - c i₀, uVec (α i₀)⟫_ℝ := by
          rw [hsub, inner_sub_left]
        linarith
      let y : ℝ² := p + t • (x - p)
      have hy_in_P : ∀ i < m, ⟪y - c i, uVec (α i)⟫_ℝ ≤ 0 := by
        intro i hi
        have hsub : y - c i = (p - c i) + t • (x - p) := by dsimp only [y]; abel
        rw [hsub, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        by_cases hiB : i ∈ B
        · have hle : t ≤ τ i := hi₀_min i hiB
          have hmul := mul_le_mul_of_nonneg_right hle (hxp_pos i hiB).le
          dsimp only [τ] at hmul
          rw [div_mul_cancel₀ _ (hxp_pos i hiB).ne'] at hmul
          linarith
        · have hle_x : ⟪x - c i, uVec (α i)⟫_ℝ ≤ 0 := by
            by_contra hgt; push Not at hgt
            exact hiB (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hgt⟩)
          have hle_p := hA_in_P p hpA i hi
          have hsub2 : x - p = (x - c i) - (p - c i) := by abel
          have hdot2 : ⟪x - p, uVec (α i)⟫_ℝ = ⟪x - c i, uVec (α i)⟫_ℝ - ⟪p - c i, uVec (α i)⟫_ℝ := by
            rw [hsub2, inner_sub_left]
          rw [hdot2]
          nlinarith
      have hy_zero : ⟪y - c i₀, uVec (α i₀)⟫_ℝ = 0 := by
        have hsub : y - c i₀ = (p - c i₀) + t • (x - p) := by dsimp only [y]; abel
        rw [hsub, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        dsimp only [t, τ]
        rw [div_mul_cancel₀ _ (hxp_pos i₀ hi₀B).ne']; ring
      have hycr : ∀ i < m, 0 ≤ (c (i + 1) 0 - c i 0) * (y 1 - c i 1) - (c (i + 1) 1 - c i 1) * (y 0 - c i 0) :=
        fun i hi => by linarith [hcross_eq i y, hy_in_P i hi]
      obtain ⟨j, hj, s, u, hs, hu, hsu, hyeq⟩ := poly_triangulation c m hm3 hper hstrict y hycr
      have hy_comb : y - c i₀ = (1 - s - u) • (c 0 - c i₀) + s • (c j - c i₀) + u • (c (j + 1) - c i₀) := by
        rw [hyeq]; module
      have hdot_le : ∀ q ∈ A, ⟪q - c i₀, uVec (α i₀)⟫_ℝ ≤ 0 := fun q hq => hA_in_P q hq i₀ hi₀_lt
      have hterm_le : ∀ w : ℝ, ∀ q ∈ A, 0 ≤ w → w * ⟪q - c i₀, uVec (α i₀)⟫_ℝ ≤ 0 :=
        fun w q hq hw => mul_nonpos_of_nonneg_of_nonpos hw (hdot_le q hq)
      have hdot_sum : (1 - s - u) * ⟪c 0 - c i₀, uVec (α i₀)⟫_ℝ +
          s * ⟪c j - c i₀, uVec (α i₀)⟫_ℝ + u * ⟪c (j + 1) - c i₀, uVec (α i₀)⟫_ℝ = 0 := by
        have := hy_zero
        rw [hy_comb, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left] at this
        simpa using this
      have hw0 : (1 - s - u) * ⟪c 0 - c i₀, uVec (α i₀)⟫_ℝ = 0 := by
        linarith [hterm_le (1 - s - u) (c 0) (hcA 0) (by linarith),
          hterm_le s (c j) (hcA j) hs, hterm_le u (c (j + 1)) (hcA (j + 1)) hu]
      have hw1 : s * ⟪c j - c i₀, uVec (α i₀)⟫_ℝ = 0 := by
        linarith [hterm_le (1 - s - u) (c 0) (hcA 0) (by linarith),
          hterm_le s (c j) (hcA j) hs, hterm_le u (c (j + 1)) (hcA (j + 1)) hu]
      have hw2 : u * ⟪c (j + 1) - c i₀, uVec (α i₀)⟫_ℝ = 0 := by
        linarith [hterm_le (1 - s - u) (c 0) (hcA 0) (by linarith),
          hterm_le s (c j) (hcA j) hs, hterm_le u (c (j + 1)) (hcA (j + 1)) hu]
      have hnorm_term : ∀ w : ℝ, ∀ q ∈ A, 0 ≤ w → w * ⟪q - c i₀, uVec (α i₀)⟫_ℝ = 0 →
          ‖w • (q - c i₀)‖ ≤ w := by
        intro w q hq hw hzw
        rcases mul_eq_zero.mp hzw with rfl | hzq
        · simp
        · have hq_end : q = c i₀ ∨ q = c (i₀ + 1) := by
            by_contra hne; push Not at hne
            have hpos := (hcedge i₀).2 q hq hne.1 hne.2
            linarith [hcross_eq i₀ q]
          rw [norm_smul, Real.norm_of_nonneg hw]
          rcases hq_end with rfl | rfl
          · simp [hw]
          · rw [← dist_eq_norm, dist_comm, (hcedge i₀).1, mul_one]
      have hdist_y : dist y (c i₀) ≤ 1 := by
        rw [dist_eq_norm, hy_comb]
        calc ‖(1 - s - u) • (c 0 - c i₀) + s • (c j - c i₀) + u • (c (j + 1) - c i₀)‖
            ≤ ‖(1 - s - u) • (c 0 - c i₀) + s • (c j - c i₀)‖ + ‖u • (c (j + 1) - c i₀)‖ := norm_add_le _ _
          _ ≤ ‖(1 - s - u) • (c 0 - c i₀)‖ + ‖s • (c j - c i₀)‖ + ‖u • (c (j + 1) - c i₀)‖ := by
              linarith [norm_add_le ((1 - s - u) • (c 0 - c i₀)) (s • (c j - c i₀))]
          _ ≤ (1 - s - u) + s + u := by
              linarith [hnorm_term (1 - s - u) (c 0) (hcA 0) (by linarith) hw0,
                hnorm_term s (c j) (hcA j) hs hw1,
                hnorm_term u (c (j + 1)) (hcA (j + 1)) hu hw2]
          _ = 1 := by ring
      have hdist_xy : dist x y < 1 := by
        have hsub : x - y = (1 - t) • (x - p) := by dsimp only [y]; module
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
        nlinarith [dist_nonneg (x := x) (y := p)]
      have hdist_x : dist x (c i₀) < 2 := by
        linarith [dist_triangle x y (c i₀)]
      exact Set.mem_biUnion (Finset.mem_range.mpr hi₀_lt) (Metric.mem_ball.mpr hdist_x)
  -- Measure subadditivity on the cover
  have hdet_pos_j : ∀ j ∈ Finset.Ico 1 (m - 1),
      0 < (c j 0 - c 0 0) * (c (j + 1) 1 - c 0 1) - (c j 1 - c 0 1) * (c (j + 1) 0 - c 0 0) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    have hst := hstrict j (by omega) 0 (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have hid : (c j 0 - c 0 0) * (c (j + 1) 1 - c 0 1) - (c j 1 - c 0 1) * (c (j + 1) 0 - c 0 0) =
        (c (j + 1) 0 - c j 0) * (c 0 1 - c j 1) - (c (j + 1) 1 - c j 1) * (c 0 0 - c j 0) := by ring
    linarith
  have harea_nn : 0 ≤ polyArea c m := by
    rw [polyArea_eq_sum_triangles c m hm3 hper]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j hj => (hdet_pos_j j hj).le)
  have hvol_tri : volume (⋃ j ∈ Finset.Ico 1 (m - 1), tri j) ≤ ENNReal.ofReal (polyArea c m) := by
    calc volume (⋃ j ∈ Finset.Ico 1 (m - 1), tri j)
        ≤ ∑ j ∈ Finset.Ico 1 (m - 1), volume (tri j) := MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.Ico 1 (m - 1), ENNReal.ofReal
            ((1 / 2 : ℝ) * ((c j 0 - c 0 0) * (c (j + 1) 1 - c 0 1) - (c j 1 - c 0 1) * (c (j + 1) 0 - c 0 0))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact triangle_volume_le (c 0) (c j - c 0) (c (j + 1) - c 0) (by simpa using hdet_pos_j j hj)
      _ = ENNReal.ofReal (∑ j ∈ Finset.Ico 1 (m - 1),
            (1 / 2 : ℝ) * ((c j 0 - c 0 0) * (c (j + 1) 1 - c 0 1) - (c j 1 - c 0 1) * (c (j + 1) 0 - c 0 0))) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun j hj => mul_nonneg (by norm_num) (hdet_pos_j j hj).le)]
      _ = ENNReal.ofReal (polyArea c m) := by
          rw [← Finset.mul_sum, ← polyArea_eq_sum_triangles c m hm3 hper]
  have hvol_balls : volume (⋃ i ∈ Finset.range m, Metric.ball (c i) 2) ≤
      ENNReal.ofReal (4 * Real.pi * (m : ℝ)) := by
    calc volume (⋃ i ∈ Finset.range m, Metric.ball (c i) 2)
        ≤ ∑ i ∈ Finset.range m, volume (Metric.ball (c i) 2) := MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ _i ∈ Finset.range m, ENNReal.ofReal (4 * Real.pi) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [OMA.R_Erdos99_erdos_99_R3.planar_ball_volume (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
      _ = ENNReal.ofReal (4 * Real.pi * (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
          congr 1; ring
  have hvol_total : volume (⋃ p ∈ A, Metric.ball p (1 / Real.sqrt 3)) ≤
      ENNReal.ofReal (polyArea c m + 4 * Real.pi * (m : ℝ)) := by
    calc volume (⋃ p ∈ A, Metric.ball p (1 / Real.sqrt 3))
        ≤ volume ((⋃ j ∈ Finset.Ico 1 (m - 1), tri j) ∪ (⋃ i ∈ Finset.range m, Metric.ball (c i) 2)) :=
          measure_mono hcover
      _ ≤ volume (⋃ j ∈ Finset.Ico 1 (m - 1), tri j) + volume (⋃ i ∈ Finset.range m, Metric.ball (c i) 2) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (polyArea c m) + ENNReal.ofReal (4 * Real.pi * (m : ℝ)) :=
          add_le_add hvol_tri hvol_balls
      _ = ENNReal.ofReal (polyArea c m + 4 * Real.pi * (m : ℝ)) :=
          (ENNReal.ofReal_add harea_nn (by positivity)).symm
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_total
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr


lemma rim_cycle_with_turn (A V : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (hVne : V.Nonempty)
    (htwo : ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card)
    (v a b : ℝ²) (hvV : v ∈ V) (haV : a ∈ V) (hbV : b ∈ V)
    (hab : a ≠ b) (hva : dist v a = 1) (hvb : dist v b = 1) :
    ∃ (m : ℕ) (c : ℕ → ℝ²) (α : ℕ → ℝ) (k₀ : ℕ),
      3 ≤ m ∧ (∀ i, c (i + m) = c i) ∧
      (∀ i < m, ∀ j < m, c i = c j → i = j) ∧
      (∀ i, c i ∈ A) ∧
      (∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
        0 < (c (i + 1) 0 - c i 0) * (r 1 - c i 1) - (c (i + 1) 1 - c i 1) * (r 0 - c i 0)) ∧
      (∀ i, 0 < α (i + 1) - α i ∧ α (i + 1) - α i < Real.pi) ∧
      α m = α 0 + 2 * Real.pi ∧
      (∀ i, α (i + m) = α i + 2 * Real.pi) ∧
      (∀ i, c (i + 1) - c i = tVec (α i)) ∧
      (∀ i j, 0 ≤ (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) -
        (c (i + 1) 1 - c i 1) * (c j 0 - c i 0)) ∧
      k₀ < m ∧ ⟪v - a, b - v⟫_ℝ = Real.cos (α (k₀ + 1) - α k₀) := by
  classical
  obtain ⟨hV3, c, hcper, hcinj, hcimg, hcedge⟩ := rim_cycle_V A V hV hsep hD hVne htwo
  have hVA : V ⊆ A := fun x hx => ((hV x).mp hx).1
  have hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²) := fun v hv => ((hV v).mp hv).2
  let m : ℕ := V.card
  have hm_pos : 0 < m := by omega
  have hcmod : ∀ n, c n = c (n % m) := by
    have key : ∀ t s, c (s + t * m) = c s := by
      intro t; induction t with
      | zero => intro s; simp
      | succ t ih => intro s; rw [show s + (t + 1) * m = (s + t * m) + m by ring, hcper, ih]
    intro n; have h := key (n / m) (n % m); rw [Nat.mod_add_div'] at h; exact h
  have hcV : ∀ n, c n ∈ V := fun n => by
    rw [← hcimg, hcmod n]; exact Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt _ hm_pos))
  have hcA : ∀ n, c n ∈ A := fun n => hVA (hcV n)
  let e : ℕ → ℝ² := fun k => c (k + 1) - c k
  have he_per : ∀ k, e (k + m) = e k := fun k => by
    simp only [e, m, show k + V.card + 1 = (k + 1) + V.card by omega, hcper]
  have he_unit : ∀ k, e k 0 ^ 2 + e k 1 ^ 2 = 1 := fun k => by
    have hd := (hcedge k).1
    have hsq := dist_sq (c (k + 1)) (c k)
    rw [dist_comm, hd] at hsq
    simpa [e] using hsq.symm
  have he_cross : ∀ k, 0 < e k 0 * e (k + 1) 1 - e k 1 * e (k + 1) 0 := by
    intro k
    have hne0 : c (k + 2) ≠ c k := by
      intro h; rw [hcmod (k + 2), hcmod k] at h
      have heq := hcinj ((k + 2) % m) (Nat.mod_lt _ hm_pos) (k % m) (Nat.mod_lt _ hm_pos) h
      have h2 : (k + 2) % m = (k % m + 2) % m := by simp [Nat.add_mod]
      have hlt := Nat.mod_lt k hm_pos
      rw [h2] at heq
      by_cases h3 : k % m + 2 < m
      · rw [Nat.mod_eq_of_lt h3] at heq; omega
      · have hsm : k % m + 2 - m < m := by omega
        have heq2 : k % m + 2 = (k % m + 2 - m) + m := by omega
        rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hsm] at heq; omega
    have hne1 : c (k + 2) ≠ c (k + 1) := by
      intro h; have hd := (hcedge (k + 1)).1; rw [h, dist_self] at hd; norm_num at hd
    have hpos := (hcedge k).2 (c (k + 2)) (hcA (k + 2)) hne0 hne1
    have hEq : (c (k + 1) 0 - c k 0) * (c (k + 2) 1 - c k 1) -
        (c (k + 1) 1 - c k 1) * (c (k + 2) 0 - c k 0) =
        e k 0 * e (k + 1) 1 - e k 1 * e (k + 1) 0 := by simp [e]; ring
    linarith
  let turn : ℕ → ℝ := fun k => Real.arccos (e k 0 * e (k + 1) 0 + e k 1 * e (k + 1) 1)
  have hturn_per : ∀ k, turn (k + m) = turn k := fun k => by
    simp only [turn, show k + m + 1 = (k + 1) + m by omega, he_per]
  have hturn_props : ∀ k, 0 < turn k ∧ turn k < Real.pi ∧
      Real.cos (turn k) = e k 0 * e (k + 1) 0 + e k 1 * e (k + 1) 1 ∧
      Real.sin (turn k) = e k 0 * e (k + 1) 1 - e k 1 * e (k + 1) 0 ∧
      e (k + 1) 0 = e k 0 * Real.cos (turn k) - e k 1 * Real.sin (turn k) ∧
      e (k + 1) 1 = e k 0 * Real.sin (turn k) + e k 1 * Real.cos (turn k) := fun k =>
    rot_step_of_pos_cross (e k) (e (k + 1)) (he_unit k) (he_unit (k + 1)) (he_cross k)
  let β : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, turn j
  have hβ0 : β 0 = 0 := by simp [β]
  have hβ_succ : ∀ k, β (k + 1) = β k + turn k := fun k => Finset.sum_range_succ turn k
  let rx : ℝ² → ℝ := fun v => e 0 0 * v 0 + e 0 1 * v 1
  let ry : ℝ² → ℝ := fun v => e 0 0 * v 1 - e 0 1 * v 0
  have hre : ∀ k, rx (e k) = Real.cos (β k) ∧ ry (e k) = Real.sin (β k) := by
    intro k; induction k with
    | zero =>
      simp only [rx, ry, hβ0, Real.cos_zero, Real.sin_zero]
      exact ⟨by linarith [he_unit 0], by ring⟩
    | succ k ih =>
      obtain ⟨_, _, _, _, hx, hy⟩ := hturn_props k
      rw [hβ_succ, Real.cos_add, Real.sin_add, ← ih.1, ← ih.2]
      exact ⟨by simp only [rx, ry, hx, hy]; ring, by simp only [rx, ry, hx, hy]; ring⟩
  have hsum_turn_eq : β m = 2 * Real.pi := by
    have hβ_pos : 0 < β m :=
      lt_of_lt_of_le (hturn_props 0).1
        (Finset.single_le_sum (fun j _ => (hturn_props j).1.le) (Finset.mem_range.mpr hm_pos))
    have hcos_full : Real.cos (β m) = 1 := by
      have h := (hre m).1; rw [show m = 0 + m by omega, he_per 0, zero_add] at h
      simp only [rx] at h; nlinarith [he_unit 0]
    have hβ_ang : ((β m : ℝ) : Real.Angle) = 0 := by
      have h2 : Real.Angle.cos ((β m : ℝ) : Real.Angle) = Real.Angle.cos (0 : Real.Angle) := by
        rw [Real.Angle.cos_coe, Real.Angle.cos_zero, hcos_full]
      rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.mp h2 with h | h <;> simpa using h
    obtain ⟨kint, hkint⟩ := Real.Angle.coe_eq_zero_iff.mp hβ_ang
    rw [zsmul_eq_mul] at hkint
    let φ : ℕ → ℝ := fun j => Real.arccos (rx (c j - c 0) / dist (c j) (c 0))
    have hcdist : ∀ j, 1 ≤ j → j < m → 0 < dist (c j) (c 0) := fun j hj1 hjlt =>
      dist_pos.mpr fun h => by have := hcinj j hjlt 0 hm_pos h; omega
    have hry_pos : ∀ j, 2 ≤ j → j < m → 0 < ry (c j - c 0) := fun j hj2 hjlt => by
      have hne0 : c j ≠ c 0 := fun h => by have := hcinj j hjlt 0 hm_pos h; omega
      have hne1 : c j ≠ c 1 := fun h => by have := hcinj j hjlt 1 (by omega) h; omega
      simpa [ry, e] using (hcedge 0).2 (c j) (hcA j) hne0 hne1
    have hnorm_r : ∀ v : ℝ², rx v ^ 2 + ry v ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v => by
      simp only [rx, ry]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * he_unit 0
    have hφ_cs : ∀ j, 1 ≤ j → j < m →
        Real.cos (φ j) = rx (c j - c 0) / dist (c j) (c 0) ∧
        Real.sin (φ j) = ry (c j - c 0) / dist (c j) (c 0) ∧
        0 ≤ φ j ∧ φ j < Real.pi := by
      intro j hj1 hjlt
      have hdpos := hcdist j hj1 hjlt
      have hsq : (rx (c j - c 0) / dist (c j) (c 0)) ^ 2 + (ry (c j - c 0) / dist (c j) (c 0)) ^ 2 = 1 := by
        have hdsq := dist_sq (c j) (c 0)
        have hnr := hnorm_r (c j - c 0)
        simp only [PiLp.sub_apply] at hnr
        field_simp [hdpos.ne']; linarith
      have h1 : -1 ≤ rx (c j - c 0) / dist (c j) (c 0) := by nlinarith [sq_nonneg (ry (c j - c 0) / dist (c j) (c 0))]
      have h2 : rx (c j - c 0) / dist (c j) (c 0) ≤ 1 := by nlinarith [sq_nonneg (ry (c j - c 0) / dist (c j) (c 0))]
      have hry_nn : 0 ≤ ry (c j - c 0) := by
        rcases eq_or_lt_of_le hj1 with rfl | hgt
        · have : c 1 - c 0 = e 0 := rfl; rw [this]; simp only [ry]; linarith
        · exact (hry_pos j (by omega) hjlt).le
      have hsin_eq : Real.sin (φ j) = ry (c j - c 0) / dist (c j) (c 0) := by
        rw [Real.sin_arccos]
        have hsub : 1 - (rx (c j - c 0) / dist (c j) (c 0)) ^ 2 = (ry (c j - c 0) / dist (c j) (c 0)) ^ 2 := by linarith
        rw [hsub, Real.sqrt_sq (div_nonneg hry_nn hdpos.le)]
      have hlt_pi : φ j < Real.pi := by
        rcases eq_or_lt_of_le hj1 with rfl | hgt
        · have hrx1 : rx (c 1 - c 0) = 1 := by have : c 1 - c 0 = e 0 := rfl; rw [this]; simp only [rx]; linarith [he_unit 0]
          have hd1 : dist (c 1) (c 0) = 1 := by rw [dist_comm]; exact (hcedge 0).1
          dsimp only [φ]; rw [hrx1, hd1, div_one, Real.arccos_one]; exact Real.pi_pos
        · have hne_neg1 : -1 < rx (c j - c 0) / dist (c j) (c 0) := by
            have hsp : 0 < ry (c j - c 0) / dist (c j) (c 0) := div_pos (hry_pos j (by omega) hjlt) hdpos
            nlinarith [sq_pos_of_pos hsp]
          rw [show Real.pi = Real.arccos (-1) from Real.arccos_neg_one.symm]
          exact Real.arccos_lt_arccos le_rfl hne_neg1 h2
      exact ⟨Real.cos_arccos h1 h2, hsin_eq, Real.arccos_nonneg _, hlt_pi⟩
    have hind : ∀ j, 1 ≤ j → j ≤ m - 2 → φ j < β j ∧ β j < φ j + Real.pi := by
      intro j hj1
      induction j with
      | zero => omega
      | succ k ih =>
        intro hk
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
        · have hφ1 : φ 1 = 0 := by
            have hrx1 : rx (c 1 - c 0) = 1 := by have : c 1 - c 0 = e 0 := rfl; rw [this]; simp only [rx]; linarith [he_unit 0]
            have hd1 : dist (c 1) (c 0) = 1 := by rw [dist_comm]; exact (hcedge 0).1
            dsimp only [φ]; rw [hrx1, hd1, div_one, Real.arccos_one]
          rw [hφ1, zero_add, hβ_succ, hβ0, zero_add, zero_add]
          exact ⟨(hturn_props 0).1, (hturn_props 0).2.1⟩
        · have ⟨hlo_k, hhi_k⟩ := ih (by omega) (by omega)
          have hd_pos := hcdist (k + 1) (by omega) (by omega)
          have hne0 : c 0 ≠ c (k + 1) := fun h => by have := hcinj 0 hm_pos (k + 1) (by omega) h; omega
          have hne1 : c 0 ≠ c (k + 2) := fun h => by have := hcinj 0 hm_pos (k + 2) (by omega) h; omega
          have hcr_pos := (hcedge (k + 1)).2 (c 0) (hcA 0) hne0 hne1
          have hcr_r : rx (c (k + 1) - c 0) * ry (e (k + 1)) - ry (c (k + 1) - c 0) * rx (e (k + 1)) =
              (c (k + 2) 0 - c (k + 1) 0) * (c 0 1 - c (k + 1) 1) -
              (c (k + 2) 1 - c (k + 1) 1) * (c 0 0 - c (k + 1) 0) := by
            have hek : e (k + 1) = c (k + 2) - c (k + 1) := rfl
            rw [hek]
            simp only [rx, ry, PiLp.sub_apply]
            linear_combination
              ((c (k + 1) 0 - c 0 0) * (c (k + 2) 1 - c (k + 1) 1) -
               (c (k + 1) 1 - c 0 1) * (c (k + 2) 0 - c (k + 1) 0)) * he_unit 0
          have hsin_eq : Real.sin (β (k + 1) - φ (k + 1)) =
              (rx (c (k + 1) - c 0) * ry (e (k + 1)) - ry (c (k + 1) - c 0) * rx (e (k + 1))) /
                dist (c (k + 1)) (c 0) := by
            rw [Real.sin_sub, (hre (k + 1)).1, (hre (k + 1)).2,
              (hφ_cs (k + 1) (by omega) (by omega)).1, (hφ_cs (k + 1) (by omega) (by omega)).2.1]
            ring
          have hsp : 0 < Real.sin (β (k + 1) - φ (k + 1)) := by
            rw [hsin_eq, hcr_r]; exact div_pos hcr_pos hd_pos
          have hφ_step : φ k < φ (k + 1) := by
            have hne_c : c (k + 1) ≠ c k := by
              intro h; have hd := (hcedge k).1; rw [h, dist_self] at hd; norm_num at hd
            have hne_0k : c 0 ≠ c k := fun h => by have := hcinj 0 hm_pos k (by omega) h; omega
            have hcr_k := (hcedge k).2 (c 0) (hcA 0) hne_0k hne0
            have hcr_rk : rx (c k - c 0) * ry (c (k + 1) - c 0) - ry (c k - c 0) * rx (c (k + 1) - c 0) =
                (c (k + 1) 0 - c k 0) * (c 0 1 - c k 1) - (c (k + 1) 1 - c k 1) * (c 0 0 - c k 0) := by
              simp only [rx, ry, PiLp.sub_apply]
              linear_combination
                ((c k 0 - c 0 0) * (c (k + 1) 1 - c 0 1) -
                 (c k 1 - c 0 1) * (c (k + 1) 0 - c 0 0)) * he_unit 0
            have hsd : Real.sin (φ (k + 1) - φ k) =
                (rx (c k - c 0) * ry (c (k + 1) - c 0) - ry (c k - c 0) * rx (c (k + 1) - c 0)) /
                  (dist (c k) (c 0) * dist (c (k + 1)) (c 0)) := by
              rw [Real.sin_sub, (hφ_cs k (by omega) (by omega)).1, (hφ_cs k (by omega) (by omega)).2.1,
                (hφ_cs (k + 1) (by omega) (by omega)).1, (hφ_cs (k + 1) (by omega) (by omega)).2.1]
              ring
            have hsp2 : 0 < Real.sin (φ (k + 1) - φ k) := by
              rw [hsd, hcr_rk]; exact div_pos hcr_k (mul_pos (hcdist k (by omega) (by omega)) hd_pos)
            have hlo_φ : -Real.pi < φ (k + 1) - φ k := by
              linarith [(hφ_cs k (by omega) (by omega)).2.2.2, (hφ_cs (k + 1) (by omega) (by omega)).2.2.1]
            have hhi_φ : φ (k + 1) - φ k < 2 * Real.pi := by
              linarith [(hφ_cs k (by omega) (by omega)).2.2.1, (hφ_cs (k + 1) (by omega) (by omega)).2.2.2]
            linarith [(sin_pos_iff_of_Ioo hlo_φ hhi_φ hsp2).1]
          have hlo_d : -Real.pi < β (k + 1) - φ (k + 1) := by
            have := (hφ_cs (k + 1) (by omega) (by omega)).2.2.2
            have := (hφ_cs k (by omega) (by omega)).2.2.1
            rw [hβ_succ]; linarith [(hturn_props k).1]
          have hhi_d : β (k + 1) - φ (k + 1) < 2 * Real.pi := by
            rw [hβ_succ]; linarith [(hturn_props k).2.1]
          have hband := sin_pos_iff_of_Ioo hlo_d hhi_d hsp
          exact ⟨by linarith, by linarith⟩
    have hlast := hind (m - 2) (by omega) (by omega)
    have hφlast := (hφ_cs (m - 2) (by omega) (by omega)).2.2.2
    have hβ_lt_4pi : β m < 4 * Real.pi := by
      have h1 : m = (m - 2) + 1 + 1 := by omega
      rw [h1, hβ_succ, hβ_succ]
      linarith [hlast.2, hφlast, (hturn_props (m - 2)).2.1, (hturn_props (m - 2 + 1)).2.1]
    have hk_ge1 : (1 : ℤ) ≤ kint := by
      by_contra hle; push Not at hle
      have hk0 : (kint : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
      nlinarith [Real.pi_pos]
    have hk_le1 : kint ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hk2 : (2 : ℝ) ≤ (kint : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ kint)
      nlinarith [Real.pi_pos]
    have hk1 : kint = 1 := by omega
    rw [← hkint, hk1]; push_cast; ring
  -- Construct outward normal angles α with c (k+1) - c k = tVec (α k)
  let n0 : ℝ² := WithLp.toLp 2 ![e 0 1, -e 0 0]
  have hn0_unit : n0 0 ^ 2 + n0 1 ^ 2 = 1 := by simp [n0]; linarith [he_unit 0]
  let α₀ : ℝ := Complex.arg ((n0 0 : ℂ) + (n0 1 : ℂ) * Complex.I)
  have hα₀_cs : Real.cos α₀ = e 0 1 ∧ Real.sin α₀ = -e 0 0 := by
    have h := unit_cos_sin_arg n0 hn0_unit
    simpa [α₀, n0] using h
  let α : ℕ → ℝ := fun k => α₀ + β k
  have hα_step : ∀ i, 0 < α (i + 1) - α i ∧ α (i + 1) - α i < Real.pi := fun i => by
    dsimp only [α]; rw [hβ_succ]; simpa using ⟨(hturn_props i).1, (hturn_props i).2.1⟩
  have hα_wrap : α m = α 0 + 2 * Real.pi := by
    dsimp only [α]; rw [hβ0, hsum_turn_eq]; ring
  have hα_per : ∀ i, α (i + m) = α i + 2 * Real.pi := by
    intro i; induction i with
    | zero => simpa using hα_wrap
    | succ k ih =>
      have h1 : α (k + 1 + m) = α (k + m) + turn (k + m) := by
        dsimp only [α]; rw [show k + 1 + m = (k + m) + 1 by omega, hβ_succ]; ring
      have h2 : α (k + 1) = α k + turn k := by dsimp only [α]; rw [hβ_succ]; ring
      rw [h1, h2, hturn_per k, ih]; ring
  have hα_edge : ∀ i, c (i + 1) - c i = tVec (α i) := by
    intro i; induction i with
    | zero =>
      ext idx; fin_cases idx
      · simp [tVec, α, hβ0, hα₀_cs.2, e]
      · simp [tVec, α, hβ0, hα₀_cs.1, e]
    | succ k ih =>
      obtain ⟨_, _, _, _, hx, hy⟩ := hturn_props k
      have hk0 : e k 0 = -Real.sin (α k) := by
        have := congrArg (fun v : ℝ² => v 0) ih; simpa [tVec, e] using this
      have hk1 : e k 1 = Real.cos (α k) := by
        have := congrArg (fun v : ℝ² => v 1) ih; simpa [tVec, e] using this
      have hαs : α (k + 1) = α k + turn k := by dsimp only [α]; rw [hβ_succ]; ring
      ext idx; fin_cases idx
      · change e (k + 1) 0 = -Real.sin (α (k + 1))
        rw [hx, hk0, hk1, hαs, Real.sin_add (α k) (turn k)]; ring
      · change e (k + 1) 1 = Real.cos (α (k + 1))
        rw [hy, hk0, hk1, hαs, Real.cos_add (α k) (turn k)]; ring
  have hleft : ∀ i j, 0 ≤ (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) -
      (c (i + 1) 1 - c i 1) * (c j 0 - c i 0) := by
    intro i j
    by_cases h1 : c j = c i
    · rw [h1]; ring_nf; exact le_rfl
    · by_cases h2 : c j = c (i + 1)
      · rw [h2]; ring_nf; exact le_rfl
      · exact ((hcedge i).2 (c j) (hcA j) h1 h2).le
  have hv_mem : v ∈ (Finset.range m).image c := by rwa [hcimg]
  obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp hv_mem
  have hj_lt : j < m := Finset.mem_range.mp hj_mem
  let k₀ : ℕ := if j = 0 then m - 1 else j - 1
  have hk₀_lt : k₀ < m := by dsimp only [k₀]; split_ifs <;> omega
  have hck₀ : c (k₀ + 1) = c j := by
    dsimp only [k₀]; split_ifs with hj0
    · rw [hj0, show m - 1 + 1 = m by omega]; simpa using hcper 0
    · rw [show j - 1 + 1 = j by omega]
  have hnbr : ∀ u ∈ V, dist (c (k₀ + 1)) u = 1 → u = c k₀ ∨ u = c (k₀ + 2) := by
    intro u huV hdu
    by_contra hne; push Not at hne
    have hu_ne_v : u ≠ c (k₀ + 1) := by intro h; rw [h, dist_self] at hdu; norm_num at hdu
    have hck0_ne_v : c k₀ ≠ c (k₀ + 1) := by intro h; have := (hcedge k₀).1; rw [h, dist_self] at this; norm_num at this
    have hck2_ne_v : c (k₀ + 2) ≠ c (k₀ + 1) := by intro h; have := (hcedge (k₀ + 1)).1; rw [h, dist_self] at this; norm_num at this
    have hside := side A hsep hD (c (k₀ + 1)) u (hcA (k₀ + 1)) (hVA huV) hdu
      (hWV (c (k₀ + 1)) (hcV (k₀ + 1))) (hWV u huV)
      (c k₀) (c (k₀ + 2)) (hcA k₀) (hcA (k₀ + 2))
      hck0_ne_v (Ne.symm hne.1) hck2_ne_v (Ne.symm hne.2)
    have hpos1 := (hcedge k₀).2 u (hVA huV) hne.1 hu_ne_v
    have hpos2 := (hcedge (k₀ + 1)).2 u (hVA huV) hu_ne_v hne.2
    have hid1 : (u 0 - c (k₀ + 1) 0) * (c k₀ 1 - c (k₀ + 1) 1) -
        (u 1 - c (k₀ + 1) 1) * (c k₀ 0 - c (k₀ + 1) 0) =
        (c (k₀ + 1) 0 - c k₀ 0) * (u 1 - c k₀ 1) - (c (k₀ + 1) 1 - c k₀ 1) * (u 0 - c k₀ 0) := by ring
    have hid2 : (u 0 - c (k₀ + 1) 0) * (c (k₀ + 2) 1 - c (k₀ + 1) 1) -
        (u 1 - c (k₀ + 1) 1) * (c (k₀ + 2) 0 - c (k₀ + 1) 0) =
        -((c (k₀ + 2) 0 - c (k₀ + 1) 0) * (u 1 - c (k₀ + 1) 1) -
          (c (k₀ + 2) 1 - c (k₀ + 1) 1) * (u 0 - c (k₀ + 1) 0)) := by ring
    rw [hid1, hid2] at hside
    nlinarith
  rw [← hck₀] at hva hvb ⊢
  have ha_cases := hnbr a haV hva
  have hb_cases := hnbr b hbV hvb
  have hdiff : α (k₀ + 1) - α k₀ = turn k₀ := by dsimp only [α]; rw [hβ_succ]; ring
  have hdot_eq : ⟪c (k₀ + 1) - a, b - c (k₀ + 1)⟫_ℝ = Real.cos (α (k₀ + 1) - α k₀) := by
    rw [hdiff, (hturn_props k₀).2.2.1]
    rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
    · exact absurd rfl hab
    · rw [inner_coord]
    · rw [inner_coord]; simp [e]; ring
    · exact absurd rfl hab
  exact ⟨m, c, α, k₀, hV3, hcper, hcinj, hcA, hcedge, hα_step, hα_wrap, hα_per, hα_edge, hleft, hk₀_lt, hdot_eq⟩

lemma one_sub_cos_le_half_sq (x : ℝ) (hx : 0 ≤ x) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have h2 : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have h3 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    nlinarith [(abs_le.mp h2).1, (abs_le.mp h2).2, abs_of_nonneg (by linarith : 0 ≤ x / 2)]
  linarith

end BigTurnProof

theorem OMA.solution :
    OMA.R_Erdos99_erdos_99_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 34)] with n hn
  dsimp only
  intro A hcard hsep hDhi htwo v hvV a haV b hbV hab hva hvb
  set D := diam (A : Set ℝ²)
  set V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  have hn65 : 65 ≤ n := le_trans (by norm_num) hn
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hD2 : 2 ≤ D := OMA.R_Erdos99_erdos_99_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.diam_ge_two A (by omega) hsep
  have hD_lb : Real.sqrt (n : ℝ) - 1 ≤ D := by
    have := OMA.R_Erdos99_erdos_99_R3.isodiametric_disk_packing_lower_bound A hAne hsep
    rwa [hcard] at this
  have hD_big : (10 ^ 16 : ℝ) ≤ D := by
    have hn_r : ((10 ^ 17 : ℝ) ^ 2) ≤ (n : ℝ) := by
      have : (10 ^ 34 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [show ((10 ^ 17 : ℝ) ^ 2) = 10 ^ 34 by norm_num]
    have hsq : (10 ^ 17 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 10 ^ 17)]
      exact Real.sqrt_le_sqrt hn_r
    linarith [show (10 ^ 16 : ℝ) + 1 ≤ 10 ^ 17 by norm_num]
  have hVne : V.Nonempty := ⟨v, hvV⟩
  have hV_iff : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = D := fun x => Finset.mem_filter
  obtain ⟨m, c, α, k₀, hm3, hper, hcinj, hcA, hcedge, hα_step, hα_wrap, hα_per, hα_edge, hleft, hk₀, hdot_eq⟩ :=
    BigTurnProof.rim_cycle_with_turn A V hV_iff hsep hD2 hVne htwo v a b hvV haV hbV hab hva hvb
  have hm : 0 < m := by omega
  have hdiam_c : ∀ i < m, ∀ j < m, dist (c i) (c j) ≤ D := fun i _ j _ =>
    dist_le_diam_of_mem A.finite_toSet.isBounded (hcA i) (hcA j)
  let τ : ℝ := α (k₀ + 1) - α k₀
  have hτ_pos : 0 < τ := (hα_step k₀).1
  let δ : ℝ := min (τ / 2) (1 / 100)
  have hδ0 : 0 < δ := lt_min (half_pos hτ_pos) (by norm_num)
  have hδ1 : δ ≤ 1 / 100 := min_le_right _ _
  have hδ_lt_τ : δ < τ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdef := BigTurnProof.corner_area_deficit_lower_bound c m hm hper α hα_step hα_wrap hα_per
    hα_edge hleft D (by linarith) hdiam_c δ hδ0 hδ1 k₀ hk₀ hδ_lt_τ
  have hm_le : (m : ℝ) ≤ Real.pi * D :=
    (BigTurnProof.cauchy_perim_and_barbier c m hm hper α hα_step hα_wrap hα_edge hleft D hdiam_c).2
  let Vcell : ℝ² → Set ℝ² := fun p =>
    Metric.ball p (1 / Real.sqrt 3) ∩ ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q}
  have hV_meas : ∀ p ∈ A, MeasurableSet (Vcell p) := fun p _ =>
    (isOpen_ball.inter (isOpen_biInter_finset fun _ _ =>
      isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))).measurableSet
  have hV_disj : (A : Set ℝ²).PairwiseDisjoint Vcell := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    intro x hxp hxq
    have h1 : dist x p < dist x q := Set.mem_ofPred.mp ((Set.mem_iInter₂.mp hxp.2) q (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩))
    have h2 : dist x q < dist x p := Set.mem_ofPred.mp ((Set.mem_iInter₂.mp hxq.2) p (Finset.mem_erase.mpr ⟨hpq, hp⟩))
    exact lt_asymm h1 h2
  have hV_fin : ∀ p ∈ A, volume (Vcell p) ≠ ⊤ := fun p _ =>
    ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hU_fin : volume (⋃ p ∈ A, Metric.ball p (1 / Real.sqrt 3)) ≠ ⊤ := by
    refine ((MeasureTheory.measure_biUnion_finset_le A _).trans_lt ?_).ne
    exact ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top
  have hvol_lb : (n : ℝ) * (Real.sqrt 3 / 2) ≤
      (volume (⋃ p ∈ A, Metric.ball p (1 / Real.sqrt 3))).toReal := by
    have hsub : (⋃ p ∈ A, Vcell p) ⊆ ⋃ p ∈ A, Metric.ball p (1 / Real.sqrt 3) :=
      Set.iUnion₂_mono fun _ _ => Set.inter_subset_left
    have hsum_eq : (volume (⋃ p ∈ A, Vcell p)).toReal = ∑ p ∈ A, (volume (Vcell p)).toReal := by
      rw [MeasureTheory.measure_biUnion_finset hV_disj hV_meas, ENNReal.toReal_sum hV_fin]
    have hmono := ENNReal.toReal_mono hU_fin (measure_mono hsub)
    rw [hsum_eq] at hmono
    have hft : ∀ p ∈ A, Real.sqrt 3 / 2 ≤ (volume (Vcell p)).toReal := fun p hp =>
      BigTurnFejesToth.hexagon_voronoi_bound A hsep p hp
    calc (n : ℝ) * (Real.sqrt 3 / 2)
        = ∑ _p ∈ A, Real.sqrt 3 / 2 := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ p ∈ A, (volume (Vcell p)).toReal := Finset.sum_le_sum hft
      _ ≤ (volume (⋃ p ∈ A, Metric.ball p (1 / Real.sqrt 3))).toReal := hmono
  have hvol_ub := BigTurnProof.voronoi_union_volume_le_polyArea_add A c m hm3 hper hcinj hcA hcedge α hα_edge
  have hsub_thue : Real.pi * D ^ 2 / 4 < (n : ℝ) * (Real.sqrt 3 / 2) := by
    have hD_nn : 0 ≤ D := by linarith
    have harg_nn : 0 ≤ 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := by positivity
    have hsq : D ^ 2 < 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := by
      have h1 := pow_lt_pow_left₀ hDhi hD_nn (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt harg_nn] at h1
    have hmul := mul_lt_mul_of_pos_left hsq Real.pi_pos
    have hrhs : Real.pi * (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) = 4 * ((n : ℝ) * (Real.sqrt 3 / 2)) := by
      field_simp [Real.pi_pos.ne']; ring
    linarith
  have hpi_lt : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have h4pi2 : 4 * Real.pi * (m : ℝ) ≤ 64 * D := by
    have h1 : 4 * Real.pi * (m : ℝ) ≤ 4 * Real.pi * (Real.pi * D) :=
      mul_le_mul_of_nonneg_left hm_le (by positivity)
    have h2 : 4 * Real.pi * (Real.pi * D) ≤ 64 * D := by nlinarith [Real.pi_pos]
    linarith
  have hchain : δ ^ 4 * D ^ 2 / 160000 < 64 * D := by linarith
  have hδ4D : δ ^ 4 * D < 10240000 := by
    have h1 : δ ^ 4 * D * D < 10240000 * D := by
      have : δ ^ 4 * D ^ 2 = δ ^ 4 * D * D := by ring
      linarith
    exact lt_of_mul_lt_mul_right h1 (by linarith)
  have hτ_le : τ / 2 ≤ 1 / 100 := by
    by_contra! hgt
    have hδeq : δ = 1 / 100 := min_eq_right hgt.le
    rw [hδeq] at hδ4D
    have : (1 / 100 : ℝ) ^ 4 * D ≥ 10 ^ 8 := by nlinarith only [hD_big]
    linarith
  have hδeq : δ = τ / 2 := min_eq_left hτ_le
  rw [hδeq] at hδ4D
  have hτ4D : τ ^ 4 * D < 163840000 := by
    have : (τ / 2) ^ 4 * D = τ ^ 4 * D / 16 := by ring
    linarith
  have hcos_le : 1 - Real.cos τ ≤ τ ^ 2 / 2 := BigTurnProof.one_sub_cos_le_half_sq τ hτ_pos.le
  have hcos_nn : 0 ≤ 1 - Real.cos τ := by linarith [Real.cos_le_one τ]
  have hsq_le : (1 - Real.cos τ) ^ 2 ≤ (τ ^ 2 / 2) ^ 2 := pow_le_pow_left₀ hcos_nn hcos_le 2
  have hmul_D : (1 - Real.cos τ) ^ 2 * D ≤ (τ ^ 2 / 2) ^ 2 * D :=
    mul_le_mul_of_nonneg_right hsq_le (by linarith)
  have hq : (τ ^ 2 / 2) ^ 2 * D = τ ^ 4 * D / 4 := by ring
  rw [hdot_eq]
  change (1 - Real.cos τ) ^ 2 * D ≤ 5 * 10 ^ 7
  linarith
