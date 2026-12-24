import OMAStatements.S_mse_4690736

open scoped BigOperators
open OMA.S_mse_4690736

namespace MSE4690736Disproof

noncomputable section

/-!
# Disproof of MSE 4690736 (Sum Capacity of Very Weak Interference Channels)

We construct an explicit symmetric binary-input, binary-output discrete memoryless
interference channel `W` on `Bool × Bool → Bool × Bool → ℝ` with parameters
`α = 1/8` and `β = 1/10`:

  `P(Y₁ = true | x₁, x₂) = 1/2 + (1/8) * bsign x₁ + (1/10) * bsign x₂`
  `W (x₁, x₂) (y₁, y₂) = W₁ x₁ x₂ y₁ * W₁ x₂ x₁ y₂`.

1. `W` is symmetric (`swapUsers W = W`) and satisfies `IsChannel W`.
2. `WeakInDirection W` (and hence `WeakInDirection (swapUsers W)`) reduces to
   concavity of a 1D binary-entropy combination `f` on `[0, 1]`, proved via the
   uniform second-derivative bound `f''(t) ≤ 16 β² / (1 - 4(α + β)²) - 16 α² < 0`.
3. Every single-letter product law `(p, q)` satisfies
   `rateSum W p q ≤ 4 α² + (K / 6) α⁴ = 1939 / 30624` (with `K = 6400 / 319`),
   proved via concavity of `-binEnt(1/2 + u) - (2 u² + (K / 12) u⁴)` and a
   degree-4 polynomial inequality, giving `hanKobayashiSum W ≤ 1939 / 30624`.
4. For block length `n = 2`, orthogonal spreading (`pAnti` uniform on `{(T,F),(F,T)}`
   vs `pRep` uniform on `{(T,T),(F,F)}`) cancels interference and achieves
   `rateSum (blockChannel W 2) pAnti pRep / 2 ≥ 2 α² / s + (4 / 3) α⁴ / s³`
   `= 13046075 / 205253787 > 1939 / 30624` (where `s = 409 / 800`), giving
   `hanKobayashiSum W < sumCapacity W`.
-/

/-- Signal strength parameter `α = 1/8`. -/
def α : ℝ := 1 / 8

/-- Cross-interference strength parameter `β = 1/10`. -/
def β : ℝ := 1 / 10

/-- Binary sign encoding `true ↦ 1`, `false ↦ -1`. -/
def bsign : Bool → ℝ
  | true => 1
  | false => -1

/-- Marginal probability `P(Y₁ = true | x₁, x₂) = 1/2 + α * bsign x₁ + β * bsign x₂`. -/
def pBit (x₁ x₂ : Bool) : ℝ :=
  1 / 2 + α * bsign x₁ + β * bsign x₂

/-- Marginal conditional law `W₁(y₁ | x₁, x₂)`. -/
def W₁ (x₁ x₂ y₁ : Bool) : ℝ :=
  if y₁ then pBit x₁ x₂ else 1 - pBit x₁ x₂

/-- The symmetric binary-input, binary-output interference channel. -/
def W : Channel Bool Bool Bool Bool :=
  fun x y => W₁ x.1 x.2 y.1 * W₁ x.2 x.1 y.2

/-- Binary entropy function `h(x) = -(x log x + (1 - x) log (1 - x))`. -/
def binEnt (x : ℝ) : ℝ :=
  -(x * Real.log x + (1 - x) * Real.log (1 - x))

/-! ### Section 1: Elementary Calculus & Tangent-Line Lemma -/

private lemma le_tangent_of_hasDerivAt₂_nonpos
    {a b : ℝ} {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hnonpos : ∀ x ∈ Set.Icc a b, f'' x ≤ 0)
    {s T : ℝ} (hs : s ∈ Set.Icc a b) (hT : T ∈ Set.Icc a b) :
    f s ≤ f T + f' T * (s - T) := by
  have hcont_f : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hcont_f' : ContinuousOn f' (Set.Icc a b) :=
    fun x hx => (hf' x hx).continuousAt.continuousWithinAt
  rcases lt_trichotomy s T with hlt | rfl | hgt
  · have hsub1 : Set.Icc s T ⊆ Set.Icc a b := Set.Icc_subset_Icc hs.1 hT.2
    obtain ⟨c, hc, hslope1⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (hcont_f.mono hsub1) (fun x hx => hf x (hsub1 ⟨hx.1.le, hx.2.le⟩))
    have hsub2 : Set.Icc c T ⊆ Set.Icc a b := Set.Icc_subset_Icc (le_trans hs.1 hc.1.le) hT.2
    obtain ⟨d, hd, hslope2⟩ := exists_hasDerivAt_eq_slope f' f'' hc.2
      (hcont_f'.mono hsub2) (fun x hx => hf' x (hsub2 ⟨hx.1.le, hx.2.le⟩))
    have hd_nonpos : f'' d ≤ 0 := hnonpos d (hsub2 ⟨hd.1.le, hd.2.le⟩)
    have hTc : 0 < T - c := sub_pos.mpr hc.2
    have hfc_ge : f' T ≤ f' c := by
      have hdiv : (f' T - f' c) / (T - c) ≤ 0 := by rw [← hslope2]; exact hd_nonpos
      have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv hTc.le
      rw [div_mul_cancel₀ _ hTc.ne'] at hmul
      linarith
    have hTs : 0 < T - s := sub_pos.mpr hlt
    have heq : f T - f s = f' c * (T - s) := by
      rw [hslope1, div_mul_cancel₀ _ hTs.ne']
    nlinarith
  · simp
  · have hsub1 : Set.Icc T s ⊆ Set.Icc a b := Set.Icc_subset_Icc hT.1 hs.2
    obtain ⟨c, hc, hslope1⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (hcont_f.mono hsub1) (fun x hx => hf x (hsub1 ⟨hx.1.le, hx.2.le⟩))
    have hsub2 : Set.Icc T c ⊆ Set.Icc a b := Set.Icc_subset_Icc hT.1 (le_trans hc.2.le hs.2)
    obtain ⟨d, hd, hslope2⟩ := exists_hasDerivAt_eq_slope f' f'' hc.1
      (hcont_f'.mono hsub2) (fun x hx => hf' x (hsub2 ⟨hx.1.le, hx.2.le⟩))
    have hd_nonpos : f'' d ≤ 0 := hnonpos d (hsub2 ⟨hd.1.le, hd.2.le⟩)
    have hcT : 0 < c - T := sub_pos.mpr hc.1
    have hfc_le : f' c ≤ f' T := by
      have hdiv : (f' c - f' T) / (c - T) ≤ 0 := by rw [← hslope2]; exact hd_nonpos
      have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv hcT.le
      rw [div_mul_cancel₀ _ hcT.ne'] at hmul
      linarith
    have hsT : 0 < s - T := sub_pos.mpr hgt
    have heq : f s - f T = f' c * (s - T) := by
      rw [hslope1, div_mul_cancel₀ _ hsT.ne']
    nlinarith

private lemma hasDerivAt_affine_add (a b x : ℝ) :
    HasDerivAt (fun t : ℝ => a + b * t) b x := by
  have h := ((hasDerivAt_id x).const_mul b).const_add a
  simpa using h

private lemma hasDerivAt_affine_sub (a b x : ℝ) :
    HasDerivAt (fun t : ℝ => a - b * t) (-b) x := by
  have h := ((hasDerivAt_id x).const_mul b).const_sub a
  simpa using h

private lemma hasDerivAt_binEnt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEnt (Real.log (1 - x) - Real.log x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hlog2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log h1x.ne').comp x hsub
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x :=
    hsub.mul hlog2
  have hsum : HasDerivAt (fun t : ℝ => -(t * Real.log t + (1 - t) * Real.log (1 - t)))
      (-(1 * Real.log x + x * x⁻¹ +
        ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))))) x :=
    (h1.add h2).neg
  have hval :
      -(1 * Real.log x + x * x⁻¹ +
        ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1)))) =
      Real.log (1 - x) - Real.log x := by
    field_simp [hx0.ne', h1x.ne']
    ring
  rw [hval] at hsum
  exact hsum

private lemma hasDerivAt_binEnt' {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ => Real.log (1 - t) - Real.log t) (-(1 / (x * (1 - x)))) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log h1x.ne').comp x hsub
  have hlog2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
  have hdiff : HasDerivAt (fun t : ℝ => Real.log (1 - t) - Real.log t)
      ((1 - x)⁻¹ * (-1) - x⁻¹) x := hlog1.sub hlog2
  have hval : (1 - x)⁻¹ * (-1) - x⁻¹ = -(1 / (x * (1 - x))) := by
    field_simp [hx0.ne', h1x.ne']
    ring
  rwa [hval] at hdiff

private lemma hasDerivAt_binEnt_affine {a b t : ℝ}
    (h0 : 0 < a + b * t) (h1 : a + b * t < 1) :
    HasDerivAt (fun s => binEnt (a + b * s))
      (b * (Real.log (1 - (a + b * t)) - Real.log (a + b * t))) t := by
  have hc := (hasDerivAt_binEnt h0 h1).comp t (hasDerivAt_affine_add a b t)
  simpa only [Function.comp_def] using hc.congr_deriv (by ring)

private lemma hasDerivAt_binEnt_affine' {a b t : ℝ}
    (h0 : 0 < a + b * t) (h1 : a + b * t < 1) :
    HasDerivAt (fun s => b * (Real.log (1 - (a + b * s)) - Real.log (a + b * s)))
      (-(b ^ 2 / ((a + b * t) * (1 - (a + b * t))))) t := by
  have hc := ((hasDerivAt_binEnt' h0 h1).comp t (hasDerivAt_affine_add a b t)).const_mul b
  simpa only [Function.comp_def] using hc.congr_deriv (by ring)

/-! ### Section 2: Channel Properties & Symmetry -/

private lemma W₁_nonneg (x₁ x₂ y₁ : Bool) : 0 ≤ W₁ x₁ x₂ y₁ := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> norm_num [W₁, pBit, α, β, bsign]

private lemma W₁_sum (x₁ x₂ : Bool) : ∑ y₁ : Bool, W₁ x₁ x₂ y₁ = 1 := by
  simp [W₁]

private lemma W_sum_y2 (x₁ x₂ y₁ : Bool) :
    ∑ y₂ : Bool, W (x₁, x₂) (y₁, y₂) = W₁ x₁ x₂ y₁ := by
  dsimp only [W]
  rw [← Finset.mul_sum, W₁_sum, mul_one]

private lemma W_sum_y1 (x₁ x₂ y₂ : Bool) :
    ∑ y₁ : Bool, W (x₁, x₂) (y₁, y₂) = W₁ x₂ x₁ y₂ := by
  dsimp only [W]
  rw [← Finset.sum_mul, W₁_sum, one_mul]

private lemma W_isChannel : IsChannel W := by
  intro x
  constructor
  · intro y
    exact mul_nonneg (W₁_nonneg x.1 x.2 y.1) (W₁_nonneg x.2 x.1 y.2)
  · simp only [W, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, W₁_sum, mul_one, W₁_sum]

private lemma swapUsers_W : swapUsers W = W := by
  funext x y
  simp [swapUsers, W, mul_comm]

/-! ### Section 3: Entropy & PushMass Helpers -/

private lemma mul_log_split {r c : ℝ} (hr : 0 ≤ r) (hc0 : 0 < c) (hc1 : c < 1) :
    -((r * c) * Real.log (r * c) + (r * (1 - c)) * Real.log (r * (1 - c))) =
      -(r * Real.log r) + r * binEnt c := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  · have h1c : 0 < 1 - c := sub_pos.mpr hc1
    rw [Real.log_mul hrpos.ne' hc0.ne', Real.log_mul hrpos.ne' h1c.ne']
    unfold binEnt
    ring

private lemma pushMass_snd {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (p : Ω → ℝ) (a : Ω → A) (b : Ω → B) (y : B) :
    pushMass p b y = ∑ x : A, pushMass p (fun w => (a w, b w)) (x, y) := by
  unfold pushMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases hb : b w = y
  · rw [if_pos hb]
    symm
    rw [Finset.sum_eq_single (a w)]
    · rw [if_pos (by simp [hb])]
    · intro x _ hne
      rw [if_neg (by simp [Ne.symm hne])]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hb]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [if_neg (by simp [hb])]

/-! ### Section 4: Proof of `WeakInDirection W` -/

private lemma W_weak : WeakInDirection W := by
  intro m p q hp hq
  dsimp only
  set law : (Fin m × Bool) × (Bool × (Bool × Bool)) → ℝ :=
    fun z => p z.1 * q z.2.1 * W (z.1.2, z.2.1) z.2.2
  let w : Fin m → ℝ := fun u => p (u, false) + p (u, true)
  let t : Fin m → ℝ := fun u => if w u = 0 then 0 else p (u, true) / w u
  have hp_nonneg : ∀ a, 0 ≤ p a := hp.1
  have hq_nonneg : ∀ b, 0 ≤ q b := hq.1
  have hq_sum : q true + q false = 1 := by
    simpa [Fintype.sum_bool] using hq.2
  have hq_false : q false = 1 - q true := by linarith
  have hw_nonneg : ∀ u, 0 ≤ w u := fun u => add_nonneg (hp_nonneg _) (hp_nonneg _)
  have hw_sum : ∑ u : Fin m, w u = 1 := by
    have h := hp.2
    rw [Fintype.sum_prod_type] at h
    simpa [w, Fintype.sum_bool, add_comm] using h
  have hwt : ∀ u, w u * t u = p (u, true) := by
    intro u
    by_cases hw0 : w u = 0
    · have h1 : p (u, true) = 0 := by
        have := hp_nonneg (u, false)
        have := hp_nonneg (u, true)
        linarith [show p (u, false) + p (u, true) = 0 from hw0]
      simp [t, hw0, h1]
    · simp [t, hw0, mul_div_cancel₀ _ hw0]
  have hwf : ∀ u, w u * (1 - t u) = p (u, false) := by
    intro u
    have := hwt u
    dsimp only [w] at this ⊢
    linarith
  have ht_mem : ∀ u, t u ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    by_cases hw0 : w u = 0
    · simp [t, hw0]
    · have hwpos : 0 < w u := lt_of_le_of_ne (hw_nonneg u) (Ne.symm hw0)
      simp only [Set.mem_Icc, t, hw0, ite_false]
      constructor
      · exact div_nonneg (hp_nonneg (u, true)) hwpos.le
      · rw [div_le_one hwpos]
        have := hp_nonneg (u, false)
        dsimp only [w]
        linarith
  set T : ℝ := ∑ u : Fin m, w u * t u
  have hT_mem : T ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg (fun u _ => mul_nonneg (hw_nonneg u) (ht_mem u).1)
    · calc
        T = ∑ u : Fin m, w u * t u := rfl
        _ ≤ ∑ u : Fin m, w u * 1 :=
          Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (ht_mem u).2 (hw_nonneg u))
        _ = 1 := by simp [hw_sum]
  set μ : ℝ := 2 * q true - 1
  have hμ_mem : μ ∈ Set.Icc (-1 : ℝ) 1 := by
    have := hq_nonneg true
    have := hq_nonneg false
    constructor <;> linarith
  let cA : ℝ → ℝ := fun s => 1 / 2 + β * μ + α * (2 * s - 1)
  let cB : Bool → ℝ → ℝ := fun x₂ s => 1 / 2 + α * bsign x₂ + β * (2 * s - 1)
  have hcA_bounds : ∀ s ∈ Set.Icc (0 : ℝ) 1, (11 : ℝ) / 40 ≤ cA s ∧ cA s ≤ 29 / 40 := by
    intro s hs
    have h1 : -1 ≤ 2 * s - 1 ∧ 2 * s - 1 ≤ 1 := by constructor <;> linarith [hs.1, hs.2]
    dsimp only [cA, α, β]
    constructor <;> nlinarith [hμ_mem.1, hμ_mem.2, h1.1, h1.2]
  have hcB_bounds : ∀ (x₂ : Bool) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      (11 : ℝ) / 40 ≤ cB x₂ s ∧ cB x₂ s ≤ 29 / 40 := by
    intro x₂ s hs
    have h1 : -1 ≤ 2 * s - 1 ∧ 2 * s - 1 ≤ 1 := by constructor <;> linarith [hs.1, hs.2]
    cases x₂ <;> dsimp only [cB, α, β, bsign] <;> constructor <;> nlinarith [h1.1, h1.2]
  have hqW1 : ∀ x₁ y₁, ∑ x₂ : Bool, q x₂ * W₁ x₁ x₂ y₁ =
      if y₁ then (1 / 2 + β * μ + α * bsign x₁) else 1 - (1 / 2 + β * μ + α * bsign x₁) := by
    intro x₁ y₁
    cases x₁ <;> cases y₁ <;> simp [W₁, pBit, bsign, μ, hq_false] <;> ring
  have hpm_U : ∀ u, pushMass law (fun z => z.1.1) u = w u := by
    intro u
    unfold pushMass
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · simp only [ite_true, law]
      have hstep : ∀ x₁ x₂ : Bool,
          ∑ y₁ : Bool, ∑ y₂ : Bool, p (u, x₁) * q x₂ * W (x₁, x₂) (y₁, y₂) =
          p (u, x₁) * q x₂ := by
        intro x₁ x₂
        simp_rw [← Finset.mul_sum, W_sum_y2, W₁_sum, mul_one]
      simp_rw [hstep, ← Finset.mul_sum, hq.2, mul_one, Fintype.sum_bool, w, add_comm]
    · intro u' _ hne
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpm_UY1 : ∀ u y₁,
      pushMass law (fun z => (z.1.1, z.2.2.1)) (u, y₁) =
        w u * (if y₁ then cA (t u) else 1 - cA (t u)) := by
    intro u y₁
    unfold pushMass
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · simp only [Prod.mk.injEq, true_and, law]
      trans (∑ x₁ : Bool, ∑ x₂ : Bool, p (u, x₁) * (q x₂ * W₁ x₁ x₂ y₁))
      · refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => ?_))
        rw [Finset.sum_eq_single y₁]
        · simp only [ite_true]
          rw [← Finset.mul_sum, W_sum_y2, mul_assoc]
        · intro y₁' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp_rw [← Finset.mul_sum, hqW1]
        rw [Fintype.sum_bool, ← hwt u, ← hwf u]
        cases y₁ <;> simp [cA, bsign] <;> ring
    · intro u' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpm_Y1 : ∀ y₁,
      pushMass law (fun z => z.2.2.1) y₁ = if y₁ then cA T else 1 - cA T := by
    intro y₁
    rw [pushMass_snd law (fun z => z.1.1) (fun z => z.2.2.1) y₁]
    simp_rw [hpm_UY1]
    cases y₁
    · simp only [Bool.false_eq_true, ↓reduceIte, cA]
      have : ∀ u : Fin m,
          w u * (1 - (1 / 2 + β * μ + α * (2 * t u - 1))) =
          w u * (1 / 2 - β * μ + α) - 2 * α * (w u * t u) := fun u => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw_sum]
      change 1 * (1 / 2 - β * μ + α) - 2 * α * T = 1 - (1 / 2 + β * μ + α * (2 * T - 1))
      ring
    · simp only [↓reduceIte, cA]
      have : ∀ u : Fin m,
          w u * (1 / 2 + β * μ + α * (2 * t u - 1)) =
          w u * (1 / 2 + β * μ - α) + 2 * α * (w u * t u) := fun u => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw_sum]
      change 1 * (1 / 2 + β * μ - α) + 2 * α * T = 1 / 2 + β * μ + α * (2 * T - 1)
      ring
  have hpm_X2 : ∀ x₂, pushMass law (fun z => z.2.1) x₂ = q x₂ := by
    intro x₂
    unfold pushMass
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    trans (∑ u : Fin m, ∑ x₁ : Bool, p (u, x₁) * q x₂)
    · refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun x₁ _ => ?_))
      rw [Finset.sum_eq_single x₂]
      · simp only [ite_true, law]
        simp_rw [← Finset.mul_sum, W_sum_y2, W₁_sum, mul_one]
      · intro x₂' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp_rw [← Finset.sum_mul]
      rw [← Fintype.sum_prod_type, hp.2, one_mul]
  have hpm_UX2 : ∀ u x₂, pushMass law (fun z => (z.1.1, z.2.1)) (u, x₂) = w u * q x₂ := by
    intro u x₂
    unfold pushMass
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · simp only [Prod.mk.injEq, true_and]
      trans (∑ x₁ : Bool, p (u, x₁) * q x₂)
      · refine Finset.sum_congr rfl (fun x₁ _ => ?_)
        rw [Finset.sum_eq_single x₂]
        · simp only [ite_true, law]
          simp_rw [← Finset.mul_sum, W_sum_y2, W₁_sum, mul_one]
        · intro x₂' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [w, add_mul, add_comm]
    · intro u' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpm_UY2X2 : ∀ u y₂ x₂,
      pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) (u, y₂, x₂) =
        (w u * q x₂) * (if y₂ then cB x₂ (t u) else 1 - cB x₂ (t u)) := by
    intro u y₂ x₂
    unfold pushMass
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · simp only [Prod.mk.injEq, true_and]
      trans (∑ x₁ : Bool, p (u, x₁) * q x₂ * W₁ x₂ x₁ y₂)
      · refine Finset.sum_congr rfl (fun x₁ _ => ?_)
        rw [Finset.sum_eq_single x₂]
        · simp only [and_true]
          trans (∑ y₁ : Bool, p (u, x₁) * q x₂ * W (x₁, x₂) (y₁, y₂))
          · refine Finset.sum_congr rfl (fun y₁ _ => ?_)
            rw [Finset.sum_eq_single y₂]
            · simp [law]
            · intro y₂' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [← Finset.mul_sum, W_sum_y1]
        · intro x₂' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Fintype.sum_bool, ← hwt u, ← hwf u]
        cases y₂ <;> cases x₂ <;> simp [W₁, pBit, cB, bsign] <;> ring
    · intro u' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpm_Y2X2 : ∀ y₂ x₂,
      pushMass law (fun z => (z.2.2.2, z.2.1)) (y₂, x₂) =
        q x₂ * (if y₂ then cB x₂ T else 1 - cB x₂ T) := by
    intro y₂ x₂
    rw [pushMass_snd law (fun z => z.1.1) (fun z => (z.2.2.2, z.2.1)) (y₂, x₂)]
    simp_rw [hpm_UY2X2]
    cases y₂
    · simp only [Bool.false_eq_true, ↓reduceIte, cB]
      have : ∀ u : Fin m,
          w u * q x₂ * (1 - (1 / 2 + α * bsign x₂ + β * (2 * t u - 1))) =
          w u * (q x₂ * (1 / 2 - α * bsign x₂ + β)) - (2 * β * q x₂) * (w u * t u) :=
        fun u => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw_sum]
      change 1 * (q x₂ * (1 / 2 - α * bsign x₂ + β)) - (2 * β * q x₂) * T =
        q x₂ * (1 - (1 / 2 + α * bsign x₂ + β * (2 * T - 1)))
      ring
    · simp only [↓reduceIte, cB]
      have : ∀ u : Fin m,
          w u * q x₂ * (1 / 2 + α * bsign x₂ + β * (2 * t u - 1)) =
          w u * (q x₂ * (1 / 2 + α * bsign x₂ - β)) + (2 * β * q x₂) * (w u * t u) :=
        fun u => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw_sum]
      change 1 * (q x₂ * (1 / 2 + α * bsign x₂ - β)) + (2 * β * q x₂) * T =
        q x₂ * (1 / 2 + α * bsign x₂ + β * (2 * T - 1))
      ring
  have hI_UY1 :
      mutualInfo law (fun z => z.1.1) (fun z => z.2.2.1) =
        binEnt (cA T) - ∑ u : Fin m, w u * binEnt (cA (t u)) := by
    unfold mutualInfo entropy
    have hY1 : -∑ y₁ : Bool, pushMass law (fun z => z.2.2.1) y₁ *
        Real.log (pushMass law (fun z => z.2.2.1) y₁) = binEnt (cA T) := by
      simp [hpm_Y1, binEnt]
    have hUY1 : -∑ z : Fin m × Bool, pushMass law (fun z => (z.1.1, z.2.2.1)) z *
        Real.log (pushMass law (fun z => (z.1.1, z.2.2.1)) z) =
        (-∑ u : Fin m, w u * Real.log (w u)) + ∑ u : Fin m, w u * binEnt (cA (t u)) := by
      rw [Fintype.sum_prod_type]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp only [Fintype.sum_bool, hpm_UY1, ite_true, Bool.false_eq_true, ite_false]
      have hb := hcA_bounds (t u) (ht_mem u)
      exact mul_log_split (hw_nonneg u) (by linarith) (by linarith)
    have hU : -∑ u : Fin m, pushMass law (fun z => z.1.1) u *
        Real.log (pushMass law (fun z => z.1.1) u) = -∑ u : Fin m, w u * Real.log (w u) := by
      simp [hpm_U]
    rw [hU, hY1, hUY1]
    ring
  have hI_UY2 :
      mutualInfoGiven law (fun z => z.1.1) (fun z => z.2.2.2) (fun z => z.2.1) =
        (∑ x₂ : Bool, q x₂ * binEnt (cB x₂ T)) -
          ∑ u : Fin m, w u * (∑ x₂ : Bool, q x₂ * binEnt (cB x₂ (t u))) := by
    unfold mutualInfoGiven entropy
    have hY2X2 :
        -∑ z : Bool × Bool, pushMass law (fun z => (z.2.2.2, z.2.1)) z *
          Real.log (pushMass law (fun z => (z.2.2.2, z.2.1)) z) =
        (-∑ x₂ : Bool, q x₂ * Real.log (q x₂)) + ∑ x₂ : Bool, q x₂ * binEnt (cB x₂ T) := by
      rw [Fintype.sum_prod_type_right]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      simp only [Fintype.sum_bool, hpm_Y2X2, ite_true, Bool.false_eq_true, ite_false]
      have hb := hcB_bounds x₂ T hT_mem
      exact mul_log_split (hq_nonneg x₂) (by linarith) (by linarith)
    have hX2 :
        -∑ x₂ : Bool, pushMass law (fun z => z.2.1) x₂ *
          Real.log (pushMass law (fun z => z.2.1) x₂) =
        -∑ x₂ : Bool, q x₂ * Real.log (q x₂) := by
      simp [hpm_X2]
    have hUX2 :
        -∑ z : Fin m × Bool, pushMass law (fun z => (z.1.1, z.2.1)) z *
          Real.log (pushMass law (fun z => (z.1.1, z.2.1)) z) =
        -∑ u : Fin m, ∑ x₂ : Bool, (w u * q x₂) * Real.log (w u * q x₂) := by
      rw [Fintype.sum_prod_type]
      simp [hpm_UX2]
    have hUY2X2 :
        -∑ z : Fin m × Bool × Bool, pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) z *
          Real.log (pushMass law (fun z => (z.1.1, z.2.2.2, z.2.1)) z) =
        (-∑ u : Fin m, ∑ x₂ : Bool, (w u * q x₂) * Real.log (w u * q x₂)) +
          ∑ u : Fin m, w u * (∑ x₂ : Bool, q x₂ * binEnt (cB x₂ (t u))) := by
      rw [Fintype.sum_prod_type]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Fintype.sum_prod_type_right]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      simp only [Fintype.sum_bool, hpm_UY2X2, ite_true, Bool.false_eq_true, ite_false]
      have hb := hcB_bounds x₂ (t u) (ht_mem u)
      simpa [mul_assoc] using
        mul_log_split (mul_nonneg (hw_nonneg u) (hq_nonneg x₂)) (by linarith) (by linarith)
    rw [hUX2, hY2X2, hX2, hUY2X2]
    ring
  let f : ℝ → ℝ := fun s =>
    binEnt (cA s) - q false * binEnt (cB false s) - q true * binEnt (cB true s)
  let f' : ℝ → ℝ := fun s =>
    (2 * α) * (Real.log (1 - cA s) - Real.log (cA s))
      - q false * ((2 * β) * (Real.log (1 - cB false s) - Real.log (cB false s)))
      - q true * ((2 * β) * (Real.log (1 - cB true s) - Real.log (cB true s)))
  let f'' : ℝ → ℝ := fun s =>
    -((2 * α) ^ 2 / (cA s * (1 - cA s)))
      - q false * (-((2 * β) ^ 2 / (cB false s * (1 - cB false s))))
      - q true * (-((2 * β) ^ 2 / (cB true s * (1 - cB true s))))
  have hcA_rew : ∀ s, (1 / 2 + β * μ - α) + (2 * α) * s = cA s := fun s => by
    dsimp only [cA]; ring
  have hcB_rew : ∀ x₂ s, (1 / 2 + α * bsign x₂ - β) + (2 * β) * s = cB x₂ s := fun x₂ s => by
    dsimp only [cB]; ring
  have hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' s) s := by
    intro s hs
    have hA := hcA_bounds s hs
    have hBf := hcB_bounds false s hs
    have hBt := hcB_bounds true s hs
    have hdA : HasDerivAt (fun x => binEnt (cA x))
        ((2 * α) * (Real.log (1 - cA s) - Real.log (cA s))) s := by
      have h := hasDerivAt_binEnt_affine (a := 1 / 2 + β * μ - α) (b := 2 * α) (t := s)
        (by rw [hcA_rew]; linarith) (by rw [hcA_rew]; linarith)
      simpa only [hcA_rew] using h
    have hdBf : HasDerivAt (fun x => binEnt (cB false x))
        ((2 * β) * (Real.log (1 - cB false s) - Real.log (cB false s))) s := by
      have h := hasDerivAt_binEnt_affine (a := 1 / 2 + α * bsign false - β) (b := 2 * β) (t := s)
        (by rw [hcB_rew]; linarith) (by rw [hcB_rew]; linarith)
      simpa only [hcB_rew] using h
    have hdBt : HasDerivAt (fun x => binEnt (cB true x))
        ((2 * β) * (Real.log (1 - cB true s) - Real.log (cB true s))) s := by
      have h := hasDerivAt_binEnt_affine (a := 1 / 2 + α * bsign true - β) (b := 2 * β) (t := s)
        (by rw [hcB_rew]; linarith) (by rw [hcB_rew]; linarith)
      simpa only [hcB_rew] using h
    exact (hdA.sub (hdBf.const_mul (q false))).sub (hdBt.const_mul (q true))
  have hf' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' s) s := by
    intro s hs
    have hA := hcA_bounds s hs
    have hBf := hcB_bounds false s hs
    have hBt := hcB_bounds true s hs
    have hdA : HasDerivAt (fun x => (2 * α) * (Real.log (1 - cA x) - Real.log (cA x)))
        (-((2 * α) ^ 2 / (cA s * (1 - cA s)))) s := by
      have h := hasDerivAt_binEnt_affine' (a := 1 / 2 + β * μ - α) (b := 2 * α) (t := s)
        (by rw [hcA_rew]; linarith) (by rw [hcA_rew]; linarith)
      simpa only [hcA_rew] using h
    have hdBf : HasDerivAt (fun x => (2 * β) * (Real.log (1 - cB false x) - Real.log (cB false x)))
        (-((2 * β) ^ 2 / (cB false s * (1 - cB false s)))) s := by
      have h := hasDerivAt_binEnt_affine' (a := 1 / 2 + α * bsign false - β) (b := 2 * β) (t := s)
        (by rw [hcB_rew]; linarith) (by rw [hcB_rew]; linarith)
      simpa only [hcB_rew] using h
    have hdBt : HasDerivAt (fun x => (2 * β) * (Real.log (1 - cB true x) - Real.log (cB true x)))
        (-((2 * β) ^ 2 / (cB true s * (1 - cB true s)))) s := by
      have h := hasDerivAt_binEnt_affine' (a := 1 / 2 + α * bsign true - β) (b := 2 * β) (t := s)
        (by rw [hcB_rew]; linarith) (by rw [hcB_rew]; linarith)
      simpa only [hcB_rew] using h
    exact (hdA.sub (hdBf.const_mul (q false))).sub (hdBt.const_mul (q true))
  have hf''_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, f'' s ≤ 0 := by
    intro s hs
    have hA := hcA_bounds s hs
    have hA_prod_pos : 0 < cA s * (1 - cA s) := mul_pos (by linarith) (by linarith)
    have hA_prod_le : cA s * (1 - cA s) ≤ 1 / 4 := by nlinarith [sq_nonneg (cA s - 1 / 2)]
    have hA_term : (1 : ℝ) / 4 ≤ (2 * α) ^ 2 / (cA s * (1 - cA s)) := by
      rw [le_div_iff₀ hA_prod_pos]
      norm_num [α]
      nlinarith
    have hB_bound : ∀ x₂ : Bool,
        (2 * β) ^ 2 / (cB x₂ s * (1 - cB x₂ s)) ≤ 64 / 319 := by
      intro x₂
      have hb := hcB_bounds x₂ s hs
      have hprod_ge : (319 : ℝ) / 1600 ≤ cB x₂ s * (1 - cB x₂ s) := by
        nlinarith [hb.1, hb.2]
      have hprod_pos : 0 < cB x₂ s * (1 - cB x₂ s) := by linarith
      rw [div_le_iff₀ hprod_pos]
      norm_num [β]
      nlinarith
    have hBf_term := hB_bound false
    have hBt_term := hB_bound true
    dsimp only [f'']
    nlinarith [hq_nonneg false, hq_nonneg true, hq_sum, hA_term, hBf_term, hBt_term]
  have hsum_le : ∑ u : Fin m, w u * f (t u) ≤ f T := by
    calc
      ∑ u : Fin m, w u * f (t u)
          ≤ ∑ u : Fin m, w u * (f T + f' T * (t u - T)) := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            exact mul_le_mul_of_nonneg_left
              (le_tangent_of_hasDerivAt₂_nonpos hf hf' hf''_nonpos (ht_mem u) hT_mem)
              (hw_nonneg u)
      _ = (∑ u : Fin m, w u) * f T + f' T * ((∑ u : Fin m, w u * t u) - (∑ u : Fin m, w u) * T) := by
            have : ∀ u : Fin m,
                w u * (f T + f' T * (t u - T)) =
                w u * f T + f' T * (w u * t u - w u * T) := fun u => by ring
            simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
              Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = f T := by
            rw [hw_sum]
            change 1 * f T + f' T * (T - 1 * T) = f T
            ring
  rw [hI_UY1, hI_UY2]
  have hdiff :
      (binEnt (cA T) - ∑ u : Fin m, w u * binEnt (cA (t u))) -
        ((∑ x₂ : Bool, q x₂ * binEnt (cB x₂ T)) -
          ∑ u : Fin m, w u * (∑ x₂ : Bool, q x₂ * binEnt (cB x₂ (t u)))) =
      f T - ∑ u : Fin m, w u * f (t u) := by
    simp only [Fintype.sum_bool, f]
    have : ∀ u : Fin m,
        w u * (binEnt (cA (t u)) - q false * binEnt (cB false (t u)) -
          q true * binEnt (cB true (t u))) =
        w u * binEnt (cA (t u)) -
          w u * (q true * binEnt (cB true (t u)) + q false * binEnt (cB false (t u))) :=
      fun u => by ring
    simp_rw [this, Finset.sum_sub_distrib]
    ring
  linarith

private lemma W_weak_swap : WeakInDirection (swapUsers W) := by
  rw [swapUsers_W]
  exact W_weak

/-! ### Section 5: Global Upper Bound `hanKobayashiSum W ≤ 1939 / 30624` -/

/-- Pure quartic polynomial bound on `[-1, 1]²`, factored out for fast arithmetic. -/
private lemma poly_sum_le {lam mu : ℝ}
    (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) (hmu : mu ∈ Set.Icc (-1 : ℝ) 1) :
    let K : ℝ := 6400 / 319
    α ^ 2 * (1 - lam ^ 2) *
      (2 + (K / 12) * (6 * β ^ 2 * mu ^ 2 + 4 * α * β * lam * mu + α ^ 2 * (1 + lam ^ 2))) +
    α ^ 2 * (1 - mu ^ 2) *
      (2 + (K / 12) * (6 * β ^ 2 * lam ^ 2 + 4 * α * β * mu * lam + α ^ 2 * (1 + mu ^ 2))) ≤
    1939 / 30624 := by
  intro K
  have h1l : 0 ≤ 1 - lam ^ 2 := by nlinarith [hlam.1, hlam.2]
  have h1m : 0 ≤ 1 - mu ^ 2 := by nlinarith [hmu.1, hmu.2]
  have hlm_abs : -((lam ^ 2 + mu ^ 2) / 2) ≤ lam * mu ∧ lam * mu ≤ (lam ^ 2 + mu ^ 2) / 2 := by
    constructor <;> nlinarith [sq_nonneg (lam + mu), sq_nonneg (lam - mu)]
  have hcross : lam * mu * ((1 - lam ^ 2) + (1 - mu ^ 2)) ≤ lam ^ 2 + mu ^ 2 := by
    have hsum_le2 : (1 - lam ^ 2) + (1 - mu ^ 2) ≤ 2 := by nlinarith [sq_nonneg lam, sq_nonneg mu]
    have hsum_nn : 0 ≤ (1 - lam ^ 2) + (1 - mu ^ 2) := add_nonneg h1l h1m
    nlinarith [hlm_abs.1, hlm_abs.2, hsum_le2, hsum_nn]
  have hquad : (1 - lam ^ 2) * mu ^ 2 + (1 - mu ^ 2) * lam ^ 2 ≤ lam ^ 2 + mu ^ 2 := by
    nlinarith [sq_nonneg lam, sq_nonneg mu, mul_nonneg (sq_nonneg lam) (sq_nonneg mu)]
  have hquart : (1 - lam ^ 2) * (1 + lam ^ 2) + (1 - mu ^ 2) * (1 + mu ^ 2) ≤ 2 := by
    have h1 : (1 - lam ^ 2) * (1 + lam ^ 2) = 1 - lam ^ 4 := by ring
    have h2 : (1 - mu ^ 2) * (1 + mu ^ 2) = 1 - mu ^ 4 := by ring
    nlinarith [sq_nonneg (lam ^ 2), sq_nonneg (mu ^ 2)]
  have hsplit :
      α ^ 2 * (1 - lam ^ 2) *
        (2 + (K / 12) * (6 * β ^ 2 * mu ^ 2 + 4 * α * β * lam * mu + α ^ 2 * (1 + lam ^ 2))) +
      α ^ 2 * (1 - mu ^ 2) *
        (2 + (K / 12) * (6 * β ^ 2 * lam ^ 2 + 4 * α * β * mu * lam + α ^ 2 * (1 + mu ^ 2))) =
      4 * α ^ 2 - 2 * α ^ 2 * (lam ^ 2 + mu ^ 2) +
        (K / 12) * α ^ 2 * (6 * β ^ 2 * ((1 - lam ^ 2) * mu ^ 2 + (1 - mu ^ 2) * lam ^ 2) +
          4 * α * β * (lam * mu * ((1 - lam ^ 2) + (1 - mu ^ 2))) +
          α ^ 2 * ((1 - lam ^ 2) * (1 + lam ^ 2) + (1 - mu ^ 2) * (1 + mu ^ 2))) := by ring
  rw [hsplit]
  dsimp only [α, β, K]
  have hnn : 0 ≤ lam ^ 2 + mu ^ 2 := add_nonneg (sq_nonneg lam) (sq_nonneg mu)
  linarith

/-- Concavity upper bound for a single binary-input MI on `[-1, 1]²`. -/
private lemma single_MI_poly_le {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    let K : ℝ := 6400 / 319
    binEnt (1 / 2 + (β * y + α * x))
      - ((1 + x) / 2) * binEnt (1 / 2 + (β * y + α))
      - ((1 - x) / 2) * binEnt (1 / 2 + (β * y - α)) ≤
    α ^ 2 * (1 - x ^ 2) *
      (2 + (K / 12) * (6 * β ^ 2 * y ^ 2 + 4 * α * β * x * y + α ^ 2 * (1 + x ^ 2))) := by
  intro K
  let P : ℝ → ℝ := fun u => 2 * u ^ 2 + (K / 12) * u ^ 4
  let ϕ : ℝ → ℝ := fun u => -binEnt (1 / 2 + u) - P u
  let ϕ' : ℝ → ℝ := fun u =>
    -(Real.log (1 - (1 / 2 + u)) - Real.log (1 / 2 + u)) - (4 * u + (K / 3) * u ^ 3)
  let ϕ'' : ℝ → ℝ := fun u =>
    1 / ((1 / 2 + u) * (1 - (1 / 2 + u))) - (4 + K * u ^ 2)
  have hϕ : ∀ u ∈ Set.Icc (-(9 : ℝ) / 40) (9 / 40), HasDerivAt ϕ (ϕ' u) u := by
    intro u hu
    have h0 : 0 < 1 / 2 + 1 * u := by linarith [hu.1]
    have h1 : 1 / 2 + 1 * u < 1 := by linarith [hu.2]
    have hbe0 : HasDerivAt (fun s => binEnt (1 / 2 + s))
        (Real.log (1 - (1 / 2 + u)) - Real.log (1 / 2 + u)) u := by
      simpa only [one_mul] using hasDerivAt_binEnt_affine (a := 1 / 2) (b := 1) (t := u) h0 h1
    have hbe : HasDerivAt (fun s => -binEnt (1 / 2 + s))
        (-(Real.log (1 - (1 / 2 + u)) - Real.log (1 / 2 + u))) u := hbe0.neg
    have hP : HasDerivAt P (4 * u + (K / 3) * u ^ 3) u := by
      have hsq : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (2 * (2 * u ^ 1)) u :=
        (hasDerivAt_pow 2 u).const_mul 2
      have hqd : HasDerivAt (fun s : ℝ => (K / 12) * s ^ 4) ((K / 12) * (4 * u ^ 3)) u :=
        (hasDerivAt_pow 4 u).const_mul (K / 12)
      exact (hsq.add hqd).congr_deriv (by ring)
    exact hbe.sub hP
  have hϕ' : ∀ u ∈ Set.Icc (-(9 : ℝ) / 40) (9 / 40), HasDerivAt ϕ' (ϕ'' u) u := by
    intro u hu
    have h0 : 0 < 1 / 2 + 1 * u := by linarith [hu.1]
    have h1 : 1 / 2 + 1 * u < 1 := by linarith [hu.2]
    have hbe0' : HasDerivAt (fun s => Real.log (1 - (1 / 2 + s)) - Real.log (1 / 2 + s))
        (-(1 / ((1 / 2 + u) * (1 - (1 / 2 + u))))) u := by
      simpa only [one_mul, one_pow] using
        hasDerivAt_binEnt_affine' (a := 1 / 2) (b := 1) (t := u) h0 h1
    have hbe' : HasDerivAt (fun s => -(Real.log (1 - (1 / 2 + s)) - Real.log (1 / 2 + s)))
        (1 / ((1 / 2 + u) * (1 - (1 / 2 + u)))) u :=
      hbe0'.neg.congr_deriv (by ring)
    have hP' : HasDerivAt (fun s : ℝ => 4 * s + (K / 3) * s ^ 3) (4 + K * u ^ 2) u := by
      have hl : HasDerivAt (fun s : ℝ => 4 * s) (4 * 1) u := (hasDerivAt_id u).const_mul (4 : ℝ)
      have hc : HasDerivAt (fun s : ℝ => (K / 3) * s ^ 3) ((K / 3) * (3 * u ^ 2)) u :=
        (hasDerivAt_pow 3 u).const_mul (K / 3)
      exact (hl.add hc).congr_deriv (by ring)
    exact hbe'.sub hP'
  have hϕ''_nonpos : ∀ u ∈ Set.Icc (-(9 : ℝ) / 40) (9 / 40), ϕ'' u ≤ 0 := by
    intro u hu
    have hden_pos : 0 < (1 / 2 + u) * (1 - (1 / 2 + u)) :=
      mul_pos (by linarith [hu.1]) (by linarith [hu.2])
    have hu2 : u ^ 2 ≤ 81 / 1600 := by nlinarith [hu.1, hu.2]
    dsimp only [ϕ'', K]
    rw [sub_nonpos, div_le_iff₀ hden_pos]
    have hprod : (1 / 2 + u) * (1 - (1 / 2 + u)) = 1 / 4 - u ^ 2 := by ring
    rw [hprod]
    nlinarith [sq_nonneg u, hu2]
  have hu_plus : β * y + α ∈ Set.Icc (-(9 : ℝ) / 40) (9 / 40) := by
    dsimp only [α, β]; constructor <;> linarith [hy.1, hy.2]
  have hu_minus : β * y - α ∈ Set.Icc (-(9 : ℝ) / 40) (9 / 40) := by
    dsimp only [α, β]; constructor <;> linarith [hy.1, hy.2]
  have hu_mid : β * y + α * x ∈ Set.Icc (-(9 : ℝ) / 40) (9 / 40) := by
    dsimp only [α, β]; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  have h1 := le_tangent_of_hasDerivAt₂_nonpos hϕ hϕ' hϕ''_nonpos hu_plus hu_mid
  have h2 := le_tangent_of_hasDerivAt₂_nonpos hϕ hϕ' hϕ''_nonpos hu_minus hu_mid
  have hw1 : 0 ≤ (1 + x) / 2 := by linarith [hx.1]
  have hw2 : 0 ≤ (1 - x) / 2 := by linarith [hx.2]
  have hcomb :
      ((1 + x) / 2) * ϕ (β * y + α) + ((1 - x) / 2) * ϕ (β * y - α) ≤ ϕ (β * y + α * x) := by
    have h1' := mul_le_mul_of_nonneg_left h1 hw1
    have h2' := mul_le_mul_of_nonneg_left h2 hw2
    have hlin :
        ((1 + x) / 2) * (ϕ (β * y + α * x) + ϕ' (β * y + α * x) * (β * y + α - (β * y + α * x))) +
        ((1 - x) / 2) * (ϕ (β * y + α * x) + ϕ' (β * y + α * x) * (β * y - α - (β * y + α * x))) =
        ϕ (β * y + α * x) := by ring
    linarith
  have hP_id :
      ((1 + x) / 2) * P (β * y + α) + ((1 - x) / 2) * P (β * y - α) - P (β * y + α * x) =
      α ^ 2 * (1 - x ^ 2) *
        (2 + (K / 12) * (6 * β ^ 2 * y ^ 2 + 4 * α * β * x * y + α ^ 2 * (1 + x ^ 2))) := by
    dsimp only [P]
    ring
  dsimp only [ϕ] at hcomb
  linarith

private lemma rateSum_W_le (p q : Bool → ℝ) (hp : IsLaw p) (hq : IsLaw q) :
    rateSum W p q ≤ 1939 / 30624 := by
  unfold rateSum
  dsimp only
  set law : (Bool × Bool) × (Bool × Bool) → ℝ := fun z => p z.1.1 * q z.1.2 * W z.1 z.2
  have hp_nonneg : ∀ a, 0 ≤ p a := hp.1
  have hq_nonneg : ∀ b, 0 ≤ q b := hq.1
  have hp_sum : p true + p false = 1 := by simpa [Fintype.sum_bool] using hp.2
  have hq_sum : q true + q false = 1 := by simpa [Fintype.sum_bool] using hq.2
  have hp_false : p false = 1 - p true := by linarith
  have hq_false : q false = 1 - q true := by linarith
  set lam : ℝ := 2 * p true - 1
  set mu : ℝ := 2 * q true - 1
  have hlam : lam ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hp_nonneg true, hp_nonneg false]
  have hmu : mu ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hq_nonneg true, hq_nonneg false]
  have hp_true_eq : p true = (1 + lam) / 2 := by dsimp only [lam]; ring
  have hp_false_eq : p false = (1 - lam) / 2 := by dsimp only [lam]; linarith
  have hq_true_eq : q true = (1 + mu) / 2 := by dsimp only [mu]; ring
  have hq_false_eq : q false = (1 - mu) / 2 := by dsimp only [mu]; linarith
  have hpm_X1 : ∀ x₁, pushMass law (fun z => z.1.1) x₁ = p x₁ := by
    intro x₁
    unfold pushMass
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x₁]
    · simp only [ite_true, law]
      have h2 : ∀ x₂ : Bool,
          ∑ y₁ : Bool, ∑ y₂ : Bool, p x₁ * q x₂ * W (x₁, x₂) (y₁, y₂) = p x₁ * q x₂ := by
        intro x₂
        simp_rw [← Finset.mul_sum, W_sum_y2, W₁_sum, mul_one]
      simp_rw [h2, ← Finset.mul_sum, hq.2, mul_one]
    · intro x₁' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpm_X2 : ∀ x₂, pushMass law (fun z => z.1.2) x₂ = q x₂ := by
    intro x₂
    unfold pushMass
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    trans (∑ x₁ : Bool, p x₁ * q x₂)
    · refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_eq_single x₂]
      · simp only [ite_true, law]
        simp_rw [← Finset.mul_sum, W_sum_y2, W₁_sum, mul_one]
      · intro x₂' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [← Finset.sum_mul, hp.2, one_mul]
  let r1 : Bool → ℝ := fun x₁ => 1 / 2 + β * mu + α * bsign x₁
  let r2 : Bool → ℝ := fun x₂ => 1 / 2 + β * lam + α * bsign x₂
  have hpm_X1Y1 : ∀ x₁ y₁,
      pushMass law (fun z => (z.1.1, z.2.1)) (x₁, y₁) =
        p x₁ * (if y₁ then r1 x₁ else 1 - r1 x₁) := by
    intro x₁ y₁
    unfold pushMass
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x₁]
    · simp only [Prod.mk.injEq, true_and, law]
      trans (∑ x₂ : Bool, p x₁ * (q x₂ * W₁ x₁ x₂ y₁))
      · refine Finset.sum_congr rfl (fun x₂ _ => ?_)
        rw [Finset.sum_eq_single y₁]
        · simp only [ite_true]
          rw [← Finset.mul_sum, W_sum_y2, mul_assoc]
        · intro y₁' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [← Finset.mul_sum]
        congr 1
        cases x₁ <;> cases y₁ <;>
          simp [W₁, pBit, r1, bsign, mu, hq_false] <;> ring
    · intro x₁' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpm_Y1 : ∀ y₁,
      pushMass law (fun z => z.2.1) y₁ =
        if y₁ then (1 / 2 + β * mu + α * lam) else 1 - (1 / 2 + β * mu + α * lam) := by
    intro y₁
    rw [pushMass_snd law (fun z => z.1.1) (fun z => z.2.1) y₁]
    simp_rw [hpm_X1Y1]
    cases y₁ <;> simp [r1, bsign, hp_true_eq, hp_false_eq] <;> ring
  have hpm_X2Y2 : ∀ x₂ y₂,
      pushMass law (fun z => (z.1.2, z.2.2)) (x₂, y₂) =
        q x₂ * (if y₂ then r2 x₂ else 1 - r2 x₂) := by
    intro x₂ y₂
    unfold pushMass
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    trans (∑ x₁ : Bool, p x₁ * (q x₂ * W₁ x₂ x₁ y₂))
    · refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_eq_single x₂]
      · simp only [Prod.mk.injEq, true_and]
        trans (∑ y₁ : Bool, p x₁ * q x₂ * W (x₁, x₂) (y₁, y₂))
        · refine Finset.sum_congr rfl (fun y₁ _ => ?_)
          rw [Finset.sum_eq_single y₂]
          · simp [law]
          · intro y₂' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [← Finset.mul_sum, W_sum_y1, mul_assoc]
      · intro x₂' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hpull : ∑ x₁ : Bool, p x₁ * (q x₂ * W₁ x₂ x₁ y₂) =
          q x₂ * ∑ x₁ : Bool, p x₁ * W₁ x₂ x₁ y₂ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x₁ _ => by ring)
      rw [hpull]
      congr 1
      cases x₂ <;> cases y₂ <;>
        simp [W₁, pBit, r2, bsign, lam, hp_false] <;> ring
  have hpm_Y2 : ∀ y₂,
      pushMass law (fun z => z.2.2) y₂ =
        if y₂ then (1 / 2 + β * lam + α * mu) else 1 - (1 / 2 + β * lam + α * mu) := by
    intro y₂
    rw [pushMass_snd law (fun z => z.1.2) (fun z => z.2.2) y₂]
    simp_rw [hpm_X2Y2]
    cases y₂ <;> simp [r2, bsign, hq_true_eq, hq_false_eq] <;> ring
  have hI1 :
      mutualInfo law (fun z => z.1.1) (fun z => z.2.1) =
        binEnt (1 / 2 + (β * mu + α * lam))
          - ((1 + lam) / 2) * binEnt (1 / 2 + (β * mu + α))
          - ((1 - lam) / 2) * binEnt (1 / 2 + (β * mu - α)) := by
    unfold mutualInfo entropy
    have hX1 : -∑ x₁ : Bool, pushMass law (fun z => z.1.1) x₁ *
        Real.log (pushMass law (fun z => z.1.1) x₁) = -∑ x₁ : Bool, p x₁ * Real.log (p x₁) := by
      simp [hpm_X1]
    have hY1 : -∑ y₁ : Bool, pushMass law (fun z => z.2.1) y₁ *
        Real.log (pushMass law (fun z => z.2.1) y₁) = binEnt (1 / 2 + (β * mu + α * lam)) := by
      simp [hpm_Y1, binEnt, add_assoc]
    have hX1Y1 : -∑ z : Bool × Bool, pushMass law (fun w => (w.1.1, w.2.1)) z *
        Real.log (pushMass law (fun w => (w.1.1, w.2.1)) z) =
        (-∑ x₁ : Bool, p x₁ * Real.log (p x₁)) + ∑ x₁ : Bool, p x₁ * binEnt (r1 x₁) := by
      rw [Fintype.sum_prod_type]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      simp only [Fintype.sum_bool, hpm_X1Y1, ite_true, Bool.false_eq_true, ite_false]
      have hr0 : 0 < r1 x₁ := by
        cases x₁ <;> dsimp only [r1, α, β, bsign] <;> linarith [hmu.1, hmu.2]
      have hr1 : r1 x₁ < 1 := by
        cases x₁ <;> dsimp only [r1, α, β, bsign] <;> linarith [hmu.1, hmu.2]
      exact mul_log_split (hp_nonneg x₁) hr0 hr1
    rw [hX1, hY1, hX1Y1]
    simp only [Fintype.sum_bool, r1, bsign, hp_true_eq, hp_false_eq]
    have he1 : 1 / 2 + β * mu + α * 1 = 1 / 2 + (β * mu + α) := by ring
    have he2 : 1 / 2 + β * mu + α * -1 = 1 / 2 + (β * mu - α) := by ring
    rw [he1, he2]
    ring
  have hI2 :
      mutualInfo law (fun z => z.1.2) (fun z => z.2.2) =
        binEnt (1 / 2 + (β * lam + α * mu))
          - ((1 + mu) / 2) * binEnt (1 / 2 + (β * lam + α))
          - ((1 - mu) / 2) * binEnt (1 / 2 + (β * lam - α)) := by
    unfold mutualInfo entropy
    have hX2 : -∑ x₂ : Bool, pushMass law (fun z => z.1.2) x₂ *
        Real.log (pushMass law (fun z => z.1.2) x₂) = -∑ x₂ : Bool, q x₂ * Real.log (q x₂) := by
      simp [hpm_X2]
    have hY2 : -∑ y₂ : Bool, pushMass law (fun z => z.2.2) y₂ *
        Real.log (pushMass law (fun z => z.2.2) y₂) = binEnt (1 / 2 + (β * lam + α * mu)) := by
      simp [hpm_Y2, binEnt, add_assoc]
    have hX2Y2 : -∑ z : Bool × Bool, pushMass law (fun w => (w.1.2, w.2.2)) z *
        Real.log (pushMass law (fun w => (w.1.2, w.2.2)) z) =
        (-∑ x₂ : Bool, q x₂ * Real.log (q x₂)) + ∑ x₂ : Bool, q x₂ * binEnt (r2 x₂) := by
      rw [Fintype.sum_prod_type]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      simp only [Fintype.sum_bool, hpm_X2Y2, ite_true, Bool.false_eq_true, ite_false]
      have hr0 : 0 < r2 x₂ := by
        cases x₂ <;> dsimp only [r2, α, β, bsign] <;> linarith [hlam.1, hlam.2]
      have hr1 : r2 x₂ < 1 := by
        cases x₂ <;> dsimp only [r2, α, β, bsign] <;> linarith [hlam.1, hlam.2]
      exact mul_log_split (hq_nonneg x₂) hr0 hr1
    rw [hX2, hY2, hX2Y2]
    simp only [Fintype.sum_bool, r2, bsign, hq_true_eq, hq_false_eq]
    have he1 : 1 / 2 + β * lam + α * 1 = 1 / 2 + (β * lam + α) := by ring
    have he2 : 1 / 2 + β * lam + α * -1 = 1 / 2 + (β * lam - α) := by ring
    rw [he1, he2]
    ring
  rw [hI1, hI2]
  have hb1 := single_MI_poly_le hlam hmu
  have hb2 := single_MI_poly_le hmu hlam
  have hpoly := poly_sum_le hlam hmu
  dsimp only at hb1 hb2 hpoly
  linarith

private lemma hanKobayashiSum_W_le : hanKobayashiSum W ≤ 1939 / 30624 := by
  unfold hanKobayashiSum
  refine csSup_le ?_ ?_
  · refine ⟨rateSum W (fun _ => 1 / 2) (fun _ => 1 / 2),
      fun _ => 1 / 2, fun _ => 1 / 2, ?_, ?_, rfl⟩
    · exact ⟨fun _ => by norm_num, by norm_num [Fintype.sum_bool]⟩
    · exact ⟨fun _ => by norm_num, by norm_num [Fintype.sum_bool]⟩
  · rintro r ⟨p, q, hp, hq, rfl⟩
    exact rateSum_W_le p q hp hq

/-! ### Section 6: Upper Bound (`BddAbove`) for `sumCapacity W` -/

private lemma entropy_le_log_card {Ω A : Type*} [Fintype Ω] [Fintype A] [Nonempty A]
    (p : Ω → ℝ) (hp : IsLaw p) (a : Ω → A) :
    entropy p a ≤ Real.log (Fintype.card A) := by
  have hm_nonneg : ∀ x : A, 0 ≤ pushMass p a x := by
    intro x
    unfold pushMass
    exact Finset.sum_nonneg (fun w _ => by split_ifs <;> [exact hp.1 w; exact le_rfl])
  have hm_sum : ∑ x : A, pushMass p a x = 1 := by
    unfold pushMass
    rw [Finset.sum_comm]
    trans (∑ w : Ω, p w)
    · refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Finset.sum_eq_single (a w)]
      · rw [if_pos rfl]
      · intro x _ hne; rw [if_neg (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact hp.2
  have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := A)
  have hterm : ∀ x : A,
      -(pushMass p a x * Real.log (pushMass p a x)) -
        pushMass p a x * Real.log (Fintype.card A) ≤
      1 / (Fintype.card A : ℝ) - pushMass p a x := by
    intro x
    rcases eq_or_lt_of_le (hm_nonneg x) with hx0 | hxpos
    · rw [← hx0]
      simp only [zero_mul, sub_zero, neg_zero]
      exact div_nonneg zero_le_one hcard_pos.le
    · have harg_pos : 0 < 1 / ((Fintype.card A : ℝ) * pushMass p a x) :=
        div_pos one_pos (mul_pos hcard_pos hxpos)
      have hlog := Real.log_le_sub_one_of_pos harg_pos
      have hmul := mul_le_mul_of_nonneg_left hlog hxpos.le
      have hlhs :
          pushMass p a x * Real.log (1 / ((Fintype.card A : ℝ) * pushMass p a x)) =
          -(pushMass p a x * Real.log (pushMass p a x)) -
            pushMass p a x * Real.log (Fintype.card A) := by
        rw [one_div, Real.log_inv, Real.log_mul hcard_pos.ne' hxpos.ne']
        ring
      have hrhs :
          pushMass p a x * (1 / ((Fintype.card A : ℝ) * pushMass p a x) - 1) =
          1 / (Fintype.card A : ℝ) - pushMass p a x := by
        field_simp [hxpos.ne', hcard_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hterm x)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_neg_distrib, hm_sum, one_mul] at hsum
  have hconst : ∑ _x : A, (1 / (Fintype.card A : ℝ)) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']
  rw [hconst] at hsum
  unfold entropy
  linarith

private lemma entropy_le_entropy_pair {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (a : Ω → A) (b : Ω → B) :
    entropy p b ≤ entropy p (fun w => (a w, b w)) := by
  unfold entropy
  rw [Fintype.sum_prod_type_right]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum (fun y _ => ?_)
  rw [← Finset.sum_neg_distrib]
  have hmarg : pushMass p b y = ∑ x : A, pushMass p (fun w => (a w, b w)) (x, y) :=
    pushMass_snd p a b y
  have hterm : ∀ x : A,
      -(pushMass p (fun w => (a w, b w)) (x, y) * Real.log (pushMass p b y)) ≤
      -(pushMass p (fun w => (a w, b w)) (x, y) *
        Real.log (pushMass p (fun w => (a w, b w)) (x, y))) := by
    intro x
    have hxy_nn : 0 ≤ pushMass p (fun w => (a w, b w)) (x, y) := by
      unfold pushMass
      exact Finset.sum_nonneg (fun w _ => by split_ifs <;> [exact hp w; exact le_rfl])
    rcases eq_or_lt_of_le hxy_nn with h0 | hpos
    · rw [← h0]; simp
    · have hle : pushMass p (fun w => (a w, b w)) (x, y) ≤ pushMass p b y := by
        rw [hmarg]
        exact Finset.single_le_sum (f := fun x' => pushMass p (fun w => (a w, b w)) (x', y))
          (fun x' _ => Finset.sum_nonneg (fun w _ => by split_ifs <;> [exact hp w; exact le_rfl]))
          (Finset.mem_univ x)
      have hlog : Real.log (pushMass p (fun w => (a w, b w)) (x, y)) ≤
          Real.log (pushMass p b y) := Real.log_le_log hpos hle
      nlinarith
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hterm x)
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← hmarg] at hsum
  exact hsum

private def blockOutputEquiv (n : ℕ) :
    ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) where
  toFun y i := (y.1 i, y.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv y := by cases y; rfl
  right_inv f := by funext i; exact Prod.eta (f i)

private lemma blockChannel_isChannel (n : ℕ) : IsChannel (blockChannel W n) := by
  intro x
  constructor
  · intro y
    exact Finset.prod_nonneg (fun i _ => (W_isChannel (x.1 i, x.2 i)).1 (y.1 i, y.2 i))
  · unfold blockChannel
    have heq :
        (∑ y : (Fin n → Bool) × (Fin n → Bool),
          ∏ i : Fin n, W (x.1 i, x.2 i) (y.1 i, y.2 i)) =
        ∏ i : Fin n, ∑ yi : Bool × Bool, W (x.1 i, x.2 i) yi := by
      rw [Fintype.prod_sum]
      exact Fintype.sum_equiv (blockOutputEquiv n) _ _ (fun _ => rfl)
    rw [heq]
    exact Finset.prod_eq_one (fun i _ => (W_isChannel (x.1 i, x.2 i)).2)

private lemma sumCapacity_W_bddAbove :
    BddAbove {r | ∃ n : ℕ, 0 < n ∧
      ∃ (p : (Fin n → Bool) → ℝ) (q : (Fin n → Bool) → ℝ),
        IsLaw p ∧ IsLaw q ∧ r = rateSum (blockChannel W n) p q / (n : ℝ)} := by
  refine ⟨2 * Real.log 2, ?_⟩
  rintro r ⟨n, hn, p, q, hp, hq, rfl⟩
  unfold rateSum
  dsimp only
  set law : ((Fin n → Bool) × (Fin n → Bool)) × ((Fin n → Bool) × (Fin n → Bool)) → ℝ :=
    fun z => p z.1.1 * q z.1.2 * blockChannel W n z.1 z.2
  have hlaw : IsLaw law := by
    constructor
    · intro z
      exact mul_nonneg (mul_nonneg (hp.1 z.1.1) (hq.1 z.1.2))
        ((blockChannel_isChannel n z.1).1 z.2)
    · rw [Fintype.sum_prod_type]
      simp_rw [law, ← Finset.mul_sum, fun x => (blockChannel_isChannel n x).2, mul_one,
        Fintype.sum_prod_type, ← Finset.mul_sum, hq.2, mul_one, hp.2]
  have hMI1 : mutualInfo law (fun z => z.1.1) (fun z => z.2.1) ≤ (n : ℝ) * Real.log 2 := by
    unfold mutualInfo
    have hpair := entropy_le_entropy_pair law hlaw.1 (fun z => z.1.1) (fun z => z.2.1)
    have hcard := entropy_le_log_card law hlaw (fun z => z.1.1)
    have hcard_eq : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp
    rw [hcard_eq, Real.log_pow] at hcard
    linarith
  have hMI2 : mutualInfo law (fun z => z.1.2) (fun z => z.2.2) ≤ (n : ℝ) * Real.log 2 := by
    unfold mutualInfo
    have hpair := entropy_le_entropy_pair law hlaw.1 (fun z => z.1.2) (fun z => z.2.2)
    have hcard := entropy_le_log_card law hlaw (fun z => z.1.2)
    have hcard_eq : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp
    rw [hcard_eq, Real.log_pow] at hcard
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ hn_pos]
  linarith

/-! ### Section 7: `n = 2` Orthogonal-Spreading Lower Bound `sumCapacity W ≥ L > U` -/

/-- Pattern-matched constructor `Bool → Bool → (Fin 2 → Bool)` so evaluation at `0, 1` is `rfl`. -/
private def pairToFin2 (a b : Bool) : Fin 2 → Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun f := (f 0, f 1)
  invFun p := pairToFin2 p.1 p.2
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    cases p; rfl

/-- Anti-correlated 2-letter law `pAnti` uniform on `{(T,F), (F,T)}`. -/
private def pAnti (x : Fin 2 → Bool) : ℝ :=
  if x 0 ≠ x 1 then 1 / 2 else 0

/-- Repetition 2-letter law `pRep` uniform on `{(T,T), (F,F)}`. -/
private def pRep (x : Fin 2 → Bool) : ℝ :=
  if x 0 = x 1 then 1 / 2 else 0

private lemma sum_fin2Bool {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    ∑ x : Fin 2 → Bool, g x =
      g (pairToFin2 true true) + g (pairToFin2 true false) +
      g (pairToFin2 false true) + g (pairToFin2 false false) := by
  rw [← fin2BoolEquiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, fin2BoolEquiv, Equiv.coe_fn_symm_mk]
  ac_rfl

private lemma pAnti_isLaw : IsLaw pAnti := by
  constructor
  · intro x; unfold pAnti; split_ifs <;> norm_num
  · rw [sum_fin2Bool]
    norm_num [pAnti, pairToFin2]

private lemma pRep_isLaw : IsLaw pRep := by
  constructor
  · intro x; unfold pRep; split_ifs <;> norm_num
  · rw [sum_fin2Bool]
    norm_num [pRep, pairToFin2]

/-- Elementary quartic lower bound for symmetric binary KL divergence on `[0, 1/4]`. -/
private lemma binKL_lower_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    2 * u ^ 2 + (4 / 3) * u ^ 4 ≤
      (1 / 2 + u) * Real.log (1 + 2 * u) + (1 / 2 - u) * Real.log (1 - 2 * u) := by
  let g : ℝ → ℝ := fun x =>
    -((1 / 2 + x) * Real.log (1 + 2 * x) + (1 / 2 - x) * Real.log (1 - 2 * x)) +
      (2 * x ^ 2 + (4 / 3) * x ^ 4)
  let g' : ℝ → ℝ := fun x =>
    -(Real.log (1 + 2 * x) - Real.log (1 - 2 * x)) + (4 * x + (16 / 3) * x ^ 3)
  let g'' : ℝ → ℝ := fun x =>
    -(4 / (1 - 4 * x ^ 2)) + (4 + 16 * x ^ 2)
  have hg : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), HasDerivAt g (g' x) x := by
    intro x hx
    have hp_pos : 0 < 1 + 2 * x := by linarith [hx.1]
    have hm_pos : 0 < 1 - 2 * x := by linarith [hx.2]
    have hlin1 : HasDerivAt (fun t => 1 + 2 * t) 2 x := hasDerivAt_affine_add 1 2 x
    have hlin2 : HasDerivAt (fun t => 1 - 2 * t) (-2) x := hasDerivAt_affine_sub 1 2 x
    have hl1 : HasDerivAt (fun t => Real.log (1 + 2 * t)) (2 / (1 + 2 * x)) x :=
      hlin1.log hp_pos.ne'
    have hl2 : HasDerivAt (fun t => Real.log (1 - 2 * t)) ((-2) / (1 - 2 * x)) x :=
      hlin2.log hm_pos.ne'
    have ha1 : HasDerivAt (fun t => 1 / 2 + t) 1 x := by
      simpa using hasDerivAt_affine_add (1 / 2) 1 x
    have ha2 : HasDerivAt (fun t => 1 / 2 - t) (-1) x := by
      simpa using hasDerivAt_affine_sub (1 / 2) 1 x
    have h1 := ha1.mul hl1
    have h2 := ha2.mul hl2
    have hkl : HasDerivAt
        (fun t => -((1 / 2 + t) * Real.log (1 + 2 * t) + (1 / 2 - t) * Real.log (1 - 2 * t)))
        (-(Real.log (1 + 2 * x) - Real.log (1 - 2 * x))) x :=
      (h1.add h2).neg.congr_deriv (by field_simp [hp_pos.ne', hm_pos.ne']; ring)
    have hpoly : HasDerivAt (fun t : ℝ => 2 * t ^ 2 + (4 / 3) * t ^ 4)
        (4 * x + (16 / 3) * x ^ 3) x := by
      have ha := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
      have hb := (hasDerivAt_pow 4 x).const_mul ((4 : ℝ) / 3)
      exact (ha.add hb).congr_deriv (by ring)
    exact hkl.add hpoly
  have hg' : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), HasDerivAt g' (g'' x) x := by
    intro x hx
    have hp_pos : 0 < 1 + 2 * x := by linarith [hx.1]
    have hm_pos : 0 < 1 - 2 * x := by linarith [hx.2]
    have hlin1 : HasDerivAt (fun t => 1 + 2 * t) 2 x := hasDerivAt_affine_add 1 2 x
    have hlin2 : HasDerivAt (fun t => 1 - 2 * t) (-2) x := hasDerivAt_affine_sub 1 2 x
    have hl1 : HasDerivAt (fun t => Real.log (1 + 2 * t)) (2 / (1 + 2 * x)) x :=
      hlin1.log hp_pos.ne'
    have hl2 : HasDerivAt (fun t => Real.log (1 - 2 * t)) ((-2) / (1 - 2 * x)) x :=
      hlin2.log hm_pos.ne'
    have hkl' : HasDerivAt (fun t => -(Real.log (1 + 2 * t) - Real.log (1 - 2 * t)))
        (-(4 / (1 - 4 * x ^ 2))) x := by
      have hfac : 1 - 4 * x ^ 2 = (1 + 2 * x) * (1 - 2 * x) := by ring
      exact (hl1.sub hl2).neg.congr_deriv
        (by rw [hfac]; field_simp [hp_pos.ne', hm_pos.ne']; ring)
    have hpoly' : HasDerivAt (fun t : ℝ => 4 * t + (16 / 3) * t ^ 3) (4 + 16 * x ^ 2) x := by
      have ha : HasDerivAt (fun t : ℝ => 4 * t) (4 * 1) x := (hasDerivAt_id x).const_mul (4 : ℝ)
      have hb := (hasDerivAt_pow 3 x).const_mul ((16 : ℝ) / 3)
      exact (ha.add hb).congr_deriv (by ring)
    exact hkl'.add hpoly'
  have hg''_nonpos : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), g'' x ≤ 0 := by
    intro x hx
    have hden : 0 < 1 - 4 * x ^ 2 := by nlinarith [hx.1, hx.2]
    dsimp only [g'']
    have hle : 4 + 16 * x ^ 2 ≤ 4 / (1 - 4 * x ^ 2) := by
      rw [le_div_iff₀ hden]
      nlinarith [sq_nonneg (x ^ 2)]
    linarith
  have htan := le_tangent_of_hasDerivAt₂_nonpos hg hg' hg''_nonpos ⟨hu0, hu1⟩ ⟨le_rfl, by norm_num⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp [g']
  rw [hg0, hg'0] at htan
  dsimp only [g] at htan
  linarith

private lemma rateSum_block2_ge :
    (13046075 : ℝ) / 205253787 ≤ rateSum (blockChannel W 2) pAnti pRep / 2 := by
  unfold rateSum
  dsimp only
  set law : ((Fin 2 → Bool) × (Fin 2 → Bool)) × ((Fin 2 → Bool) × (Fin 2 → Bool)) → ℝ :=
    fun z => pAnti z.1.1 * pRep z.1.2 * blockChannel W 2 z.1 z.2
  have hB_sum_y2 : ∀ x₁ x₂ y₁ : Fin 2 → Bool,
      ∑ y₂ : Fin 2 → Bool, blockChannel W 2 (x₁, x₂) (y₁, y₂) =
        W₁ (x₁ 0) (x₂ 0) (y₁ 0) * W₁ (x₁ 1) (x₂ 1) (y₁ 1) := by
    intro x₁ x₂ y₁
    rw [sum_fin2Bool]
    simp only [blockChannel, Fin.prod_univ_two, W, pairToFin2]
    have h0 : W₁ (x₂ 0) (x₁ 0) true + W₁ (x₂ 0) (x₁ 0) false = 1 := by
      simpa [Fintype.sum_bool] using W₁_sum (x₂ 0) (x₁ 0)
    have h1 : W₁ (x₂ 1) (x₁ 1) true + W₁ (x₂ 1) (x₁ 1) false = 1 := by
      simpa [Fintype.sum_bool] using W₁_sum (x₂ 1) (x₁ 1)
    have hfac :
        W₁ (x₁ 0) (x₂ 0) (y₁ 0) * W₁ (x₂ 0) (x₁ 0) true *
          (W₁ (x₁ 1) (x₂ 1) (y₁ 1) * W₁ (x₂ 1) (x₁ 1) true) +
        W₁ (x₁ 0) (x₂ 0) (y₁ 0) * W₁ (x₂ 0) (x₁ 0) true *
          (W₁ (x₁ 1) (x₂ 1) (y₁ 1) * W₁ (x₂ 1) (x₁ 1) false) +
        W₁ (x₁ 0) (x₂ 0) (y₁ 0) * W₁ (x₂ 0) (x₁ 0) false *
          (W₁ (x₁ 1) (x₂ 1) (y₁ 1) * W₁ (x₂ 1) (x₁ 1) true) +
        W₁ (x₁ 0) (x₂ 0) (y₁ 0) * W₁ (x₂ 0) (x₁ 0) false *
          (W₁ (x₁ 1) (x₂ 1) (y₁ 1) * W₁ (x₂ 1) (x₁ 1) false) =
        W₁ (x₁ 0) (x₂ 0) (y₁ 0) * W₁ (x₁ 1) (x₂ 1) (y₁ 1) *
          ((W₁ (x₂ 0) (x₁ 0) true + W₁ (x₂ 0) (x₁ 0) false) *
           (W₁ (x₂ 1) (x₁ 1) true + W₁ (x₂ 1) (x₁ 1) false)) := by ring
    rw [hfac, h0, h1, mul_one, mul_one]
  have hB_sum_y1 : ∀ x₁ x₂ y₂ : Fin 2 → Bool,
      ∑ y₁ : Fin 2 → Bool, blockChannel W 2 (x₁, x₂) (y₁, y₂) =
        W₁ (x₂ 0) (x₁ 0) (y₂ 0) * W₁ (x₂ 1) (x₁ 1) (y₂ 1) := by
    intro x₁ x₂ y₂
    rw [sum_fin2Bool]
    simp only [blockChannel, Fin.prod_univ_two, W, pairToFin2]
    have h0 : W₁ (x₁ 0) (x₂ 0) true + W₁ (x₁ 0) (x₂ 0) false = 1 := by
      simpa [Fintype.sum_bool] using W₁_sum (x₁ 0) (x₂ 0)
    have h1 : W₁ (x₁ 1) (x₂ 1) true + W₁ (x₁ 1) (x₂ 1) false = 1 := by
      simpa [Fintype.sum_bool] using W₁_sum (x₁ 1) (x₂ 1)
    have hfac :
        W₁ (x₁ 0) (x₂ 0) true * W₁ (x₂ 0) (x₁ 0) (y₂ 0) *
          (W₁ (x₁ 1) (x₂ 1) true * W₁ (x₂ 1) (x₁ 1) (y₂ 1)) +
        W₁ (x₁ 0) (x₂ 0) true * W₁ (x₂ 0) (x₁ 0) (y₂ 0) *
          (W₁ (x₁ 1) (x₂ 1) false * W₁ (x₂ 1) (x₁ 1) (y₂ 1)) +
        W₁ (x₁ 0) (x₂ 0) false * W₁ (x₂ 0) (x₁ 0) (y₂ 0) *
          (W₁ (x₁ 1) (x₂ 1) true * W₁ (x₂ 1) (x₁ 1) (y₂ 1)) +
        W₁ (x₁ 0) (x₂ 0) false * W₁ (x₂ 0) (x₁ 0) (y₂ 0) *
          (W₁ (x₁ 1) (x₂ 1) false * W₁ (x₂ 1) (x₁ 1) (y₂ 1)) =
        W₁ (x₂ 0) (x₁ 0) (y₂ 0) * W₁ (x₂ 1) (x₁ 1) (y₂ 1) *
          ((W₁ (x₁ 0) (x₂ 0) true + W₁ (x₁ 0) (x₂ 0) false) *
           (W₁ (x₁ 1) (x₂ 1) true + W₁ (x₁ 1) (x₂ 1) false)) := by ring
    rw [hfac, h0, h1, mul_one, mul_one]
  have hB_sum_y : ∀ x₁ x₂ : Fin 2 → Bool,
      ∑ y₁ : Fin 2 → Bool, ∑ y₂ : Fin 2 → Bool, blockChannel W 2 (x₁, x₂) (y₁, y₂) = 1 := by
    intro x₁ x₂
    rw [← Fintype.sum_prod_type]
    exact (blockChannel_isChannel 2 (x₁, x₂)).2
  have hpm_X1 : ∀ x₁, pushMass law (fun z => z.1.1) x₁ = pAnti x₁ := by
    intro x₁
    unfold pushMass
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x₁]
    · simp only [ite_true, law]
      have h2 : ∀ x₂ : Fin 2 → Bool,
          ∑ y₁ : Fin 2 → Bool, ∑ y₂ : Fin 2 → Bool,
            pAnti x₁ * pRep x₂ * blockChannel W 2 (x₁, x₂) (y₁, y₂) =
          pAnti x₁ * pRep x₂ := by
        intro x₂
        simp_rw [← Finset.mul_sum]
        rw [hB_sum_y, mul_one]
      simp_rw [h2, ← Finset.mul_sum, pRep_isLaw.2, mul_one]
    · intro x₁' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpm_X2 : ∀ x₂, pushMass law (fun z => z.1.2) x₂ = pRep x₂ := by
    intro x₂
    unfold pushMass
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    trans (∑ x₁ : Fin 2 → Bool, pAnti x₁ * pRep x₂)
    · refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_eq_single x₂]
      · simp only [ite_true, law]
        simp_rw [← Finset.mul_sum]
        rw [hB_sum_y, mul_one]
      · intro x₂' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [← Finset.sum_mul, pAnti_isLaw.2, one_mul]
  have hpm_X1Y1 : ∀ x₁ y₁,
      pushMass law (fun z => (z.1.1, z.2.1)) (x₁, y₁) =
        pAnti x₁ * ((1 / 2) * (W₁ (x₁ 0) true (y₁ 0) * W₁ (x₁ 1) true (y₁ 1) +
          W₁ (x₁ 0) false (y₁ 0) * W₁ (x₁ 1) false (y₁ 1))) := by
    intro x₁ y₁
    unfold pushMass
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x₁]
    · simp only [Prod.mk.injEq, true_and, law]
      trans (∑ x₂ : Fin 2 → Bool,
          pAnti x₁ * (pRep x₂ * (W₁ (x₁ 0) (x₂ 0) (y₁ 0) * W₁ (x₁ 1) (x₂ 1) (y₁ 1))))
      · refine Finset.sum_congr rfl (fun x₂ _ => ?_)
        rw [Finset.sum_eq_single y₁]
        · simp only [ite_true]
          rw [← Finset.mul_sum, hB_sum_y2, mul_assoc]
        · intro y₁' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [← Finset.mul_sum]
        congr 1
        rw [sum_fin2Bool]
        simp [pRep, pairToFin2]
        ring
    · intro x₁' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpm_X2Y2 : ∀ x₂ y₂,
      pushMass law (fun z => (z.1.2, z.2.2)) (x₂, y₂) =
        pRep x₂ * ((1 / 2) * (W₁ (x₂ 0) true (y₂ 0) * W₁ (x₂ 1) false (y₂ 1) +
          W₁ (x₂ 0) false (y₂ 0) * W₁ (x₂ 1) true (y₂ 1))) := by
    intro x₂ y₂
    unfold pushMass
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    trans (∑ x₁ : Fin 2 → Bool,
        pRep x₂ * (pAnti x₁ * (W₁ (x₂ 0) (x₁ 0) (y₂ 0) * W₁ (x₂ 1) (x₁ 1) (y₂ 1))))
    · refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_eq_single x₂]
      · simp only [Prod.mk.injEq, true_and]
        trans (∑ y₁ : Fin 2 → Bool, pAnti x₁ * pRep x₂ * blockChannel W 2 (x₁, x₂) (y₁, y₂))
        · refine Finset.sum_congr rfl (fun y₁ _ => ?_)
          rw [Finset.sum_eq_single y₂]
          · simp [law]
          · intro y₂' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [← Finset.mul_sum, hB_sum_y1]
          ring
      · intro x₂' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [← Finset.mul_sum]
      congr 1
      rw [sum_fin2Bool]
      simp [pAnti, pairToFin2]
      ring
  have hpm_Y1 : ∀ y₁, pushMass law (fun z => z.2.1) y₁ =
      ∑ x₁ : Fin 2 → Bool, pushMass law (fun z => (z.1.1, z.2.1)) (x₁, y₁) :=
    fun y₁ => pushMass_snd law (fun z => z.1.1) (fun z => z.2.1) y₁
  have hpm_Y2 : ∀ y₂, pushMass law (fun z => z.2.2) y₂ =
      ∑ x₂ : Fin 2 → Bool, pushMass law (fun z => (z.1.2, z.2.2)) (x₂, y₂) :=
    fun y₂ => pushMass_snd law (fun z => z.1.2) (fun z => z.2.2) y₂
  let s : ℝ := 409 / 800
  let u : ℝ := 100 / 409
  let V : ℝ := s * ((1 / 2 + u) * Real.log (1 + 2 * u) + (1 / 2 - u) * Real.log (1 - 2 * u))
  have hlog_id :
      (609 / 1600 : ℝ) * Real.log (609 / 1600) + (209 / 1600 : ℝ) * Real.log (209 / 1600) -
        (409 / 800 : ℝ) * Real.log (409 / 1600) = V := by
    have h609 : (609 : ℝ) / 1600 = (409 / 1600) * (1 + 2 * u) := by dsimp only [u]; norm_num
    have h209 : (209 : ℝ) / 1600 = (409 / 1600) * (1 - 2 * u) := by dsimp only [u]; norm_num
    rw [h609, h209,
      Real.log_mul (by norm_num) (by dsimp only [u]; norm_num),
      Real.log_mul (by norm_num) (by dsimp only [u]; norm_num)]
    dsimp only [V, s, u]
    ring
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hlog_609 : Real.log (609 / 3200 : ℝ) = Real.log (609 / 1600) - Real.log 2 := by
    rw [show (609 : ℝ) / 3200 = (609 / 1600) / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
  have hlog_209 : Real.log (209 / 3200 : ℝ) = Real.log (209 / 1600) - Real.log 2 := by
    rw [show (209 : ℝ) / 3200 = (209 / 1600) / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
  have hlog_391 : Real.log (391 / 3200 : ℝ) = Real.log (391 / 1600) - Real.log 2 := by
    rw [show (391 : ℝ) / 3200 = (391 / 1600) / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
  have hI1 : mutualInfo law (fun z => z.1.1) (fun z => z.2.1) = V := by
    unfold mutualInfo entropy
    have hHX1 : -∑ x : Fin 2 → Bool, pushMass law (fun z => z.1.1) x *
        Real.log (pushMass law (fun z => z.1.1) x) = Real.log 2 := by
      simp_rw [hpm_X1]
      rw [sum_fin2Bool]
      norm_num [pAnti, pairToFin2]
      rw [hlog_half]
      ring
    have hHY1 : -∑ y : Fin 2 → Bool, pushMass law (fun z => z.2.1) y *
        Real.log (pushMass law (fun z => z.2.1) y) =
        -((409 / 800 : ℝ) * Real.log (409 / 1600) +
          (391 / 800 : ℝ) * Real.log (391 / 1600)) := by
      simp_rw [hpm_Y1]
      rw [sum_fin2Bool]
      simp_rw [sum_fin2Bool, hpm_X1Y1]
      norm_num [pAnti, pairToFin2, W₁, pBit, α, β, bsign]
      ring
    have hHX1Y1 : -∑ z : (Fin 2 → Bool) × (Fin 2 → Bool),
        pushMass law (fun w => (w.1.1, w.2.1)) z *
          Real.log (pushMass law (fun w => (w.1.1, w.2.1)) z) =
        Real.log 2 - ((609 / 1600 : ℝ) * Real.log (609 / 1600) +
          (209 / 1600 : ℝ) * Real.log (209 / 1600) +
          (391 / 800 : ℝ) * Real.log (391 / 1600)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [sum_fin2Bool, hpm_X1Y1]
      norm_num [pAnti, pairToFin2, W₁, pBit, α, β, bsign]
      rw [hlog_609, hlog_209, hlog_391]
      ring
    rw [hHX1, hHY1, hHX1Y1, ← hlog_id]
    ring
  have hI2 : mutualInfo law (fun z => z.1.2) (fun z => z.2.2) = V := by
    unfold mutualInfo entropy
    have hHX2 : -∑ x : Fin 2 → Bool, pushMass law (fun z => z.1.2) x *
        Real.log (pushMass law (fun z => z.1.2) x) = Real.log 2 := by
      simp_rw [hpm_X2]
      rw [sum_fin2Bool]
      norm_num [pRep, pairToFin2]
      rw [hlog_half]
      ring
    have hHY2 : -∑ y : Fin 2 → Bool, pushMass law (fun z => z.2.2) y *
        Real.log (pushMass law (fun z => z.2.2) y) =
        -((409 / 800 : ℝ) * Real.log (409 / 1600) +
          (391 / 800 : ℝ) * Real.log (391 / 1600)) := by
      simp_rw [hpm_Y2]
      rw [sum_fin2Bool]
      simp_rw [sum_fin2Bool, hpm_X2Y2]
      norm_num [pRep, pairToFin2, W₁, pBit, α, β, bsign]
      ring
    have hHX2Y2 : -∑ z : (Fin 2 → Bool) × (Fin 2 → Bool),
        pushMass law (fun w => (w.1.2, w.2.2)) z *
          Real.log (pushMass law (fun w => (w.1.2, w.2.2)) z) =
        Real.log 2 - ((609 / 1600 : ℝ) * Real.log (609 / 1600) +
          (209 / 1600 : ℝ) * Real.log (209 / 1600) +
          (391 / 800 : ℝ) * Real.log (391 / 1600)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [sum_fin2Bool, hpm_X2Y2]
      norm_num [pRep, pairToFin2, W₁, pBit, α, β, bsign]
      rw [hlog_609, hlog_209, hlog_391]
      ring
    rw [hHX2, hHY2, hHX2Y2, ← hlog_id]
    ring
  rw [hI1, hI2]
  have havg : (V + V) / 2 = V := by ring
  rw [havg]
  have hkl := binKL_lower_bound (u := u) (by dsimp only [u]; norm_num) (by dsimp only [u]; norm_num)
  have hV_ge : s * (2 * u ^ 2 + (4 / 3) * u ^ 4) ≤ V :=
    mul_le_mul_of_nonneg_left hkl (by dsimp only [s]; norm_num)
  have hnum : (13046075 : ℝ) / 205253787 = s * (2 * u ^ 2 + (4 / 3) * u ^ 4) := by
    dsimp only [s, u]
    norm_num
  linarith

private lemma sumCapacity_W_ge : (13046075 : ℝ) / 205253787 ≤ sumCapacity W := by
  refine le_trans rateSum_block2_ge ?_
  unfold sumCapacity
  refine le_csSup sumCapacity_W_bddAbove ?_
  refine ⟨2, by norm_num, pAnti, pRep, pAnti_isLaw, pRep_isLaw, ?_⟩
  norm_num

private lemma hanKobayashiSum_lt_sumCapacity : hanKobayashiSum W < sumCapacity W := by
  have hU := hanKobayashiSum_W_le
  have hL := sumCapacity_W_ge
  have hgap : (1939 : ℝ) / 30624 < 13046075 / 205253787 := by norm_num
  linarith

end

end MSE4690736Disproof

/-- Refutation of the conjectured equality `hanKobayashiSum W = sumCapacity W`
for discrete memoryless very weak interference channels. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4690736.main) := by
  intro h
  have heq := h Bool Bool Bool Bool MSE4690736Disproof.W
    MSE4690736Disproof.W_isChannel
    MSE4690736Disproof.W_weak
    MSE4690736Disproof.W_weak_swap
  exact ne_of_lt MSE4690736Disproof.hanKobayashiSum_lt_sumCapacity heq
