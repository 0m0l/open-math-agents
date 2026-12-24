import OMAStatements.S_fcc_or_hcp_one_switch_in_lennard_jones_exponents

-- Problem: Fcc or hcp: is there a single switch when the Lennard-Jones exponents change?
-- Upstream: statements/fcc-or-hcp-one-switch-in-lennard-jones-exponents.lean (declaration OMA.S_fcc_or_hcp_one_switch_in_lennard_jones_exponents.main)
-- Credit: @SpicyTrading

/-!
The conjecture is true.

Notation: `F t` and `H t` are the sums of `e^{-t |p|²}` over the nonzero points of fcc and hcp, `T x = ∑ e^{-x k²}` over `k ∈ ℤ`,
`tri x y = x² + x y + y²`, and `P 0 t`, `P (1/3) t` are the theta series of the triangular lattice and of the same lattice
shifted into a hole.

Proof outline.
1. Both structures are stacks of triangular layers (`layer`, `qF_hasSum`, `q0_hasSum`, `q1_hasSum`), which gives
   `H t - F t = (P 0 t - P (1/3) t) (T (8t/3) - T (6t)) = t ρ(t)` (`theta_diff`, `nz_diff`). Poisson summation writes
   `P 0 t - P (1/3) t` as a sum of positive terms `e^{-c/t} / t` (`P_diff`), so `ρ > 0`.
2. For `0 < λ < 1` put `A(t) = (F(λ t) - F(t)) / t`. This is the sum over the points `p` of `|p|² ∫ e^{-x |p|² t} dx`, `x ∈ [λ, 1]`, so
   `e^{α t} A(t)` is convex for every real `α` (`convA`), and `A` decreases (`antiA`).
3. The set `{t : F(λ t) < H(t)} = {t : A(t) < ρ(t)}` is an interval for every `λ` (`ord_main`, `region_ordConnected`):
   on `(0, 3/4]` the function `ρ` increases (`rho_mono`); on `[3/4, 6]` `log ρ` is concave (`rho_logconc`), and a log-concave function
   is compared with the tilted convex functions of step 2 (`between`); on `[6, ∞)` `e^{11t/6} ρ(t)` decreases (`rho_anti`), while either `A ≥ ρ`
   or `e^{11t/6} A(t)` increases.
4. `Γ(s/2) (Z_H(s) - e^{c s} Z_F(s)) = ∫ t^{s/2 - 1} (H(t) - F(e^{-2c} t)) dt` (`mellin`, `mellin_scaled`). By step 3 and a
   sign argument with `A t^a - t^b + C t^d` (`chord`, `sign_pattern`), `g(s₂) > min (g(s₁), g(s₃))` for `3 < s₁ < s₂ < s₃`.
5. `g > 0` is continuous and tends to `0` at `3` and at `∞`, so it has a maximum and is strictly monotone on both sides
   (`single_peak`, `one_switch_of_theta`).
-/

namespace FccHcp

section
open MeasureTheory Set Filter Topology Real

/-- A positive continuous function on `(3, ∞)` that tends to `0` at both ends and is strictly quasi-concave has a single peak. -/
lemma single_peak {g : ℝ → ℝ} (hc : ContinuousOn g (Ioi 3)) (hpos : ∀ s > 3, 0 < g s)
    (h3 : Tendsto g (𝓝[>] 3) (𝓝 0)) (hi : Tendsto g atTop (𝓝 0))
    (hq : ∀ s₁ s₂ s₃, 3 < s₁ → s₁ < s₂ → s₂ < s₃ → min (g s₁) (g s₃) < g s₂) :
    ∃ m₀ > (3:ℝ), StrictMonoOn g (Ioc 3 m₀) ∧ StrictAntiOn g (Ici m₀) := by
  have h4 := hpos 4 (by norm_num)
  obtain ⟨l, hl3, hl⟩ : ∃ l > (3:ℝ), ∀ s, 3 < s → s < l → g s < g 4 := by
    have := h3.eventually (gt_mem_nhds h4)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
    obtain ⟨e, he, h⟩ := this
    refine ⟨3 + e, by linarith, fun s hs hs' => h ?_ hs⟩
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  obtain ⟨r, hr⟩ : ∃ r, ∀ s ≥ r, g s < g 4 := eventually_atTop.1 (hi.eventually (gt_mem_nhds h4))
  have hl4 : l ≤ 4 := by
    by_contra h
    exact lt_irrefl _ (hl 4 (by norm_num) (by linarith))
  have hr4 : 4 < r := by
    by_contra h
    exact lt_irrefl _ (hr 4 (by linarith))
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Icc l r) ⟨4, hl4, hr4.le⟩
    (hc.mono fun x hx => lt_of_lt_of_le hl3 hx.1)
  have hm3 : 3 < m := lt_of_lt_of_le hl3 hm.1
  have hM : ∀ s > 3, g s ≤ g m := by
    intro s hs
    have h4m : g 4 ≤ g m := hmax (⟨hl4, hr4.le⟩ : (4:ℝ) ∈ Icc l r)
    rcases lt_or_ge s l with h | h
    · exact (hl s hs h).le.trans h4m
    rcases lt_or_ge r s with h' | h'
    · exact (hr s h'.le).le.trans h4m
    exact hmax (⟨h, h'⟩ : s ∈ Icc l r)
  have hM' : ∀ s > 3, s ≠ m → g s < g m := by
    intro s hs hne
    refine lt_of_le_of_ne (hM s hs) fun he => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · have := hq s ((s + m)/2) m hs (by linarith) (by linarith)
      rw [he, min_self] at this
      exact absurd (hM ((s+m)/2) (by linarith)) (not_le.2 this)
    · have := hq m ((s + m)/2) s hm3 (by linarith) (by linarith)
      rw [he, min_self] at this
      exact absurd (hM ((s+m)/2) (by linarith)) (not_le.2 this)
  refine ⟨m, hm3, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases eq_or_lt_of_le hy.2 with h | h
    · rw [h]; exact hM' x hx.1 (by rintro rfl; linarith)
    · have := hq x y m hx.1 hxy h
      rwa [min_eq_left (hM x hx.1)] at this
  · intro x hx y hy hxy
    have hx' : m ≤ x := hx
    rcases eq_or_lt_of_le hx' with h | h
    · rw [← h]; exact hM' y (by linarith) (by rintro rfl; linarith)
    · have := hq m x y hm3 h hxy
      rwa [min_eq_right (hM y (by linarith))] at this

/-- For `a < b < d` and `0 ≤ x < y` some `A t ^ a - t ^ b + C t ^ d` with `A, C ≥ 0` is negative on `(x, y)` and nonnegative on the
rest of `(0, ∞)`. -/
lemma chord {a b d x y : ℝ} (hab : a < b) (hbd : b < d) (hx : 0 ≤ x) (hxy : x < y) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ (∀ t, x < t → t < y → A * t ^ a - t ^ b + C * t ^ d < 0) ∧
      (∀ t, 0 < t → (t ≤ x ∨ y ≤ t) → 0 ≤ A * t ^ a - t ^ b + C * t ^ d) := by
  set e := d - a with he
  have he0 : 0 < e := by linarith
  set θ := (b - a) / e with hθ
  have hθ0 : 0 < θ := div_pos (by linarith) he0
  have hθ1 : θ < 1 := (div_lt_one he0).2 (by linarith)
  have hsc := Real.strictConcaveOn_rpow hθ0 hθ1
  set X := x ^ e with hX
  set Y := y ^ e with hY
  have hX0 : 0 ≤ X := by positivity
  have hXY : X < Y := Real.rpow_lt_rpow hx hxy he0
  set C := (Y ^ θ - X ^ θ) / (Y - X) with hC
  have hYX : 0 < Y - X := by linarith
  have hC0 : 0 ≤ C := div_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hX0 hXY.le hθ0.le)) hYX.le
  have hCe : C * (Y - X) = Y ^ θ - X ^ θ := div_mul_cancel₀ _ hYX.ne'
  have out : ∀ w, 0 ≤ w → (w ≤ X ∨ Y ≤ w) → w ^ θ ≤ X ^ θ - C * X + C * w := by
    intro w hw h
    rcases h with h | h
    · rcases eq_or_lt_of_le h with h | h
      · rw [h]; linarith
      have := hsc.concaveOn.slope_anti_adjacent (mem_Ici.2 hw) (mem_Ici.2 (hX0.trans hXY.le)) h hXY
      rw [← hC, le_div_iff₀ (by linarith)] at this
      linarith
    · rcases eq_or_lt_of_le h with h | h
      · rw [← h]; linarith
      have := hsc.concaveOn.slope_anti_adjacent (mem_Ici.2 hX0) (mem_Ici.2 hw) hXY h
      rw [← hC, div_le_iff₀ (by linarith)] at this
      linarith
  have ins : ∀ w, X < w → w < Y → X ^ θ - C * X + C * w < w ^ θ := by
    intro w h1 h2
    have := hsc.slope_anti_adjacent (mem_Ici.2 hX0) (mem_Ici.2 (hX0.trans hXY.le)) h1 h2
    rw [div_lt_div_iff₀ (by linarith) (by linarith)] at this
    have h3 : (C * (w - X) - (w ^ θ - X ^ θ)) * (Y - X) < 0 := by
      have : (C * (w - X) - (w ^ θ - X ^ θ)) * (Y - X) = (C * (Y - X)) * (w - X) - (w ^ θ - X ^ θ) * (Y - X) := by ring
      rw [this, hCe]
      nlinarith
    have := (neg_iff_neg_of_mul_pos (by nlinarith : 0 < (C * (w - X) - (w ^ θ - X ^ θ)) * -(Y - X))).2 (by linarith)
    linarith
  have key : ∀ t, 0 < t → (X ^ θ - C * X) * t ^ a - t ^ b + C * t ^ d =
      t ^ a * (X ^ θ - C * X + C * t ^ e - (t ^ e) ^ θ) := by
    intro t ht
    have h1 : (t ^ e) ^ θ = t ^ (b - a) := by
      rw [← Real.rpow_mul ht.le, hθ, mul_div_cancel₀ _ he0.ne']
    have h2 : t ^ d = t ^ a * t ^ e := by rw [← Real.rpow_add ht]; congr 1; rw [he]; ring
    have h3 : t ^ b = t ^ a * t ^ (b - a) := by rw [← Real.rpow_add ht]; congr 1; ring
    rw [h1, h2, h3]; ring
  refine ⟨X ^ θ - C * X, C, ?_, hC0, ?_, ?_⟩
  · have := out 0 le_rfl (Or.inl hX0)
    rw [Real.zero_rpow hθ0.ne'] at this
    linarith
  · intro t h1 h2
    have ht : 0 < t := lt_of_le_of_lt hx h1
    rw [key t ht]
    refine mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht _) ?_
    have := ins (t ^ e) (Real.rpow_lt_rpow hx h1 he0) (Real.rpow_lt_rpow ht.le h2 he0)
    linarith
  · intro t ht h
    rw [key t ht]
    refine mul_nonneg (Real.rpow_pos_of_pos ht _).le ?_
    have := out (t ^ e) (by positivity) (h.imp (fun h => Real.rpow_le_rpow ht.le h he0.le)
      (fun h => Real.rpow_le_rpow (hx.trans hxy.le) h he0.le))
    linarith

/-- Variation diminishing in the form needed: if `{Δ > 0}` is an interval that stays bounded, the integrals of
`t ^ (s - 1) Δ t` cannot have the signs `≥ 0, ≤ 0, ≥ 0` for increasing `s`. -/
lemma sign_pattern {D : ℝ → ℝ} (hc : ContinuousOn D (Ioi 0)) (ho : OrdConnected {t | 0 < t ∧ 0 < D t})
    {Y : ℝ} (hY : ∀ t ≥ Y, D t < 0) {a b d : ℝ} (hab : a < b) (hbd : b < d)
    (ia : IntegrableOn (fun t => t ^ (a-1) * D t) (Ioi 0)) (ib : IntegrableOn (fun t => t ^ (b-1) * D t) (Ioi 0))
    (id : IntegrableOn (fun t => t ^ (d-1) * D t) (Ioi 0))
    (ha : 0 ≤ ∫ t in Ioi 0, t ^ (a-1) * D t) (hd : 0 ≤ ∫ t in Ioi 0, t ^ (d-1) * D t) :
    0 < ∫ t in Ioi 0, t ^ (b-1) * D t := by
  by_contra hb
  push Not at hb
  -- it is enough to find a combination with a sign
  suffices H : ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ (∀ t > 0, (A * t ^ a - B * t ^ b + C * t ^ d) * D t ≤ 0) ∧
      ∃ t > 0, (A * t ^ a - B * t ^ b + C * t ^ d) * D t < 0 by
    obtain ⟨A, B, C, hA, hB, hC, hle, t0, ht0, hlt⟩ := H
    set f : ℝ → ℝ := fun t => -(A * (t ^ (a-1) * D t) - B * (t ^ (b-1) * D t) + C * (t ^ (d-1) * D t)) with hf
    have hfe : ∀ t > 0, f t = -((A * t ^ a - B * t ^ b + C * t ^ d) * D t) / t := by
      intro t ht
      simp only [hf, Real.rpow_sub_one ht.ne']
      field_simp
    have hfi : IntegrableOn f (Ioi 0) := (((ia.const_mul A).sub (ib.const_mul B)).add (id.const_mul C)).neg
    have hf0 : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] f := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      rw [hfe t ht]
      exact div_nonneg (neg_nonneg.2 (hle t ht)) (le_of_lt ht)
    have hint : ∫ t in Ioi 0, f t ≤ 0 := by
      have : ∫ t in Ioi 0, f t = -(A * (∫ t in Ioi 0, t ^ (a-1) * D t) - B * (∫ t in Ioi 0, t ^ (b-1) * D t)
          + C * (∫ t in Ioi 0, t ^ (d-1) * D t)) := by
        have e1 : IntegrableOn (fun t => A * (t ^ (a-1) * D t) - B * (t ^ (b-1) * D t)) (Ioi 0) :=
          (ia.const_mul A).sub (ib.const_mul B)
        rw [hf, integral_neg, integral_add e1 (id.const_mul C),
          integral_sub (ia.const_mul A) (ib.const_mul B), integral_const_mul, integral_const_mul, integral_const_mul]
      rw [this]
      have h1 := mul_nonneg hA ha
      have h2 := mul_nonneg hC hd
      have h3 := mul_nonneg hB (neg_nonneg.2 hb)
      linarith
    have hz : ∫ t in Ioi 0, f t = 0 := le_antisymm hint (integral_nonneg_of_ae hf0)
    rw [integral_eq_zero_iff_of_nonneg_ae hf0 hfi] at hz
    have hfc : ContinuousOn f (Ioi 0) := by
      have : ∀ c : ℝ, ContinuousOn (fun t : ℝ => t ^ c * D t) (Ioi 0) := fun c =>
        (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)).mul hc
      exact ((((this _).const_mul A).sub ((this _).const_mul B)).add ((this _).const_mul C)).neg
    have := Measure.eqOn_open_of_ae_eq hz isOpen_Ioi hfc continuousOn_const ht0
    rw [hfe t0 ht0] at this
    have h5 : 0 < -((A * t0 ^ a - B * t0 ^ b + C * t0 ^ d) * D t0) / t0 := div_pos (by linarith) ht0
    rw [this] at h5
    exact lt_irrefl _ h5
  set E := {t | 0 < t ∧ 0 < D t} with hE
  have hEo : IsOpen E := by
    have := hc.isOpen_inter_preimage isOpen_Ioi (isOpen_Ioi (a := (0:ℝ)))
    exact this
  rcases E.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, fun t ht => ?_, max Y 1, by positivity, ?_⟩
    · have : ¬ 0 < D t := fun h => by
        have : t ∈ E := ⟨ht, h⟩
        rw [h0] at this; exact this
      have h1 := Real.rpow_pos_of_pos ht a
      have : D t ≤ 0 := not_lt.1 this
      nlinarith
    · have h1 := Real.rpow_pos_of_pos (by positivity : 0 < max Y 1) a
      have := hY (max Y 1) (le_max_left _ _)
      nlinarith
  · have hbb : BddBelow E := ⟨0, fun t ht => ht.1.le⟩
    have hba : BddAbove E := ⟨Y, fun t ht => by
      by_contra h
      exact absurd ht.2 (not_lt.2 (hY t (not_le.1 h).le).le)⟩
    have hx0 : 0 ≤ sInf E := le_csInf hne fun t ht => ht.1.le
    have hxE : ∀ t ∈ E, sInf E < t ∧ t < sSup E := by
      intro t ht
      obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 hEo t ht
      have h1 : t - e/2 ∈ E := hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have h2 : t + e/2 ∈ E := hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact ⟨by linarith [csInf_le hbb h1], by linarith [le_csSup hba h2]⟩
    obtain ⟨t1, ht1⟩ := hne
    have hxy : sInf E < sSup E := (hxE t1 ht1).1.trans (hxE t1 ht1).2
    obtain ⟨A, C, hA, hC, hin, hout⟩ := chord hab hbd hx0 hxy
    have hEin : ∀ t, sInf E < t → t < sSup E → t ∈ E := by
      intro t h1 h2
      obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt ⟨t1, ht1⟩ h1
      obtain ⟨v, hv, htv⟩ := exists_lt_of_lt_csSup ⟨t1, ht1⟩ h2
      exact ho.out hu hv ⟨hut.le, htv.le⟩
    refine ⟨A, 1, C, hA, zero_le_one, hC, fun t ht => ?_, t1, ht1.1, ?_⟩
    · rw [one_mul]
      by_cases h : sInf E < t ∧ t < sSup E
      · exact (mul_neg_of_neg_of_pos (hin t h.1 h.2) (hEin t h.1 h.2).2).le
      · have hn : ¬ 0 < D t := fun h' => h (hxE t ⟨ht, h'⟩)
        refine mul_nonpos_of_nonneg_of_nonpos (hout t ht ?_) (not_lt.1 hn)
        by_contra h'
        push Not at h'
        exact h h'
    · rw [one_mul]
      have := hxE t1 ht1
      exact mul_neg_of_neg_of_pos (hin t1 this.1 this.2) ht1.2

end

section
open MeasureTheory Set Filter Topology Real

section
variable {ι : Type*} {q : ι → ℝ}

lemma exp_le_pow {x t : ℝ} (hx : 0 < x) (ht : 0 < t) : exp (-(x * t)) ≤ 2 / t ^ 2 * x ^ (-(4:ℝ)/2) := by
  have h := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ x * t)
  have h2 : x ^ (-(4:ℝ)/2) = (x ^ 2)⁻¹ := by
    rw [show (-(4:ℝ)/2) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]
  rw [h2, Real.exp_neg, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, inv_le_comm₀ (exp_pos _) (by positivity), inv_div]
  refine le_trans ?_ h
  have : x ^ 2 * t ^ 2 / 2 = (x * t) ^ 2 / 2 := by ring
  rw [this]; nlinarith [mul_pos hx ht]

lemma summable_exp (hq : ∀ i, 1 ≤ q i) (hs : ∀ s > (3:ℝ), Summable fun i => q i ^ (-s/2)) {t : ℝ} (ht : 0 < t) :
    Summable fun i => exp (-(q i * t)) :=
  Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun i => exp_le_pow (by linarith [hq i]) ht)
    ((hs 4 (by norm_num)).mul_left _)

/-- Mellin transform of `t ↦ ∑ exp (-q i * t)`. -/
lemma mellin [Countable ι] (hq : ∀ i, 0 < q i) {s : ℝ} (hs0 : 0 < s) (hs : Summable fun i => q i ^ (-s/2)) :
    IntegrableOn (fun t => t ^ (s/2-1) * ∑' i, exp (-(q i * t))) (Ioi 0) ∧
      ∫ t in Ioi 0, t ^ (s/2-1) * ∑' i, exp (-(q i * t)) = Gamma (s/2) * ∑' i, q i ^ (-s/2) := by
  have hs2 : 0 < s/2 := by positivity
  have hG := Real.Gamma_pos_of_pos hs2
  have h1 : ∀ i, ∫ t in Ioi 0, t ^ (s/2-1) * exp (-(q i * t)) = Gamma (s/2) * q i ^ (-s/2) := by
    intro i
    rw [integral_rpow_mul_exp_neg_mul_Ioi hs2 (hq i), mul_comm, one_div, Real.inv_rpow (hq i).le, neg_div,
      Real.rpow_neg (hq i).le]
  have hpos : ∀ i, 0 < Gamma (s/2) * q i ^ (-s/2) := fun i => mul_pos hG (Real.rpow_pos_of_pos (hq i) _)
  have hint : ∀ i, IntegrableOn (fun t => t ^ (s/2-1) * exp (-(q i * t))) (Ioi 0) := fun i =>
    .of_integral_ne_zero (by rw [h1 i]; exact (hpos i).ne')
  have hnorm : ∀ i, ∫ t in Ioi 0, ‖t ^ (s/2-1) * exp (-(q i * t))‖ = Gamma (s/2) * q i ^ (-s/2) := by
    intro i
    rw [← h1 i]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)
  have hsum : Summable fun i => ∫ t in Ioi 0, ‖t ^ (s/2-1) * exp (-(q i * t))‖ := by
    simp_rw [hnorm]; exact hs.mul_left _
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  have hval : ∫ t in Ioi 0, t ^ (s/2-1) * ∑' i, exp (-(q i * t)) = Gamma (s/2) * ∑' i, q i ^ (-s/2) := by
    rw [← tsum_mul_left]
    simp_rw [← h1]
    rw [hS.tsum_eq]
    simp_rw [tsum_mul_left]
  refine ⟨?_, hval⟩
  rcases isEmpty_or_nonempty ι with he | ⟨⟨i0⟩⟩
  · simp [IntegrableOn]
  · refine .of_integral_ne_zero ?_
    rw [hval]
    refine (mul_pos hG (hs.tsum_pos (fun i => (Real.rpow_pos_of_pos (hq i) _).le) i0 (Real.rpow_pos_of_pos (hq i0) _))).ne'

lemma mellin_scaled [Countable ι] (hq : ∀ i, 0 < q i) {s l : ℝ} (hs0 : 0 < s) (hl : 0 < l) (hs : Summable fun i => q i ^ (-s/2)) :
    IntegrableOn (fun t => t ^ (s/2-1) * ∑' i, exp (-(q i * (l * t)))) (Ioi 0) ∧
      ∫ t in Ioi 0, t ^ (s/2-1) * ∑' i, exp (-(q i * (l * t))) = Gamma (s/2) * (l ^ (-s/2) * ∑' i, q i ^ (-s/2)) := by
  have h1 : ∀ i, (l * q i) ^ (-s/2) = l ^ (-s/2) * q i ^ (-s/2) := fun i => Real.mul_rpow hl.le (hq i).le
  have := mellin (q := fun i => l * q i) (fun i => mul_pos hl (hq i)) hs0 (by simp_rw [h1]; exact hs.mul_left _)
  simp_rw [h1, tsum_mul_left] at this
  have h2 : ∀ (i : ι) (t : ℝ), l * q i * t = q i * (l * t) := fun i t => by ring
  simp_rw [h2] at this
  exact this

lemma continuousOn_theta (hq : ∀ i, 1 ≤ q i) (hs : ∀ s > (3:ℝ), Summable fun i => q i ^ (-s/2)) :
    ContinuousOn (fun t => ∑' i, exp (-(q i * t))) (Ioi 0) := by
  intro t0 ht0
  have ht0' : (0:ℝ) < t0 := ht0
  have h : ContinuousOn (fun t => ∑' i, exp (-(q i * t))) (Ioi (t0/2)) := by
    refine continuousOn_tsum (u := fun i => exp (-(q i * (t0/2)))) (fun i => by fun_prop)
      (summable_exp hq hs (by positivity)) fun i t ht => ?_
    rw [Real.norm_of_nonneg (exp_pos _).le, Real.exp_le_exp]
    have : t0/2 < t := ht
    nlinarith [hq i]
  exact ((h t0 (by simp only [mem_Ioi]; linarith)).continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

lemma continuousOn_Z (hq : ∀ i, 1 ≤ q i) (hs : ∀ s > (3:ℝ), Summable fun i => q i ^ (-s/2)) :
    ContinuousOn (fun s : ℝ => ∑' i, q i ^ (-s/2)) (Ioi 3) := by
  intro s0 hs0
  have hs0' : (3:ℝ) < s0 := hs0
  have h : ContinuousOn (fun s : ℝ => ∑' i, q i ^ (-s/2)) (Ioi ((s0+3)/2)) := by
    refine continuousOn_tsum (u := fun i => q i ^ (-((s0+3)/2)/2)) (fun i => ?_) (hs _ (by linarith)) fun i s hs => ?_
    · exact ContinuousOn.rpow continuousOn_const (by fun_prop) fun s _ => Or.inl (by linarith [hq i])
    · have : (s0+3)/2 < s := hs
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hq i]) _)]
      exact Real.rpow_le_rpow_of_exponent_le (hq i) (by linarith)
  exact ((h s0 (by simp only [mem_Ioi]; linarith)).continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

lemma one_le_Z (hq : ∀ i, 1 ≤ q i) (hs : ∀ s > (3:ℝ), Summable fun i => q i ^ (-s/2)) {i0 : ι} (h0 : q i0 = 1) {s : ℝ} (h3 : 3 < s) :
    1 ≤ ∑' i, q i ^ (-s/2) := by
  have := (hs s h3).le_tsum i0 fun i _ => Real.rpow_nonneg (by linarith [hq i]) _
  simpa [h0] using this
end

/-- The analytic half: everything follows from facts about the two theta series. -/
theorem one_switch_of_theta {ι κ : Type*} [Countable ι] [Countable κ] {q : ι → ℝ} {r : κ → ℝ}
    (hq : ∀ i, 1 ≤ q i) (hr : ∀ i, 1 ≤ r i)
    (hsq : ∀ s > (3:ℝ), Summable fun i => q i ^ (-s/2)) (hsr : ∀ s > (3:ℝ), Summable fun i => r i ^ (-s/2))
    {i0 : ι} (h0 : q i0 = 1)
    (hpos : ∀ t > 0, ∑' i, exp (-(q i * t)) < ∑' i, exp (-(r i * t)))
    (hord : ∀ l, 0 < l → l < 1 → OrdConnected {t | 0 < t ∧ ∑' i, exp (-(q i * (l * t))) < ∑' i, exp (-(r i * t))})
    (hbd : ∃ C, ∀ t, 0 < t → t ≤ 1 → ∑' i, exp (-(r i * t)) - ∑' i, exp (-(q i * t)) ≤ C)
    (hdiv : ∀ B : ℝ, ∃ s₀ > (3:ℝ), ∀ s, 3 < s → s < s₀ → B ≤ ∑' i, q i ^ (-s/2)) :
    ∃ m₀ > (3:ℝ),
      StrictMonoOn (fun s => log ((∑' i, r i ^ (-s/2)) / ∑' i, q i ^ (-s/2)) / s) (Ioc 3 m₀) ∧
      StrictAntiOn (fun s => log ((∑' i, r i ^ (-s/2)) / ∑' i, q i ^ (-s/2)) / s) (Ici m₀) := by
  have hq0 : ∀ i, 0 < q i := fun i => by linarith [hq i]
  have hr0 : ∀ i, 0 < r i := fun i => by linarith [hr i]
  set F : ℝ → ℝ := fun t => ∑' i, exp (-(q i * t)) with hF
  set H : ℝ → ℝ := fun t => ∑' i, exp (-(r i * t)) with hH
  set Zq : ℝ → ℝ := fun s => ∑' i, q i ^ (-s/2) with hZq
  set Zr : ℝ → ℝ := fun s => ∑' i, r i ^ (-s/2) with hZr
  have hFc : ContinuousOn F (Ioi 0) := continuousOn_theta hq hsq
  have hHc : ContinuousOn H (Ioi 0) := continuousOn_theta hr hsr
  have hZq1 : ∀ s > 3, 1 ≤ Zq s := fun s hs => one_le_Z hq hsq h0 hs
  -- the Mellin transform of the difference
  have hM : ∀ s > (3:ℝ), ∀ l > (0:ℝ), IntegrableOn (fun t => t ^ (s/2-1) * (H t - F (l * t))) (Ioi 0) ∧
      ∫ t in Ioi 0, t ^ (s/2-1) * (H t - F (l * t)) = Gamma (s/2) * (Zr s - l ^ (-s/2) * Zq s) := by
    intro s hs l hl
    obtain ⟨i1, e1⟩ := mellin hr0 (by linarith : 0 < s) (hsr s hs)
    obtain ⟨i2, e2⟩ := mellin_scaled hq0 (by linarith : 0 < s) hl (hsq s hs)
    have : (fun t => t ^ (s/2-1) * (H t - F (l * t))) = fun t => t ^ (s/2-1) * H t - t ^ (s/2-1) * F (l * t) := by
      ext t; ring
    rw [this]
    refine ⟨i1.sub i2, ?_⟩
    rw [integral_sub i1 i2, e1, e2]; ring
  have hG : ∀ s > (3:ℝ), 0 < Gamma (s/2) := fun s hs => Real.Gamma_pos_of_pos (by linarith)
  -- `Zq < Zr`
  have hlt : ∀ s > (3:ℝ), Zq s < Zr s := by
    intro s hs
    obtain ⟨i1, e1⟩ := hM s hs 1 one_pos
    rw [Real.one_rpow, one_mul] at e1
    have h2 : 0 < ∫ t in Ioi 0, t ^ (s/2-1) * (H t - F (1 * t)) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have : Ioi (0:ℝ) ⊆ Function.support (fun t => t ^ (s/2-1) * (H t - F (1 * t))) ∩ Ioi 0 := by
          intro t ht
          refine ⟨?_, ht⟩
          have := hpos t ht
          rw [Function.mem_support, one_mul]
          exact (mul_pos (Real.rpow_pos_of_pos ht _) (sub_pos.2 this)).ne'
        refine lt_of_lt_of_le ?_ (measure_mono this)
        simp
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
        have := hpos t ht
        simp only [Pi.zero_apply, one_mul]
        exact (mul_pos (Real.rpow_pos_of_pos ht _) (sub_pos.2 this)).le
      · exact i1
    rw [e1] at h2
    have := (mul_pos_iff_of_pos_left (hG s hs)).1 h2
    linarith
  set g : ℝ → ℝ := fun s => log (Zr s / Zq s) / s with hg
  have hgpos : ∀ s > 3, 0 < g s := fun s hs =>
    div_pos (Real.log_pos ((one_lt_div (by linarith [hZq1 s hs])).2 (hlt s hs))) (by linarith)
  -- comparison of `g` with a constant
  have hcmp : ∀ s > (3:ℝ), ∀ c : ℝ, c ≤ g s ↔ exp (-(2 * c)) ^ (-s/2) * Zq s ≤ Zr s := by
    intro s hs c
    have h1 : exp (-(2 * c)) ^ (-s/2) = exp (c * s) := by rw [← Real.exp_mul]; congr 1; ring
    have h2 := hZq1 s hs
    have h3 := hlt s hs
    rw [h1, hg, le_div_iff₀ (by linarith), Real.le_log_iff_exp_le (div_pos (by linarith) (by linarith)),
      le_div_iff₀ (by linarith)]
  have hcmp' : ∀ s > (3:ℝ), ∀ c : ℝ, g s ≤ c ↔ Zr s ≤ exp (-(2 * c)) ^ (-s/2) * Zq s := by
    intro s hs c
    have h1 : exp (-(2 * c)) ^ (-s/2) = exp (c * s) := by rw [← Real.exp_mul]; congr 1; ring
    have h2 := hZq1 s hs
    have h3 := hlt s hs
    rw [h1, hg, div_le_iff₀ (by linarith), Real.log_le_iff_le_exp (div_pos (by linarith) (by linarith)),
      div_le_iff₀ (by linarith)]
  refine single_peak ?_ hgpos ?_ ?_ ?_
  · -- continuity
    refine ContinuousOn.div (ContinuousOn.log ((continuousOn_Z hr hsr).div (continuousOn_Z hq hsq) ?_) ?_) continuousOn_id ?_
    · intro s hs; exact (by linarith [hZq1 s hs] : 0 < Zq s).ne'
    · intro s hs
      exact (div_pos (by linarith [hZq1 s hs, hlt s hs]) (by linarith [hZq1 s hs]) : 0 < Zr s / Zq s).ne'
    · intro s hs; exact (by linarith [show (3:ℝ) < s from hs] : 0 < s).ne'
  · -- the limit at `3`
    obtain ⟨C0, hC0⟩ := hbd
    obtain ⟨G0, hG0, hGle⟩ : ∃ c > (0:ℝ), ∀ x ∈ Icc (3/2:ℝ) 2, c ≤ Gamma x := by
      have hc : ContinuousOn Gamma (Icc (3/2:ℝ) 2) := fun x hx =>
        (Real.differentiableAt_Gamma fun m => by
          have : (0:ℝ) ≤ m := Nat.cast_nonneg m
          linarith [hx.1]).continuousAt.continuousWithinAt
      obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (⟨3/2, by norm_num⟩ : (Icc (3/2:ℝ) 2).Nonempty) hc
      exact ⟨Gamma x, Real.Gamma_pos_of_pos (by linarith [hx.1]), fun y hy => hmin hy⟩
    set K : ℝ := max C0 0 + ∫ t in Ioi 0, t ^ ((4:ℝ)/2-1) * (H t - F (1 * t)) with hK
    have hdiff : ∀ s, 3 < s → s < 4 → Zr s - Zq s ≤ K / G0 := by
      intro s hs hs4
      obtain ⟨i1, e1⟩ := hM s hs 1 one_pos
      obtain ⟨i4, e4⟩ := hM 4 (by norm_num) 1 one_pos
      rw [Real.one_rpow, one_mul] at e1
      have hb : ∫ t in Ioi 0, t ^ (s/2-1) * (H t - F (1 * t)) ≤
          ∫ t in Ioi 0, ((Ioc (0:ℝ) 1).indicator (fun _ => max C0 0) t + t ^ ((4:ℝ)/2-1) * (H t - F (1 * t))) := by
        have hind : IntegrableOn ((Ioc (0:ℝ) 1).indicator (fun _ => max C0 0)) (Ioi 0) := by
          refine Integrable.integrableOn ?_
          rw [integrable_indicator_iff measurableSet_Ioc]
          exact integrableOn_const (by simp)
        refine setIntegral_mono_on i1 (hind.add i4) measurableSet_Ioi fun t ht => ?_
        have ht0 : (0:ℝ) < t := ht
        have hp := hpos t ht0
        rw [one_mul]
        have hp' : 0 < H t - F t := sub_pos.2 hp
        rcases le_or_gt t 1 with h | h
        · rw [Set.indicator_of_mem (mem_Ioc.2 ⟨ht0, h⟩)]
          have h1 : t ^ (s/2-1) ≤ 1 := Real.rpow_le_one ht0.le h (by linarith)
          have h2 : t ^ (s/2-1) * (H t - F t) ≤ 1 * (H t - F t) := mul_le_mul_of_nonneg_right h1 hp'.le
          have h3 := (hC0 t ht0 h).trans (le_max_left C0 0)
          have h4 : 0 ≤ t ^ ((4:ℝ)/2-1) * (H t - F t) := by positivity
          have h5 : H t - F t ≤ max C0 0 := h3
          linarith
        · rw [Set.indicator_of_notMem (fun h' => absurd (mem_Ioc.1 h').2 (not_le.2 h)), zero_add]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h.le (by linarith)) hp'.le
      have hind : IntegrableOn ((Ioc (0:ℝ) 1).indicator (fun _ => max C0 0)) (Ioi 0) := by
        refine Integrable.integrableOn ?_
        rw [integrable_indicator_iff measurableSet_Ioc]
        exact integrableOn_const (by simp)
      rw [integral_add hind i4, e1] at hb
      have hi : ∫ t in Ioi 0, (Ioc (0:ℝ) 1).indicator (fun _ => max C0 0) t = max C0 0 := by
        rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
        simp
      rw [hi] at hb
      have h1 := hGle (s/2) ⟨by linarith, by linarith⟩
      have h2 := hlt s hs
      rw [le_div_iff₀ hG0]
      nlinarith
    have hK0 : 0 < K / G0 := by
      have := hdiff (7/2) (by norm_num) (by norm_num)
      have := hlt (7/2) (by norm_num)
      linarith
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro e he
    obtain ⟨s0, hs0, hs0'⟩ := hdiv (K / G0 / e)
    refine ⟨min (s0 - 3) 1, lt_min (by linarith) one_pos, fun {s} hs hds => ?_⟩
    have hs3 : (3:ℝ) < s := hs
    rw [Real.dist_eq, abs_of_pos (by linarith)] at hds
    have h1 := hds.trans_le (min_le_left _ _)
    have h2 := hds.trans_le (min_le_right _ _)
    have h3 := hs0' s hs3 (by linarith)
    have h4 := hdiff s hs3 (by linarith)
    have h5 := hZq1 s hs3
    have h6 := hlt s hs3
    rw [Real.dist_eq, sub_zero, abs_of_pos (hgpos s hs3)]
    have h7 : log (Zr s / Zq s) ≤ Zr s / Zq s - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    have h8 : Zr s / Zq s - 1 ≤ e := by
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      have : K / G0 ≤ Zq s * e := (div_le_iff₀ he).1 h3
      linarith
    have : g s < log (Zr s / Zq s) := by
      have hl : 0 < log (Zr s / Zq s) := Real.log_pos ((one_lt_div (by linarith)).2 h6)
      exact (div_lt_self hl (by linarith))
    linarith
  · -- the limit at `∞`
    have hb : ∀ s ≥ (4:ℝ), g s ≤ log (Zr 4) / s := by
      intro s hs
      have h1 := hZq1 s (by linarith)
      have h2 := hlt s (by linarith)
      refine div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith) (by linarith)) ?_) (by linarith)
      rw [div_le_iff₀ (by linarith)]
      have h3 : Zr s ≤ Zr 4 := (hsr s (by linarith)).tsum_le_tsum (fun i =>
        Real.rpow_le_rpow_of_exponent_le (hr i) (by linarith)) (hsr 4 (by norm_num))
      nlinarith
    have hl : Tendsto (fun s : ℝ => log (Zr 4) / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
    · filter_upwards [eventually_gt_atTop 3] with s hs using (hgpos s hs).le
    · filter_upwards [eventually_ge_atTop 4] with s hs using hb s hs
  · -- strict quasi-concavity
    intro s1 s2 s3 h1 h12 h23
    by_contra hcon
    push Not at hcon
    set c := min (g s1) (g s3) with hc
    have hc0 : 0 < c := lt_min (hgpos s1 h1) (hgpos s3 (by linarith))
    set l := exp (-(2 * c)) with hl
    have hl0 : 0 < l := exp_pos _
    have hl1 : l < 1 := by rw [hl, Real.exp_lt_one_iff]; linarith
    obtain ⟨i1, e1⟩ := hM s1 h1 l hl0
    obtain ⟨i2, e2⟩ := hM s2 (by linarith) l hl0
    obtain ⟨i3, e3⟩ := hM s3 (by linarith) l hl0
    have p1 : 0 ≤ Zr s1 - l ^ (-s1/2) * Zq s1 := sub_nonneg.2 ((hcmp s1 h1 c).1 (min_le_left _ _))
    have p3 : 0 ≤ Zr s3 - l ^ (-s3/2) * Zq s3 := sub_nonneg.2 ((hcmp s3 (by linarith) c).1 (min_le_right _ _))
    have p2 : Zr s2 - l ^ (-s2/2) * Zq s2 ≤ 0 := sub_nonpos.2 ((hcmp' s2 (by linarith) c).1 hcon)
    have hDc : ContinuousOn (fun t => H t - F (l * t)) (Ioi 0) :=
      hHc.sub (hFc.comp (by fun_prop) fun t ht => mul_pos hl0 ht)
    -- the difference is negative for large `t`
    obtain ⟨Y, hY⟩ : ∃ Y, ∀ t ≥ Y, H t - F (l * t) < 0 := by
      have hsr1 := summable_exp hr hsr one_pos
      have hH1 : 0 ≤ H 1 := tsum_nonneg fun i => (exp_pos _).le
      have hlim : Tendsto (fun t : ℝ => (1 - l) * t - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by linarith))
      obtain ⟨Y, hY⟩ := eventually_atTop.1 (hlim.eventually_gt_atTop (log (H 1 + 1)))
      refine ⟨max Y 1, fun t ht => ?_⟩
      have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
      have h1 : H t ≤ exp (-(t - 1)) * H 1 := by
        rw [hH]
        simp only
        rw [← tsum_mul_left]
        refine (summable_exp hr hsr (by linarith)).tsum_le_tsum (fun i => ?_) (hsr1.mul_left _)
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [hr i]
      have h2 : exp (-(l * t)) ≤ F (l * t) := by
        have := (summable_exp hq hsq (by positivity : 0 < l * t)).le_tsum i0 fun i _ => (exp_pos _).le
        rwa [h0, one_mul] at this
      have h3 := hY t ((le_max_left _ _).trans ht)
      have h4 : H 1 + 1 < exp ((1 - l) * t - 1) := (Real.log_lt_iff_lt_exp (by linarith)).1 h3
      have h5 : exp (-(t - 1)) * exp ((1 - l) * t - 1) = exp (-(l * t)) := by rw [← Real.exp_add]; congr 1; ring
      have h6 := mul_lt_mul_of_pos_left h4 (exp_pos (-(t - 1)))
      have h7 := exp_pos (-(t-1))
      rw [h5] at h6
      nlinarith
    have hoo : OrdConnected {t | 0 < t ∧ 0 < H t - F (l * t)} := by
      simpa only [sub_pos] using hord l hl0 hl1
    have := sign_pattern hDc hoo hY (by linarith : s1/2 < s2/2) (by linarith : s2/2 < s3/2) i1 i2 i3
      (by rw [e1]; exact mul_nonneg (hG s1 h1).le p1) (by rw [e3]; exact mul_nonneg (hG s3 (by linarith)).le p3)
    rw [e2] at this
    have h9 := mul_nonpos_of_nonneg_of_nonpos (hG s2 (by linarith)).le p2
    linarith

end

section
open Set Filter Topology Real

/-- Shifted Gaussian sums over `ℤ`. -/
noncomputable def G (x u : ℝ) : ℝ := ∑' k : ℤ, exp (-(x * ((k:ℝ) + u) ^ 2))
/-- `T x = ∑ exp (-x k²)`. -/
noncomputable def T (x : ℝ) : ℝ := ∑' k : ℤ, exp (-(x * (k:ℝ) ^ 2))

lemma T_eq (x : ℝ) : T x = G x 0 := by simp [T, G]

lemma G_hasSum {x : ℝ} (hx : 0 < x) (u : ℝ) :
    HasSum (fun k : ℤ => exp (-(x * ((k:ℝ) + u) ^ 2))) (HurwitzZeta.evenKernel u (x / π)) := by
  convert! HurwitzZeta.hasSum_int_evenKernel u (div_pos hx pi_pos) using 3 with k
  field_simp

lemma G_summable {x : ℝ} (hx : 0 < x) (u : ℝ) : Summable fun k : ℤ => exp (-(x * ((k:ℝ) + u) ^ 2)) := (G_hasSum hx u).summable

lemma T_summable {x : ℝ} (hx : 0 < x) : Summable fun k : ℤ => exp (-(x * (k:ℝ) ^ 2)) := by simpa using G_summable hx 0

/-- Poisson summation for the shifted Gaussian sums. -/
lemma G_poisson {x : ℝ} (hx : 0 < x) (u : ℝ) :
    HasSum (fun k : ℤ => √(π / x) * (cos (2 * π * u * k) * exp (-(π ^ 2 / x * (k:ℝ) ^ 2)))) (G x u) := by
  have h1 : G x u = HurwitzZeta.evenKernel u (x / π) := (G_hasSum hx u).tsum_eq
  have hp : 0 < x / π := div_pos hx pi_pos
  rw [h1, HurwitzZeta.evenKernel_functional_equation]
  have h2 := HurwitzZeta.hasSum_int_cosKernel u (one_div_pos.2 hp)
  have h3 := Complex.hasSum_re h2
  have h4 : (1:ℝ) / (x / π) ^ (1/2:ℝ) = √(π / x) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_one, ← Real.sqrt_div zero_le_one, one_div_div]
  rw [h4]
  refine HasSum.mul_left _ ?_
  convert! h3 using 1
  · ext k
    have e1 : (2 * π * Complex.I * u * k : ℂ) = ((2 * π * u * k : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e1, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    congr 2
    field_simp

lemma G_pos {x : ℝ} (hx : 0 < x) (u : ℝ) : 0 < G x u :=
  (G_summable hx u).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

lemma T_pos {x : ℝ} (hx : 0 < x) : 0 < T x := by rw [T_eq]; exact G_pos hx 0

lemma T_poisson {x : ℝ} (hx : 0 < x) : T x = √(π / x) * T (π ^ 2 / x) := by
  have := (G_poisson hx 0).tsum_eq
  rw [T_eq, ← this, tsum_mul_left]
  simp [T]

lemma G_le_T {x : ℝ} (hx : 0 < x) (u : ℝ) : G x u ≤ T x := by
  have h1 := G_poisson hx u
  have h2 := G_poisson hx 0
  rw [T_eq]
  refine hasSum_le (fun k => ?_) h1 h2
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  simpa using Real.cos_le_one _

/-- Splitting a sum over `ℤ` as `0`, positive and negative numbers. -/
lemma tsum_int_even {f : ℤ → ℝ} (hf : Summable f) (he : ∀ k, f (-k) = f k) :
    ∑' k, f k = f 0 + 2 * ∑' n : ℕ, f (n + 1) := by
  have h := HasSum.of_nat_of_neg_add_one (f := f) (hf.comp_injective Nat.cast_injective).hasSum
    (hf.comp_injective (i := fun n : ℕ => -((n:ℤ) + 1)) (fun a b hab => by simpa using hab)).hasSum
  rw [h.tsum_eq]
  have h2 : ∑' n : ℕ, (f ∘ (Nat.cast : ℕ → ℤ)) n = f 0 + ∑' n : ℕ, f (n + 1) := by
    rw [(hf.comp_injective (i := (Nat.cast : ℕ → ℤ)) Nat.cast_injective).tsum_eq_zero_add]
    simp
  have h3 : ∑' n : ℕ, (f ∘ fun n : ℕ => -((n:ℤ) + 1)) n = ∑' n : ℕ, f (n + 1) := by
    simp only [Function.comp_def, he]
  rw [h2, h3]; ring

lemma T_le {x : ℝ} (hx : 0 < x) {r : ℝ} (hr : exp (-x) ≤ r) (hr1 : r < 1) : T x ≤ 1 + 2 * (r / (1 - r)) := by
  have hr0 : 0 < r := (exp_pos _).trans_le hr
  have h : T x = 1 + 2 * ∑' n : ℕ, exp (-(x * ((n:ℝ) + 1) ^ 2)) := by
    rw [T, tsum_int_even (T_summable hx) (fun k => by push_cast; ring_nf)]; simp
  rw [h]
  have hg : HasSum (fun n : ℕ => r * r ^ n) (r * (1 - r)⁻¹) := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left r
  have hle : ∀ n : ℕ, exp (-(x * ((n:ℝ) + 1) ^ 2)) ≤ r * r ^ n := by
    intro n
    have : exp (-(x * ((n:ℝ) + 1) ^ 2)) ≤ exp (-x) ^ (n + 1) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_nonneg hx.le this, mul_nonneg hx.le (mul_nonneg this this)]
    refine this.trans ((pow_le_pow_left₀ (exp_pos _).le hr _).trans_eq (by ring))
  have hs : Summable fun n : ℕ => exp (-(x * ((n:ℝ) + 1) ^ 2)) := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) hle hg.summable
  have := hs.tsum_le_tsum hle hg.summable
  rw [hg.tsum_eq] at this
  rw [div_eq_mul_inv]; linarith

lemma T_anti {x y : ℝ} (hx : 0 < x) (h : x < y) : T y < T x := by
  refine (T_summable (hx.trans h)).tsum_lt_tsum (i := 1) (fun k => ?_) ?_ (T_summable hx)
  · rw [Real.exp_le_exp]; nlinarith [sq_nonneg (k:ℝ)]
  · rw [Real.exp_lt_exp]; push_cast; linarith

/-- Sums over even and odd integers. -/
lemma tsum_even_odd {f : ℤ → ℝ} (hf : Summable f) : ∑' k, f k = ∑' j : ℤ, f (2 * j) + ∑' j : ℤ, f (2 * j + 1) := by
  have i1 : Function.Injective (fun j : ℤ => 2 * j) := fun a b h => by simpa using h
  have i2 : Function.Injective (fun j : ℤ => 2 * j + 1) := fun a b h => by simpa using h
  have hc : IsCompl (range fun j : ℤ => 2 * j) (range fun j : ℤ => 2 * j + 1) := by
    constructor
    · rw [disjoint_iff_inter_eq_empty]
      ext k; simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and, not_exists]
      rintro ⟨a, rfl⟩ b h; omega
    · rw [codisjoint_iff_le_sup]
      intro k _
      rcases Int.even_or_odd' k with ⟨c, h | h⟩
      · exact Or.inl ⟨c, h.symm⟩
      · exact Or.inr ⟨c, h.symm⟩
  have h1 := (i1.hasSum_range_iff (f := f)).2 (hf.comp_injective i1).hasSum
  have h2 := (i2.hasSum_range_iff (f := f)).2 (hf.comp_injective i2).hasSum
  exact (h1.add_isCompl hc h2).tsum_eq

end

section
open Set Filter Topology Real

/-- The quadratic form of the triangular lattice with side `1`. -/
def tri (x y : ℝ) : ℝ := x ^ 2 + x * y + y ^ 2

/-- Theta series of the triangular lattice shifted by `u (e₁ + e₂)`. -/
noncomputable def P (u t : ℝ) : ℝ := ∑' p : ℤ × ℤ, exp (-(tri (p.1 + u) (p.2 + u) * t))

lemma tri_ge (x y : ℝ) : (x ^ 2 + y ^ 2) / 2 ≤ tri x y := by unfold tri; nlinarith [sq_nonneg (x + y)]

lemma gauss2_summable {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (u v : ℝ) :
    Summable fun p : ℤ × ℤ => exp (-(x * ((p.1:ℝ) + u) ^ 2)) * exp (-(y * ((p.2:ℝ) + v) ^ 2)) :=
  (G_summable hx u).mul_of_nonneg (G_summable hy v) (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)

lemma tri_le_gauss2 {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    exp (-(tri x y * t)) ≤ exp (-(t / 2 * x ^ 2)) * exp (-(t / 2 * y ^ 2)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [tri_ge x y]

lemma P_summable' {t : ℝ} (ht : 0 < t) (u v : ℝ) : Summable fun p : ℤ × ℤ => exp (-(tri (p.1 + u) (p.2 + v) * t)) :=
  Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun _ => tri_le_gauss2 ht _ _)
    (gauss2_summable (half_pos ht) (half_pos ht) u v)

lemma P_summable {t : ℝ} (ht : 0 < t) (u : ℝ) : Summable fun p : ℤ × ℤ => exp (-(tri (p.1 + u) (p.2 + u) * t)) := P_summable' ht u u

/-- The layer `k` of fcc is a copy of the triangular lattice, shifted unless `3 ∣ k`. -/
lemma layer (t : ℝ) (k : ℤ) :
    ∑' p : ℤ × ℤ, exp (-(tri (p.1 - (k:ℝ) / 3) (p.2 + 2 * (k:ℝ) / 3) * t)) = if 3 ∣ k then P 0 t else P (1/3) t := by
  have h : k = 3 * (k / 3) ∨ k = 3 * (k / 3) + 1 ∨ k = 3 * (k / 3) + 2 := by omega
  set j := k / 3
  rcases h with h | h | h
  · rw [if_pos ⟨j, h⟩, P]
    let e : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.addRight (-j)).prodCongr (Equiv.addRight (2 * j))
    refine (Equiv.tsum_eq e (fun p : ℤ × ℤ => exp (-(tri (p.1 + 0) (p.2 + 0) * t)))).symm.trans ?_ |>.symm
    refine tsum_congr fun p => ?_
    simp only [e, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight]
    congr 3; rw [h]; push_cast; unfold tri; ring
  · rw [if_neg (by omega), P]
    let e : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.subLeft j).prodCongr (Equiv.subLeft (-(2 * j) - 1))
    refine (Equiv.tsum_eq e (fun p : ℤ × ℤ => exp (-(tri (p.1 + 1/3) (p.2 + 1/3) * t)))).symm.trans ?_ |>.symm
    refine tsum_congr fun p => ?_
    simp only [e, Equiv.prodCongr_apply, Prod.map, Equiv.subLeft_apply]
    congr 3; rw [h]; push_cast; unfold tri; ring
  · rw [if_neg (by omega), P]
    let e : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.addRight (-j - 1)).prodCongr (Equiv.addRight (2 * j + 1))
    refine (Equiv.tsum_eq e (fun p : ℤ × ℤ => exp (-(tri (p.1 + 1/3) (p.2 + 1/3) * t)))).symm.trans ?_ |>.symm
    refine tsum_congr fun p => ?_
    simp only [e, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight]
    congr 3; rw [h]; push_cast; unfold tri; ring

/-- `|p|²` for the fcc point with layer coordinates `(k, m, n)`. -/
noncomputable def qF (w : ℤ × ℤ × ℤ) : ℝ := tri (w.2.1 - (w.1:ℝ) / 3) (w.2.2 + 2 * (w.1:ℝ) / 3) + 2 / 3 * (w.1:ℝ) ^ 2
/-- `|p|²` for the points of the two sublattices of hcp, with layer coordinates `(k, m, n)`. -/
noncomputable def q0 (w : ℤ × ℤ × ℤ) : ℝ := tri w.2.1 w.2.2 + 8 / 3 * (w.1:ℝ) ^ 2
noncomputable def q1 (w : ℤ × ℤ × ℤ) : ℝ := tri (w.2.1 + 1 / 3) (w.2.2 + 1 / 3) + 8 / 3 * ((w.1:ℝ) + 1 / 2) ^ 2

lemma q0_hasSum {t : ℝ} (ht : 0 < t) : HasSum (fun w => exp (-(q0 w * t))) (T (8/3*t) * P 0 t) := by
  have h1 := T_summable (by positivity : 0 < 8/3*t)
  have h2 := P_summable ht 0
  have h3 := h1.mul_of_nonneg h2 (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
  have h4 := h1.hasSum.mul h2.hasSum h3
  refine h4.congr_fun fun w => ?_
  simp only [q0]
  rw [← Real.exp_add]; congr 1; simp only [add_zero]; ring

lemma q1_hasSum {t : ℝ} (ht : 0 < t) : HasSum (fun w => exp (-(q1 w * t))) (G (8/3*t) (1/2) * P (1/3) t) := by
  have h1 := G_summable (by positivity : 0 < 8/3*t) (1/2)
  have h2 := P_summable ht (1/3)
  have h3 := h1.mul_of_nonneg h2 (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
  have h4 := h1.hasSum.mul h2.hasSum h3
  refine h4.congr_fun fun w => ?_
  simp only [q1]
  rw [← Real.exp_add]; congr 1; ring

/-- The half-integer sum in terms of `T`. -/
lemma G_half {x : ℝ} (hx : 0 < x) : G (4 * x) (1/2) = T x - T (4 * x) := by
  have h := tsum_even_odd (T_summable hx)
  have h1 : ∑' j : ℤ, exp (-(x * ((2 * j : ℤ):ℝ) ^ 2)) = T (4 * x) := by
    unfold T; refine tsum_congr fun j => ?_
    congr 1; push_cast; ring
  have h2 : ∑' j : ℤ, exp (-(x * ((2 * j + 1 : ℤ):ℝ) ^ 2)) = G (4 * x) (1/2) := by
    unfold G; refine tsum_congr fun j => ?_
    congr 1; push_cast; ring
  rw [h1, h2] at h
  have : T x = ∑' k : ℤ, exp (-(x * (k:ℝ) ^ 2)) := rfl
  linarith

lemma qF_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun w => exp (-(qF w * t))) (P (1/3) t * T (2/3*t) + (P 0 t - P (1/3) t) * T (6*t)) := by
  have hf : ∀ w : ℤ × ℤ × ℤ, exp (-(qF w * t)) =
      exp (-(2/3*t * (w.1:ℝ) ^ 2)) * exp (-(tri (w.2.1 - (w.1:ℝ) / 3) (w.2.2 + 2 * (w.1:ℝ) / 3) * t)) := by
    intro w; rw [← Real.exp_add]; congr 1; unfold qF; ring
  have hin : ∀ k : ℤ, Summable fun p : ℤ × ℤ => exp (-(tri (p.1 - (k:ℝ) / 3) (p.2 + 2 * (k:ℝ) / 3) * t)) := by
    intro k
    simpa [sub_eq_add_neg] using P_summable' ht (-((k:ℝ) / 3)) (2 * (k:ℝ) / 3)
  have hk : Summable fun k : ℤ => exp (-(2/3*t * (k:ℝ) ^ 2)) := T_summable (by positivity)
  have hP : ∀ u, 0 ≤ P u t := fun u => tsum_nonneg fun _ => (exp_pos _).le
  have hval : ∀ k : ℤ, ∑' p : ℤ × ℤ, exp (-(qF (k, p) * t)) =
      P (1/3) t * exp (-(2/3*t * (k:ℝ) ^ 2)) + (P 0 t - P (1/3) t) * (if 3 ∣ k then exp (-(2/3*t * (k:ℝ) ^ 2)) else 0) := by
    intro k
    simp_rw [hf]
    rw [tsum_mul_left, layer]
    split_ifs <;> ring
  have h3 : HasSum (fun k : ℤ => if 3 ∣ k then exp (-(2/3*t * (k:ℝ) ^ 2)) else 0) (T (6*t)) := by
    have inj : Function.Injective (fun j : ℤ => 3 * j) := fun a b h => by simpa using h
    refine (inj.hasSum_iff (f := fun k : ℤ => if 3 ∣ k then exp (-(2/3*t * (k:ℝ) ^ 2)) else 0) ?_).1 ?_
    · intro k hk
      exact if_neg fun ⟨j, hj⟩ => hk ⟨j, hj.symm⟩
    · refine (T_summable (by positivity : 0 < 6*t)).hasSum.congr_fun fun j => ?_
      simp only [Function.comp, dvd_mul_right, if_true]
      congr 1; push_cast; ring
  have hk2 := (hk.hasSum.mul_left (P (1/3) t)).add (h3.mul_left (P 0 t - P (1/3) t))
  have hsum : Summable fun w : ℤ × ℤ × ℤ => exp (-(qF w * t)) := by
    rw [summable_prod_of_nonneg (fun _ => (exp_pos _).le)]
    refine ⟨fun k => ?_, ?_⟩
    · simp_rw [hf]; exact (hin k).mul_left _
    · simp_rw [hval]; exact hk2.summable
  have := hsum.hasSum
  rw [hsum.tsum_prod] at this
  simp_rw [hval] at this
  rwa [hk2.tsum_eq] at this

/-- The two theta series differ by a product. -/
lemma theta_diff {t : ℝ} (ht : 0 < t) :
    (∑' w, exp (-(q0 w * t)) + ∑' w, exp (-(q1 w * t))) - ∑' w, exp (-(qF w * t)) =
      (P 0 t - P (1/3) t) * (T (8/3*t) - T (6*t)) := by
  rw [(q0_hasSum ht).tsum_eq, (q1_hasSum ht).tsum_eq, (qF_hasSum ht).tsum_eq,
    show 8/3*t = 4 * (2/3*t) by ring, G_half (by positivity : 0 < 2/3*t)]
  ring

end

section
open Set Filter Topology Real

/-- The coefficients after Poisson summation: `3` if `m ≡ n (mod 2)` and `3 ∤ n`, and `0` otherwise. -/
def cf (p : ℤ × ℤ) : ℝ := if (p.1 - p.2) % 2 = 0 ∧ p.2 % 3 ≠ 0 then 3 else 0

lemma cf_eq (p : ℤ × ℤ) :
    1 + cos (2 * π * (1/2) * p.1) * cos (2 * π * (1/2) * p.2) - cos (2 * π * (1/2) * p.1) * cos (2 * π * (1/6) * p.2)
      - cos (2 * π * 1 * p.1) * cos (2 * π * (2/3) * p.2) = cf p := by
  obtain ⟨m, n⟩ := p
  simp only [cf]
  have hm1 : cos (2 * π * 1 * m) = 1 := by
    rw [show 2 * π * 1 * (m:ℝ) = m * (2 * π) by ring]; exact Real.cos_int_mul_two_pi m
  have c60 : cos (π / 3) = 1 / 2 := Real.cos_pi_div_three
  have c120 : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, c60]
  have hm : cos (2 * π * (1/2) * m) = if m % 2 = 0 then 1 else -1 := by
    rcases Int.even_or_odd' m with ⟨j, h | h⟩
    · rw [if_pos (by omega), h, show 2 * π * (1/2) * ((2 * j : ℤ):ℝ) = j * (2 * π) by push_cast; ring]
      exact Real.cos_int_mul_two_pi j
    · rw [if_neg (by omega), h, show 2 * π * (1/2) * ((2 * j + 1 : ℤ):ℝ) = π + j * (2 * π) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi]
  rw [hm1, hm]
  -- `n` modulo `6`
  have hn : n = 6 * (n / 6) + n % 6 := by omega
  have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  set j := n / 6
  have red : ∀ (r : ℤ), n = 6 * j + r → cos (2 * π * (1/2) * n) = cos (π * r) ∧ cos (2 * π * (1/6) * n) = cos (π * r / 3)
      ∧ cos (2 * π * (2/3) * n) = cos (4 * π * r / 3) := by
    intro r h
    refine ⟨?_, ?_, ?_⟩
    · rw [h, show 2 * π * (1/2) * ((6 * j + r : ℤ):ℝ) = π * r + (3 * j : ℤ) * (2 * π) by push_cast; ring, Real.cos_add_int_mul_two_pi]
    · rw [h, show 2 * π * (1/6) * ((6 * j + r : ℤ):ℝ) = π * r / 3 + j * (2 * π) by push_cast; ring, Real.cos_add_int_mul_two_pi]
    · rw [h, show 2 * π * (2/3) * ((6 * j + r : ℤ):ℝ) = 4 * π * r / 3 + (4 * j : ℤ) * (2 * π) by push_cast; ring, Real.cos_add_int_mul_two_pi]
  have two : ∀ x : ℝ, cos (x + 2 * π) = cos x := Real.cos_add_two_pi
  rcases hr with h | h | h | h | h | h <;> rw [h] at hn <;> obtain ⟨e1, e2, e3⟩ := red _ hn <;> rw [e1, e2, e3]
  · rw [if_neg (show ¬((m - n) % 2 = 0 ∧ n % 3 ≠ 0) by omega)]; simp
  · have a1 : cos (π * ((1:ℤ):ℝ)) = -1 := by simp
    have a2 : cos (π * ((1:ℤ):ℝ) / 3) = 1/2 := by simp
    have a3 : cos (4 * π * ((1:ℤ):ℝ) / 3) = -(1/2) := by
      rw [show 4 * π * ((1:ℤ):ℝ) / 3 = π / 3 + π by push_cast; ring, Real.cos_add_pi, c60]
    rw [a1, a2, a3]
    by_cases hm2 : m % 2 = 0
    · rw [if_pos hm2, if_neg (by omega)]; norm_num
    · rw [if_neg hm2, if_pos (by omega)]; norm_num
  · have a1 : cos (π * ((2:ℤ):ℝ)) = 1 := by rw [show π * ((2:ℤ):ℝ) = 2 * π by push_cast; ring]; exact Real.cos_two_pi
    have a2 : cos (π * ((2:ℤ):ℝ) / 3) = -(1/2) := by rw [show π * ((2:ℤ):ℝ) / 3 = 2 * π / 3 by push_cast; ring, c120]
    have a3 : cos (4 * π * ((2:ℤ):ℝ) / 3) = -(1/2) := by
      rw [show 4 * π * ((2:ℤ):ℝ) / 3 = 2 * π / 3 + 2 * π by push_cast; ring, two, c120]
    rw [a1, a2, a3]
    by_cases hm2 : m % 2 = 0
    · rw [if_pos hm2, if_pos (by omega)]; norm_num
    · rw [if_neg hm2, if_neg (by omega)]; norm_num
  · have a1 : cos (π * ((3:ℤ):ℝ)) = -1 := by
      rw [show π * ((3:ℤ):ℝ) = π + 2 * π by push_cast; ring, two, Real.cos_pi]
    have a2 : cos (π * ((3:ℤ):ℝ) / 3) = -1 := by rw [show π * ((3:ℤ):ℝ) / 3 = π by push_cast; ring, Real.cos_pi]
    have a3 : cos (4 * π * ((3:ℤ):ℝ) / 3) = 1 := by
      rw [show 4 * π * ((3:ℤ):ℝ) / 3 = 2 * π + 2 * π by push_cast; ring, two, Real.cos_two_pi]
    rw [a1, a2, a3, if_neg (show ¬((m - n) % 2 = 0 ∧ n % 3 ≠ 0) by omega)]
    split_ifs <;> norm_num
  · have a1 : cos (π * ((4:ℤ):ℝ)) = 1 := by
      rw [show π * ((4:ℤ):ℝ) = 2 * π + 2 * π by push_cast; ring, two, Real.cos_two_pi]
    have a2 : cos (π * ((4:ℤ):ℝ) / 3) = -(1/2) := by
      rw [show π * ((4:ℤ):ℝ) / 3 = π / 3 + π by push_cast; ring, Real.cos_add_pi, c60]
    have a3 : cos (4 * π * ((4:ℤ):ℝ) / 3) = -(1/2) := by
      rw [show 4 * π * ((4:ℤ):ℝ) / 3 = π / 3 + π + 2 * π + 2 * π by push_cast; ring, two, two, Real.cos_add_pi, c60]
    rw [a1, a2, a3]
    by_cases hm2 : m % 2 = 0
    · rw [if_pos hm2, if_pos (by omega)]; norm_num
    · rw [if_neg hm2, if_neg (by omega)]; norm_num
  · have a1 : cos (π * ((5:ℤ):ℝ)) = -1 := by
      rw [show π * ((5:ℤ):ℝ) = π + 2 * π + 2 * π by push_cast; ring, two, two, Real.cos_pi]
    have a2 : cos (π * ((5:ℤ):ℝ) / 3) = 1/2 := by
      rw [show π * ((5:ℤ):ℝ) / 3 = 2 * π - π / 3 by push_cast; ring, Real.cos_two_pi_sub, c60]
    have a3 : cos (4 * π * ((5:ℤ):ℝ) / 3) = -(1/2) := by
      rw [show 4 * π * ((5:ℤ):ℝ) / 3 = 2 * π / 3 + 2 * π + 2 * π + 2 * π by push_cast; ring, two, two, two, c120]
    rw [a1, a2, a3]
    by_cases hm2 : m % 2 = 0
    · rw [if_pos hm2, if_neg (by omega)]; norm_num
    · rw [if_neg hm2, if_pos (by omega)]; norm_num

/-- The triangular theta series as a sum of two products of one-dimensional ones. -/
lemma P_split {t : ℝ} (ht : 0 < t) (u : ℝ) :
    P u t = G t (u + u/2) * G (3*t) (u/2) + G t (u + u/2 + 1/2) * G (3*t) (u/2 + 1/2) := by
  have hs := P_summable ht u
  have hs' : Summable fun p : ℤ × ℤ => exp (-(tri (p.2 + u) (p.1 + u) * t)) := (Equiv.prodComm ℤ ℤ).summable_iff.2 hs
  have h0 : P u t = ∑' n : ℤ, ∑' m : ℤ, exp (-(tri (m + u) (n + u) * t)) := by
    rw [← hs'.tsum_prod, P, ← (Equiv.prodComm ℤ ℤ).tsum_eq]; rfl
  have hin : Summable fun n : ℤ => ∑' m : ℤ, exp (-(tri (m + u) (n + u) * t)) := hs'.prod
  rw [h0, tsum_even_odd hin]
  congr 1
  · have : ∀ j : ℤ, ∑' m : ℤ, exp (-(tri (m + u) (((2 * j : ℤ):ℝ) + u) * t)) = G t (u + u/2) * exp (-(3 * t * ((j:ℝ) + u/2) ^ 2)) := by
      intro j
      rw [G, ← tsum_mul_right, ← (Equiv.addRight (-j)).tsum_eq]
      refine tsum_congr fun m => ?_
      rw [← Real.exp_add]; congr 1
      simp only [Equiv.coe_addRight]; push_cast; unfold tri; ring
    simp_rw [this]
    rw [tsum_mul_left]; rfl
  · have : ∀ j : ℤ, ∑' m : ℤ, exp (-(tri (m + u) (((2 * j + 1 : ℤ):ℝ) + u) * t)) =
        G t (u + u/2 + 1/2) * exp (-(3 * t * ((j:ℝ) + (u/2 + 1/2)) ^ 2)) := by
      intro j
      rw [G, ← tsum_mul_right, ← (Equiv.addRight (-j)).tsum_eq]
      refine tsum_congr fun m => ?_
      rw [← Real.exp_add]; congr 1
      simp only [Equiv.coe_addRight]; push_cast; unfold tri; ring
    simp_rw [this]
    rw [tsum_mul_left]; rfl

/-- Poisson summation for the difference of the two triangular theta series: all coefficients are nonnegative. -/
lemma P_diff {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℤ × ℤ => cf p * exp (-((3 * (p.1:ℝ) ^ 2 + (p.2:ℝ) ^ 2) * (π ^ 2 / (3 * t)))))
      ((P 0 t - P (1/3) t) * (√3 * t / π)) := by
  have h3 : 0 < 3 * t := by positivity
  have prod : ∀ u v : ℝ, HasSum (fun p : ℤ × ℤ => cos (2 * π * u * p.1) * cos (2 * π * v * p.2) *
      exp (-((3 * (p.1:ℝ) ^ 2 + (p.2:ℝ) ^ 2) * (π ^ 2 / (3 * t))))) (G t u * G (3*t) v * (√3 * t / π)) := by
    intro u v
    have h1 := G_poisson ht u
    have h2 := G_poisson h3 v
    have hb : ∀ (x w : ℝ), 0 < x → Summable fun k : ℤ => ‖√(π / x) * (cos (2 * π * w * k) * exp (-(π ^ 2 / x * (k:ℝ) ^ 2)))‖ := by
      intro x w hx
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((T_summable (by positivity : 0 < π ^ 2 / x)).mul_left √(π / x))
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (exp_pos _).le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      exact mul_le_of_le_one_left (exp_pos _).le (Real.abs_cos_le_one _)
    have hs := summable_mul_of_summable_norm (hb t u ht) (hb (3*t) v h3)
    have := (h1.mul h2 hs).mul_right (√3 * t / π)
    refine this.congr_fun fun p => ?_
    have e1 : exp (-((3 * (p.1:ℝ) ^ 2 + (p.2:ℝ) ^ 2) * (π ^ 2 / (3 * t)))) =
        exp (-(π ^ 2 / t * (p.1:ℝ) ^ 2)) * exp (-(π ^ 2 / (3 * t) * (p.2:ℝ) ^ 2)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have e2 : √(π / t) * √(π / (3 * t)) * (√3 * t / π) = 1 := by
      rw [← Real.sqrt_mul (by positivity), show π / t * (π / (3 * t)) = (π / t) ^ 2 / 3 by field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
      field_simp
    rw [e1]
    linear_combination (-(cos (2 * π * u * p.1) * cos (2 * π * v * p.2) * (exp (-(π ^ 2 / t * (p.1:ℝ) ^ 2)) * exp (-(π ^ 2 / (3 * t) * (p.2:ℝ) ^ 2))))) * e2
  have h := (((prod 0 0).add (prod (1/2) (1/2))).sub (prod (1/2) (1/6))).sub (prod 1 (2/3))
  have e : G t 0 * G (3*t) 0 * (√3 * t / π) + G t (1/2) * G (3*t) (1/2) * (√3 * t / π) - G t (1/2) * G (3*t) (1/6) * (√3 * t / π)
      - G t 1 * G (3*t) (2/3) * (√3 * t / π) = (P 0 t - P (1/3) t) * (√3 * t / π) := by
    rw [P_split ht 0, P_split ht (1/3)]
    norm_num
    ring
  rw [e] at h
  refine h.congr_fun fun p => ?_
  rw [← cf_eq p]
  simp only [mul_zero, zero_mul, Real.cos_zero]
  ring

end

section
open Set Filter Topology Real MeasureTheory

/-- `(e^{u t} - e^{v t}) / t` is a convex function of `t > 0`, being the integral of `e^{x t}` over `x ∈ [v, u]`. -/
lemma expdiff_conv {u v : ℝ} (hvu : v ≤ u) {t₁ t₂ a b : ℝ} (h1 : 0 < t₁) (h2 : 0 < t₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (exp (u * (a * t₁ + b * t₂)) - exp (v * (a * t₁ + b * t₂))) / (a * t₁ + b * t₂) ≤
      a * ((exp (u * t₁) - exp (v * t₁)) / t₁) + b * ((exp (u * t₂) - exp (v * t₂)) / t₂) := by
  have key : ∀ t : ℝ, 0 < t → (exp (u * t) - exp (v * t)) / t = ∫ x in v..u, exp (x * t) := by
    intro t ht
    rw [intervalIntegral.integral_comp_mul_right (fun x => exp x) ht.ne', integral_exp, smul_eq_mul]
    field_simp
  have h12 : 0 < a * t₁ + b * t₂ := by
    rcases eq_or_lt_of_le ha with h | h
    · rw [← h] at hab ⊢; have : b = 1 := by linarith
      rw [this]; linarith
    · nlinarith [mul_pos h h1, mul_nonneg hb h2.le]
  have ic : ∀ t : ℝ, IntervalIntegrable (fun x => exp (x * t)) volume v u := fun t =>
    (by fun_prop : Continuous fun x : ℝ => exp (x * t)).intervalIntegrable _ _
  rw [key _ h12, key _ h1, key _ h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((ic _).const_mul _) ((ic _).const_mul _)]
  refine intervalIntegral.integral_mono_on hvu (ic _) (((ic _).const_mul _).add ((ic _).const_mul _)) fun x _ => ?_
  have := convexOn_exp.2 (mem_univ (x * t₁)) (mem_univ (x * t₂)) ha hb hab
  simp only [smul_eq_mul] at this
  calc exp (x * (a * t₁ + b * t₂)) = exp (a * (x * t₁) + b * (x * t₂)) := by congr 1; ring
    _ ≤ _ := this

/-- The function `t ↦ e^{α t} (F(l t) - F(t)) / t` is convex, for every real `α`. -/
lemma convA {ι : Type*} {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∀ t > 0, Summable fun i => exp (-(q i * t))) {l : ℝ} (hl : 0 < l) (hl1 : l < 1)
    (α : ℝ) : ConvexOn ℝ (Ioi 0) fun t => exp (α * t) * ((∑' i, exp (-(q i * (l * t))) - ∑' i, exp (-(q i * t))) / t) := by
  have hf : ∀ t > 0, HasSum (fun i => (exp ((α - q i * l) * t) - exp ((α - q i) * t)) / t)
      (exp (α * t) * ((∑' i, exp (-(q i * (l * t))) - ∑' i, exp (-(q i * t))) / t)) := by
    intro t ht
    have := (((hs (l * t) (by positivity)).hasSum.sub (hs t ht).hasSum).div_const t).mul_left (exp (α * t))
    refine this.congr_fun fun i => ?_
    rw [← mul_div_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add]
    congr 3 <;> ring
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ Ioi (0:ℝ) := convex_Ioi 0 hx hy ha hb hab
  simp only [smul_eq_mul] at hxy ⊢
  refine hasSum_le (fun i => ?_) (hf _ hxy) (((hf x hx).mul_left a).add ((hf y hy).mul_left b))
  exact expdiff_conv (by nlinarith [hq i]) hx hy ha hb hab

/-- A log-concave function beats all the exponentially tilted convex ones on an interval. -/
lemma between {A r : ℝ → ℝ} {S : Set ℝ} (hA : ∀ α : ℝ, ConvexOn ℝ (Ioi 0) fun t => exp (α * t) * A t)
    (hS : S ⊆ Ioi 0) (hr : ∀ t ∈ S, 0 < r t) (hc : ConcaveOn ℝ S fun t => log (r t))
    {x y z : ℝ} (hx : x ∈ S) (hz : z ∈ S) (hxy : x ≤ y) (hyz : y ≤ z) (h1 : A x < r x) (h3 : A z < r z) : A y < r y := by
  rcases eq_or_lt_of_le hxy with h | hxy'
  · rwa [← h]
  have hxz : 0 < z - x := by linarith
  set α := (log (r x) - log (r z)) / (z - x) with hα
  have hα' : α * (z - x) = log (r x) - log (r z) := div_mul_cancel₀ _ hxz.ne'
  set a := (z - y) / (z - x) with ha
  set b := (y - x) / (z - x) with hb
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hxz.le
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hxz.le
  have hab : a + b = 1 := by rw [ha, hb, ← add_div]; rw [div_eq_one_iff_eq hxz.ne']; ring
  have hy : a * x + b * y - b * y + b * z = y := by
    rw [ha, hb]; field_simp; ring
  have hy' : a * x + b * z = y := by linarith
  have c1 := (hA α).2 (hS hx) (hS hz) ha0 hb0 hab
  have c2 := hc.2 hx hz ha0 hb0 hab
  have hyS : y ∈ S := by
    have := hc.1 hx hz ha0 hb0 hab
    simp only [smul_eq_mul] at this
    rwa [hy'] at this
  simp only [smul_eq_mul] at c1 c2
  rw [hy'] at c1 c2
  have e1 : exp (α * x) * r x = exp (α * z) * r z := by
    rw [← Real.exp_log (hr x hx), ← Real.exp_log (hr z hz), ← Real.exp_add, ← Real.exp_add]
    congr 1; linarith
  have e2 : exp (α * x) * r x ≤ exp (α * y) * r y := by
    have h5 : log (r x) + α * x = log (r z) + α * z := by linarith
    have : α * x + log (r x) ≤ α * y + log (r y) := by
      have h6 : α * y = a * (α * x) + b * (α * z) := by rw [← hy']; ring
      have h7 : α * x + log (r x) = a * (log (r x) + α * x) + b * (log (r z) + α * z) := by
        rw [← h5, ← add_mul, hab]; ring
      rw [h7, h6]; linarith
    calc exp (α * x) * r x = exp (α * x + log (r x)) := by rw [Real.exp_add, Real.exp_log (hr x hx)]
      _ ≤ exp (α * y + log (r y)) := Real.exp_le_exp.2 this
      _ = _ := by rw [Real.exp_add, Real.exp_log (hr y hyS)]
  have l1 : exp (α * x) * A x < exp (α * x) * r x := mul_lt_mul_of_pos_left h1 (exp_pos _)
  have l3 : exp (α * z) * A z < exp (α * x) * r x := by rw [e1]; exact mul_lt_mul_of_pos_left h3 (exp_pos _)
  have : exp (α * y) * A y < exp (α * y) * r y := by
    refine (c1.trans_lt ?_).trans_le e2
    rcases eq_or_lt_of_le ha0 with h | h
    · have : b = 1 := by linarith
      rw [← h, this]; linarith
    · calc a * (exp (α * x) * A x) + b * (exp (α * z) * A z) < a * (exp (α * x) * r x) + b * (exp (α * x) * r x) :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left l1 h) (mul_le_mul_of_nonneg_left l3.le hb0)
        _ = exp (α * x) * r x := by rw [← add_mul, hab, one_mul]
  exact lt_of_mul_lt_mul_left this (exp_pos _).le

/-- A convex function that does not decrease from `x` to `y` is monotone from `y` on. -/
lemma convex_mono {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f) {x y u v : ℝ} (hx : 0 < x) (hxy : x < y) (h : f x ≤ f y) (hu : y ≤ u) (huv : u ≤ v) :
    f u ≤ f v := by
  have hyu : f y ≤ f u := by
    rcases eq_or_lt_of_le hu with h' | h'
    · rw [h']
    · have := hf.slope_mono_adjacent (mem_Ioi.2 hx) (mem_Ioi.2 (hx.trans (hxy.trans h'))) hxy h'
      have h0 : 0 ≤ (f y - f x) / (y - x) := div_nonneg (by linarith) (by linarith)
      have := h0.trans this
      rw [le_div_iff₀ (by linarith)] at this; linarith
  rcases eq_or_lt_of_le huv with h' | h'
  · rw [h']
  · have := hf.slope_mono_adjacent (mem_Ioi.2 hx) (mem_Ioi.2 (hx.trans ((hxy.trans_le hu).trans h'))) (hxy.trans_le hu) h'
    have h0 : 0 ≤ (f u - f x) / (u - x) := div_nonneg (by linarith) (by linarith)
    have := h0.trans this
    rw [le_div_iff₀ (by linarith)] at this; linarith

/-- The three regions put together: `{A < r}` is an interval. -/
lemma region_ordConnected {A r : ℝ → ℝ} {p s α x₀ : ℝ} (hp : 0 < p) (hps : p ≤ s)
    (hA : ∀ α : ℝ, ConvexOn ℝ (Ioi 0) fun t => exp (α * t) * A t)
    (hanti : AntitoneOn A (Ioi 0)) (hr : ∀ t > 0, 0 < r t)
    (h1 : MonotoneOn r (Ioc 0 p)) (h2 : ConcaveOn ℝ (Icc p s) fun t => log (r t))
    (h3 : AntitoneOn (fun t => exp (α * t) * r t) (Ici s))
    (h4 : (∀ t ≥ s, r t ≤ A t) ∨ (0 < x₀ ∧ x₀ < s ∧ exp (α * x₀) * A x₀ ≤ exp (α * s) * A s)) :
    OrdConnected {t | 0 < t ∧ A t < r t} := by
  -- the set is closed upwards in `(0, p]`
  have up : ∀ x y, 0 < x → x ≤ y → y ≤ p → A x < r x → A y < r y := by
    intro x y hx hxy hy h
    exact ((hanti hx (hx.trans_le hxy) hxy).trans_lt h).trans_le (h1 ⟨hx, hxy.trans hy⟩ ⟨hx.trans_le hxy, hy⟩ hxy)
  -- and closed downwards in `[s, ∞)`
  have down : ∀ y z, s ≤ y → y ≤ z → A z < r z → A y < r y := by
    intro y z hy hyz h
    rcases h4 with h4 | ⟨hx0, hxs, h4⟩
    · exact absurd (h4 z (hy.trans hyz)) (not_le.2 h)
    · have m := convex_mono (hA α) hx0 hxs h4 hy hyz
      have := h3 (mem_Ici.2 hy) (mem_Ici.2 (hy.trans hyz)) hyz
      simp only at this
      have : exp (α * y) * A y < exp (α * y) * r y :=
        (m.trans_lt (mul_lt_mul_of_pos_left h (exp_pos _))).trans_le this
      exact lt_of_mul_lt_mul_left this (exp_pos _).le
  have hsp : Icc p s ⊆ Ioi 0 := fun t ht => hp.trans_le ht.1
  refine ⟨?_⟩
  rintro x ⟨hx, hx'⟩ z ⟨hz, hz'⟩ y ⟨hxy, hyz⟩
  refine ⟨hx.trans_le hxy, ?_⟩
  rcases le_or_gt y p with h | h
  · exact up x y hx hxy h hx'
  rcases le_or_gt s y with h' | h'
  · exact down y z h' hyz hz'
  -- `y` lies in the middle region
  have hX : max x p ∈ Icc p s ∧ max x p ≤ y ∧ A (max x p) < r (max x p) := by
    refine ⟨⟨le_max_right _ _, max_le (hxy.trans h'.le) hps⟩, max_le hxy h.le, ?_⟩
    rcases le_total x p with h5 | h5
    · rw [max_eq_right h5]; exact up x p hx h5 le_rfl hx'
    · rwa [max_eq_left h5]
  have hZ : min z s ∈ Icc p s ∧ y ≤ min z s ∧ A (min z s) < r (min z s) := by
    refine ⟨⟨le_min (h.le.trans hyz) hps, min_le_right _ _⟩, le_min hyz h'.le, ?_⟩
    rcases le_total z s with h5 | h5
    · rwa [min_eq_left h5]
    · rw [min_eq_right h5]; exact down s z le_rfl h5 hz'
  exact between hA hsp (fun t ht => hr t (hsp ht)) h2 hX.1 hZ.1 hX.2.1 hZ.2.1 hX.2.2 hZ.2.2

/-- If `f ≥ 1`, `Q` is convex and `f - Q` is concave, then `log f - Q` is concave. -/
lemma log_sub_concave {f Q : ℝ → ℝ} {S : Set ℝ} (hf : ∀ t ∈ S, 1 ≤ f t) (hQ : ConvexOn ℝ S Q) (hfQ : ConcaveOn ℝ S fun t => f t - Q t) :
    ConcaveOn ℝ S fun t => log (f t) - Q t := by
  refine ⟨hQ.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := hQ.2 hx hy ha hb hab
  have h2 := hfQ.2 hx hy ha hb hab
  have hm := hf _ (hQ.1 hx hy ha hb hab)
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (show f x ∈ Ioi 0 from by have := hf x hx; exact mem_Ioi.2 (by linarith))
    (show f y ∈ Ioi 0 from by have := hf y hy; exact mem_Ioi.2 (by linarith)) ha hb hab
  simp only [smul_eq_mul] at *
  set m := a * x + b * y
  set A := a * f x + b * f y
  set d := a * Q x + b * Q y - Q m with hd
  have hd0 : 0 ≤ d := by linarith
  have hA1 : 1 ≤ A := by
    have := mul_le_mul_of_nonneg_left (hf x hx) ha
    have := mul_le_mul_of_nonneg_left (hf y hy) hb
    linarith
  have hAd : A - d ≤ f m := by
    have : a * (f x - Q x) + b * (f y - Q y) = A - (a * Q x + b * Q y) := by simp only [A]; ring
    linarith
  -- `log A ≤ log (f m) + d`
  have : log A ≤ log (f m) + d := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add, Real.exp_log (by linarith)]
    have h3 := Real.add_one_le_exp d
    nlinarith
  have e : a * (log (f x) - Q x) + b * (log (f y) - Q y) = a * log (f x) + b * log (f y) - (a * Q x + b * Q y) := by ring
  rw [e]; linarith

/-- `(F(l t) - F(t)) / t` decreases. -/
lemma antiA {ι : Type*} {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∀ t > 0, Summable fun i => exp (-(q i * t))) {l : ℝ} (hl : 0 < l) (hl1 : l < 1) :
    AntitoneOn (fun t => (∑' i, exp (-(q i * (l * t))) - ∑' i, exp (-(q i * t))) / t) (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : (0:ℝ) < x := hx
  have hy0 : (0:ℝ) < y := hy
  have hf : ∀ t > 0, HasSum (fun i => (exp (-(q i * (l * t))) - exp (-(q i * t))) / t)
      ((∑' i, exp (-(q i * (l * t))) - ∑' i, exp (-(q i * t))) / t) := fun t ht =>
    ((hs (l * t) (by positivity)).hasSum.sub (hs t ht).hasSum).div_const t
  refine hasSum_le (fun i => ?_) (hf y hy) (hf x hx)
  have key : ∀ t : ℝ, 0 < t → (exp (-(q i * (l * t))) - exp (-(q i * t))) / t = ∫ z in (-(q i))..(-(q i * l)), exp (z * t) := by
    intro t ht
    rw [intervalIntegral.integral_comp_mul_right (fun x => exp x) ht.ne', integral_exp, smul_eq_mul]
    field_simp
  rw [key x hx0, key y hy0]
  have ic : ∀ t : ℝ, IntervalIntegrable (fun x => exp (x * t)) volume (-(q i)) (-(q i * l)) := fun t =>
    (by fun_prop : Continuous fun x : ℝ => exp (x * t)).intervalIntegrable _ _
  refine intervalIntegral.integral_mono_on (by nlinarith [hq i]) (ic _) (ic _) fun z hz => ?_
  rw [Real.exp_le_exp]
  have : z ≤ 0 := hz.2.trans (by nlinarith [hq i, mul_nonneg (hq i) hl.le])
  nlinarith

/-- A sum of concave functions is concave. -/
lemma concaveOn_hasSum {ι : Type*} {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S) (hf : ∀ i, ConcaveOn ℝ S (f i))
    (hg : ∀ t ∈ S, HasSum (fun i => f i t) (g t)) : ConcaveOn ℝ S g := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine hasSum_le (fun i => ?_) (((hg x hx).mul_left a).add ((hg y hy).mul_left b)) (hg _ (hS hx hy ha hb hab))
  exact (hf i).2 hx hy ha hb hab

lemma antitoneOn_hasSum {ι : Type*} {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {S : Set ℝ} (hf : ∀ i, AntitoneOn (f i) S)
    (hg : ∀ t ∈ S, HasSum (fun i => f i t) (g t)) : AntitoneOn g S :=
  fun x hx y hy hxy => hasSum_le (fun i => hf i hx hy hxy) (hg y hy) (hg x hx)

lemma monotoneOn_hasSum {ι : Type*} {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {S : Set ℝ} (hf : ∀ i, MonotoneOn (f i) S)
    (hg : ∀ t ∈ S, HasSum (fun i => f i t) (g t)) : MonotoneOn g S :=
  fun x hx y hy hxy => hasSum_le (fun i => hf i hx hy hxy) (hg x hx) (hg y hy)

end

section
open Set Filter Topology Real

/-- The difference of the two triangular theta series. -/
noncomputable def D (t : ℝ) : ℝ := P 0 t - P (1/3) t
/-- The factor from the stacking of the layers. -/
noncomputable def K (t : ℝ) : ℝ := T (8/3*t) - T (6*t)
/-- `(θ_hcp - θ_fcc) / t`. -/
noncomputable def rho (t : ℝ) : ℝ := D t * K t / t

lemma cf_nonneg (p : ℤ × ℤ) : 0 ≤ cf p := by unfold cf; split_ifs <;> norm_num
lemma cf_le (p : ℤ × ℤ) : cf p ≤ 3 := by unfold cf; split_ifs <;> norm_num

/-- The exponents that occur are `4` and numbers `≥ 16`. -/
lemma cf_gap (p : ℤ × ℤ) (h : cf p ≠ 0) : 3 * (p.1:ℝ) ^ 2 + (p.2:ℝ) ^ 2 = 4 ∨ 16 ≤ 3 * (p.1:ℝ) ^ 2 + (p.2:ℝ) ^ 2 := by
  obtain ⟨m, n⟩ := p
  have hc : (m - n) % 2 = 0 ∧ n % 3 ≠ 0 := by
    by_contra h'; exact h (if_neg h')
  have key : 3 * m ^ 2 + n ^ 2 = 4 ∨ 16 ≤ 3 * m ^ 2 + n ^ 2 := by
    by_cases hb : 16 ≤ 3 * m ^ 2 + n ^ 2
    · exact Or.inr hb
    left
    have h1 : -3 < m := by nlinarith
    have h2 : m < 3 := by nlinarith
    have h3 : -4 < n := by nlinarith
    have h4 : n < 4 := by nlinarith
    interval_cases m <;> interval_cases n <;> simp_all
  simp only
  rcases key with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

lemma D_pos {t : ℝ} (ht : 0 < t) : 0 < D t := by
  have h := P_diff ht
  have h1 : 0 < (P 0 t - P (1/3) t) * (√3 * t / π) := by
    rw [← h.tsum_eq]
    refine h.summable.tsum_pos (fun p => mul_nonneg (cf_nonneg p) (exp_pos _).le) (0, 2) ?_
    refine mul_pos ?_ (exp_pos _)
    simp [cf]
  exact (mul_pos_iff_of_pos_right (by positivity)).1 h1

lemma K_pos {t : ℝ} (ht : 0 < t) : 0 < K t := sub_pos.2 (T_anti (by positivity) (by linarith))

lemma rho_pos {t : ℝ} (ht : 0 < t) : 0 < rho t := div_pos (mul_pos (D_pos ht) (K_pos ht)) ht

/-- `c e^{-A y} - e^{-(A + B) y}` decreases once `c A ≥ (A + B) e^{-B y₀}`. -/
lemma pair_anti {A B c y₀ : ℝ} (hB : 0 ≤ B) (hAB : 0 ≤ A + B) (hc : (A + B) * exp (-(B * y₀)) ≤ c * A) :
    AntitoneOn (fun y => c * exp (-(A * y)) - exp (-((A + B) * y))) (Ici y₀) := by
  have hd : ∀ y, HasDerivAt (fun y => c * exp (-(A * y)) - exp (-((A + B) * y)))
      (c * (exp (-(A * y)) * -(A * 1)) - exp (-((A + B) * y)) * -((A + B) * 1)) y := fun y =>
    ((((hasDerivAt_id y).const_mul A).neg.exp).const_mul c).sub (((hasDerivAt_id y).const_mul (A + B)).neg.exp)
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
  rw [interior_Ici] at hy
  have hy' : y₀ < y := hy
  rw [(hd y).deriv]
  have h1 : exp (-((A + B) * y)) = exp (-(A * y)) * exp (-(B * y)) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : exp (-(B * y)) ≤ exp (-(B * y₀)) := by rw [Real.exp_le_exp]; nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hAB
  have h4 := exp_pos (-(A * y))
  rw [h1]
  nlinarith

/-- `e^{-μ t} - d e^{-ν t}` is concave once `μ² e^{-(μ - ν) t₀} ≤ d ν²`. -/
lemma pair_conc {μ ν d t₀ : ℝ} (h : ν ≤ μ) (hd : μ ^ 2 * exp (-((μ - ν) * t₀)) ≤ d * ν ^ 2) :
    ConcaveOn ℝ (Ici t₀) (fun t => exp (-(μ * t)) - d * exp (-(ν * t))) := by
  have h1 : ∀ m t : ℝ, HasDerivAt (fun t => exp (-(m * t))) (-m * exp (-(m * t))) t := fun m t => by
    have := ((hasDerivAt_id t).const_mul m).neg.exp
    convert! this using 1; simp only [id, Pi.neg_apply]; ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun t => -μ * exp (-(μ * t)) - d * (-ν * exp (-(ν * t))))
    (f'' := fun t => -μ * (-μ * exp (-(μ * t))) - d * (-ν * (-ν * exp (-(ν * t))))) (convex_Ici _) (by fun_prop)
    (fun t _ => ((h1 μ t).sub ((h1 ν t).const_mul d)).hasDerivWithinAt)
    (fun t _ => (((h1 μ t).const_mul (-μ)).sub (((h1 ν t).const_mul (-ν)).const_mul d)).hasDerivWithinAt) fun t ht => ?_
  rw [interior_Ici] at ht
  have ht' : t₀ < t := ht
  have e1 : exp (-(μ * t)) = exp (-(ν * t)) * exp (-((μ - ν) * t)) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : exp (-((μ - ν) * t)) ≤ exp (-((μ - ν) * t₀)) := by rw [Real.exp_le_exp]; nlinarith
  have e3 := mul_le_mul_of_nonneg_left e2 (sq_nonneg μ)
  have e4 := exp_pos (-(ν * t))
  rw [e1]
  nlinarith

/-- `c e^{-β/t} + κ log t` is concave on `(0, T₀]` once `c x² e^{-x} ≤ κ` for `x ≥ β / T₀`. -/
lemma inv_conc {β c κ T₀ : ℝ} (hβ : 0 ≤ β) (hc : 0 ≤ c) (hT : 0 < T₀) (h : ∀ x, β / T₀ ≤ x → c * (x ^ 2 * exp (-x)) ≤ κ) :
    ConcaveOn ℝ (Ioc 0 T₀) (fun t => c * exp (-(β / t)) + κ * log t) := by
  have hint : interior (Ioc 0 T₀) = Ioo 0 T₀ := interior_Ioc
  have h1 : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => exp (-(β / t))) (exp (-(β / t)) * (β / t ^ 2)) t := fun t ht => by
    have := (((hasDerivAt_inv ht.ne').const_mul β).neg.exp)
    simp only [← div_eq_mul_inv] at this
    convert! this using 1; simp only [Pi.neg_apply]; field_simp
  have h2 : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => exp (-(β / t)) * (β / t ^ 2))
      (exp (-(β / t)) * (β / t ^ 2) * (β / t ^ 2) + exp (-(β / t)) * (-(2 * β) / t ^ 3)) t := fun t ht => by
    refine (h1 t ht).mul ?_
    have := ((hasDerivAt_pow 2 t).inv (by positivity)).const_mul β
    convert! this using 1; push_cast; field_simp
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun t => c * (exp (-(β / t)) * (β / t ^ 2)) + κ * t⁻¹)
    (f'' := fun t => c * (exp (-(β / t)) * (β / t ^ 2) * (β / t ^ 2) + exp (-(β / t)) * (-(2 * β) / t ^ 3)) + κ * (-(t ^ 2)⁻¹))
    (convex_Ioc _ _) ?_ ?_ ?_ ?_
  · intro t ht
    exact (((h1 t ht.1).const_mul c).add ((Real.hasDerivAt_log ht.1.ne').const_mul κ)).continuousAt.continuousWithinAt
  · rw [hint]; intro t ht
    exact (((h1 t ht.1).const_mul c).add ((Real.hasDerivAt_log ht.1.ne').const_mul κ)).hasDerivWithinAt
  · rw [hint]; intro t ht
    exact (((h2 t ht.1).const_mul c).add ((hasDerivAt_inv ht.1.ne').const_mul κ)).hasDerivWithinAt
  · rw [hint]; intro t ht
    have ht0 := ht.1
    have hx := h (β / t) (div_le_div_of_nonneg_left hβ ht0 ht.2.le)
    have e : c * (exp (-(β / t)) * (β / t ^ 2) * (β / t ^ 2) + exp (-(β / t)) * (-(2 * β) / t ^ 3)) + κ * (-(t ^ 2)⁻¹) =
        (c * ((β / t) ^ 2 * exp (-(β / t))) - κ) / t ^ 2 - 2 * c * exp (-(β / t)) * β / t ^ 3 := by
      field_simp; ring
    rw [e]
    have : 0 ≤ 2 * c * exp (-(β / t)) * β / t ^ 3 := by positivity
    have : (c * ((β / t) ^ 2 * exp (-(β / t))) - κ) / t ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith

/-- An upper bound for `T` from Poisson summation, sharp for small `x`. -/
lemma T_le' {x r s : ℝ} (hx : 0 < x) (hr : exp (-(π ^ 2 / x)) ≤ r) (hr1 : r < 1) (hs0 : 0 ≤ s) (hs : π ≤ s ^ 2 * x) :
    T x ≤ s * (1 + 2 * (r / (1 - r))) := by
  rw [T_poisson hx]
  have h1 := T_le (by positivity : 0 < π ^ 2 / x) hr hr1
  have h2 : √(π / x) ≤ s := Real.sqrt_le_iff.2 ⟨hs0, (div_le_iff₀ hx).2 hs⟩
  exact mul_le_mul h2 h1 (T_pos (by positivity)).le hs0

/-- `e^{-n} ≤ (1000/2718)^n`. -/
lemma exp_neg_nat_le (n : ℕ) : exp (-(n:ℝ)) ≤ (1000/2718) ^ n := by
  have h : exp (-(1:ℝ)) ≤ 1000/2718 := by
    rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have := Real.exp_one_gt_d9
    norm_num at this ⊢; linarith
  have : exp (-(n:ℝ)) = exp (-(1:ℝ)) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [this]
  exact pow_le_pow_left₀ (exp_pos _).le h n

lemma exp_neg_le {x : ℝ} (n : ℕ) (h : (n:ℝ) ≤ x) : exp (-x) ≤ (1000/2718) ^ n :=
  (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_nat_le n)

end

section
open Set Filter Topology Real

lemma pi_sq_gt : (9.8596:ℝ) < π ^ 2 := by have := Real.pi_gt_d2; norm_num at this ⊢; nlinarith
lemma pi_sq_lt : π ^ 2 < (9.9225:ℝ) := by have := Real.pi_lt_d2; have := Real.pi_pos; norm_num at *; nlinarith

/-- `y e^{-c y}` decreases for `y ≥ 1 / c`. -/
lemma mul_exp_anti {c : ℝ} (hc : 0 < c) {y z : ℝ} (hy : 1 ≤ c * y) (hyz : y ≤ z) : z * exp (-(c * z)) ≤ y * exp (-(c * y)) := by
  have hy0 : 0 < y := by by_contra h; nlinarith
  have h1 : exp (-(c * y)) = exp (-(c * z)) * exp (c * (z - y)) := by rw [← Real.exp_add]; congr 1; ring
  have h2 := Real.add_one_le_exp (c * (z - y))
  rw [h1]
  have h3 : z ≤ y * exp (c * (z - y)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hy0.le)
    nlinarith [mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hyz)]
  have := mul_le_mul_of_nonneg_right h3 (exp_pos (-(c * z))).le
  linarith

/-- The factor `K` after Poisson summation, times `e^{-10/t}`. -/
noncomputable def W (t : ℝ) : ℝ := exp (-(10 / t)) * (3 / 2 * T (3 * π ^ 2 / (8 * t)) - T (π ^ 2 / (6 * t)))

lemma K_eq {t : ℝ} (ht : 0 < t) : K t = √(π / (6 * t)) * (exp (10 / t) * W t) := by
  have h1 : T (8/3*t) = 3 / 2 * √(π / (6 * t)) * T (3 * π ^ 2 / (8 * t)) := by
    rw [T_poisson (by positivity)]
    congr 1
    · rw [show π / (8/3*t) = (3/2) ^ 2 * (π / (6 * t)) by field_simp; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    · congr 1; field_simp
  rw [K, h1, T_poisson (by positivity : 0 < 6 * t), W]
  have : exp (10 / t) * exp (-(10 / t)) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-(√(π / (6 * t)) * (3 / 2 * T (3 * π ^ 2 / (8 * t)) - T (π ^ 2 / (6 * t))))) * this

lemma T2_le : T 2 ≤ 3 / 2 := by
  have := T_le (x := 2) (by norm_num) (exp_neg_le 2 (by norm_num)) (by norm_num)
  norm_num at this ⊢; linarith

lemma W_mono : MonotoneOn W (Ioc 0 (3/4)) := by
  have h2 := pi_sq_gt
  -- the summands
  set v : ℤ → ℝ → ℝ := fun k t => 3 / 2 * (exp (-((10 + 3 * π ^ 2 / 8 * (k:ℝ) ^ 2) / t)) - (if k = 0 then exp (-(10 / t)) else 0))
    + (exp (-(2 * (k:ℝ) ^ 2)) * exp (-(10 / t)) - exp (-((10 + π ^ 2 / 6 * (k:ℝ) ^ 2) / t))) with hv
  have hE : ∀ c : ℝ, 0 ≤ c → MonotoneOn (fun t => exp (-(c / t))) (Ioc 0 (3/4)) := by
    intro c hc x hx y hy hxy
    exact Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left hc hx.1 hxy))
  have hmono : ∀ k, MonotoneOn (v k) (Ioc 0 (3/4)) := by
    intro k
    by_cases hk : k = 0
    · have : v k = fun _ => 0 := by ext t; simp [hv, hk]
      rw [this]; exact monotoneOn_const
    · have hk1 : (1:ℝ) ≤ (k:ℝ) ^ 2 := by
        have : 1 ≤ k ^ 2 := Int.add_one_le_iff.2 (by positivity : 0 < k ^ 2)
        exact_mod_cast this
      have hve : v k = fun t => 3 / 2 * exp (-((10 + 3 * π ^ 2 / 8 * (k:ℝ) ^ 2) / t)) +
          (exp (-(2 * (k:ℝ) ^ 2)) * exp (-(10 * t⁻¹)) - exp (-((10 + π ^ 2 / 6 * (k:ℝ) ^ 2) * t⁻¹))) := by
        ext t; simp only [hv, if_neg hk, sub_zero, div_eq_mul_inv]
      rw [hve]
      refine MonotoneOn.add (fun x hx y hy hxy =>
        mul_le_mul_of_nonneg_left (hE (10 + 3 * π ^ 2 / 8 * (k:ℝ) ^ 2) (by positivity) hx hy hxy) (by norm_num)) ?_
      have hp := pair_anti (A := 10) (B := π ^ 2 / 6 * (k:ℝ) ^ 2) (c := exp (-(2 * (k:ℝ) ^ 2))) (y₀ := 4/3) (by positivity) (by positivity) ?_
      · intro x hx y hy hxy
        refine hp (mem_Ici.2 ?_) (mem_Ici.2 ?_) (inv_anti₀ hx.1 hxy)
        · rw [show (4/3:ℝ) = (3/4)⁻¹ by norm_num]; exact inv_anti₀ hy.1 hy.2
        · rw [show (4/3:ℝ) = (3/4)⁻¹ by norm_num]; exact inv_anti₀ hx.1 hx.2
      · set b := π ^ 2 / 6 * (k:ℝ) ^ 2 with hb
        have h3 := Real.add_one_le_exp (b / 10)
        have h4 : exp (b / 10) * exp (-(b * (4/3))) ≤ exp (-(2 * (k:ℝ) ^ 2)) := by
          rw [← Real.exp_add, Real.exp_le_exp, hb]; nlinarith
        have h5 := exp_pos (-(b * (4/3)))
        nlinarith
  have hmono0 : MonotoneOn (fun t => (3 / 2 - T 2) * exp (-(10 / t))) (Ioc 0 (3/4)) :=
    fun x hx y hy hxy => mul_le_mul_of_nonneg_left (hE 10 (by norm_num) hx hy hxy) (by linarith [T2_le])
  have hW : ∀ t ∈ Ioc (0:ℝ) (3/4), HasSum (fun k => v k t) (W t - (3 / 2 - T 2) * exp (-(10 / t))) := by
    intro t ht
    have ht0 := ht.1
    have s1 := (T_summable (by positivity : 0 < 3 * π ^ 2 / (8 * t))).hasSum.mul_left (exp (-(10 / t)))
    have s2 := (T_summable (by positivity : 0 < π ^ 2 / (6 * t))).hasSum.mul_left (exp (-(10 / t)))
    have s3 := (T_summable (by norm_num : (0:ℝ) < 2)).hasSum.mul_right (exp (-(10 / t)))
    have s4 := hasSum_ite_eq (0:ℤ) (exp (-(10 / t)))
    have := ((s1.sub s4).mul_left (3/2)).add (s3.sub s2)
    have e : 3 / 2 * (exp (-(10 / t)) * ∑' k : ℤ, exp (-(3 * π ^ 2 / (8 * t) * (k:ℝ) ^ 2)) - exp (-(10 / t))) +
        ((∑' k : ℤ, exp (-(2 * (k:ℝ) ^ 2))) * exp (-(10 / t)) - exp (-(10 / t)) * ∑' k : ℤ, exp (-(π ^ 2 / (6 * t) * (k:ℝ) ^ 2)))
        = W t - (3 / 2 - T 2) * exp (-(10 / t)) := by
      simp only [W, T]; ring
    rw [e] at this
    refine this.congr_fun fun k => ?_
    have a1 : exp (-(10 / t)) * exp (-(3 * π ^ 2 / (8 * t) * (k:ℝ) ^ 2)) = exp (-((10 + 3 * π ^ 2 / 8 * (k:ℝ) ^ 2) / t)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have a2 : exp (-(10 / t)) * exp (-(π ^ 2 / (6 * t) * (k:ℝ) ^ 2)) = exp (-((10 + π ^ 2 / 6 * (k:ℝ) ^ 2) / t)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    simp only [hv, a1, a2]
  have := (monotoneOn_hasSum hmono hW).add hmono0
  refine this.congr fun t _ => ?_
  simp

lemma W_pos {t : ℝ} (ht : 0 < t) : 0 < W t := by
  have h := K_pos ht
  rw [K_eq ht] at h
  have h1 : 0 < √(π / (6 * t)) := by positivity
  exact (mul_pos_iff_of_pos_left (exp_pos (10/t))).1 ((mul_pos_iff_of_pos_left h1).1 h)

/-- The sum over the dual lattice, with its largest exponential taken out. -/
noncomputable def S (t : ℝ) : ℝ := ∑' p : ℤ × ℤ, cf p * exp (-((3 * (p.1:ℝ) ^ 2 + (p.2:ℝ) ^ 2 - 4) * (π ^ 2 / (3 * t))))

lemma S_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℤ × ℤ => cf p * exp (-((3 * (p.1:ℝ) ^ 2 + (p.2:ℝ) ^ 2 - 4) * (π ^ 2 / (3 * t))))) (S t) := by
  refine Summable.hasSum ?_
  refine ((P_diff ht).summable.mul_right (exp (4 * (π ^ 2 / (3 * t))))).congr fun p => ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma D_eq {t : ℝ} (ht : 0 < t) : D t = π / (√3 * t) * (exp (-(4 * π ^ 2 / 3 / t)) * S t) := by
  have h := (P_diff ht).unique (((S_hasSum ht).mul_left (exp (-(4 * π ^ 2 / 3 / t)))).congr_fun fun p => ?_)
  · rw [D, ← h]; field_simp
  · rw [mul_left_comm, ← Real.exp_add]; congr 2; field_simp; ring

lemma S_mono : MonotoneOn S (Ioi 0) := by
  refine monotoneOn_hasSum (fun p => ?_) fun t ht => S_hasSum ht
  intro x hx y hy hxy
  have hx0 : (0:ℝ) < x := hx
  by_cases h : cf p = 0
  · simp [h]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (cf_nonneg p)
  have h4 : 0 ≤ 3 * (p.1:ℝ) ^ 2 + (p.2:ℝ) ^ 2 - 4 := by rcases cf_gap p h with h | h <;> linarith
  refine mul_le_mul_of_nonneg_left ?_ h4
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

lemma S_pos {t : ℝ} (ht : 0 < t) : 0 < S t := by
  have h := D_pos ht
  rw [D_eq ht] at h
  exact (mul_pos_iff_of_pos_left (exp_pos _)).1 ((mul_pos_iff_of_pos_left (by positivity)).1 h)

lemma rho_mono : MonotoneOn rho (Ioc 0 (3/4)) := by
  have hpi := pi_sq_gt
  have e : ∀ t ∈ Ioc (0:ℝ) (3/4), (π / √3 * √(π / 6)) * ((t⁻¹ * exp (-(1 * t⁻¹))) ^ 2 * √(t⁻¹ * exp (-(1 * t⁻¹))) *
      exp (-((4 * π ^ 2 / 3 - 25/2) * t⁻¹))) * (S t * W t) = rho t := by
    intro t ht
    have ht0 := ht.1
    have h1 : √(π / (6 * t)) = √(π / 6) * √(t⁻¹) := by rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    have h2 : √(t⁻¹ * exp (-(1 * t⁻¹))) = √(t⁻¹) * exp (-(1/2 * t⁻¹)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_iff_mul_self_eq (exp_pos _).le (exp_pos _).le |>.2]
      rw [← Real.exp_add]; congr 1; ring
    have h3 : exp (-(1 * t⁻¹)) ^ 2 * exp (-(1/2 * t⁻¹)) * exp (-((4 * π ^ 2 / 3 - 25/2) * t⁻¹)) =
        exp (-(4 * π ^ 2 / 3 / t)) * exp (10 / t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; field_simp; ring
    rw [rho, D_eq ht0, K_eq ht0, h1, h2]
    calc _ = (π / √3 * √(π / 6)) * (t⁻¹ ^ 2 * √(t⁻¹)) *
          (exp (-(1 * t⁻¹)) ^ 2 * exp (-(1/2 * t⁻¹)) * exp (-((4 * π ^ 2 / 3 - 25/2) * t⁻¹))) * (S t * W t) := by ring
      _ = _ := by rw [h3]; field_simp
  have m1 : MonotoneOn (fun t : ℝ => t⁻¹ * exp (-(1 * t⁻¹))) (Ioc 0 (3/4)) := by
    intro x hx y hy hxy
    refine mul_exp_anti one_pos ?_ (inv_anti₀ hx.1 hxy)
    rw [one_mul]; exact (one_le_inv₀ hy.1).2 (by linarith [hy.2])
  have m2 : MonotoneOn (fun t : ℝ => exp (-((4 * π ^ 2 / 3 - 25/2) * t⁻¹))) (Ioc 0 (3/4)) := by
    intro x hx y hy hxy
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (inv_anti₀ hx.1 hxy) (by linarith)))
  refine MonotoneOn.congr ?_ e
  intro x hx y hy hxy
  have a0 : 0 ≤ x⁻¹ * exp (-(1 * x⁻¹)) := mul_nonneg (inv_nonneg.2 hx.1.le) (exp_pos _).le
  have a1 := m1 hx hy hxy
  have a2 := m2 hx hy hxy
  have a3 := S_mono (mem_Ioi.2 hx.1) (mem_Ioi.2 hy.1) hxy
  have a4 := W_mono hx hy hxy
  have a5 := (S_pos hx.1).le
  have a6 := (W_pos hx.1).le
  have a7 := (S_pos hy.1).le
  beta_reduce at a1 a2 ⊢
  gcongr

end

section
open Set Filter Topology Real

lemma log_conc {V : ℝ → ℝ} {S : Set ℝ} (hV : ConcaveOn ℝ S V) (hp : ∀ t ∈ S, 0 < V t) : ConcaveOn ℝ S fun t => log (V t) := by
  refine ⟨hV.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 (hp x hx)) (mem_Ioi.2 (hp y hy)) ha hb hab
  have h2 := hV.2 hx hy ha hb hab
  refine h1.trans (Real.log_le_log ?_ h2)
  exact convex_Ioi (0:ℝ) (mem_Ioi.2 (hp x hx)) (mem_Ioi.2 (hp y hy)) ha hb hab

/-- `K` without its leading exponential. -/
noncomputable def V (t : ℝ) : ℝ := K t * exp (8/3 * t)

lemma T_half_le : T (1/2) ≤ 2.6 := by
  have h2 := pi_sq_gt
  have := T_le' (x := 1/2) (r := (1000/2718) ^ 19) (s := 2.507) (by norm_num) (exp_neg_le 19 (by norm_num; linarith)) (by norm_num) (by norm_num)
    (by have := Real.pi_lt_d4; norm_num at this ⊢; linarith)
  refine this.trans ?_
  norm_num

lemma exp_half_bounds : (1.6:ℝ) < exp (1/2) ∧ exp (1/2) < 1.65 := by
  have h : exp (1/2) * exp (1/2) = exp 1 := by rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 := exp_pos (1/2)
  norm_num at h1 h2
  constructor
  · by_contra hc; push Not at hc; nlinarith
  · by_contra hc; push Not at hc; nlinarith

lemma V_conc : ConcaveOn ℝ (Ici (3/4)) V := by
  set d : ℤ → ℝ := fun k => exp (1/2) * exp (-(1/2 * (k:ℝ) ^ 2)) -
    ((if k = 0 then 1.6 else 0) + ((if k = 1 then 2 else 0) + (if k = -1 then 2 else 0))) with hd
  set g : ℤ → ℝ → ℝ := fun k t => exp (-((8/3 * (k:ℝ) ^ 2 - 8/3) * t)) - exp (-((6 * (k:ℝ) ^ 2 - 8/3) * t)) - d k * exp (-(10/3 * t)) with hg
  set sd : ℝ := exp (1/2) * T (1/2) - (1.6 + (2 + 2)) with hsd
  have hds : HasSum d sd := by
    refine ((T_summable (by norm_num : (0:ℝ) < 1/2)).hasSum.mul_left _).sub ?_
    exact (hasSum_ite_eq 0 _).add ((hasSum_ite_eq 1 _).add (hasSum_ite_eq (-1) _))
  have hsd0 : sd ≤ 0 := by
    have h1 := exp_half_bounds
    have h2 := T_half_le
    have h3 := T_pos (by norm_num : (0:ℝ) < 1/2)
    rw [hsd]; norm_num at h1 h2 ⊢; nlinarith
  have hexpc : ∀ m : ℝ, ConvexOn ℝ (Ici (3/4)) fun t : ℝ => exp (-(m * t)) := by
    intro m
    have : ConvexOn ℝ univ (exp ∘ (LinearMap.mulLeft ℝ (-m))) := convexOn_exp.comp_linearMap _
    refine (this.subset (subset_univ _) (convex_Ici _)).congr fun t _ => ?_
    simp
  have hgc : ∀ k, ConcaveOn ℝ (Ici (3/4)) (g k) := by
    intro k
    by_cases h0 : k = 0
    · have : g k = fun t => -((exp (1/2) - 1.6) * exp (-(10/3 * t))) := by
        ext t; simp [hg, hd, h0]
      rw [this]
      exact ((hexpc (10/3)).smul (by have := exp_half_bounds; norm_num at this ⊢; linarith : 0 ≤ exp (1/2) - 1.6)).neg
    by_cases h1 : k ^ 2 = 1
    · have hk : k = 1 ∨ k = -1 := by
        have h : (k - 1) * (k + 1) = 0 := by linear_combination h1
        rcases mul_eq_zero.1 h with h | h
        · left; omega
        · right; omega
      have hd1 : d k = -1 := by
        have e : exp (1/2) * exp (-(1/2)) = 1 := by rw [← Real.exp_add]; norm_num
        rcases hk with h | h <;> rw [hd] <;> simp only [h] <;> norm_num at e ⊢ <;> linarith
      have hk2 : (k:ℝ) ^ 2 = 1 := by exact_mod_cast h1
      have : g k = fun _ => 1 := by
        ext t; simp only [hg, hd1, hk2]
        rw [show (8/3 * 1 - 8/3 : ℝ) * t = 0 by ring, show (6 * 1 - 8/3 : ℝ) * t = 10/3 * t by ring]; simp
      rw [this]; exact concaveOn_const _ (convex_Ici _)
    · have hk4 : (4:ℝ) ≤ (k:ℝ) ^ 2 := by
        have : 4 ≤ k ^ 2 := by
          rcases lt_or_ge k 0 with h | h
          · have : k ≤ -2 := by by_contra h'; have : k = -1 := by omega
                                simp [this] at h1
            nlinarith
          · have : 2 ≤ k := by by_contra h'; have : k = 1 := by omega
                               simp [this] at h1
            nlinarith
        exact_mod_cast this
      have hd2 : d k = exp (-(1/2 * ((k:ℝ) ^ 2 - 1))) := by
        have n1 : k ≠ 1 := by rintro rfl; simp at h1
        have n2 : k ≠ -1 := by rintro rfl; simp at h1
        simp only [hd, if_neg h0, if_neg n1, if_neg n2]
        rw [← Real.exp_add]; ring_nf
      have hgk : g k = fun t => (exp (-((8/3 * (k:ℝ) ^ 2 - 8/3) * t)) - d k * exp (-(10/3 * t))) + -(exp (-((6 * (k:ℝ) ^ 2 - 8/3) * t))) := by
        ext t; simp only [hg]; ring
      rw [hgk]
      refine (pair_conc (by linarith) ?_).add (hexpc _).neg
      rw [hd2]
      set m := (k:ℝ) ^ 2 - 1 with hm
      have hm3 : 3 ≤ m := by linarith
      have e1 : exp (-((8/3 * (k:ℝ) ^ 2 - 8/3 - 10/3) * (3/4))) = exp (-(1/2 * m)) * (exp (1/2) ^ 5 * exp (-(3/2 * m))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hm]; push_cast; ring
      have e2 : 8/3 * (k:ℝ) ^ 2 - 8/3 = 8/3 * m := by rw [hm]; ring
      rw [e1, e2]
      -- `m² e^{5/2} (8/3)² ≤ (10/3)² e^{3m/2}`
      have h5 : exp (1/2) ^ 5 ≤ 12.4 := by
        have := (exp_half_bounds).2
        refine (pow_le_pow_left₀ (exp_pos _).le this.le 5).trans (by norm_num)
      have h6 : m ^ 2 * exp (-(3/2 * m)) ≤ 0.11 := by
        have a : exp (-(3/2 * m)) = exp (-(9/2)) * exp (-(3/4 * (m - 3))) ^ 2 := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        have b : m * exp (-(3/4 * (m - 3))) ≤ 3 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
          have := Real.add_one_le_exp (3/4 * (m - 3))
          nlinarith
        have c : exp (-(9/2:ℝ)) ≤ 0.0118 := by
          have : exp (-(9/2:ℝ)) = exp (-(5:ℕ)) * exp (1/2) := by rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [this]
          have h7 := exp_neg_nat_le 5
          have h8 := exp_half_bounds.2
          calc _ ≤ (1000/2718:ℝ) ^ 5 * 1.65 := mul_le_mul h7 h8.le (exp_pos _).le (by positivity)
            _ ≤ _ := by norm_num
        have b0 : 0 ≤ m * exp (-(3/4 * (m - 3))) := by positivity
        rw [a]
        calc m ^ 2 * (exp (-(9/2)) * exp (-(3/4 * (m - 3))) ^ 2) = exp (-(9/2)) * (m * exp (-(3/4 * (m - 3)))) ^ 2 := by ring
          _ ≤ 0.0118 * 3 ^ 2 := mul_le_mul c (pow_le_pow_left₀ b0 b 2) (by positivity) (by norm_num)
          _ ≤ _ := by norm_num
      have h9 := exp_pos (-(1/2 * m))
      have h10 : 0 ≤ m ^ 2 * exp (-(3/2 * m)) := by positivity
      have h11 : exp (1/2) ^ 5 * (m ^ 2 * exp (-(3/2 * m))) ≤ 12.4 * 0.11 := mul_le_mul h5 h6 h10 (by norm_num)
      calc (8/3 * m) ^ 2 * (exp (-(1/2 * m)) * (exp (1/2) ^ 5 * exp (-(3/2 * m))))
          = exp (-(1/2 * m)) * (64/9 * (exp (1/2) ^ 5 * (m ^ 2 * exp (-(3/2 * m))))) := by ring
        _ ≤ exp (-(1/2 * m)) * (10/3) ^ 2 := mul_le_mul_of_nonneg_left (by linarith) h9.le
  have hsum : ∀ t ∈ Ici (3/4:ℝ), HasSum (fun k => g k t) (V t - sd * exp (-(10/3 * t))) := by
    intro t ht
    have ht0 : (0:ℝ) < t := by linarith [show (3/4:ℝ) ≤ t from ht]
    have h1 := (T_summable (by positivity : 0 < 8/3*t)).hasSum.mul_right (exp (8/3*t))
    have h2 := (T_summable (by positivity : 0 < 6*t)).hasSum.mul_right (exp (8/3*t))
    have := (h1.sub h2).sub (hds.mul_right (exp (-(10/3 * t))))
    have e : (∑' k : ℤ, exp (-(8/3*t * (k:ℝ) ^ 2))) * exp (8/3*t) - (∑' k : ℤ, exp (-(6*t * (k:ℝ) ^ 2))) * exp (8/3*t) - sd * exp (-(10/3 * t))
        = V t - sd * exp (-(10/3 * t)) := by simp only [V, K, T]; ring
    rw [e] at this
    refine this.congr_fun fun k => ?_
    simp only [hg]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 3 <;> ring
  have h1 := concaveOn_hasSum (convex_Ici _) hgc hsum
  have h2 : ConcaveOn ℝ (Ici (3/4)) fun t => -((-sd) * exp (-(10/3 * t))) := ((hexpc (10/3)).smul (neg_nonneg.2 hsd0)).neg
  refine (h1.add h2).congr fun t _ => ?_
  simp

lemma V_pos {t : ℝ} (ht : 0 < t) : 0 < V t := mul_pos (K_pos ht) (exp_pos _)

/-- `x² e^{-x} ≤ (3/5) e^{-(6x/13 ... )}` in the form needed for the tail of the dual sum. -/
lemma tail_term {N x : ℝ} (hN : 16 ≤ N) (hx : 13/24 * (N - 4) ≤ x) : 1/6 * (x ^ 2 * exp (-x)) ≤ 1/10 * exp (-(N / 10)) := by
  have hx6 : 13/2 ≤ x := by linarith
  -- `e^{-N/10} ≥ e^{-(12/65) x - 2/5}`
  have h1 : exp (-(12/65 * x + 2/5)) ≤ exp (-(N/10)) := Real.exp_le_exp.2 (by linarith)
  have h2 : exp (-x) = exp (-(12/65 * x + 2/5)) * (exp (-(53/130 * x - 1/5)) ^ 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h3 : x * exp (-(53/130 * x - 1/5)) ≤ 7/10 := by
    have a : exp (-(53/130 * x - 1/5)) = exp (-(49/20)) * exp (-(53/130 * (x - 13/2))) := by
      rw [← Real.exp_add]; congr 1; ring
    have b : x * exp (-(53/130 * (x - 13/2))) ≤ 13/2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      have := Real.add_one_le_exp (53/130 * (x - 13/2))
      nlinarith
    have c : exp (-(49/20:ℝ)) ≤ 0.0909 := by
      have e : exp (-(49/20:ℝ)) = exp (-(3:ℕ)) * (exp (1/2) * exp (1/20)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      have h7 := exp_neg_nat_le 3
      have h8 := exp_half_bounds.2
      have h9 : exp (1/20) ≤ 1.0527 := by
        have := Real.add_one_le_exp (-(1/20):ℝ)
        rw [Real.exp_neg] at this
        have h := inv_anti₀ (by norm_num) this
        rw [inv_inv] at h
        exact h.trans (by norm_num)
      rw [e]
      calc _ ≤ (1000/2718:ℝ) ^ 3 * (1.65 * 1.0527) := mul_le_mul h7 (mul_le_mul h8.le h9 (exp_pos _).le (by norm_num)) (by positivity) (by positivity)
        _ ≤ _ := by norm_num
    rw [a]
    calc x * (exp (-(49/20)) * exp (-(53/130 * (x - 13/2)))) = exp (-(49/20)) * (x * exp (-(53/130 * (x - 13/2)))) := by ring
      _ ≤ 0.0909 * (13/2) := mul_le_mul c b (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
  have h4 : 0 ≤ x * exp (-(53/130 * x - 1/5)) := by positivity
  have h5 := pow_le_pow_left₀ h4 h3 2
  have h6 := exp_pos (-(12/65 * x + 2/5))
  calc 1/6 * (x ^ 2 * exp (-x)) = 1/6 * exp (-(12/65 * x + 2/5)) * (x * exp (-(53/130 * x - 1/5))) ^ 2 := by rw [h2]; ring
    _ ≤ 1/6 * exp (-(12/65 * x + 2/5)) * (7/10) ^ 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ ≤ 1/10 * exp (-(12/65 * x + 2/5)) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by norm_num)

lemma S_ge {t : ℝ} (ht : 0 < t) : 18 ≤ S t := by
  have h := (S_hasSum ht).summable.sum_le_tsum ({(0,2), (0,-2), (1,1), (1,-1), (-1,1), (-1,-1)} : Finset (ℤ × ℤ))
    (fun p _ => mul_nonneg (cf_nonneg p) (exp_pos _).le)
  have e : ∑ p ∈ ({(0,2), (0,-2), (1,1), (1,-1), (-1,1), (-1,-1)} : Finset (ℤ × ℤ)),
      cf p * exp (-((3 * (p.1:ℝ) ^ 2 + (p.2:ℝ) ^ 2 - 4) * (π ^ 2 / (3 * t)))) = 18 := by
    simp [cf]; norm_num
  rw [e] at h
  exact h

lemma S_conc : ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 2 ∧ ConcaveOn ℝ (Ioc 0 6) fun t => S t / 18 + κ * log t := by
  have hpi := pi_sq_gt
  set k : ℤ × ℤ → ℝ := fun p => 1/10 * (exp (-(3/10 * (p.1:ℝ) ^ 2)) * exp (-(1/10 * (p.2:ℝ) ^ 2))) with hk
  have s3 := T_summable (by norm_num : (0:ℝ) < 3/10)
  have s1 := T_summable (by norm_num : (0:ℝ) < 1/10)
  have hks : HasSum k (1/10 * (T (3/10) * T (1/10))) :=
    (s3.hasSum.mul s1.hasSum (s3.mul_of_nonneg s1 (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le))).mul_left _
  have h0 : 0 ≤ T (3/10) * T (1/10) := mul_nonneg (T_pos (by norm_num)).le (T_pos (by norm_num)).le
  refine ⟨1/10 * (T (3/10) * T (1/10)), by positivity, ?_, ?_⟩
  · have h2 := Real.pi_lt_d4
    have a := T_le' (x := 3/10) (r := (1000/2718) ^ 32) (s := 3.24) (by norm_num) (exp_neg_le 32 (by norm_num; linarith)) (by norm_num) (by norm_num)
      (by norm_num at h2 ⊢; linarith)
    have b := T_le' (x := 1/10) (r := (1000/2718) ^ 98) (s := 5.61) (by norm_num) (exp_neg_le 98 (by norm_num; linarith)) (by norm_num) (by norm_num)
      (by norm_num at h2 ⊢; linarith)
    have a' : T (3/10) ≤ 3.3 := a.trans (by norm_num)
    have b' : T (1/10) ≤ 5.7 := b.trans (by norm_num)
    have := mul_le_mul a' b' (T_pos (by norm_num)).le (by norm_num)
    norm_num at this ⊢; linarith
  · refine concaveOn_hasSum (f := fun p t => cf p / 18 * exp (-((3 * (p.1:ℝ) ^ 2 + (p.2:ℝ) ^ 2 - 4) * (π ^ 2 / 3) / t)) + k p * log t)
      (convex_Ioc _ _) (fun p => ?_) fun t ht => ?_
    · have hk0 : 0 ≤ k p := by positivity
      have hlog : ConcaveOn ℝ (Ioc 0 6) fun t => k p * log t :=
        (strictConcaveOn_log_Ioi.concaveOn.subset (fun t ht => ht.1) (convex_Ioc _ _)).smul hk0
      by_cases h : cf p = 0
      · simpa [h] using hlog
      rcases cf_gap p h with h4 | h16
      · have : (fun t : ℝ => cf p / 18 * exp (-((3 * (p.1:ℝ) ^ 2 + (p.2:ℝ) ^ 2 - 4) * (π ^ 2 / 3) / t)) + k p * log t) =
            fun t => cf p / 18 + k p * log t := by ext t; rw [h4]; simp
        rw [this]
        exact (concaveOn_const _ (convex_Ioc _ _)).add hlog
      · refine inv_conc (mul_nonneg (by linarith) (by positivity)) (div_nonneg (cf_nonneg p) (by norm_num)) (by norm_num) fun x hx => ?_
        set N := 3 * (p.1:ℝ) ^ 2 + (p.2:ℝ) ^ 2 with hN
        have hx' : 13/24 * (N - 4) ≤ x := by
          refine le_trans ?_ hx
          rw [le_div_iff₀ (by norm_num)]
          nlinarith
        have := tail_term h16 hx'
        have e : k p = 1/10 * exp (-(N/10)) := by
          simp only [hk]; rw [← Real.exp_add]; congr 2; rw [hN]; ring
        rw [e]
        have h3 := cf_le p
        have h5 : 0 ≤ x ^ 2 * exp (-x) := by positivity
        nlinarith
    · have ht0 := ht.1
      have := ((S_hasSum ht0).div_const 18).add (hks.mul_right (log t))
      refine this.congr_fun fun p => ?_
      rw [show (3 * (p.1:ℝ) ^ 2 + (p.2:ℝ) ^ 2 - 4) * (π ^ 2 / 3) / t = (3 * (p.1:ℝ) ^ 2 + (p.2:ℝ) ^ 2 - 4) * (π ^ 2 / (3 * t)) by field_simp]
      ring

lemma rho_logconc : ConcaveOn ℝ (Icc (3/4) 6) fun t => log (rho t) := by
  have hpi := pi_sq_gt
  have sub6 : Icc (3/4:ℝ) 6 ⊆ Ioc 0 6 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨κ, hκ0, hκ2, hS⟩ := S_conc
  have hL : ConcaveOn ℝ (Ioc (0:ℝ) 6) log := strictConcaveOn_log_Ioi.concaveOn.subset (fun t ht => ht.1) (convex_Ioc _ _)
  -- `log (S / 18) + κ log t` is concave
  have c1 : ConcaveOn ℝ (Ioc (0:ℝ) 6) fun t => log (S t / 18) - (-(κ * log t)) := by
    refine log_sub_concave (fun t ht => ?_) ((hL.smul hκ0).neg) ?_
    · have := S_ge ht.1; linarith
    · simpa [sub_neg_eq_add] using hS
  have c2 : ConcaveOn ℝ (Ioc (0:ℝ) 6) fun t => (2 - κ) * log t := hL.smul (by linarith)
  -- `- 4 log t - w / t`
  have c3 : ConcaveOn ℝ (Ioc (0:ℝ) 6) fun t => -(4 * log t) - 4 * π ^ 2 / 3 / t := by
    set w := 4 * π ^ 2 / 3 with hw
    have hint : interior (Ioc (0:ℝ) 6) = Ioo 0 6 := interior_Ioc
    have d1 : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => -(4 * log t) - w / t) (-(4 * t⁻¹) + w * (t ^ 2)⁻¹) t := fun t ht => by
      have := ((Real.hasDerivAt_log ht.ne').const_mul 4).neg.sub ((hasDerivAt_inv ht.ne').const_mul w)
      simp only [← div_eq_mul_inv] at this
      convert! this using 1; field_simp; ring
    have d2 : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => -(4 * t⁻¹) + w * (t ^ 2)⁻¹) (4 / t ^ 2 - 2 * w / t ^ 3) t := fun t ht => by
      have := ((hasDerivAt_inv ht.ne').const_mul 4).neg.add (((hasDerivAt_pow 2 t).inv (by positivity)).const_mul w)
      convert! this using 1; push_cast; field_simp; ring
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun t => -(4 * t⁻¹) + w * (t ^ 2)⁻¹) (f'' := fun t => 4 / t ^ 2 - 2 * w / t ^ 3)
      (convex_Ioc _ _) (fun t ht => (d1 t ht.1).continuousAt.continuousWithinAt) ?_ ?_ ?_
    · rw [hint]; exact fun t ht => (d1 t ht.1).hasDerivWithinAt
    · rw [hint]; exact fun t ht => (d2 t ht.1).hasDerivWithinAt
    · rw [hint]; intro t ht
      have ht0 := ht.1
      have ht6 := ht.2
      have : 4 / t ^ 2 - 2 * w / t ^ 3 = (4 * t - 2 * w) / t ^ 3 := by field_simp
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg (by rw [hw]; linarith) (by positivity)
  have c4 : ConcaveOn ℝ (Icc (3/4:ℝ) 6) fun t => log (V t) :=
    log_conc (V_conc.subset (fun t ht => ht.1) (convex_Icc _ _)) fun t ht => V_pos (by linarith [ht.1])
  have c5 : ConcaveOn ℝ (Icc (3/4:ℝ) 6) fun t => -(8/3) * t + log (18 * π / √3) := by
    refine (((LinearMap.mulLeft ℝ (-(8/3:ℝ))).concaveOn (convex_Icc (3/4:ℝ) 6)).add (concaveOn_const (log (18 * π / √3)) (convex_Icc _ _))).congr fun t _ => ?_
    simp
  have hsum := ((((c1.add c2).add c3).subset sub6 (convex_Icc _ _)).add c4).add c5
  refine hsum.congr fun t ht => ?_
  have ht0 : 0 < t := by linarith [ht.1]
  have hS0 := S_pos ht0
  have hV0 := V_pos ht0
  have e : rho t = (18 * π / √3) * (S t / 18) * exp (-(4 * π ^ 2 / 3 / t)) * V t * exp (-(8/3 * t)) * (t ^ 2)⁻¹ := by
    have h1 : K t = V t * exp (-(8/3 * t)) := by rw [V, mul_assoc, ← Real.exp_add]; simp
    rw [rho, D_eq ht0, h1]; field_simp
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp, Real.log_inv, Real.log_pow]
  simp only [Pi.add_apply]; push_cast; ring

end

section
open Set Filter Topology Real

/-- For `t ≥ 6` the first factor, times `e^{-2t/3}`, decreases. -/
lemma tri_third (p : ℤ × ℤ) : tri (p.1 + 1/3) (p.2 + 1/3) = 1/3 ∧ (p = (0,0) ∨ p = (-1,0) ∨ p = (0,-1)) ∨
    4/3 ≤ tri (p.1 + 1/3) (p.2 + 1/3) := by
  obtain ⟨m, n⟩ := p
  have e : tri ((m:ℝ) + 1/3) ((n:ℝ) + 1/3) = ((m ^ 2 + m * n + n ^ 2 + m + n : ℤ):ℝ) + 1/3 := by unfold tri; push_cast; ring
  simp only [e]
  by_cases h : 1 ≤ m ^ 2 + m * n + n ^ 2 + m + n
  · right
    have : (1:ℝ) ≤ ((m ^ 2 + m * n + n ^ 2 + m + n : ℤ):ℝ) := by exact_mod_cast h
    linarith
  · left
    have h' : m ^ 2 + m * n + n ^ 2 + m + n ≤ 0 := by omega
    have h1 : -2 < m := by nlinarith [sq_nonneg (m + 2 * n + 1), sq_nonneg (3 * m + 1)]
    have h2 : m < 1 := by nlinarith [sq_nonneg (m + 2 * n + 1), sq_nonneg (3 * m + 1)]
    have h3 : -2 < n := by nlinarith [sq_nonneg (n + 2 * m + 1), sq_nonneg (3 * n + 1)]
    have h4 : n < 1 := by nlinarith [sq_nonneg (n + 2 * m + 1), sq_nonneg (3 * n + 1)]
    interval_cases m <;> interval_cases n <;> simp_all

lemma T1_le : T 1 ≤ 1.78 := by
  have h2 := pi_sq_gt
  have := T_le' (x := 1) (r := (1000/2718) ^ 9) (s := 1.773) (by norm_num) (exp_neg_le 9 (by norm_num; linarith)) (by norm_num) (by norm_num)
    (by have := Real.pi_lt_d4; norm_num at this ⊢; linarith)
  exact this.trans (by norm_num)

lemma hole_sum : ∃ s : ℝ, s ≤ 1 ∧
    HasSum (fun p : ℤ × ℤ => (3/2 * tri (p.1 + 1/3) (p.2 + 1/3) + 1) * exp (-(tri (p.1 + 1/3) (p.2 + 1/3) * 6))) s := by
  set Q : ℤ × ℤ → ℝ := fun p => tri (p.1 + 1/3) (p.2 + 1/3) with hQ
  have hP := P_summable (by norm_num : (0:ℝ) < 2) (1/3)
  set b : ℤ × ℤ → ℝ := fun p => 1/20 * exp (-(Q p * 2)) + ((if p = (0,0) then 0.2032 else 0) + ((if p = (-1,0) then 0.2032 else 0) + (if p = (0,-1) then 0.2032 else 0))) with hb
  have hbs : HasSum b (1/20 * P (1/3) 2 + (0.2032 + (0.2032 + 0.2032))) :=
    (hP.hasSum.mul_left _).add ((hasSum_ite_eq _ _).add ((hasSum_ite_eq _ _).add (hasSum_ite_eq _ _)))
  have hite : ∀ p, 0 ≤ ((if p = ((0:ℤ),(0:ℤ)) then (0.2032:ℝ) else 0) + ((if p = (-1,0) then 0.2032 else 0) + (if p = (0,-1) then 0.2032 else 0))) := by
    intro p; positivity
  have hle : ∀ p, (3/2 * Q p + 1) * exp (-(Q p * 6)) ≤ b p := by
    intro p
    rcases tri_third p with ⟨h, h'⟩ | h
    · have h : Q p = 1/3 := h
      have e2 : exp (-((2:ℕ):ℝ)) ≤ (1000/2718) ^ 2 := exp_neg_nat_le 2
      have : 0.2032 ≤ ((if p = ((0:ℤ),(0:ℤ)) then (0.2032:ℝ) else 0) + ((if p = (-1,0) then 0.2032 else 0) + (if p = (0,-1) then 0.2032 else 0))) := by
        rcases h' with h' | h' | h' <;> rw [h'] <;> norm_num
      have h5 := exp_pos (-(Q p * 2))
      simp only [hb]
      rw [h, show -(1/3 * 6 : ℝ) = -((2:ℕ):ℝ) by norm_num]
      rw [h] at h5
      norm_num at e2 this ⊢ h5
      linarith
    · have h : 4/3 ≤ Q p := h
      have e1 : exp (-(Q p * 6)) = exp (-(Q p * 2)) * exp (-(Q p * 4)) := by rw [← Real.exp_add]; congr 1; ring
      have e2 : (3/2 * Q p + 1) * exp (-(Q p * 4)) ≤ 1/20 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
        have a := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ Q p * 2)
        have a' : 6 ≤ exp (Q p * 2) := by nlinarith
        have a2 : exp (Q p * 4) = exp (Q p * 2) * exp (Q p * 2) := by rw [← Real.exp_add]; congr 1; ring
        have a3 : exp (Q p * 2) ≥ 14 / 4 * (Q p * 2) := by
          have := mul_exp_anti (c := 1) one_pos (y := 8/3) (z := Q p * 2) (by norm_num) (by linarith)
          simp only [one_mul] at this
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at this
          have h7 : exp (-(8/3:ℝ)) ≤ 0.0823 := by
            have e : exp (-(8/3:ℝ)) ^ 3 = exp (-((8:ℕ):ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            have := exp_neg_nat_le 8
            rw [← e] at this
            refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) (this.trans (by norm_num))
          have h8 : 0 < exp (Q p * 2) := exp_pos _
          norm_num at h7 this ⊢
          nlinarith
        rw [a2]
        nlinarith
      have h5 := exp_pos (-(Q p * 2))
      calc (3/2 * Q p + 1) * exp (-(Q p * 6)) = exp (-(Q p * 2)) * ((3/2 * Q p + 1) * exp (-(Q p * 4))) := by rw [e1]; ring
        _ ≤ exp (-(Q p * 2)) * (1/20) := mul_le_mul_of_nonneg_left e2 h5.le
        _ ≤ b p := by simp only [hb]; linarith [hite p]
  have hQ0 : ∀ p, 0 ≤ Q p := fun p => le_trans (by positivity) (tri_ge _ _)
  have hs : Summable fun p => (3/2 * Q p + 1) * exp (-(Q p * 6)) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (by linarith [hQ0 p]) (exp_pos _).le) hle hbs.summable
  refine ⟨_, ?_, hs.hasSum⟩
  have h1 := hs.tsum_le_tsum hle hbs.summable
  rw [hbs.tsum_eq] at h1
  have h2 : P (1/3) 2 ≤ T 1 * T 1 := by
    have g := gauss2_summable (one_pos) (one_pos) (1/3) (1/3)
    have := hP.tsum_le_tsum (fun p => by
      have := tri_le_gauss2 (by norm_num : (0:ℝ) < 2) ((p.1:ℝ) + 1/3) ((p.2:ℝ) + 1/3)
      norm_num at this ⊢; exact this) g
    refine this.trans ?_
    have e : ∑' p : ℤ × ℤ, exp (-(1 * ((p.1:ℝ) + 1/3) ^ 2)) * exp (-(1 * ((p.2:ℝ) + 1/3) ^ 2)) = G 1 (1/3) * G 1 (1/3) :=
      ((G_summable one_pos _).tsum_mul_tsum (G_summable one_pos _) g).symm
    rw [e]
    exact mul_le_mul (G_le_T one_pos _) (G_le_T one_pos _) (G_pos one_pos _).le (T_pos one_pos).le
  have h3 := T1_le
  have h4 := T_pos one_pos
  norm_num at h1 h3 ⊢
  nlinarith

lemma D_anti : AntitoneOn (fun t => D t * exp (-(2/3 * t))) (Ici 6) := by
  obtain ⟨s, hs1, hs⟩ := hole_sum
  have hE : ∀ c : ℝ, 0 ≤ c → AntitoneOn (fun t => exp (-(c * t))) (Ici (6:ℝ)) := fun c hc x _ y _ hxy =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hxy hc))
  have htri0 : ∀ x y : ℝ, 0 ≤ tri x y := fun x y => le_trans (by positivity) (tri_ge _ _)
  set v : ℤ × ℤ → ℝ → ℝ := fun p t => (exp (-((tri (p.1 + 0) (p.2 + 0) + 2/3) * t)) - (if p = 0 then exp (-(2/3 * t)) else 0)) +
    ((3/2 * tri (p.1 + 1/3) (p.2 + 1/3) + 1) * exp (-(tri (p.1 + 1/3) (p.2 + 1/3) * 6)) * exp (-(2/3 * t)) -
      exp (-((2/3 + tri (p.1 + 1/3) (p.2 + 1/3)) * t))) with hv
  have h1 : ∀ p, AntitoneOn (v p) (Ici 6) := by
    intro p
    refine AntitoneOn.add ?_ ?_
    · by_cases h : p = 0
      · have : (fun t : ℝ => exp (-((tri (p.1 + 0) (p.2 + 0) + 2/3) * t)) - (if p = 0 then exp (-(2/3 * t)) else 0)) = fun _ => 0 := by
          ext t; simp [h, tri]
        rw [this]; exact antitoneOn_const
      · simp only [if_neg h, sub_zero]
        exact hE _ (by linarith [htri0 (p.1 + 0) (p.2 + 0)])
    · set q := tri ((p.1:ℝ) + 1/3) ((p.2:ℝ) + 1/3) with hq
      have hq0 : 0 ≤ q := htri0 _ _
      exact pair_anti hq0 (by linarith) (by apply le_of_eq; ring)
  have h2 : ∀ t ∈ Ici (6:ℝ), HasSum (fun p => v p t) (D t * exp (-(2/3 * t)) - (1 - s) * exp (-(2/3 * t))) := by
    intro t ht
    have ht0 : (0:ℝ) < t := by linarith [show (6:ℝ) ≤ t from ht]
    have a1 := (P_summable ht0 0).hasSum.mul_right (exp (-(2/3 * t)))
    have a2 := (P_summable ht0 (1/3)).hasSum.mul_right (exp (-(2/3 * t)))
    have a3 := hs.mul_right (exp (-(2/3 * t)))
    have a4 := hasSum_ite_eq (0 : ℤ × ℤ) (exp (-(2/3 * t)))
    have := (a1.sub a4).add (a3.sub a2)
    have e : (∑' p : ℤ × ℤ, exp (-(tri (p.1 + 0) (p.2 + 0) * t))) * exp (-(2/3 * t)) - exp (-(2/3 * t)) +
        (s * exp (-(2/3 * t)) - (∑' p : ℤ × ℤ, exp (-(tri (p.1 + 1/3) (p.2 + 1/3) * t))) * exp (-(2/3 * t))) =
        D t * exp (-(2/3 * t)) - (1 - s) * exp (-(2/3 * t)) := by simp only [D, P]; ring
    rw [e] at this
    refine this.congr_fun fun p => ?_
    have b1 : ∀ q : ℝ, exp (-(q * t)) * exp (-(2/3 * t)) = exp (-((2/3 + q) * t)) := fun q => by rw [← Real.exp_add]; congr 1; ring
    simp only [hv, b1]
    rw [add_comm (tri _ _) (2/3)]
  have h3 := antitoneOn_hasSum h1 h2
  have h4 : AntitoneOn (fun t : ℝ => (1 - s) * exp (-(2/3 * t))) (Ici 6) := fun x hx y hy hxy =>
    mul_le_mul_of_nonneg_left (hE (2/3) (by norm_num) hx hy hxy) (by linarith)
  refine (h3.add h4).congr fun t _ => ?_
  simp

lemma K_anti : AntitoneOn (fun t => K t * exp (5/2 * t)) (Ici 6) := by
  have h2 : ∀ t ∈ Ici (6:ℝ), HasSum (fun k : ℤ => 1 * exp (-((8/3 * (k:ℝ) ^ 2 - 5/2) * t)) - exp (-((8/3 * (k:ℝ) ^ 2 - 5/2 + 10/3 * (k:ℝ) ^ 2) * t)))
      (K t * exp (5/2 * t)) := by
    intro t ht
    have ht0 : (0:ℝ) < t := by linarith [show (6:ℝ) ≤ t from ht]
    have a1 := (T_summable (by positivity : 0 < 8/3*t)).hasSum.mul_right (exp (5/2*t))
    have a2 := (T_summable (by positivity : 0 < 6*t)).hasSum.mul_right (exp (5/2*t))
    have := a1.sub a2
    rw [← sub_mul] at this
    refine this.congr_fun fun k => ?_
    rw [← Real.exp_add, ← Real.exp_add, one_mul]
    congr 2 <;> ring
  refine antitoneOn_hasSum (fun k => ?_) h2
  by_cases hk : k = 0
  · have : (fun t : ℝ => 1 * exp (-((8/3 * (k:ℝ) ^ 2 - 5/2) * t)) - exp (-((8/3 * (k:ℝ) ^ 2 - 5/2 + 10/3 * (k:ℝ) ^ 2) * t))) = fun _ => 0 := by
      ext t; simp [hk]
    rw [this]; exact antitoneOn_const
  · have hk1 : (1:ℝ) ≤ (k:ℝ) ^ 2 := by
      have : 1 ≤ k ^ 2 := Int.add_one_le_iff.2 (by positivity : 0 < k ^ 2)
      exact_mod_cast this
    refine pair_anti (by positivity) (by linarith) ?_
    set m := (k:ℝ) ^ 2
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 10/3 * m * 6)
    have h5 : 1 + 20 * m + 200 * m ≤ exp (10/3 * m * 6) := by nlinarith
    have h6 : 0 < 8/3 * m - 5/2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h5 h6.le]

lemma rho_anti : AntitoneOn (fun t => exp (11/6 * t) * rho t) (Ici 6) := by
  have e : ∀ t ∈ Ici (6:ℝ), (D t * exp (-(2/3 * t))) * (K t * exp (5/2 * t)) * t⁻¹ = exp (11/6 * t) * rho t := by
    intro t _
    have : exp (11/6 * t) = exp (-(2/3 * t)) * exp (5/2 * t) := by rw [← Real.exp_add]; congr 1; ring
    rw [this, rho]; ring
  refine AntitoneOn.congr ?_ e
  intro x hx y hy hxy
  have hx0 : (0:ℝ) < x := by linarith [show (6:ℝ) ≤ x from hx]
  have hy0 : (0:ℝ) < y := by linarith
  have a1 := D_anti hx hy hxy
  have a2 := K_anti hx hy hxy
  have a3 : y⁻¹ ≤ x⁻¹ := inv_anti₀ hx0 hxy
  have b1 := (D_pos hx0).le
  have b2 := (K_pos hx0).le
  have b3 := (D_pos hy0).le
  have b4 := (K_pos hy0).le
  beta_reduce at a1 a2 ⊢
  gcongr

/-- An upper bound for `t rho t` at large `t`. -/
lemma rho_le {t : ℝ} (ht : 6 ≤ t) : t * rho t ≤ 3 * exp (-(8/3 * t)) := by
  have ht0 : 0 < t := by linarith
  have h1 : t * rho t = D t * K t := by rw [rho]; field_simp
  have hT3 : T (t/2) ≤ 1.12 := by
    have := T_le (x := t/2) (by linarith) (exp_neg_le 3 (by push_cast; linarith)) (by norm_num)
    exact this.trans (by norm_num)
  have h2 : D t ≤ 1.2544 := by
    have a : 0 ≤ P (1/3) t := tsum_nonneg fun _ => (exp_pos _).le
    have g := gauss2_summable (half_pos ht0) (half_pos ht0) 0 0
    have b : P 0 t ≤ G (t/2) 0 * G (t/2) 0 := by
      rw [show G (t/2) 0 * G (t/2) 0 = _ from (G_summable (half_pos ht0) 0).tsum_mul_tsum (G_summable (half_pos ht0) 0) g]
      exact (P_summable ht0 0).tsum_le_tsum (fun p => tri_le_gauss2 ht0 _ _) g
    rw [← T_eq] at b
    have c := T_pos (half_pos ht0)
    have : D t ≤ T (t/2) * T (t/2) := by rw [D]; linarith
    refine this.trans ((mul_le_mul hT3 hT3 c.le (by norm_num)).trans (by norm_num))
  have h3 : K t ≤ 2.05 * exp (-(8/3 * t)) := by
    have hr : exp (-(8/3 * t)) ≤ (1000/2718) ^ 16 := exp_neg_le 16 (by push_cast; linarith)
    have hr' : exp (-(8/3 * t)) ≤ 0.001 := hr.trans (by norm_num)
    have a := T_le (x := 8/3 * t) (by positivity) le_rfl (by linarith)
    have b : 1 ≤ T (6 * t) := by
      have := (T_summable (by positivity : 0 < 6 * t)).le_tsum 0 fun i _ => (exp_pos _).le
      simpa [T] using this
    have c : exp (-(8/3 * t)) / (1 - exp (-(8/3 * t))) ≤ 1.02 * exp (-(8/3 * t)) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [exp_pos (-(8/3 * t))]
    rw [K]; linarith [exp_pos (-(8/3 * t))]
  have h4 := (K_pos ht0).le
  rw [h1]
  calc D t * K t ≤ 1.2544 * (2.05 * exp (-(8/3 * t))) := mul_le_mul h2 h3 h4 (by norm_num)
    _ ≤ _ := by nlinarith [exp_pos (-(8/3 * t))]

end

section
open Set Filter Topology Real

/-- Lattice sums over points whose squared norm dominates the squared sup norm of distinct integer vectors converge for `s > 3`. -/
lemma summable_of_quad {ι : Type*} {φ : ι → ℤ × ℤ × ℤ} (hφ : Function.Injective φ) {q : ι → ℝ} {c : ℝ} (hc : 0 < c) (hq : ∀ i, 1 ≤ q i)
    (h1 : ∀ i, c * ((φ i).1:ℝ) ^ 2 ≤ q i) (h2 : ∀ i, c * ((φ i).2.1:ℝ) ^ 2 ≤ q i) (h3 : ∀ i, c * ((φ i).2.2:ℝ) ^ 2 ≤ q i) {s : ℝ} (hs : 3 < s) :
    Summable fun i => q i ^ (-s/2) := by
  -- the lattice `ℤ³` in `ℝ³` with the sup norm
  set b := Pi.basisFun ℝ (Fin 3) with hb
  set Λ : Submodule ℤ (Fin 3 → ℝ) := Submodule.span ℤ (range b) with hΛ
  have hrank : Module.finrank ℤ Λ = 3 := by
    rw [ZLattice.rank ℝ Λ]; simp
  have hsum : Summable fun z : Λ => ‖z‖ ^ (-s) := ZLattice.summable_norm_rpow Λ (-s) (by rw [hrank]; push_cast; linarith)
  have hmem : ∀ v : ℤ × ℤ × ℤ, (![(v.1:ℝ), (v.2.1:ℝ), (v.2.2:ℝ)] : Fin 3 → ℝ) ∈ Λ := by
    intro v
    rw [hΛ, b.mem_span_iff_repr_mem ℤ]
    intro i
    fin_cases i
    · exact ⟨v.1, by simp [hb]⟩
    · exact ⟨v.2.1, by simp [hb]⟩
    · exact ⟨v.2.2, by simp [hb]⟩
  set e : ι → Λ := fun i => ⟨_, hmem (φ i)⟩ with he
  have einj : Function.Injective e := by
    intro i j hij
    apply hφ
    have h := congrArg Subtype.val hij
    simp only [he] at h
    have a0 := congrFun h 0
    have a1 := congrFun h 1
    have a2 := congrFun h 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.cast_inj] at a0 a1 a2
    exact Prod.ext a0 (Prod.ext a1 a2)
  have hsum2 := hsum.comp_injective einj
  -- at most one index has `e i = 0`
  have hfin : Summable fun i => if e i = 0 then (1:ℝ) else 0 := by
    refine summable_of_hasFiniteSupport ?_
    refine Set.Subsingleton.finite fun i hi j hj => ?_
    have hi' : e i = 0 := by by_contra h; exact hi (if_neg h)
    have hj' : e j = 0 := by by_contra h; exact hj (if_neg h)
    exact einj (hi'.trans hj'.symm)
  refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (by linarith [hq i]) _) (fun i => ?_)
    ((hsum2.mul_left (c ^ (-s/2))).add hfin)
  simp only [Function.comp]
  have hq0 : 0 < q i := by linarith [hq i]
  by_cases h : e i = 0
  · rw [if_pos h]
    have : q i ^ (-s/2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hq i) (by linarith)
    have : 0 ≤ c ^ (-s/2) * ‖e i‖ ^ (-s) := by positivity
    linarith
  · rw [if_neg h, add_zero]
    have hn : 0 < ‖e i‖ := norm_pos_iff.2 h
    have hle : c * ‖e i‖ ^ 2 ≤ q i := by
      have h4 : ‖e i‖ ≤ √(q i / c) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
        refine Real.le_sqrt_of_sq_le ?_
        rw [Real.norm_eq_abs, sq_abs, le_div_iff₀ hc, mul_comm]
        fin_cases j
        · exact h1 i
        · exact h2 i
        · exact h3 i
      have h5 := pow_le_pow_left₀ hn.le h4 2
      rw [Real.sq_sqrt (by positivity), le_div_iff₀ hc] at h5
      linarith
    have h6 : (c * ‖e i‖ ^ 2) ^ (-s/2) = c ^ (-s/2) * ‖e i‖ ^ (-s) := by
      rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 2; push_cast; ring
    rw [← h6]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)

/-- Index set of the nonzero points. -/
abbrev Nz := {w : ℤ × ℤ × ℤ // w ≠ 0}

/-- The even integer vector `(m + n + k, k - m, -n)` of the point with layer coordinates `(k, m, n)`. -/
def toEven (w : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (w.2.1 + w.2.2 + w.1, w.1 - w.2.1, -w.2.2)

lemma toEven_inj : Function.Injective toEven := by
  rintro ⟨k, m, n⟩ ⟨k', m', n'⟩ h
  simp only [toEven, Prod.mk.injEq] at h ⊢
  omega

lemma qF_eq (w : ℤ × ℤ × ℤ) : qF w = (((toEven w).1:ℝ) ^ 2 + ((toEven w).2.1:ℝ) ^ 2 + ((toEven w).2.2:ℝ) ^ 2) / 2 := by
  simp only [qF, toEven, tri]; push_cast; ring

lemma qF_ge (w : Nz) : 1 ≤ qF w := by
  obtain ⟨⟨k, m, n⟩, h⟩ := w
  have e : qF (k, m, n) = ((m ^ 2 + m * n + n ^ 2 + k * n + k ^ 2 : ℤ):ℝ) := by simp only [qF, tri]; push_cast; ring
  simp only [e]
  have : 0 < m ^ 2 + m * n + n ^ 2 + k * n + k ^ 2 := by
    by_contra hc
    have h1 : 4 * (m ^ 2 + m * n + n ^ 2 + k * n + k ^ 2) = (2 * m + n) ^ 2 + (2 * k + n) ^ 2 + 2 * n ^ 2 := by ring
    have hn : n = 0 := by
      have : n ^ 2 = 0 := by nlinarith [sq_nonneg (2 * m + n), sq_nonneg (2 * k + n), sq_nonneg n]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    subst hn
    have hm : m = 0 := by
      have : m ^ 2 = 0 := by nlinarith [sq_nonneg m, sq_nonneg k]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    subst hm
    have hk : k = 0 := by
      have : k ^ 2 = 0 := by nlinarith [sq_nonneg k]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    subst hk
    exact h rfl
  exact_mod_cast this

lemma q0_ge (w : Nz) : 1 ≤ q0 w := by
  obtain ⟨⟨k, m, n⟩, h⟩ := w
  simp only [q0]
  by_cases hk : k = 0
  · subst hk
    have e : tri (m:ℝ) (n:ℝ) = ((m ^ 2 + m * n + n ^ 2 : ℤ):ℝ) := by simp only [tri]; push_cast; ring
    have : 0 < m ^ 2 + m * n + n ^ 2 := by
      by_contra hc
      have h1 : 4 * (m ^ 2 + m * n + n ^ 2) = (2 * m + n) ^ 2 + 3 * n ^ 2 := by ring
      have hn : n = 0 := by
        have : n ^ 2 = 0 := by nlinarith [sq_nonneg (2 * m + n), sq_nonneg n]
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      subst hn
      have hm : m = 0 := by
        have : m ^ 2 = 0 := by nlinarith [sq_nonneg m]
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      subst hm
      exact h rfl
    have : (1:ℝ) ≤ ((m ^ 2 + m * n + n ^ 2 : ℤ):ℝ) := by exact_mod_cast this
    rw [e]; simp; exact_mod_cast this
  · have h1 : (1:ℝ) ≤ (k:ℝ) ^ 2 := by
      have : 1 ≤ k ^ 2 := Int.add_one_le_iff.2 (by positivity : 0 < k ^ 2)
      exact_mod_cast this
    have : 0 ≤ tri (m:ℝ) (n:ℝ) := le_trans (by positivity) (tri_ge _ _)
    linarith

lemma q1_ge (w : ℤ × ℤ × ℤ) : 1 ≤ q1 w := by
  obtain ⟨k, m, n⟩ := w
  simp only [q1]
  have h1 : (1/4:ℝ) ≤ ((k:ℝ) + 1/2) ^ 2 := by
    have : 0 ≤ k * (k + 1) := by
      rcases le_or_gt 0 k with h | h
      · positivity
      · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
    have : (0:ℝ) ≤ (k:ℝ) * (k + 1) := by exact_mod_cast this
    nlinarith
  have h2 : (1/3:ℝ) ≤ tri ((m:ℝ) + 1/3) ((n:ℝ) + 1/3) := by
    have : 0 ≤ m ^ 2 + m * n + n ^ 2 + m + n := by
      by_contra hc
      have h1 : 12 * (m ^ 2 + m * n + n ^ 2 + m + n) = 3 * (2 * m + n + 1) ^ 2 + (3 * n + 1) ^ 2 - 4 := by ring
      have h3 : (3 * n + 1) ^ 2 < 4 := by nlinarith [sq_nonneg (2 * m + n + 1)]
      have h4 : -2 < 3 * n + 1 := by nlinarith
      have h5 : 3 * n + 1 < 2 := by nlinarith
      have hn : n = 0 := by omega
      subst hn
      nlinarith [sq_nonneg m, sq_nonneg (m + 1), (by
        rcases le_or_gt 0 m with h | h
        · positivity
        · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega) : 0 ≤ m * (m + 1))]
    have : (0:ℝ) ≤ ((m ^ 2 + m * n + n ^ 2 + m + n : ℤ):ℝ) := by exact_mod_cast this
    have e : tri ((m:ℝ) + 1/3) ((n:ℝ) + 1/3) = ((m ^ 2 + m * n + n ^ 2 + m + n : ℤ):ℝ) + 1/3 := by unfold tri; push_cast; ring
    linarith
  linarith

lemma third_sq (m : ℤ) : 4/9 * (m:ℝ) ^ 2 ≤ ((m:ℝ) + 1/3) ^ 2 := by
  have : 0 ≤ m * (m + 1) := by
    rcases le_or_gt 0 m with h | h
    · positivity
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  have h1 : (0:ℝ) ≤ (m:ℝ) * (m + 1) := by exact_mod_cast this
  have : (((m:ℝ) + 1/3) ^ 2 - 4/9 * (m:ℝ) ^ 2) = 5/9 * (m:ℝ) ^ 2 + 2/3 * m + 1/9 := by ring
  rcases le_or_gt 0 m with h | h
  · have : (0:ℝ) ≤ m := by exact_mod_cast h
    nlinarith
  · have : (m:ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    nlinarith

lemma half_sq (k : ℤ) : 1/4 * (k:ℝ) ^ 2 ≤ ((k:ℝ) + 1/2) ^ 2 := by
  rcases le_or_gt 0 k with h | h
  · have : (0:ℝ) ≤ k := by exact_mod_cast h
    nlinarith
  · have : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    nlinarith

lemma qF_summable {s : ℝ} (hs : 3 < s) : Summable fun w : Nz => qF w ^ (-s/2) := by
  refine summable_of_quad (φ := fun w : Nz => toEven w) (toEven_inj.comp Subtype.val_injective) (c := 1/2) (by norm_num) qF_ge ?_ ?_ ?_ hs <;>
  · intro w; rw [qF_eq]
    linarith [sq_nonneg ((toEven w).1:ℝ), sq_nonneg ((toEven w).2.1:ℝ), sq_nonneg ((toEven w).2.2:ℝ)]

/-- `|p|²` for the points of hcp other than the origin. -/
noncomputable def qH : Nz ⊕ (ℤ × ℤ × ℤ) → ℝ := Sum.elim (fun w => q0 w) q1

lemma qH_ge (i : Nz ⊕ (ℤ × ℤ × ℤ)) : 1 ≤ qH i := by
  rcases i with w | w
  · exact q0_ge w
  · exact q1_ge w

lemma q0_summable {s : ℝ} (hs : 3 < s) : Summable fun w : Nz => q0 w ^ (-s/2) := by
  refine summable_of_quad (φ := fun w : Nz => (w : ℤ × ℤ × ℤ)) Subtype.val_injective (c := 1/2) (by norm_num) q0_ge ?_ ?_ ?_ hs <;>
  · rintro ⟨⟨k, m, n⟩, _⟩; simp only [q0]
    have := tri_ge (m:ℝ) (n:ℝ)
    linarith [sq_nonneg (k:ℝ), sq_nonneg (m:ℝ), sq_nonneg (n:ℝ)]

lemma q1_summable {s : ℝ} (hs : 3 < s) : Summable fun w : ℤ × ℤ × ℤ => q1 w ^ (-s/2) := by
  refine summable_of_quad (φ := fun w => w) Function.injective_id (c := 2/9) (by norm_num) q1_ge ?_ ?_ ?_ hs <;>
  · rintro ⟨k, m, n⟩; simp only [q1]
    have := tri_ge ((m:ℝ) + 1/3) ((n:ℝ) + 1/3)
    have := third_sq m
    have := third_sq n
    have := half_sq k
    linarith [sq_nonneg (k:ℝ), sq_nonneg (m:ℝ), sq_nonneg (n:ℝ)]

lemma qH_hasSum {f : ℝ → ℝ} (h0 : Summable fun w : Nz => f (q0 w)) (h1 : Summable fun w => f (q1 w)) :
    HasSum (fun i => f (qH i)) (∑' w : Nz, f (q0 w) + ∑' w, f (q1 w)) := by
  exact HasSum.sum (f := fun i => f (qH i)) h0.hasSum h1.hasSum

/-- At `s = 3` the fcc sum diverges. -/
lemma not_summable_three : ¬ Summable fun w : Nz => qF w ^ (-(3:ℝ)/2) := by
  intro h
  -- the points `(2 i, 2 j, 2 l)` with `0 ≤ i, j < l`
  let φ : (Σ l : ℕ, Fin (l+1) × Fin (l+1)) → Nz := fun x =>
    ⟨((x.2.1:ℕ) + (x.2.2:ℕ) + (x.1 + 1 : ℕ), (x.2.1:ℕ) + (x.1 + 1 : ℕ) - (x.2.2:ℕ), -2 * (x.1 + 1 : ℕ)), by
      intro h0
      have := congrArg (fun w => w.2.2) h0
      simp only [Prod.snd_zero] at this
      push_cast at this; omega⟩
  have hφ : Function.Injective φ := by
    rintro ⟨l, i, j⟩ ⟨l', i', j'⟩ h0
    have h0 := congrArg Subtype.val h0
    simp only [φ, Prod.mk.injEq] at h0
    obtain ⟨a, b, c⟩ := h0
    have hl : l = l' := by push_cast at c; omega
    subst hl
    have hi : i = i' := by ext; push_cast at a b; omega
    have hj : j = j' := by ext; push_cast at a b; omega
    rw [hi, hj]
  have h2 := h.comp_injective hφ
  have h3 := h2.sigma
  have hle : ∀ l : ℕ, 1/15 * (1 / ((l + 1 : ℕ):ℝ)) ≤ ∑' x : Fin (l+1) × Fin (l+1), ((fun w : Nz => qF w ^ (-(3:ℝ)/2)) ∘ φ) ⟨l, x⟩ := by
    intro l
    rw [tsum_fintype]
    set L : ℝ := ((l + 1 : ℕ):ℝ) with hL
    have hL0 : 0 < L := by rw [hL]; positivity
    have hterm : ∀ x : Fin (l+1) × Fin (l+1), 1/15 * (1 / L ^ 3) ≤ ((fun w : Nz => qF w ^ (-(3:ℝ)/2)) ∘ φ) ⟨l, x⟩ := by
      rintro ⟨i, j⟩
      have hi : ((i:ℕ):ℝ) ≤ L := by rw [hL]; exact_mod_cast i.2.le
      have hj : ((j:ℕ):ℝ) ≤ L := by rw [hL]; exact_mod_cast j.2.le
      have hi0 : (0:ℝ) ≤ ((i:ℕ):ℝ) := Nat.cast_nonneg _
      have hj0 : (0:ℝ) ≤ ((j:ℕ):ℝ) := Nat.cast_nonneg _
      have e : qF (φ ⟨l, i, j⟩) = 2 * (((i:ℕ):ℝ) ^ 2 + ((j:ℕ):ℝ) ^ 2 + L ^ 2) := by
        simp only [φ, qF, tri, hL]; push_cast; ring
      have h1 : qF (φ ⟨l, i, j⟩) ≤ 6 * L ^ 2 := by rw [e]; nlinarith
      have h2 : 0 < qF (φ ⟨l, i, j⟩) := by rw [e]; positivity
      have h3 := Real.rpow_le_rpow_of_nonpos h2 h1 (by norm_num : -(3:ℝ)/2 ≤ 0)
      refine le_trans ?_ h3
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have h4 : (L ^ 2) ^ (-(3:ℝ)/2) = 1 / L ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, show ((2:ℕ):ℝ) * (-(3:ℝ)/2) = -((3:ℕ):ℝ) by push_cast; ring, Real.rpow_neg hL0.le,
          Real.rpow_natCast, one_div]
      have h5 : (1/15:ℝ) ≤ (6:ℝ) ^ (-(3:ℝ)/2) := by
        have : ((6:ℝ) ^ (-(3:ℝ)/2)) ^ 2 = 1/216 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show -(3:ℝ)/2 * ((2:ℕ):ℝ) = -((3:ℕ):ℝ) by push_cast; ring,
            Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
        refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
        rw [this]; norm_num
      rw [h4]
      exact mul_le_mul_of_nonneg_right h5 (by positivity)
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
    refine le_trans (le_of_eq ?_) this
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [show ((l:ℝ) + 1) = L by rw [hL]; push_cast; ring]
    field_simp
  have h4 : Summable fun l : ℕ => 1/15 * (1 / ((l + 1 : ℕ):ℝ)) :=
    Summable.of_nonneg_of_le (fun l => by positivity) hle h3
  have h5 := (summable_mul_left_iff (by norm_num : (1/15:ℝ) ≠ 0)).1 h4
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h5)

lemma qF_div (B : ℝ) : ∃ s₀ > (3:ℝ), ∀ s, 3 < s → s < s₀ → B ≤ ∑' w : Nz, qF w ^ (-s/2) := by
  have hpos : ∀ s : ℝ, ∀ w : Nz, 0 ≤ qF w ^ (-s/2) := fun s w => Real.rpow_nonneg (by linarith [qF_ge w]) _
  obtain ⟨S, hS⟩ : ∃ S : Finset Nz, B < ∑ w ∈ S, qF w ^ (-(3:ℝ)/2) := by
    by_contra hc
    push Not at hc
    exact not_summable_three (summable_of_sum_le (hpos 3) hc)
  have hcont : Continuous fun s : ℝ => ∑ w ∈ S, qF w ^ (-s/2) :=
    continuous_finsetSum _ fun w _ => Continuous.rpow continuous_const (by fun_prop) fun s => Or.inl (by linarith [qF_ge w])
  have hev := hcont.continuousAt.eventually (lt_mem_nhds hS)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨e, he, h⟩ := hev
  refine ⟨3 + e, by linarith, fun s h3 hs => ?_⟩
  have h1 := h (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith : dist s 3 < e)
  exact h1.le.trans ((qF_summable h3).sum_le_tsum S fun w _ => hpos s w)

end

section
open Set Filter Topology Real

lemma tsum_nz {f : ℤ × ℤ × ℤ → ℝ} (hf : Summable f) : ∑' w : Nz, f w = ∑' w, f w - f 0 := by
  have h1 := (hasSum_ite_sub_hasSum hf.hasSum 0).tsum_eq
  rw [← h1]
  refine (tsum_subtype {w : ℤ × ℤ × ℤ | w ≠ 0} f).trans (tsum_congr fun w => ?_)
  by_cases h : w = 0 <;> simp [h]

lemma nz_diff {t : ℝ} (ht : 0 < t) :
    ∑' i, exp (-(qH i * t)) - ∑' w : Nz, exp (-(qF w * t)) = t * rho t := by
  have s0 := (q0_hasSum ht).summable
  have s1 := (q1_hasSum ht).summable
  have sF := (qF_hasSum ht).summable
  have h1 := (qH_hasSum (f := fun x => exp (-(x * t))) (s0.comp_injective Subtype.val_injective) s1).tsum_eq
  have h2 := tsum_nz s0
  have h3 := tsum_nz sF
  have h4 := theta_diff ht
  have e0 : q0 0 = 0 := by simp [q0, tri]
  have eF : qF 0 = 0 := by simp [qF, tri]
  rw [e0] at h2
  rw [eF] at h3
  rw [h1, h2, h3]
  have : t * rho t = D t * K t := by rw [rho]; field_simp
  rw [this, D, K]
  linarith

lemma sF_nz {t : ℝ} (ht : 0 < t) : Summable fun w : Nz => exp (-(qF w * t)) :=
  (qF_hasSum ht).summable.comp_injective Subtype.val_injective

lemma F1_le : ∑' w : Nz, exp (-(qF w * 1)) ≤ 8.6 := by
  have h := tsum_nz (qF_hasSum one_pos).summable
  have h1 : ∑' w : Nz, exp (-(qF w * 1)) ≤ ∑' w, exp (-(qF w * 1)) := by
    rw [h]; linarith [exp_pos (-(qF 0 * 1))]
  refine h1.trans ?_
  rw [(qF_hasSum one_pos).tsum_eq]
  have hT1 := T1_le
  have hT3 : T 3 ≤ 1.105 := (T_le (x := 3) (by norm_num) (exp_neg_le 3 (by norm_num)) (by norm_num)).trans (by norm_num)
  have hpi := pi_sq_gt
  have hT23 : T (2/3) ≤ 2.172 := (T_le' (x := 2/3) (r := (1000/2718) ^ 14) (s := 2.1709) (by norm_num) (exp_neg_le 14 (by norm_num; linarith))
    (by norm_num) (by norm_num) (by have := Real.pi_lt_d4; norm_num at this ⊢; linarith)).trans (by norm_num)
  have p1 := T_pos one_pos
  have p3 := T_pos (by norm_num : (0:ℝ) < 3)
  have p6 := T_pos (by norm_num : (0:ℝ) < 6)
  have p23 := T_pos (by norm_num : (0:ℝ) < 2/3)
  have h6 : T 6 ≤ T (2/3) := (T_anti (by norm_num) (by norm_num)).le
  have hP : ∀ u, P u 1 ≤ 3.94 := by
    intro u
    have hGG : ∀ v w : ℝ, G 1 v * G (3 * 1) w ≤ T 1 * T 3 := by
      intro v w
      rw [mul_one]
      exact mul_le_mul (G_le_T one_pos v) (G_le_T (by norm_num) w) (G_pos (by norm_num) w).le p1.le
    rw [P_split one_pos u]
    have := hGG (u + u/2) (u/2)
    have := hGG (u + u/2 + 1/2) (u/2 + 1/2)
    have : T 1 * T 3 ≤ 1.78 * 1.105 := mul_le_mul hT1 hT3 p3.le (by norm_num)
    norm_num at *; linarith
  have hP0 : 0 ≤ P (1/3) 1 := tsum_nonneg fun _ => (exp_pos _).le
  rw [mul_one, mul_one]
  have e : P (1/3) 1 * T (2/3) + (P 0 1 - P (1/3) 1) * T 6 = P 0 1 * T 6 + P (1/3) 1 * (T (2/3) - T 6) := by ring
  rw [e]
  have a1 := mul_le_mul_of_nonneg_right (hP 0) p6.le
  have a2 := mul_le_mul_of_nonneg_right (hP (1/3)) (sub_nonneg.2 h6)
  norm_num at a1 a2 hT23 ⊢
  linarith

/-- Differences of the fcc theta series from below, by the six nearest neighbours in one layer. -/
lemma F_diff_ge {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    6 * (exp (-x) - exp (-y)) ≤ ∑' w : Nz, exp (-(qF w * x)) - ∑' w : Nz, exp (-(qF w * y)) := by
  have hy : 0 < y := hx.trans_le hxy
  rw [← (sF_nz hx).tsum_sub (sF_nz hy)]
  set S : Finset Nz := {⟨(0, 1, 0), by simp⟩, ⟨(0, -1, 0), by simp⟩, ⟨(0, 0, 1), by simp⟩, ⟨(0, 0, -1), by simp⟩, ⟨(0, 1, -1), by simp⟩, ⟨(0, -1, 1), by simp⟩} with hS
  have h := ((sF_nz hx).sub (sF_nz hy)).sum_le_tsum S fun w _ => by
    have := qF_ge w
    exact sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))
  refine le_trans (le_of_eq ?_) h
  have hq : ∀ w ∈ S, exp (-(qF w * x)) - exp (-(qF w * y)) = exp (-x) - exp (-y) := by
    intro w hw
    have : qF w = 1 := by
      simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h | h | h <;> rw [h] <;> norm_num [qF, tri]
    rw [this, one_mul, one_mul]
  rw [Finset.sum_congr rfl hq, Finset.sum_const]
  have : S.card = 6 := by rw [hS]; decide
  rw [this]; norm_num

lemma ord_main {l : ℝ} (hl : 0 < l) (hl1 : l < 1) :
    OrdConnected {t : ℝ | 0 < t ∧ ∑' w : Nz, exp (-(qF w * (l * t))) < ∑' i, exp (-(qH i * t))} := by
  have hq0 : ∀ w : Nz, 0 ≤ qF w := fun w => by linarith [qF_ge w]
  set A : ℝ → ℝ := fun t => (∑' w : Nz, exp (-(qF w * (l * t))) - ∑' w : Nz, exp (-(qF w * t))) / t with hA
  have e : {t : ℝ | 0 < t ∧ ∑' w : Nz, exp (-(qF w * (l * t))) < ∑' i, exp (-(qH i * t))} = {t | 0 < t ∧ A t < rho t} := by
    ext t
    simp only [mem_ofPred_eq]
    refine and_congr_right fun ht => ?_
    have h1 := nz_diff ht
    rw [hA]; simp only
    rw [div_lt_iff₀ ht]
    constructor <;> intro h <;> linarith
  rw [e]
  refine region_ordConnected (p := 3/4) (s := 6) (α := 11/6) (x₀ := 3) (by norm_num) (by norm_num) (convA hq0 (fun t ht => sF_nz ht) hl hl1)
    (antiA hq0 (fun t ht => sF_nz ht) hl hl1) (fun t ht => rho_pos ht) rho_mono rho_logconc rho_anti ?_
  rcases le_or_gt l (3/4) with h | h
  · left
    intro t ht
    have ht0 : 0 < t := by linarith
    rw [hA]; simp only
    rw [le_div_iff₀ ht0, mul_comm]
    refine (rho_le ht).trans ?_
    have h1 := F_diff_ge (mul_pos hl ht0) (by nlinarith : l * t ≤ t)
    refine le_trans ?_ h1
    have a1 : exp (-(3/4 * t)) ≤ exp (-(l * t)) := Real.exp_le_exp.2 (by nlinarith)
    have a2 : exp (-(3/4 * t)) = exp (-t) * exp (t/4) := by rw [← Real.exp_add]; congr 1; ring
    have a3 : exp (-(8/3 * t)) ≤ exp (-t) := Real.exp_le_exp.2 (by linarith)
    have a4 := Real.add_one_le_exp (t/4)
    have a5 := exp_pos (-t)
    nlinarith
  · right
    refine ⟨by norm_num, by norm_num, ?_⟩
    set d := 1 - l with hd
    have hd0 : 0 < d := by linarith
    -- upper bound at `3`
    have u1 : ∑' w : Nz, exp (-(qF w * (l * 3))) - ∑' w : Nz, exp (-(qF w * 3)) ≤ 3 * d * (0.287 * 8.6) := by
      have s1 := sF_nz (mul_pos hl (by norm_num : (0:ℝ) < 3))
      have s2 := sF_nz (by norm_num : (0:ℝ) < 3)
      have s3 := (sF_nz one_pos).mul_left (3 * d * 0.287)
      rw [← s1.tsum_sub s2]
      have hle : ∀ w : Nz, exp (-(qF w * (l * 3))) - exp (-(qF w * 3)) ≤ 3 * d * 0.287 * exp (-(qF w * 1)) := by
        intro w
        have hq1 := qF_ge w
        set q := qF w
        have b1 : exp (-(q * 3)) = exp (-(q * (l * 3))) * exp (-(3 * d * q)) := by rw [← Real.exp_add]; congr 1; rw [hd]; ring
        have b2 := Real.add_one_le_exp (-(3 * d * q))
        have b3 : exp (-(q * (l * 3))) ≤ exp (-(q * 1)) * exp (-(5/4 * q)) := by
          rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
        have b4 := mul_exp_anti (c := 5/4) (by norm_num) (y := 1) (z := q) (by norm_num) hq1
        have b5 : exp (-(5/4 * 1 : ℝ)) ≤ 0.287 := by
          have e1 : exp (-(5/4 * 1 : ℝ)) ^ 4 = exp (-((5:ℕ):ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have := exp_neg_nat_le 5
          rw [← e1] at this
          exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) (this.trans (by norm_num))
        have b6 := exp_pos (-(q * (l * 3)))
        have b7 := exp_pos (-(q * 1))
        have c1 : exp (-(q * (l * 3))) - exp (-(q * 3)) ≤ 3 * d * q * exp (-(q * (l * 3))) := by rw [b1]; nlinarith
        have c2 : 3 * d * q * exp (-(q * (l * 3))) ≤ 3 * d * q * (exp (-(q * 1)) * exp (-(5/4 * q))) :=
          mul_le_mul_of_nonneg_left b3 (by positivity)
        have c3 : q * exp (-(5/4 * q)) ≤ 0.287 := by linarith
        calc _ ≤ 3 * d * exp (-(q * 1)) * (q * exp (-(5/4 * q))) := by linarith
          _ ≤ 3 * d * exp (-(q * 1)) * 0.287 := mul_le_mul_of_nonneg_left c3 (by positivity)
          _ = _ := by ring
      have := (s1.sub s2).tsum_le_tsum hle s3
      rw [tsum_mul_left] at this
      have h8 := mul_le_mul_of_nonneg_left F1_le (by positivity : 0 ≤ 3 * d * 0.287)
      linarith
    -- lower bound at `6`
    have u2 : 6 * (6 * d * exp (-6)) ≤ ∑' w : Nz, exp (-(qF w * (l * 6))) - ∑' w : Nz, exp (-(qF w * 6)) := by
      refine le_trans ?_ (F_diff_ge (mul_pos hl (by norm_num)) (by linarith : l * 6 ≤ 6))
      have b1 : exp (-(l * 6)) = exp (-6) * exp (6 * d) := by rw [← Real.exp_add]; congr 1; rw [hd]; ring
      have b2 := Real.add_one_le_exp (6 * d)
      have b3 := exp_pos (-6)
      rw [b1]; nlinarith
    rw [hA]; simp only
    have v1 : exp (11/6 * 6) * exp (-6) = exp (11/6 * 3) * exp (-(1/2)) := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have v2 : 0.6 ≤ exp (-(1/2:ℝ)) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
      exact exp_half_bounds.2.le.trans (by norm_num)
    have v3 := exp_pos (11/6 * 3)
    calc exp (11/6 * 3) * ((∑' w : Nz, exp (-(qF w * (l * 3))) - ∑' w : Nz, exp (-(qF w * 3))) / 3)
        ≤ exp (11/6 * 3) * (3 * d * (0.287 * 8.6) / 3) := by gcongr
      _ ≤ exp (11/6 * 3) * exp (-(1/2)) * (6 * d) := by
          have : 3 * d * (0.287 * 8.6) / 3 ≤ exp (-(1/2)) * (6 * d) := by nlinarith
          calc _ ≤ exp (11/6 * 3) * (exp (-(1/2)) * (6 * d)) := mul_le_mul_of_nonneg_left this v3.le
            _ = _ := by ring
      _ = exp (11/6 * 6) * ((6 * (6 * d * exp (-6))) / 6) := by rw [← v1]; ring
      _ ≤ _ := by gcongr

lemma bdd_main : ∃ C, ∀ t, 0 < t → t ≤ 1 → ∑' i, exp (-(qH i * t)) - ∑' w : Nz, exp (-(qF w * t)) ≤ C := by
  refine ⟨rho (3/4) + P 0 (3/4) * T 2, fun t ht ht1 => ?_⟩
  rw [nz_diff ht]
  have h0 : 0 ≤ P 0 (3/4) := tsum_nonneg fun _ => (exp_pos _).le
  have h2 := (T_pos (by norm_num : (0:ℝ) < 2)).le
  have h3 := (rho_pos (by norm_num : (0:ℝ) < 3/4)).le
  rcases le_or_gt t (3/4) with h | h
  · have := rho_mono ⟨ht, h⟩ ⟨by norm_num, le_rfl⟩ h
    have h4 := (rho_pos ht).le
    nlinarith [mul_nonneg h0 h2]
  · have e : t * rho t = D t * K t := by rw [rho]; field_simp
    rw [e]
    have a : D t ≤ P 0 (3/4) := by
      have a1 : 0 ≤ P (1/3) t := tsum_nonneg fun _ => (exp_pos _).le
      have a2 : P 0 t ≤ P 0 (3/4) := (P_summable ht 0).tsum_le_tsum (fun p => by
        have := le_trans (by positivity) (tri_ge ((p.1:ℝ) + 0) ((p.2:ℝ) + 0))
        exact Real.exp_le_exp.2 (by nlinarith)) (P_summable (by norm_num) 0)
      rw [D]; linarith
    have b : K t ≤ T 2 := by
      have b1 := (T_pos (by positivity : 0 < 6 * t)).le
      have b2 := T_anti (by norm_num : (0:ℝ) < 2) (by linarith : 2 < 8/3 * t)
      rw [K]; linarith
    have := mul_le_mul a b (K_pos ht).le h0
    linarith

open OMA.S_fcc_or_hcp_one_switch_in_lennard_jones_exponents

lemma Zf_eq (s : ℝ) : Zf s = ∑' w : Nz, qF w ^ (-s/2) := by
  unfold Zf
  have hinj : Function.Injective fun w : Nz => toEven w := toEven_inj.comp Subtype.val_injective
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun w => ?_
    rw [if_neg, qF_eq]
    rintro (h | h)
    · exact w.2 (toEven_inj (h.trans (by rfl)))
    · apply h
      simp only [toEven]
      exact ⟨w.1.1, by ring⟩
  · intro v hv
    have hv' : ¬ (v = 0 ∨ ¬ Even (v.1 + v.2.1 + v.2.2)) := fun h => hv (if_pos h)
    push Not at hv'
    obtain ⟨h0, k, hk⟩ := hv'
    refine ⟨⟨(k, k - v.2.1, -v.2.2), ?_⟩, ?_⟩
    · intro h
      simp only [Prod.mk_eq_zero] at h
      apply h0
      ext <;> simp <;> omega
    · ext <;> simp [toEven] <;> omega

/-- Reordering of the layer coordinates. -/
def rot : ℤ × ℤ × ℤ ≃ ℤ × ℤ × ℤ where
  toFun w := (w.2.1, w.2.2, w.1)
  invFun v := (v.2.2, v.1, v.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma hq_zero (w : ℤ × ℤ × ℤ) : hq (rot w) 0 = q0 w := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [hq, rot, Equiv.coe_fn_mk, q0, tri]
  ring_nf; rw [h3]; ring

lemma hq_one (w : ℤ × ℤ × ℤ) : hq (rot w) 1 = q1 w := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : √3 / 2 * (w.2.2:ℝ) + 1 / (2 * √3) = √3 / 2 * ((w.2.2:ℝ) + 1/3) := by
    field_simp; rw [h3]; ring
  simp only [hq, rot, Equiv.coe_fn_mk, q1, tri]
  rw [h4]
  ring_nf; rw [h3]; ring

lemma Zh_eq {s : ℝ} (hs : 3 < s) : Zh s = ∑' i, qH i ^ (-s/2) := by
  rw [(qH_hasSum (f := fun x => x ^ (-s/2)) (q0_summable hs) (q1_summable hs)).tsum_eq]
  unfold Zh
  congr 1
  · rw [← rot.tsum_eq]
    refine Eq.trans ?_ (tsum_subtype {w : ℤ × ℤ × ℤ | w ≠ 0} (fun w => q0 w ^ (-s/2))).symm
    refine tsum_congr fun w => ?_
    rw [hq_zero]
    have : rot w = 0 ↔ w = 0 := by
      constructor
      · intro h; exact rot.injective (h.trans rfl)
      · rintro rfl; rfl
    by_cases h : w = 0
    · subst h; simp [show rot 0 = 0 from rfl]
    · simp [this, h]
  · rw [← rot.tsum_eq]
    simp_rw [hq_one]

theorem main_proof : ∃ m₀ > (3:ℝ),
    StrictMonoOn (fun s => Real.log (Zh s / Zf s) / s) (Set.Ioc 3 m₀) ∧
    StrictAntiOn (fun s => Real.log (Zh s / Zf s) / s) (Set.Ici m₀) := by
  have hq1 : qF (0, 1, 0) = 1 := by norm_num [qF, tri]
  have hsH : ∀ s > (3:ℝ), Summable fun i => qH i ^ (-s/2) := fun s hs =>
    (qH_hasSum (f := fun x => x ^ (-s/2)) (q0_summable hs) (q1_summable hs)).summable
  obtain ⟨m, hm, h1, h2⟩ := one_switch_of_theta (q := fun w : Nz => qF w) (r := qH) qF_ge qH_ge (fun s hs => qF_summable hs) hsH
    (i0 := ⟨(0, 1, 0), by simp⟩) hq1
    (fun t ht => by have := nz_diff ht; have := mul_pos ht (rho_pos ht); linarith)
    (fun l hl hl1 => ord_main hl hl1) bdd_main qF_div
  refine ⟨m, hm, h1.congr fun s hs => ?_, h2.congr fun s hs => ?_⟩
  · simp only; rw [Zf_eq, Zh_eq hs.1]
  · simp only; rw [Zf_eq, Zh_eq (lt_of_lt_of_le hm hs)]

end

end FccHcp

theorem OMA.solution : type_of% @OMA.S_fcc_or_hcp_one_switch_in_lennard_jones_exponents.main := FccHcp.main_proof
