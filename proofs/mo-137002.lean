import OMAStatements.S_mo_137002

/-!
Disproof of mo-137002 — Asymptotic higher order derivative estimates for solutions
of semi-linear parabolic PDEs.

Counterexample via stationary Sacks–Uhlenbeck harmonic map bubbles in critical
spatial dimension `m = 2` with target dimension `n = 4` (`S² × ℝ ⊂ ℝ⁴`):

Take the bounded open connected domain `Ω = (-1, 1)² ⊂ ℝ²` and the polynomial
nonlinearity `Q(g, dg)` of the Eells–Sampson harmonic map system into `S² × ℝ`:
  `Q_α(g, dg) = g_α · ∑_{β < 3, i < 2} (∂_i g_β)²`  for `α ∈ {0, 1, 2}`,
  `Q_3(g, dg) = 0`.

Given any nonempty open interior subdomain `Ω' ⊂⊂ Ω` and any function `B : ℝ → ℝ`,
pick `c ∈ Ω'` and `δ₀ > 0` with `B(c, δ₀) ⊆ Ω'`. For every scale `ε > 0`, consider
the stationary scaled stereographic harmonic map `f_ε(t, x) = g_ε(x)` centered at `c`:
  `g_ε(x)_0 = 2 ε (x_0 - c_0) / D`,
  `g_ε(x)_1 = 2 ε (x_1 - c_1) / D`,
  `g_ε(x)_2 = 1 - 2 ε² / D`,
  `g_ε(x)_3 = κ(c, ε)`,
where `D = ε² + (x_0 - c_0)² + (x_1 - c_1)² > 0` and
`κ(c, ε) = √((8 π² - ∫_Ω 8 ε² / D² dx) / 4)`.

1. Each `f_ε` is `C^∞` on `[0, ∞) × Ω` and satisfies `∂_t f_ε = 0 = Δ f_ε + Q(f_ε, df_ε)`.
2. Using `(D)² ≥ 4 ((ε/2)² + (x_0 - c_0)²) ((ε/2)² + (x_1 - c_1)²)` and Fubini with
   `arctan`, `0 ≤ ∫_Ω 8 ε² / D² dx ≤ 8 π²`, so every `f_ε` has the exact same initial
   Sobolev norm `‖f_ε(0)‖_{W^{1,2}(Ω)} = √(4 + 8 π²)`.
3. On the square `[c_0 - ε/4, c_0 + ε/4] × [c_1 - ε/4, c_1 + ε/4] ⊆ Ω'` (for `ε ≤ δ₀`),
   `∂_0 ∂_0 (g_ε)_2 ≥ 1 / ε²`, yielding `‖f_ε(t₀)‖_{W^{2,2}(Ω')} ≥ 1 / (2 ε)` for all
   `t₀ > 0`. Choosing `ε = min(δ₀, 1 / (4 max(B(√(4 + 8 π²)), 1)))` contradicts
   `‖f_ε(t₀)‖_{W^{2,2}(Ω')} ≤ B(‖f_ε(0)‖_{W^{1,2}(Ω)})`.
-/

section DisproofImpl

open MeasureTheory Set
open scoped ContDiff

namespace Disproof_mo_137002

-- Smoothness of partialDeriv and Sobolev densities

lemma partialDeriv_eq_fderiv {m : ℕ} (i : Fin m) {u : (Fin m → ℝ) → ℝ}
    (hu : Differentiable ℝ u) (x : Fin m → ℝ) :
    OMA.S_mo_137002.partialDeriv i u x = fderiv ℝ u x (Pi.single i 1) := by
  unfold OMA.S_mo_137002.partialDeriv
  have h1 : HasFDerivAt u (fderiv ℝ u x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using (hu x).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i 1) (x i) :=
    hasDerivAt_update x i (x i)
  exact (h1.comp_hasDerivAt (x i) h2).deriv

lemma contDiff_partialDeriv {m : ℕ} (i : Fin m) {u : (Fin m → ℝ) → ℝ}
    (hu : ContDiff ℝ ⊤ u) :
    ContDiff ℝ ⊤ (OMA.S_mo_137002.partialDeriv i u) := by
  have heq : OMA.S_mo_137002.partialDeriv i u = fun x => (fderiv ℝ u x) (Pi.single i 1) := by
    ext x
    exact partialDeriv_eq_fderiv i (hu.differentiable (by simp)) x
  rw [heq]
  have hf : ContDiff ℝ ⊤ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp hf

lemma continuous_w12Density {m n : ℕ} {g : (Fin m → ℝ) → (Fin n → ℝ)}
    (hg : ∀ α : Fin n, ContDiff ℝ ⊤ (fun x => g x α)) :
    Continuous (OMA.S_mo_137002.w12Density g) := by
  unfold OMA.S_mo_137002.w12Density
  apply Continuous.add
  · exact continuous_finsetSum _ (fun α _ => (hg α).continuous.pow 2)
  · apply continuous_finsetSum
    intro α _
    apply continuous_finsetSum
    intro i _
    exact (contDiff_partialDeriv i (hg α)).continuous.pow 2

lemma continuous_w22Density {m n : ℕ} {g : (Fin m → ℝ) → (Fin n → ℝ)}
    (hg : ∀ α : Fin n, ContDiff ℝ ⊤ (fun x => g x α)) :
    Continuous (OMA.S_mo_137002.w22Density g) := by
  unfold OMA.S_mo_137002.w22Density
  apply Continuous.add (continuous_w12Density hg)
  apply continuous_finsetSum
  intro α _
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (contDiff_partialDeriv i (contDiff_partialDeriv j (hg α))).continuous.pow 2

-- 1D rational derivative helpers

lemma deriv_const_div_quad (C A c s : ℝ) (hA : 0 < A) :
    deriv (fun t : ℝ => C / (A + (t - c) ^ 2)) s =
      -2 * C * (s - c) / (A + (s - c) ^ 2) ^ 2 := by
  have hpos : 0 < A + (s - c) ^ 2 := by positivity
  have hsub : HasDerivAt (fun t : ℝ => t - c) 1 s := (hasDerivAt_id s).sub_const c
  have hq := (hasDerivAt_const s A).add (hsub.pow 2)
  have hd := (hasDerivAt_const s C).div hq hpos.ne'
  calc deriv (fun t : ℝ => C / (A + (t - c) ^ 2)) s
      = deriv _ s := rfl
    _ = _ := hd.deriv
    _ = -2 * C * (s - c) / (A + (s - c) ^ 2) ^ 2 := by
      simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring

lemma deriv2_const_div_quad (C A c s : ℝ) (hA : 0 < A) :
    deriv (fun t : ℝ => -2 * C * (t - c) / (A + (t - c) ^ 2) ^ 2) s =
      2 * C * (3 * (s - c) ^ 2 - A) / (A + (s - c) ^ 2) ^ 3 := by
  have hpos : 0 < A + (s - c) ^ 2 := by positivity
  have hsub : HasDerivAt (fun t : ℝ => t - c) 1 s := (hasDerivAt_id s).sub_const c
  have hnum := hsub.const_mul (-2 * C)
  have hq := (hasDerivAt_const s A).add (hsub.pow 2)
  have hden := hq.pow 2
  have hd := hnum.div hden (pow_ne_zero 2 hpos.ne')
  calc deriv (fun t : ℝ => -2 * C * (t - c) / (A + (t - c) ^ 2) ^ 2) s
      = deriv _ s := rfl
    _ = _ := hd.deriv
    _ = 2 * C * (3 * (s - c) ^ 2 - A) / (A + (s - c) ^ 2) ^ 3 := by
      simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [hpos.ne']
      ring

lemma deriv_lin_div_quad (k A c s : ℝ) (hA : 0 < A) :
    deriv (fun t : ℝ => k * (t - c) / (A + (t - c) ^ 2)) s =
      k * (A - (s - c) ^ 2) / (A + (s - c) ^ 2) ^ 2 := by
  have hpos : 0 < A + (s - c) ^ 2 := by positivity
  have hsub : HasDerivAt (fun t : ℝ => t - c) 1 s := (hasDerivAt_id s).sub_const c
  have hnum := hsub.const_mul k
  have hq := (hasDerivAt_const s A).add (hsub.pow 2)
  have hd := hnum.div hq hpos.ne'
  calc deriv (fun t : ℝ => k * (t - c) / (A + (t - c) ^ 2)) s
      = deriv _ s := rfl
    _ = _ := hd.deriv
    _ = k * (A - (s - c) ^ 2) / (A + (s - c) ^ 2) ^ 2 := by
      simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring

lemma deriv2_lin_div_quad (k A c s : ℝ) (hA : 0 < A) :
    deriv (fun t : ℝ => k * (A - (t - c) ^ 2) / (A + (t - c) ^ 2) ^ 2) s =
      2 * k * (s - c) * ((s - c) ^ 2 - 3 * A) / (A + (s - c) ^ 2) ^ 3 := by
  have hpos : 0 < A + (s - c) ^ 2 := by positivity
  have hsub : HasDerivAt (fun t : ℝ => t - c) 1 s := (hasDerivAt_id s).sub_const c
  have hnum := ((hasDerivAt_const s A).sub (hsub.pow 2)).const_mul k
  have hq := (hasDerivAt_const s A).add (hsub.pow 2)
  have hden := hq.pow 2
  have hd := hnum.div hden (pow_ne_zero 2 hpos.ne')
  calc deriv (fun t : ℝ => k * (A - (t - c) ^ 2) / (A + (t - c) ^ 2) ^ 2) s
      = deriv _ s := rfl
    _ = _ := hd.deriv
    _ = 2 * k * (s - c) * ((s - c) ^ 2 - 3 * A) / (A + (s - c) ^ 2) ^ 3 := by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
        pow_one]
      field_simp [hpos.ne']
      ring

-- Domain and polynomial nonlinearity definitions

def unitSquare : Set (Fin 2 → ℝ) :=
  Set.univ.pi (fun _ : Fin 2 => Set.Ioo (-1 : ℝ) 1)

def smallSquare (c : Fin 2 → ℝ) (r : ℝ) : Set (Fin 2 → ℝ) :=
  Set.univ.pi (fun i : Fin 2 => Set.Icc (c i - r) (c i + r))

noncomputable def energyPoly : MvPolynomial (Fin 4 ⊕ (Fin 4 × Fin 2)) ℝ :=
  (MvPolynomial.X (Sum.inr (0, 0))) ^ 2 + (MvPolynomial.X (Sum.inr (0, 1))) ^ 2 +
  (MvPolynomial.X (Sum.inr (1, 0))) ^ 2 + (MvPolynomial.X (Sum.inr (1, 1))) ^ 2 +
  (MvPolynomial.X (Sum.inr (2, 0))) ^ 2 + (MvPolynomial.X (Sum.inr (2, 1))) ^ 2

noncomputable def harmonicPoly : Fin 4 → MvPolynomial (Fin 4 ⊕ (Fin 4 × Fin 2)) ℝ
  | 0 => MvPolynomial.X (Sum.inl 0) * energyPoly
  | 1 => MvPolynomial.X (Sum.inl 1) * energyPoly
  | 2 => MvPolynomial.X (Sum.inl 2) * energyPoly
  | 3 => 0

-- Harmonic sphere bubble map

def denom (c : Fin 2 → ℝ) (ε : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ε ^ 2 + (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2

lemma denom_pos (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (x : Fin 2 → ℝ) :
    0 < denom c ε x := by
  unfold denom
  positivity

noncomputable def bubbleMap (c : Fin 2 → ℝ) (ε κ : ℝ) (x : Fin 2 → ℝ) : Fin 4 → ℝ
  | 0 => 2 * ε * (x 0 - c 0) / denom c ε x
  | 1 => 2 * ε * (x 1 - c 1) / denom c ε x
  | 2 => 1 + (-2 * ε ^ 2) / denom c ε x
  | 3 => κ

lemma contDiff_denom (c : Fin 2 → ℝ) (ε : ℝ) :
    ContDiff ℝ ⊤ (denom c ε) := by
  unfold denom
  have h0 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ => x 0 - c 0) :=
    (contDiff_apply ℝ ℝ 0).sub contDiff_const
  have h1 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ => x 1 - c 1) :=
    (contDiff_apply ℝ ℝ 1).sub contDiff_const
  exact (contDiff_const.add (h0.pow 2)).add (h1.pow 2)

lemma contDiff_bubbleMap_coord (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (α : Fin 4) :
    ContDiff ℝ ⊤ (fun x => bubbleMap c ε κ x α) := by
  have hd : ContDiff ℝ ⊤ (denom c ε) := contDiff_denom c ε
  have hne : ∀ x, denom c ε x ≠ 0 := fun x => (denom_pos c hε x).ne'
  have h0 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ => x 0 - c 0) :=
    (contDiff_apply ℝ ℝ 0).sub contDiff_const
  have h1 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ => x 1 - c 1) :=
    (contDiff_apply ℝ ℝ 1).sub contDiff_const
  have hα : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> decide
  rcases hα with rfl | rfl | rfl | rfl
  · exact (contDiff_const.mul h0).div hd hne
  · exact (contDiff_const.mul h1).div hd hne
  · exact contDiff_const.add (contDiff_const.div hd hne)
  · exact contDiff_const

lemma contDiff_bubbleMap (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) :
    ContDiff ℝ ⊤ (bubbleMap c ε κ) :=
  contDiff_pi.mpr (contDiff_bubbleMap_coord c hε κ)

-- Explicit first partial derivatives of bubbleMap

lemma denom_update_0 (c : Fin 2 → ℝ) (ε : ℝ) (x : Fin 2 → ℝ) (s : ℝ) :
    denom c ε (Function.update x 0 s) = (ε ^ 2 + (x 1 - c 1) ^ 2) + (s - c 0) ^ 2 := by
  unfold denom
  simp only [Function.update_self, Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true,
    Function.update_of_ne]
  ring

lemma denom_update_1 (c : Fin 2 → ℝ) (ε : ℝ) (x : Fin 2 → ℝ) (s : ℝ) :
    denom c ε (Function.update x 1 s) = (ε ^ 2 + (x 0 - c 0) ^ 2) + (s - c 1) ^ 2 := by
  unfold denom
  simp only [Function.update_self, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
    Function.update_of_ne]

lemma pd0_comp0 (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 0) x =
      2 * ε * ((ε ^ 2 + (x 1 - c 1) ^ 2) - (x 0 - c 0) ^ 2) / (denom c ε x) ^ 2 := by
  unfold OMA.S_mo_137002.partialDeriv
  have hfun : (fun s : ℝ => bubbleMap c ε κ (Function.update x 0 s) 0) =
      fun s : ℝ => 2 * ε * (s - c 0) / ((ε ^ 2 + (x 1 - c 1) ^ 2) + (s - c 0) ^ 2) := by
    ext s
    simp [bubbleMap, denom_update_0]
  rw [hfun, deriv_lin_div_quad (2 * ε) (ε ^ 2 + (x 1 - c 1) ^ 2) (c 0) (x 0) (by positivity)]
  unfold denom
  ring_nf

lemma pd1_comp0 (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.partialDeriv 1 (fun y => bubbleMap c ε κ y 0) x =
      -2 * (2 * ε * (x 0 - c 0)) * (x 1 - c 1) / (denom c ε x) ^ 2 := by
  unfold OMA.S_mo_137002.partialDeriv
  have hfun : (fun s : ℝ => bubbleMap c ε κ (Function.update x 1 s) 0) =
      fun s : ℝ => (2 * ε * (x 0 - c 0)) / ((ε ^ 2 + (x 0 - c 0) ^ 2) + (s - c 1) ^ 2) := by
    ext s
    simp [bubbleMap, denom_update_1]
  rw [hfun, deriv_const_div_quad (2 * ε * (x 0 - c 0)) (ε ^ 2 + (x 0 - c 0) ^ 2) (c 1) (x 1) (by positivity)]
  unfold denom
  ring_nf

lemma pd0_comp1 (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 1) x =
      -2 * (2 * ε * (x 1 - c 1)) * (x 0 - c 0) / (denom c ε x) ^ 2 := by
  unfold OMA.S_mo_137002.partialDeriv
  have hfun : (fun s : ℝ => bubbleMap c ε κ (Function.update x 0 s) 1) =
      fun s : ℝ => (2 * ε * (x 1 - c 1)) / ((ε ^ 2 + (x 1 - c 1) ^ 2) + (s - c 0) ^ 2) := by
    ext s
    simp [bubbleMap, denom_update_0]
  rw [hfun, deriv_const_div_quad (2 * ε * (x 1 - c 1)) (ε ^ 2 + (x 1 - c 1) ^ 2) (c 0) (x 0) (by positivity)]
  unfold denom
  ring_nf

lemma pd1_comp1 (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.partialDeriv 1 (fun y => bubbleMap c ε κ y 1) x =
      2 * ε * ((ε ^ 2 + (x 0 - c 0) ^ 2) - (x 1 - c 1) ^ 2) / (denom c ε x) ^ 2 := by
  unfold OMA.S_mo_137002.partialDeriv
  have hfun : (fun s : ℝ => bubbleMap c ε κ (Function.update x 1 s) 1) =
      fun s : ℝ => 2 * ε * (s - c 1) / ((ε ^ 2 + (x 0 - c 0) ^ 2) + (s - c 1) ^ 2) := by
    ext s
    simp [bubbleMap, denom_update_1]
  rw [hfun, deriv_lin_div_quad (2 * ε) (ε ^ 2 + (x 0 - c 0) ^ 2) (c 1) (x 1) (by positivity)]
  unfold denom
  ring_nf

lemma pd0_comp2 (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 2) x =
      -2 * (-2 * ε ^ 2) * (x 0 - c 0) / (denom c ε x) ^ 2 := by
  unfold OMA.S_mo_137002.partialDeriv
  have hfun : (fun s : ℝ => bubbleMap c ε κ (Function.update x 0 s) 2) =
      fun s : ℝ => 1 + (-2 * ε ^ 2) / ((ε ^ 2 + (x 1 - c 1) ^ 2) + (s - c 0) ^ 2) := by
    ext s
    simp [bubbleMap, denom_update_0]
  rw [hfun, deriv_const_add, deriv_const_div_quad (-2 * ε ^ 2) (ε ^ 2 + (x 1 - c 1) ^ 2) (c 0) (x 0) (by positivity)]
  unfold denom
  ring_nf

lemma pd1_comp2 (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.partialDeriv 1 (fun y => bubbleMap c ε κ y 2) x =
      -2 * (-2 * ε ^ 2) * (x 1 - c 1) / (denom c ε x) ^ 2 := by
  unfold OMA.S_mo_137002.partialDeriv
  have hfun : (fun s : ℝ => bubbleMap c ε κ (Function.update x 1 s) 2) =
      fun s : ℝ => 1 + (-2 * ε ^ 2) / ((ε ^ 2 + (x 0 - c 0) ^ 2) + (s - c 1) ^ 2) := by
    ext s
    simp [bubbleMap, denom_update_1]
  rw [hfun, deriv_const_add, deriv_const_div_quad (-2 * ε ^ 2) (ε ^ 2 + (x 0 - c 0) ^ 2) (c 1) (x 1) (by positivity)]
  unfold denom
  ring_nf

lemma pd_comp3 (c : Fin 2 → ℝ) (ε κ : ℝ) (i : Fin 2) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.partialDeriv i (fun y => bubbleMap c ε κ y 3) x = 0 := by
  unfold OMA.S_mo_137002.partialDeriv
  simp [bubbleMap]

-- Explicit pure second partial derivatives of bubbleMap

lemma pd00_comp0 (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.partialDeriv 0
      (OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 0)) x =
      4 * ε * (x 0 - c 0) * ((x 0 - c 0) ^ 2 - 3 * (ε ^ 2 + (x 1 - c 1) ^ 2)) /
        (denom c ε x) ^ 3 := by
  have h1 : OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 0) =
      fun y => 2 * ε * ((ε ^ 2 + (y 1 - c 1) ^ 2) - (y 0 - c 0) ^ 2) / (denom c ε y) ^ 2 :=
    funext (pd0_comp0 c hε κ)
  rw [h1]
  unfold OMA.S_mo_137002.partialDeriv
  have hfun : (fun s : ℝ =>
      2 * ε * ((ε ^ 2 + (Function.update x 0 s 1 - c 1) ^ 2) - (Function.update x 0 s 0 - c 0) ^ 2) /
        (denom c ε (Function.update x 0 s)) ^ 2) =
      fun s : ℝ => 2 * ε * ((ε ^ 2 + (x 1 - c 1) ^ 2) - (s - c 0) ^ 2) /
        ((ε ^ 2 + (x 1 - c 1) ^ 2) + (s - c 0) ^ 2) ^ 2 := by
    ext s
    simp [denom_update_0]
  rw [hfun, deriv2_lin_div_quad (2 * ε) (ε ^ 2 + (x 1 - c 1) ^ 2) (c 0) (x 0) (by positivity)]
  unfold denom
  ring_nf

lemma pd11_comp0 (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.partialDeriv 1
      (OMA.S_mo_137002.partialDeriv 1 (fun y => bubbleMap c ε κ y 0)) x =
      4 * ε * (x 0 - c 0) * (3 * (x 1 - c 1) ^ 2 - (ε ^ 2 + (x 0 - c 0) ^ 2)) /
        (denom c ε x) ^ 3 := by
  have h1 : OMA.S_mo_137002.partialDeriv 1 (fun y => bubbleMap c ε κ y 0) =
      fun y => -2 * (2 * ε * (y 0 - c 0)) * (y 1 - c 1) / (denom c ε y) ^ 2 :=
    funext (pd1_comp0 c hε κ)
  rw [h1]
  unfold OMA.S_mo_137002.partialDeriv
  have hfun : (fun s : ℝ =>
      -2 * (2 * ε * (Function.update x 1 s 0 - c 0)) * (Function.update x 1 s 1 - c 1) /
        (denom c ε (Function.update x 1 s)) ^ 2) =
      fun s : ℝ => -2 * (2 * ε * (x 0 - c 0)) * (s - c 1) /
        ((ε ^ 2 + (x 0 - c 0) ^ 2) + (s - c 1) ^ 2) ^ 2 := by
    ext s
    simp [denom_update_1]
  rw [hfun, deriv2_const_div_quad (2 * ε * (x 0 - c 0)) (ε ^ 2 + (x 0 - c 0) ^ 2) (c 1) (x 1) (by positivity)]
  unfold denom
  ring_nf

lemma pd00_comp1 (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.partialDeriv 0
      (OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 1)) x =
      4 * ε * (x 1 - c 1) * (3 * (x 0 - c 0) ^ 2 - (ε ^ 2 + (x 1 - c 1) ^ 2)) /
        (denom c ε x) ^ 3 := by
  have h1 : OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 1) =
      fun y => -2 * (2 * ε * (y 1 - c 1)) * (y 0 - c 0) / (denom c ε y) ^ 2 :=
    funext (pd0_comp1 c hε κ)
  rw [h1]
  unfold OMA.S_mo_137002.partialDeriv
  have hfun : (fun s : ℝ =>
      -2 * (2 * ε * (Function.update x 0 s 1 - c 1)) * (Function.update x 0 s 0 - c 0) /
        (denom c ε (Function.update x 0 s)) ^ 2) =
      fun s : ℝ => -2 * (2 * ε * (x 1 - c 1)) * (s - c 0) /
        ((ε ^ 2 + (x 1 - c 1) ^ 2) + (s - c 0) ^ 2) ^ 2 := by
    ext s
    simp [denom_update_0]
  rw [hfun, deriv2_const_div_quad (2 * ε * (x 1 - c 1)) (ε ^ 2 + (x 1 - c 1) ^ 2) (c 0) (x 0) (by positivity)]
  unfold denom
  ring_nf

lemma pd11_comp1 (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.partialDeriv 1
      (OMA.S_mo_137002.partialDeriv 1 (fun y => bubbleMap c ε κ y 1)) x =
      4 * ε * (x 1 - c 1) * ((x 1 - c 1) ^ 2 - 3 * (ε ^ 2 + (x 0 - c 0) ^ 2)) /
        (denom c ε x) ^ 3 := by
  have h1 : OMA.S_mo_137002.partialDeriv 1 (fun y => bubbleMap c ε κ y 1) =
      fun y => 2 * ε * ((ε ^ 2 + (y 0 - c 0) ^ 2) - (y 1 - c 1) ^ 2) / (denom c ε y) ^ 2 :=
    funext (pd1_comp1 c hε κ)
  rw [h1]
  unfold OMA.S_mo_137002.partialDeriv
  have hfun : (fun s : ℝ =>
      2 * ε * ((ε ^ 2 + (Function.update x 1 s 0 - c 0) ^ 2) - (Function.update x 1 s 1 - c 1) ^ 2) /
        (denom c ε (Function.update x 1 s)) ^ 2) =
      fun s : ℝ => 2 * ε * ((ε ^ 2 + (x 0 - c 0) ^ 2) - (s - c 1) ^ 2) /
        ((ε ^ 2 + (x 0 - c 0) ^ 2) + (s - c 1) ^ 2) ^ 2 := by
    ext s
    simp [denom_update_1]
  rw [hfun, deriv2_lin_div_quad (2 * ε) (ε ^ 2 + (x 0 - c 0) ^ 2) (c 1) (x 1) (by positivity)]
  unfold denom
  ring_nf

lemma pd00_comp2 (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.partialDeriv 0
      (OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 2)) x =
      4 * ε ^ 2 * (ε ^ 2 + (x 1 - c 1) ^ 2 - 3 * (x 0 - c 0) ^ 2) /
        (denom c ε x) ^ 3 := by
  have h1 : OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 2) =
      fun y => -2 * (-2 * ε ^ 2) * (y 0 - c 0) / (denom c ε y) ^ 2 :=
    funext (pd0_comp2 c hε κ)
  rw [h1]
  unfold OMA.S_mo_137002.partialDeriv
  have hfun : (fun s : ℝ =>
      -2 * (-2 * ε ^ 2) * (Function.update x 0 s 0 - c 0) /
        (denom c ε (Function.update x 0 s)) ^ 2) =
      fun s : ℝ => -2 * (-2 * ε ^ 2) * (s - c 0) /
        ((ε ^ 2 + (x 1 - c 1) ^ 2) + (s - c 0) ^ 2) ^ 2 := by
    ext s
    simp [denom_update_0]
  rw [hfun, deriv2_const_div_quad (-2 * ε ^ 2) (ε ^ 2 + (x 1 - c 1) ^ 2) (c 0) (x 0) (by positivity)]
  unfold denom
  ring_nf

lemma pd11_comp2 (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.partialDeriv 1
      (OMA.S_mo_137002.partialDeriv 1 (fun y => bubbleMap c ε κ y 2)) x =
      4 * ε ^ 2 * (ε ^ 2 + (x 0 - c 0) ^ 2 - 3 * (x 1 - c 1) ^ 2) /
        (denom c ε x) ^ 3 := by
  have h1 : OMA.S_mo_137002.partialDeriv 1 (fun y => bubbleMap c ε κ y 2) =
      fun y => -2 * (-2 * ε ^ 2) * (y 1 - c 1) / (denom c ε y) ^ 2 :=
    funext (pd1_comp2 c hε κ)
  rw [h1]
  unfold OMA.S_mo_137002.partialDeriv
  have hfun : (fun s : ℝ =>
      -2 * (-2 * ε ^ 2) * (Function.update x 1 s 1 - c 1) /
        (denom c ε (Function.update x 1 s)) ^ 2) =
      fun s : ℝ => -2 * (-2 * ε ^ 2) * (s - c 1) /
        ((ε ^ 2 + (x 0 - c 0) ^ 2) + (s - c 1) ^ 2) ^ 2 := by
    ext s
    simp [denom_update_1]
  rw [hfun, deriv2_const_div_quad (-2 * ε ^ 2) (ε ^ 2 + (x 0 - c 0) ^ 2) (c 1) (x 1) (by positivity)]
  unfold denom
  ring_nf

lemma pd_ii_comp3 (c : Fin 2 → ℝ) (ε κ : ℝ) (i : Fin 2) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.partialDeriv i
      (OMA.S_mo_137002.partialDeriv i (fun y => bubbleMap c ε κ y 3)) x = 0 := by
  have h1 : OMA.S_mo_137002.partialDeriv i (fun y => bubbleMap c ε κ y 3) = fun _ => 0 :=
    funext (pd_comp3 c ε κ i)
  rw [h1]
  unfold OMA.S_mo_137002.partialDeriv
  simp

-- Pointwise algebraic identities: sphere norm, gradient energy, harmonic map PDE

lemma grad_sq_sum_eq (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Fin 2 → ℝ) :
    (OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 0) x) ^ 2 +
    (OMA.S_mo_137002.partialDeriv 1 (fun y => bubbleMap c ε κ y 0) x) ^ 2 +
    (OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 1) x) ^ 2 +
    (OMA.S_mo_137002.partialDeriv 1 (fun y => bubbleMap c ε κ y 1) x) ^ 2 +
    (OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 2) x) ^ 2 +
    (OMA.S_mo_137002.partialDeriv 1 (fun y => bubbleMap c ε κ y 2) x) ^ 2 =
      8 * ε ^ 2 / (denom c ε x) ^ 2 := by
  rw [pd0_comp0 c hε κ x, pd1_comp0 c hε κ x, pd0_comp1 c hε κ x,
      pd1_comp1 c hε κ x, pd0_comp2 c hε κ x, pd1_comp2 c hε κ x]
  have hd : denom c ε x ≠ 0 := (denom_pos c hε x).ne'
  field_simp [hd]
  unfold denom
  ring

lemma w12Density_bubbleMap (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (x : Fin 2 → ℝ) :
    OMA.S_mo_137002.w12Density (bubbleMap c ε κ) x =
      (1 + κ ^ 2) + 8 * ε ^ 2 / (denom c ε x) ^ 2 := by
  unfold OMA.S_mo_137002.w12Density
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.sum_univ_two, pd_comp3]
  have hgrad := grad_sq_sum_eq c hε κ x
  have hnorm : (bubbleMap c ε κ x 0) ^ 2 + (bubbleMap c ε κ x 1) ^ 2 +
      (bubbleMap c ε κ x 2) ^ 2 = 1 := by
    dsimp only [bubbleMap]
    have hd : denom c ε x ≠ 0 := (denom_pos c hε x).ne'
    field_simp [hd]
    unfold denom
    ring
  have h3 : bubbleMap c ε κ x 3 = κ := rfl
  rw [h3]
  linarith

lemma bubbleMap_isGlobalSmoothSolution (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) :
    OMA.S_mo_137002.IsGlobalSmoothSolution unitSquare harmonicPoly
      (fun _ x => bubbleMap c ε κ x) := by
  refine ⟨?_, ?_⟩
  · have hunc : Function.uncurry (fun (_ : ℝ) (x : Fin 2 → ℝ) => bubbleMap c ε κ x) =
        (bubbleMap c ε κ) ∘ Prod.snd := rfl
    rw [hunc]
    exact ((contDiff_bubbleMap c hε κ).comp contDiff_snd).contDiffOn
  · intro t _ x _ α
    have htime : deriv (fun _ : ℝ => bubbleMap c ε κ x α) t = 0 := deriv_const t _
    rw [htime]
    unfold OMA.S_mo_137002.laplacian
    rw [Fin.sum_univ_two]
    have hd : denom c ε x ≠ 0 := (denom_pos c hε x).ne'
    have hgrad := grad_sq_sum_eq c hε κ x
    have hα : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> decide
    rcases hα with rfl | rfl | rfl | rfl
    · rw [pd00_comp0 c hε κ x, pd11_comp0 c hε κ x]
      simp only [OMA.S_mo_137002.evalNonlinearity, harmonicPoly, energyPoly,
        Sum.elim_inl, Sum.elim_inr, map_mul, map_add, map_pow, MvPolynomial.eval_X]
      rw [hgrad]
      dsimp only [bubbleMap]
      field_simp [hd]
      unfold denom
      ring
    · rw [pd00_comp1 c hε κ x, pd11_comp1 c hε κ x]
      simp only [OMA.S_mo_137002.evalNonlinearity, harmonicPoly, energyPoly,
        Sum.elim_inl, Sum.elim_inr, map_mul, map_add, map_pow, MvPolynomial.eval_X]
      rw [hgrad]
      dsimp only [bubbleMap]
      field_simp [hd]
      unfold denom
      ring
    · rw [pd00_comp2 c hε κ x, pd11_comp2 c hε κ x]
      simp only [OMA.S_mo_137002.evalNonlinearity, harmonicPoly, energyPoly,
        Sum.elim_inl, Sum.elim_inr, map_mul, map_add, map_pow, MvPolynomial.eval_X]
      rw [hgrad]
      dsimp only [bubbleMap]
      field_simp [hd]
      unfold denom
      ring
    · rw [pd_ii_comp3 c ε κ 0 x, pd_ii_comp3 c ε κ 1 x]
      simp [OMA.S_mo_137002.evalNonlinearity, harmonicPoly]

-- Measure and integral lemmas on Fin 2 → ℝ

lemma volume_unitSquare : volume unitSquare = ENNReal.ofReal 4 := by
  have hmp := MeasureTheory.volume_preserving_finTwoArrow (α := ℝ)
  have heq : (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹'
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) = unitSquare := by
    ext x
    simp [unitSquare, Fin.forall_fin_two]
  rw [← heq, hmp.measure_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma volume_smallSquare (c : Fin 2 → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (smallSquare c r) = ENNReal.ofReal (4 * r ^ 2) := by
  have hmp := MeasureTheory.volume_preserving_finTwoArrow (α := ℝ)
  have heq : (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹'
      (Set.Icc (c 0 - r) (c 0 + r) ×ˢ Set.Icc (c 1 - r) (c 1 + r)) = smallSquare c r := by
    ext x
    simp only [smallSquare, mem_preimage, mem_prod, mem_univ_pi, mem_Icc, Fin.forall_fin_two]
    rfl
  rw [← heq, hmp.measure_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have hsub0 : c 0 + r - (c 0 - r) = 2 * r := by ring
  have hsub1 : c 1 + r - (c 1 - r) = 2 * r := by ring
  rw [hsub0, hsub1, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma setIntegral_unitSquare_mul (f0 f1 : ℝ → ℝ) :
    ∫ x in unitSquare, f0 (x 0) * f1 (x 1) =
      (∫ t in Set.Ioo (-1 : ℝ) 1, f0 t) * (∫ t in Set.Ioo (-1 : ℝ) 1, f1 t) := by
  have hmp := MeasureTheory.volume_preserving_finTwoArrow (α := ℝ)
  have heq : (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹'
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) = unitSquare := by
    ext x
    simp [unitSquare, Fin.forall_fin_two]
  rw [← heq]
  have hpre := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun p : ℝ × ℝ => f0 p.1 * f1 p.2) (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1)
  exact hpre.trans (by rw [Measure.volume_eq_prod, setIntegral_prod_mul])

lemma unitSquare_isOpen : IsOpen unitSquare :=
  isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)

lemma unitSquare_isConnected : IsConnected unitSquare := by
  apply Convex.isConnected
  · exact convex_pi (fun _ _ => convex_Ioo (-1) 1)
  · exact ⟨0, by simp [unitSquare]⟩

lemma unitSquare_isBounded : Bornology.IsBounded unitSquare :=
  Bornology.IsBounded.pi (fun _ => Metric.isBounded_Ioo (-1) 1)

lemma integrableOn_of_continuous_bounded {s : Set (Fin 2 → ℝ)} (hs : Bornology.IsBounded s)
    {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    IntegrableOn g s volume :=
  (hg.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure

-- Upper bound on total gradient energy over unitSquare

lemma arctan_integral_le_pi (a η : ℝ) (hη : 0 < η) :
    ∫ t in Set.Ioo (-1 : ℝ) 1, η / (η ^ 2 + (t - a) ^ 2) ≤ Real.pi := by
  rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.arctan ((t - a) / η)) (η / (η ^ 2 + (x - a) ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (t - a) / η) (1 / η) x := by
      simpa using ((hasDerivAt_id x).sub_const a).div_const η
    have h2 := h1.arctan
    convert h2 using 1
    field_simp [hη.ne']
  have hint : IntervalIntegrable (fun x : ℝ => η / (η ^ 2 + (x - a) ^ 2)) volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    exact continuous_const.div (by fun_prop) (fun x => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hlt1 := Real.arctan_lt_pi_div_two ((1 - a) / η)
  have hlt2 := Real.neg_pi_div_two_lt_arctan ((-1 - a) / η)
  linarith

noncomputable def gradEnergy (c : Fin 2 → ℝ) (ε : ℝ) : ℝ :=
  ∫ x in unitSquare, 8 * ε ^ 2 / (denom c ε x) ^ 2

lemma gradEnergy_bounds (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ gradEnergy c ε ∧ gradEnergy c ε ≤ 8 * Real.pi ^ 2 := by
  refine ⟨?_, ?_⟩
  · unfold gradEnergy
    exact setIntegral_nonneg (unitSquare_isOpen.measurableSet) (fun x _ => by positivity)
  · set η : ℝ := ε / 2
    have hη : 0 < η := by positivity
    have hpt : ∀ x : Fin 2 → ℝ,
        8 * ε ^ 2 / (denom c ε x) ^ 2 ≤
          8 * ((η / (η ^ 2 + (x 0 - c 0) ^ 2)) * (η / (η ^ 2 + (x 1 - c 1) ^ 2))) := by
      intro x
      have hd : 0 < (denom c ε x) ^ 2 := pow_pos (denom_pos c hε x) 2
      have hq0 : 0 < η ^ 2 + (x 0 - c 0) ^ 2 := by positivity
      have hq1 : 0 < η ^ 2 + (x 1 - c 1) ^ 2 := by positivity
      have hrhs : 8 * ((η / (η ^ 2 + (x 0 - c 0) ^ 2)) * (η / (η ^ 2 + (x 1 - c 1) ^ 2))) =
          8 * η ^ 2 / ((η ^ 2 + (x 0 - c 0) ^ 2) * (η ^ 2 + (x 1 - c 1) ^ 2)) := by
        field_simp [hq0.ne', hq1.ne']
      rw [hrhs, div_le_div_iff₀ hd (mul_pos hq0 hq1)]
      unfold denom
      have hη_def : η = ε / 2 := rfl
      rw [hη_def]
      have hid : 8 * (ε / 2) ^ 2 * (ε ^ 2 + (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) ^ 2 -
          8 * ε ^ 2 * (((ε / 2) ^ 2 + (x 0 - c 0) ^ 2) * ((ε / 2) ^ 2 + (x 1 - c 1) ^ 2)) =
          (3 / 2) * ε ^ 6 + 2 * ε ^ 4 * ((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) +
            2 * ε ^ 2 * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) ^ 2 := by
        ring
      have hnn : 0 ≤ (3 / 2) * ε ^ 6 + 2 * ε ^ 4 * ((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) +
          2 * ε ^ 2 * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) ^ 2 := by
        positivity
      linarith
    have hint1 : IntegrableOn (fun x => 8 * ε ^ 2 / (denom c ε x) ^ 2) unitSquare volume := by
      apply integrableOn_of_continuous_bounded unitSquare_isBounded
      exact continuous_const.div ((contDiff_denom c ε).continuous.pow 2)
        (fun x => pow_ne_zero 2 (denom_pos c hε x).ne')
    have hint2 : IntegrableOn
        (fun x : Fin 2 → ℝ =>
          8 * ((η / (η ^ 2 + (x 0 - c 0) ^ 2)) * (η / (η ^ 2 + (x 1 - c 1) ^ 2))))
        unitSquare volume := by
      apply integrableOn_of_continuous_bounded unitSquare_isBounded
      have hc0 : Continuous (fun x : Fin 2 → ℝ => η / (η ^ 2 + (x 0 - c 0) ^ 2)) :=
        continuous_const.div (by fun_prop) (fun x => by positivity)
      have hc1 : Continuous (fun x : Fin 2 → ℝ => η / (η ^ 2 + (x 1 - c 1) ^ 2)) :=
        continuous_const.div (by fun_prop) (fun x => by positivity)
      exact continuous_const.mul (hc0.mul hc1)
    have hmono : gradEnergy c ε ≤
        ∫ x in unitSquare,
          8 * ((η / (η ^ 2 + (x 0 - c 0) ^ 2)) * (η / (η ^ 2 + (x 1 - c 1) ^ 2))) :=
      setIntegral_mono hint1 hint2 hpt
    rw [integral_const_mul,
        setIntegral_unitSquare_mul
          (fun t => η / (η ^ 2 + (t - c 0) ^ 2))
          (fun t => η / (η ^ 2 + (t - c 1) ^ 2))] at hmono
    have hi0_le : ∫ t in Set.Ioo (-1 : ℝ) 1, η / (η ^ 2 + (t - c 0) ^ 2) ≤ Real.pi :=
      arctan_integral_le_pi (c 0) η hη
    have hi1_le : ∫ t in Set.Ioo (-1 : ℝ) 1, η / (η ^ 2 + (t - c 1) ^ 2) ≤ Real.pi :=
      arctan_integral_le_pi (c 1) η hη
    have hmul : (∫ t in Set.Ioo (-1 : ℝ) 1, η / (η ^ 2 + (t - c 0) ^ 2)) *
        (∫ t in Set.Ioo (-1 : ℝ) 1, η / (η ^ 2 + (t - c 1) ^ 2)) ≤ Real.pi * Real.pi :=
      mul_le_mul hi0_le hi1_le (setIntegral_nonneg measurableSet_Ioo (fun t _ => by positivity))
        Real.pi_pos.le
    nlinarith

-- Exact W^{1,2}(unitSquare) norm of calibrated bubbleMap

noncomputable def calibratedKappa (c : Fin 2 → ℝ) (ε : ℝ) : ℝ :=
  Real.sqrt ((8 * Real.pi ^ 2 - gradEnergy c ε) / 4)

lemma sobolevW12Norm_calibrated (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    OMA.S_mo_137002.sobolevW12Norm unitSquare (bubbleMap c ε (calibratedKappa c ε)) =
      Real.sqrt (4 + 8 * Real.pi ^ 2) := by
  unfold OMA.S_mo_137002.sobolevW12Norm
  congr 1
  set κ := calibratedKappa c ε
  have hfun : OMA.S_mo_137002.w12Density (bubbleMap c ε κ) =
      fun x => (1 + κ ^ 2) + 8 * ε ^ 2 / (denom c ε x) ^ 2 :=
    funext (w12Density_bubbleMap c hε κ)
  rw [hfun]
  have hint_const : IntegrableOn (fun _ : Fin 2 → ℝ => (1 + κ ^ 2 : ℝ)) unitSquare volume :=
    integrableOn_of_continuous_bounded unitSquare_isBounded continuous_const
  have hint_grad : IntegrableOn (fun x => 8 * ε ^ 2 / (denom c ε x) ^ 2) unitSquare volume := by
    apply integrableOn_of_continuous_bounded unitSquare_isBounded
    exact continuous_const.div ((contDiff_denom c ε).continuous.pow 2)
      (fun x => pow_ne_zero 2 (denom_pos c hε x).ne')
  rw [integral_add hint_const hint_grad]
  have hconst_int : (∫ _ : Fin 2 → ℝ in unitSquare, (1 + κ ^ 2 : ℝ)) = 4 * (1 + κ ^ 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_unitSquare,
        ENNReal.toReal_ofReal (by norm_num)]
  rw [hconst_int]
  have hb := (gradEnergy_bounds c hε).2
  have hκ_sq : κ ^ 2 = (8 * Real.pi ^ 2 - gradEnergy c ε) / 4 :=
    Real.sq_sqrt (by linarith)
  unfold gradEnergy at *
  linarith

-- Lower bound on W^{2,2}(Ω') norm

lemma w22Density_nonneg {m n : ℕ} (g : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    0 ≤ OMA.S_mo_137002.w22Density g x := by
  unfold OMA.S_mo_137002.w22Density OMA.S_mo_137002.w12Density
  apply add_nonneg
  · apply add_nonneg
    · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  · exact Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

lemma sq_sum422_ge (F : Fin 4 → Fin 2 → Fin 2 → ℝ) :
    (F 2 0 0) ^ 2 ≤ ∑ α : Fin 4, ∑ i : Fin 2, ∑ j : Fin 2, (F α i j) ^ 2 := by
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_two]
  linarith [sq_nonneg (F 0 0 0), sq_nonneg (F 0 0 1), sq_nonneg (F 0 1 0), sq_nonneg (F 0 1 1),
            sq_nonneg (F 1 0 0), sq_nonneg (F 1 0 1), sq_nonneg (F 1 1 0), sq_nonneg (F 1 1 1),
            sq_nonneg (F 2 0 1), sq_nonneg (F 2 1 0), sq_nonneg (F 2 1 1),
            sq_nonneg (F 3 0 0), sq_nonneg (F 3 0 1), sq_nonneg (F 3 1 0), sq_nonneg (F 3 1 1)]

lemma w22Density_lower_on_smallSquare (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ)
    {x : Fin 2 → ℝ} (hx : x ∈ smallSquare c (ε / 4)) :
    1 / ε ^ 4 ≤ OMA.S_mo_137002.w22Density (bubbleMap c ε κ) x := by
  have hx0 : x 0 ∈ Set.Icc (c 0 - ε / 4) (c 0 + ε / 4) := hx 0 (Set.mem_univ 0)
  have hx1 : x 1 ∈ Set.Icc (c 1 - ε / 4) (c 1 + ε / 4) := hx 1 (Set.mem_univ 1)
  have hu0 : (x 0 - c 0) ^ 2 ≤ ε ^ 2 / 16 := by
    nlinarith [hx0.1, hx0.2]
  have hu1 : (x 1 - c 1) ^ 2 ≤ ε ^ 2 / 16 := by
    nlinarith [hx1.1, hx1.2]
  have hd_pos : 0 < denom c ε x := denom_pos c hε x
  have hd_le : denom c ε x ≤ (9 / 8) * ε ^ 2 := by
    unfold denom
    linarith [sq_nonneg (x 0 - c 0), sq_nonneg (x 1 - c 1)]
  have hpd : 1 / ε ^ 2 ≤
      OMA.S_mo_137002.partialDeriv 0
        (OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 2)) x := by
    rw [pd00_comp2 c hε κ x, div_le_div_iff₀ (by positivity) (pow_pos hd_pos 3)]
    have hden3 : (denom c ε x) ^ 3 ≤ ((9 / 8) * ε ^ 2) ^ 3 :=
      pow_le_pow_left₀ hd_pos.le hd_le 3
    have hnum : (13 / 4) * ε ^ 6 ≤
        4 * ε ^ 2 * (ε ^ 2 + (x 1 - c 1) ^ 2 - 3 * (x 0 - c 0) ^ 2) * ε ^ 2 := by
      have h1 : (13 / 16) * ε ^ 2 ≤ ε ^ 2 + (x 1 - c 1) ^ 2 - 3 * (x 0 - c 0) ^ 2 := by
        linarith [sq_nonneg (x 1 - c 1)]
      have hε4 : 0 ≤ ε ^ 4 := by positivity
      have hr : 4 * ε ^ 2 * (ε ^ 2 + (x 1 - c 1) ^ 2 - 3 * (x 0 - c 0) ^ 2) * ε ^ 2 -
          (13 / 4) * ε ^ 6 =
          4 * ε ^ 4 * ((ε ^ 2 + (x 1 - c 1) ^ 2 - 3 * (x 0 - c 0) ^ 2) - (13 / 16) * ε ^ 2) := by
        ring
      have hnn : 0 ≤ 4 * ε ^ 4 *
          ((ε ^ 2 + (x 1 - c 1) ^ 2 - 3 * (x 0 - c 0) ^ 2) - (13 / 16) * ε ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have h729 : ((9 / 8 : ℝ) * ε ^ 2) ^ 3 = (729 / 512) * ε ^ 6 := by ring
    have hε6 : 0 ≤ ε ^ 6 := by positivity
    linarith
  have hsq : 1 / ε ^ 4 ≤
      (OMA.S_mo_137002.partialDeriv 0
        (OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 2)) x) ^ 2 := by
    have h1 : (1 / ε ^ 2) ^ 2 ≤
        (OMA.S_mo_137002.partialDeriv 0
          (OMA.S_mo_137002.partialDeriv 0 (fun y => bubbleMap c ε κ y 2)) x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpd 2
    have hrew : (1 / ε ^ 2) ^ 2 = 1 / ε ^ 4 := by ring
    linarith
  unfold OMA.S_mo_137002.w22Density
  have hw12 : 0 ≤ OMA.S_mo_137002.w12Density (bubbleMap c ε κ) x := by
    unfold OMA.S_mo_137002.w12Density
    exact add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hterm := sq_sum422_ge (fun α i j =>
    OMA.S_mo_137002.partialDeriv i
      (OMA.S_mo_137002.partialDeriv j (fun y => bubbleMap c ε κ y α)) x)
  linarith

lemma smallSquare_subset_ball (c : Fin 2 → ℝ) {r δ : ℝ} (hr : 0 ≤ r) (hrδ : r < δ) :
    smallSquare c r ⊆ Metric.ball c δ := by
  intro x hx
  rw [Metric.mem_ball, dist_pi_lt_iff (lt_of_le_of_lt hr hrδ)]
  intro i
  have hxi : x i ∈ Set.Icc (c i - r) (c i + r) := hx i (Set.mem_univ i)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hxi.1, hxi.2]

lemma sobolevW22Norm_lower {Ω' : Set (Fin 2 → ℝ)} (hΩ'_bdd : Bornology.IsBounded Ω')
    (c : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ)
    (hsub : smallSquare c (ε / 4) ⊆ Ω') :
    1 / (2 * ε) ≤ OMA.S_mo_137002.sobolevW22Norm Ω' (bubbleMap c ε κ) := by
  unfold OMA.S_mo_137002.sobolevW22Norm
  apply Real.le_sqrt_of_sq_le
  have hsq : (1 / (2 * ε)) ^ 2 = 1 / (4 * ε ^ 2) := by ring
  rw [hsq]
  have hcont : Continuous (OMA.S_mo_137002.w22Density (bubbleMap c ε κ)) :=
    continuous_w22Density (contDiff_bubbleMap_coord c hε κ)
  have hint_Ω' : IntegrableOn (OMA.S_mo_137002.w22Density (bubbleMap c ε κ)) Ω' volume :=
    integrableOn_of_continuous_bounded hΩ'_bdd hcont
  have hmono1 : ∫ x in smallSquare c (ε / 4), OMA.S_mo_137002.w22Density (bubbleMap c ε κ) x ≤
      ∫ x in Ω', OMA.S_mo_137002.w22Density (bubbleMap c ε κ) x :=
    setIntegral_mono_set hint_Ω'
      (ae_of_all _ (w22Density_nonneg (bubbleMap c ε κ)))
      hsub.eventuallyLE
  have hmeas_small : MeasurableSet (smallSquare c (ε / 4)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hvol_small : volume (smallSquare c (ε / 4)) = ENNReal.ofReal (ε ^ 2 / 4) := by
    rw [volume_smallSquare c (by positivity)]
    congr 1
    ring
  have hint_const : IntegrableOn (fun _ : Fin 2 → ℝ => (1 / ε ^ 4 : ℝ))
      (smallSquare c (ε / 4)) volume :=
    integrableOn_of_continuous_bounded (hΩ'_bdd.subset hsub) continuous_const
  have hmono2 : ∫ _ : Fin 2 → ℝ in smallSquare c (ε / 4), (1 / ε ^ 4 : ℝ) ≤
      ∫ x in smallSquare c (ε / 4), OMA.S_mo_137002.w22Density (bubbleMap c ε κ) x :=
    setIntegral_mono_on hint_const (hint_Ω'.mono_set hsub) hmeas_small
      (fun x hx => w22Density_lower_on_smallSquare c hε κ hx)
  have hconst_val : (∫ _ : Fin 2 → ℝ in smallSquare c (ε / 4), (1 / ε ^ 4 : ℝ)) =
      1 / (4 * ε ^ 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_small,
        ENNReal.toReal_ofReal (by positivity)]
    field_simp [hε.ne']
  linarith

end Disproof_mo_137002

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137002.main) := by
  intro hmain
  obtain ⟨Ω', hΩ'_open, hΩ'_conn, hΩ'_sub, B, hB⟩ :=
    hmain 2 4 (by omega) (by omega) Disproof_mo_137002.unitSquare
      Disproof_mo_137002.unitSquare_isOpen
      Disproof_mo_137002.unitSquare_isConnected
      Disproof_mo_137002.unitSquare_isBounded
      Disproof_mo_137002.harmonicPoly
  obtain ⟨c, hc⟩ := hΩ'_conn.nonempty
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hΩ'_open c hc
  set E₀ : ℝ := Real.sqrt (4 + 8 * Real.pi ^ 2)
  set M : ℝ := max (B E₀) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set ε : ℝ := min δ₀ (1 / (4 * M))
  have hε : 0 < ε := lt_min hδ₀ (by positivity)
  set κ : ℝ := Disproof_mo_137002.calibratedKappa c ε
  set f : ℝ → (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun _ x => Disproof_mo_137002.bubbleMap c ε κ x
  have hsol : OMA.S_mo_137002.IsGlobalSmoothSolution Disproof_mo_137002.unitSquare
      Disproof_mo_137002.harmonicPoly f :=
    Disproof_mo_137002.bubbleMap_isGlobalSmoothSolution c hε κ
  have hint_w12 : MeasureTheory.IntegrableOn (OMA.S_mo_137002.w12Density (f 0))
      Disproof_mo_137002.unitSquare MeasureTheory.volume :=
    Disproof_mo_137002.integrableOn_of_continuous_bounded
      Disproof_mo_137002.unitSquare_isBounded
      (Disproof_mo_137002.continuous_w12Density
        (Disproof_mo_137002.contDiff_bubbleMap_coord c hε κ))
  obtain ⟨t₀, _, ht₀_le⟩ := hB f hsol hint_w12
  have hw12 : OMA.S_mo_137002.sobolevW12Norm Disproof_mo_137002.unitSquare (f 0) = E₀ :=
    Disproof_mo_137002.sobolevW12Norm_calibrated c hε
  rw [hw12] at ht₀_le
  have hΩ'_bdd : Bornology.IsBounded Ω' :=
    Disproof_mo_137002.unitSquare_isBounded.subset (Set.Subset.trans subset_closure hΩ'_sub)
  have hsmall_sub : Disproof_mo_137002.smallSquare c (ε / 4) ⊆ Ω' := by
    have hε_le : ε ≤ δ₀ := min_le_left _ _
    have hrδ : ε / 4 < δ₀ := by linarith
    exact Set.Subset.trans
      (Disproof_mo_137002.smallSquare_subset_ball c (by positivity) hrδ) hball
  have hw22 : 1 / (2 * ε) ≤ OMA.S_mo_137002.sobolevW22Norm Ω' (f t₀) :=
    Disproof_mo_137002.sobolevW22Norm_lower hΩ'_bdd c hε κ hsmall_sub
  have hε_M : ε ≤ 1 / (4 * M) := min_le_right _ _
  have h2M : 2 * M ≤ 1 / (2 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 2 * M * (2 * ε) ≤ 2 * M * (2 * (1 / (4 * M))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 2 * M * (2 * (1 / (4 * M))) = 1 := by field_simp [hM_pos.ne']; ring
    linarith
  have hBM : B E₀ ≤ M := le_max_left _ _
  linarith

end DisproofImpl
