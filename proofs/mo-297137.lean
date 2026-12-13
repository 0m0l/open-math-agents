import OMAStatements.S_mo_297137

-- Credit: @Oceanswave

/-!
# Solution to `OMA.S_mo_297137.main`

We prove that for every `n ≥ 3`, the maximum smallest angle of an `n`-point set in the Euclidean
plane is `π / n`, attained if and only if the set is the vertex set of a regular `n`-gon.

1. **Attainability**: Using complex coordinates `e^{2πik/n}`, the ratio
   `(e^{iγ} - e^{iβ}) / (e^{iα} - e^{iβ})` equals `(sin((γ-β)/2) / sin((α-β)/2)) * e^{i(γ-α)/2}`,
   so every angle of the regular `n`-gon is an integer multiple of `π / n` in `(0, π)`, with
   `∠ v₀ v₂ v₁ = π / n`.
2. **Upper bound and rigidity**: For any `n`-point set `S` with positive smallest angle `θ`, no
   three points are collinear. Starting from the lexicographically smallest point `v₀`, gift
   wrapping traces the convex hull boundary cycle `v₀, v₁, …, v_{m-1}` (`3 ≤ m ≤ n`).
   Triangulating from `v₀` gives `∑_{i < m} α_i = (m - 2) π`, where `α_i` is the interior hull
   angle at `v_i`. Sorting the `n - 1` rays from each `v_i` to `S \ {v_i}` yields
   `(n - 2) θ ≤ α_i`, so `m (n - 2) θ ≤ (m - 2) π`, whence `θ ≤ (m - 2) π / (m (n - 2)) ≤ π / n`.
   When `θ = π / n`, equality forces `m = n`, every interior angle `α_i = (n - 2) π / n`, and
   every triangle `v_i v_{i+1} v_{i+2}` to have base angles `π / n` at `v_i` and `v_{i+2}`.
   Hence all edge lengths `‖v_{i+1} - v_i‖` are equal and consecutive edges rotate by `2π / n`,
   showing `S` is a regular `n`-gon.
-/

open OMA.S_mo_297137

namespace OMA.S_mo_297137.Solution

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def e2c (p : Plane) : ℂ := ⟨p 0, p 1⟩

private def c2e (z : ℂ) : Plane := !₂[z.re, z.im]

private lemma e2c_c2e (z : ℂ) : e2c (c2e z) = z := by
  apply Complex.ext <;> simp [e2c, c2e]

private lemma c2e_e2c (p : Plane) : c2e (e2c p) = p := by
  ext i
  fin_cases i <;> simp [e2c, c2e]

private lemma e2c_inj : Function.Injective e2c := by
  intro p q h
  have := congr_arg c2e h
  simpa [c2e_e2c] using this

private lemma c2e_inj : Function.Injective c2e := by
  intro z w h
  have := congr_arg e2c h
  simpa [e2c_c2e] using this

private lemma e2c_sub (p q : Plane) : e2c (p - q) = e2c p - e2c q := by
  apply Complex.ext <;> simp [e2c]

private lemma norm_e2c (p : Plane) : ‖e2c p‖ = ‖p‖ := by
  have h1 : ‖e2c p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [e2c]
    ring
  have h2 : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hn1 : 0 ≤ ‖e2c p‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖p‖ := norm_nonneg _
  nlinarith

private lemma inner_e2c (p q : Plane) :
    inner ℝ p q = (e2c p).re * (e2c q).re + (e2c p).im * (e2c q).im := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [e2c]
  ring

private def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma dot_and_cross_polar {u v : ℂ} (hu : u ≠ 0) :
    u.re * v.re + u.im * v.im = ‖u‖ * ‖v‖ * Real.cos (v / u).arg ∧
    cross u v = ‖u‖ * ‖v‖ * Real.sin (v / u).arg := by
  have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hsq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hv_eq : v = ((‖v‖ / ‖u‖ : ℝ) : ℂ) *
      (u * (↑(Real.cos (v / u).arg) + ↑(Real.sin (v / u).arg) * Complex.I)) := by
    have h1 : (‖v / u‖ : ℂ) * Complex.exp ((v / u).arg * Complex.I) = v / u :=
      Complex.norm_mul_exp_arg_mul_I (v / u)
    rw [norm_div, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1
    have h2 : u * (v / u) = v := mul_div_cancel₀ v hu
    conv_lhs => rw [← h2, ← h1]
    ring
  have hre : v.re = (‖v‖ / ‖u‖) * (u.re * Real.cos (v / u).arg - u.im * Real.sin (v / u).arg) := by
    conv_lhs => rw [hv_eq]
    simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have him : v.im = (‖v‖ / ‖u‖) * (u.re * Real.sin (v / u).arg + u.im * Real.cos (v / u).arg) := by
    conv_lhs => rw [hv_eq]
    simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin]
  constructor
  · rw [hre, him]
    have hcalc : u.re * ((‖v‖ / ‖u‖) * (u.re * Real.cos (v / u).arg - u.im * Real.sin (v / u).arg)) +
        u.im * ((‖v‖ / ‖u‖) * (u.re * Real.sin (v / u).arg + u.im * Real.cos (v / u).arg)) =
        (‖v‖ / ‖u‖) * (u.re ^ 2 + u.im ^ 2) * Real.cos (v / u).arg := by ring
    rw [hcalc, hsq]
    field_simp [hu_norm]
  · unfold cross
    rw [hre, him]
    have hcalc : u.re * ((‖v‖ / ‖u‖) * (u.re * Real.sin (v / u).arg + u.im * Real.cos (v / u).arg)) -
        u.im * ((‖v‖ / ‖u‖) * (u.re * Real.cos (v / u).arg - u.im * Real.sin (v / u).arg)) =
        (‖v‖ / ‖u‖) * (u.re ^ 2 + u.im ^ 2) * Real.sin (v / u).arg := by ring
    rw [hcalc, hsq]
    field_simp [hu_norm]

private lemma angle_eq_abs_arg {a b c : Plane} (hab : a ≠ b) (hcb : c ≠ b) :
    EuclideanGeometry.angle a b c = |((e2c c - e2c b) / (e2c a - e2c b)).arg| := by
  have hu : e2c a - e2c b ≠ 0 := sub_ne_zero.mpr (fun h => hab (e2c_inj h))
  have hv : e2c c - e2c b ≠ 0 := sub_ne_zero.mpr (fun h => hcb (e2c_inj h))
  have hcos : Real.cos (EuclideanGeometry.angle a b c) =
      Real.cos |((e2c c - e2c b) / (e2c a - e2c b)).arg| := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle]
    rw [inner_e2c, ← norm_e2c (a - b), ← norm_e2c (c - b), e2c_sub, e2c_sub]
    rw [(dot_and_cross_polar hu).1, Real.cos_abs]
    have hpos : ‖e2c a - e2c b‖ * ‖e2c c - e2c b‖ ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)
    field_simp [hpos]
  exact Real.injOn_cos
    ⟨EuclideanGeometry.angle_nonneg a b c, EuclideanGeometry.angle_le_pi a b c⟩
    ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩ hcos

private lemma angle_c2e_eq_abs_arg {a b c : ℂ} (hab : a ≠ b) (hcb : c ≠ b) :
    EuclideanGeometry.angle (c2e a) (c2e b) (c2e c) = |((c - b) / (a - b)).arg| := by
  rw [angle_eq_abs_arg (fun h => hab (c2e_inj h)) (fun h => hcb (c2e_inj h)),
    e2c_c2e, e2c_c2e, e2c_c2e]

private lemma sin_abs_arg_eq_abs_sin_arg (z : ℂ) : Real.sin |z.arg| = |Real.sin z.arg| := by
  rcases le_or_gt 0 z.arg with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (Complex.arg_le_pi z))]
  · have hs : Real.sin z.arg < 0 := Real.sin_neg_of_neg_of_neg_pi_lt h (Complex.neg_pi_lt_arg z)
    rw [abs_of_neg h, abs_of_neg hs, Real.sin_neg]

private lemma cross_pos_iff_arg_Ioo {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < cross u v ↔ 0 < (v / u).arg ∧ (v / u).arg < Real.pi := by
  rw [(dot_and_cross_polar hu).2]
  have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  rw [mul_pos_iff_of_pos_left hpos]
  constructor
  · intro hs
    refine ⟨?_, ?_⟩
    · by_contra hle
      have hle' : (v / u).arg ≤ 0 := not_lt.mp hle
      rcases eq_or_lt_of_le hle' with h0 | hlt
      · rw [h0, Real.sin_zero] at hs; linarith
      · have := Real.sin_neg_of_neg_of_neg_pi_lt hlt (Complex.neg_pi_lt_arg _)
        linarith
    · refine lt_of_le_of_ne (Complex.arg_le_pi _) ?_
      intro hpi
      rw [hpi, Real.sin_pi] at hs
      linarith
  · rintro ⟨h1, h2⟩
    exact Real.sin_pos_of_pos_of_lt_pi h1 h2

private lemma arg_div_eq_sub {u v d : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hd : d ≠ 0)
    (hlo : -Real.pi < (v / d).arg - (u / d).arg)
    (hhi : (v / d).arg - (u / d).arg ≤ Real.pi) :
    (v / u).arg = (v / d).arg - (u / d).arg := by
  have hud : u / d ≠ 0 := div_ne_zero hu hd
  have hvd : v / d ≠ 0 := div_ne_zero hv hd
  have h1 : v / u = ((‖v / d‖ / ‖u / d‖ : ℝ) : ℂ) *
      (Complex.cos ((v / d).arg - (u / d).arg : ℝ) +
       Complex.sin ((v / d).arg - (u / d).arg : ℝ) * Complex.I) := by
    rw [← Complex.exp_mul_I]
    have hvu : v / u = (v / d) / (u / d) := by field_simp [hu, hd]
    rw [hvu]
    conv_lhs =>
      rw [← Complex.norm_mul_exp_arg_mul_I (v / d), ← Complex.norm_mul_exp_arg_mul_I (u / d)]
    rw [mul_div_mul_comm, ← Complex.exp_sub, ← sub_mul, ← Complex.ofReal_sub, ← Complex.ofReal_div]
  rw [h1]
  exact Complex.arg_mul_cos_add_sin_mul_I
    (div_pos (norm_pos_iff.mpr hvd) (norm_pos_iff.mpr hud)) ⟨hlo, hhi⟩

private lemma exp_sub_exp_eq (α β : ℝ) :
    Complex.exp ((β : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I) =
      Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * Complex.I) *
        ((2 * Real.sin ((β - α) / 2) : ℝ) : ℂ) * Complex.I := by
  have h1 : (β : ℂ) * Complex.I =
      (((α + β) / 2 : ℝ) : ℂ) * Complex.I + (((β - α) / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (α : ℂ) * Complex.I =
      (((α + β) / 2 : ℝ) : ℂ) * Complex.I + ((-((β - α) / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub]
  simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma regPolygon_attains (n : ℕ) (hn : 3 ≤ n) :
    ∃ S : Finset Plane, S.card = n ∧ smallestAngle S = Real.pi / n := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let z : Fin n → ℂ := fun k =>
    Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hz_diff_ne : ∀ a b : Fin n, a ≠ b → z a - z b ≠ 0 := by
    intro a b hab
    dsimp only [z]
    rw [exp_sub_exp_eq]
    have hdiff_ne : (a : ℝ) - (b : ℝ) ≠ 0 := by
      intro h
      apply hab
      ext
      have : (a : ℕ) = (b : ℕ) := by exact_mod_cast sub_eq_zero.mp h
      exact this
    have hsin_ne : Real.sin ((2 * Real.pi * (a : ℝ) / n - 2 * Real.pi * (b : ℝ) / n) / 2) ≠ 0 := by
      have harg : (2 * Real.pi * (a : ℝ) / n - 2 * Real.pi * (b : ℝ) / n) / 2 =
          Real.pi * ((a : ℝ) - (b : ℝ)) / n := by ring
      rw [harg]
      rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
      · have h1 : -Real.pi < Real.pi * ((a : ℝ) - (b : ℝ)) / n := by
          have hb : ((b : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast b.isLt
          have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
          rw [lt_div_iff₀ hn_pos]
          nlinarith [Real.pi_pos]
        have h2 : Real.pi * ((a : ℝ) - (b : ℝ)) / n < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hlt) hn_pos
        exact (Real.sin_neg_of_neg_of_neg_pi_lt h2 h1).ne
      · have h1 : 0 < Real.pi * ((a : ℝ) - (b : ℝ)) / n :=
          div_pos (mul_pos Real.pi_pos hgt) hn_pos
        have h2 : Real.pi * ((a : ℝ) - (b : ℝ)) / n < Real.pi := by
          have ha : ((a : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast a.isLt
          have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
          rw [div_lt_iff₀ hn_pos]
          nlinarith [Real.pi_pos]
        exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
      (by exact_mod_cast mul_ne_zero (by norm_num) hsin_ne)) Complex.I_ne_zero
  have hz_inj : Function.Injective z := by
    intro a b h
    by_contra hab
    exact hz_diff_ne a b hab (sub_eq_zero.mpr h)
  let f : Fin n → Plane := fun k => c2e (z k)
  have hf_inj : Function.Injective f := c2e_inj.comp hz_inj
  let S : Finset Plane := Finset.univ.image f
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hratio : ∀ a b c : Fin n, a ≠ b → c ≠ b →
      (z c - z b) / (z a - z b) =
        ((Real.sin (Real.pi * ((c : ℝ) - (b : ℝ)) / n) /
          Real.sin (Real.pi * ((a : ℝ) - (b : ℝ)) / n) : ℝ) : ℂ) *
        Complex.exp (((Real.pi * ((c : ℝ) - (a : ℝ)) / n : ℝ) : ℂ) * Complex.I) := by
    intro a b c hab hcb
    have hnum := exp_sub_exp_eq (2 * Real.pi * (b : ℝ) / n) (2 * Real.pi * (c : ℝ) / n)
    have hden := exp_sub_exp_eq (2 * Real.pi * (b : ℝ) / n) (2 * Real.pi * (a : ℝ) / n)
    have hcb_s : (2 * Real.pi * (c : ℝ) / n - 2 * Real.pi * (b : ℝ) / n) / 2 =
        Real.pi * ((c : ℝ) - (b : ℝ)) / n := by ring
    have hab_s : (2 * Real.pi * (a : ℝ) / n - 2 * Real.pi * (b : ℝ) / n) / 2 =
        Real.pi * ((a : ℝ) - (b : ℝ)) / n := by ring
    rw [hcb_s] at hnum
    rw [hab_s] at hden
    have hd_ne : z a - z b ≠ 0 := hz_diff_ne a b hab
    dsimp only [z] at hd_ne ⊢
    rw [hnum, hden]
    have hsin_a : (Real.sin (Real.pi * ((a : ℝ) - (b : ℝ)) / n) : ℂ) ≠ 0 := by
      intro h0
      apply hd_ne
      rw [hden]
      have h0' : Real.sin (Real.pi * ((a : ℝ) - (b : ℝ)) / n) = 0 := by exact_mod_cast h0
      simp [h0']
    have hexp_sub :
        Complex.exp ((((2 * Real.pi * (b : ℝ) / n + 2 * Real.pi * (c : ℝ) / n) / 2 : ℝ) : ℂ) * Complex.I) /
        Complex.exp ((((2 * Real.pi * (b : ℝ) / n + 2 * Real.pi * (a : ℝ) / n) / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((Real.pi * ((c : ℝ) - (a : ℝ)) / n : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [← hexp_sub]
    push_cast
    have hexp_ne :
        Complex.exp ((((2 * Real.pi * (b : ℝ) / n + 2 * Real.pi * (a : ℝ) / n) / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      Complex.exp_ne_zero _
    field_simp [Complex.I_ne_zero, hsin_a, hexp_ne]
  have hge : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
      Real.pi / n ≤ EuclideanGeometry.angle (f a) (f b) (f c) := by
    intro a b c hab hbc hac
    dsimp only [f]
    rw [angle_c2e_eq_abs_arg (fun h => hab (hz_inj h)) (fun h => hbc.symm (hz_inj h))]
    rw [hratio a b c hab hbc.symm]
    set r : ℝ := Real.sin (Real.pi * ((c : ℝ) - (b : ℝ)) / n) /
      Real.sin (Real.pi * ((a : ℝ) - (b : ℝ)) / n)
    set δ : ℝ := Real.pi * ((c : ℝ) - (a : ℝ)) / n
    have hr_ne : r ≠ 0 := by
      intro h0
      have hzero : (z c - z b) / (z a - z b) = 0 := by
        rw [hratio a b c hab hbc.symm]
        change (r : ℂ) * _ = 0
        rw [h0]
        simp
      exact div_ne_zero (hz_diff_ne c b hbc.symm) (hz_diff_ne a b hab) hzero
    have hca_ge : (1 : ℝ) ≤ |(c : ℝ) - (a : ℝ)| := by
      rcases lt_or_gt_of_ne (fun h : (c : ℕ) = (a : ℕ) => hac (Fin.ext h.symm)) with h | h
      · have : ((c : ℕ) : ℝ) + 1 ≤ ((a : ℕ) : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]
        linarith
      · have : ((a : ℕ) : ℝ) + 1 ≤ ((c : ℕ) : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]
        linarith
    have hca_le : |(c : ℝ) - (a : ℝ)| ≤ (n : ℝ) - 1 := by
      have hc1 : ((c : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        have : (c : ℕ) + 1 ≤ n := c.isLt
        have : ((c : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have ha1 : ((a : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        have : (a : ℕ) + 1 ≤ n := a.isLt
        have : ((a : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
    have hδ_lo : Real.pi / n ≤ |δ| := by
      have : |δ| = Real.pi * |(c : ℝ) - (a : ℝ)| / n := by
        dsimp only [δ]
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn_pos]
      rw [this]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hn_pos.le
    have hδ_hi : |δ| ≤ Real.pi - Real.pi / n := by
      have : |δ| = Real.pi * |(c : ℝ) - (a : ℝ)| / n := by
        dsimp only [δ]
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn_pos]
      rw [this, show Real.pi - Real.pi / n = Real.pi * ((n : ℝ) - 1) / n by
        field_simp [hn_pos.ne']]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hca_le Real.pi_pos.le) hn_pos.le
    have hpi_div_pos : 0 < Real.pi / n := div_pos Real.pi_pos hn_pos
    rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
    · rcases le_or_gt 0 δ with hδ0 | hδ0
      · have hδ_abs : |δ| = δ := abs_of_nonneg hδ0
        have heq : (r : ℂ) * Complex.exp ((δ : ℂ) * Complex.I) =
            ((-r : ℝ) : ℂ) * (Complex.cos ((δ - Real.pi : ℝ) : ℂ) +
              Complex.sin ((δ - Real.pi : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_mul_I]
          have : (((δ - Real.pi : ℝ) : ℂ) * Complex.I) = (δ : ℂ) * Complex.I - Real.pi * Complex.I := by
            push_cast; ring
          rw [this, Complex.exp_sub, Complex.exp_pi_mul_I]
          push_cast; ring
        rw [heq, Complex.arg_mul_cos_add_sin_mul_I (neg_pos.mpr hr_neg) ⟨by linarith, by linarith⟩]
        rw [abs_of_neg (by linarith)]
        linarith
      · have hδ_abs : |δ| = -δ := abs_of_neg hδ0
        have heq : (r : ℂ) * Complex.exp ((δ : ℂ) * Complex.I) =
            ((-r : ℝ) : ℂ) * (Complex.cos ((δ + Real.pi : ℝ) : ℂ) +
              Complex.sin ((δ + Real.pi : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_mul_I]
          have : (((δ + Real.pi : ℝ) : ℂ) * Complex.I) = (δ : ℂ) * Complex.I + Real.pi * Complex.I := by
            push_cast; ring
          rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
          push_cast; ring
        rw [heq, Complex.arg_mul_cos_add_sin_mul_I (neg_pos.mpr hr_neg) ⟨by linarith, by linarith⟩]
        rw [abs_of_pos (by linarith)]
        linarith
    · rw [Complex.exp_mul_I]
      have hδ_mem : δ ∈ Set.Ioc (-Real.pi) Real.pi := by
        have := abs_le.mp hδ_hi
        exact ⟨by linarith, by linarith⟩
      rw [Complex.arg_mul_cos_add_sin_mul_I hr_pos hδ_mem]
      exact hδ_lo
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congr_arg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := fun h => by have := congr_arg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := fun h => by have := congr_arg Fin.val h; simp [i1, i2] at this
  have heq_pi_div_n : EuclideanGeometry.angle (f i0) (f i2) (f i1) = Real.pi / n := by
    dsimp only [f]
    rw [angle_c2e_eq_abs_arg (fun h => h02 (hz_inj h)) (fun h => h12 (hz_inj h))]
    rw [hratio i0 i2 i1 h02 h12]
    have hnum_s : Real.pi * ((i1 : ℝ) - (i2 : ℝ)) / n = -(Real.pi / n) := by
      simp [i1, i2]; ring
    have hden_s : Real.pi * ((i0 : ℝ) - (i2 : ℝ)) / n = -(2 * Real.pi / n) := by
      simp [i0, i2]; ring
    have hδ_s : Real.pi * ((i1 : ℝ) - (i0 : ℝ)) / n = Real.pi / n := by
      simp [i0, i1]
    rw [hnum_s, hden_s, hδ_s, Real.sin_neg, Real.sin_neg, neg_div_neg_eq, Complex.exp_mul_I]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hs1 : 0 < Real.sin (Real.pi / n) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
        (by rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos, hn3])
    have hs2 : 0 < Real.sin (2 * Real.pi / n) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith [Real.pi_pos]) hn_pos)
        (by rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos, hn3])
    have hmem : Real.pi / n ∈ Set.Ioc (-Real.pi) Real.pi := by
      have hpos := div_pos Real.pi_pos hn_pos
      have hlt : Real.pi / n < Real.pi := by
        rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos, hn3]
      exact ⟨by linarith, hlt.le⟩
    rw [Complex.arg_mul_cos_add_sin_mul_I (div_pos hs1 hs2) hmem,
      abs_of_pos (div_pos Real.pi_pos hn_pos)]
  refine ⟨S, hS_card, ?_⟩
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ?_
    · rintro _ ⟨a, _, b, _, c, _, _, _, _, rfl⟩
      exact EuclideanGeometry.angle_nonneg a b c
    · exact ⟨f i0, Finset.mem_image_of_mem f (Finset.mem_univ _),
             f i2, Finset.mem_image_of_mem f (Finset.mem_univ _),
             f i1, Finset.mem_image_of_mem f (Finset.mem_univ _),
             fun h => h02 (hf_inj h), fun h => h12.symm (hf_inj h),
             fun h => h01 (hf_inj h), heq_pi_div_n.symm⟩
  · refine le_csInf ?_ ?_
    · exact ⟨Real.pi / n, f i0, Finset.mem_image_of_mem f (Finset.mem_univ _),
             f i2, Finset.mem_image_of_mem f (Finset.mem_univ _),
             f i1, Finset.mem_image_of_mem f (Finset.mem_univ _),
             fun h => h02 (hf_inj h), fun h => h12.symm (hf_inj h),
             fun h => h01 (hf_inj h), heq_pi_div_n.symm⟩
    · rintro θ ⟨a, ha, b, hb, c, hc, hab, hbc, hac, rfl⟩
      rcases Finset.mem_image.mp ha with ⟨ia, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨ib, _, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨ic, _, rfl⟩
      exact hge ia ib ic (fun h => hab (congr_arg f h)) (fun h => hbc (congr_arg f h))
        (fun h => hac (congr_arg f h))

private def IsHullEdge (T : Finset ℂ) (u w : ℂ) : Prop :=
  u ∈ T ∧ w ∈ T ∧ u ≠ w ∧ ∀ z ∈ T, z ≠ u → z ≠ w → 0 < cross (w - u) (z - u)

private lemma hullEdge_unique_right {T : Finset ℂ} {v w₁ w₂ : ℂ}
    (h₁ : IsHullEdge T v w₁) (h₂ : IsHullEdge T v w₂) : w₁ = w₂ := by
  by_contra hne
  have c1 : 0 < cross (w₁ - v) (w₂ - v) := h₁.2.2.2 w₂ h₂.2.1 h₂.2.2.1.symm (Ne.symm hne)
  have c2 : 0 < cross (w₂ - v) (w₁ - v) := h₂.2.2.2 w₁ h₁.2.1 h₁.2.2.1.symm hne
  have hsum : cross (w₁ - v) (w₂ - v) + cross (w₂ - v) (w₁ - v) = 0 := by
    unfold cross; ring
  linarith

private lemma hullEdge_unique_left {T : Finset ℂ} {u₁ u₂ v : ℂ}
    (h₁ : IsHullEdge T u₁ v) (h₂ : IsHullEdge T u₂ v) : u₁ = u₂ := by
  by_contra hne
  have c1 : 0 < cross (v - u₁) (u₂ - u₁) := h₁.2.2.2 u₂ h₂.1 (Ne.symm hne) h₂.2.2.1
  have c2 : 0 < cross (v - u₂) (u₁ - u₂) := h₂.2.2.2 u₁ h₁.1 hne h₁.2.2.1
  have hsum : cross (v - u₁) (u₂ - u₁) + cross (v - u₂) (u₁ - u₂) = 0 := by
    unfold cross; simp; ring
  linarith

private lemma arg_mem_Ioc_half_pi_of_lex {z : ℂ}
    (h : 0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)) :
    -(Real.pi / 2) < z.arg ∧ z.arg ≤ Real.pi / 2 := by
  have hz : z ≠ 0 := by
    intro h0
    rcases h with hre | ⟨_, him⟩
    · simp [h0] at hre
    · simp [h0] at him
  rcases h with hre | ⟨hre0, him⟩
  · have hcos : 0 < Real.cos z.arg := by
      rw [Complex.cos_arg hz]
      exact div_pos hre (norm_pos_iff.mpr hz)
    refine ⟨?_, ?_⟩
    · by_contra hle
      have hle' : z.arg ≤ -(Real.pi / 2) := not_lt.mp hle
      have h1 : Real.cos z.arg ≤ 0 := by
        have hlt := Complex.neg_pi_lt_arg z
        rw [← neg_nonneg, ← Real.cos_add_pi]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      linarith
    · by_contra hgt
      have hgt' : Real.pi / 2 < z.arg := not_le.mp hgt
      have hle_pi := Complex.arg_le_pi z
      have h1 : Real.cos z.arg ≤ 0 := by
        rw [← neg_nonneg, ← Real.cos_sub_pi]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      linarith
  · have harg : z.arg = Real.pi / 2 := Complex.arg_eq_pi_div_two_iff.mpr ⟨hre0, him⟩
    rw [harg]
    exact ⟨by linarith [Real.pi_pos], le_rfl⟩

private lemma exists_hullEdge_from_lexMin {T : Finset ℂ} (hT : 3 ≤ T.card)
    (hnc : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → b ≠ c → a ≠ c →
      cross (a - b) (c - b) ≠ 0) :
    ∃ v₀ w₁ : ℂ, v₀ ∈ T ∧ IsHullEdge T v₀ w₁ ∧
      ∀ z ∈ T, z ≠ v₀ → -(Real.pi / 2) < (z - v₀).arg ∧ (z - v₀).arg ≤ Real.pi / 2 := by
  classical
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z₁, hz₁, hmin_re⟩ := Finset.exists_min_image T Complex.re hTne
  let T₀ : Finset ℂ := T.filter fun z => z.re = z₁.re
  have hT₀ne : T₀.Nonempty := ⟨z₁, Finset.mem_filter.mpr ⟨hz₁, rfl⟩⟩
  obtain ⟨v₀, hv₀_mem, hmin_im⟩ := Finset.exists_min_image T₀ Complex.im hT₀ne
  have hv₀ : v₀ ∈ T := (Finset.mem_filter.mp hv₀_mem).1
  have hv₀_re : v₀.re = z₁.re := (Finset.mem_filter.mp hv₀_mem).2
  have hlex : ∀ z ∈ T, z ≠ v₀ → -(Real.pi / 2) < (z - v₀).arg ∧ (z - v₀).arg ≤ Real.pi / 2 := by
    intro z hz hzne
    apply arg_mem_Ioc_half_pi_of_lex
    have hre_le : v₀.re ≤ z.re := by rw [hv₀_re]; exact hmin_re z hz
    rcases lt_or_eq_of_le hre_le with hlt | heq
    · left; simp; linarith
    · right
      have hzT₀ : z ∈ T₀ := Finset.mem_filter.mpr ⟨hz, by rw [← heq, hv₀_re]⟩
      have him_le : v₀.im ≤ z.im := hmin_im z hzT₀
      have him_lt : v₀.im < z.im := lt_of_le_of_ne him_le fun him_eq =>
        hzne (Complex.ext heq.symm him_eq.symm)
      exact ⟨by simp; linarith, by simp; linarith⟩
  have herase_ne : (T.erase v₀).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hv₀]
    omega
  obtain ⟨w₁, hw₁_mem, hw₁_min⟩ :=
    Finset.exists_min_image (T.erase v₀) (fun z => (z - v₀).arg) herase_ne
  have hw₁_ne : w₁ ≠ v₀ := (Finset.mem_erase.mp hw₁_mem).1
  have hw₁ : w₁ ∈ T := (Finset.mem_erase.mp hw₁_mem).2
  refine ⟨v₀, w₁, hv₀, ⟨hv₀, hw₁, hw₁_ne.symm, ?_⟩, hlex⟩
  intro z hz hzv hzw
  have h1 := hlex w₁ hw₁ hw₁_ne
  have h2 := hlex z hz hzv
  have hle : (w₁ - v₀).arg ≤ (z - v₀).arg := hw₁_min z (Finset.mem_erase.mpr ⟨hzv, hz⟩)
  have hdiv : ((z - v₀) / (w₁ - v₀)).arg = (z - v₀).arg - (w₁ - v₀).arg := by
    have := arg_div_eq_sub (sub_ne_zero.mpr hw₁_ne) (sub_ne_zero.mpr hzv) one_ne_zero
      (by simp only [div_one]; linarith) (by simp only [div_one]; linarith)
    simpa only [div_one] using this
  have hlt : (w₁ - v₀).arg < (z - v₀).arg := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have hc := hnc w₁ hw₁ v₀ hv₀ z hz hw₁_ne hzv.symm (Ne.symm hzw)
    rw [(dot_and_cross_polar (sub_ne_zero.mpr hw₁_ne)).2, hdiv, heq, sub_self, Real.sin_zero,
      mul_zero] at hc
    exact hc rfl
  exact (cross_pos_iff_arg_Ioo (sub_ne_zero.mpr hw₁_ne) (sub_ne_zero.mpr hzv)).mpr
    ⟨by rw [hdiv]; linarith, by rw [hdiv]; linarith⟩

private lemma exists_next_hullEdge {T : Finset ℂ} (hT : 3 ≤ T.card)
    (hnc : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → b ≠ c → a ≠ c →
      cross (a - b) (c - b) ≠ 0)
    {u v : ℂ} (huv : IsHullEdge T u v) :
    ∃ w : ℂ, IsHullEdge T v w := by
  classical
  have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.2.2.1.symm
  let α : ℂ → ℝ := fun z => ((z - v) / (v - u)).arg
  have hα_u : α u = Real.pi := by
    dsimp only [α]
    have : (u - v) / (v - u) = -1 := by
      have : u - v = -(v - u) := by ring
      rw [this, neg_div, div_self hvu_ne]
    rw [this, Complex.arg_neg_one]
  have hα_pos : ∀ z ∈ T, z ≠ u → z ≠ v → 0 < α z ∧ α z < Real.pi := by
    intro z hz hzu hzv
    have hcr : 0 < cross (v - u) (z - v) := by
      have heq : cross (v - u) (z - v) = cross (v - u) (z - u) := by unfold cross; simp; ring
      rw [heq]
      exact huv.2.2.2 z hz hzu hzv
    exact (cross_pos_iff_arg_Ioo hvu_ne (sub_ne_zero.mpr hzv)).mp hcr
  have herase_ne : (T.erase v).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem huv.2.1]
    omega
  obtain ⟨w, hw_mem, hw_min⟩ := Finset.exists_min_image (T.erase v) α herase_ne
  have hw_ne_v : w ≠ v := (Finset.mem_erase.mp hw_mem).1
  have hwT : w ∈ T := (Finset.mem_erase.mp hw_mem).2
  have hthird : ∃ z₀ ∈ T, z₀ ≠ u ∧ z₀ ≠ v := by
    have hcard : 0 < ((T.erase v).erase u).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.2.2.1, huv.1⟩),
        Finset.card_erase_of_mem huv.2.1]
      omega
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hcard
    exact ⟨z₀, (Finset.mem_erase.mp (Finset.mem_erase.mp hz₀).2).2,
      (Finset.mem_erase.mp hz₀).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hz₀).2).1⟩
  obtain ⟨z₀, hz₀T, hz₀u, hz₀v⟩ := hthird
  have hw_lt_pi : α w < Real.pi :=
    lt_of_le_of_lt (hw_min z₀ (Finset.mem_erase.mpr ⟨hz₀v, hz₀T⟩)) (hα_pos z₀ hz₀T hz₀u hz₀v).2
  have hw_ne_u : w ≠ u := fun h => by rw [h, hα_u] at hw_lt_pi; linarith
  have hw_pos : 0 < α w := (hα_pos w hwT hw_ne_u hw_ne_v).1
  refine ⟨w, huv.2.1, hwT, hw_ne_v.symm, ?_⟩
  intro z hz hzv hzw
  have hαz_le_pi : α z ≤ Real.pi := Complex.arg_le_pi _
  have hle : α w ≤ α z := hw_min z (Finset.mem_erase.mpr ⟨hzv, hz⟩)
  have hdiv : ((z - v) / (w - v)).arg = α z - α w :=
    arg_div_eq_sub (sub_ne_zero.mpr hw_ne_v) (sub_ne_zero.mpr hzv) hvu_ne
      (by linarith) (by linarith)
  have hlt : α w < α z := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have hc := hnc w hwT v huv.2.1 z hz hw_ne_v hzv.symm (Ne.symm hzw)
    rw [(dot_and_cross_polar (sub_ne_zero.mpr hw_ne_v)).2, hdiv, heq, sub_self, Real.sin_zero,
      mul_zero] at hc
    exact hc rfl
  exact (cross_pos_iff_arg_Ioo (sub_ne_zero.mpr hw_ne_v) (sub_ne_zero.mpr hzv)).mpr
    ⟨by rw [hdiv]; linarith, by rw [hdiv]; linarith⟩

private lemma sum_range_sub_self (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (f (i + 1) - f i) = f k - f 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma hull_analysis (n : ℕ) (hn : 3 ≤ n) (S : Finset Plane) (hS : S.card = n)
    (hpos : 0 < smallestAngle S) :
    smallestAngle S ≤ Real.pi / n ∧
      (smallestAngle S = Real.pi / n → IsRegularPolygon n S) := by
  classical
  set θ : ℝ := smallestAngle S
  have hle_ang : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
      θ ≤ EuclideanGeometry.angle a b c := by
    intro a ha b hb c hc hab hbc hac
    exact csInf_le ⟨0, by rintro _ ⟨x, _, y, _, z, _, _, _, _, rfl⟩; exact EuclideanGeometry.angle_nonneg x y z⟩
      ⟨a, ha, b, hb, c, hc, hab, hbc, hac, rfl⟩
  let T : Finset ℂ := S.image e2c
  have hT_card : T.card = n := by
    rw [Finset.card_image_of_injective S e2c_inj, hS]
  have hle_c2e : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → b ≠ c → a ≠ c →
      θ ≤ EuclideanGeometry.angle (c2e a) (c2e b) (c2e c) := by
    intro a ha b hb c hc hab hbc hac
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
    rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
    rw [c2e_e2c, c2e_e2c, c2e_e2c]
    exact hle_ang a' ha' b' hb' c' hc'
      (fun h => hab (congr_arg e2c h)) (fun h => hbc (congr_arg e2c h))
      (fun h => hac (congr_arg e2c h))
  have hnc : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → b ≠ c → a ≠ c →
      cross (a - b) (c - b) ≠ 0 := by
    intro a ha b hb c hc hab hbc hac
    have h1 := hle_c2e a ha b hb c hc hab hbc hac
    have h2 := hle_c2e b hb c hc a ha hbc hac.symm hab.symm
    have h3 := hle_c2e c hc a ha b hb hac.symm hab hbc.symm
    have hne_ba : c2e b ≠ c2e a := fun h => hab (c2e_inj h).symm
    have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (c2e c) hne_ba
    have hlt_pi : EuclideanGeometry.angle (c2e a) (c2e b) (c2e c) < Real.pi := by linarith
    have hsin_pos : 0 < Real.sin (EuclideanGeometry.angle (c2e a) (c2e b) (c2e c)) :=
      Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hpos h1) hlt_pi
    rw [angle_c2e_eq_abs_arg hab hbc.symm, sin_abs_arg_eq_abs_sin_arg] at hsin_pos
    have hu : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hv : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
    rw [(dot_and_cross_polar hu).2]
    have hsin_ne : Real.sin ((c - b) / (a - b)).arg ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hsin_pos; linarith
    exact mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)) hsin_ne
  obtain ⟨v₀, w₁, hv₀T, hvw₁, hlex⟩ := exists_hullEdge_from_lexMin (by omega) hnc
  let step : ℂ → ℂ := fun v =>
    if h : ∃ w, IsHullEdge T v w then Classical.choose h else v
  let seq : ℕ → ℂ := fun k => step^[k] v₀
  have hstep_edge : ∀ u v : ℂ, IsHullEdge T u v → IsHullEdge T v (step v) := by
    intro u v huv
    have hex : ∃ w, IsHullEdge T v w := exists_next_hullEdge (by omega) hnc huv
    dsimp only [step]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hseq_edge : ∀ k : ℕ, IsHullEdge T (seq k) (seq (k + 1)) := by
    intro k
    induction k with
    | zero =>
      dsimp only [seq]
      rw [Function.iterate_zero_apply, Function.iterate_one]
      have hex : ∃ w, IsHullEdge T v₀ w := ⟨w₁, hvw₁⟩
      dsimp only [step]
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    | succ k ih =>
      dsimp only [seq] at ih ⊢
      rw [Function.iterate_succ_apply' step (k + 1) v₀]
      exact hstep_edge (step^[k] v₀) (step^[k + 1] v₀) ih
  have hseq_mem : ∀ k : ℕ, seq k ∈ T := fun k => (hseq_edge k).1
  have hseq_back : ∀ i j : ℕ, seq (i + 1) = seq (j + 1) → seq i = seq j := by
    intro i j heq
    have h1 := hseq_edge i
    have h2 := hseq_edge j
    rw [heq] at h1
    exact hullEdge_unique_left h1 h2
  have hseq_shift : ∀ d i j : ℕ, seq (i + d) = seq (j + d) → seq i = seq j := by
    intro d
    induction d with
    | zero => intro i j h; simpa using h
    | succ d ih =>
      intro i j h
      exact ih i j (hseq_back (i + d) (j + d) h)
  have hex_return : ∃ k : ℕ, 0 < k ∧ seq k = v₀ := by
    let g : Fin (n + 1) → T := fun i => ⟨seq i.val, hseq_mem i.val⟩
    have hcard_lt : Fintype.card T < Fintype.card (Fin (n + 1)) := by
      rw [Fintype.card_coe, hT_card, Fintype.card_fin]
      omega
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
    have heq' : seq a.val = seq b.val := congr_arg Subtype.val heq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · refine ⟨b.val - a.val, by omega, ?_⟩
      have := hseq_shift a.val (b.val - a.val) 0
        (by rw [Nat.sub_add_cancel hlt.le, zero_add]; exact heq'.symm)
      simpa [seq] using this
    · refine ⟨a.val - b.val, by omega, ?_⟩
      have := hseq_shift b.val (a.val - b.val) 0
        (by rw [Nat.sub_add_cancel hgt.le, zero_add]; exact heq')
      simpa [seq] using this
  let m : ℕ := Nat.find hex_return
  have hm_pos : 0 < m := (Nat.find_spec hex_return).1
  have hm_eq : seq m = v₀ := (Nat.find_spec hex_return).2
  have hm_min : ∀ k : ℕ, 0 < k → k < m → seq k ≠ v₀ := by
    intro k hk hlt heq
    exact Nat.find_min hex_return hlt ⟨hk, heq⟩
  have hseq_inj_m : ∀ i j : ℕ, i < m → j < m → seq i = seq j → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hseq_shift i (j - i) 0
        (by rw [Nat.sub_add_cancel hlt.le, zero_add]; exact heq.symm)
      exact hm_min (j - i) (by omega) (by omega) (by simpa [seq] using this)
    · have := hseq_shift j (i - j) 0
        (by rw [Nat.sub_add_cancel hgt.le, zero_add]; exact heq)
      exact hm_min (i - j) (by omega) (by omega) (by simpa [seq] using this)
  have hm_le_n : m ≤ n := by
    have hinj : Function.Injective (fun i : Fin m => (⟨seq i.val, hseq_mem i.val⟩ : T)) := by
      intro a b h
      exact Fin.ext (hseq_inj_m a.val b.val a.isLt b.isLt (congr_arg Subtype.val h))
    have := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_coe, hT_card] using this
  have hm_ge_3 : 3 ≤ m := by
    by_contra hlt
    have hle2 : m ≤ 2 := by omega
    have hm_ne_1 : m ≠ 1 := by
      intro h1
      have h01 := (hseq_edge 0).2.2.1
      rw [show seq 1 = v₀ by simpa [h1] using hm_eq] at h01
      exact h01 rfl
    have hm2 : m = 2 := by omega
    have he0 := hseq_edge 0
    have he1 := hseq_edge 1
    have h20 : seq 2 = seq 0 := by simpa [hm2, seq] using hm_eq
    rw [h20] at he1
    have hcard : 0 < ((T.erase (seq 0)).erase (seq 1)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he0.2.2.1.symm, he0.2.1⟩),
        Finset.card_erase_of_mem he0.1]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard
    have hz1 : z ≠ seq 1 := (Finset.mem_erase.mp hz).1
    have hz0 : z ≠ seq 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzT : z ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    have c1 : 0 < cross (seq 1 - seq 0) (z - seq 0) := he0.2.2.2 z hzT hz0 hz1
    have c2 : 0 < cross (seq 0 - seq 1) (z - seq 1) := he1.2.2.2 z hzT hz1 hz0
    have hsum : cross (seq 1 - seq 0) (z - seq 0) + cross (seq 0 - seq 1) (z - seq 1) = 0 := by
      unfold cross; simp; ring
    linarith
  have hseq_per : ∀ k : ℕ, seq (k + m) = seq k := by
    intro k
    induction k with
    | zero => simpa [seq] using hm_eq
    | succ k ih =>
      have h1 := hseq_edge (k + m)
      have h2 := hseq_edge k
      rw [ih] at h1
      rw [show k + 1 + m = k + m + 1 by omega]
      exact hullEdge_unique_right h1 h2
  -- Interior angle at hull vertex `i`
  let intAng : ℕ → ℝ := fun i =>
    EuclideanGeometry.angle (c2e (seq (i + 1))) (c2e (seq i)) (c2e (seq (i + m - 1)))
  -- Step 1: Triangulation from `v₀` gives `∑_{i < m} intAng i = (m - 2) * π`
  have harg_mono : ∀ k : ℕ, 1 ≤ k → k + 1 < m →
      (seq k - v₀).arg < (seq (k + 1) - v₀).arg := by
    intro k hk1 hk2
    have hk0 : seq k ≠ v₀ := hm_min k (by omega) (by omega)
    have hk10 : seq (k + 1) ≠ v₀ := hm_min (k + 1) (by omega) hk2
    have h1 := hlex (seq k) (hseq_mem k) hk0
    have h2 := hlex (seq (k + 1)) (hseq_mem (k + 1)) hk10
    have hcr : 0 < cross (seq k - v₀) (seq (k + 1) - v₀) := by
      have heq : cross (seq k - v₀) (seq (k + 1) - v₀) =
          cross (seq (k + 1) - seq k) (v₀ - seq k) := by unfold cross; simp; ring
      rw [heq]
      exact (hseq_edge k).2.2.2 v₀ hv₀T hk0.symm hk10.symm
    have hdiv : ((seq (k + 1) - v₀) / (seq k - v₀)).arg =
        (seq (k + 1) - v₀).arg - (seq k - v₀).arg := by
      have := arg_div_eq_sub (sub_ne_zero.mpr hk0) (sub_ne_zero.mpr hk10) one_ne_zero
        (by simp only [div_one]; linarith) (by simp only [div_one]; linarith)
      simpa only [div_one] using this
    have hpos_arg := ((cross_pos_iff_arg_Ioo (sub_ne_zero.mpr hk0) (sub_ne_zero.mpr hk10)).mp hcr).1
    rw [hdiv] at hpos_arg
    linarith
  have harg_le_of_le : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b < m →
      (seq a - v₀).arg ≤ (seq b - v₀).arg := by
    intro a b ha hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hak ih =>
      exact le_trans (ih (by omega)) (harg_mono k (by omega) hb).le
  have hsum_v0 : ∑ k ∈ Finset.range (m - 2),
      EuclideanGeometry.angle (c2e (seq (k + 1))) (c2e v₀) (c2e (seq (k + 2))) = intAng 0 := by
    have hterm : ∀ k ∈ Finset.range (m - 2),
        EuclideanGeometry.angle (c2e (seq (k + 1))) (c2e v₀) (c2e (seq (k + 2))) =
          (seq (k + 2) - v₀).arg - (seq (k + 1) - v₀).arg := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hne1 : seq (k + 1) ≠ v₀ := hm_min (k + 1) (by omega) (by omega)
      have hne2 : seq (k + 2) ≠ v₀ := hm_min (k + 2) (by omega) (by omega)
      have h1 := hlex (seq (k + 1)) (hseq_mem (k + 1)) hne1
      have h2 := hlex (seq (k + 2)) (hseq_mem (k + 2)) hne2
      have hlt := harg_mono (k + 1) (by omega) (by omega)
      have hdiv : ((seq (k + 2) - v₀) / (seq (k + 1) - v₀)).arg =
          (seq (k + 2) - v₀).arg - (seq (k + 1) - v₀).arg := by
        have := arg_div_eq_sub (sub_ne_zero.mpr hne1) (sub_ne_zero.mpr hne2) one_ne_zero
          (by simp only [div_one]; linarith) (by simp only [div_one]; linarith)
        simpa only [div_one] using this
      rw [angle_c2e_eq_abs_arg hne1 hne2, hdiv, abs_of_pos (by linarith)]
    rw [Finset.sum_congr rfl hterm]
    rw [sum_range_sub_self (fun i => (seq (i + 1) - v₀).arg) (m - 2)]
    rw [show m - 2 + 1 = m - 1 by omega, show 0 + 1 = 1 by omega]
    dsimp only [intAng]
    rw [show 0 + 1 = 1 by omega, show 0 + m - 1 = m - 1 by omega]
    have hne1 : seq 1 ≠ v₀ := hm_min 1 (by omega) (by omega)
    have hneM : seq (m - 1) ≠ v₀ := hm_min (m - 1) (by omega) (by omega)
    have h1 := hlex (seq 1) (hseq_mem 1) hne1
    have hM := hlex (seq (m - 1)) (hseq_mem (m - 1)) hneM
    have hleM := harg_le_of_le 1 (m - 1) (by omega) (by omega) (by omega)
    have hdiv : ((seq (m - 1) - v₀) / (seq 1 - v₀)).arg =
        (seq (m - 1) - v₀).arg - (seq 1 - v₀).arg := by
      have := arg_div_eq_sub (sub_ne_zero.mpr hne1) (sub_ne_zero.mpr hneM) one_ne_zero
        (by simp only [div_one]; linarith) (by simp only [div_one]; linarith)
      simpa only [div_one] using this
    change (seq (m - 1) - v₀).arg - (seq 1 - v₀).arg =
      EuclideanGeometry.angle (c2e (seq 1)) (c2e v₀) (c2e (seq (m - 1)))
    rw [angle_c2e_eq_abs_arg hne1 hneM, hdiv, abs_of_nonneg (by linarith)]
  have hsplit_vk : ∀ k : ℕ, 2 ≤ k → k + 1 < m →
      EuclideanGeometry.angle (c2e (seq (k + 1))) (c2e (seq k)) (c2e v₀) +
        EuclideanGeometry.angle (c2e v₀) (c2e (seq k)) (c2e (seq (k - 1))) = intAng k := by
    intro k hk2 hkm
    have hk_ne_0 : seq k ≠ v₀ := hm_min k (by omega) (by omega)
    have hkm1_ne_0 : seq (k - 1) ≠ v₀ := hm_min (k - 1) (by omega) (by omega)
    have hk1_ne_0 : seq (k + 1) ≠ v₀ := hm_min (k + 1) (by omega) hkm
    have hkm1_eq : seq (k + m - 1) = seq (k - 1) := by
      have : k + m - 1 = (k - 1) + m := by omega
      rw [this, hseq_per]
    have hed_k := hseq_edge k
    have hed_km1 : IsHullEdge T (seq (k - 1)) (seq k) := by
      have := hseq_edge (k - 1)
      rwa [show k - 1 + 1 = k by omega] at this
    have hd_ne : seq (k + 1) - seq k ≠ 0 := sub_ne_zero.mpr hed_k.2.2.1.symm
    have hv0_ne : v₀ - seq k ≠ 0 := sub_ne_zero.mpr hk_ne_0.symm
    have hkm1_ne : seq (k - 1) - seq k ≠ 0 := sub_ne_zero.mpr hed_km1.2.2.1
    have hα0 : 0 < ((v₀ - seq k) / (seq (k + 1) - seq k)).arg ∧
        ((v₀ - seq k) / (seq (k + 1) - seq k)).arg < Real.pi :=
      (cross_pos_iff_arg_Ioo hd_ne hv0_ne).mp
        (hed_k.2.2.2 v₀ hv₀T hk_ne_0.symm hk1_ne_0.symm)
    have hαp : 0 < ((seq (k - 1) - seq k) / (seq (k + 1) - seq k)).arg ∧
        ((seq (k - 1) - seq k) / (seq (k + 1) - seq k)).arg < Real.pi := by
      have hne_kp : seq (k - 1) ≠ seq (k + 1) := fun h => by
        have := hseq_inj_m (k - 1) (k + 1) (by omega) hkm h
        omega
      exact (cross_pos_iff_arg_Ioo hd_ne hkm1_ne).mp
        (hed_k.2.2.2 (seq (k - 1)) (hseq_mem (k - 1)) hed_km1.2.2.1 hne_kp)
    have hcr_0p : 0 < cross (v₀ - seq k) (seq (k - 1) - seq k) := by
      have heq : cross (v₀ - seq k) (seq (k - 1) - seq k) =
          cross (seq k - seq (k - 1)) (v₀ - seq (k - 1)) := by unfold cross; simp; ring
      rw [heq]
      exact hed_km1.2.2.2 v₀ hv₀T hkm1_ne_0.symm hk_ne_0.symm
    have hdiv_0p : ((seq (k - 1) - seq k) / (v₀ - seq k)).arg =
        ((seq (k - 1) - seq k) / (seq (k + 1) - seq k)).arg -
        ((v₀ - seq k) / (seq (k + 1) - seq k)).arg :=
      arg_div_eq_sub hv0_ne hkm1_ne hd_ne (by linarith) (by linarith)
    have hpos_0p := ((cross_pos_iff_arg_Ioo hv0_ne hkm1_ne).mp hcr_0p).1
    dsimp only [intAng]
    rw [hkm1_eq]
    rw [angle_c2e_eq_abs_arg hed_k.2.2.1.symm hk_ne_0.symm,
      angle_c2e_eq_abs_arg hk_ne_0.symm hed_km1.2.2.1,
      angle_c2e_eq_abs_arg hed_k.2.2.1.symm hed_km1.2.2.1]
    rw [abs_of_pos hα0.1, abs_of_pos hpos_0p, hdiv_0p, abs_of_pos hαp.1]
    ring
  have hsum_intAng : ∑ i ∈ Finset.range m, intAng i = ((m - 2 : ℕ) : ℝ) * Real.pi := by
    have htri : ∑ k ∈ Finset.range (m - 2),
        (EuclideanGeometry.angle (c2e (seq (k + 1))) (c2e v₀) (c2e (seq (k + 2))) +
         EuclideanGeometry.angle (c2e (seq (k + 2))) (c2e (seq (k + 1))) (c2e v₀) +
         EuclideanGeometry.angle (c2e v₀) (c2e (seq (k + 2))) (c2e (seq (k + 1)))) =
        ((m - 2 : ℕ) : ℝ) * Real.pi := by
      have hpi : ∀ k ∈ Finset.range (m - 2),
          EuclideanGeometry.angle (c2e (seq (k + 1))) (c2e v₀) (c2e (seq (k + 2))) +
          EuclideanGeometry.angle (c2e (seq (k + 2))) (c2e (seq (k + 1))) (c2e v₀) +
          EuclideanGeometry.angle (c2e v₀) (c2e (seq (k + 2))) (c2e (seq (k + 1))) = Real.pi := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hne : c2e (seq (k + 1)) ≠ c2e v₀ :=
          fun h => hm_min (k + 1) (by omega) (by omega) (c2e_inj h)
        have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (c2e (seq (k + 2))) hne
        rw [EuclideanGeometry.angle_comm (c2e v₀) (c2e (seq (k + 1))) (c2e (seq (k + 2))),
          EuclideanGeometry.angle_comm (c2e (seq (k + 1))) (c2e (seq (k + 2))) (c2e v₀),
          EuclideanGeometry.angle_comm (c2e (seq (k + 2))) (c2e v₀) (c2e (seq (k + 1)))] at h
        linarith
      rw [Finset.sum_congr rfl hpi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_v0] at htri
    -- Combine the two remaining sums into `∑_{i=1}^{m-1} intAng i`
    have hsplit_range : ∑ i ∈ Finset.range m, intAng i =
        intAng 0 + intAng 1 +
          (∑ k ∈ Finset.range (m - 3), intAng (k + 2)) + intAng (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [Finset.sum_range_succ, show m - 1 = (m - 2) + 1 by omega, Finset.sum_range_succ',
        show m - 2 = (m - 3) + 1 by omega, Finset.sum_range_succ']
      simp only [Nat.add_assoc, zero_add]
      ring
    have hA : ∑ k ∈ Finset.range (m - 2),
        EuclideanGeometry.angle (c2e (seq (k + 2))) (c2e (seq (k + 1))) (c2e v₀) =
        intAng 1 + ∑ k ∈ Finset.range (m - 3),
          EuclideanGeometry.angle (c2e (seq (k + 3))) (c2e (seq (k + 2))) (c2e v₀) := by
      rw [show m - 2 = (m - 3) + 1 by omega, Finset.sum_range_succ']
      have h1 : EuclideanGeometry.angle (c2e (seq (0 + 2))) (c2e (seq (0 + 1))) (c2e v₀) =
          intAng 1 := by
        dsimp only [intAng]
        simp only [zero_add]
        rw [show 1 + 1 = 2 by omega, show 1 + m - 1 = m by omega, hm_eq]
      rw [h1, add_comm]
    have hB : ∑ k ∈ Finset.range (m - 2),
        EuclideanGeometry.angle (c2e v₀) (c2e (seq (k + 2))) (c2e (seq (k + 1))) =
        (∑ k ∈ Finset.range (m - 3),
          EuclideanGeometry.angle (c2e v₀) (c2e (seq (k + 2))) (c2e (seq (k + 1)))) +
          intAng (m - 1) := by
      rw [show m - 2 = (m - 3) + 1 by omega, Finset.sum_range_succ]
      congr 1
      dsimp only [intAng]
      have h1 : m - 3 + 2 = m - 1 := by omega
      have h2 : m - 3 + 1 = m - 2 := by omega
      have h3 : m - 1 + 1 = m := by omega
      have h4 : seq (m - 1 + m - 1) = seq (m - 2) := by
        rw [show m - 1 + m - 1 = (m - 2) + m by omega, hseq_per]
      rw [h1, h2, h3, hm_eq, h4]
    have hmid : ∑ k ∈ Finset.range (m - 3), intAng (k + 2) =
        (∑ k ∈ Finset.range (m - 3),
          EuclideanGeometry.angle (c2e (seq (k + 3))) (c2e (seq (k + 2))) (c2e v₀)) +
        (∑ k ∈ Finset.range (m - 3),
          EuclideanGeometry.angle (c2e v₀) (c2e (seq (k + 2))) (c2e (seq (k + 1)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      exact (hsplit_vk (k + 2) (by omega) (by omega)).symm
    rw [hsplit_range, hmid]
    rw [hA, hB] at htri
    linarith
  -- Step 2: At every hull vertex `i`, `(n - 2) * θ ≤ intAng i`
  have hint_ge : ∀ i : ℕ, ((n - 2 : ℕ) : ℝ) * θ ≤ intAng i := by
    intro i
    let u := seq (i + m - 1)
    let v := seq i
    let w := seq (i + 1)
    have hvw : IsHullEdge T v w := hseq_edge i
    have huv : IsHullEdge T u v := by
      have := hseq_edge (i + m - 1)
      have hstep_m : i + m - 1 + 1 = i + m := by omega
      rw [hstep_m, hseq_per] at this
      exact this
    have hd_ne : w - v ≠ 0 := sub_ne_zero.mpr hvw.2.2.1.symm
    have huv_ne : u - v ≠ 0 := sub_ne_zero.mpr huv.2.2.1
    have huw_ne : u ≠ w := by
      intro h
      have h1 : seq (i + m - 1) = seq (i + 1) := h
      have h2 := hseq_shift (i + 1) (m - 2) 0
        (by rw [show m - 2 + (i + 1) = i + m - 1 by omega, zero_add]; exact h1)
      exact hm_min (m - 2) (by omega) (by omega) (by simpa [seq] using h2)
    let α : ℂ → ℝ := fun z => ((z - v) / (w - v)).arg
    have hα_w : α w = 0 := by
      dsimp only [α]
      rw [div_self hd_ne, Complex.arg_one]
    have hα_u_Ioo : 0 < α u ∧ α u < Real.pi :=
      (cross_pos_iff_arg_Ioo hd_ne huv_ne).mp (hvw.2.2.2 u huv.1 huv.2.2.1 huw_ne)
    have hα_u_eq : α u = intAng i := by
      dsimp only [intAng, u, v, w, α]
      rw [angle_c2e_eq_abs_arg hvw.2.2.1.symm huv.2.2.1, abs_of_pos hα_u_Ioo.1]
    have hα_range : ∀ z ∈ T.erase v, 0 ≤ α z ∧ α z ≤ α u := by
      intro z hz
      have hzv : z ≠ v := (Finset.mem_erase.mp hz).1
      have hzT : z ∈ T := (Finset.mem_erase.mp hz).2
      by_cases hzw : z = w
      · rw [hzw, hα_w]; exact ⟨le_rfl, hα_u_Ioo.1.le⟩
      · by_cases hzu : z = u
        · rw [hzu]; exact ⟨hα_u_Ioo.1.le, le_rfl⟩
        · have h1 := (cross_pos_iff_arg_Ioo hd_ne (sub_ne_zero.mpr hzv)).mp
            (hvw.2.2.2 z hzT hzv hzw)
          have hcr2 : 0 < cross (z - v) (u - v) := by
            have heq : cross (z - v) (u - v) = cross (v - u) (z - u) := by
              unfold cross; simp; ring
            rw [heq]
            exact huv.2.2.2 z hzT hzu hzv
          have hdiv : ((u - v) / (z - v)).arg = α u - α z :=
            arg_div_eq_sub (sub_ne_zero.mpr hzv) huv_ne hd_ne (by linarith) (by linarith)
          have h2 := ((cross_pos_iff_arg_Ioo (sub_ne_zero.mpr hzv) huv_ne).mp hcr2).1
          rw [hdiv] at h2
          exact ⟨h1.1.le, by linarith⟩
    have hα_inj : Set.InjOn α (T.erase v : Set ℂ) := by
      intro z₁ hz₁ z₂ hz₂ heq
      by_contra hne
      have hz₁' : z₁ ∈ T.erase v := hz₁
      have hz₂' : z₂ ∈ T.erase v := hz₂
      have hr1 := hα_range z₁ hz₁'
      have hr2 := hα_range z₂ hz₂'
      have hzv1 : z₁ ≠ v := (Finset.mem_erase.mp hz₁').1
      have hzv2 : z₂ ≠ v := (Finset.mem_erase.mp hz₂').1
      have hdiv : ((z₂ - v) / (z₁ - v)).arg = α z₂ - α z₁ :=
        arg_div_eq_sub (sub_ne_zero.mpr hzv1) (sub_ne_zero.mpr hzv2) hd_ne
          (by linarith) (by linarith)
      have hc := hnc z₁ (Finset.mem_erase.mp hz₁').2 v hvw.1 z₂ (Finset.mem_erase.mp hz₂').2
        hzv1 hzv2.symm hne
      rw [(dot_and_cross_polar (sub_ne_zero.mpr hzv1)).2, hdiv, heq, sub_self, Real.sin_zero,
        mul_zero] at hc
      exact hc rfl
    let A : Finset ℝ := (T.erase v).image α
    have hA_card : A.card = n - 1 := by
      rw [Finset.card_image_of_injOn hα_inj, Finset.card_erase_of_mem hvw.1, hT_card]
    let emb : Fin (n - 1) ↪o ℝ := A.orderEmbOfFin hA_card
    have h0_mem : (0 : ℝ) ∈ A := by
      rw [← hα_w]
      exact Finset.mem_image_of_mem α (Finset.mem_erase.mpr ⟨hvw.2.2.1.symm, hvw.2.1⟩)
    have hαu_mem : α u ∈ A :=
      Finset.mem_image_of_mem α (Finset.mem_erase.mpr ⟨huv.2.2.1, huv.1⟩)
    have hemb_0 : emb ⟨0, by omega⟩ = 0 := by
      have hge0 : 0 ≤ emb ⟨0, by omega⟩ := by
        rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem A hA_card ⟨0, by omega⟩) with
          ⟨z, hz, hzeq⟩
        rw [← hzeq]; exact (hα_range z hz).1
      have hle0 : emb ⟨0, by omega⟩ ≤ 0 := by
        have hmem : (0 : ℝ) ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact h0_mem
        rcases hmem with ⟨j, hj⟩
        rw [← hj]
        exact emb.monotone (show (⟨0, by omega⟩ : Fin (n - 1)) ≤ j by change 0 ≤ j.val; omega)
      linarith
    have hemb_last : emb ⟨n - 2, by omega⟩ = α u := by
      have hle_u : emb ⟨n - 2, by omega⟩ ≤ α u := by
        rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem A hA_card ⟨n - 2, by omega⟩) with
          ⟨z, hz, hzeq⟩
        rw [← hzeq]; exact (hα_range z hz).2
      have hge_u : α u ≤ emb ⟨n - 2, by omega⟩ := by
        have hmem : α u ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact hαu_mem
        rcases hmem with ⟨j, hj⟩
        rw [← hj]
        exact emb.monotone (show j ≤ ⟨n - 2, by omega⟩ by change j.val ≤ n - 2; omega)
      linarith
    let f_val : ℕ → ℝ := fun k => if hk : k < n - 1 then emb ⟨k, hk⟩ else 0
    have hgap : ∀ k ∈ Finset.range (n - 2), θ ≤ f_val (k + 1) - f_val k := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk1 : k < n - 1 := by omega
      have hk2 : k + 1 < n - 1 := by omega
      dsimp only [f_val]
      rw [dif_pos hk2, dif_pos hk1]
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem A hA_card ⟨k, hk1⟩) with
        ⟨z₁, hz₁, heq₁⟩
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem A hA_card ⟨k + 1, hk2⟩) with
        ⟨z₂, hz₂, heq₂⟩
      have hlt : α z₁ < α z₂ := by
        rw [heq₁, heq₂]
        exact emb.strictMono (show (⟨k, hk1⟩ : Fin (n - 1)) < ⟨k + 1, hk2⟩ by simp)
      have hne12 : z₁ ≠ z₂ := fun h => by rw [h] at hlt; linarith
      have hr1 := hα_range z₁ hz₁
      have hr2 := hα_range z₂ hz₂
      have hzv1 : z₁ ≠ v := (Finset.mem_erase.mp hz₁).1
      have hzv2 : z₂ ≠ v := (Finset.mem_erase.mp hz₂).1
      have hdiv : ((z₂ - v) / (z₁ - v)).arg = α z₂ - α z₁ :=
        arg_div_eq_sub (sub_ne_zero.mpr hzv1) (sub_ne_zero.mpr hzv2) hd_ne
          (by linarith) (by linarith)
      have hang : EuclideanGeometry.angle (c2e z₁) (c2e v) (c2e z₂) = α z₂ - α z₁ := by
        rw [angle_c2e_eq_abs_arg hzv1 hzv2, hdiv, abs_of_pos (by linarith)]
      rw [← heq₁, ← heq₂, ← hang]
      exact hle_c2e z₁ (Finset.mem_erase.mp hz₁).2 v hvw.1 z₂ (Finset.mem_erase.mp hz₂).2
        hzv1 hzv2.symm hne12
    have hsum_gap : ((n - 2 : ℕ) : ℝ) * θ ≤
        ∑ k ∈ Finset.range (n - 2), (f_val (k + 1) - f_val k) := by
      calc ((n - 2 : ℕ) : ℝ) * θ = ∑ _k ∈ Finset.range (n - 2), θ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range (n - 2), (f_val (k + 1) - f_val k) := Finset.sum_le_sum hgap
    rw [sum_range_sub_self] at hsum_gap
    have hf0 : f_val 0 = 0 := by dsimp only [f_val]; rw [dif_pos (by omega), hemb_0]
    have hflast : f_val (n - 2) = α u := by dsimp only [f_val]; rw [dif_pos (by omega), hemb_last]
    rw [hf0, hflast, sub_zero, hα_u_eq] at hsum_gap
    exact hsum_gap
  -- Step 3: Combine into `m * (n - 2) * θ ≤ (m - 2) * π`, giving `θ ≤ π / n`
  have hmain_ineq : (m : ℝ) * ((n - 2 : ℕ) : ℝ) * θ ≤ ((m - 2 : ℕ) : ℝ) * Real.pi := by
    calc (m : ℝ) * ((n - 2 : ℕ) : ℝ) * θ
        = ∑ _i ∈ Finset.range m, ((n - 2 : ℕ) : ℝ) * θ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ i ∈ Finset.range m, intAng i := Finset.sum_le_sum fun i _ => hint_ge i
      _ = ((m - 2 : ℕ) : ℝ) * Real.pi := hsum_intAng
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_3
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmn_real : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
  have hm2_cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ m)]; norm_num
  have hn2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  have hθ_le : θ ≤ Real.pi / n := by
    rw [hm2_cast, hn2_cast] at hmain_ineq
    have hmn_prod : ((m : ℝ) - 2) * (n : ℝ) ≤ (m : ℝ) * ((n : ℝ) - 2) := by nlinarith
    have hmul : (m : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) * θ) ≤
        (m : ℝ) * ((n : ℝ) - 2) * Real.pi := by
      calc (m : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) * θ)
          = (n : ℝ) * ((m : ℝ) * ((n : ℝ) - 2) * θ) := by ring
        _ ≤ (n : ℝ) * (((m : ℝ) - 2) * Real.pi) :=
            mul_le_mul_of_nonneg_left hmain_ineq (by linarith)
        _ = ((m : ℝ) - 2) * (n : ℝ) * Real.pi := by ring
        _ ≤ (m : ℝ) * ((n : ℝ) - 2) * Real.pi :=
            mul_le_mul_of_nonneg_right hmn_prod Real.pi_pos.le
    have hpos_mn : 0 < (m : ℝ) * ((n : ℝ) - 2) := mul_pos (by linarith) (by linarith)
    have hnt : (n : ℝ) * θ ≤ Real.pi := le_of_mul_le_mul_left hmul hpos_mn
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  refine ⟨hθ_le, ?_⟩
  -- Step 4: Rigidity when `θ = π / n`
  intro hθ_eq
  have hm_eq_n : m = n := by
    rw [hθ_eq, hm2_cast, hn2_cast] at hmain_ineq
    have hmul : (m : ℝ) * ((n : ℝ) - 2) * (Real.pi / (n : ℝ)) * (n : ℝ) ≤
        ((m : ℝ) - 2) * Real.pi * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hmain_ineq (by linarith)
    have hsimp : (m : ℝ) * ((n : ℝ) - 2) * (Real.pi / (n : ℝ)) * (n : ℝ) =
        (m : ℝ) * ((n : ℝ) - 2) * Real.pi := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp [hn0]
    rw [hsimp] at hmul
    have hmn_ge : (n : ℝ) ≤ (m : ℝ) := by
      have : (m : ℝ) * ((n : ℝ) - 2) ≤ ((m : ℝ) - 2) * (n : ℝ) :=
        le_of_mul_le_mul_right (by linarith) Real.pi_pos
      linarith
    exact le_antisymm hm_le_n (by exact_mod_cast hmn_ge)
  have hseq_per_n : ∀ k : ℕ, seq (k + n) = seq k := fun k => by rw [← hm_eq_n]; exact hseq_per k
  have hseq_inj_n : ∀ i j : ℕ, i < n → j < n → seq i = seq j → i = j := by
    rw [← hm_eq_n]; exact hseq_inj_m
  -- Every interior angle equals `(n - 2) * (π / n)`
  have hint_eq : ∀ i : ℕ, intAng i = ((n - 2 : ℕ) : ℝ) * (Real.pi / n) := by
    have hint_eq_range : ∀ i ∈ Finset.range m, intAng i = ((n - 2 : ℕ) : ℝ) * θ := by
      intro i hi
      by_contra hne
      have hlt : ((n - 2 : ℕ) : ℝ) * θ < intAng i := lt_of_le_of_ne (hint_ge i) (Ne.symm hne)
      have hstrict : ∑ _j ∈ Finset.range m, ((n - 2 : ℕ) : ℝ) * θ <
          ∑ j ∈ Finset.range m, intAng j :=
        Finset.sum_lt_sum (fun j _ => hint_ge j) ⟨i, hi, hlt⟩
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_intAng, hm_eq_n, hθ_eq] at hstrict
      have hcancel : (n : ℝ) * (((n - 2 : ℕ) : ℝ) * (Real.pi / (n : ℝ))) =
          ((n - 2 : ℕ) : ℝ) * Real.pi := by
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        field_simp [hn0]
      linarith
    intro i
    have hi_mod : i % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt i hm_pos)
    have hper_int : ∀ k : ℕ, intAng k = intAng (k % m) := by
      intro k
      have hseq_mod : ∀ t : ℕ, seq t = seq (t % m) := by
        intro t
        have hdiv := Nat.div_add_mod t m
        have hmul : ∀ q r : ℕ, seq (m * q + r) = seq r := by
          intro q
          induction q with
          | zero => intro r; simp
          | succ q ih =>
            intro r
            rw [Nat.mul_succ, show m * q + m + r = (m * q + r) + m by omega, hseq_per, ih]
        rw [← hmul (t / m) (t % m), hdiv]
      dsimp only [intAng]
      rw [hseq_mod (k + 1), hseq_mod k, hseq_mod (k + m - 1)]
      rw [hseq_mod (k % m + 1), hseq_mod (k % m), hseq_mod (k % m + m - 1)]
      have h1 : (k + 1) % m = (k % m + 1) % m := by
        simp [Nat.add_mod]
      have h2 : (k + m - 1) % m = (k % m + m - 1) % m := by
        have hkm : k % m + m - 1 = k % m + (m - 1) := by omega
        have hkm2 : k + m - 1 = k + (m - 1) := by omega
        rw [hkm, hkm2]
        simp [Nat.add_mod]
      rw [h1, h2]
    rw [hper_int i, hint_eq_range (i % m) hi_mod, hθ_eq]
  -- At every vertex `i`, the rays `seq (i + 1), …, seq (i + n - 1)` are in strictly increasing
  -- angle order with consecutive gaps all equal to `π / n`.
  have hsub_gap_eq : ∀ (i k : ℕ), 1 ≤ k → k + 1 < n →
      EuclideanGeometry.angle (c2e (seq (i + k))) (c2e (seq i)) (c2e (seq (i + k + 1))) =
        Real.pi / n := by
    intro i
    let u := seq (i + n - 1)
    let v := seq i
    let w := seq (i + 1)
    have hvw : IsHullEdge T v w := hseq_edge i
    have huv : IsHullEdge T u v := by
      have := hseq_edge (i + n - 1)
      rw [show i + n - 1 + 1 = i + n by omega, hseq_per_n] at this
      exact this
    have hd_ne : w - v ≠ 0 := sub_ne_zero.mpr hvw.2.2.1.symm
    let α : ℕ → ℝ := fun k => ((seq (i + k) - v) / (w - v)).arg
    have hne_v : ∀ k : ℕ, 1 ≤ k → k < n → seq (i + k) ≠ v := by
      intro k hk1 hkn heq
      have := hseq_shift i k 0 (by rw [Nat.add_comm, zero_add]; exact heq)
      exact hm_min k (by omega) (by omega) (by simpa [seq] using this)
    have hα_1 : α 1 = 0 := by
      dsimp only [α, w]; rw [div_self hd_ne, Complex.arg_one]
    have hα_in : ∀ k : ℕ, 1 ≤ k → k < n → 0 ≤ α k ∧ α k < Real.pi := by
      intro k hk1 hkn
      rcases eq_or_lt_of_le hk1 with rfl | hgt
      · rw [hα_1]; exact ⟨le_rfl, Real.pi_pos⟩
      · have hne_w : seq (i + k) ≠ w := by
          intro heq
          have := hseq_shift (i + 1) (k - 1) 0
            (by rw [show k - 1 + (i + 1) = i + k by omega, zero_add]; exact heq)
          exact hm_min (k - 1) (by omega) (by omega) (by simpa [seq] using this)
        have hIoo := (cross_pos_iff_arg_Ioo hd_ne (sub_ne_zero.mpr (hne_v k hk1 hkn))).mp
          (hvw.2.2.2 (seq (i + k)) (hseq_mem _) (hne_v k hk1 hkn) hne_w)
        exact ⟨hIoo.1.le, hIoo.2⟩
    have hα_step : ∀ k : ℕ, 1 ≤ k → k + 1 < n →
        EuclideanGeometry.angle (c2e (seq (i + k))) (c2e v) (c2e (seq (i + k + 1))) =
          α (k + 1) - α k := by
      intro k hk1 hkn
      rw [show i + k + 1 = i + (k + 1) by omega]
      have h1 := hα_in k hk1 (by omega)
      have h2 := hα_in (k + 1) (by omega) hkn
      have hne1 := hne_v k hk1 (by omega)
      have hne2 := hne_v (k + 1) (by omega) hkn
      have hcr : 0 < cross (seq (i + k) - v) (seq (i + (k + 1)) - v) := by
        rw [show i + (k + 1) = i + k + 1 by omega]
        have heq : cross (seq (i + k) - v) (seq (i + k + 1) - v) =
            cross (seq (i + k + 1) - seq (i + k)) (v - seq (i + k)) := by
          unfold cross; simp; ring
        rw [heq]
        have hne2' : seq (i + k + 1) ≠ v := by simpa only [Nat.add_assoc] using hne2
        exact (hseq_edge (i + k)).2.2.2 v (hseq_mem i) hne1.symm hne2'.symm
      have hdiv : ((seq (i + (k + 1)) - v) / (seq (i + k) - v)).arg = α (k + 1) - α k :=
        arg_div_eq_sub (sub_ne_zero.mpr hne1) (sub_ne_zero.mpr hne2) hd_ne
          (by dsimp only [α] at h1 h2; linarith) (by dsimp only [α] at h1 h2; linarith)
      have hpos_d := ((cross_pos_iff_arg_Ioo (sub_ne_zero.mpr hne1)
        (sub_ne_zero.mpr hne2)).mp hcr).1
      rw [angle_c2e_eq_abs_arg hne1 hne2, hdiv, abs_of_pos (by rwa [← hdiv])]
    have hα_last : α (n - 1) = intAng i := by
      dsimp only [intAng, α, v, w]
      have hne := hne_v (n - 1) (by omega) (by omega)
      have hpos_last : 0 < α (n - 1) := by
        have hne_w : seq (i + (n - 1)) ≠ w := by
          intro heq
          have := hseq_shift (i + 1) (n - 2) 0
            (by rw [show n - 2 + (i + 1) = i + (n - 1) by omega, zero_add]; exact heq)
          exact hm_min (n - 2) (by omega) (by omega) (by simpa [seq] using this)
        exact ((cross_pos_iff_arg_Ioo hd_ne (sub_ne_zero.mpr hne)).mp
          (hvw.2.2.2 _ (hseq_mem _) hne hne_w)).1
      rw [show i + m - 1 = i + (n - 1) by omega]
      rw [angle_c2e_eq_abs_arg hvw.2.2.1.symm hne, abs_of_pos hpos_last]
    have hgap_ge : ∀ j ∈ Finset.range (n - 2), Real.pi / n ≤ α (j + 2) - α (j + 1) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← hα_step (j + 1) (by omega) (by omega), ← hθ_eq]
      exact hle_c2e _ (hseq_mem _) v (hseq_mem i) _ (hseq_mem _)
        (hne_v (j + 1) (by omega) (by omega)) (hne_v (j + 2) (by omega) (by omega)).symm
        (hseq_edge (i + (j + 1))).2.2.1
    have hsum_eq : ∑ j ∈ Finset.range (n - 2), (α (j + 2) - α (j + 1)) =
        ∑ _j ∈ Finset.range (n - 2), (Real.pi / n) := by
      rw [sum_range_sub_self (fun j => α (j + 1)) (n - 2), show n - 2 + 1 = n - 1 by omega,
        show 0 + 1 = 1 by omega, hα_1, sub_zero, hα_last, hint_eq i,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    intro k hk1 hkn
    rw [hα_step k hk1 hkn]
    have hmem : k - 1 ∈ Finset.range (n - 2) := Finset.mem_range.mpr (by omega)
    by_contra hne
    have hlt : Real.pi / n < α ((k - 1) + 2) - α ((k - 1) + 1) := by
      rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega]
      exact lt_of_le_of_ne (by
        have := hgap_ge (k - 1) hmem
        rwa [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at this) (Ne.symm hne)
    have hstrict := Finset.sum_lt_sum hgap_ge ⟨k - 1, hmem, hlt⟩
    linarith
  -- Step 5: Equal edge lengths and constant rotation `2π / n`
  let edge : ℕ → ℂ := fun i => seq (i + 1) - seq i
  have hedge_ne : ∀ i : ℕ, edge i ≠ 0 := fun i => sub_ne_zero.mpr (hseq_edge i).2.2.1.symm
  have hedge_norm_eq : ∀ i : ℕ, ‖edge (i + 1)‖ = ‖edge i‖ := by
    intro i
    have ha : edge i ≠ 0 := hedge_ne i
    have hb : edge (i + 1) ≠ 0 := hedge_ne (i + 1)
    have hab_ne : seq (i + 2) ≠ seq i := by
      intro heq
      have := hseq_shift i 2 0 (by rw [Nat.add_comm, zero_add]; exact heq)
      exact hm_min 2 (by omega) (by omega) (by simpa [seq] using this)
    have hsum_ne : edge i + edge (i + 1) ≠ 0 := by
      have : edge i + edge (i + 1) = seq (i + 2) - seq i := by dsimp only [edge]; ring
      rw [this]
      exact sub_ne_zero.mpr hab_ne
    have hcr_eq : cross (edge i) (edge i + edge (i + 1)) =
        cross (edge i + edge (i + 1)) (edge (i + 1)) := by
      unfold cross; simp; ring
    have h1 : |cross (edge i) (edge i + edge (i + 1))| =
        ‖edge i‖ * ‖edge i + edge (i + 1)‖ * Real.sin (Real.pi / n) := by
      rw [(dot_and_cross_polar ha).2, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (norm_nonneg _), ← sin_abs_arg_eq_abs_sin_arg]
      have hang := hsub_gap_eq i 1 (by omega) (by omega)
      rw [angle_c2e_eq_abs_arg (hseq_edge i).2.2.1.symm hab_ne] at hang
      have harg_eq : (edge i + edge (i + 1)) / edge i =
          (seq (i + 2) - seq i) / (seq (i + 1) - seq i) := by
        dsimp only [edge]; congr 1; ring
      rw [harg_eq, hang]
    have h2 : |cross (edge i + edge (i + 1)) (edge (i + 1))| =
        ‖edge i + edge (i + 1)‖ * ‖edge (i + 1)‖ * Real.sin (Real.pi / n) := by
      rw [(dot_and_cross_polar hsum_ne).2, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (norm_nonneg _), ← sin_abs_arg_eq_abs_sin_arg]
      have hang := hsub_gap_eq (i + 2) (n - 2) (by omega) (by omega)
      have hs1 : seq (i + 2 + (n - 2)) = seq i := by
        rw [show i + 2 + (n - 2) = i + n by omega, hseq_per_n]
      have hs2 : seq (i + 2 + (n - 2) + 1) = seq (i + 1) := by
        rw [show i + 2 + (n - 2) + 1 = (i + 1) + n by omega, hseq_per_n]
      rw [hs1, hs2, angle_c2e_eq_abs_arg hab_ne.symm (hseq_edge (i + 1)).2.2.1] at hang
      have harg_eq : edge (i + 1) / (edge i + edge (i + 1)) =
          (seq (i + 1) - seq (i + 2)) / (seq i - seq (i + 2)) := by
        dsimp only [edge]
        have h1' : seq (i + 2) - seq (i + 1) = -(seq (i + 1) - seq (i + 2)) := by ring
        have h2' : (seq (i + 1) - seq i) + (seq (i + 2) - seq (i + 1)) = -(seq i - seq (i + 2)) := by ring
        rw [h2', h1', neg_div_neg_eq]
      rw [harg_eq, hang]
    have hsin_pos : 0 < Real.sin (Real.pi / n) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
        (by rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos])
    have hnorm_pos : 0 < ‖edge i + edge (i + 1)‖ := norm_pos_iff.mpr hsum_ne
    have hprod_eq : ‖edge i‖ * (‖edge i + edge (i + 1)‖ * Real.sin (Real.pi / n)) =
        ‖edge (i + 1)‖ * (‖edge i + edge (i + 1)‖ * Real.sin (Real.pi / n)) := by
      have : |cross (edge i) (edge i + edge (i + 1))| =
          |cross (edge i + edge (i + 1)) (edge (i + 1))| := congr_arg abs hcr_eq
      rw [h1, h2] at this
      linarith
    exact (mul_right_cancel₀ (mul_pos hnorm_pos hsin_pos).ne' hprod_eq).symm
  let ω : ℂ := Complex.exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hedge_rot : ∀ i : ℕ, edge (i + 1) = edge i * ω := by
    intro i
    have ha := hedge_ne i
    have hb := hedge_ne (i + 1)
    have hcr : 0 < cross (edge i) (edge (i + 1)) := by
      have hab_ne : seq (i + 2) ≠ seq i := by
        intro heq
        have := hseq_shift i 2 0 (by rw [Nat.add_comm, zero_add]; exact heq)
        exact hm_min 2 (by omega) (by omega) (by simpa [seq] using this)
      have heq : cross (edge i) (edge (i + 1)) = cross (seq (i + 1) - seq i) (seq (i + 2) - seq i) := by
        dsimp only [edge]; unfold cross; simp; ring
      rw [heq]
      exact (hseq_edge i).2.2.2 (seq (i + 2)) (hseq_mem _) hab_ne (hseq_edge (i + 1)).2.2.1.symm
    have harg_pos : 0 < (edge (i + 1) / edge i).arg :=
      ((cross_pos_iff_arg_Ioo ha hb).mp hcr).1
    have hang_neg : EuclideanGeometry.angle (c2e (seq (i + 2))) (c2e (seq (i + 1))) (c2e (seq i)) =
        ((n - 2 : ℕ) : ℝ) * (Real.pi / n) := by
      have := hint_eq (i + 1)
      dsimp only [intAng] at this
      rw [show i + 1 + m - 1 = i + m by omega, hseq_per] at this
      exact this
    have hangle_edge : InnerProductGeometry.angle (c2e (edge i)) (c2e (edge (i + 1))) =
        2 * Real.pi / n := by
      have hneg_eq : c2e (-edge i) = c2e (seq i) - c2e (seq (i + 1)) := by
        ext j; fin_cases j <;> simp [c2e, edge]
      have hpos_eq : c2e (edge (i + 1)) = c2e (seq (i + 2)) - c2e (seq (i + 1)) := by
        ext j; fin_cases j <;> simp [c2e, edge]
      have hneg_c2e : c2e (-edge i) = -(c2e (edge i)) := by
        ext j; fin_cases j <;> simp [c2e]
      have h1 : InnerProductGeometry.angle (-(c2e (edge i))) (c2e (edge (i + 1))) =
          ((n - 2 : ℕ) : ℝ) * (Real.pi / n) := by
        rw [← hneg_c2e, hneg_eq, hpos_eq, InnerProductGeometry.angle_comm]
        simpa [EuclideanGeometry.angle, vsub_eq_sub] using hang_neg
      rw [InnerProductGeometry.angle_neg_left] at h1
      rw [hn2_cast] at h1
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp [hn0] at h1 ⊢
      linarith
    have harg_eq : (edge (i + 1) / edge i).arg = 2 * Real.pi / n := by
      have h2 : InnerProductGeometry.angle (c2e (edge i)) (c2e (edge (i + 1))) =
          |(edge (i + 1) / edge i).arg| := by
        have hzero : c2e (edge i) = c2e (edge i) - c2e 0 := by ext j; fin_cases j <;> simp [c2e]
        have hzero2 : c2e (edge (i + 1)) = c2e (edge (i + 1)) - c2e 0 := by
          ext j; fin_cases j <;> simp [c2e]
        conv_lhs => rw [hzero, hzero2]
        have := angle_c2e_eq_abs_arg ha hb
        simpa [EuclideanGeometry.angle, vsub_eq_sub] using this
      rw [abs_of_pos harg_pos] at h2
      linarith
    have hnorm_one : ‖edge (i + 1) / edge i‖ = 1 := by
      rw [norm_div, hedge_norm_eq i, div_self (norm_ne_zero_iff.mpr ha)]
    have hdiv_eq : edge (i + 1) / edge i = ω := by
      rw [← Complex.norm_mul_exp_arg_mul_I (edge (i + 1) / edge i), hnorm_one, harg_eq]
      simp [ω]
    exact ((div_eq_iff ha).mp hdiv_eq).trans (mul_comm _ _)
  have hedge_pow : ∀ k : ℕ, edge k = edge 0 * ω ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [hedge_rot k, ih, pow_succ, mul_assoc]
  have hω_ne_one : ω ≠ 1 := by
    intro h1
    have him : ω.im = Real.sin (2 * Real.pi / n) := by
      dsimp only [ω]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have hs : 0 < Real.sin (2 * Real.pi / n) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith [Real.pi_pos]) (by linarith))
        (by rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos])
    rw [h1] at him
    simp at him
    linarith
  let z₀ : ℂ := edge 0 / (ω - 1)
  let c : ℂ := v₀ - z₀
  have hseq_formula : ∀ k : ℕ, seq k = c + z₀ * ω ^ k := by
    intro k
    induction k with
    | zero => dsimp only [c, seq]; simp
    | succ k ih =>
      have hstep : seq (k + 1) = seq k + edge k := by dsimp only [edge]; ring
      rw [hstep, ih, hedge_pow k]
      have hz0 : z₀ * (ω - 1) = edge 0 := div_mul_cancel₀ _ (sub_ne_zero.mpr hω_ne_one)
      calc c + z₀ * ω ^ k + edge 0 * ω ^ k
          = c + z₀ * ω ^ k + (z₀ * (ω - 1)) * ω ^ k := by rw [hz0]
        _ = c + z₀ * ω ^ (k + 1) := by rw [pow_succ]; ring
  have hz₀_ne : z₀ ≠ 0 := div_ne_zero (hedge_ne 0) (sub_ne_zero.mpr hω_ne_one)
  refine ⟨c2e c, ‖z₀‖, z₀.arg, norm_pos_iff.mpr hz₀_ne, ?_⟩
  have hT_eq : T = Finset.univ.image (fun k : Fin n => seq k.val) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact hseq_mem k.val
    · rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (hseq_inj_n a.val b.val a.isLt b.isLt h)),
        Finset.card_univ, Fintype.card_fin, hT_card]
  have hpt : ∀ k : Fin n,
      c2e (seq k.val) = c2e c + ‖z₀‖ •
        !₂[Real.cos (z₀.arg + 2 * Real.pi * (k : ℝ) / n),
           Real.sin (z₀.arg + 2 * Real.pi * (k : ℝ) / n)] := by
    intro k
    have hω_pow : ω ^ (k : ℕ) =
        Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hz_prod : z₀ * ω ^ (k : ℕ) =
        (‖z₀‖ : ℂ) * Complex.exp (((z₀.arg + 2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z₀, hω_pow]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hseq_formula k.val, hz_prod, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ext j
    fin_cases j <;> simp [c2e, -Complex.ofReal_cos, -Complex.ofReal_sin]
  ext p
  simp only [Finset.mem_coe, Set.mem_range]
  constructor
  · intro hp
    have hpT : e2c p ∈ T := Finset.mem_image_of_mem e2c hp
    rw [hT_eq] at hpT
    rcases Finset.mem_image.mp hpT with ⟨k, _, hkeq⟩
    refine ⟨k, ?_⟩
    rw [← hpt k, hkeq, c2e_e2c]
  · rintro ⟨k, rfl⟩
    rw [← hpt k]
    have hmem : seq k.val ∈ T := hseq_mem k.val
    rcases Finset.mem_image.mp hmem with ⟨q, hq, hqeq⟩
    rwa [← hqeq, c2e_e2c]

end OMA.S_mo_297137.Solution

theorem OMA.solution : type_of% @OMA.S_mo_297137.main := by
  intro n hn
  have hpi_pos : 0 < Real.pi / n :=
    div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < n))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨S, hScard, hSang⟩ := OMA.S_mo_297137.Solution.regPolygon_attains n hn
    exact ⟨S, hScard, hSang.symm⟩
  · rintro θ ⟨S, hScard, rfl⟩
    rcases le_or_gt (smallestAngle S) 0 with hle | hpos
    · exact le_trans hle hpi_pos.le
    · exact (OMA.S_mo_297137.Solution.hull_analysis n hn S hScard hpos).1
  · intro S hScard heq
    have hpos : 0 < smallestAngle S := by rw [heq]; exact hpi_pos
    exact (OMA.S_mo_297137.Solution.hull_analysis n hn S hScard hpos).2 heq
