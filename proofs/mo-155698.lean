import OMAStatements.S_mo_155698
import Mathlib

open WeierstrassCurve

namespace MO155698

private lemma gaussianInt_unit_cases {w : GaussianInt} (hw : IsUnit w) :
    w = 1 ∨ w = -1 ∨ w = Zsqrtd.sqrtd ∨ w = -Zsqrtd.sqrtd := by
  have hn : w.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide) w).mpr hw
  have hsq : w.re * w.re + w.im * w.im = 1 := by
    simpa [Zsqrtd.norm_def] using hn
  have hre : w.re = -1 ∨ w.re = 0 ∨ w.re = 1 := by
    have : -1 ≤ w.re ∧ w.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  have him : w.im = -1 ∨ w.im = 0 ∨ w.im = 1 := by
    have : -1 ≤ w.im ∧ w.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  rcases hre with h | h | h <;> rcases him with g | g | g <;>
    simp only [h, g] at hsq
  · exfalso; norm_num at hsq
  · right; left; ext <;> simp [h, g]
  · exfalso; norm_num at hsq
  · right; right; right; ext <;> simp [h, g]
  · exfalso; norm_num at hsq
  · right; right; left; ext <;> simp [h, g]
  · exfalso; norm_num at hsq
  · left; ext <;> simp [h, g]
  · exfalso; norm_num at hsq

private lemma dvd_twelve_of_cube_eq {c u : GaussianInt} (hu : IsUnit u)
    (h : c ^ 3 = 1728 * u) : (12 : GaussianInt) ∣ c := by
  let K := FractionRing GaussianInt
  let f : GaussianInt →+* K := algebraMap GaussianInt K
  have h12ne : (12 : K) ≠ 0 := by
    intro h0
    have hz : (12 : GaussianInt) = 0 := IsFractionRing.injective GaussianInt K (by
      rw [map_zero]; simp at h0)
    have : (12 : ℤ) = 0 := congrArg Zsqrtd.re hz
    norm_num at this
  have hcube : (f c / 12) ^ 3 = f u := by
    rw [div_pow, div_eq_iff (pow_ne_zero 3 h12ne)]
    have hmap := congrArg f h
    have h1728 : f 1728 = (12 : K) ^ 3 := by
      have : (1728 : GaussianInt) = 12 ^ 3 := by norm_num
      rw [this, map_pow, map_ofNat]
    rw [map_pow, map_mul, h1728] at hmap
    simpa [mul_comm] using hmap
  have hint : _root_.IsIntegral GaussianInt (f c / 12) :=
    ⟨Polynomial.X ^ 3 - Polynomial.C u,
      Polynomial.monic_X_pow_sub_C u three_ne_zero,
      by simp [hcube, f]⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨w, ?_⟩
  apply IsFractionRing.injective GaussianInt K
  have hmul : (algebraMap GaussianInt K w) * (12 : K) = (f c / 12) * (12 : K) :=
    congrArg (· * (12 : K)) hw
  rw [div_mul_cancel₀ _ h12ne] at hmul
  rw [map_mul, mul_comm, show (algebraMap GaussianInt K) 12 = (12 : K) from map_ofNat _ 12]
  exact hmul.symm

private lemma sq_sub_sq_mod2 (x y : ℤ) : (x * x - y * y) % 2 = (x + y) % 2 := by
  rcases Int.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Int.even_or_odd y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have h1 : (a + a) * (a + a) - (b + b) * (b + b) = 2 * (2 * a * a - 2 * b * b) := by ring
    have h2 : (a + a) + (b + b) = 2 * (a + b) := by ring
    rw [h1, h2]; omega
  · have h1 : (a + a) * (a + a) - (2 * b + 1) * (2 * b + 1) =
        2 * (2 * a * a - 2 * b * b - 2 * b - 1) + 1 := by ring
    have h2 : (a + a) + (2 * b + 1) = 2 * (a + b) + 1 := by ring
    rw [h1, h2]; omega
  · have h1 : (2 * a + 1) * (2 * a + 1) - (b + b) * (b + b) =
        2 * (2 * a * a + 2 * a - 2 * b * b) + 1 := by ring
    have h2 : (2 * a + 1) + (b + b) = 2 * (a + b) + 1 := by ring
    rw [h1, h2]; omega
  · have h1 : (2 * a + 1) * (2 * a + 1) - (2 * b + 1) * (2 * b + 1) =
        2 * (2 * a * a + 2 * a - 2 * b * b - 2 * b) := by ring
    have h2 : (2 * a + 1) + (2 * b + 1) = 2 * (a + b + 1) := by ring
    rw [h1, h2]; omega

private lemma dvd_one_add_i_of_even {z : GaussianInt} (heven : (z.re + z.im) % 2 = 0) :
    (⟨1, 1⟩ : GaussianInt) ∣ z := by
  have hpar : 2 ∣ z.re + z.im := by omega
  obtain ⟨s, hs⟩ := hpar
  refine ⟨⟨s, s - z.re⟩, ?_⟩
  ext
  · simp
  · simp; omega

private lemma dvd_one_add_i_of_two_dvd_sq {a : GaussianInt} (h : (2 : GaussianInt) ∣ a ^ 2) :
    (⟨1, 1⟩ : GaussianInt) ∣ a := by
  obtain ⟨q, hq⟩ := h
  have hre : a.re * a.re - a.im * a.im = 2 * q.re := by
    have := congrArg Zsqrtd.re hq
    simp [sq] at this
    linarith
  have heven : (a.re + a.im) % 2 = 0 := by
    rw [← sq_sub_sq_mod2, hre]; omega
  exact dvd_one_add_i_of_even heven

private lemma dvd_two_of_four_dvd_sq {b : GaussianInt} (h : (4 : GaussianInt) ∣ b ^ 2) :
    (2 : GaussianInt) ∣ b := by
  obtain ⟨q, hq⟩ := h
  have hre : b.re * b.re - b.im * b.im = 4 * q.re := by
    have := congrArg Zsqrtd.re hq
    simp [sq] at this
    linarith
  have him : 2 * b.re * b.im = 4 * q.im := by
    have := congrArg Zsqrtd.im hq
    simp [sq] at this
    linarith
  have hboth : 2 ∣ b.re ∧ 2 ∣ b.im := by
    rcases Int.even_or_odd b.re with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
      rcases Int.even_or_odd b.im with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨⟨x, by omega⟩, ⟨y, by omega⟩⟩
    · exfalso
      have h1 : b.re * b.re - b.im * b.im = 4 * (x * x - y * y - y) - 1 := by
        rw [hx, hy]; ring
      omega
    · exfalso
      have h1 : b.re * b.re - b.im * b.im = 4 * (x * x + x - y * y) + 1 := by
        rw [hx, hy]; ring
      omega
    · exfalso
      have h2 : 2 * b.re * b.im = 4 * (2 * x * y + x + y) + 2 := by
        rw [hx, hy]; ring
      omega
  obtain ⟨x, hx⟩ := hboth.1
  obtain ⟨y, hy⟩ := hboth.2
  refine ⟨⟨x, y⟩, ?_⟩
  ext <;> simp [hx, hy]

private lemma not_one_add_i_dvd_of_odd {z : GaussianInt} (hodd : (z.re + z.im) % 2 = 1) :
    ¬ ((⟨1, 1⟩ : GaussianInt) ∣ z) := by
  rintro ⟨q, hq⟩
  have hre : z.re = q.re - q.im := by
    have := congrArg Zsqrtd.re hq; simp at this; linarith
  have him : z.im = q.re + q.im := by
    have := congrArg Zsqrtd.im hq; simp at this; linarith
  omega

private lemma pow_four_mod_four {α : GaussianInt} (hodd : (α.re + α.im) % 2 = 1) :
    (α ^ 4).re % 4 = 1 ∧ (α ^ 4).im % 4 = 0 := by
  have hre : (α ^ 4).re =
      α.re ^ 4 - 6 * α.re ^ 2 * α.im ^ 2 + α.im ^ 4 := by
    simp [pow_succ]; ring
  have him : (α ^ 4).im =
      4 * α.re ^ 3 * α.im - 4 * α.re * α.im ^ 3 := by
    simp [pow_succ]; ring
  rw [hre, him]
  have him4 : (4 * α.re ^ 3 * α.im - 4 * α.re * α.im ^ 3) % 4 = 0 := by
    have : 4 * α.re ^ 3 * α.im - 4 * α.re * α.im ^ 3 =
        4 * (α.re ^ 3 * α.im - α.re * α.im ^ 3) := by ring
    rw [this]; omega
  refine ⟨?_, him4⟩
  rcases Int.even_or_odd α.re with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
    rcases Int.even_or_odd α.im with ⟨y, hy⟩ | ⟨y, hy⟩
  · omega
  · have : α.re ^ 4 - 6 * α.re ^ 2 * α.im ^ 2 + α.im ^ 4 =
        4 * (4 * x ^ 4 - 6 * x ^ 2 * (2 * y + 1) ^ 2 + 4 * y ^ 4 + 8 * y ^ 3 +
          6 * y ^ 2 + 2 * y) + 1 := by rw [hx, hy]; ring
    rw [this]; omega
  · have : α.re ^ 4 - 6 * α.re ^ 2 * α.im ^ 2 + α.im ^ 4 =
        4 * (4 * x ^ 4 + 8 * x ^ 3 + 6 * x ^ 2 + 2 * x -
          6 * (2 * x + 1) ^ 2 * y ^ 2 + 4 * y ^ 4) + 1 := by rw [hx, hy]; ring
    rw [this]; omega
  · omega

private lemma odd_mul_odd {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b) % 2 = 1 := by
  have h1 : a = 2 * (a / 2) + 1 := by omega
  have h2 : b = 2 * (b / 2) + 1 := by omega
  set k₁ := a / 2
  set k₂ := b / 2
  rw [h1, h2]
  have : (2 * k₁ + 1) * (2 * k₂ + 1) = 2 * (2 * k₁ * k₂ + k₁ + k₂) + 1 := by ring
  rw [this]; omega

private lemma two_one_add_i_mul_odd {α β : GaussianInt}
    (hα : (α.re + α.im) % 2 = 1) (hβ : (β.re + β.im) % 2 = 1) :
    ((2 * (⟨1, 1⟩ : GaussianInt) * α * β).re) % 4 = 2 ∧
    ((2 * (⟨1, 1⟩ : GaussianInt) * α * β).im) % 4 = 2 := by
  have hre : (2 * (⟨1, 1⟩ : GaussianInt) * α * β).re =
      2 * ((α.re * β.re - α.im * β.im) - (α.re * β.im + α.im * β.re)) := by
    simp; ring
  have him : (2 * (⟨1, 1⟩ : GaussianInt) * α * β).im =
      2 * ((α.re * β.re - α.im * β.im) + (α.re * β.im + α.im * β.re)) := by
    simp; ring
  rw [hre, him]
  have hprod : ((α.re + α.im) * (β.re + β.im)) % 2 = 1 := odd_mul_odd hα hβ
  have hp1 : ((α.re * β.re - α.im * β.im) + (α.re * β.im + α.im * β.re)) % 2 = 1 := by
    have heq : (α.re * β.re - α.im * β.im) + (α.re * β.im + α.im * β.re) =
        (α.re + α.im) * (β.re + β.im) - 2 * (α.im * β.im) := by ring
    rw [heq]; omega
  have hp2 : ((α.re * β.re - α.im * β.im) - (α.re * β.im + α.im * β.re)) % 2 = 1 := by
    have heq : (α.re * β.re - α.im * β.im) - (α.re * β.im + α.im * β.re) =
        ((α.re * β.re - α.im * β.im) + (α.re * β.im + α.im * β.re)) -
        2 * (α.re * β.im + α.im * β.re) := by ring
    rw [heq]; omega
  omega

private lemma no_good_j1728 (E : WeierstrassCurve GaussianInt) (hu : IsUnit E.Δ)
    (hc : E.c₄ ^ 3 = 1728 * E.Δ) : False := by
  obtain ⟨w, hw⟩ := dvd_twelve_of_cube_eq hu hc
  have hw_cube : w ^ 3 = E.Δ := by
    have hmul : (12 : GaussianInt) ^ 3 * w ^ 3 = (12 : GaussianInt) ^ 3 * E.Δ := by
      have : (1728 : GaussianInt) = 12 ^ 3 := by norm_num
      calc (12 : GaussianInt) ^ 3 * w ^ 3 = (12 * w) ^ 3 := by ring
        _ = E.c₄ ^ 3 := by rw [hw]
        _ = 12 ^ 3 * E.Δ := by rw [hc, this]
    have h12ne : (12 : GaussianInt) ^ 3 ≠ 0 := by
      intro h0
      have : (12 : ℤ) ^ 3 = 0 := by
        have := congrArg Zsqrtd.re h0
        simp [pow_succ] at this
      norm_num at this
    exact mul_left_cancel₀ h12ne hmul
  have hw_unit : IsUnit w :=
    (isUnit_pow_iff three_ne_zero).mp (hw_cube.symm ▸ hu)
  have hc6_zero : E.c₆ = 0 := by
    have hrel : E.c₄ ^ 3 - E.c₆ ^ 2 = 1728 * E.Δ := by
      simp [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hsq : E.c₆ ^ 2 = 0 := by rw [hc] at hrel; linear_combination -hrel
    exact (pow_eq_zero_iff two_ne_zero).mp hsq
  -- Step 1: 4 | b₂^2 => 2 | b₂
  have hb2_sq : E.b₂ ^ 2 - 24 * E.b₄ = 12 * w := by
    simpa [WeierstrassCurve.c₄] using hw
  have h2b2 : (2 : GaussianInt) ∣ E.b₂ :=
    dvd_two_of_four_dvd_sq ⟨6 * E.b₄ + 3 * w, by linear_combination hb2_sq⟩
  obtain ⟨B, hB⟩ := h2b2
  -- Step 2: 2 | a₁^2 => (1 + i) | a₁
  have ha1_sq : E.a₁ ^ 2 + 4 * E.a₂ = 2 * B := by
    simpa [WeierstrassCurve.b₂] using hB
  have hi1a1 : (⟨1, 1⟩ : GaussianInt) ∣ E.a₁ :=
    dvd_one_add_i_of_two_dvd_sq ⟨B - 2 * E.a₂, by linear_combination ha1_sq⟩
  obtain ⟨α, hα⟩ := hi1a1
  -- Step 3: B = i * α^2 + 2 * a₂
  have hB_eq : B = Zsqrtd.sqrtd * α ^ 2 + 2 * E.a₂ := by
    have hsq1i : (⟨1, 1⟩ : GaussianInt) ^ 2 = 2 * Zsqrtd.sqrtd := by ext <;> simp [sq]
    have h2 : 2 * B = 2 * (Zsqrtd.sqrtd * α ^ 2 + 2 * E.a₂) := by
      calc 2 * B = E.a₁ ^ 2 + 4 * E.a₂ := ha1_sq.symm
        _ = (⟨1, 1⟩ : GaussianInt) ^ 2 * α ^ 2 + 4 * E.a₂ := by rw [hα]; ring
        _ = 2 * Zsqrtd.sqrtd * α ^ 2 + 4 * E.a₂ := by rw [hsq1i]
        _ = 2 * (Zsqrtd.sqrtd * α ^ 2 + 2 * E.a₂) := by ring
    have h2ne : (2 : GaussianInt) ≠ 0 := by
      intro h0; have := congrArg Zsqrtd.re h0; norm_num at this
    exact mul_left_cancel₀ h2ne h2
  -- Step 4: eq1: B^2 - 6*b₄ = 3*w, eq2: -B^3 + 9*B*b₄ - 27*b₆ = 0
  have heq1 : B ^ 2 - 6 * E.b₄ = 3 * w := by
    have h4ne : (4 : GaussianInt) ≠ 0 := by
      intro h0; have := congrArg Zsqrtd.re h0; norm_num at this
    apply mul_left_cancel₀ h4ne
    calc 4 * (B ^ 2 - 6 * E.b₄) = (2 * B) ^ 2 - 24 * E.b₄ := by ring
      _ = 12 * w := by rw [← hB]; exact hb2_sq
      _ = 4 * (3 * w) := by ring
  have heq2 : -B ^ 3 + 9 * B * E.b₄ - 27 * E.b₆ = 0 := by
    have hc6' : -E.b₂ ^ 3 + 36 * E.b₂ * E.b₄ - 216 * E.b₆ = 0 := by
      simpa [WeierstrassCurve.c₆] using hc6_zero
    have h8ne : (8 : GaussianInt) ≠ 0 := by
      intro h0; have := congrArg Zsqrtd.re h0; norm_num at this
    apply mul_left_cancel₀ h8ne
    calc 8 * (-B ^ 3 + 9 * B * E.b₄ - 27 * E.b₆)
        = -(2 * B) ^ 3 + 36 * (2 * B) * E.b₄ - 216 * E.b₆ := by ring
      _ = 0 := by rw [← hB]; exact hc6'
      _ = 8 * 0 := by ring
  -- Step 5: B * (b₄ - w) = 9 * b₆
  have heq3 : B * (E.b₄ - w) = 9 * E.b₆ := by
    have h3ne : (3 : GaussianInt) ≠ 0 := by
      intro h0; have := congrArg Zsqrtd.re h0; norm_num at this
    apply mul_left_cancel₀ h3ne
    linear_combination B * heq1 + heq2
  -- Step 6: α must have odd re + im
  have hα_odd : (α.re + α.im) % 2 = 1 := by
    by_contra hne
    obtain ⟨t, ht⟩ := dvd_one_add_i_of_even (z := α) (by omega)
    have h2B' : (2 : GaussianInt) ∣ B := by
      rw [hB_eq, ht]
      refine ⟨-t ^ 2 + E.a₂, ?_⟩
      ext <;> simp [sq] <;> ring
    obtain ⟨r, hr⟩ := h2B'
    have h2w : (2 : GaussianInt) ∣ w := by
      have : 2 * (2 * r ^ 2 - 3 * E.b₄ - w) = w := by
        rw [hr] at heq1; linear_combination heq1
      exact ⟨2 * r ^ 2 - 3 * E.b₄ - w, this.symm⟩
    have h1 : IsUnit (2 : GaussianInt) := isUnit_of_dvd_unit h2w hw_unit
    have hn := (Zsqrtd.norm_eq_one_iff' (by decide) (2 : GaussianInt)).mpr h1
    simp [Zsqrtd.norm_def] at hn
  -- Step 7: a₃ must have odd re + im
  have ha3_odd : (E.a₃.re + E.a₃.im) % 2 = 1 := by
    by_contra hne
    obtain ⟨t, ht⟩ := dvd_one_add_i_of_even (z := E.a₃) (by omega)
    have h2b6 : (2 : GaussianInt) ∣ E.b₆ := by
      change (2 : GaussianInt) ∣ E.a₃ ^ 2 + 4 * E.a₆
      rw [ht]
      refine ⟨Zsqrtd.sqrtd * t ^ 2 + 2 * E.a₆, ?_⟩
      ext <;> simp [sq] <;> ring
    have h2b4 : (2 : GaussianInt) ∣ E.b₄ := by
      change (2 : GaussianInt) ∣ 2 * E.a₄ + E.a₁ * E.a₃
      rw [hα, ht]
      refine ⟨E.a₄ + Zsqrtd.sqrtd * α * t, ?_⟩
      ext <;> simp <;> ring
    have h2Bw : (2 : GaussianInt) ∣ B * w := by
      obtain ⟨u6, hu6⟩ := h2b6
      obtain ⟨u4, hu4⟩ := h2b4
      exact ⟨B * u4 - 9 * u6, by rw [hu6, hu4] at heq3; linear_combination -heq3⟩
    have h1i_dvd_2 : (⟨1, 1⟩ : GaussianInt) ∣ 2 :=
      ⟨⟨1, -1⟩, by ext <;> simp⟩
    have h1i_Bw : (⟨1, 1⟩ : GaussianInt) ∣ B * w := dvd_trans h1i_dvd_2 h2Bw
    have hB_odd : (B.re + B.im) % 2 = 1 := by
      have hre : B.re = 2 * (E.a₂.re - α.re * α.im) := by
        rw [hB_eq]; simp [sq]; ring
      have him : B.im = (α.re * α.re - α.im * α.im) + 2 * E.a₂.im := by
        rw [hB_eq]; simp [sq]; ring
      have hsqp := sq_sub_sq_mod2 α.re α.im
      rw [hre, him]; omega
    have hw_odd : (w.re + w.im) % 2 = 1 := by
      rcases gaussianInt_unit_cases hw_unit with rfl | rfl | rfl | rfl <;> norm_num
    have hBw_odd : ((B * w).re + (B * w).im) % 2 = 1 := by
      have hmul : (B * w).re + (B * w).im = (B.re + B.im) * (w.re + w.im) - 2 * (B.im * w.im) := by
        simp; ring
      have hprod := odd_mul_odd hB_odd hw_odd
      rw [hmul]; omega
    exact not_one_add_i_dvd_of_odd hBw_odd h1i_Bw
  -- Step 8: Reduce B^2 - 6*b₄ = 3*w modulo 4
  have hB2_eq : B ^ 2 = -(α ^ 4) + 4 * (Zsqrtd.sqrtd * α ^ 2 * E.a₂ + E.a₂ ^ 2) := by
    rw [hB_eq]
    have hi2 : (Zsqrtd.sqrtd : GaussianInt) ^ 2 = -1 := by ext <;> simp [sq]
    linear_combination α ^ 4 * hi2
  have hb4_eq : 6 * E.b₄ = 12 * E.a₄ + 6 * (⟨1, 1⟩ : GaussianInt) * α * E.a₃ := by
    change 6 * (2 * E.a₄ + E.a₁ * E.a₃) = _
    rw [hα]; ring
  have hcong : α ^ 4 + 2 * (⟨1, 1⟩ : GaussianInt) * α * E.a₃ + 3 * w =
      4 * (Zsqrtd.sqrtd * α ^ 2 * E.a₂ + E.a₂ ^ 2 - 3 * E.a₄ -
        (⟨1, 1⟩ : GaussianInt) * α * E.a₃) := by
    linear_combination -heq1 + hB2_eq - hb4_eq
  have hα4 := pow_four_mod_four hα_odd
  have hcross := two_one_add_i_mul_odd hα_odd ha3_odd
  have him4 := congrArg Zsqrtd.im hcong
  have hsum : (α ^ 4).im + (2 * (⟨1, 1⟩ : GaussianInt) * α * E.a₃).im + 3 * w.im =
      4 * (Zsqrtd.sqrtd * α ^ 2 * E.a₂ + E.a₂ ^ 2 - 3 * E.a₄ -
        (⟨1, 1⟩ : GaussianInt) * α * E.a₃).im := by
    simpa [mul_assoc] using him4
  have hw_im : w.im % 4 = 2 := by omega
  rcases gaussianInt_unit_cases hw_unit with rfl | rfl | rfl | rfl <;> simp at hw_im

end MO155698

theorem OMA.solution : type_of% @OMA.S_mo_155698.main := by
  intro K _ _ _
  let E₀ : WeierstrassCurve GaussianInt := ⟨0, 0, 0, 1, 0⟩
  let f : GaussianInt →+* K := algebraMap GaussianInt K
  let E₀K : WeierstrassCurve K := E₀.map f
  have hE₀Δ : E₀.Δ = -64 := by
    simp [E₀, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have hE₀c₄ : E₀.c₄ = -48 := by
    simp [E₀, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  have h64ne : f (-64) ≠ 0 := by
    intro h0
    have hz : (-64 : GaussianInt) = 0 := IsFractionRing.injective GaussianInt K (by
      rw [map_zero]; exact h0)
    have : (-64 : ℤ) = 0 := congrArg Zsqrtd.re hz
    norm_num at this
  have hE₀ : E₀K.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, hE₀Δ]
    exact isUnit_iff_ne_zero.mpr h64ne
  refine ⟨hE₀, ?_, ?_, ?_⟩
  · -- j(E₀K) = 1728
    have hΔ' : (E₀K.Δ' : K) = f (-64) := by
      simp [E₀K, WeierstrassCurve.map_Δ, hE₀Δ]
    have hc4' : E₀K.c₄ = f (-48) := by
      simp [E₀K, WeierstrassCurve.map_c₄, hE₀c₄]
    have hne : (E₀K.Δ' : K) ≠ 0 := hΔ'.symm ▸ h64ne
    have hmul : (E₀K.Δ' : K) * @WeierstrassCurve.j K _ E₀K hE₀ = E₀K.c₄ ^ 3 := by
      simpa [WeierstrassCurve.j] using mul_inv_cancel_left₀ hne (E₀K.c₄ ^ 3)
    apply mul_left_cancel₀ hne
    rw [hmul, hΔ', hc4']
    have : ((-48 : GaussianInt) ^ 3 : GaussianInt) = (-64) * 1728 := by norm_num
    rw [← map_pow, this, map_mul]
    congr 1
    exact map_ofNat f 1728
  · -- (x, y) ↦ (-x, i * y) preserves y^2 = x^3 + x
    intro x y hxy
    rw [WeierstrassCurve.Affine.equation_iff] at hxy ⊢
    simp only [zero_mul, add_zero, one_mul] at hxy ⊢
    have hi2 : (Zsqrtd.sqrtd : GaussianInt) ^ 2 = -1 := by ext <;> simp [sq]
    calc (Zsqrtd.sqrtd * y) ^ 2 = Zsqrtd.sqrtd ^ 2 * y ^ 2 := by ring
      _ = -(y ^ 2) := by rw [hi2]; ring
      _ = -(x ^ 3 + x) := by rw [hxy]
      _ = (-x) ^ 3 + -x := by ring
  · -- No elliptic curve over Z[i] has j = 1728
    intro E hE hj
    let EK : WeierstrassCurve K := E.map f
    have hEK : EK.IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
      exact hE.isUnit.map f
    have hne : (EK.Δ' : K) ≠ 0 := hEK.isUnit.ne_zero
    have hrel : (EK.Δ' : K) * @WeierstrassCurve.j K _ EK hEK = EK.c₄ ^ 3 := by
      simpa [WeierstrassCurve.j] using mul_inv_cancel_left₀ hne (EK.c₄ ^ 3)
    have hKeq : f (E.c₄ ^ 3) = f (1728 * E.Δ) := by
      rw [hj] at hrel
      simp only [EK, map_pow, map_mul, WeierstrassCurve.coe_Δ',
        WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄] at hrel ⊢
      have h1728 : f 1728 = (1728 : K) := map_ofNat f 1728
      rw [h1728, mul_comm]
      exact hrel.symm
    have hGeq : E.c₄ ^ 3 = 1728 * E.Δ := IsFractionRing.injective GaussianInt K hKeq
    exact MO155698.no_good_j1728 E hE.isUnit hGeq
