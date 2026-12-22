import OMAReductions.R_arxiv_1909_09275_R1

open Complex OMA.S_arxiv_1909_09275

namespace OMA.H1Aux1909


lemma poly_core (m1 m2 c s α β b1 b2 : ℝ) (hzc : c ^ 2 + s ^ 2 = 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h1 : α + β ≤ 1) (hbm : m1 ^ 2 + m2 ^ 2 ≤ b1 ^ 2 + b2 ^ 2) :
    0 ≤ 2 * ((α + β) ^ 2 * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2))) *
        ((m1 + α * ((m1 * c + m2 * s) - m1) - b1) ^ 2 + (m2 + α * ((m2 * c - m1 * s) - m2) - b2) ^ 2 +
          ((b1 - (m1 + β * ((m1 * c - m2 * s) - m1))) ^ 2 + (b2 - (m2 + β * ((m2 * c + m1 * s) - m2))) ^ 2)) -
        ((m1 + α * ((m1 * c + m2 * s) - m1) - b1) ^ 2 + (m2 + α * ((m2 * c - m1 * s) - m2) - b2) ^ 2 -
          ((b1 - (m1 + β * ((m1 * c - m2 * s) - m1))) ^ 2 + (b2 - (m2 + β * ((m2 * c + m1 * s) - m2))) ^ 2)) ^ 2 -
        ((α + β) ^ 2 * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2))) ^ 2 := by
  have hc : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
  have key : 2 * ((α + β) ^ 2 * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2))) *
        ((m1 + α * ((m1 * c + m2 * s) - m1) - b1) ^ 2 + (m2 + α * ((m2 * c - m1 * s) - m2) - b2) ^ 2 +
          ((b1 - (m1 + β * ((m1 * c - m2 * s) - m1))) ^ 2 + (b2 - (m2 + β * ((m2 * c + m1 * s) - m2))) ^ 2)) -
        ((m1 + α * ((m1 * c + m2 * s) - m1) - b1) ^ 2 + (m2 + α * ((m2 * c - m1 * s) - m2) - b2) ^ 2 -
          ((b1 - (m1 + β * ((m1 * c - m2 * s) - m1))) ^ 2 + (b2 - (m2 + β * ((m2 * c + m1 * s) - m2))) ^ 2)) ^ 2 -
        ((α + β) ^ 2 * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2))) ^ 2 =
      (8 * (1 - c) * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2)) * α * β * (α + β)) *
          (b1 ^ 2 + b2 ^ 2 - (m1 ^ 2 + m2 ^ 2)) +
        (4 * ((α + β) ^ 2 * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2)))
          - 8 * (1 - c) * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2)) * α * β * (α + β)
          - 4 * ((α * ((m1 * c + m2 * s) - m1) - β * ((m1 * c - m2 * s) - m1)) ^ 2 +
                 (α * ((m2 * c - m1 * s) - m2) - β * ((m2 * c + m1 * s) - m2)) ^ 2)) *
          ((b1 - m1) ^ 2 + (b2 - m2) ^ 2) +
        4 * ((b1 - m1) * (α * ((m2 * c - m1 * s) - m2) - β * ((m2 * c + m1 * s) - m2)) -
             (b2 - m2) * (α * ((m1 * c + m2 * s) - m1) - β * ((m1 * c - m2 * s) - m1))) ^ 2 := by
    ring
  have hK : 4 * ((α + β) ^ 2 * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2)))
          - 8 * (1 - c) * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2)) * α * β * (α + β)
          - 4 * ((α * ((m1 * c + m2 * s) - m1) - β * ((m1 * c - m2 * s) - m1)) ^ 2 +
                 (α * ((m2 * c - m1 * s) - m2) - β * ((m2 * c + m1 * s) - m2)) ^ 2)
        = 16 * α * β * (m1 ^ 2 + m2 ^ 2) * (1 - c) ^ 2 * (1 - α - β) := by
    have hs : s ^ 2 = 1 - c ^ 2 := by linarith
    ring_nf; rw [hs]; ring
  rw [key, hK]
  have h1c : 0 ≤ 1 - c := by linarith
  have : 0 ≤ 1 - α - β := by linarith
  have hL : 0 ≤ (m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2) := by positivity
  have := sub_nonneg.mpr hbm
  have : 0 ≤ 8 * (1 - c) * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2)) * α * β * (α + β) := by
    have : 0 ≤ α + β := by linarith
    positivity
  positivity

lemma real_final (P R T : ℝ) (hP : 0 ≤ P) (hR : 0 ≤ R) (hΔ : |P - R| ≤ T)
    (hG : 0 ≤ 2 * T ^ 2 * (P ^ 2 + R ^ 2) - (P ^ 2 - R ^ 2) ^ 2 - (T ^ 2) ^ 2) : T ≤ P + R := by
  have hT0 : 0 ≤ T := (abs_nonneg _).trans hΔ
  have hΔ2 : (P - R) ^ 2 ≤ T ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
  by_contra hlt
  push Not at hlt
  have hS2 : (P + R) ^ 2 < T ^ 2 := by nlinarith
  have hfac : 2 * T ^ 2 * (P ^ 2 + R ^ 2) - (P ^ 2 - R ^ 2) ^ 2 - (T ^ 2) ^ 2
      = ((P + R) ^ 2 - T ^ 2) * (T ^ 2 - (P - R) ^ 2) := by ring
  rw [hfac] at hG
  have h3 : T ^ 2 - (P - R) ^ 2 ≤ 0 := by
    by_contra h; push Not at h
    nlinarith
  nlinarith [mul_nonneg hP hR]

lemma core (m z b : ℂ) (α β : ℝ) (hz : ‖z‖ = 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (h1 : α + β ≤ 1)
    (hb : ‖m‖ ≤ ‖b‖) :
    (α + β) * ‖m * z - m‖ ≤
      ‖(m + (α:ℂ) * (m * (starRingEnd ℂ) z - m)) - b‖ + ‖b - (m + (β:ℂ) * (m * z - m))‖ := by
  have hl1 : ‖m * (starRingEnd ℂ) z - m‖ = ‖m * z - m‖ := by
    rw [show m * (starRingEnd ℂ) z - m = m * ((starRingEnd ℂ) (z - 1)) by simp [mul_sub],
      show m * z - m = m * (z - 1) by ring, norm_mul, norm_mul, Complex.norm_conj]
  have hxy : ‖(m + (α:ℂ) * (m * (starRingEnd ℂ) z - m)) - (m + (β:ℂ) * (m * z - m))‖ ≤
      (α + β) * ‖m * z - m‖ := by
    rw [show (m + (α:ℂ) * (m * (starRingEnd ℂ) z - m)) - (m + (β:ℂ) * (m * z - m)) =
      (α:ℂ) * (m * (starRingEnd ℂ) z - m) - (β:ℂ) * (m * z - m) by ring]
    calc _ ≤ ‖(α:ℂ) * (m * (starRingEnd ℂ) z - m)‖ + ‖(β:ℂ) * (m * z - m)‖ := norm_sub_le _ _
      _ = _ := by
        rw [norm_mul, norm_mul, hl1, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hα,
          Real.norm_of_nonneg hβ]; ring
  apply real_final _ _ _ (norm_nonneg _) (norm_nonneg _)
  · have := abs_norm_sub_norm_le ((m + (α:ℂ) * (m * (starRingEnd ℂ) z - m)) - b)
      ((m + (β:ℂ) * (m * z - m)) - b)
    rw [norm_sub_rev (m + (β:ℂ) * (m * z - m)) b] at this
    refine this.trans (le_trans (le_of_eq ?_) hxy)
    congr 1; ring
  · have hzc : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this; nlinarith
    have hbm : m.re ^ 2 + m.im ^ 2 ≤ b.re ^ 2 + b.im ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hb 2
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h
      nlinarith
    have h := poly_core m.re m.im z.re z.im α β b.re b.im hzc hα hβ h1 hbm
    have eT : ((α + β) * ‖m * z - m‖) ^ 2 =
        (α + β) ^ 2 * ((m.re ^ 2 + m.im ^ 2) * ((z.re - 1) ^ 2 + z.im ^ 2)) := by
      rw [mul_pow, Complex.sq_norm (m * z - m), Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.sub_im]; ring
    have xr : (m + (α:ℂ) * (m * (starRingEnd ℂ) z - m) - b).re =
        m.re + α * ((m.re * z.re + m.im * z.im) - m.re) - b.re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sub_im]; ring
    have xi : (m + (α:ℂ) * (m * (starRingEnd ℂ) z - m) - b).im =
        m.im + α * ((m.im * z.re - m.re * z.im) - m.im) - b.im := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sub_re]; ring
    have yr : (b - (m + (β:ℂ) * (m * z - m))).re =
        b.re - (m.re + β * ((m.re * z.re - m.im * z.im) - m.re)) := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im]; ring
    have yi : (b - (m + (β:ℂ) * (m * z - m))).im =
        b.im - (m.im + β * ((m.im * z.re + m.re * z.im) - m.im)) := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re]; ring
    have eP : ‖m + (α:ℂ) * (m * (starRingEnd ℂ) z - m) - b‖ ^ 2 =
        (m.re + α * ((m.re * z.re + m.im * z.im) - m.re) - b.re) ^ 2 +
        (m.im + α * ((m.im * z.re - m.re * z.im) - m.im) - b.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, xr, xi]; ring
    have eR : ‖b - (m + (β:ℂ) * (m * z - m))‖ ^ 2 =
        (b.re - (m.re + β * ((m.re * z.re - m.im * z.im) - m.re))) ^ 2 +
        (b.im - (m.im + β * ((m.im * z.re + m.re * z.im) - m.im))) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, yr, yi]; ring
    rw [eT, eP, eR]; exact h


namespace Aux

noncomputable def V (n : ℕ) (k : ℤ) : ℂ := exp (((2 * Real.pi * k / n : ℝ) : ℂ) * I)

lemma V_add (n : ℕ) (a b : ℤ) : V n (a + b) = V n a * V n b := by
  unfold V; rw [← exp_add]; congr 1; push_cast; ring

lemma V_mul_n (n : ℕ) (hn : n ≠ 0) (q : ℤ) : V n (n * q) = 1 := by
  unfold V
  have : ((2 * Real.pi * ((n * q : ℤ) : ℝ) / n : ℝ) : ℂ) * I = q * (2 * Real.pi * I) := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    push_cast; field_simp
  rw [this]; exact Complex.exp_int_mul_two_pi_mul_I q

lemma V_norm (n : ℕ) (k : ℤ) : ‖V n k‖ = 1 := by
  unfold V; exact Complex.norm_exp_ofReal_mul_I _

lemma V_re (n : ℕ) (k : ℤ) : (V n k).re = Real.cos (2 * Real.pi * k / n) := by
  unfold V; exact Complex.exp_ofReal_mul_I_re _

lemma V_im (n : ℕ) (k : ℤ) : (V n k).im = Real.sin (2 * Real.pi * k / n) := by
  unfold V; exact Complex.exp_ofReal_mul_I_im _

lemma V_mem (n : ℕ) (hn : n ≠ 0) (k : ℤ) : V n k ∈ poly n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set j := (k % (n : ℤ)).toNat with hj
  have hj0 : (0 : ℤ) ≤ k % n := Int.emod_nonneg _ (by omega)
  have hjn : j < n := by have := Int.emod_lt_of_pos k hn'; omega
  have hk : k = (j : ℤ) + n * (k / n) := by
    have := Int.emod_add_mul_ediv k n; omega
  have : V n k = vtx n j := by
    rw [hk, V_add, V_mul_n n hn, mul_one]
    unfold V vtx; congr 1; push_cast; ring
  rw [this]
  exact subset_convexHull ℝ _ ⟨⟨j, hjn⟩, rfl⟩

/-- the cosine bound at odd multiples of π/n -/
lemma cos_odd_le (n : ℕ) (hn : 1 ≤ n) (m : ℤ) :
    Real.cos ((2 * m - 1) * Real.pi / n) ≤ Real.cos (Real.pi / n) := by
  have hn' : (0 : ℤ) < 2 * n := by omega
  set e := (2 * m - 1) % (2 * (n : ℤ))
  set q := (2 * m - 1) / (2 * (n : ℤ))
  have he := Int.emod_add_mul_ediv (2 * m - 1) (2 * n)
  have he0 : 0 ≤ e := Int.emod_nonneg _ (by omega)
  have he1 : e < 2 * n := Int.emod_lt_of_pos _ hn'
  have h2 : e + 2 * ((n:ℤ) * q) = 2 * m - 1 := by linarith [he]
  have hodd : e % 2 = 1 := by
    generalize (n:ℤ) * q = pp at h2; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcos : Real.cos ((2 * m - 1) * Real.pi / n) = Real.cos (e * Real.pi / n) := by
    have : ((2 * m - 1 : ℤ) : ℝ) = (e : ℝ) + 2 * n * q := by exact_mod_cast he.symm
    have h2 : (2 * (m : ℝ) - 1) * Real.pi / n = e * Real.pi / n + q * (2 * Real.pi) := by
      have h3 : (2 * (m : ℝ) - 1) = (e : ℝ) + 2 * n * q := by exact_mod_cast this
      rw [h3]; field_simp; try ring
    rw [h2, Real.cos_add_int_mul_two_pi]
  rw [hcos]
  have hπ := Real.pi_pos
  by_cases hle : e ≤ n
  · apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hnR]; have : (e : ℝ) ≤ n := by exact_mod_cast hle
      nlinarith
    · rw [div_le_div_iff_of_pos_right hnR]
      have : (1 : ℝ) ≤ e := by exact_mod_cast (show (1:ℤ) ≤ e by omega)
      nlinarith
  · have : Real.cos (e * Real.pi / n) = Real.cos ((2 * n - e) * Real.pi / n) := by
      rw [← Real.cos_neg, show (2 * n - e) * Real.pi / n = -(e * Real.pi / n) + 2 * Real.pi by
        field_simp; ring, Real.cos_add_two_pi]
    rw [this]
    have h1 : (1 : ℝ) ≤ 2 * n - e := by
      have : (e : ℤ) ≤ 2 * n - 1 := by omega
      have : (e : ℝ) ≤ 2 * n - 1 := by exact_mod_cast this
      linarith
    have h2 : (2 * n - e : ℝ) ≤ n := by
      have : (n : ℝ) < e := by exact_mod_cast (show (n:ℤ) < e by omega)
      linarith
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hnR]; nlinarith
    · rw [div_le_div_iff_of_pos_right hnR]; nlinarith

lemma halfplane (n : ℕ) (φ c : ℝ)
    (h : ∀ j : ℕ, j < n → Real.cos (2 * Real.pi * j / n - φ) ≤ c) :
    ∀ z ∈ poly n, z.re * Real.cos φ + z.im * Real.sin φ ≤ c := by
  intro z hz
  have hS : Convex ℝ {z : ℂ | z.re * Real.cos φ + z.im * Real.sin φ ≤ c} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at *
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hsub : Set.range (fun j : Fin n => vtx n j) ⊆ {z : ℂ | z.re * Real.cos φ + z.im * Real.sin φ ≤ c} := by
    rintro _ ⟨j, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have : vtx n j = V n (j : ℕ) := by unfold V vtx; congr 1; push_cast; ring
    rw [this, V_re, V_im]
    have := h j j.2
    rw [Real.cos_sub] at this
    push_cast at this ⊢
    linarith
  exact convexHull_min hsub hS hz

lemma disk (n : ℕ) (hn : 1 ≤ n) (w : ℂ) (hw : ‖w‖ < Real.cos (Real.pi / n)) : w ∈ poly n := by
  by_contra hwn
  have hcl : IsClosed (poly n) := by
    unfold poly; exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range fun j : Fin n => vtx n j)).isClosed
  obtain ⟨f, u, hfu, huw⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hwn
  set A := f 1
  set B := f I
  have hf : ∀ z : ℂ, f z = A * z.re + B * z.im := by
    intro z
    have : z = z.re • (1 : ℂ) + z.im • I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  set g : ℂ := ⟨A, B⟩
  set ρ := ‖g‖
  set φ := Complex.arg g
  have hA : A = ρ * Real.cos φ := (Complex.norm_mul_cos_arg g).symm
  have hB : B = ρ * Real.sin φ := (Complex.norm_mul_sin_arg g).symm
  have hρ : 0 ≤ ρ := norm_nonneg _
  -- choose a vertex
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set k : ℤ := ⌊φ * n / (2 * Real.pi) + 1 / 2⌋
  have hk1 := Int.floor_le (φ * n / (2 * Real.pi) + 1 / 2)
  have hk2 := Int.lt_floor_add_one (φ * n / (2 * Real.pi) + 1 / 2)
  have hπ := Real.pi_pos
  have hangle : |2 * Real.pi * k / n - φ| ≤ Real.pi / n := by
    rw [abs_le]
    have e : 2 * Real.pi * k / n - φ = (2 * Real.pi / n) * (k - φ * n / (2 * Real.pi)) := by
      field_simp
    rw [e]
    have hpos : 0 < 2 * Real.pi / n := by positivity
    constructor
    · have : -(1/2 : ℝ) ≤ k - φ * n / (2 * Real.pi) := by linarith
      have := mul_le_mul_of_nonneg_left this hpos.le
      have e2 : 2 * Real.pi / n * (-(1/2 : ℝ)) = -(Real.pi / n) := by ring
      linarith
    · have : k - φ * n / (2 * Real.pi) ≤ 1/2 := by linarith
      have := mul_le_mul_of_nonneg_left this hpos.le
      have e2 : 2 * Real.pi / n * (1/2 : ℝ) = Real.pi / n := by ring
      linarith
  have hcosk : Real.cos (Real.pi / n) ≤ Real.cos (2 * Real.pi * k / n - φ) := by
    rw [← Real.cos_abs (2 * Real.pi * k / n - φ)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) _ hangle
    rw [div_le_iff₀ hnR]; have : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hvk : f (V n k) = ρ * Real.cos (2 * Real.pi * k / n - φ) := by
    rw [hf, V_re, V_im, hA, hB, Real.cos_sub]; ring
  have hvmem := V_mem n (by omega) k
  have h1 := hfu _ hvmem
  have hfw : f w ≤ ρ * ‖w‖ := by
    rw [hf]
    have hsq : (A * w.re + B * w.im) ^ 2 ≤ (ρ * ‖w‖) ^ 2 := by
      have : ρ ^ 2 = A ^ 2 + B ^ 2 := by
        simp only [ρ, g]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [mul_pow, this, Complex.sq_norm w, Complex.normSq_apply]; nlinarith [sq_nonneg (A * w.im - B * w.re)]
    nlinarith [mul_nonneg hρ (norm_nonneg w)]
  have : ρ * ‖w‖ ≤ ρ * Real.cos (Real.pi / n) := mul_le_mul_of_nonneg_left hw.le hρ
  have : ρ * Real.cos (Real.pi / n) ≤ ρ * Real.cos (2 * Real.pi * k / n - φ) :=
    mul_le_mul_of_nonneg_left hcosk hρ
  linarith

end Aux

namespace Aux

noncomputable def M (n : ℕ) (k : ℤ) : ℂ := (V n k + V n (k + 1)) / 2

lemma V_zero (n : ℕ) : V n 0 = 1 := by unfold V; simp

lemma M_eq (n : ℕ) (k : ℤ) : M n k = V n k * M n 0 := by
  unfold M; rw [V_add n k 1, V_zero, zero_add]; ring

lemma M_succ (n : ℕ) (k : ℤ) : M n (k + 1) = M n k * V n 1 := by
  rw [M_eq, M_eq n k, V_add]; ring

lemma M_sub (n : ℕ) (k : ℤ) : M n (k + 1) - M n k = V n k * (M n 1 - M n 0) := by
  rw [M_eq n (k+1), M_eq n k, M_eq n 1, V_add]; ring

lemma M_periodic (n : ℕ) (hn : n ≠ 0) (k : ℤ) : M n (k + 2 * n) = M n k := by
  rw [M_eq, M_eq n k, V_add, show (2 * n : ℤ) = n * 2 by ring, V_mul_n n hn, mul_one]

lemma M0_eq (n : ℕ) : M n 0 = exp (((Real.pi / n : ℝ) : ℂ) * I) * (Real.cos (Real.pi / n) : ℂ) := by
  apply Complex.ext
  · simp only [M, Complex.div_re, Complex.add_re, V_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [zero_add, Int.cast_zero, Int.cast_one, mul_zero, zero_div, Real.cos_zero]
    have : 2 * Real.pi * 1 / n = 2 * (Real.pi / n) := by ring
    rw [this, Real.cos_two_mul]; norm_num; ring
  · simp only [M, Complex.div_im, Complex.add_im, V_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [zero_add, Int.cast_zero, Int.cast_one, mul_zero, zero_div, Real.sin_zero]
    have : 2 * Real.pi * 1 / n = 2 * (Real.pi / n) := by ring
    rw [this, Real.sin_two_mul]; norm_num; ring

lemma r_pos (n : ℕ) (hn : 3 ≤ n) : 0 < Real.cos (Real.pi / n) := by
  apply Real.cos_pos_of_mem_Ioo
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  constructor
  · have : 0 < Real.pi / n := by positivity
    linarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

lemma M_norm (n : ℕ) (hn : 3 ≤ n) (k : ℤ) : ‖M n k‖ = Real.cos (Real.pi / n) := by
  rw [M_eq, norm_mul, V_norm, M0_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (r_pos n hn).le]; ring

lemma M_mem (n : ℕ) (hn : n ≠ 0) (k : ℤ) : M n k ∈ poly n := by
  have := (convex_convexHull ℝ (Set.range fun j : Fin n => vtx n j)).add_smul_sub_mem
    (V_mem n hn k) (V_mem n hn (k + 1)) (t := 1/2) ⟨by norm_num, by norm_num⟩
  rw [show M n k = V n k + (1/2 : ℝ) • (V n (k + 1) - V n k) by
    unfold M; rw [Complex.real_smul]; push_cast; ring]
  exact this

lemma M_frontier (n : ℕ) (hn : 3 ≤ n) (k : ℤ) : M n k ∈ bdry n := by
  have hn0 : n ≠ 0 := by omega
  refine ⟨subset_closure (M_mem n hn0 k), fun hint => ?_⟩
  set φ : ℝ := (2 * k + 1) * Real.pi / n
  set r := Real.cos (Real.pi / n)
  have hMk : M n k = exp ((φ : ℂ) * I) * (r : ℂ) := by
    rw [M_eq, M0_eq, ← mul_assoc]; unfold V; rw [← exp_add]; congr 2; push_cast
    simp only [φ]; push_cast; ring
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  set w := exp ((φ : ℂ) * I) * ((r + ε / 2 : ℝ) : ℂ)
  have hw : w ∈ poly n := by
    apply interior_subset; apply hball
    rw [Metric.mem_ball, dist_eq_norm, hMk, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show r + ε / 2 - r = ε / 2 by ring, abs_of_pos (by positivity)]; linarith
  have hhp := halfplane n φ r (fun j _ => by
    have : 2 * Real.pi * j / n - φ = (2 * ((j : ℤ) - k : ℤ) - 1) * Real.pi / n := by
      simp only [φ]; push_cast; ring
    rw [this]; exact cos_odd_le n (by omega) _) w hw
  simp only [w, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im] at hhp
  have : (Real.cos φ * (r + ε / 2) - Real.sin φ * 0) * Real.cos φ +
      (Real.cos φ * 0 + Real.sin φ * (r + ε / 2)) * Real.sin φ = r + ε / 2 := by
    have := Real.sin_sq_add_cos_sq φ; linear_combination (r + ε / 2) * this
  linarith

lemma frontier_norm (n : ℕ) (hn : 3 ≤ n) (b : ℂ) (hb : b ∈ bdry n) :
    Real.cos (Real.pi / n) ≤ ‖b‖ := by
  by_contra h
  push Not at h
  apply hb.2
  have : Metric.ball (0 : ℂ) (Real.cos (Real.pi / n)) ⊆ poly n := fun w hw =>
    disk n (by omega) w (by simpa using hw)
  exact interior_maximal this Metric.isOpen_ball (by simpa using h)

noncomputable def ℓ (n : ℕ) : ℝ := ‖M n 1 - M n 0‖

lemma ℓ_pos (n : ℕ) (hn : 3 ≤ n) : 0 < ℓ n := by
  unfold ℓ
  rw [show M n 1 - M n 0 = M n 0 * (V n 1 - 1) by
    rw [show (1 : ℤ) = 0 + 1 by norm_num, M_succ]; ring, norm_mul, M_norm n hn]
  apply mul_pos (r_pos n hn)
  rw [norm_pos_iff, sub_ne_zero]
  intro h
  have := congrArg Complex.re h
  rw [V_re, Complex.one_re] at this
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  have : Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / n) < Real.cos 0 := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    · rw [div_le_iff₀ (by linarith)]; push_cast; nlinarith
    · push_cast; positivity
  rw [Real.cos_zero] at this; linarith

lemma M_dist (n : ℕ) (k : ℤ) : ‖M n (k + 1) - M n k‖ = ℓ n := by
  rw [M_sub, norm_mul, V_norm, one_mul]; rfl

noncomputable def pos (n : ℕ) (t : ℝ) : ℂ :=
  M n ⌊t / ℓ n⌋ + ((Int.fract (t / ℓ n) : ℝ) : ℂ) * (M n (⌊t / ℓ n⌋ + 1) - M n ⌊t / ℓ n⌋)

lemma pos_mem (n : ℕ) (hn : n ≠ 0) (t : ℝ) : pos n t ∈ poly n := by
  have := (convex_convexHull ℝ (Set.range fun j : Fin n => vtx n j)).add_smul_sub_mem
    (M_mem n hn ⌊t / ℓ n⌋) (M_mem n hn (⌊t / ℓ n⌋ + 1)) (t := Int.fract (t / ℓ n))
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [Complex.real_smul] at this; exact this

noncomputable def γ (n : ℕ) (hn : n ≠ 0) (t : ℝ) : Pt n :=
  (⟨pos n t, pos_mem n hn t⟩, decide (⌊t / ℓ n⌋ % 2 = 0))

lemma D_symm (n : ℕ) (x y : Pt n) : D n x y = D n y x := by
  unfold D
  by_cases h : x.2 = y.2
  · rw [if_pos h, if_pos h.symm, norm_sub_rev]
  · rw [if_neg h, if_neg (Ne.symm h)]
    congr 1; ext b; rw [add_comm, norm_sub_rev, norm_sub_rev (b : ℂ)]

lemma key (n : ℕ) (hn : 3 ≤ n) (s t : ℝ) (hst : s ≤ t) (h : t - s ≤ ℓ n) :
    D n (γ n (by omega) s) (γ n (by omega) t) = t - s := by
  have hℓ := ℓ_pos n hn
  set u := s / ℓ n with hu
  set v := t / ℓ n with hv
  have huv : u ≤ v := div_le_div_of_nonneg_right hst hℓ.le
  have hvu : v ≤ u + 1 := by
    rw [hu, hv, div_add_one hℓ.ne', div_le_div_iff_of_pos_right hℓ]; linarith
  have htsv : t - s = (v - u) * ℓ n := by rw [hu, hv]; field_simp
  set k := ⌊u⌋ with hk
  set k' := ⌊v⌋ with hk'
  have hkk : k ≤ k' := Int.floor_mono huv
  have hk'k : k' < k + 2 := by
    rw [hk', Int.floor_lt]; have := Int.lt_floor_add_one u; push_cast; linarith
  have hfu : Int.fract u = u - k := rfl
  have hfv : Int.fract v = v - k' := rfl
  have hfu0 := Int.fract_nonneg u
  have hfu1 := Int.fract_lt_one u
  have hfv0 := Int.fract_nonneg v
  have hfv1 := Int.fract_lt_one v
  rcases (show k' = k ∨ k' = k + 1 by omega) with he | he
  · -- same segment
    unfold D
    have hsheet : (γ n (by omega) s).2 = (γ n (by omega) t).2 := by
      simp only [γ]; rw [← hu, ← hv, ← hk, ← hk', he]
    rw [if_pos hsheet]
    show ‖pos n s - pos n t‖ = t - s
    unfold pos
    rw [← hu, ← hv, ← hk, ← hk', he]
    rw [show M n k + ((Int.fract u : ℝ) : ℂ) * (M n (k + 1) - M n k) -
        (M n k + ((Int.fract v : ℝ) : ℂ) * (M n (k + 1) - M n k)) =
        ((Int.fract u - Int.fract v : ℝ) : ℂ) * (M n (k + 1) - M n k) by push_cast; ring]
    rw [norm_mul, M_dist, Complex.norm_real, Real.norm_eq_abs, htsv, hfu, hfv, he]
    rw [abs_of_nonpos (by linarith)]; ring
  · unfold D
    have hsheet : ¬ (γ n (by omega) s).2 = (γ n (by omega) t).2 := by
      simp only [γ]; rw [← hu, ← hv, ← hk, ← hk', he]
      simp only [decide_eq_decide]; omega
    rw [if_neg hsheet]
    set m := M n (k + 1)
    set z := V n 1
    have hz : ‖z‖ = 1 := V_norm n 1
    have hmc : m * (starRingEnd ℂ) z = M n k := by
      simp only [m, z]; rw [M_succ, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, V_norm]
      simp
    have hmz : m * z = M n (k + 1 + 1) := (M_succ n (k + 1)).symm
    set α := 1 - Int.fract u
    set β := Int.fract v
    have hx : pos n s = m + (α : ℂ) * (m * (starRingEnd ℂ) z - m) := by
      unfold pos; rw [← hu, ← hk, hmc]; simp only [α, m]; push_cast; ring
    have hy : pos n t = m + (β : ℂ) * (m * z - m) := by
      unfold pos; rw [← hv, ← hk', hmz, he]
    have hmzℓ : ‖m * z - m‖ = ℓ n := by rw [hmz]; exact M_dist n (k + 1)
    have hk'R : (k' : ℝ) = k + 1 := by rw [he]; push_cast; ring
    have hαβ : α + β = v - u := by
      show 1 - Int.fract u + β = v - u
      linarith [hfu, hfv]
    have hα : 0 ≤ α := by simp only [α]; linarith
    have hβ : 0 ≤ β := hfv0
    have hmb : m ∈ bdry n := M_frontier n hn (k + 1)
    show (⨅ b : bdry n, ‖pos n s - (b : ℂ)‖ + ‖(b : ℂ) - pos n t‖) = t - s
    rw [hx, hy]
    apply le_antisymm
    · refine (ciInf_le ⟨0, by rintro _ ⟨b, rfl⟩; positivity⟩ ⟨m, hmb⟩).trans (le_of_eq ?_)
      simp only
      rw [show m + (α : ℂ) * (m * (starRingEnd ℂ) z - m) - m = (α : ℂ) * (M n k - m) by rw [hmc]; ring,
        show m - (m + (β : ℂ) * (m * z - m)) = -((β : ℂ) * (m * z - m)) by ring, norm_neg,
        norm_mul, norm_mul, hmzℓ, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hα,
        Real.norm_of_nonneg hβ, norm_sub_rev, M_dist, htsv, ← hαβ]; ring
    · haveI : Nonempty (bdry n) := ⟨⟨m, hmb⟩⟩
      apply le_ciInf
      intro b
      have := core m z b α β hz hα hβ (by rw [hαβ]; linarith)
        (by rw [M_norm n hn]; exact frontier_norm n hn b b.2)
      rw [hmzℓ, hαβ, ← htsv] at this
      exact this

theorem main_H1 : ∀ n : ℕ, 3 ≤ n → ∃ (γ : ℝ → Pt n) (L : ℝ), IsKGeod n (2 * n) γ L := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hℓ := ℓ_pos n hn
  refine ⟨γ n hn0, 2 * n * ℓ n, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  · intro t
    have hfl : ⌊(t + 2 * n * ℓ n) / ℓ n⌋ = ⌊t / ℓ n⌋ + 2 * n := by
      rw [show (t + 2 * n * ℓ n) / ℓ n = t / ℓ n + ((2 * n : ℤ) : ℝ) by
        field_simp; push_cast; ring, Int.floor_add_intCast]
    have hfr : Int.fract ((t + 2 * n * ℓ n) / ℓ n) = Int.fract (t / ℓ n) := by
      rw [show (t + 2 * n * ℓ n) / ℓ n = t / ℓ n + ((2 * n : ℤ) : ℝ) by
        field_simp; push_cast; ring, Int.fract_add_intCast]
    unfold D
    have hsheet : (γ n hn0 (t + 2 * n * ℓ n)).2 = (γ n hn0 t).2 := by
      simp only [γ]; rw [hfl]; simp only [decide_eq_decide]; omega
    rw [if_pos hsheet]
    show ‖pos n (t + 2 * n * ℓ n) - pos n t‖ = 0
    unfold pos
    rw [hfl, hfr, M_periodic n hn0, show ⌊t / ℓ n⌋ + 2 * n + 1 = ⌊t / ℓ n⌋ + 1 + 2 * n by ring,
      M_periodic n hn0, sub_self, norm_zero]
  · intro s t hst
    have hw : 2 * n * ℓ n / ((2 * n : ℕ) : ℝ) = ℓ n := by
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      push_cast; field_simp
    rw [hw] at hst
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (by linarith)] at hst ⊢
      rw [key n hn s t h (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)] at hst ⊢
      rw [D_symm, key n hn t s h hst]

end Aux

end OMA.H1Aux1909

theorem OMA.solution : OMA.R_arxiv_1909_09275_R1.H1 := OMA.H1Aux1909.Aux.main_H1
