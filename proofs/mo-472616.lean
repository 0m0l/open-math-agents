import OMAStatements.S_mo_472616
import Mathlib

/-!
Proof. Expand `₁F₁(a; c; xs + y)` by the binomial theorem into the double series
`∑_{m,n} (a)_{m+n}/(c)_{m+n} · (xs)^m/m! · y^n/n!` (nonnegative terms), integrate term by term
against `s^(b-1) e^(-s)` on `(0, ∞)` (`integral_tsum_of_summable_integral_norm`), and use
`∫₀^∞ s^(b+m-1) e^(-s) ds = Γ(b+m) = (b)_m Γ(b)`. Summability of all the double series follows
from `(q)_k/(p)_k ≤ C r^k` for any `r > 1` (the ratio `(q+k)/(p+k)` tends to `1`).
-/

namespace OMA.P472616

open OMA.S_mo_472616 MeasureTheory Set Finset Nat

lemma poch_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < poch q n := ascPochhammer_pos n q hq

lemma poch_succ (q : ℝ) (n : ℕ) : poch q (n + 1) = poch q n * (q + n) :=
  ascPochhammer_succ_eval n q

lemma poch_one (n : ℕ) : poch 1 n = (n ! : ℝ) := ascPochhammer_eval_one ℝ n

lemma gamma_add {b : ℝ} (hb : 0 < b) (m : ℕ) : Real.Gamma (b + m) = poch b m * Real.Gamma b := by
  induction m with
  | zero => simp [poch]
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, poch_succ]
    ring

lemma ratio_bound {a c r : ℝ} (ha : 0 < a) (hc : 0 < c) (hr : 1 < r) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, poch a k / poch c k ≤ C * r ^ k := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((a - r * c) / (r - 1))
  set ρ : ℕ → ℝ := fun k => poch a k / poch c k with hρ
  have hρpos : ∀ k, 0 ≤ ρ k := fun k => (div_pos (poch_pos ha k) (poch_pos hc k)).le
  have hstep : ∀ k, K ≤ k → ρ (k + 1) ≤ ρ k * r := by
    intro k hk
    have hk' : (a - r * c) / (r - 1) ≤ k := le_trans hK (by exact_mod_cast hk)
    rw [div_le_iff₀ (by linarith)] at hk'
    have h1 : a + k ≤ r * (c + k) := by nlinarith
    have hpc := poch_pos hc k
    have hpa := poch_pos ha k
    have hck : (0 : ℝ) < c + k := by positivity
    have e : ρ (k + 1) = ρ k * ((a + k) / (c + k)) := by
      simp only [hρ, poch_succ]
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (hρpos k)
    rw [div_le_iff₀ hck]
    linarith
  have hgeo : ∀ d, ρ (K + d) ≤ ρ K * r ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      calc ρ (K + (d + 1)) = ρ ((K + d) + 1) := rfl
        _ ≤ ρ (K + d) * r := hstep _ (by omega)
        _ ≤ ρ K * r ^ d * r := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = ρ K * r ^ (d + 1) := by ring
  set C := ∑ j ∈ range (K + 1), ρ j / r ^ j with hC
  have hCnn : 0 ≤ C := Finset.sum_nonneg fun j _ => div_nonneg (hρpos j) (by positivity)
  have hsmall : ∀ k, k ≤ K → ρ k ≤ C * r ^ k := by
    intro k hk
    have := Finset.single_le_sum (f := fun j => ρ j / r ^ j)
      (fun j _ => div_nonneg (hρpos j) (by positivity)) (Finset.mem_range.2 (by omega : k < K + 1))
    rwa [div_le_iff₀ (by positivity)] at this
  refine ⟨C, hCnn, fun k => ?_⟩
  show ρ k ≤ C * r ^ k
  by_cases hk : k ≤ K
  · exact hsmall k hk
  · obtain ⟨d, rfl⟩ : ∃ d, k = K + d := ⟨k - K, by omega⟩
    calc ρ (K + d) ≤ ρ K * r ^ d := hgeo d
      _ ≤ C * r ^ K * r ^ d := mul_le_mul_of_nonneg_right (hsmall K le_rfl) (by positivity)
      _ = C * r ^ (K + d) := by ring

/-- Reindex a summable double series by antidiagonals. -/
lemma tsum_antidiag {u : ℕ × ℕ → ℝ} (hu : Summable u) :
    ∑' p, u p = ∑' k, ∑ p ∈ antidiagonal k, u p := by
  have hs : Summable (u ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).summable_iff.2 hu
  conv_rhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).tsum_eq u]
  exact hs.tsum_sigma' (fun n => (hasSum_fintype _).summable)

lemma binom_div (u v : ℝ) (k : ℕ) :
    (u + v) ^ k / (k ! : ℝ) = ∑ p ∈ antidiagonal k, u ^ p.1 / (p.1 ! : ℝ) * (v ^ p.2 / (p.2 ! : ℝ)) := by
  rw [(Commute.all u v).add_pow', Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  subst hp
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p.1 p.2)
  rw [Nat.add_sub_cancel_left] at hc
  have hc' : ((p.1 + p.2).choose p.1 : ℝ) * (p.1 ! : ℝ) * (p.2 ! : ℝ) = ((p.1 + p.2) ! : ℝ) := by
    exact_mod_cast hc
  rw [nsmul_eq_mul, ← hc']
  have h1 : (p.1 ! : ℝ) ≠ 0 := by positivity
  have h2 : (p.2 ! : ℝ) ≠ 0 := by positivity
  have h3 : ((p.1 + p.2).choose p.1 : ℝ) ≠ 0 := by
    have := Nat.choose_pos (Nat.le_add_right p.1 p.2)
    positivity
  field_simp

/-- The terms of the pointwise double series. -/
noncomputable def G (a c x y s : ℝ) (p : ℕ × ℕ) : ℝ :=
  poch a (p.1 + p.2) / poch c (p.1 + p.2) * ((x * s) ^ p.1 / (p.1 ! : ℝ)) * (y ^ p.2 / (p.2 ! : ℝ))

lemma G_nonneg {a c x y s : ℝ} (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (p : ℕ × ℕ) : 0 ≤ G a c x y s p := by
  have := poch_pos ha (p.1 + p.2)
  have := poch_pos hc (p.1 + p.2)
  unfold G
  positivity

lemma G_summable {a c x y s : ℝ} (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 ≤ s) : Summable (G a c x y s) := by
  obtain ⟨C, hC, hbd⟩ := ratio_bound ha hc (by norm_num : (1 : ℝ) < 2)
  have hsum : Summable fun p : ℕ × ℕ =>
      C * ((2 * (x * s)) ^ p.1 / (p.1 ! : ℝ) * ((2 * y) ^ p.2 / (p.2 ! : ℝ))) :=
    ((Real.summable_pow_div_factorial _).mul_of_nonneg (Real.summable_pow_div_factorial _)
      (fun _ => by positivity) (fun _ => by positivity)).mul_left C
  refine Summable.of_nonneg_of_le (G_nonneg ha hc hx hy hs) (fun p => ?_) hsum
  unfold G
  have h := hbd (p.1 + p.2)
  have e : C * ((2 * (x * s)) ^ p.1 / (p.1 ! : ℝ) * ((2 * y) ^ p.2 / (p.2 ! : ℝ))) =
      (C * 2 ^ (p.1 + p.2)) * ((x * s) ^ p.1 / (p.1 ! : ℝ)) * (y ^ p.2 / (p.2 ! : ℝ)) := by
    rw [mul_pow, mul_pow, pow_add]
    ring
  rw [e]
  gcongr

lemma expand {a c x y s : ℝ} (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    hyp1F1 a c (x * s + y) = ∑' p, G a c x y s p := by
  rw [tsum_antidiag (G_summable ha hc hx hy hs), hyp1F1]
  congr 1
  funext k
  have : ∀ p ∈ antidiagonal k, G a c x y s p =
      poch a k / poch c k * ((x * s) ^ p.1 / (p.1 ! : ℝ) * (y ^ p.2 / (p.2 ! : ℝ))) := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    unfold G
    rw [hp]
    ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ← binom_div, mul_div_assoc]

/-- The terms of the Humbert series. -/
noncomputable def Φt (a b c x y : ℝ) (p : ℕ × ℕ) : ℝ :=
  poch a (p.1 + p.2) * poch b p.1 /
      (poch c (p.1 + p.2) * (Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ)) *
    x ^ p.1 * y ^ p.2

lemma Φt_nonneg {a b c x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (p : ℕ × ℕ) : 0 ≤ Φt a b c x y p := by
  have := poch_pos ha (p.1 + p.2)
  have := poch_pos hc (p.1 + p.2)
  have := poch_pos hb p.1
  unfold Φt
  positivity

lemma Φt_summable {a b c x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x)
    (hx1 : x < 1) (hy : 0 ≤ y) : Summable (Φt a b c x y) := by
  set r := Real.sqrt (2 / (1 + x)) with hr
  have hr2 : r ^ 2 = 2 / (1 + x) := Real.sq_sqrt (by positivity)
  have hr1 : 1 < r := by
    rw [hr, Real.lt_sqrt (by norm_num), lt_div_iff₀ (by linarith)]
    linarith
  have hq : r ^ 2 * x < 1 := by
    rw [hr2, div_mul_eq_mul_div, div_lt_one (by linarith)]
    linarith
  obtain ⟨C1, hC1, hb1⟩ := ratio_bound ha hc hr1
  obtain ⟨C2, hC2, hb2⟩ := ratio_bound hb one_pos hr1
  have hsum : Summable fun p : ℕ × ℕ =>
      (C1 * C2) * ((r ^ 2 * x) ^ p.1 * ((r * y) ^ p.2 / (p.2 ! : ℝ))) :=
    ((summable_geometric_of_lt_one (by positivity) hq).mul_of_nonneg
      (Real.summable_pow_div_factorial _) (fun _ => by positivity)
      (fun _ => by positivity)).mul_left (C1 * C2)
  refine Summable.of_nonneg_of_le (Φt_nonneg ha hb hc hx.le hy) (fun p => ?_) hsum
  have e : Φt a b c x y p = poch a (p.1 + p.2) / poch c (p.1 + p.2) *
      (poch b p.1 / poch 1 p.1) * x ^ p.1 * (y ^ p.2 / (p.2 ! : ℝ)) := by
    have := poch_pos hc (p.1 + p.2)
    have h1 : (p.1 ! : ℝ) ≠ 0 := by positivity
    have h2 : (p.2 ! : ℝ) ≠ 0 := by positivity
    rw [poch_one]
    unfold Φt
    field_simp
  have e2 : (C1 * C2) * ((r ^ 2 * x) ^ p.1 * ((r * y) ^ p.2 / (p.2 ! : ℝ))) =
      (C1 * r ^ (p.1 + p.2)) * (C2 * r ^ p.1) * x ^ p.1 * (y ^ p.2 / (p.2 ! : ℝ)) := by
    rw [mul_pow, mul_pow, pow_add, ← pow_mul]
    ring
  rw [e, e2]
  have := poch_pos ha (p.1 + p.2)
  have := poch_pos hc (p.1 + p.2)
  have := poch_pos hb p.1
  have := poch_pos one_pos p.1
  have A1 := hb1 (p.1 + p.2)
  have A2 := hb2 p.1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul A1 A2 (by positivity) (by positivity)) (by positivity)) (by positivity)

end OMA.P472616

open OMA.P472616 OMA.S_mo_472616 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_472616.main := by
  intro a b c x y ha hb hc hx0 hx1 hy
  have hΓ : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  set F : ℕ × ℕ → ℝ → ℝ := fun p s => s ^ (b - 1) * Real.exp (-s) * G a c x y s p with hF
  -- constants
  set K : ℕ × ℕ → ℝ := fun p => poch a (p.1 + p.2) / poch c (p.1 + p.2) * (x ^ p.1 / (Nat.factorial p.1 : ℝ)) *
      (y ^ p.2 / (Nat.factorial p.2 : ℝ)) with hK
  have hFeq : ∀ p, ∀ s ∈ Ioi (0 : ℝ),
      F p s = K p * (Real.exp (-s) * s ^ ((b + p.1) - 1)) := by
    intro p s hs
    have hs0 : s ≠ 0 := (ne_of_gt hs)
    simp only [hF, hK, G]
    rw [show (b + (p.1 : ℝ)) - 1 = (b - 1) + p.1 by ring, Real.rpow_add_natCast hs0, mul_pow]
    ring
  have hint : ∀ p, Integrable (F p) (volume.restrict (Ioi 0)) := by
    intro p
    have h := (Real.GammaIntegral_convergent (by positivity : 0 < b + p.1)).const_mul (K p)
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hFeq p s hs).symm
  have hval : ∀ p, ∫ s in Ioi (0 : ℝ), F p s = Real.Gamma b * Φt a b c x y p := by
    intro p
    rw [setIntegral_congr_fun measurableSet_Ioi (hFeq p), integral_const_mul,
      ← Real.Gamma_eq_integral (by positivity), gamma_add hb]
    have := poch_pos hc (p.1 + p.2)
    have h1 : (Nat.factorial p.1 : ℝ) ≠ 0 := by positivity
    have h2 : (Nat.factorial p.2 : ℝ) ≠ 0 := by positivity
    simp only [hK, Φt]
    field_simp
  have hnorm : ∀ p, ∫ s in Ioi (0 : ℝ), ‖F p s‖ = Real.Gamma b * Φt a b c x y p := by
    intro p
    rw [← hval p]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : (0 : ℝ) ≤ s := le_of_lt hs
    refine Real.norm_of_nonneg ?_
    simp only [hF]
    have := G_nonneg ha hc hx0.le hy.le hs' p
    have := Real.rpow_nonneg hs' (b - 1)
    positivity
  have hsum : Summable fun p => ∫ s in Ioi (0 : ℝ), ‖F p s‖ := by
    simp only [hnorm]
    exact (Φt_summable ha hb hc hx0 hx1 hy.le).mul_left _
  have hI : ∫ s in Ioi (0 : ℝ), s ^ (b - 1) * Real.exp (-s) * hyp1F1 a c (x * s + y) =
      ∫ s in Ioi (0 : ℝ), ∑' p, F p s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [hF]
    rw [expand ha hc hx0.le hy.le (le_of_lt hs), ← tsum_mul_left]
  rw [hI, ← integral_tsum_of_summable_integral_norm hint hsum]
  simp only [hval]
  rw [tsum_mul_left, ← mul_assoc, one_div, inv_mul_cancel₀ hΓ.ne', one_mul]
  rfl
