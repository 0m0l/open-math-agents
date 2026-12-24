import OMAStatements.S_arxiv_2503_07696

-- Reduction arxiv-2503.07696.R1 of arxiv-2503.07696.
-- Credit: @HamsaOmar-dev
-- Use the circle through the three actual zeros. Its horizontal center offset
-- from the critical line is (d² - a*b)/(2*d), where d is the horizontal
-- displacement and a, b are the signed vertical separations from the endpoints.

namespace OMA.R_arxiv_2503_07696_R1

open OMA.S_arxiv_2503_07696

private lemma arc_right {z : ℂ} {Y : Set ℝ} {γ : ℝ} (h : LevelArc z Y γ) :
    (1 / 2 : ℝ) < z.re := by
  obtain ⟨_, f, _, hzero, _, _, hside, _⟩ := h
  simpa only [hzero] using hside 0 ⟨le_rfl, zero_lt_one⟩

private lemma type2_right {z : ℂ} {m p : ℝ} (h : IsType2 z m p) :
    (1 / 2 : ℝ) < z.re := by
  rcases h.2.2.2 with h | h
  · exact arc_right h.1
  · exact arc_right h.1

private lemma normalized_chord {a b d L B C : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hd : 0 ≤ d * L) (hsmall : d * L ≤ 1)
    (hcenter : (a * b - d ^ 2) * L ≤ C * d)
    (hbalance : (a - b) ^ 2 ≤ B * (a * b)) :
    ((a + b) * L) ^ 2 ≤ ((B + 4) * (C + 1)) * (d * L) := by
  have hprod : a * b * L ^ 2 ≤ (C + 1) * (d * L) := by
    nlinarith only [mul_le_mul_of_nonneg_right hcenter hL,
      mul_nonneg hd (sub_nonneg.mpr hsmall)]
  calc
    ((a + b) * L) ^ 2 ≤ (B + 4) * (a * b * L ^ 2) := by
      nlinarith only [mul_le_mul_of_nonneg_right hbalance (sq_nonneg L)]
    _ ≤ (B + 4) * ((C + 1) * (d * L)) :=
      mul_le_mul_of_nonneg_left hprod (by linarith)
    _ = _ := by ring

private lemma ellipse_width {m t p d K : ℝ} (hmp : m ≤ p) (hK : 0 ≤ K)
    (h : d ^ 2 ≤ K ^ 2 * ((t - m) * (p - t))) : d ≤ K * (p - m) := by
  have hab : (t - m) * (p - t) ≤ (p - m) ^ 2 := by
    nlinarith only [sq_nonneg ((t - m) - (p - t)), sq_nonneg (p - m)]
  apply le_of_sq_le_sq _ (mul_nonneg hK (sub_nonneg.mpr hmp))
  calc
    d ^ 2 ≤ K ^ 2 * ((t - m) * (p - t)) := h
    _ ≤ K ^ 2 * (p - m) ^ 2 := mul_le_mul_of_nonneg_left hab (sq_nonneg K)
    _ = _ := by ring

/-- On sufficiently high triples close to the line, the center of the
circumcircle lies at most a constant times 1/log(height) to its left. -/
def H1 : Prop :=
  RiemannHypothesis →
  (∀ s : ℂ, riemannZeta s = 0 → 0 < s.im → deriv riemannZeta s ≠ 0) →
  (∀ s : ℂ, 0 < s.im → (eta s).re = 0 → deriv eta s ≠ 0) →
  ∃ C δ T : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (z : ℂ) (m p : ℝ), IsType2 z m p →
    T < z.im → (z.re - 1 / 2) * Real.log z.im < δ →
    ((z.im - m) * (p - z.im) - (z.re - 1 / 2) ^ 2) * Real.log z.im ≤
      C * (z.re - 1 / 2)

/-- On sufficiently high triples close to the line the two vertical
separations are comparable. The square measures their imbalance. -/
def H2 : Prop :=
  RiemannHypothesis →
  (∀ s : ℂ, riemannZeta s = 0 → 0 < s.im → deriv riemannZeta s ≠ 0) →
  (∀ s : ℂ, 0 < s.im → (eta s).re = 0 → deriv eta s ≠ 0) →
  ∃ B δ T : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (z : ℂ) (m p : ℝ), IsType2 z m p →
    T < z.im → (z.re - 1 / 2) * Real.log z.im < δ →
    ((z.im - m) - (p - z.im)) ^ 2 ≤ B * ((z.im - m) * (p - z.im))

/-- For sufficiently high pairs with small normalized gap, the canonical
derivative zero lies in the ellipse with vertical diameter [m,p] and
horizontal-to-vertical semiaxis ratio K. -/
def H3 : Prop :=
  RiemannHypothesis →
  (∀ s : ℂ, riemannZeta s = 0 → 0 < s.im → deriv riemannZeta s ≠ 0) →
  (∀ s : ℂ, 0 < s.im → (eta s).re = 0 → deriv eta s ≠ 0) →
  ∃ K δ T : ℝ, 0 < K ∧ 0 < δ ∧ ∀ (z : ℂ) (m p : ℝ), IsType2 z m p →
    T < z.im → (p - m) * Real.log z.im < δ →
    (z.re - 1 / 2) ^ 2 ≤ K ^ 2 * ((z.im - m) * (p - z.im))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2503_07696.main := by
  intro h1 h2 h3 rh hs hd
  constructor
  · intro near ε hε T
    obtain ⟨C, δ₁, T₁, hC, hδ₁, center⟩ := h1 rh hs hd
    obtain ⟨B, δ₂, T₂, hB, hδ₂, balance⟩ := h2 rh hs hd
    let D := (B + 4) * (C + 1)
    have hD : 0 < D := mul_pos (by linarith) (by linarith)
    have htol : 0 < min (min δ₁ δ₂) (min 1 (ε ^ 2 / D)) :=
      lt_min (lt_min hδ₁ hδ₂) (lt_min zero_lt_one (div_pos (by positivity) hD))
    obtain ⟨z, m, p, hz, ht, hsmall⟩ := near _ htol (max T (max 1 (max T₁ T₂)))
    obtain ⟨htT, ht⟩ := max_lt_iff.mp ht
    obtain ⟨htOne, ht⟩ := max_lt_iff.mp ht
    obtain ⟨ht₁, ht₂⟩ := max_lt_iff.mp ht
    obtain ⟨hδ, hεD⟩ := lt_min_iff.mp hsmall
    obtain ⟨hx₁, hx₂⟩ := lt_min_iff.mp hδ
    obtain ⟨hxOne, hxε⟩ := lt_min_iff.mp hεD
    have hL := (Real.log_pos htOne).le
    have hbound := normalized_chord hL hB
      (mul_nonneg (sub_nonneg.mpr (type2_right hz).le) hL) hxOne.le
      (center z m p hz ht₁ hx₁) (balance z m p hz ht₂ hx₂)
    rw [show z.im - m + (p - z.im) = p - m by ring] at hbound
    have hstrict : D * ((z.re - 1 / 2) * Real.log z.im) < ε ^ 2 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hD).mp hxε
    refine ⟨z, m, p, hz, htT, ?_⟩
    by_contra! hge
    exact (not_lt_of_ge (pow_le_pow_left₀ hε.le hge 2)) (hbound.trans_lt hstrict)
  · intro near ε hε T
    obtain ⟨K, δ, T₀, hK, hδ, enclosed⟩ := h3 rh hs hd
    have htol : 0 < min δ (ε / K) := lt_min hδ (div_pos hε hK)
    obtain ⟨z, m, p, hz, ht, hsmall⟩ := near _ htol (max T (max 1 T₀))
    obtain ⟨htT, ht⟩ := max_lt_iff.mp ht
    obtain ⟨htOne, ht₀⟩ := max_lt_iff.mp ht
    obtain ⟨hgδ, hgε⟩ := lt_min_iff.mp hsmall
    have hw := ellipse_width hz.2.2.1.le hK.le (enclosed z m p hz ht₀ hgδ)
    refine ⟨z, m, p, hz, htT, (mul_le_mul_of_nonneg_right hw (Real.log_pos htOne).le).trans_lt ?_⟩
    calc
      K * (p - m) * Real.log z.im = ((p - m) * Real.log z.im) * K := by ring
      _ < ε := (lt_div_iff₀ hK).mp hgε

end OMA.R_arxiv_2503_07696_R1
