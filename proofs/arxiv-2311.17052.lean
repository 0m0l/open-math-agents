import OMAStatements.S_arxiv_2311_17052

open OMA.S_arxiv_2311_17052 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17052.main := by
  intro lam hlam0
  set r := Real.sqrt lam with hr
  have hrpos : 0 < r := Real.sqrt_pos.mpr hlam0
  have hlam : lam = r ^ 2 := (Real.sq_sqrt hlam0.le).symm
  have hL : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, L (-ζ) = 1 / (1 - ζ) := by
    intro ζ hζ
    have e : ∀ x : ℝ, Real.exp (-(-ζ) * x) * Real.exp (-x) = Real.exp ((ζ - 1) * x) := by
      intro x; rw [← Real.exp_add]; ring_nf
    unfold L
    simp_rw [e]
    rw [integral_exp_mul_Ioi (by linarith [hζ.2] : ζ - 1 < 0) 0, mul_zero, Real.exp_zero,
      neg_div, ← div_neg, neg_sub]
  have hv : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, v lam ζ = lam / (1 - ζ) + 1 / ζ := by
    intro ζ hζ
    have h1 : (1 : ℝ) - ζ ≠ 0 := by linarith [hζ.2]
    have h2 : ζ ≠ 0 := hζ.1.ne'
    unfold v
    rw [hL ζ hζ]
    field_simp
    ring
  have hvdiff : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
      v lam ζ - (1 + r) ^ 2 = ((1 + r) * ζ - 1) ^ 2 / (ζ * (1 - ζ)) := by
    intro ζ hζ
    have h1 : (1 : ℝ) - ζ ≠ 0 := by linarith [hζ.2]
    have h2 : ζ ≠ 0 := hζ.1.ne'
    rw [hv ζ hζ, hlam]
    field_simp
    ring
  have hden : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, 0 < ζ * (1 - ζ) := fun ζ hζ =>
    mul_pos hζ.1 (by linarith [hζ.2])
  set ζ0 := 1 / (1 + r) with hζ0def
  have hζ0 : ζ0 ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [hζ0def, div_lt_one (by linarith)]; linarith
  have hζ0eq : (1 + r) * ζ0 = 1 := by rw [hζ0def]; field_simp
  have hvζ0 : v lam ζ0 = (1 + r) ^ 2 := by
    have := hvdiff ζ0 hζ0
    rw [hζ0eq] at this
    simp at this
    linarith
  have hge : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, (1 + r) ^ 2 ≤ v lam ζ := by
    intro ζ hζ
    have := hvdiff ζ hζ
    have : 0 ≤ ((1 + r) * ζ - 1) ^ 2 / (ζ * (1 - ζ)) :=
      div_nonneg (sq_nonneg _) (hden ζ hζ).le
    linarith
  have heq : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, v lam ζ = (1 + r) ^ 2 ↔ ζ = ζ0 := by
    intro ζ hζ
    constructor
    · intro h
      have h' := hvdiff ζ hζ
      rw [h, sub_self] at h'
      have := (div_eq_zero_iff.mp h'.symm).resolve_right (hden ζ hζ).ne'
      have h3 : (1 + r) * ζ = 1 := by nlinarith [sq_nonneg ((1 + r) * ζ - 1)]
      rw [hζ0def, eq_div_iff (by linarith)]
      linarith
    · rintro rfl; exact hvζ0
  refine ⟨fun ζ hζ => hv ζ hζ, ⟨⟨ζ0, hζ0, hvζ0⟩, ?_⟩, heq, ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact hge ζ hζ
  intro w hw
  have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw
  set B := 1 + w - lam with hB
  set D := B ^ 2 - 4 * w with hDdef
  have hD : D = (w - (1 + r) ^ 2) * (w - (1 - r) ^ 2) := by
    rw [hDdef, hB, hlam]; ring
  have hD0 : 0 ≤ D := by
    rw [hD]
    apply mul_nonneg (by linarith)
    nlinarith
  have hBpos : 0 < B := by rw [hB, hlam]; nlinarith
  set s := Real.sqrt D with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = D := Real.sq_sqrt hD0
  have hsB : s < B := by
    rw [hsdef, Real.sqrt_lt' hBpos]
    rw [hDdef]; linarith
  set ζ1 := (B - s) / (2 * w) with hζ1
  set ζ2 := (B + s) / (2 * w) with hζ2
  have hzi : zetaInv lam w = ζ1 := rfl
  have hsum : w * (ζ1 + ζ2) = B := by
    rw [hζ1, hζ2]; field_simp; ring
  have e : (B - s) * (B + s) = 4 * w := by
    linear_combination -hs2
  have hprod : w * (ζ1 * ζ2) = 1 := by
    rw [hζ1, hζ2, div_mul_div_comm, e]; field_simp; ring
  have hQ : ∀ ζ : ℝ, w * ζ ^ 2 - B * ζ + 1 = w * (ζ - ζ1) * (ζ - ζ2) := by
    intro ζ; linear_combination ζ * hsum - hprod
  have hQv : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
      w * ζ ^ 2 - B * ζ + 1 = ζ * (1 - ζ) * (v lam ζ - w) := by
    intro ζ hζ
    have h1 : (1 : ℝ) - ζ ≠ 0 := by linarith [hζ.2]
    have h2 : ζ ≠ 0 := hζ.1.ne'
    rw [hv ζ hζ, hB]
    field_simp
    ring
  have h12 : ζ1 ≤ ζ2 := by
    rw [hζ1, hζ2]
    apply div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hζ1pos : 0 < ζ1 := by
    rw [hζ1]; apply div_pos (by linarith) (by linarith)
  have hQ0 : (ζ0 - ζ1) * (ζ0 - ζ2) ≤ 0 := by
    have h := hQv ζ0 hζ0
    rw [hQ, hvζ0] at h
    have : ζ0 * (1 - ζ0) * ((1 + r) ^ 2 - w) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hden ζ0 hζ0).le (by linarith)
    have : w * ((ζ0 - ζ1) * (ζ0 - ζ2)) ≤ 0 := by linarith
    by_contra hc
    rw [not_le] at hc
    have := mul_pos hwpos hc
    linarith
  have h1le : ζ1 ≤ ζ0 := by
    by_contra hc
    rw [not_le] at hc
    have : 0 < (ζ0 - ζ1) * (ζ0 - ζ2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith
  have h2ge : ζ0 ≤ ζ2 := by
    by_contra hc
    rw [not_le] at hc
    have : 0 < (ζ0 - ζ1) * (ζ0 - ζ2) := mul_pos (by linarith) (by linarith)
    linarith
  refine ⟨⟨by rw [hzi]; exact hζ1pos, by rw [hzi]; exact h1le⟩, ?_⟩
  intro ζ hζ
  have hζI : ζ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hζ.1, lt_of_le_of_lt hζ.2 hζ0.2⟩
  rw [hzi]
  constructor
  · intro hvw
    have h := hQv ζ hζI
    rw [hvw, sub_self, mul_zero, hQ] at h
    have h' : (ζ - ζ1) * (ζ - ζ2) = 0 := by
      have := mul_eq_zero.mp h
      rcases this with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · exact absurd h4 hwpos.ne'
        · rw [h4, zero_mul]
      · rw [h3, mul_zero]
    rcases mul_eq_zero.mp h' with h3 | h3
    · linarith
    · have hz2 : ζ = ζ2 := by linarith
      have hz0 : ζ = ζ0 := le_antisymm hζ.2 (by rw [hz2]; exact h2ge)
      have hw' : w = (1 + r) ^ 2 := by rw [← hvw, hz0, hvζ0]
      have hDz : D = 0 := by rw [hD, hw']; ring
      have hsz : s = 0 := by rw [hsdef, hDz, Real.sqrt_zero]
      rw [hz2, hζ2, hζ1, hsz, add_zero, sub_zero]
  · intro hz
    have h := hQv ζ hζI
    rw [hQ, hz, sub_self, mul_zero, zero_mul] at h
    have := (mul_eq_zero.mp h.symm).resolve_left (by rw [← hz]; exact (hden ζ hζI).ne')
    rw [hz]
    linarith
