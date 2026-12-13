import OMAStatements.S_mo_453801
import Mathlib

open OMA.S_mo_453801

private lemma shift_fff (f : Table) (t : ℝ) :
    shift f t false false false = f false false false + t := by
  unfold shift
  rw [if_neg (by decide)]

private lemma shift_ftt (f : Table) (t : ℝ) :
    shift f t false true true = f false true true + t := by
  unfold shift
  rw [if_neg (by decide)]

private lemma shift_tft (f : Table) (t : ℝ) :
    shift f t true false true = f true false true + t := by
  unfold shift
  rw [if_neg (by decide)]

private lemma shift_ttf (f : Table) (t : ℝ) :
    shift f t true true false = f true true false + t := by
  unfold shift
  rw [if_neg (by decide)]

private lemma shift_fft (f : Table) (t : ℝ) :
    shift f t false false true = f false false true - t := by
  unfold shift
  rw [if_pos (by decide)]
  ring

private lemma shift_ftf (f : Table) (t : ℝ) :
    shift f t false true false = f false true false - t := by
  unfold shift
  rw [if_pos (by decide)]
  ring

private lemma shift_tff (f : Table) (t : ℝ) :
    shift f t true false false = f true false false - t := by
  unfold shift
  rw [if_pos (by decide)]
  ring

private lemma shift_ttt (f : Table) (t : ℝ) :
    shift f t true true true = f true true true - t := by
  unfold shift
  rw [if_pos (by decide)]
  ring

private lemma eq_shift_signed {g : Table} {p q r : PairTable}
    (hg : HasMarginals g p q r) :
    g = shift (signed p q r) (g false false false) := by
  rcases hg with ⟨h1, h2, h3⟩
  have h1ff := h1 false false
  have h1ft := h1 false true
  have h1tf := h1 true false
  have h1tt := h1 true true
  have h2ff := h2 false false
  have h2tf := h2 true false
  have h3ff := h3 false false
  funext x y z
  cases x <;> cases y <;> cases z
  · rw [shift_fff]; simp [signed]
  · rw [shift_fft]; simp [signed]; linarith
  · rw [shift_ftf]; simp [signed]; linarith
  · rw [shift_ftt]; simp [signed]; linarith
  · rw [shift_tff]; simp [signed]; linarith
  · rw [shift_tft]; simp [signed]; linarith
  · rw [shift_ttf]; simp [signed]; linarith
  · rw [shift_ttt]; simp [signed]; linarith

private lemma hasMarginals_shift (f : Table) (t : ℝ) (p q r : PairTable) :
    HasMarginals (shift f t) p q r ↔ HasMarginals f p q r := by
  simp only [HasMarginals]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      specialize h1 x y
      cases x <;> cases y <;>
        simp only [shift_fff, shift_fft, shift_ftf, shift_ftt,
          shift_tff, shift_tft, shift_ttf, shift_ttt] at h1 <;> linarith
    · intro x z
      specialize h2 x z
      cases x <;> cases z <;>
        simp only [shift_fff, shift_fft, shift_ftf, shift_ftt,
          shift_tff, shift_tft, shift_ttf, shift_ttt] at h2 <;> linarith
    · intro y z
      specialize h3 y z
      cases y <;> cases z <;>
        simp only [shift_fff, shift_fft, shift_ftf, shift_ftt,
          shift_tff, shift_tft, shift_ttf, shift_ttt] at h3 <;> linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      specialize h1 x y
      cases x <;> cases y <;>
        simp only [shift_fff, shift_fft, shift_ftf, shift_ftt,
          shift_tff, shift_tft, shift_ttf, shift_ttt] <;> linarith
    · intro x z
      specialize h2 x z
      cases x <;> cases z <;>
        simp only [shift_fff, shift_fft, shift_ftf, shift_ftt,
          shift_tff, shift_tft, shift_ttf, shift_ttt] <;> linarith
    · intro y z
      specialize h3 y z
      cases y <;> cases z <;>
        simp only [shift_fff, shift_fft, shift_ftf, shift_ftt,
          shift_tff, shift_tft, shift_ttf, shift_ttt] <;> linarith

private lemma nonneg_shift_iff (f : Table) (t : ℝ) :
    (∀ x y z, 0 ≤ shift f t x y z) ↔ t ∈ Set.Icc (lower f) (upper f) := by
  simp only [Set.mem_Icc, lower, upper, max_le_iff, le_min_iff]
  constructor
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · have := h false false false; rw [shift_fff] at this; linarith
    · have := h false true true; rw [shift_ftt] at this; linarith
    · have := h true false true; rw [shift_tft] at this; linarith
    · have := h true true false; rw [shift_ttf] at this; linarith
    · have := h false false true; rw [shift_fft] at this; linarith
    · have := h false true false; rw [shift_ftf] at this; linarith
    · have := h true false false; rw [shift_tff] at this; linarith
    · have := h true true true; rw [shift_ttt] at this; linarith
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩ x y z
    cases x <;> cases y <;> cases z
    · rw [shift_fff]; linarith
    · rw [shift_fft]; linarith
    · rw [shift_ftf]; linarith
    · rw [shift_ftt]; linarith
    · rw [shift_tff]; linarith
    · rw [shift_tft]; linarith
    · rw [shift_ttf]; linarith
    · rw [shift_ttt]; linarith

private lemma pos_shift_of_Ioo (f : Table) {t : ℝ} (hlt : lower f < t) (htu : t < upper f) :
    ∀ x y z, 0 < shift f t x y z := by
  simp only [lower, max_lt_iff] at hlt
  simp only [upper, lt_min_iff] at htu
  rcases hlt with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  rcases htu with ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩
  intro x y z
  cases x <;> cases y <;> cases z
  · rw [shift_fff]; linarith
  · rw [shift_fft]; linarith
  · rw [shift_ftf]; linarith
  · rw [shift_ftt]; linarith
  · rw [shift_tff]; linarith
  · rw [shift_tft]; linarith
  · rw [shift_ttf]; linarith
  · rw [shift_ttt]; linarith

private lemma isJointLaw_of_hasMarginals {g : Table} {p q r : PairTable}
    (hp : IsPairLaw p) (hm : HasMarginals g p q r) (hnn : ∀ x y z, 0 ≤ g x y z) :
    IsJointLaw g := by
  refine ⟨hnn, ?_⟩
  rcases hm with ⟨h1, _, _⟩
  rw [h1 false false, h1 false true, h1 true false, h1 true true]
  exact hp.2

private lemma evenProduct_shift_lower (f : Table) :
    evenProduct (shift f (lower f)) = 0 := by
  simp only [evenProduct, shift_fff, shift_ftt, shift_tft, shift_ttf]
  have h1 := max_choice (max (-f false false false) (-f false true true))
    (max (-f true false true) (-f true true false))
  change lower f = _ ∨ lower f = _ at h1
  rcases h1 with h1 | h1
  · rcases max_choice (-f false false false) (-f false true true) with h2 | h2
    · rw [h1, h2]; ring
    · rw [h1, h2]; ring
  · rcases max_choice (-f true false true) (-f true true false) with h2 | h2
    · rw [h1, h2]; ring
    · rw [h1, h2]; ring

private lemma oddProduct_shift_upper (f : Table) :
    oddProduct (shift f (upper f)) = 0 := by
  simp only [oddProduct, shift_fft, shift_ftf, shift_tff, shift_ttt]
  have h1 := min_choice (min (f false false true) (f false true false))
    (min (f true false false) (f true true true))
  change upper f = _ ∨ upper f = _ at h1
  rcases h1 with h1 | h1
  · rcases min_choice (f false false true) (f false true false) with h2 | h2
    · rw [h1, h2]; ring
    · rw [h1, h2]; ring
  · rcases min_choice (f true false false) (f true true true) with h2 | h2
    · rw [h1, h2]; ring
    · rw [h1, h2]; ring

private lemma evenProduct_nonneg (f : Table) (t : ℝ) (ht : t ∈ Set.Icc (lower f) (upper f)) :
    0 ≤ evenProduct (shift f t) := by
  have hnn := (nonneg_shift_iff f t).mpr ht
  exact mul_nonneg (mul_nonneg (mul_nonneg (hnn false false false) (hnn false true true))
    (hnn true false true)) (hnn true true false)

private lemma oddProduct_nonneg (f : Table) (t : ℝ) (ht : t ∈ Set.Icc (lower f) (upper f)) :
    0 ≤ oddProduct (shift f t) := by
  have hnn := (nonneg_shift_iff f t).mpr ht
  exact mul_nonneg (mul_nonneg (mul_nonneg (hnn false false true) (hnn false true false))
    (hnn true false false)) (hnn true true true)

private lemma mul_lt_mul_of_nonneg_lt {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hc : 0 ≤ c) (hcd : c < d) :
    a * c < b * d :=
  calc a * c ≤ a * d := mul_le_mul_of_nonneg_left hcd.le ha
    _ < b * d := mul_lt_mul_of_pos_right hab (lt_of_le_of_lt hc hcd)

private lemma mul4_lt_mul4 {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (ha₁ : 0 ≤ a₁) (h₁ : a₁ < b₁) (ha₂ : 0 ≤ a₂) (h₂ : a₂ < b₂)
    (ha₃ : 0 ≤ a₃) (h₃ : a₃ < b₃) (ha₄ : 0 ≤ a₄) (h₄ : a₄ < b₄) :
    a₁ * a₂ * a₃ * a₄ < b₁ * b₂ * b₃ * b₄ := by
  have h12 := mul_lt_mul_of_nonneg_lt ha₁ h₁ ha₂ h₂
  have h123 := mul_lt_mul_of_nonneg_lt (mul_nonneg ha₁ ha₂) h12 ha₃ h₃
  exact mul_lt_mul_of_nonneg_lt (mul_nonneg (mul_nonneg ha₁ ha₂) ha₃) h123 ha₄ h₄

private lemma evenProduct_strictMonoOn (f : Table) {s t : ℝ}
    (hs : s ∈ Set.Icc (lower f) (upper f)) (_ht : t ∈ Set.Icc (lower f) (upper f))
    (hst : s < t) :
    evenProduct (shift f s) < evenProduct (shift f t) := by
  have hnn := (nonneg_shift_iff f s).mpr hs
  have h1 := hnn false false false
  have h2 := hnn false true true
  have h3 := hnn true false true
  have h4 := hnn true true false
  simp only [evenProduct, shift_fff, shift_ftt, shift_tft, shift_ttf] at h1 h2 h3 h4 ⊢
  exact mul4_lt_mul4 h1 (by linarith) h2 (by linarith) h3 (by linarith) h4 (by linarith)

private lemma oddProduct_strictAntiOn (f : Table) {s t : ℝ}
    (_hs : s ∈ Set.Icc (lower f) (upper f)) (ht : t ∈ Set.Icc (lower f) (upper f))
    (hst : s < t) :
    oddProduct (shift f t) < oddProduct (shift f s) := by
  have hnn := (nonneg_shift_iff f t).mpr ht
  have h1 := hnn false false true
  have h2 := hnn false true false
  have h3 := hnn true false false
  have h4 := hnn true true true
  simp only [oddProduct, shift_fft, shift_ftf, shift_tff, shift_ttt] at h1 h2 h3 h4 ⊢
  exact mul4_lt_mul4 h1 (by linarith) h2 (by linarith) h3 (by linarith) h4 (by linarith)

private lemma balance_strictMonoOn (f : Table) {s t : ℝ}
    (hs : s ∈ Set.Icc (lower f) (upper f)) (ht : t ∈ Set.Icc (lower f) (upper f))
    (hst : s < t) :
    evenProduct (shift f s) - oddProduct (shift f s) <
      evenProduct (shift f t) - oddProduct (shift f t) := by
  have h1 := evenProduct_strictMonoOn f hs ht hst
  have h2 := oddProduct_strictAntiOn f hs ht hst
  linarith

private lemma kl_term_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hne : q ≠ p) :
    0 < q * Real.log q - q * Real.log p + p - q := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp [hp]
  · have hdiv_pos : 0 < p / q := div_pos hp hq_pos
    have hdiv_ne : p / q ≠ 1 := by
      intro h
      have hpq : p = q := by
        have h' := congrArg (fun x => x * q) h
        rw [div_mul_cancel₀ p hq_pos.ne', one_mul] at h'
        exact h'
      exact hne hpq.symm
    have hlt : Real.log (p / q) < p / q - 1 :=
      Real.log_lt_sub_one_of_pos hdiv_pos hdiv_ne
    rw [Real.log_div hp.ne' hq_pos.ne'] at hlt
    have hmul : q * (Real.log p - Real.log q) < q * (p / q - 1) :=
      mul_lt_mul_of_pos_left hlt hq_pos
    have hsimp : q * (p / q - 1) = p - q := by
      rw [mul_sub, mul_div_cancel₀ p hq_pos.ne', mul_one]
    rw [mul_sub, hsimp] at hmul
    linarith

private lemma entropy_shift_lt (f : Table) {t s : ℝ}
    (ht_pos : ∀ x y z, 0 < shift f t x y z)
    (hbal : evenProduct (shift f t) = oddProduct (shift f t))
    (hs_nonneg : ∀ x y z, 0 ≤ shift f s x y z)
    (hst : s ≠ t) :
    entropy (shift f s) < entropy (shift f t) := by
  set pe1 := shift f t false false false
  set pe2 := shift f t false true true
  set pe3 := shift f t true false true
  set pe4 := shift f t true true false
  set po1 := shift f t false false true
  set po2 := shift f t false true false
  set po3 := shift f t true false false
  set po4 := shift f t true true true
  set qe1 := shift f s false false false
  set qe2 := shift f s false true true
  set qe3 := shift f s true false true
  set qe4 := shift f s true true false
  set qo1 := shift f s false false true
  set qo2 := shift f s false true false
  set qo3 := shift f s true false false
  set qo4 := shift f s true true true
  have hpe1 : 0 < pe1 := ht_pos false false false
  have hpe2 : 0 < pe2 := ht_pos false true true
  have hpe3 : 0 < pe3 := ht_pos true false true
  have hpe4 : 0 < pe4 := ht_pos true true false
  have hpo1 : 0 < po1 := ht_pos false false true
  have hpo2 : 0 < po2 := ht_pos false true false
  have hpo3 : 0 < po3 := ht_pos true false false
  have hpo4 : 0 < po4 := ht_pos true true true
  have hlog :
      Real.log pe1 + Real.log pe2 + Real.log pe3 + Real.log pe4 =
      Real.log po1 + Real.log po2 + Real.log po3 + Real.log po4 := by
    have hpe : Real.log (pe1 * pe2 * pe3 * pe4) =
        Real.log pe1 + Real.log pe2 + Real.log pe3 + Real.log pe4 := by
      rw [Real.log_mul (mul_pos (mul_pos hpe1 hpe2) hpe3).ne' hpe4.ne',
          Real.log_mul (mul_pos hpe1 hpe2).ne' hpe3.ne',
          Real.log_mul hpe1.ne' hpe2.ne']
    have hpo : Real.log (po1 * po2 * po3 * po4) =
        Real.log po1 + Real.log po2 + Real.log po3 + Real.log po4 := by
      rw [Real.log_mul (mul_pos (mul_pos hpo1 hpo2) hpo3).ne' hpo4.ne',
          Real.log_mul (mul_pos hpo1 hpo2).ne' hpo3.ne',
          Real.log_mul hpo1.ne' hpo2.ne']
    rw [← hpe, ← hpo]
    exact congrArg Real.log hbal
  have hd_e1 : pe1 - qe1 = t - s := by dsimp only [pe1, qe1]; rw [shift_fff, shift_fff]; ring
  have hd_e2 : pe2 - qe2 = t - s := by dsimp only [pe2, qe2]; rw [shift_ftt, shift_ftt]; ring
  have hd_e3 : pe3 - qe3 = t - s := by dsimp only [pe3, qe3]; rw [shift_tft, shift_tft]; ring
  have hd_e4 : pe4 - qe4 = t - s := by dsimp only [pe4, qe4]; rw [shift_ttf, shift_ttf]; ring
  have hd_o1 : po1 - qo1 = s - t := by dsimp only [po1, qo1]; rw [shift_fft, shift_fft]; ring
  have hd_o2 : po2 - qo2 = s - t := by dsimp only [po2, qo2]; rw [shift_ftf, shift_ftf]; ring
  have hd_o3 : po3 - qo3 = s - t := by dsimp only [po3, qo3]; rw [shift_tff, shift_tff]; ring
  have hd_o4 : po4 - qo4 = s - t := by dsimp only [po4, qo4]; rw [shift_ttt, shift_ttt]; ring
  have hk_e1 := kl_term_pos hpe1 (hs_nonneg false false false) (by intro h; apply hst; linarith)
  have hk_e2 := kl_term_pos hpe2 (hs_nonneg false true true) (by intro h; apply hst; linarith)
  have hk_e3 := kl_term_pos hpe3 (hs_nonneg true false true) (by intro h; apply hst; linarith)
  have hk_e4 := kl_term_pos hpe4 (hs_nonneg true true false) (by intro h; apply hst; linarith)
  have hk_o1 := kl_term_pos hpo1 (hs_nonneg false false true) (by intro h; apply hst; linarith)
  have hk_o2 := kl_term_pos hpo2 (hs_nonneg false true false) (by intro h; apply hst; linarith)
  have hk_o3 := kl_term_pos hpo3 (hs_nonneg true false false) (by intro h; apply hst; linarith)
  have hk_o4 := kl_term_pos hpo4 (hs_nonneg true true true) (by intro h; apply hst; linarith)
  have hsum :
      entropy (shift f t) - entropy (shift f s) =
        (qe1 * Real.log qe1 - qe1 * Real.log pe1 + pe1 - qe1) +
        (qe2 * Real.log qe2 - qe2 * Real.log pe2 + pe2 - qe2) +
        (qe3 * Real.log qe3 - qe3 * Real.log pe3 + pe3 - qe3) +
        (qe4 * Real.log qe4 - qe4 * Real.log pe4 + pe4 - qe4) +
        (qo1 * Real.log qo1 - qo1 * Real.log po1 + po1 - qo1) +
        (qo2 * Real.log qo2 - qo2 * Real.log po2 + po2 - qo2) +
        (qo3 * Real.log qo3 - qo3 * Real.log po3 + po3 - qo3) +
        (qo4 * Real.log qo4 - qo4 * Real.log po4 + po4 - qo4) := by
    change (-pe1 * Real.log pe1 + -pe2 * Real.log pe2 + -pe3 * Real.log pe3 + -pe4 * Real.log pe4 +
            -po1 * Real.log po1 + -po2 * Real.log po2 + -po3 * Real.log po3 + -po4 * Real.log po4) -
           (-qe1 * Real.log qe1 + -qe2 * Real.log qe2 + -qe3 * Real.log qe3 + -qe4 * Real.log qe4 +
            -qo1 * Real.log qo1 + -qo2 * Real.log qo2 + -qo3 * Real.log qo3 + -qo4 * Real.log qo4) = _
    have hdiff :
        (pe1 - qe1) * Real.log pe1 + (pe2 - qe2) * Real.log pe2 +
        (pe3 - qe3) * Real.log pe3 + (pe4 - qe4) * Real.log pe4 +
        (po1 - qo1) * Real.log po1 + (po2 - qo2) * Real.log po2 +
        (po3 - qo3) * Real.log po3 + (po4 - qo4) * Real.log po4 = 0 := by
      rw [hd_e1, hd_e2, hd_e3, hd_e4, hd_o1, hd_o2, hd_o3, hd_o4]
      linear_combination (t - s) * hlog
    have hmass :
        (pe1 - qe1) + (pe2 - qe2) + (pe3 - qe3) + (pe4 - qe4) +
        (po1 - qo1) + (po2 - qo2) + (po3 - qo3) + (po4 - qo4) = 0 := by
      rw [hd_e1, hd_e2, hd_e3, hd_e4, hd_o1, hd_o2, hd_o3, hd_o4]
      ring
    linear_combination -hdiff - hmass
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_453801.main := by
  intro p q r hp _hq _hr
  dsimp only
  set f := signed p q r
  constructor
  · constructor
    · rintro ⟨g, hg_law, hg_marg⟩
      have hgeq : g = shift f (g false false false) := eq_shift_signed hg_marg
      have hf_marg : HasMarginals f p q r := by
        rw [hgeq] at hg_marg
        exact (hasMarginals_shift f (g false false false) p q r).mp hg_marg
      have hmem : g false false false ∈ Set.Icc (lower f) (upper f) := by
        rw [← nonneg_shift_iff, ← hgeq]
        exact hg_law.1
      exact ⟨hf_marg, le_trans hmem.1 hmem.2⟩
    · rintro ⟨hf_marg, hlu⟩
      refine ⟨shift f (lower f), ?_, (hasMarginals_shift f (lower f) p q r).mpr hf_marg⟩
      exact isJointLaw_of_hasMarginals hp ((hasMarginals_shift f (lower f) p q r).mpr hf_marg)
        ((nonneg_shift_iff f (lower f)).mpr ⟨le_refl _, hlu⟩)
  · intro hf_marg hlu
    let bal : ℝ → ℝ := fun t => evenProduct (shift f t) - oddProduct (shift f t)
    have hbal_cont : ContinuousOn bal (Set.Icc (lower f) (upper f)) := by
      have hcont : Continuous bal := by
        have hfun : bal = fun t =>
            (f false false false + t) * (f false true true + t) *
              (f true false true + t) * (f true true false + t) -
            (f false false true - t) * (f false true false - t) *
              (f true false false - t) * (f true true true - t) := by
          funext t
          simp only [bal, evenProduct, oddProduct, shift_fff, shift_ftt, shift_tft, shift_ttf,
            shift_fft, shift_ftf, shift_tff, shift_ttt]
        rw [hfun]
        fun_prop
      exact hcont.continuousOn
    have hbal_lower : bal (lower f) ≤ 0 := by
      dsimp only [bal]
      rw [evenProduct_shift_lower]
      have hnn := oddProduct_nonneg f (lower f) ⟨le_refl _, hlu⟩
      linarith
    have hbal_upper : 0 ≤ bal (upper f) := by
      dsimp only [bal]
      rw [oddProduct_shift_upper]
      have hnn := evenProduct_nonneg f (upper f) ⟨hlu, le_refl _⟩
      linarith
    have hzero_mem : (0 : ℝ) ∈ bal '' Set.Icc (lower f) (upper f) :=
      intermediate_value_Icc hlu hbal_cont ⟨hbal_lower, hbal_upper⟩
    rcases hzero_mem with ⟨t, ht_mem, ht_bal⟩
    have ht_eq : evenProduct (shift f t) = oddProduct (shift f t) := sub_eq_zero.mp ht_bal
    refine ⟨t, ht_mem, ht_eq, ?_, ?_, ?_, ?_⟩
    · intro s hs_mem hs_eq
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · have := balance_strictMonoOn f hs_mem ht_mem hlt
        linarith
      · rfl
      · have := balance_strictMonoOn f ht_mem hs_mem hgt
        linarith
    · exact isJointLaw_of_hasMarginals hp ((hasMarginals_shift f t p q r).mpr hf_marg)
        ((nonneg_shift_iff f t).mpr ht_mem)
    · exact (hasMarginals_shift f t p q r).mpr hf_marg
    · intro g hg_law hg_marg hg_ne
      have hgeq : g = shift f (g false false false) := eq_shift_signed hg_marg
      set s := g false false false
      have hs_mem : s ∈ Set.Icc (lower f) (upper f) := by
        rw [← nonneg_shift_iff, ← hgeq]
        exact hg_law.1
      have hst : s ≠ t := by
        intro h
        apply hg_ne
        rw [hgeq, h]
      have hlu_lt : lower f < upper f := by
        rcases hlu.eq_or_lt with heq | hlt
        · exfalso
          exact hst (by linarith [hs_mem.1, hs_mem.2, ht_mem.1, ht_mem.2])
        · exact hlt
      have hlt_t : lower f < t := by
        rcases ht_mem.1.eq_or_lt with heq | hlt
        · exfalso
          have hodd_pos : 0 < oddProduct (shift f (lower f)) := by
            have := oddProduct_strictAntiOn f ⟨le_refl _, hlu⟩ ⟨hlu, le_refl _⟩ hlu_lt
            rw [oddProduct_shift_upper] at this
            exact this
          rw [← heq] at ht_eq
          rw [evenProduct_shift_lower] at ht_eq
          linarith
        · exact hlt
      have ht_lt : t < upper f := by
        rcases ht_mem.2.eq_or_lt with heq | hlt
        · exfalso
          have heven_pos : 0 < evenProduct (shift f (upper f)) := by
            have := evenProduct_strictMonoOn f ⟨le_refl _, hlu⟩ ⟨hlu, le_refl _⟩ hlu_lt
            rw [evenProduct_shift_lower] at this
            exact this
          rw [heq] at ht_eq
          rw [oddProduct_shift_upper] at ht_eq
          linarith
        · exact hlt
      rw [hgeq]
      exact entropy_shift_lt f (pos_shift_of_Ioo f hlt_t ht_lt) ht_eq
        ((nonneg_shift_iff f s).mpr hs_mem) hst
