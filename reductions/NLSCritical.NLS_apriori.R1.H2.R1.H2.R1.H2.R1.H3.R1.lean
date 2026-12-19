import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H2.R1.H3.R1` of the linear profile decomposition dichotomy `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H2.R1.H3`
for the 3D energy-critical defocusing NLS.
Credit: @ssydyc2

- `H1` (Keraani linear profile decomposition with sharp energy decoupling): any sequence of
  Schwartz functions with energy `<= E + 1/(n+1)` admits, for any `δ > 0`, a subsequence and
  finitely many asymptotically orthogonal linear profiles with sharp total and single-profile
  energy decoupling and free `L^10` remainder `<= δ`.
- `H2` (Single-profile dominance consequences): small-energy perturbation stability of
  physical/frequency tightness at `τ = 0`, one-sided free `L^10` Strichartz + triangle bounds,
  and one-sided free `L^10` vanishing for time-divergent profiles (`lam^2 * τ -> +-infty`).
- `main`: argues by contradiction on the non-tight, non-one-sided-vanishing branch to obtain a
  strictly subcritical energy cap `e = E - ε₁/2 < E` for all profiles.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H3_R1

open MeasureTheory Set Filter

/-- Keraani linear profile decomposition with sharp total and single-profile energy decoupling. -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
    Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
      FourierTransform.fourier g ξ)
  ∀ E : ℝ, 0 < E → ∀ f : ℕ → SchwartzMap R3 ℂ,
    (∀ n : ℕ, NLSCritical.energy (f n) ≤ E + 1 / ((n : ℝ) + 1)) →
    ∀ δ > (0 : ℝ), ∃ J : ℕ, ∃ k : ℕ → ℕ, StrictMono k ∧
      ∃ φ : Fin J → SchwartzMap R3 ℂ,
      ∃ lam : Fin J → ℕ → ℝ, ∃ x : Fin J → ℕ → R3,
      ∃ τ : Fin J → ℕ → ℝ, ∃ ψ : Fin J → ℕ → SchwartzMap R3 ℂ,
        (∀ j n, 0 < lam j n ∧
          ∀ y, ψ j n y = U (-(τ j n)) (fun z =>
            ((Real.sqrt (lam j n) : ℝ) : ℂ) * φ j (lam j n • (z - x j n))) y) ∧
        (∀ j, (∀ n, τ j n = 0) ∨ (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ lam j n ^ 2 * τ j n) ∨
          (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, lam j n ^ 2 * τ j n ≤ -M)) ∧
        (∀ j j', j ≠ j' → ∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀,
          M ≤ lam j n / lam j' n + lam j' n / lam j n +
            lam j n * lam j' n * |τ j n - τ j' n| +
            Real.sqrt (lam j n * lam j' n) * ‖x j n - x j' n‖) ∧
        (∀ ε > (0 : ℝ), ∃ N₀, ∀ n ≥ N₀,
          ((∑ j, NLSCritical.energy (ψ j n)) + NLSCritical.energy (f (k n) - ∑ j, ψ j n) ≤ E + ε) ∧
          ∀ j₀ : Fin J, NLSCritical.energy (ψ j₀ n) + NLSCritical.energy (f (k n) - ψ j₀ n) ≤ E + ε) ∧
        (∀ n, ∫ t : ℝ, ∫ y, ‖U t (f (k n) - ∑ j, ψ j n) y‖ ^ 10 ≤ δ)

/-- Tightness perturbation stability and one-sided free `L^10` bounds for single profiles. -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
    Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
      FourierTransform.fourier g ξ)
  (∀ η > (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ φ : SchwartzMap R3 ℂ, ∃ R : ℝ, 1 ≤ R ∧
    ∀ lam : ℝ, 0 < lam → ∀ x : R3, ∀ g w : SchwartzMap R3 ℂ,
      (∀ y, g y = U 0 (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y + w y) →
      NLSCritical.energy w ≤ ε₁ →
      (∫ y in {y | R / lam ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (g : R3 → ℂ) y (EuclideanSpace.single j 1)‖ ^ 2) +
          (1 / 6) * ‖g y‖ ^ 6) ≤ η) ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ lam / R ∨ R * lam ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 ≤ η)) ∧
  (∃ C_S > (0 : ℝ),
    (∀ ψ : SchwartzMap R3 ℂ,
      (∫ τ in Set.Ici (0 : ℝ), ∫ y, ‖U τ ψ y‖ ^ 10 ≤ C_S * (NLSCritical.energy ψ) ^ 5) ∧
      (∫ τ in Set.Iic (0 : ℝ), ∫ y, ‖U τ ψ y‖ ^ 10 ≤ C_S * (NLSCritical.energy ψ) ^ 5)) ∧
    (∀ ψ₁ ψ₂ : SchwartzMap R3 ℂ,
      (∫ τ in Set.Ici (0 : ℝ), ∫ y, ‖U τ (ψ₁ + ψ₂) y‖ ^ 10 ≤
        2 ^ 10 * (∫ τ in Set.Ici (0 : ℝ), ∫ y, ‖U τ ψ₁ y‖ ^ 10) +
        2 ^ 10 * (∫ τ in Set.Ici (0 : ℝ), ∫ y, ‖U τ ψ₂ y‖ ^ 10)) ∧
      (∫ τ in Set.Iic (0 : ℝ), ∫ y, ‖U τ (ψ₁ + ψ₂) y‖ ^ 10 ≤
        2 ^ 10 * (∫ τ in Set.Iic (0 : ℝ), ∫ y, ‖U τ ψ₁ y‖ ^ 10) +
        2 ^ 10 * (∫ τ in Set.Iic (0 : ℝ), ∫ y, ‖U τ ψ₂ y‖ ^ 10))) ∧
    (∀ φ : SchwartzMap R3 ℂ, ∀ δ > (0 : ℝ), ∃ T₀ > (0 : ℝ),
      ∀ lam : ℝ, 0 < lam → ∀ x : R3, ∀ τ : ℝ, ∀ ψ : SchwartzMap R3 ℂ,
        (∀ y, ψ y = U (-τ) (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y) →
        (T₀ ≤ lam ^ 2 * τ → ∫ t in Set.Iic (0 : ℝ), ∫ y, ‖U t ψ y‖ ^ 10 ≤ δ) ∧
        (lam ^ 2 * τ ≤ -T₀ → ∫ t in Set.Ici (0 : ℝ), ∫ y, ‖U t ψ y‖ ^ 10 ≤ δ)))

theorem main : H1 → H2 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 E hE η hη f hf
  by_cases htight : ∃ R : ℝ, 1 ≤ R ∧ ∀ m : ℕ, ∃ n ≥ m, ∃ x : EuclideanSpace ℝ (Fin 3), ∃ N : ℝ, 0 < N ∧
      (∫ y in {y | R / N ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (f n) y (EuclideanSpace.single j 1)‖ ^ 2) +
          (1 / 6) * ‖f n y‖ ^ 6) ≤ η) ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f n) ξ‖ ^ 2 ≤ η)
  · exact Or.inl htight
  by_cases honesided : ∀ δ > (0 : ℝ), ∀ m : ℕ, ∃ n ≥ m,
      (∫ τ in Set.Ici (0 : ℝ), ∫ y, ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (f n) ξ) y‖ ^ 10 ≤ δ) ∨
      (∫ τ in Set.Iic (0 : ℝ), ∫ y, ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (f n) ξ) y‖ ^ 10 ≤ δ)
  · exact Or.inr (Or.inl honesided)
  right; right
  push Not at htight honesided
  obtain ⟨δ_bad, hδ_bad, m_bad, hm_bad⟩ := honesided
  obtain ⟨htight_stab, C_S, hCS_pos, hstrich, htri, hvan⟩ := h2
  obtain ⟨ε_t, hε_t, hstab⟩ := htight_stab η hη
  set ε_s : ℝ := (δ_bad / (4 * 2 ^ 10 * C_S)) ^ (1 / 5 : ℝ)
  have hε_s : 0 < ε_s := Real.rpow_pos_of_pos (by positivity) _
  set ε₁ : ℝ := min (min ε_t ε_s) (min (E / 4) 1)
  have hε₁ : 0 < ε₁ := lt_min (lt_min hε_t hε_s) (lt_min (by positivity) one_pos)
  have hε₁_le_t : ε₁ ≤ ε_t := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε₁_le_s : ε₁ ≤ ε_s := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε₁_le_1 : ε₁ ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hCS_pow : C_S * ε₁ ^ 5 ≤ δ_bad / (4 * 2 ^ 10) := by
    have hpow : ε₁ ^ 5 ≤ δ_bad / (4 * 2 ^ 10 * C_S) := by
      calc ε₁ ^ 5 ≤ ε_s ^ 5 := pow_le_pow_left₀ hε₁.le hε₁_le_s 5
        _ = (δ_bad / (4 * 2 ^ 10 * C_S)) ^ ((1 / 5 : ℝ) * (5 : ℕ)) := by
            dsimp only [ε_s]; rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity)]
        _ = δ_bad / (4 * 2 ^ 10 * C_S) := by norm_num
    calc C_S * ε₁ ^ 5 ≤ C_S * (δ_bad / (4 * 2 ^ 10 * C_S)) := mul_le_mul_of_nonneg_left hpow hCS_pos.le
      _ = δ_bad / (4 * 2 ^ 10) := by field_simp [hCS_pos.ne']
  set e : ℝ := E - ε₁ / 2
  refine ⟨e, by dsimp only [e]; linarith, fun δ hδ => ?_⟩
  obtain ⟨J, k, hk_mono, φ, lam, x, τ, ψ, hψ_spec, hτ_trich, horth, hdec, hrem⟩ := h1 E hE f hf δ hδ
  obtain ⟨N_dec, hN_dec⟩ := hdec (ε₁ / 4) (by positivity)
  have hsub_ev : ∀ j : Fin J, ∃ N_j : ℕ, ∀ n ≥ N_j, NLSCritical.energy (ψ j n) ≤ e := by
    intro j
    by_contra hno
    push Not at hno
    rcases hτ_trich j with hτ0 | hτ_pos | hτ_neg
    · obtain ⟨R, hR1, hR_spec⟩ := hstab (φ j)
      obtain ⟨m_t, hm_t⟩ := htight R hR1
      obtain ⟨n, hn_ge, hEn_gt⟩ := hno (max (max N_dec m_t) m_bad)
      have hn_dec : N_dec ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge
      have hn_mt : m_t ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
      have hkn_ge : m_t ≤ k n := le_trans hn_mt (hk_mono.id_le n)
      have hEn_dec := (hN_dec n hn_dec).2 j
      have hw_le : NLSCritical.energy (f (k n) - ψ j n) ≤ ε_t := by
        dsimp only [e] at hEn_gt; linarith
      have hfg : ∀ y, (f (k n) : EuclideanSpace ℝ (Fin 3) → ℂ) y =
          FourierTransform.fourierInv (fun ξ =>
            Complex.exp ((-(4 * Real.pi ^ 2 * (0 : ℝ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
              FourierTransform.fourier (fun z =>
                ((Real.sqrt (lam j n) : ℝ) : ℂ) * φ j (lam j n • (z - x j n))) ξ) y +
          (f (k n) - ψ j n : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) y := fun y => by
        have hψy := (hψ_spec j n).2 y
        dsimp only at hψy
        rw [hτ0 n, neg_zero] at hψy
        have hsuby : (f (k n) - ψ j n : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) y = f (k n) y - ψ j n y := rfl
        rw [hsuby, ← hψy]; ring
      obtain ⟨hphys, hfreq⟩ := hR_spec (lam j n) (hψ_spec j n).1 (x j n) (f (k n)) (f (k n) - ψ j n) hfg hw_le
      have hbad := hm_t (k n) hkn_ge (x j n) (lam j n) (hψ_spec j n).1 hphys
      have hF : ∀ ξ, (FourierTransform.fourier (f (k n)) : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) ξ =
          FourierTransform.fourier (f (k n) : EuclideanSpace ℝ (Fin 3) → ℂ) ξ :=
        fun ξ => congrFun (SchwartzMap.fourier_coe (f (k n))) ξ
      simp_rw [hF] at hbad
      linarith
    · obtain ⟨T₀, hT₀, hT₀_spec⟩ := hvan (φ j) (δ_bad / (4 * 2 ^ 10)) (by positivity)
      obtain ⟨N_τ, hN_τ⟩ := hτ_pos T₀
      obtain ⟨n, hn_ge, hEn_gt⟩ := hno (max (max N_dec N_τ) m_bad)
      have hn_dec : N_dec ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge
      have hn_τ : N_τ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
      have hn_mb : m_bad ≤ n := le_trans (le_max_right _ _) hn_ge
      have hkn_mb : m_bad ≤ k n := le_trans hn_mb (hk_mono.id_le n)
      have hEn_dec := (hN_dec n hn_dec).2 j
      have hw_le : NLSCritical.energy (f (k n) - ψ j n) ≤ ε₁ := by
        dsimp only [e] at hEn_gt; linarith
      have hw_nn : 0 ≤ NLSCritical.energy (f (k n) - ψ j n) :=
        MeasureTheory.integral_nonneg fun _ => add_nonneg
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
      have hψ_iic := (hT₀_spec (lam j n) (hψ_spec j n).1 (x j n) (τ j n) (ψ j n) (hψ_spec j n).2).1 (hN_τ n hn_τ)
      have hw_iic : ∫ τ in Set.Iic (0 : ℝ), ∫ y, ‖FourierTransform.fourierInv (fun ξ =>
            Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
              FourierTransform.fourier (⇑(f (k n) - ψ j n)) ξ) y‖ ^ 10 ≤
          δ_bad / (4 * 2 ^ 10) :=
        ((hstrich (f (k n) - ψ j n)).2).trans
          ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw_nn hw_le 5) hCS_pos.le).trans hCS_pow)
      have hsum_coe : (⇑(ψ j n) : EuclideanSpace ℝ (Fin 3) → ℂ) + ⇑(f (k n) - ψ j n) = ⇑(f (k n)) := by
        ext y; simp
      have htri_iic := (htri (ψ j n) (f (k n) - ψ j n)).2
      rw [hsum_coe] at htri_iic
      have hbad := (hm_bad (k n) hkn_mb).2
      have hF : ∀ ξ, (FourierTransform.fourier (f (k n)) : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) ξ =
          FourierTransform.fourier (f (k n) : EuclideanSpace ℝ (Fin 3) → ℂ) ξ :=
        fun ξ => congrFun (SchwartzMap.fourier_coe (f (k n))) ξ
      simp_rw [hF] at hbad
      dsimp only at htri_iic hw_iic hψ_iic
      have h210 : (2 ^ 10 : ℝ) * (δ_bad / (4 * 2 ^ 10)) = δ_bad / 4 := by ring
      linarith
    · obtain ⟨T₀, hT₀, hT₀_spec⟩ := hvan (φ j) (δ_bad / (4 * 2 ^ 10)) (by positivity)
      obtain ⟨N_τ, hN_τ⟩ := hτ_neg T₀
      obtain ⟨n, hn_ge, hEn_gt⟩ := hno (max (max N_dec N_τ) m_bad)
      have hn_dec : N_dec ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge
      have hn_τ : N_τ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
      have hn_mb : m_bad ≤ n := le_trans (le_max_right _ _) hn_ge
      have hkn_mb : m_bad ≤ k n := le_trans hn_mb (hk_mono.id_le n)
      have hEn_dec := (hN_dec n hn_dec).2 j
      have hw_le : NLSCritical.energy (f (k n) - ψ j n) ≤ ε₁ := by
        dsimp only [e] at hEn_gt; linarith
      have hw_nn : 0 ≤ NLSCritical.energy (f (k n) - ψ j n) :=
        MeasureTheory.integral_nonneg fun _ => add_nonneg
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
      have hψ_ici := (hT₀_spec (lam j n) (hψ_spec j n).1 (x j n) (τ j n) (ψ j n) (hψ_spec j n).2).2 (hN_τ n hn_τ)
      have hw_ici : ∫ τ in Set.Ici (0 : ℝ), ∫ y, ‖FourierTransform.fourierInv (fun ξ =>
            Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
              FourierTransform.fourier (⇑(f (k n) - ψ j n)) ξ) y‖ ^ 10 ≤
          δ_bad / (4 * 2 ^ 10) :=
        ((hstrich (f (k n) - ψ j n)).1).trans
          ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw_nn hw_le 5) hCS_pos.le).trans hCS_pow)
      have hsum_coe : (⇑(ψ j n) : EuclideanSpace ℝ (Fin 3) → ℂ) + ⇑(f (k n) - ψ j n) = ⇑(f (k n)) := by
        ext y; simp
      have htri_ici := (htri (ψ j n) (f (k n) - ψ j n)).1
      rw [hsum_coe] at htri_ici
      have hbad := (hm_bad (k n) hkn_mb).1
      have hF : ∀ ξ, (FourierTransform.fourier (f (k n)) : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) ξ =
          FourierTransform.fourier (f (k n) : EuclideanSpace ℝ (Fin 3) → ℂ) ξ :=
        fun ξ => congrFun (SchwartzMap.fourier_coe (f (k n))) ξ
      simp_rw [hF] at hbad
      dsimp only at htri_ici hw_ici hψ_ici
      have h210 : (2 ^ 10 : ℝ) * (δ_bad / (4 * 2 ^ 10)) = δ_bad / 4 := by ring
      linarith
  choose N_j hN_j using hsub_ev
  let N_shift : ℕ := max N_dec (Finset.univ.sup N_j)
  refine ⟨J, fun n => k (n + N_shift), fun a b hab => hk_mono (Nat.add_lt_add_right hab N_shift),
    φ, fun j n => lam j (n + N_shift), fun j n => x j (n + N_shift),
    fun j n => τ j (n + N_shift), fun j n => ψ j (n + N_shift), ?_, ?_, ?_, ?_⟩
  · intro j n
    have hge : N_j j ≤ n + N_shift := le_trans (Finset.le_sup (Finset.mem_univ j)) (le_trans (le_max_right _ _) (Nat.le_add_left _ _))
    exact ⟨(hψ_spec j (n + N_shift)).1, hN_j j (n + N_shift) hge, (hψ_spec j (n + N_shift)).2⟩
  · intro j
    rcases hτ_trich j with h0 | hp | hn
    · exact Or.inl fun n => h0 (n + N_shift)
    · refine Or.inr (Or.inl fun M => ?_)
      obtain ⟨N₀, hN₀⟩ := hp M
      exact ⟨N₀, fun n hn => hN₀ (n + N_shift) (le_trans hn (Nat.le_add_right _ _))⟩
    · refine Or.inr (Or.inr fun M => ?_)
      obtain ⟨N₀, hN₀⟩ := hn M
      exact ⟨N₀, fun n hn => hN₀ (n + N_shift) (le_trans hn (Nat.le_add_right _ _))⟩
  · intro j j' hne M
    obtain ⟨N₀, hN₀⟩ := horth j j' hne M
    exact ⟨N₀, fun n hn => hN₀ (n + N_shift) (le_trans hn (Nat.le_add_right _ _))⟩
  · intro n
    have hge : N_dec ≤ n + N_shift := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
    have h1 := (hN_dec (n + N_shift) hge).1
    exact ⟨by linarith, hrem (n + N_shift)⟩

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H3_R1
