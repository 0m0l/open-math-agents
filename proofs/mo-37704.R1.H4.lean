import OMAReductions.R_mo_37704_R1

open MeasureTheory Set Filter Topology
open OMA.S_mo_37704 (sphereParam sphereChart sphereMeasure SmoothOnSphere pX pY pZ)

namespace OMA.P_mo_37704_R1_H4

private lemma sin_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2

private lemma one_add_cos_pos_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    0 < 1 + Real.cos φ := by
  have hlt : -1 < Real.cos φ := by
    by_cases h0 : 0 ≤ φ
    · rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨h0, le_of_lt hφ.2⟩ ⟨le_of_lt Real.pi_pos, le_rfl⟩ hφ.2
    · push Not at h0
      rw [← Real.cos_neg φ, ← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith [hφ.1]⟩
        ⟨le_of_lt Real.pi_pos, le_rfl⟩ (by linarith [hφ.1])
  linarith

private lemma two_mul_arctan_div_add_sqrt {x y : ℝ} (hpos : 0 < x + Real.sqrt (x ^ 2 + y ^ 2)) :
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    let φ := 2 * Real.arctan (y / (x + r))
    0 < r ∧ φ ∈ Ioo (-Real.pi) Real.pi ∧
      Real.cos φ = x / r ∧ Real.sin φ = y / r := by
  intro r φ
  have hr_pos : 0 < r := by
    by_contra hr
    push Not at hr
    have hr0 : r = 0 := le_antisymm hr (Real.sqrt_nonneg _)
    have hsq : x ^ 2 + y ^ 2 ≤ 0 := Real.sqrt_eq_zero'.mp hr0
    have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    linarith
  have hsq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hφ_mem : φ ∈ Ioo (-Real.pi) Real.pi := by
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan (y / (x + r)),
      Real.arctan_lt_pi_div_two (y / (x + r))]
  set t := y / (x + r) with ht_eq
  have ht_def : Real.tan (φ / 2) = t := by
    have hdiv : φ / 2 = Real.arctan t := by ring
    rw [hdiv, Real.tan_arctan]
  have h1t : 1 + t ^ 2 = 2 * r / (x + r) := by
    have hne : x + r ≠ 0 := ne_of_gt hpos
    rw [ht_eq]
    field_simp [hne]
    nlinarith [hsq]
  have hcos_half_ne : Real.cos (φ / 2) ≠ 0 := by
    have h1 : -(Real.pi / 2) < φ / 2 := by linarith [hφ_mem.1]
    have h2 : φ / 2 < Real.pi / 2 := by linarith [hφ_mem.2]
    exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩)
  have hsec : 1 + t ^ 2 = 1 / Real.cos (φ / 2) ^ 2 := by
    rw [← ht_def, Real.tan_eq_sin_div_cos]
    field_simp [hcos_half_ne]
    linarith [Real.sin_sq_add_cos_sq (φ / 2)]
  have hcos2 : Real.cos (φ / 2) ^ 2 = (x + r) / (2 * r) := by
    have hrne : r ≠ 0 := ne_of_gt hr_pos
    have hne : x + r ≠ 0 := ne_of_gt hpos
    have h1 : 1 / Real.cos (φ / 2) ^ 2 = 2 * r / (x + r) := hsec.symm.trans h1t
    field_simp [hcos_half_ne, hrne, hne] at h1 ⊢
    linarith
  have hcos_φ : Real.cos φ = x / r := by
    have h2 : φ = 2 * (φ / 2) := by ring
    rw [h2, Real.cos_two_mul, hcos2]
    have hrne : r ≠ 0 := ne_of_gt hr_pos
    field_simp [hrne]
    ring
  have hsin_φ : Real.sin φ = y / r := by
    have h2 : φ = 2 * (φ / 2) := by ring
    rw [h2, Real.sin_two_mul]
    have hsin_half : Real.sin (φ / 2) = t * Real.cos (φ / 2) := by
      rw [← ht_def, Real.tan_eq_sin_div_cos]
      field_simp [hcos_half_ne]
    rw [hsin_half]
    have hmul : 2 * (t * Real.cos (φ / 2)) * Real.cos (φ / 2) = 2 * t * Real.cos (φ / 2) ^ 2 := by
      ring
    rw [hmul, hcos2]
    have hrne : r ≠ 0 := ne_of_gt hr_pos
    have hne : x + r ≠ 0 := ne_of_gt hpos
    rw [ht_eq]
    field_simp [hrne, hne]
  exact ⟨hr_pos, hφ_mem, hcos_φ, hsin_φ⟩

private lemma two_mul_arctan_sphereParam {θ φ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    let v := sphereParam θ φ
    0 < v.1 + Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2) ∧
    v.2.2 ∈ Ioo (-1 : ℝ) 1 ∧
    Real.arccos v.2.2 = θ ∧
    2 * Real.arctan (v.2.1 / (v.1 + Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2))) = φ := by
  intro v
  have hs : 0 < Real.sin θ := sin_pos_of_mem_Ioo hθ
  have hsq : v.1 ^ 2 + v.2.1 ^ 2 = Real.sin θ ^ 2 := by
    simp only [v, sphereParam]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have hsqrt : Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2) = Real.sin θ := by
    rw [hsq, Real.sqrt_sq (le_of_lt hs)]
  have hpos : 0 < v.1 + Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2) := by
    rw [hsqrt]
    simp only [v, sphereParam]
    have hc : 0 < 1 + Real.cos φ := one_add_cos_pos_of_mem_Ioo hφ
    nlinarith
  have hz : v.2.2 ∈ Ioo (-1 : ℝ) 1 := by
    simp only [v, sphereParam, mem_Ioo]
    constructor
    · rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩ ⟨le_of_lt Real.pi_pos, le_rfl⟩ hθ.2
    · rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩ hθ.1
  have harccos : Real.arccos v.2.2 = θ := by
    simp only [v, sphereParam]
    exact Real.arccos_cos (le_of_lt hθ.1) (le_of_lt hθ.2)
  have harctan : 2 * Real.arctan (v.2.1 / (v.1 + Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2))) = φ := by
    rw [hsqrt]
    simp only [v, sphereParam]
    have hc : 0 < Real.cos (φ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hratio : Real.sin θ * Real.sin φ / (Real.sin θ * Real.cos φ + Real.sin θ) =
        Real.tan (φ / 2) := by
      have h1 : φ = 2 * (φ / 2) := by ring
      rw [Real.tan_eq_sin_div_cos]
      have hsin : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
        conv_lhs => rw [h1, Real.sin_two_mul]
      have hcos : Real.cos φ + 1 = 2 * Real.cos (φ / 2) ^ 2 := by
        conv_lhs => rw [h1, Real.cos_two_mul]
        ring
      have hdenom : Real.sin θ * Real.cos φ + Real.sin θ =
          Real.sin θ * (2 * Real.cos (φ / 2) ^ 2) := by
        nlinarith [hcos]
      rw [hsin, hdenom]
      have hsne : Real.sin θ ≠ 0 := ne_of_gt hs
      have hcne : Real.cos (φ / 2) ≠ 0 := ne_of_gt hc
      field_simp [hsne, hcne]
    rw [hratio, Real.arctan_tan (by linarith [hφ.1]) (by linarith [hφ.2])]
    ring
  exact ⟨hpos, hz, harccos, harctan⟩

private lemma smoothOnSphere_of_product {χ η : ℝ → ℂ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_supp : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ Ioo 0 Real.pi)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ioo (-Real.pi) Real.pi) :
    SmoothOnSphere (fun p => χ p.1 * η p.2) := by
  by_cases hχe : (tsupport χ).Nonempty
  swap
  · refine ⟨0, contDiff_const, fun p _ => ?_⟩
    have h0 : χ p.1 = 0 := by
      by_contra hne
      exact hχe ⟨p.1, subset_tsupport χ hne⟩
    simp [h0]
  by_cases hηe : (tsupport η).Nonempty
  swap
  · refine ⟨0, contDiff_const, fun p _ => ?_⟩
    have h0 : η p.2 = 0 := by
      by_contra hne
      exact hηe ⟨p.2, subset_tsupport η hne⟩
    simp [h0]
  obtain ⟨θ₀, hθ₀, hδ_min⟩ := hχ_supp.exists_isMinOn hχe Real.continuous_sin.continuousOn
  set δ := Real.sin θ₀
  have hδ_pos : 0 < δ := sin_pos_of_mem_Ioo (hχ_sub hθ₀)
  obtain ⟨θ₁, hθ₁, hm_max⟩ := hχ_supp.exists_isMaxOn hχe
    (continuous_abs.comp Real.continuous_cos).continuousOn
  set m := |Real.cos θ₁|
  have hm_lt : m < 1 := by
    have h1 := hχ_sub hθ₁
    have hcos_mem : Real.cos θ₁ ∈ Ioo (-1 : ℝ) 1 := by
      constructor
      · rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨le_of_lt h1.1, le_of_lt h1.2⟩
          ⟨le_of_lt Real.pi_pos, le_rfl⟩ h1.2
      · rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩
          ⟨le_of_lt h1.1, le_of_lt h1.2⟩ h1.1
    exact abs_lt.mpr hcos_mem
  obtain ⟨φ₀, hφ₀, hε_min⟩ := hη_supp.exists_isMinOn hηe
    (continuousOn_const.add Real.continuous_cos.continuousOn : ContinuousOn (fun φ => (1 : ℝ) + Real.cos φ) _)
  set ε := 1 + Real.cos φ₀
  have hε_pos : 0 < ε := one_add_cos_pos_of_mem_Ioo (hη_sub hφ₀)
  let w : ℝ → ℝ := fun r2 => Real.smoothTransition ((r2 - δ ^ 2 / 4) / (δ ^ 2 / 4))
  let U : Set (ℝ × ℝ × ℝ) :=
    {v | 0 < v.1 + Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2) ∧ v.2.2 ∈ Ioo (-1 : ℝ) 1}
  let G : ℝ × ℝ × ℝ → ℂ := fun v =>
    ((w (v.1 ^ 2 + v.2.1 ^ 2) : ℝ) : ℂ) * χ (Real.arccos v.2.2) *
      η (2 * Real.arctan (v.2.1 / (v.1 + Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2))))
  let F : ℝ × ℝ × ℝ → ℂ := fun v => if v ∈ U then G v else 0
  have hU_open : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt continuous_const (continuous_fst.add
        (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add
          ((continuous_fst.comp continuous_snd).pow 2))))
    · exact isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v ∈ U
    · have hEq : F =ᶠ[𝓝 v] G := by
        filter_upwards [hU_open.mem_nhds hv] with u hu
        exact if_pos hu
      refine ContDiffAt.congr_of_eventuallyEq ?_ hEq
      have hpos : 0 < v.1 + Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2) := hv.1
      have hr2_ne : v.1 ^ 2 + v.2.1 ^ 2 ≠ 0 := by
        intro h0
        have hx0 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
        rw [h0, Real.sqrt_zero, hx0, add_zero] at hpos
        exact lt_irrefl 0 hpos
      have hw_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ × ℝ =>
          ((w (u.1 ^ 2 + u.2.1 ^ 2) : ℝ) : ℂ)) v := by
        have hw0 : ContDiff ℝ (⊤ : ℕ∞) w :=
          Real.smoothTransition.contDiff.comp
            ((contDiff_id.sub contDiff_const).div_const _)
        exact Complex.ofRealCLM.contDiff.contDiffAt.comp v
          (hw0.contDiffAt.comp v ((contDiff_fst.pow 2).add
            ((contDiff_fst.comp contDiff_snd).pow 2)).contDiffAt)
      have hχ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ × ℝ => χ (Real.arccos u.2.2)) v := by
        have harc : ContDiffAt ℝ (⊤ : ℕ∞) Real.arccos v.2.2 :=
          Real.contDiffAt_arccos (ne_of_gt hv.2.1) (ne_of_lt hv.2.2)
        have hproj : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ × ℝ => u.2.2) v :=
          (contDiff_snd.comp contDiff_snd).contDiffAt
        exact hχ.contDiffAt.comp v (ContDiffAt.comp (g := Real.arccos) v harc hproj)
      have hη_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ × ℝ =>
          η (2 * Real.arctan (u.2.1 / (u.1 + Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2))))) v := by
        have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun u : ℝ × ℝ × ℝ => Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2)) v :=
          ContDiffAt.sqrt ((contDiff_fst.pow 2).add
            ((contDiff_fst.comp contDiff_snd).pow 2)).contDiffAt hr2_ne
        have hden : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun u : ℝ × ℝ × ℝ => u.1 + Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2)) v :=
          contDiff_fst.contDiffAt.add hsqrt
        have hdiv : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun u : ℝ × ℝ × ℝ => u.2.1 / (u.1 + Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2))) v :=
          (contDiff_fst.comp contDiff_snd).contDiffAt.div hden (ne_of_gt hpos)
        have hatan : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun u : ℝ × ℝ × ℝ => 2 * Real.arctan (u.2.1 / (u.1 + Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2)))) v :=
          contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp v hdiv)
        exact hη.contDiffAt.comp v hatan
      exact (hw_cd.mul hχ_cd).mul hη_cd
    · suffices hEq : F =ᶠ[𝓝 v] 0 by
        exact contDiffAt_const.congr_of_eventuallyEq hEq
      by_cases hz : v.2.2 ∉ Ioo (-1 : ℝ) 1
      · have hopen : IsOpen {u : ℝ × ℝ × ℝ | m < |u.2.2|} :=
          isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.comp continuous_snd))
        have hv_mem : m < |v.2.2| := by
          simp only [mem_Ioo, not_and_or, not_lt] at hz
          rcases hz with hle | hge
          · have : 1 ≤ |v.2.2| := by rw [abs_of_nonpos (by linarith)]; linarith
            linarith
          · have : 1 ≤ |v.2.2| := by rw [abs_of_nonneg (by linarith)]; linarith
            linarith
        filter_upwards [hopen.mem_nhds hv_mem] with u hu
        simp only [F, Pi.zero_apply]
        split_ifs with huU
        · have hnot : Real.arccos u.2.2 ∉ tsupport χ := by
            intro hmem
            have hle : |Real.cos (Real.arccos u.2.2)| ≤ m := hm_max hmem
            have hcos : Real.cos (Real.arccos u.2.2) = u.2.2 :=
              Real.cos_arccos (le_of_lt huU.2.1) (le_of_lt huU.2.2)
            rw [hcos] at hle
            linarith
          have hχ0 : χ (Real.arccos u.2.2) = 0 := image_eq_zero_of_notMem_tsupport hnot
          simp [G, hχ0]
        · rfl
      · push Not at hz
        have hle0 : v.1 + Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2) ≤ 0 := by
          by_contra hgt
          push Not at hgt
          exact hv ⟨hgt, hz⟩
        by_cases hr2 : v.1 ^ 2 + v.2.1 ^ 2 < δ ^ 2 / 4
        · have hopen : IsOpen {u : ℝ × ℝ × ℝ | u.1 ^ 2 + u.2.1 ^ 2 < δ ^ 2 / 4} :=
            isOpen_lt ((continuous_fst.pow 2).add
              ((continuous_fst.comp continuous_snd).pow 2)) continuous_const
          filter_upwards [hopen.mem_nhds hr2] with u hu
          simp only [F, Pi.zero_apply]
          split_ifs with huU
          · have hw0 : w (u.1 ^ 2 + u.2.1 ^ 2) = 0 := by
              apply Real.smoothTransition.zero_of_nonpos
              exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
            simp [G, hw0]
          · rfl
        · push Not at hr2
          have hopen : IsOpen {u : ℝ × ℝ × ℝ | δ ^ 2 / 8 < u.1 ^ 2 + u.2.1 ^ 2 ∧
              u.1 + Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2) < (δ / 4) * ε} :=
            (isOpen_lt continuous_const ((continuous_fst.pow 2).add
              ((continuous_fst.comp continuous_snd).pow 2))).inter
            (isOpen_lt (continuous_fst.add (Real.continuous_sqrt.comp
              ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))))
              continuous_const)
          have hv_mem : δ ^ 2 / 8 < v.1 ^ 2 + v.2.1 ^ 2 ∧
              v.1 + Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2) < (δ / 4) * ε := by
            constructor
            · nlinarith [sq_pos_of_pos hδ_pos]
            · have : 0 < (δ / 4) * ε := by positivity
              linarith
          filter_upwards [hopen.mem_nhds hv_mem] with u hu
          simp only [F, Pi.zero_apply]
          split_ifs with huU
          · obtain ⟨hr_pos, _, hcos_φ, _⟩ := two_mul_arctan_div_add_sqrt huU.1
            set r := Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2)
            have hr_gt : δ / 4 < r := by
              have hsq : (δ / 4) ^ 2 < u.1 ^ 2 + u.2.1 ^ 2 := by nlinarith [hu.1, sq_pos_of_pos hδ_pos]
              have := Real.sqrt_lt_sqrt (by positivity) hsq
              rwa [Real.sqrt_sq (by positivity)] at this
            have h1c : 1 + Real.cos (2 * Real.arctan (u.2.1 / (u.1 + r))) < ε := by
              rw [hcos_φ]
              have hrne : r ≠ 0 := ne_of_gt hr_pos
              have hsum : 1 + u.1 / r = (u.1 + r) / r := by field_simp [hrne]; ring
              rw [hsum, div_lt_iff₀ hr_pos]
              nlinarith [hu.2, hε_pos]
            have hnot : 2 * Real.arctan (u.2.1 / (u.1 + r)) ∉ tsupport η := by
              intro hmem
              have hle : ε ≤ 1 + Real.cos (2 * Real.arctan (u.2.1 / (u.1 + r))) := hε_min hmem
              linarith
            have hη0 : η (2 * Real.arctan (u.2.1 / (u.1 + r))) = 0 :=
              image_eq_zero_of_notMem_tsupport hnot
            simp [G, r, hη0]
          · rfl
  refine ⟨F, hF_smooth, fun p hp => ?_⟩
  obtain ⟨hpos, hz, harccos, harctan⟩ := two_mul_arctan_sphereParam hp.1 hp.2
  have hvU : sphereParam p.1 p.2 ∈ U := ⟨hpos, hz⟩
  simp only [F, if_pos hvU, G, harccos, harctan]
  by_cases hp1 : p.1 ∈ tsupport χ
  · have hsin_ge : δ ≤ Real.sin p.1 := hδ_min hp1
    have hsq : (sphereParam p.1 p.2).1 ^ 2 + (sphereParam p.1 p.2).2.1 ^ 2 = Real.sin p.1 ^ 2 := by
      simp only [sphereParam]
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    have hw1 : w ((sphereParam p.1 p.2).1 ^ 2 + (sphereParam p.1 p.2).2.1 ^ 2) = 1 := by
      rw [hsq]
      apply Real.smoothTransition.one_of_one_le
      rw [one_le_div (by positivity)]
      nlinarith [hsin_ge, hδ_pos]
    simp [hw1]
  · have hχ0 : χ p.1 = 0 := image_eq_zero_of_notMem_tsupport hp1
    simp [hχ0]

/-! ### Section 2: 1D Du Bois-Reymond and axial deficiency (`pZ`) -/

private lemma exists_smooth_bump_Ioo {a b : ℝ} (hab : a < b) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ Ioo a b ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x = 1 := by
  let B : ContDiffBump ((a + b) / 2) :=
    { rIn := (b - a) / 6
      rOut := (b - a) / 3
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hB_pos : 0 < ∫ x, B x := B.integral_pos
  refine ⟨fun x => (∫ y, B y)⁻¹ * B x, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul B.contDiff
  · exact B.hasCompactSupport.mul_left
  · refine Subset.trans (tsupport_mul_subset_right (f := fun _ => (∫ y, B y)⁻¹) (g := fun x => B x)) ?_
    rw [B.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    dsimp only [B] at hx
    constructor <;> linarith [hx.1, hx.2]
  · intro x
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hB_pos)) (B.nonneg)
  · rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt hB_pos)]

private lemma ae_const_of_integral_deriv_smul_eq_zero {F : ℝ → ℂ}
    (hF : LocallyIntegrableOn F (Ioo 0 Real.pi) volume)
    (hzero : ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ Ioo 0 Real.pi → ∫ θ, deriv g θ • F θ = 0) :
    ∃ C : ℂ, ∀ᵐ θ, θ ∈ Ioo 0 Real.pi → F θ = C := by
  obtain ⟨ρ, hρ_cd, hρ_supp, hρ_sub, _, hρ_int⟩ := exists_smooth_bump_Ioo Real.pi_pos
  let C : ℂ := ∫ θ, ρ θ • F θ
  refine ⟨C, ?_⟩
  have hFC_loc : LocallyIntegrableOn (fun θ => F θ - C) (Ioo 0 Real.pi) volume :=
    hF.sub (continuousOn_const.locallyIntegrableOn isOpen_Ioo.measurableSet)
  suffices hsub : ∀ᵐ θ, θ ∈ Ioo 0 Real.pi → F θ - C = 0 by
    filter_upwards [hsub] with θ hθ hmem
    exact sub_eq_zero.mp (hθ hmem)
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hFC_loc
  intro h hh_cd hh_supp hh_sub
  let I_h : ℝ := ∫ s, h s
  let v : ℝ → ℝ := fun θ => h θ - I_h * ρ θ
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := hh_cd.sub (contDiff_const.mul hρ_cd)
  have hv_supp : HasCompactSupport v := hh_supp.sub (hρ_supp.mul_left)
  have hv_sub : tsupport v ⊆ Ioo 0 Real.pi := by
    refine (tsupport_sub _ _).trans (union_subset hh_sub ?_)
    exact Subset.trans (tsupport_mul_subset_right (f := fun _ => I_h) (g := ρ)) hρ_sub
  have hv_int_zero : ∫ s, v s = 0 := by
    have hh_int : Integrable h := hh_cd.continuous.integrable_of_hasCompactSupport hh_supp
    have hρ_int' : Integrable ρ := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_supp
    change ∫ s, (h s - I_h * ρ s) = 0
    rw [integral_sub hh_int (hρ_int'.const_mul I_h), integral_const_mul, hρ_int, mul_one, sub_self]
  let g : ℝ → ℝ := fun θ => ∫ t in (0 : ℝ)..θ, v t
  have hg_deriv : ∀ θ, HasDerivAt g (v θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hv_cd.continuous.intervalIntegrable 0 θ)
      (hv_cd.continuous.stronglyMeasurableAtFilter _ _) hv_cd.continuous.continuousAt
  have hg_deriv_eq : deriv g = v := funext fun θ => (hg_deriv θ).deriv
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun θ => (hg_deriv θ).differentiableAt, hg_deriv_eq.symm ▸ hv_cd⟩
  have hv_nonempty_or : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < Real.pi ∧ tsupport v ⊆ Icc a b := by
    by_cases hne : (tsupport v).Nonempty
    · obtain ⟨a, ha, ha_min⟩ := hv_supp.exists_isMinOn hne continuousOn_id
      obtain ⟨b, hb, hb_max⟩ := hv_supp.exists_isMaxOn hne continuousOn_id
      exact ⟨a, b, (hv_sub ha).1, ha_min hb, (hv_sub hb).2, fun x hx => ⟨ha_min hx, hb_max hx⟩⟩
    · refine ⟨Real.pi / 4, Real.pi / 2, by positivity, by linarith [Real.pi_pos],
        by linarith [Real.pi_pos], ?_⟩
      intro x hx
      exact absurd ⟨x, hx⟩ hne
  obtain ⟨a, b, ha0, hab, hbπ, hv_Icc⟩ := hv_nonempty_or
  have hg_vanish : ∀ θ, θ ∉ Icc a b → g θ = 0 := by
    intro θ hθ
    simp only [mem_Icc, not_and_or, not_le] at hθ
    rcases hθ with hlt | hgt
    · simp only [g]
      have hzero_on : ∀ t ∈ uIcc (0 : ℝ) θ, v t = 0 := by
        intro t ht
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have htab := hv_Icc hmem
        have htle : t ≤ max 0 θ := by
          rcases le_total 0 θ with h0θ | hθ0
          · rw [uIcc_of_le h0θ] at ht; exact le_trans ht.2 (le_max_right _ _)
          · rw [uIcc_of_ge hθ0] at ht; exact le_trans ht.2 (le_max_left _ _)
        have : max 0 θ < a := max_lt ha0 hlt
        linarith [htab.1]
      rw [intervalIntegral.integral_congr hzero_on, intervalIntegral.integral_zero]
    · have hInt_v : Integrable v := hv_cd.continuous.integrable_of_hasCompactSupport hv_supp
      have h0θ : g θ = ∫ s, v s := by
        simp only [g]
        rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ θ)]
        symm
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        by_cases hs : s ∈ Ioc 0 θ
        · simp [hs]
        · rw [indicator_of_notMem hs]
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          have hsab := hv_Icc hmem
          exact hs ⟨lt_of_lt_of_le ha0 hsab.1, le_of_lt (lt_of_le_of_lt hsab.2 hgt)⟩
      rw [h0θ, hv_int_zero]
  have hg_sub_Icc : tsupport g ⊆ Icc a b := by
    refine closure_minimal ?_ isClosed_Icc
    intro θ hθ
    by_contra hnot
    exact hθ (hg_vanish θ hnot)
  have hg_supp : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) hg_sub_Icc
  have hg_sub : tsupport g ⊆ Ioo 0 Real.pi :=
    hg_sub_Icc.trans (fun x hx => ⟨lt_of_lt_of_le ha0 hx.1, lt_of_le_of_lt hx.2 hbπ⟩)
  have h0 := hzero g hg_cd hg_supp hg_sub
  rw [hg_deriv_eq] at h0
  have smul_int : ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 Real.pi → Integrable (fun θ => φ θ • F θ) := by
    intro φ hφ_cd hφ_supp hφ_sub
    have hK : IntegrableOn F (tsupport φ) volume := hF.integrableOn_compact_subset hφ_sub hφ_supp
    obtain ⟨M, hM⟩ := hφ_supp.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
    have hK' : IntegrableOn (fun θ => φ θ • F θ) (tsupport φ) volume := by
      refine (hK.norm.const_mul M).mono' (hφ_cd.continuous.aestronglyMeasurable.smul hK.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (isClosed_tsupport φ).measurableSet] with θ hθ
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM θ hθ) (norm_nonneg _)
    exact (integrableOn_iff_integrable_of_support_subset
      (fun θ hθ => subset_tsupport φ (fun h0 => hθ (by simp [h0])))).mp hK'
  have hhF_int : Integrable (fun θ => h θ • F θ) := smul_int h hh_cd hh_supp hh_sub
  have hρF_int : Integrable (fun θ => ρ θ • F θ) := smul_int ρ hρ_cd hρ_supp hρ_sub
  have hh_int : Integrable h := hh_cd.continuous.integrable_of_hasCompactSupport hh_supp
  have h0' : (∫ θ, h θ • F θ) - I_h • C = 0 := by
    have hsub_eq : (fun θ => v θ • F θ) = fun θ => h θ • F θ - I_h • (ρ θ • F θ) := by
      ext θ
      simp only [v, sub_smul, mul_smul]
    have hρF_smul : Integrable (fun θ => I_h • (ρ θ • F θ)) := hρF_int.smul I_h
    rw [hsub_eq, integral_sub hhF_int hρF_smul, integral_smul] at h0
    exact h0
  have hgoal : ∫ θ, h θ • (F θ - C) = (∫ θ, h θ • F θ) - I_h • C := by
    have h1 : (fun θ => h θ • (F θ - C)) = fun θ => h θ • F θ - h θ • C := by
      ext θ; simp [smul_sub]
    rw [h1, integral_sub hhF_int (hh_int.smul_const C), integral_smul_const]
  rw [hgoal, h0']

private lemma exists_smooth_indicator_approx {a b c d : ℝ}
    (ha : a < c) (hd : d < b) :
    ∃ η : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (η n) ∧ HasCompactSupport (η n) ∧ tsupport (η n) ⊆ Ioo a b) ∧
      (∀ n x, 0 ≤ η n x ∧ η n x ≤ 1) ∧
      (∀ x, Tendsto (fun n => η n x) atTop (𝓝 ((Icc c d).indicator (fun _ => (1 : ℝ)) x))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / (c - a)) (1 / (b - d)))
  have hN1 : 1 / (c - a) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN2 : 1 / (b - d) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  let η : ℕ → ℝ → ℝ := fun n x =>
    Real.smoothTransition (1 + ((n + N : ℕ) : ℝ) * (x - c)) *
    Real.smoothTransition (1 + ((n + N : ℕ) : ℝ) * (d - x))
  refine ⟨η, ?_, ?_, ?_⟩
  · intro n
    have hcd_n : ContDiff ℝ (⊤ : ℕ∞) (η n) :=
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))).mul
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id))))
    have hm_pos : (0 : ℝ) < ((n + N : ℕ) : ℝ) := by
      have h0 : 0 < 1 / (c - a) := div_pos one_pos (sub_pos.mpr ha)
      have : (N : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N n
      linarith
    have hsub_Icc : tsupport (η n) ⊆ Icc (c - 1 / ((n + N : ℕ) : ℝ)) (d + 1 / ((n + N : ℕ) : ℝ)) := by
      refine closure_minimal ?_ isClosed_Icc
      intro x hx
      by_contra hnot
      simp only [mem_Icc, not_and_or, not_le] at hnot
      apply hx
      simp only [η]
      rcases hnot with hlt | hgt
      · have hle : 1 + ((n + N : ℕ) : ℝ) * (x - c) ≤ 0 := by
          have h1 : 1 / ((n + N : ℕ) : ℝ) < c - x := by linarith
          have h2 : 1 < (c - x) * ((n + N : ℕ) : ℝ) := (div_lt_iff₀ hm_pos).mp h1
          nlinarith
        rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]
      · have hle : 1 + ((n + N : ℕ) : ℝ) * (d - x) ≤ 0 := by
          have h1 : 1 / ((n + N : ℕ) : ℝ) < x - d := by linarith
          have h2 : 1 < (x - d) * ((n + N : ℕ) : ℝ) := (div_lt_iff₀ hm_pos).mp h1
          nlinarith
        rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]
    have hsub_Ioo : tsupport (η n) ⊆ Ioo a b := by
      refine hsub_Icc.trans fun x hx => ?_
      have hNle : (N : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N n
      have h1 : 1 / ((n + N : ℕ) : ℝ) < c - a := by
        rw [div_lt_iff₀ hm_pos]
        have := (div_lt_iff₀ (sub_pos.mpr ha)).mp hN1
        nlinarith [sub_pos.mpr ha]
      have h2 : 1 / ((n + N : ℕ) : ℝ) < b - d := by
        rw [div_lt_iff₀ hm_pos]
        have := (div_lt_iff₀ (sub_pos.mpr hd)).mp hN2
        nlinarith [sub_pos.mpr hd]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨hcd_n, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub_Icc, hsub_Ioo⟩
  · intro n x
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  · intro x
    by_cases hx : x ∈ Icc c d
    · rw [indicator_of_mem hx]
      refine tendsto_const_nhds.congr fun n => ?_
      simp only [η]
      have h1 : 1 ≤ 1 + ((n + N : ℕ) : ℝ) * (x - c) := by
        have : 0 ≤ ((n + N : ℕ) : ℝ) * (x - c) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hx.1)
        linarith
      have h2 : 1 ≤ 1 + ((n + N : ℕ) : ℝ) * (d - x) := by
        have : 0 ≤ ((n + N : ℕ) : ℝ) * (d - x) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hx.2)
        linarith
      rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]
    · rw [indicator_of_notMem hx]
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with hlt | hgt
      · obtain ⟨M, hM⟩ := exists_nat_gt (1 / (c - x))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop M] with n hn
        simp only [η]
        have hMle : (M : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast le_trans hn (Nat.le_add_right n N)
        have hle : 1 + ((n + N : ℕ) : ℝ) * (x - c) ≤ 0 := by
          have := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hM
          nlinarith [sub_pos.mpr hlt]
        rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]
      · obtain ⟨M, hM⟩ := exists_nat_gt (1 / (x - d))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop M] with n hn
        simp only [η]
        have hMle : (M : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast le_trans hn (Nat.le_add_right n N)
        have hle : 1 + ((n + N : ℕ) : ℝ) * (d - x) ≤ 0 := by
          have := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hM
          nlinarith [sub_pos.mpr hgt]
        rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]

private lemma integral_mul_sq_le_mul_integral_sq {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable (fun x => (f x) ^ 2) μ) (hg : Integrable (fun x => (g x) ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, (g x) ^ 2 ∂μ
  set C := ∫ x, f x * g x ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * C * t + B := by
    intro t
    have hnonneg : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        fun x => (t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x)) + (g x) ^ 2 := by
      ext x; ring
    have h12 : Integrable (fun x => t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x)) μ :=
      (hf.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    rw [hexp, integral_add h12 hg,
      integral_sub (hf.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    linarith
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  by_cases hA : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ -2 * C * t + B := fun t => by
      have := hquad t; rw [hA, zero_mul, zero_sub] at this; linarith
    have hC0 : C = 0 := by
      by_contra hC
      have h1 := hlin ((B + 1) / (2 * C))
      have h2 : 2 * C * ((B + 1) / (2 * C)) = B + 1 := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hC)
      linarith
    rw [hC0, hA]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have h1 := hquad (C / A)
    have h2 : A * (C / A) ^ 2 - 2 * C * (C / A) + B = B - C ^ 2 / A := by
      field_simp [hA]; ring
    rw [h2] at h1
    have h3 : C ^ 2 / A ≤ B := by linarith
    exact (div_le_iff₀ hApos).mp h3 |> fun h => by linarith

private noncomputable def expWeight (c θ : ℝ) : ℝ :=
  Real.exp (c * Real.log (Real.tan (θ / 2)))

private lemma expWeight_props {c θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    0 < expWeight c θ ∧
    HasDerivAt (expWeight c) (c / Real.sin θ * expWeight c θ) θ ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (expWeight c) θ := by
  have hθ2 : θ / 2 ∈ Ioo 0 (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ2.1, Real.pi_pos], hθ2.2⟩
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hθ2.1 (by linarith [hθ2.2, Real.pi_pos])
  have htan_pos : 0 < Real.tan (θ / 2) := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  have hpos : 0 < expWeight c θ := Real.exp_pos _
  have h1 : HasDerivAt (fun t => t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have h2 : HasDerivAt (fun t => Real.tan (t / 2))
      (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)) θ :=
    HasDerivAt.comp (h₂ := Real.tan) θ (Real.hasDerivAt_tan (ne_of_gt hcos_pos)) h1
  have h3 : HasDerivAt (fun t => Real.log (Real.tan (t / 2)))
      ((1 / Real.cos (θ / 2) ^ 2 * (1 / 2)) / Real.tan (θ / 2)) θ :=
    h2.log (ne_of_gt htan_pos)
  have hderiv_simp : (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)) / Real.tan (θ / 2) = 1 / Real.sin θ := by
    rw [Real.tan_eq_sin_div_cos]
    have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h : θ = 2 * (θ / 2) := by ring
      conv_lhs => rw [h, Real.sin_two_mul]
    rw [hsin_eq]
    have hcne : Real.cos (θ / 2) ≠ 0 := ne_of_gt hcos_pos
    have hsne : Real.sin (θ / 2) ≠ 0 := ne_of_gt hsin_pos
    field_simp [hcne, hsne]
  rw [hderiv_simp] at h3
  have h4 : HasDerivAt (expWeight c) (expWeight c θ * (c * (1 / Real.sin θ))) θ :=
    (h3.const_mul c).exp
  have hderiv : HasDerivAt (expWeight c) (c / Real.sin θ * expWeight c θ) θ := by
    convert h4 using 1; ring
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (expWeight c) θ := by
    have hcd1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => t / 2) θ :=
      (contDiff_id.div_const 2).contDiffAt
    have hcd2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.tan (t / 2)) θ := by
      have htan_eq : (fun t : ℝ => Real.tan (t / 2)) = fun t => Real.sin (t / 2) / Real.cos (t / 2) := by
        ext t; exact Real.tan_eq_sin_div_cos (t / 2)
      rw [htan_eq]
      exact (Real.contDiff_sin.contDiffAt.comp θ hcd1).div
        (Real.contDiff_cos.contDiffAt.comp θ hcd1) (ne_of_gt hcos_pos)
    exact (contDiffAt_const.mul (hcd2.log (ne_of_gt htan_pos))).exp
  exact ⟨hpos, hderiv, hcd⟩

private lemma expWeight_sq_div_sin_unbounded {c : ℝ} (hc : c ≠ 0) (M : ℝ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < Real.pi ∧
      M < ∫ θ in a..b, expWeight c θ ^ 2 / Real.sin θ := by
  have hint_eq : ∀ a b : ℝ, 0 < a → a < b → b < Real.pi →
      ∫ θ in a..b, expWeight c θ ^ 2 / Real.sin θ =
        (expWeight c b ^ 2 - expWeight c a ^ 2) / (2 * c) := by
    intro a b ha hab hb
    have hderiv : ∀ θ ∈ uIcc a b,
        HasDerivAt (fun t => expWeight c t ^ 2 / (2 * c))
          (expWeight c θ ^ 2 / Real.sin θ) θ := by
      intro θ hθ
      rw [uIcc_of_le (le_of_lt hab)] at hθ
      have hθ_mem : θ ∈ Ioo 0 Real.pi := ⟨lt_of_lt_of_le ha hθ.1, lt_of_le_of_lt hθ.2 hb⟩
      have hd := (expWeight_props (c := c) hθ_mem).2.1
      have hsq : HasDerivAt (fun t => expWeight c t ^ 2)
          (2 * expWeight c θ * (c / Real.sin θ * expWeight c θ)) θ := by
        simpa [pow_one] using hd.fun_pow 2
      have hdiv : HasDerivAt (fun t => expWeight c t ^ 2 / (2 * c))
          (2 * expWeight c θ * (c / Real.sin θ * expWeight c θ) / (2 * c)) θ :=
        hsq.div_const (2 * c)
      have hval : 2 * expWeight c θ * (c / Real.sin θ * expWeight c θ) / (2 * c) =
          expWeight c θ ^ 2 / Real.sin θ := by
        have hsne : Real.sin θ ≠ 0 := ne_of_gt (sin_pos_of_mem_Ioo hθ_mem)
        field_simp [hc, hsne]
      exact hval ▸ hdiv
    have hcont : ContinuousOn (fun θ => expWeight c θ ^ 2 / Real.sin θ) (uIcc a b) := by
      intro θ hθ
      rw [uIcc_of_le (le_of_lt hab)] at hθ
      have hθ_mem : θ ∈ Ioo 0 Real.pi := ⟨lt_of_lt_of_le ha hθ.1, lt_of_le_of_lt hθ.2 hb⟩
      have hc1 : ContinuousAt (fun t => expWeight c t ^ 2) θ :=
        ((expWeight_props (c := c) hθ_mem).2.2.continuousAt).pow 2
      exact (hc1.div Real.continuous_sin.continuousAt
        (ne_of_gt (sin_pos_of_mem_Ioo hθ_mem))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    ring
  have hpi2 : expWeight c (Real.pi / 2) = 1 := by
    simp only [expWeight]
    have h : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [h, Real.tan_pi_div_four, Real.log_one, mul_zero, Real.exp_zero]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · set K := max 1 (Real.sqrt (1 + 2 * (-c) * max M 0) + 1)
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set t := Real.exp (-Real.log K / (-c))
    have ht_pos : 0 < t := Real.exp_pos _
    have ht_lt1 : t < 1 := by
      rw [Real.exp_lt_one_iff]
      have hlog : 0 < Real.log K := Real.log_pos (by
        have h1 : 1 < Real.sqrt (1 + 2 * (-c) * max M 0) + 1 := by
          have : 0 < Real.sqrt (1 + 2 * (-c) * max M 0) :=
            Real.sqrt_pos.mpr (by nlinarith [le_max_right M 0])
          linarith
        exact lt_of_lt_of_le h1 (le_max_right _ _))
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hlog) (by linarith)
    set a := 2 * Real.arctan t
    have ha0 : 0 < a := mul_pos two_pos (Real.arctan_pos.mpr ht_pos)
    have ha_lt : a < Real.pi / 2 := by
      have : Real.arctan t < Real.arctan 1 := Real.arctan_strictMono ht_lt1
      rw [Real.arctan_one] at this
      linarith
    refine ⟨a, Real.pi / 2, ha0, ha_lt, by linarith [Real.pi_pos], ?_⟩
    rw [hint_eq a (Real.pi / 2) ha0 ha_lt (by linarith [Real.pi_pos]), hpi2]
    have ha_eq : expWeight c a = K := by
      simp only [expWeight]
      have hdiv : a / 2 = Real.arctan t := by ring
      rw [hdiv, Real.tan_arctan, Real.log_exp]
      have hmul : c * (-Real.log K / -c) = Real.log K := by
        have hnc : -c ≠ 0 := neg_ne_zero.mpr hc
        field_simp [hnc]
      rw [hmul, Real.exp_log hK_pos]
    rw [ha_eq]
    have hK_sq : 1 + 2 * (-c) * max M 0 < K ^ 2 := by
      have h1 : Real.sqrt (1 + 2 * (-c) * max M 0) < K := by
        have := le_max_right (1 : ℝ) (Real.sqrt (1 + 2 * (-c) * max M 0) + 1)
        linarith
      have hnonneg : 0 ≤ 1 + 2 * (-c) * max M 0 := by nlinarith [le_max_right M 0]
      nlinarith [Real.sq_sqrt hnonneg, Real.sqrt_nonneg (1 + 2 * (-c) * max M 0)]
    have hquot : (1 ^ 2 - K ^ 2) / (2 * c) = (K ^ 2 - 1) / (2 * (-c)) := by
      have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
      field_simp [h2c]; ring
    rw [hquot, lt_div_iff₀ (by linarith : 0 < 2 * (-c))]
    have : M ≤ max M 0 := le_max_left _ _
    nlinarith
  · set K := max 1 (Real.sqrt (1 + 2 * c * max M 0) + 1)
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set t := Real.exp (Real.log K / c)
    have ht_gt1 : 1 < t := by
      rw [Real.one_lt_exp_iff]
      have hlog : 0 < Real.log K := Real.log_pos (by
        have h1 : 1 < Real.sqrt (1 + 2 * c * max M 0) + 1 := by
          have : 0 < Real.sqrt (1 + 2 * c * max M 0) :=
            Real.sqrt_pos.mpr (by nlinarith [le_max_right M 0])
          linarith
        exact lt_of_lt_of_le h1 (le_max_right _ _))
      exact div_pos hlog hc_pos
    set b := 2 * Real.arctan t
    have hb_gt : Real.pi / 2 < b := by
      have : Real.arctan 1 < Real.arctan t := Real.arctan_strictMono ht_gt1
      rw [Real.arctan_one] at this
      linarith
    have hb_lt : b < Real.pi := by
      linarith [Real.arctan_lt_pi_div_two t]
    refine ⟨Real.pi / 2, b, by positivity, hb_gt, hb_lt, ?_⟩
    rw [hint_eq (Real.pi / 2) b (by positivity) hb_gt hb_lt, hpi2]
    have hb_eq : expWeight c b = K := by
      simp only [expWeight]
      have hdiv : b / 2 = Real.arctan t := by ring
      rw [hdiv, Real.tan_arctan, Real.log_exp]
      have hmul : c * (Real.log K / c) = Real.log K := mul_div_cancel₀ _ hc
      rw [hmul, Real.exp_log hK_pos]
    rw [hb_eq]
    have hK_sq : 1 + 2 * c * max M 0 < K ^ 2 := by
      have h1 : Real.sqrt (1 + 2 * c * max M 0) < K := by
        have := le_max_right (1 : ℝ) (Real.sqrt (1 + 2 * c * max M 0) + 1)
        linarith
      have hnonneg : 0 ≤ 1 + 2 * c * max M 0 := by nlinarith [le_max_right M 0]
      nlinarith [Real.sq_sqrt hnonneg, Real.sqrt_nonneg (1 + 2 * c * max M 0)]
    rw [lt_div_iff₀ (by linarith : 0 < 2 * c)]
    have : M ≤ max M 0 := le_max_left _ _
    nlinarith

private lemma isFiniteMeasure_sphereMeasure : IsFiniteMeasure sphereMeasure := by
  constructor
  rw [sphereMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ p in sphereChart, ENNReal.ofReal (Real.sin p.1) ≤ ∫⁻ _ in sphereChart, (1 : ENNReal) :=
    lintegral_mono fun p => ENNReal.ofReal_le_one.mpr (Real.sin_le_one p.1)
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const, one_mul, sphereChart, Measure.volume_eq_prod, Measure.prod_prod]
  rw [Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma integral_sphereMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) :
    ∫ p, f p ∂sphereMeasure = ∫ p in sphereChart, Real.sin p.1 • f p := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.sin p.1)) := by fun_prop
  rw [sphereMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p hp => ?_
  rw [ENNReal.toReal_ofReal (le_of_lt (sin_pos_of_mem_Ioo hp.1))]

private lemma integrableOn_sin_smul_of_integrable_sphereMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Integrable f sphereMeasure) :
    IntegrableOn (fun p => Real.sin p.1 • f p) sphereChart volume := by
  have hsc_meas : MeasurableSet sphereChart := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have h_eq : sphereMeasure =
      (volume.restrict sphereChart).withDensity (fun p => ((Real.toNNReal (Real.sin p.1) : NNReal) : ENNReal)) := rfl
  rw [h_eq] at hf
  have h := (integrable_withDensity_iff_integrable_smul₀
    (by fun_prop : AEMeasurable (fun p : ℝ × ℝ => Real.toNNReal (Real.sin p.1)) _)).mp hf
  refine h.congr ?_
  filter_upwards [ae_restrict_mem hsc_meas] with p hp
  simp [NNReal.smul_def, Real.coe_toNNReal _ (le_of_lt (sin_pos_of_mem_Ioo hp.1))]

private lemma vol_restrict_sphereChart_eq_prod :
    volume.restrict sphereChart =
      (volume.restrict (Ioo 0 Real.pi)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
  rw [sphereChart, Measure.volume_eq_prod, Measure.prod_restrict]

private lemma pZ_test_eq_zero_of_orth {ħ r s : ℝ} (hħ : 0 < ħ) (hr : 0 < r)
    {ψ : ℝ × ℝ → ℂ} {η : ℝ → ℝ}
    (hsin_conj_int : IntegrableOn (fun p => (η p.2 : ℂ) * (Real.sin p.1 • starRingEnd ℂ (ψ p)))
      sphereChart volume)
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ioo (-Real.pi) Real.pi)
    (h_orth : ∀ f, SmoothOnSphere f →
      ∫ p, starRingEnd ℂ (ψ p) * (pZ ħ r f p + (s : ℂ) * Complex.I * f p) ∂sphereMeasure = 0)
    {g : ℝ → ℝ} (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ Ioo 0 Real.pi) :
    ∫ θ, deriv g θ •
      (∫ φ in Ioo (-Real.pi) Real.pi,
        (η φ : ℂ) * starRingEnd ℂ (ψ (θ, φ)) *
          ((Real.sin θ / expWeight (s * r / ħ) θ : ℝ) : ℂ)) = 0 := by
  set c := s * r / ħ
  have hsc_meas : MeasurableSet sphereChart := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  let u : ℝ → ℝ := fun θ => if θ ∈ Ioo 0 Real.pi then g θ / (Real.sin θ * expWeight c θ) else 0
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := by
    rw [contDiff_iff_contDiffAt]
    intro θ
    by_cases hθ : θ ∈ Ioo 0 Real.pi
    · have hEq : u =ᶠ[𝓝 θ] fun t => g t / (Real.sin t * expWeight c t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht; exact if_pos ht
      refine ContDiffAt.congr_of_eventuallyEq ?_ hEq
      exact hg_cd.contDiffAt.div
        (Real.contDiff_sin.contDiffAt.mul (expWeight_props hθ).2.2)
        (mul_ne_zero (ne_of_gt (sin_pos_of_mem_Ioo hθ)) (ne_of_gt (expWeight_props hθ).1))
    · have hnot : θ ∉ tsupport g := fun hmem => hθ (hg_sub hmem)
      have hEq : u =ᶠ[𝓝 θ] 0 := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with t ht
        simp only [u, Pi.zero_apply]
        split_ifs
        · rw [image_eq_zero_of_notMem_tsupport ht, zero_div]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  have hu_sub : tsupport u ⊆ tsupport g := by
    refine closure_minimal ?_ (isClosed_tsupport g)
    intro θ hθ; by_contra hnot; apply hθ; simp only [u]
    split_ifs
    · rw [image_eq_zero_of_notMem_tsupport hnot, zero_div]
    · rfl
  have hu_supp : HasCompactSupport u := hg_supp.of_isClosed_subset (isClosed_tsupport u) hu_sub
  let χ : ℝ → ℂ := fun θ => (u θ : ℂ)
  let ηc : ℝ → ℂ := fun φ => (η φ : ℂ)
  have hf_sm : SmoothOnSphere (fun p => χ p.1 * ηc p.2) :=
    smoothOnSphere_of_product (Complex.ofRealCLM.contDiff.comp hu_cd)
      (hu_supp.comp_left Complex.ofReal_zero)
      ((tsupport_comp_subset Complex.ofReal_zero u).trans (hu_sub.trans hg_sub))
      (Complex.ofRealCLM.contDiff.comp hη_cd)
      (hη_supp.comp_left Complex.ofReal_zero)
      ((tsupport_comp_subset Complex.ofReal_zero η).trans hη_sub)
  have h_op : ∀ p ∈ sphereChart,
      pZ ħ r (fun q => χ q.1 * ηc q.2) p + (s : ℂ) * Complex.I * (χ p.1 * ηc p.2) =
        (Complex.I * ħ / r) * ((deriv g p.1 / expWeight c p.1 : ℝ) : ℂ) * ηc p.2 := by
    intro p hp
    have hθ := hp.1
    have hsin_pos := sin_pos_of_mem_Ioo hθ
    have hE_props := expWeight_props (c := c) hθ
    have hprod_eq : (fun t => Real.sin t * expWeight c t * u t) =ᶠ[𝓝 p.1] g := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
      simp only [u, if_pos ht]
      exact mul_div_cancel₀ _ (mul_ne_zero (ne_of_gt (sin_pos_of_mem_Ioo ht))
        (ne_of_gt (expWeight_props (c := c) ht).1))
    have hd_sinE : HasDerivAt (fun t => Real.sin t * expWeight c t)
        (Real.cos p.1 * expWeight c p.1 + Real.sin p.1 * (c / Real.sin p.1 * expWeight c p.1)) p.1 :=
      (Real.hasDerivAt_sin p.1).mul hE_props.2.1
    have hd_u : HasDerivAt u (deriv u p.1) p.1 := (hu_cd.differentiable (by simp) p.1).hasDerivAt
    have hd_g : HasDerivAt g (deriv g p.1) p.1 := (hg_cd.differentiable (by simp) p.1).hasDerivAt
    have hdg_eq := hd_g.unique ((hd_sinE.mul hd_u).congr_of_eventuallyEq hprod_eq.symm)
    have halg : Real.sin p.1 * deriv u p.1 + (Real.cos p.1 + c) * u p.1 =
        deriv g p.1 / expWeight c p.1 := by
      have hsne : Real.sin p.1 ≠ 0 := ne_of_gt hsin_pos
      have hEne : expWeight c p.1 ≠ 0 := ne_of_gt hE_props.1
      have hsimp : Real.sin p.1 * (c / Real.sin p.1 * expWeight c p.1) = c * expWeight c p.1 := by
        field_simp [hsne]
      rw [hsimp] at hdg_eq
      field_simp [hEne]; linarith
    have hd_f : deriv (fun t => χ t * ηc p.2) p.1 = ((deriv u p.1 : ℝ) : ℂ) * ηc p.2 :=
      ((hd_u.ofReal_comp).mul_const (ηc p.2)).deriv
    simp only [pZ, hd_f, χ]
    have hħne : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hħ)
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    have hc_eq : (Complex.I * ħ / r) * (c : ℂ) = (s : ℂ) * Complex.I := by
      simp only [c, Complex.ofReal_div, Complex.ofReal_mul]; field_simp [hħne, hrne]
    have hcast := congrArg (fun x : ℝ => (x : ℂ) * ηc p.2) halg
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div] at hcast
    calc (Complex.I * ↑ħ / ↑r) * (↑(Real.sin p.1) * (↑(deriv u p.1) * ηc p.2) +
          ↑(Real.cos p.1) * (↑(u p.1) * ηc p.2)) + ↑s * Complex.I * (↑(u p.1) * ηc p.2)
        = (Complex.I * ↑ħ / ↑r) * (↑(Real.sin p.1) * (↑(deriv u p.1) * ηc p.2) +
          ↑(Real.cos p.1) * (↑(u p.1) * ηc p.2) + ↑c * (↑(u p.1) * ηc p.2)) := by
          linear_combination -hc_eq * (↑(u p.1) * ηc p.2)
      _ = (Complex.I * ↑ħ / ↑r) * (↑(deriv g p.1 / expWeight c p.1) * ηc p.2) := by
          congr 1; simp only [Complex.ofReal_div]; linear_combination hcast
      _ = (Complex.I * ↑ħ / ↑r) * ↑(deriv g p.1 / expWeight c p.1) * ηc p.2 := by ring
  have h0 := h_orth _ hf_sm
  rw [integral_sphereMeasure] at h0
  have h0' : (Complex.I * ↑ħ / ↑r) * ∫ p in sphereChart,
      ((deriv g p.1 : ℝ) : ℂ) * ((η p.2 : ℂ) * starRingEnd ℂ (ψ p) *
        ((Real.sin p.1 / expWeight c p.1 : ℝ) : ℂ)) = 0 := by
    rw [← integral_const_mul, ← h0]
    refine setIntegral_congr_fun hsc_meas fun p hp => ?_
    rw [h_op p hp]; simp only [Complex.real_smul, ηc, Complex.ofReal_div]; ring
  have hfac_ne : Complex.I * (ħ : ℂ) / (r : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hħ)))
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))
  have h2d := (mul_eq_zero.mp h0').resolve_left hfac_ne
  have hdg_cont : Continuous (fun θ => deriv g θ / expWeight c θ) := by
    rw [continuous_iff_continuousAt]
    intro θ
    by_cases hθ : θ ∈ Ioo 0 Real.pi
    · exact ((contDiff_infty_iff_deriv.mp hg_cd).2.continuous.continuousAt).div
        (expWeight_props (c := c) hθ).2.2.continuousAt (ne_of_gt (expWeight_props (c := c) hθ).1)
    · have hnot : θ ∉ tsupport (deriv g) := fun hmem => hθ (hg_sub (tsupport_deriv_subset hmem))
      have hEq : (fun t => deriv g t / expWeight c t) =ᶠ[𝓝 θ] 0 := by
        filter_upwards [(isClosed_tsupport (deriv g)).isOpen_compl.mem_nhds hnot] with t ht
        simp [image_eq_zero_of_notMem_tsupport ht]
      exact continuousAt_const.congr hEq.symm
  have hdg_supp : HasCompactSupport (fun θ => deriv g θ / expWeight c θ) :=
    hg_supp.deriv.mono' fun θ hθ => subset_tsupport _ (fun h0 => hθ (by simp [h0]))
  obtain ⟨Mg, hMg⟩ := hdg_cont.bounded_above_of_compact_support hdg_supp
  have h2d_int : IntegrableOn (fun p : ℝ × ℝ =>
      ((deriv g p.1 : ℝ) : ℂ) * ((η p.2 : ℂ) * starRingEnd ℂ (ψ p) *
        ((Real.sin p.1 / expWeight c p.1 : ℝ) : ℂ))) sphereChart volume := by
    refine (hsin_conj_int.norm.const_mul (max Mg 0)).mono' ?_ ?_
    · have hmeas := (Complex.continuous_ofReal.comp (hdg_cont.comp continuous_fst)).aestronglyMeasurable.mul
        hsin_conj_int.aestronglyMeasurable
      exact hmeas.congr (Eventually.of_forall fun p => by
        simp only [Pi.mul_apply, Function.comp_apply, Complex.real_smul, Complex.ofReal_div]; ring)
    · filter_upwards [ae_restrict_mem hsc_meas] with p _
      have hrew : ((deriv g p.1 : ℝ) : ℂ) * ((η p.2 : ℂ) * starRingEnd ℂ (ψ p) *
          ((Real.sin p.1 / expWeight c p.1 : ℝ) : ℂ)) =
          ((deriv g p.1 / expWeight c p.1 : ℝ) : ℂ) *
            ((η p.2 : ℂ) * (Real.sin p.1 • starRingEnd ℂ (ψ p))) := by
        simp only [Complex.real_smul, Complex.ofReal_div]; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_trans (hMg p.1) (le_max_left _ _)) (norm_nonneg _)
  rw [IntegrableOn, vol_restrict_sphereChart_eq_prod] at h2d_int
  rw [vol_restrict_sphereChart_eq_prod, integral_prod _ h2d_int] at h2d
  have h1d : ∫ θ in Ioo 0 Real.pi, deriv g θ •
      (∫ φ in Ioo (-Real.pi) Real.pi,
        (η φ : ℂ) * starRingEnd ℂ (ψ (θ, φ)) * ((Real.sin θ / expWeight c θ : ℝ) : ℂ)) = 0 := by
    rw [← h2d]
    refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun θ _ => ?_
    simp only [Complex.real_smul, ← integral_const_mul]
  rw [← h1d, ← integral_indicator isOpen_Ioo.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  by_cases hθ : θ ∈ Ioo 0 Real.pi
  · simp [hθ]
  · rw [indicator_of_notMem hθ]
    have hnot : θ ∉ tsupport (deriv g) := fun hmem => hθ (hg_sub (tsupport_deriv_subset hmem))
    dsimp only
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]

private lemma pZ_const_eq_zero {c : ℝ} (hc : c ≠ 0) {ψ : ℝ × ℝ → ℂ} {η : ℝ → ℝ}
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) (hη_supp : HasCompactSupport η)
    (hsin_sq_int : IntegrableOn (fun p => Real.sin p.1 * ‖ψ p‖ ^ 2) sphereChart volume)
    {C : ℂ}
    (hC_ae : ∀ᵐ θ, θ ∈ Ioo 0 Real.pi →
      ∫ φ in Ioo (-Real.pi) Real.pi,
        (η φ : ℂ) * starRingEnd ℂ (ψ (θ, φ)) * ((Real.sin θ / expWeight c θ : ℝ) : ℂ) = C) :
    C = 0 := by
  by_contra hC_ne
  have hC_sq_pos : 0 < ‖C‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hC_ne)
  obtain ⟨M, hM⟩ := hη_cd.continuous.bounded_above_of_compact_support hη_supp
  set Mη := max M 0
  have hMη : ∀ φ, |η φ| ≤ Mη := fun φ => le_trans (hM φ) (le_max_left _ _)
  set A := ∫ φ in Ioo (-Real.pi) Real.pi, (η φ) ^ 2
  set Iψ := ∫ p, ‖ψ p‖ ^ 2 ∂sphereMeasure
  obtain ⟨a, b, ha0, hab, hbπ, hbig⟩ := expWeight_sq_div_sin_unbounded hc ((A * Iψ) / ‖C‖ ^ 2)
  have hsub_ab : Ioc a b ⊆ Ioo 0 Real.pi := fun θ hθ =>
    ⟨lt_trans ha0 hθ.1, lt_of_le_of_lt hθ.2 hbπ⟩
  have h_prod_sq : Integrable (fun p : ℝ × ℝ => Real.sin p.1 * ‖ψ p‖ ^ 2)
      ((volume.restrict (Ioo 0 Real.pi)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rwa [← vol_restrict_sphereChart_eq_prod]
  have h_ae_pt : ∀ᵐ θ ∂volume.restrict (Ioc a b),
      ‖C‖ ^ 2 * (expWeight c θ ^ 2 / Real.sin θ) ≤
        A * ∫ φ in Ioo (-Real.pi) Real.pi, Real.sin θ * ‖ψ (θ, φ)‖ ^ 2 := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub_ab
      ((ae_restrict_iff' isOpen_Ioo.measurableSet).mpr hC_ae)
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub_ab h_prod_sq.prod_right_ae
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioc] with θ hFθ hsq_θ hθ_ab
    have hθ := hsub_ab hθ_ab
    have hsin_pos := sin_pos_of_mem_Ioo hθ
    have hE_pos := (expWeight_props (c := c) hθ).1
    have hψ_sq_θ : Integrable (fun φ => ‖ψ (θ, φ)‖ ^ 2)
        (volume.restrict (Ioo (-Real.pi) Real.pi)) :=
      (hsq_θ.const_mul (Real.sin θ)⁻¹).congr (Eventually.of_forall fun φ => by
        simp [inv_mul_cancel_left₀ (ne_of_gt hsin_pos)])
    have hη_sq_int : Integrable (fun φ => |η φ| ^ 2)
        (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
      refine ((continuousOn_const (c := Mη ^ 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self).mono'
        ((continuous_abs.comp hη_cd.continuous).pow 2).aestronglyMeasurable ?_
      filter_upwards with φ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMη φ) 2
    have hηψ_int : Integrable (fun φ => |η φ| * ‖ψ (θ, φ)‖)
        (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
      refine (hη_sq_int.add hψ_sq_θ).mono' ?_ ?_
      · exact (continuous_abs.comp hη_cd.continuous).aestronglyMeasurable.mul
          ((Real.continuous_sqrt.comp_aestronglyMeasurable hψ_sq_θ.aestronglyMeasurable).congr
            (Eventually.of_forall fun φ => Real.sqrt_sq (norm_nonneg _)))
      · filter_upwards with φ
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
        nlinarith [sq_nonneg (|η φ| - ‖ψ (θ, φ)‖), sq_nonneg |η φ|, sq_nonneg ‖ψ (θ, φ)‖]
    have hCS := integral_mul_sq_le_mul_integral_sq hη_sq_int hψ_sq_θ hηψ_int
    have hA_eq : ∫ φ in Ioo (-Real.pi) Real.pi, |η φ| ^ 2 = A :=
      setIntegral_congr_fun isOpen_Ioo.measurableSet fun φ _ => sq_abs (η φ)
    rw [hA_eq] at hCS
    have hF_norm : ‖C‖ ≤ (Real.sin θ / expWeight c θ) *
        ∫ φ in Ioo (-Real.pi) Real.pi, |η φ| * ‖ψ (θ, φ)‖ := by
      rw [← hFθ]
      refine le_trans (norm_integral_le_integral_norm _) ?_
      rw [← integral_const_mul]
      refine le_of_eq (setIntegral_congr_fun isOpen_Ioo.measurableSet fun φ _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_conj, Real.norm_of_nonneg (div_nonneg (le_of_lt hsin_pos) (le_of_lt hE_pos))]
      ring
    have hC_sq_le : ‖C‖ ^ 2 ≤ (Real.sin θ / expWeight c θ) ^ 2 *
        (A * ∫ φ in Ioo (-Real.pi) Real.pi, ‖ψ (θ, φ)‖ ^ 2) :=
      le_trans (by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg C) hF_norm 2)
        (mul_le_mul_of_nonneg_left hCS (sq_nonneg _))
    have hmul := mul_le_mul_of_nonneg_right hC_sq_le
      (div_nonneg (sq_nonneg (expWeight c θ)) (le_of_lt hsin_pos))
    have hlhs : (Real.sin θ / expWeight c θ) ^ 2 *
        (A * ∫ φ in Ioo (-Real.pi) Real.pi, ‖ψ (θ, φ)‖ ^ 2) *
        (expWeight c θ ^ 2 / Real.sin θ) =
        A * ∫ φ in Ioo (-Real.pi) Real.pi, Real.sin θ * ‖ψ (θ, φ)‖ ^ 2 := by
      rw [integral_const_mul]
      have hsne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
      have hEne : expWeight c θ ≠ 0 := ne_of_gt hE_pos
      field_simp [hsne, hEne]
    linarith
  have hInt_lhs : IntegrableOn (fun θ => ‖C‖ ^ 2 * (expWeight c θ ^ 2 / Real.sin θ))
      (Ioc a b) volume := by
    have hcont : ContinuousOn (fun θ => ‖C‖ ^ 2 * (expWeight c θ ^ 2 / Real.sin θ)) (Icc a b) := by
      intro θ hθ
      have hθ_mem : θ ∈ Ioo 0 Real.pi := ⟨lt_of_lt_of_le ha0 hθ.1, lt_of_le_of_lt hθ.2 hbπ⟩
      exact (continuousAt_const.mul
        (((expWeight_props (c := c) hθ_mem).2.2.continuousAt.pow 2).div
          Real.continuous_sin.continuousAt (ne_of_gt (sin_pos_of_mem_Ioo hθ_mem)))).continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hInt_rhs : IntegrableOn (fun θ => A * ∫ φ in Ioo (-Real.pi) Real.pi,
      Real.sin θ * ‖ψ (θ, φ)‖ ^ 2) (Ioo 0 Real.pi) volume :=
    h_prod_sq.integral_prod_left.const_mul A
  have hstep1 := integral_mono_ae hInt_lhs (hInt_rhs.mono_set hsub_ab) h_ae_pt
  have hstep2 : ∫ θ in Ioc a b, A * ∫ φ in Ioo (-Real.pi) Real.pi,
      Real.sin θ * ‖ψ (θ, φ)‖ ^ 2 ≤
      ∫ θ in Ioo 0 Real.pi, A * ∫ φ in Ioo (-Real.pi) Real.pi,
      Real.sin θ * ‖ψ (θ, φ)‖ ^ 2 := by
    apply setIntegral_mono_set hInt_rhs
    · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with θ hθ
      exact mul_nonneg (integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ => mul_nonneg (le_of_lt (sin_pos_of_mem_Ioo hθ)) (sq_nonneg _))
    · exact Eventually.of_forall hsub_ab
  have hIψ_eq : ∫ θ in Ioo 0 Real.pi, A * ∫ φ in Ioo (-Real.pi) Real.pi,
      Real.sin θ * ‖ψ (θ, φ)‖ ^ 2 = A * Iψ := by
    rw [integral_const_mul, ← integral_prod _ h_prod_sq, ← vol_restrict_sphereChart_eq_prod]
    congr 1; simp only [Iψ, integral_sphereMeasure, smul_eq_mul]
  have hle_ab : ‖C‖ ^ 2 * ∫ θ in a..b, expWeight c θ ^ 2 / Real.sin θ ≤ A * Iψ := by
    rw [intervalIntegral.integral_of_le (le_of_lt hab), ← integral_const_mul]
    linarith
  have hbig' := (div_lt_iff₀ hC_sq_pos).mp hbig
  linarith

private lemma ae_zero_of_ae_integral_smooth_eq_zero {ψ : ℝ × ℝ → ℂ}
    (hsin_ψ_int : IntegrableOn (fun p => Real.sin p.1 • ψ p) sphereChart volume)
    (hη_zero : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo (-Real.pi) Real.pi →
      ∀ᵐ θ ∂volume.restrict (Ioo 0 Real.pi),
        ∫ φ in Ioo (-Real.pi) Real.pi, (η φ : ℂ) * starRingEnd ℂ (ψ (θ, φ)) = 0) :
    ψ =ᵐ[sphereMeasure] 0 := by
  have hsc_meas : MeasurableSet sphereChart := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have h_prod_ψ : Integrable (fun p : ℝ × ℝ => Real.sin p.1 • ψ p)
      ((volume.restrict (Ioo 0 Real.pi)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rwa [← vol_restrict_sphereChart_eq_prod]
  have h_ae_int_φ : ∀ᵐ θ ∂volume.restrict (Ioo 0 Real.pi),
      Integrable (fun φ => starRingEnd ℂ (ψ (θ, φ))) (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    filter_upwards [h_prod_ψ.prod_right_ae, ae_restrict_mem isOpen_Ioo.measurableSet] with θ hθ_int hθ
    have h1 := hθ_int.smul ((Real.sin θ)⁻¹ : ℝ)
    have h2 : Integrable (fun φ => ψ (θ, φ)) (volume.restrict (Ioo (-Real.pi) Real.pi)) :=
      h1.congr (Eventually.of_forall fun φ => by
        show (Real.sin θ)⁻¹ • (Real.sin θ • ψ (θ, φ)) = ψ (θ, φ)
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (sin_pos_of_mem_Ioo hθ)), one_smul])
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp h2
  have h_ae_Icc : ∀ (p q : ℚ), (-Real.pi < (p : ℝ)) → ((q : ℝ) < Real.pi) →
      ∀ᵐ θ ∂volume.restrict (Ioo 0 Real.pi),
        ∫ φ in Icc (p : ℝ) (q : ℝ), starRingEnd ℂ (ψ (θ, φ)) = 0 := by
    intro p q hp hq
    obtain ⟨ηs, hηs_prop, hηs_bnd, hηs_lim⟩ := exists_smooth_indicator_approx hp hq
    have h_all : ∀ᵐ θ ∂volume.restrict (Ioo 0 Real.pi),
        ∀ n : ℕ, ∫ φ in Ioo (-Real.pi) Real.pi, (ηs n φ : ℂ) * starRingEnd ℂ (ψ (θ, φ)) = 0 :=
      ae_all_iff.mpr fun n => hη_zero (ηs n) (hηs_prop n).1 (hηs_prop n).2.1 (hηs_prop n).2.2
    filter_upwards [h_all, h_ae_int_φ] with θ hθ_all hθ_int
    have htend : Tendsto (fun n => ∫ φ in Ioo (-Real.pi) Real.pi,
        (ηs n φ : ℂ) * starRingEnd ℂ (ψ (θ, φ))) atTop
        (𝓝 (∫ φ in Ioo (-Real.pi) Real.pi,
          (((Icc (p : ℝ) (q : ℝ)).indicator (fun _ => (1 : ℝ)) φ : ℝ) : ℂ) *
            starRingEnd ℂ (ψ (θ, φ)))) := by
      refine tendsto_integral_of_dominated_convergence (fun φ => ‖starRingEnd ℂ (ψ (θ, φ))‖)
        ?_ hθ_int.norm ?_ ?_
      · intro n
        exact (Complex.continuous_ofReal.comp (hηs_prop n).1.continuous).aestronglyMeasurable.mul
          hθ_int.aestronglyMeasurable
      · intro n
        filter_upwards with φ
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hηs_bnd n φ).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hηs_bnd n φ).2
      · filter_upwards with φ
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hηs_lim φ)).mul tendsto_const_nhds
    have hlim0 : ∫ φ in Ioo (-Real.pi) Real.pi,
        (((Icc (p : ℝ) (q : ℝ)).indicator (fun _ => (1 : ℝ)) φ : ℝ) : ℂ) *
          starRingEnd ℂ (ψ (θ, φ)) = 0 :=
      tendsto_nhds_unique htend (by simp [hθ_all])
    rw [← hlim0]
    have hsub_pq : Icc (p : ℝ) (q : ℝ) ⊆ Ioo (-Real.pi) Real.pi := fun φ hφ =>
      ⟨lt_of_lt_of_le hp hφ.1, lt_of_le_of_lt hφ.2 hq⟩
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator isOpen_Ioo.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    by_cases hφ : φ ∈ Icc (p : ℝ) (q : ℝ)
    · simp [hφ, hsub_pq hφ]
    · by_cases hφ' : φ ∈ Ioo (-Real.pi) Real.pi <;> simp [hφ, hφ']
  have h_ae_all_rat : ∀ᵐ θ ∂volume.restrict (Ioo 0 Real.pi),
      ∀ p q : ℚ, -Real.pi < (p : ℝ) → (q : ℝ) < Real.pi →
        ∫ φ in Icc (p : ℝ) (q : ℝ), starRingEnd ℂ (ψ (θ, φ)) = 0 := by
    rw [ae_all_iff]; intro p; rw [ae_all_iff]; intro q
    by_cases h : -Real.pi < (p : ℝ) ∧ (q : ℝ) < Real.pi
    · filter_upwards [h_ae_Icc p q h.1 h.2] with θ hθ _ _; exact hθ
    · exact Eventually.of_forall fun _ hp hq => absurd ⟨hp, hq⟩ h
  have h_ae_ae_zero : ∀ᵐ θ ∂volume.restrict (Ioo 0 Real.pi),
      ∀ᵐ φ ∂volume.restrict (Ioo (-Real.pi) Real.pi), ψ (θ, φ) = 0 := by
    filter_upwards [h_ae_all_rat, h_ae_int_φ] with θ hrat hθ_int
    let g : ℝ → ℂ := (Ioo (-Real.pi) Real.pi).indicator (fun φ => starRingEnd ℂ (ψ (θ, φ)))
    have hg_int : Integrable g volume := (integrable_indicator_iff isOpen_Ioo.measurableSet).mpr hθ_int
    let G : ℝ → ℂ := fun x => ∫ φ in (0 : ℝ)..x, g φ
    have hG_cont : Continuous G :=
      intervalIntegral.continuous_primitive (fun a b => hg_int.intervalIntegrable) 0
    have hG_rat : ∀ q : ℚ, (q : ℝ) ∈ Ioo (-Real.pi) Real.pi → G (q : ℝ) = 0 := by
      intro q hq
      have hIoc_eq_Icc : ∀ a b : ℝ, -Real.pi < a → b < Real.pi →
          ∫ φ in Ioc a b, g φ = ∫ φ in Icc a b, starRingEnd ℂ (ψ (θ, φ)) := by
        intro a b ha hb
        rw [integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
        refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun φ hφ => ?_
        exact indicator_of_mem (s := Ioo (-Real.pi) Real.pi) ⟨lt_trans ha hφ.1, lt_trans hφ.2 hb⟩ _
      by_cases h0q : (0 : ℝ) ≤ (q : ℝ)
      · simp only [G, intervalIntegral.integral_of_le h0q]
        rw [hIoc_eq_Icc 0 (q : ℝ) (neg_lt_zero.mpr Real.pi_pos) hq.2]
        simpa using hrat 0 q (by simpa using neg_lt_zero.mpr Real.pi_pos) hq.2
      · push Not at h0q
        simp only [G, intervalIntegral.integral_of_ge (le_of_lt h0q)]
        rw [hIoc_eq_Icc (q : ℝ) 0 hq.1 Real.pi_pos]
        have h0 := hrat q 0 hq.1 (by simpa using Real.pi_pos)
        simp only [Rat.cast_zero] at h0; rw [h0, neg_zero]
    have hG_zero : ∀ x ∈ Ioo (-Real.pi) Real.pi, G x = 0 := by
      intro x hx
      have hmem_cl : x ∈ closure ((fun q : ℚ => (q : ℝ)) ''
          {q : ℚ | (q : ℝ) ∈ Ioo (-Real.pi) Real.pi}) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ := min ε (min (x - (-Real.pi)) (Real.pi - x))
        have hδ : 0 < δ := lt_min hε (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
        obtain ⟨q, hq⟩ := exists_rat_btwn (by linarith : x - δ < x + δ)
        refine ⟨(q : ℝ), ⟨q, ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · have : δ ≤ x - (-Real.pi) := le_trans (min_le_right _ _) (min_le_left _ _); linarith [hq.1]
        · have : δ ≤ Real.pi - x := le_trans (min_le_right _ _) (min_le_right _ _); linarith [hq.2]
        · rw [Real.dist_eq, abs_lt]
          have : δ ≤ ε := min_le_left _ _
          constructor <;> linarith [hq.1, hq.2]
      have hsub : ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | (q : ℝ) ∈ Ioo (-Real.pi) Real.pi}) ⊆
          {y | G y = 0} := by rintro _ ⟨q, hq, rfl⟩; exact hG_rat q hq
      exact (isClosed_eq hG_cont continuous_const).closure_subset_iff.mpr hsub hmem_cl
    have hG_deriv_ae' : ∀ᵐ x ∂volume.restrict (Ioo (-Real.pi) Real.pi),
        ∀ c : ℝ, HasDerivAt (fun x => ∫ φ in c..x, g φ) (g x) x :=
      ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hg_int.locallyIntegrable)
    filter_upwards [hG_deriv_ae', ae_restrict_mem isOpen_Ioo.measurableSet] with φ hderiv hφ
    have hderiv0 : HasDerivAt G 0 φ :=
      (hasDerivAt_const φ (0 : ℂ)).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds hφ] with y hy; exact hG_zero y hy)
    have hg0 : g φ = 0 := (hderiv 0).unique hderiv0
    dsimp only [g] at hg0
    rw [indicator_of_mem hφ] at hg0
    exact (map_eq_zero (starRingEnd ℂ)).mp hg0
  have hψ_ae_sc : ψ =ᵐ[volume.restrict sphereChart] 0 := by
    have hmeas_sinψ := hsin_ψ_int.aestronglyMeasurable
    set f₀ := hmeas_sinψ.mk (fun p => Real.sin p.1 • ψ p)
    have hf₀_eq : (fun p => Real.sin p.1 • ψ p) =ᵐ[volume.restrict sphereChart] f₀ :=
      hmeas_sinψ.ae_eq_mk
    have hf₀_zero : ∀ᵐ p ∂volume.restrict sphereChart, f₀ p = 0 := by
      rw [vol_restrict_sphereChart_eq_prod]
      have hset : MeasurableSet {p : ℝ × ℝ | f₀ p = 0} :=
        hmeas_sinψ.stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
      rw [Measure.ae_prod_iff_ae_ae hset]
      have hf₀_eq' : (fun p => Real.sin p.1 • ψ p) =ᵐ[(volume.restrict (Ioo 0 Real.pi)).prod
          (volume.restrict (Ioo (-Real.pi) Real.pi))] f₀ := by
        rwa [← vol_restrict_sphereChart_eq_prod]
      have h_eq_ae := Measure.ae_ae_of_ae_prod hf₀_eq'
      filter_upwards [h_ae_ae_zero, h_eq_ae] with θ hθ_zero hθ_eq
      filter_upwards [hθ_zero, hθ_eq] with φ hφ_zero hφ_eq
      rw [← hφ_eq, hφ_zero, smul_zero]
    filter_upwards [hf₀_eq, hf₀_zero, ae_restrict_mem hsc_meas] with p hp_eq hp0 hp
    rw [hp0] at hp_eq
    exact (smul_eq_zero.mp hp_eq).resolve_left (ne_of_gt (sin_pos_of_mem_Ioo hp.1))
  exact withDensity_absolutelyContinuous _ _ hψ_ae_sc

private lemma pZ_deficiency_zero {ħ r s : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hs : s ≠ 0)
    {ψ : ℝ × ℝ → ℂ} (hψ : MemLp ψ 2 sphereMeasure)
    (h_orth : ∀ f, SmoothOnSphere f →
      ∫ p, starRingEnd ℂ (ψ p) * (pZ ħ r f p + (s : ℂ) * Complex.I * f p) ∂sphereMeasure = 0) :
    ψ =ᵐ[sphereMeasure] 0 := by
  have : IsFiniteMeasure sphereMeasure := isFiniteMeasure_sphereMeasure
  set c := s * r / ħ
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hs (ne_of_gt hr)) (ne_of_gt hħ)
  have hsc_meas : MeasurableSet sphereChart := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsin_sq_int : IntegrableOn (fun p => Real.sin p.1 * ‖ψ p‖ ^ 2) sphereChart volume := by
    simpa [smul_eq_mul] using integrableOn_sin_smul_of_integrable_sphereMeasure hψ.norm.integrable_sq
  have hsin_ψ_int : IntegrableOn (fun p => Real.sin p.1 • ψ p) sphereChart volume :=
    integrableOn_sin_smul_of_integrable_sphereMeasure (hψ.integrable one_le_two)
  refine ae_zero_of_ae_integral_smooth_eq_zero hsin_ψ_int fun η hη_cd hη_supp hη_sub => ?_
  obtain ⟨M, hM⟩ := hη_cd.continuous.bounded_above_of_compact_support hη_supp
  set Mη := max M 0
  have hsin_conj_int : IntegrableOn (fun p => (η p.2 : ℂ) * (Real.sin p.1 • starRingEnd ℂ (ψ p)))
      sphereChart volume := by
    have hconj : IntegrableOn (fun p => Real.sin p.1 • starRingEnd ℂ (ψ p)) sphereChart volume :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp hsin_ψ_int).congr
        (Eventually.of_forall fun p => by
          change (starRingEnd ℂ) (Real.sin p.1 • ψ p) = Real.sin p.1 • (starRingEnd ℂ) (ψ p)
          simp only [Complex.real_smul, map_mul, Complex.conj_ofReal])
    refine (hconj.norm.const_mul Mη).mono'
      ((Complex.continuous_ofReal.comp (hη_cd.continuous.comp continuous_snd)).aestronglyMeasurable.mul
        hconj.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_trans (hM p.2) (le_max_left _ _)) (norm_nonneg _)
  let F : ℝ → ℂ := fun θ =>
    ∫ φ in Ioo (-Real.pi) Real.pi,
      (η φ : ℂ) * starRingEnd ℂ (ψ (θ, φ)) * ((Real.sin θ / expWeight c θ : ℝ) : ℂ)
  have hF_base_int : IntegrableOn (fun θ => ∫ φ in Ioo (-Real.pi) Real.pi,
      (η φ : ℂ) * (Real.sin θ • starRingEnd ℂ (ψ (θ, φ)))) (Ioo 0 Real.pi) volume := by
    rw [IntegrableOn, vol_restrict_sphereChart_eq_prod] at hsin_conj_int
    exact hsin_conj_int.integral_prod_left
  have hF_eq : ∀ θ ∈ Ioo 0 Real.pi, F θ = (expWeight c θ)⁻¹ •
      ∫ φ in Ioo (-Real.pi) Real.pi, (η φ : ℂ) * (Real.sin θ • starRingEnd ℂ (ψ (θ, φ))) := by
    intro θ _
    simp only [F, ← integral_smul]
    refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun φ _ => ?_
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_inv]; ring
  have hF_loc : LocallyIntegrableOn F (Ioo 0 Real.pi) volume := by
    intro θ hθ
    let K := Icc (θ / 2) ((θ + Real.pi) / 2)
    have hK_sub : K ⊆ Ioo 0 Real.pi := fun t ht => ⟨by linarith [ht.1, hθ.1], by linarith [ht.2, hθ.2]⟩
    have hK_nhds : K ∈ 𝓝[Ioo 0 Real.pi] θ :=
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith [hθ.1]) (by linarith [hθ.2]))
    refine ⟨K, hK_nhds, ?_⟩
    have hinv_cont : ContinuousOn (fun t => (expWeight c t)⁻¹) K := fun t ht =>
      ((expWeight_props (c := c) (hK_sub ht)).2.2.continuousAt.inv₀
        (ne_of_gt (expWeight_props (c := c) (hK_sub ht)).1)).continuousWithinAt
    obtain ⟨ME, hME⟩ := isCompact_Icc.exists_bound_of_continuousOn hinv_cont
    refine ((hF_base_int.mono_set hK_sub).norm.const_mul ME).mono' ?_ ?_
    · exact ((hinv_cont.aestronglyMeasurable measurableSet_Icc).smul
        (hF_base_int.mono_set hK_sub).aestronglyMeasurable).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (hF_eq t (hK_sub ht)).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [hF_eq t (hK_sub ht), norm_smul]
      exact mul_le_mul_of_nonneg_right (hME t ht) (norm_nonneg _)
  obtain ⟨C, hC_ae⟩ := ae_const_of_integral_deriv_smul_eq_zero hF_loc
    (fun g hg_cd hg_supp hg_sub =>
      pZ_test_eq_zero_of_orth hħ hr hsin_conj_int hη_cd hη_supp hη_sub h_orth hg_cd hg_supp hg_sub)
  have hC_zero := pZ_const_eq_zero hc hη_cd hη_supp hsin_sq_int hC_ae
  filter_upwards [(ae_restrict_iff' isOpen_Ioo.measurableSet).mpr hC_ae,
    ae_restrict_mem isOpen_Ioo.measurableSet] with θ hFθ hθ
  rw [hC_zero] at hFθ
  have hfac : ((Real.sin θ / expWeight c θ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (ne_of_gt (sin_pos_of_mem_Ioo hθ))
      (ne_of_gt (expWeight_props (c := c) hθ).1))
  have hF_mul : (∫ φ in Ioo (-Real.pi) Real.pi, (η φ : ℂ) * starRingEnd ℂ (ψ (θ, φ))) *
      ((Real.sin θ / expWeight c θ : ℝ) : ℂ) = 0 := by
    rw [← integral_mul_const]; exact hFθ
  exact (mul_eq_zero.mp hF_mul).resolve_right hfac

/-! ### Section 3: Cyclic coordinate rotations and transverse deficiency (`pX`, `pY`) -/

private def dot3 (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

private lemma hasDerivAt_sphereParam_theta (θ φ : ℝ) :
    HasDerivAt (fun t => sphereParam t φ)
      (Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ) θ :=
  (((Real.hasDerivAt_sin θ).mul_const (Real.cos φ)).prodMk
    (((Real.hasDerivAt_sin θ).mul_const (Real.sin φ)).prodMk (Real.hasDerivAt_cos θ)))

private lemma hasDerivAt_sphereParam_phi (θ φ : ℝ) :
    HasDerivAt (fun s => sphereParam θ s)
      (-Real.sin θ * Real.sin φ, Real.sin θ * Real.cos φ, 0) φ := by
  have h1 : HasDerivAt (fun s => Real.sin θ * Real.cos s) (-Real.sin θ * Real.sin φ) φ := by
    have h := (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
    have hval : Real.sin θ * -Real.sin φ = -Real.sin θ * Real.sin φ := by ring
    exact hval ▸ h
  have h2 : HasDerivAt (fun s => Real.sin θ * Real.sin s) (Real.sin θ * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
  exact h1.prodMk (h2.prodMk (hasDerivAt_const φ (Real.cos θ)))

private lemma hasFDerivAt_sphereParam (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => sphereParam q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (Real.cos p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2, -Real.sin p.1) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (-Real.sin p.1 * Real.sin p.2, Real.sin p.1 * Real.cos p.2, 0)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => Real.sin q.1 * Real.cos q.2)
      ((Real.cos p.1 * Real.cos p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-Real.sin p.1 * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have ha := (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hb := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have heq : (Real.sin p.1 • (-Real.sin p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        Real.cos p.2 • (Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) =
        ((Real.cos p.1 * Real.cos p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-Real.sin p.1 * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      ext
      · simp [mul_comm]
      · simp
    exact heq ▸ ha.fun_mul hb
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => Real.sin q.1 * Real.sin q.2)
      ((Real.cos p.1 * Real.sin p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (Real.sin p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have ha := (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hb := (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have heq : (Real.sin p.1 • (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        Real.sin p.2 • (Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) =
        ((Real.cos p.1 * Real.sin p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (Real.sin p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      ext
      · simp [mul_comm]
      · simp
    exact heq ▸ ha.fun_mul hb
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => Real.cos q.1)
      ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have heq : ((((Real.cos p.1 * Real.cos p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-Real.sin p.1 * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((((Real.cos p.1 * Real.sin p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.sin p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))))) =
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (Real.cos p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2, -Real.sin p.1) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (-Real.sin p.1 * Real.sin p.2, Real.sin p.1 * Real.cos p.2, 0)) := by
    ext <;> simp [smul_eq_mul]
  exact heq ▸ h1.prodMk (h2.prodMk h3)

private lemma pX_pY_pZ_fderiv {ħ r : ℝ} {f : ℝ × ℝ → ℂ} {F : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hf : ∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2))
    {p : ℝ × ℝ} (hp : p ∈ sphereChart) :
    let v := sphereParam p.1 p.2
    pX ħ r f p = -((Complex.I * ħ / r) * (fderiv ℝ F v ((1, 0, 0) - v.1 • v) - (v.1 : ℂ) * F v)) ∧
    pY ħ r f p = -((Complex.I * ħ / r) * (fderiv ℝ F v ((0, 1, 0) - v.2.1 • v) - (v.2.1 : ℂ) * F v)) ∧
    pZ ħ r f p = -((Complex.I * ħ / r) * (fderiv ℝ F v ((0, 0, 1) - v.2.2 • v) - (v.2.2 : ℂ) * F v)) := by
  intro v
  have hF_diff : HasFDerivAt F (fderiv ℝ F v) v :=
    (hF.differentiable (by simp) v).hasFDerivAt
  have hd_θ : deriv (fun t => f (t, p.2)) p.1 =
      fderiv ℝ F v (Real.cos p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2, -Real.sin p.1) := by
    have hEq : (fun t => f (t, p.2)) =ᶠ[𝓝 p.1] (fun t => F (sphereParam t p.2)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hp.1] with t ht
      exact hf (t, p.2) ⟨ht, hp.2⟩
    exact ((hF_diff.comp_hasDerivAt p.1 (hasDerivAt_sphereParam_theta p.1 p.2)).congr_of_eventuallyEq hEq).deriv
  have hd_φ : deriv (fun s => f (p.1, s)) p.2 =
      fderiv ℝ F v (-Real.sin p.1 * Real.sin p.2, Real.sin p.1 * Real.cos p.2, 0) := by
    have hEq : (fun s => f (p.1, s)) =ᶠ[𝓝 p.2] (fun s => F (sphereParam p.1 s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hp.2] with s hs
      exact hf (p.1, s) ⟨hp.1, hs⟩
    exact ((hF_diff.comp_hasDerivAt p.2 (hasDerivAt_sphereParam_phi p.1 p.2)).congr_of_eventuallyEq hEq).deriv
  have hsne : Real.sin p.1 ≠ 0 := ne_of_gt (sin_pos_of_mem_Ioo hp.1)
  have hfp : f p = F v := hf p hp
  have hvx : (Real.cos p.1 * Real.cos p.2) •
        (Real.cos p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2, -Real.sin p.1) -
      (Real.sin p.2 / Real.sin p.1) •
        (-Real.sin p.1 * Real.sin p.2, Real.sin p.1 * Real.cos p.2, (0 : ℝ)) =
      (1, 0, 0) - v.1 • v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [v, sphereParam, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · field_simp [hsne]
      nlinarith [Real.sin_sq_add_cos_sq p.1, Real.sin_sq_add_cos_sq p.2]
    · field_simp [hsne]
      linear_combination Real.cos p.2 * Real.sin p.2 * Real.sin_sq_add_cos_sq p.1
    · ring
  have hvy : (Real.cos p.1 * Real.sin p.2) •
        (Real.cos p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2, -Real.sin p.1) +
      (Real.cos p.2 / Real.sin p.1) •
        (-Real.sin p.1 * Real.sin p.2, Real.sin p.1 * Real.cos p.2, (0 : ℝ)) =
      (0, 1, 0) - v.2.1 • v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [v, sphereParam, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · field_simp [hsne]
      linear_combination Real.sin p.2 * Real.cos p.2 * Real.sin_sq_add_cos_sq p.1
    · field_simp [hsne]
      nlinarith [Real.sin_sq_add_cos_sq p.1, Real.sin_sq_add_cos_sq p.2]
    · ring
  have hvz : (-Real.sin p.1) •
        (Real.cos p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2, -Real.sin p.1) =
      (0, 0, 1) - v.2.2 • v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [v, sphereParam, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · ring
    · ring
    · nlinarith [Real.sin_sq_add_cos_sq p.1]
  refine ⟨?_, ?_, ?_⟩
  · simp only [pX, hd_θ, hd_φ, hfp]
    have hlin : ((Real.cos p.1 * Real.cos p.2 : ℝ) : ℂ) *
          fderiv ℝ F v (Real.cos p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2, -Real.sin p.1) -
        ((Real.sin p.2 / Real.sin p.1 : ℝ) : ℂ) *
          fderiv ℝ F v (-Real.sin p.1 * Real.sin p.2, Real.sin p.1 * Real.cos p.2, 0) =
        fderiv ℝ F v ((1, 0, 0) - v.1 • v) := by
      rw [← hvx, map_sub, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    rw [hlin]; rfl
  · simp only [pY, hd_θ, hd_φ, hfp]
    have hlin : ((Real.cos p.1 * Real.sin p.2 : ℝ) : ℂ) *
          fderiv ℝ F v (Real.cos p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2, -Real.sin p.1) +
        ((Real.cos p.2 / Real.sin p.1 : ℝ) : ℂ) *
          fderiv ℝ F v (-Real.sin p.1 * Real.sin p.2, Real.sin p.1 * Real.cos p.2, 0) =
        fderiv ℝ F v ((0, 1, 0) - v.2.1 • v) := by
      rw [← hvy, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    rw [hlin]; rfl
  · simp only [pZ, hd_θ, hfp]
    have hlin : ((Real.sin p.1 : ℝ) : ℂ) *
          fderiv ℝ F v (Real.cos p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2, -Real.sin p.1) =
        -fderiv ℝ F v ((0, 0, 1) - v.2.2 • v) := by
      rw [← hvz, map_smul, Complex.real_smul]; simp
    rw [hlin]
    simp only [v, sphereParam]; ring

private def rotX : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  { toFun := fun v => (v.2.1, v.2.2, v.1)
    invFun := fun v => (v.2.2, v.1, v.2.1)
    left_inv := fun ⟨_, _, _⟩ => rfl
    right_inv := fun ⟨_, _, _⟩ => rfl
    map_add' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ => rfl
    map_smul' := fun _ ⟨_, _, _⟩ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private def rotY : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) := rotX.symm

private lemma rotX_apply (v : ℝ × ℝ × ℝ) : rotX v = (v.2.1, v.2.2, v.1) := rfl

private lemma rotY_apply (v : ℝ × ℝ × ℝ) : rotY v = (v.2.2, v.1, v.2.1) := rfl

private noncomputable def sphereInv (v : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (Real.arccos v.2.2, 2 * Real.arctan (v.2.1 / (v.1 + Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2))))

private noncomputable def chartMap (R : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ)) (p : ℝ × ℝ) : ℝ × ℝ :=
  sphereInv (R (sphereParam p.1 p.2))

private def goodSet (R : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p ∈ sphereChart |
    let v := R (sphereParam p.1 p.2)
    0 < v.1 + Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2) ∧ v.2.2 ∈ Ioo (-1 : ℝ) 1}

private lemma isOpen_goodSet (R : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ)) : IsOpen (goodSet R) := by
  have hcont : Continuous (fun p : ℝ × ℝ => R (sphereParam p.1 p.2)) :=
    R.continuous.comp ((Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
      |>.prodMk (((Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd))
        |>.prodMk (Real.continuous_cos.comp continuous_fst)))
  refine (isOpen_Ioo.prod isOpen_Ioo).inter (IsOpen.inter ?_ ?_)
  · exact isOpen_lt continuous_const ((continuous_fst.comp hcont).add
      (Real.continuous_sqrt.comp (((continuous_fst.comp hcont).pow 2).add
        ((continuous_fst.comp (continuous_snd.comp hcont)).pow 2))))
  · exact isOpen_Ioo.preimage (continuous_snd.comp (continuous_snd.comp hcont))

private lemma det_clm_prod_real (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let e : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    (Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm)
  rw [← LinearMap.det_toMatrix e, Matrix.det_fin_two]
  have he0 : e 0 = (1, 0) := by
    simp [e, Module.Basis.ofEquivFun, LinearEquiv.finTwoArrow]
  have he1 : e 1 = (0, 1) := by
    simp [e, Module.Basis.ofEquivFun, LinearEquiv.finTwoArrow]
  have hrep0 : ∀ v : ℝ × ℝ, e.repr v 0 = v.1 := fun ⟨x, y⟩ => by
    simp [e, Module.Basis.ofEquivFun, LinearEquiv.finTwoArrow]
  have hrep1 : ∀ v : ℝ × ℝ, e.repr v 1 = v.2 := fun ⟨x, y⟩ => by
    simp [e, Module.Basis.ofEquivFun, LinearEquiv.finTwoArrow]
  simp [LinearMap.toMatrix_apply, he0, he1, hrep0, hrep1]

private lemma chartMap_basic (R : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ))
    (hR_dot : ∀ u v, dot3 (R u) (R v) = dot3 u v) {p : ℝ × ℝ} (hp : p ∈ goodSet R) :
    chartMap R p ∈ goodSet R.symm ∧
    sphereParam (chartMap R p).1 (chartMap R p).2 = R (sphereParam p.1 p.2) ∧
    chartMap R.symm (chartMap R p) = p ∧
    DifferentiableAt ℝ (chartMap R) p := by
  set v := R (sphereParam p.1 p.2) with hv_def
  have hdot_sp : dot3 (sphereParam p.1 p.2) (sphereParam p.1 p.2) = 1 := by
    simp only [dot3, sphereParam]
    nlinarith [Real.sin_sq_add_cos_sq p.1, Real.sin_sq_add_cos_sq p.2]
  have hv_norm : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1 := by
    have h := hR_dot (sphereParam p.1 p.2) (sphereParam p.1 p.2)
    rw [hdot_sp] at h
    simp only [dot3, ← hv_def] at h
    linarith
  obtain ⟨hr_pos, hφ'_mem, hcos_φ', hsin_φ'⟩ := two_mul_arctan_div_add_sqrt hp.2.1
  have hθ'_mem : Real.arccos v.2.2 ∈ Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr hp.2.2.2, Real.arccos_lt_pi.mpr hp.2.2.1⟩
  have hsin_θ' : Real.sin (Real.arccos v.2.2) = Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2) := by
    rw [Real.sin_arccos]; congr 1; linarith
  have hsp_eq : sphereParam (chartMap R p).1 (chartMap R p).2 = v := by
    change (Real.sin (Real.arccos v.2.2) *
        Real.cos (2 * Real.arctan (v.2.1 / (v.1 + Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2)))),
      Real.sin (Real.arccos v.2.2) *
        Real.sin (2 * Real.arctan (v.2.1 / (v.1 + Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2)))),
      Real.cos (Real.arccos v.2.2)) = v
    rw [hsin_θ', hcos_φ', hsin_φ', Real.cos_arccos (le_of_lt hp.2.2.1) (le_of_lt hp.2.2.2)]
    have hrne : Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2) ≠ 0 := ne_of_gt hr_pos
    exact Prod.ext (mul_div_cancel₀ _ hrne) (Prod.ext (mul_div_cancel₀ _ hrne) rfl)
  have hsymm_v : R.symm (sphereParam (chartMap R p).1 (chartMap R p).2) = sphereParam p.1 p.2 := by
    rw [hsp_eq, hv_def, R.symm_apply_apply]
  obtain ⟨hpos_p, hz_p, harccos_p, harctan_p⟩ := two_mul_arctan_sphereParam hp.1.1 hp.1.2
  have hmem_symm : chartMap R p ∈ goodSet R.symm :=
    ⟨⟨hθ'_mem, hφ'_mem⟩, by rw [hsymm_v]; exact ⟨hpos_p, hz_p⟩⟩
  have hinv_eq : chartMap R.symm (chartMap R p) = p := by
    show sphereInv (R.symm (sphereParam (chartMap R p).1 (chartMap R p).2)) = p
    rw [hsymm_v]
    exact Prod.ext harccos_p harctan_p
  have hdiff_R : DifferentiableAt ℝ (fun q : ℝ × ℝ => R (sphereParam q.1 q.2)) p :=
    (R.hasFDerivAt.comp p (hasFDerivAt_sphereParam p)).differentiableAt
  have hdiff_cm : DifferentiableAt ℝ (chartMap R) p := by
    have hf3 : DifferentiableAt ℝ (fun q : ℝ × ℝ => (R (sphereParam q.1 q.2)).2.2) p :=
      differentiableAt_snd.comp p (differentiableAt_snd.comp p hdiff_R)
    have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => Real.arccos (R (sphereParam q.1 q.2)).2.2) p := by
      have harc : DifferentiableAt ℝ Real.arccos v.2.2 :=
        (Real.contDiffAt_arccos (n := (⊤ : ℕ∞)) (ne_of_gt hp.2.2.1) (ne_of_lt hp.2.2.2)).differentiableAt
          (by simp)
      exact DifferentiableAt.comp (g := Real.arccos) p harc hf3
    have hr2_ne : v.1 ^ 2 + v.2.1 ^ 2 ≠ 0 := by
      intro h0
      have : Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2) = 0 := by rw [h0, Real.sqrt_zero]
      linarith
    have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ =>
        2 * Real.arctan ((R (sphereParam q.1 q.2)).2.1 /
          ((R (sphereParam q.1 q.2)).1 + Real.sqrt ((R (sphereParam q.1 q.2)).1 ^ 2 +
            (R (sphereParam q.1 q.2)).2.1 ^ 2)))) p := by
      have hf1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => (R (sphereParam q.1 q.2)).1) p :=
        differentiableAt_fst.comp p hdiff_R
      have hf2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => (R (sphereParam q.1 q.2)).2.1) p :=
        differentiableAt_fst.comp p (differentiableAt_snd.comp p hdiff_R)
      have hsqrt : DifferentiableAt ℝ (fun q : ℝ × ℝ =>
          Real.sqrt ((R (sphereParam q.1 q.2)).1 ^ 2 + (R (sphereParam q.1 q.2)).2.1 ^ 2)) p :=
        ((hf1.pow 2).add (hf2.pow 2)).sqrt hr2_ne
      have hden : DifferentiableAt ℝ (fun q : ℝ × ℝ =>
          (R (sphereParam q.1 q.2)).1 +
            Real.sqrt ((R (sphereParam q.1 q.2)).1 ^ 2 + (R (sphereParam q.1 q.2)).2.1 ^ 2)) p :=
        hf1.add hsqrt
      have hdiv : DifferentiableAt ℝ (fun q : ℝ × ℝ =>
          (R (sphereParam q.1 q.2)).2.1 /
            ((R (sphereParam q.1 q.2)).1 +
              Real.sqrt ((R (sphereParam q.1 q.2)).1 ^ 2 + (R (sphereParam q.1 q.2)).2.1 ^ 2))) p := by
        simpa only [div_eq_mul_inv] using hf2.fun_mul (hden.fun_inv (ne_of_gt hp.2.1))
      exact (differentiableAt_const (2 : ℝ)).mul (Real.differentiable_arctan.differentiableAt.comp p hdiv)
    exact h1.prodMk h2
  exact ⟨hmem_symm, hsp_eq, hinv_eq, hdiff_cm⟩

private lemma chartMap_det (R : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ))
    (hR_dot : ∀ u v, dot3 (R u) (R v) = dot3 u v) {p : ℝ × ℝ} (hp : p ∈ goodSet R) :
    |(fderiv ℝ (chartMap R) p).det| * Real.sin (chartMap R p).1 = Real.sin p.1 := by
  have hbasic := chartMap_basic R hR_dot hp
  set L := fderiv ℝ (chartMap R) p
  set p' := chartMap R p
  have hEq_sp : (fun q : ℝ × ℝ => sphereParam (chartMap R q).1 (chartMap R q).2) =ᶠ[𝓝 p]
      (fun q : ℝ × ℝ => R (sphereParam q.1 q.2)) := by
    filter_upwards [(isOpen_goodSet R).mem_nhds hp] with q hq
    exact (chartMap_basic R hR_dot hq).2.1
  have hfd_lhs := (hasFDerivAt_sphereParam p').comp p hbasic.2.2.2.hasFDerivAt
  have hfd_rhs := R.hasFDerivAt.comp p (hasFDerivAt_sphereParam p)
  have hfd_eq := hfd_lhs.unique (hfd_rhs.congr_of_eventuallyEq hEq_sp)
  let u₁ := (Real.cos p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2, -Real.sin p.1)
  let u₂ := (-Real.sin p.1 * Real.sin p.2, Real.sin p.1 * Real.cos p.2, (0 : ℝ))
  let v₁ := (Real.cos p'.1 * Real.cos p'.2, Real.cos p'.1 * Real.sin p'.2, -Real.sin p'.1)
  let v₂ := (-Real.sin p'.1 * Real.sin p'.2, Real.sin p'.1 * Real.cos p'.2, (0 : ℝ))
  set a := (L (1, 0)).1
  set b := (L (0, 1)).1
  set c := (L (1, 0)).2
  set d := (L (0, 1)).2
  have hRu1 : R u₁ = a • v₁ + c • v₂ := by
    have h := congrArg (fun T => T (1, 0)) hfd_eq
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
      one_smul, zero_smul, add_zero] at h
    exact h.symm
  have hRu2 : R u₂ = b • v₁ + d • v₂ := by
    have h := congrArg (fun T => T (0, 1)) hfd_eq
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
      one_smul, zero_smul, zero_add] at h
    exact h.symm
  have h_uu1 : dot3 u₁ u₁ = 1 := by
    simp only [dot3, u₁]; nlinarith [Real.sin_sq_add_cos_sq p.1, Real.sin_sq_add_cos_sq p.2]
  have h_uu12 : dot3 u₁ u₂ = 0 := by simp only [dot3, u₁, u₂]; ring
  have h_uu2 : dot3 u₂ u₂ = Real.sin p.1 ^ 2 := by
    simp only [dot3, u₂]; nlinarith [Real.sin_sq_add_cos_sq p.2]
  have h_vv1 : dot3 v₁ v₁ = 1 := by
    simp only [dot3, v₁]; nlinarith [Real.sin_sq_add_cos_sq p'.1, Real.sin_sq_add_cos_sq p'.2]
  have h_vv12 : dot3 v₁ v₂ = 0 := by simp only [dot3, v₁, v₂]; ring
  have h_vv2 : dot3 v₂ v₂ = Real.sin p'.1 ^ 2 := by
    simp only [dot3, v₂]; nlinarith [Real.sin_sq_add_cos_sq p'.2]
  have hdot_lin : ∀ (α β γ δ : ℝ),
      dot3 (α • v₁ + β • v₂) (γ • v₁ + δ • v₂) = α * γ + β * δ * Real.sin p'.1 ^ 2 := by
    intro α β γ δ
    have hexp : dot3 (α • v₁ + β • v₂) (γ • v₁ + δ • v₂) =
        α * γ * dot3 v₁ v₁ + (α * δ + β * γ) * dot3 v₁ v₂ + β * δ * dot3 v₂ v₂ := by
      simp only [dot3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hexp, h_vv1, h_vv12, h_vv2]; ring
  have hg1 : a ^ 2 + c ^ 2 * Real.sin p'.1 ^ 2 = 1 := by
    have := hR_dot u₁ u₁; rw [hRu1, h_uu1, hdot_lin] at this; linarith
  have hg12 : a * b + c * d * Real.sin p'.1 ^ 2 = 0 := by
    have := hR_dot u₁ u₂; rw [hRu1, hRu2, h_uu12, hdot_lin] at this; linarith
  have hg2 : b ^ 2 + d ^ 2 * Real.sin p'.1 ^ 2 = Real.sin p.1 ^ 2 := by
    have := hR_dot u₂ u₂; rw [hRu2, h_uu2, hdot_lin] at this; linarith
  have hdet_sq : (a * d - b * c) ^ 2 * Real.sin p'.1 ^ 2 = Real.sin p.1 ^ 2 := by
    have hid : (a * d - b * c) ^ 2 * Real.sin p'.1 ^ 2 =
        (a ^ 2 + c ^ 2 * Real.sin p'.1 ^ 2) * (b ^ 2 + d ^ 2 * Real.sin p'.1 ^ 2) -
        (a * b + c * d * Real.sin p'.1 ^ 2) ^ 2 := by ring
    rw [hid, hg1, hg2, hg12]; ring
  have hdet_eq : LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = a * d - b * c :=
    det_clm_prod_real L
  change |LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| * Real.sin p'.1 = Real.sin p.1
  rw [hdet_eq]
  have hsin_p_pos : 0 ≤ Real.sin p.1 := le_of_lt (sin_pos_of_mem_Ioo hp.1.1)
  have hsin_p'_pos : 0 ≤ Real.sin p'.1 := le_of_lt (sin_pos_of_mem_Ioo hbasic.1.1.1)
  have hsq_eq : (|a * d - b * c| * Real.sin p'.1) ^ 2 = Real.sin p.1 ^ 2 := by
    rw [mul_pow, sq_abs, hdet_sq]
  nlinarith [sq_nonneg (|a * d - b * c| * Real.sin p'.1 - Real.sin p.1),
    mul_nonneg (abs_nonneg (a * d - b * c)) hsin_p'_pos]

private lemma rotX_dot (u v : ℝ × ℝ × ℝ) : dot3 (rotX u) (rotX v) = dot3 u v := by
  simp only [dot3, rotX_apply]; ring

private lemma rotY_dot (u v : ℝ × ℝ × ℝ) : dot3 (rotY u) (rotY v) = dot3 u v := by
  simp only [dot3, rotY_apply]; ring

private lemma volume_diff_goodSet_rotX : volume (sphereChart \ goodSet rotX) = 0 := by
  have hsub : sphereChart \ goodSet rotX ⊆ ({Real.pi / 2} : Set ℝ) ×ˢ (univ : Set ℝ) := by
    intro p ⟨hsp, hnot_good⟩
    have hnot : ¬ (0 < (rotX (sphereParam p.1 p.2)).1 +
        Real.sqrt ((rotX (sphereParam p.1 p.2)).1 ^ 2 + (rotX (sphereParam p.1 p.2)).2.1 ^ 2) ∧
        (rotX (sphereParam p.1 p.2)).2.2 ∈ Ioo (-1 : ℝ) 1) :=
      fun ⟨h1, h2⟩ => hnot_good ⟨hsp, h1, h2⟩
    simp only [mem_prod, mem_singleton_iff, mem_univ, and_true]
    by_contra hne
    have hcos_ne : Real.cos p.1 ≠ 0 := by
      intro h0
      have h_eq : Real.cos p.1 = Real.cos (Real.pi / 2) := by rw [h0, Real.cos_pi_div_two]
      exact hne (Real.injOn_cos ⟨le_of_lt hsp.1.1, le_of_lt hsp.1.2⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ h_eq)
    apply hnot
    simp only [rotX_apply, sphereParam]
    constructor
    · have hsq_pos : 0 < (Real.sin p.1 * Real.sin p.2) ^ 2 + Real.cos p.1 ^ 2 := by
        nlinarith [sq_pos_of_ne_zero hcos_ne, sq_nonneg (Real.sin p.1 * Real.sin p.2)]
      have hgt : |Real.sin p.1 * Real.sin p.2| <
          Real.sqrt ((Real.sin p.1 * Real.sin p.2) ^ 2 + Real.cos p.1 ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_ne_zero hcos_ne])
      linarith [neg_abs_le (Real.sin p.1 * Real.sin p.2)]
    · have hsin_lt1 : Real.sin p.1 < 1 := by
        have h1 : Real.sin p.1 ^ 2 < 1 := by
          nlinarith [Real.sin_sq_add_cos_sq p.1, sq_pos_of_ne_zero hcos_ne]
        nlinarith [sin_pos_of_mem_Ioo hsp.1]
      have hcos_le1 : |Real.cos p.2| ≤ 1 := Real.abs_cos_le_one p.2
      have habs : |Real.sin p.1 * Real.cos p.2| < 1 := by
        rw [abs_mul, abs_of_pos (sin_pos_of_mem_Ioo hsp.1)]
        nlinarith [sin_pos_of_mem_Ioo hsp.1, abs_nonneg (Real.cos p.2)]
      exact abs_lt.mp habs
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_diff_goodSet_rotY : volume (sphereChart \ goodSet rotY) = 0 := by
  have hsub : sphereChart \ goodSet rotY ⊆
      ((univ : Set ℝ) ×ˢ ({-Real.pi / 2} : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ ({Real.pi / 2} : Set ℝ)) := by
    intro p ⟨hsp, hnot_good⟩
    have hnot : ¬ (0 < (rotY (sphereParam p.1 p.2)).1 +
        Real.sqrt ((rotY (sphereParam p.1 p.2)).1 ^ 2 + (rotY (sphereParam p.1 p.2)).2.1 ^ 2) ∧
        (rotY (sphereParam p.1 p.2)).2.2 ∈ Ioo (-1 : ℝ) 1) :=
      fun ⟨h1, h2⟩ => hnot_good ⟨hsp, h1, h2⟩
    simp only [mem_union, mem_prod, mem_univ, mem_singleton_iff, true_and]
    by_contra hne
    push Not at hne
    have hcos_ne : Real.cos p.2 ≠ 0 := by
      intro h0
      by_cases h0p : 0 ≤ p.2
      · have h_eq : Real.cos p.2 = Real.cos (Real.pi / 2) := by rw [h0, Real.cos_pi_div_two]
        exact hne.2 (Real.injOn_cos ⟨h0p, le_of_lt hsp.2.2⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ h_eq)
      · push Not at h0p
        have h_eq : Real.cos (-p.2) = Real.cos (Real.pi / 2) := by
          rw [Real.cos_neg, h0, Real.cos_pi_div_two]
        have hneg := Real.injOn_cos ⟨by linarith, by linarith [hsp.2.1]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ h_eq
        exact hne.1 (by linarith)
    have hsc_ne : Real.sin p.1 * Real.cos p.2 ≠ 0 :=
      mul_ne_zero (ne_of_gt (sin_pos_of_mem_Ioo hsp.1)) hcos_ne
    apply hnot
    simp only [rotY_apply, sphereParam]
    constructor
    · have hgt : |Real.cos p.1| <
          Real.sqrt (Real.cos p.1 ^ 2 + (Real.sin p.1 * Real.cos p.2) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_ne_zero hsc_ne])
      linarith [neg_abs_le (Real.cos p.1)]
    · have hlt1 : (Real.sin p.1 * Real.sin p.2) ^ 2 < 1 := by
        have h1 : (Real.sin p.1 * Real.sin p.2) ^ 2 + (Real.sin p.1 * Real.cos p.2) ^ 2 +
            Real.cos p.1 ^ 2 = 1 := by
          nlinarith [Real.sin_sq_add_cos_sq p.1, Real.sin_sq_add_cos_sq p.2]
        nlinarith [sq_pos_of_ne_zero hsc_ne, sq_nonneg (Real.cos p.1)]
      have habs : |Real.sin p.1 * Real.sin p.2| < 1 := by
        nlinarith [sq_abs (Real.sin p.1 * Real.sin p.2), abs_nonneg (Real.sin p.1 * Real.sin p.2)]
      exact abs_lt.mp habs
  refine measure_mono_null hsub (measure_union_null ?_ ?_) <;>
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma measurePreserving_chartMap (R : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ))
    (hR_dot : ∀ u v, dot3 (R u) (R v) = dot3 u v)
    (hnull1 : volume (sphereChart \ goodSet R) = 0)
    (hnull2 : volume (sphereChart \ goodSet R.symm) = 0) :
    MeasurePreserving (chartMap R) sphereMeasure sphereMeasure := by
  have hmeas : Measurable (chartMap R) := by
    have hcont : Continuous (fun p : ℝ × ℝ => R (sphereParam p.1 p.2)) :=
      R.continuous.comp ((Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
        |>.prodMk (((Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd))
          |>.prodMk (Real.continuous_cos.comp continuous_fst)))
    have h1 : Measurable (fun p : ℝ × ℝ => Real.arccos (R (sphereParam p.1 p.2)).2.2) :=
      Real.continuous_arccos.measurable.comp (continuous_snd.comp (continuous_snd.comp hcont)).measurable
    have h2 : Measurable (fun p : ℝ × ℝ =>
        2 * Real.arctan ((R (sphereParam p.1 p.2)).2.1 /
          ((R (sphereParam p.1 p.2)).1 + Real.sqrt ((R (sphereParam p.1 p.2)).1 ^ 2 +
            (R (sphereParam p.1 p.2)).2.1 ^ 2)))) := by
      refine measurable_const.mul (Real.continuous_arctan.measurable.comp ?_)
      exact (continuous_fst.comp (continuous_snd.comp hcont)).measurable.div
        ((continuous_fst.comp hcont).add (Real.continuous_sqrt.comp
          (((continuous_fst.comp hcont).pow 2).add
            ((continuous_fst.comp (continuous_snd.comp hcont)).pow 2)))).measurable
    exact h1.prodMk h2
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, sphereMeasure, withDensity_apply _ (hmeas hs),
    withDensity_apply _ hs]
  have hgood_sub : goodSet R ⊆ sphereChart := fun _ hp => hp.1
  have hgood_sub' : goodSet R.symm ⊆ sphereChart := fun _ hp => hp.1
  have hvol_eq1 : volume.restrict sphereChart = volume.restrict (goodSet R) :=
    Measure.restrict_congr_set (ae_eq_set.mpr ⟨hnull1, by
      rw [show goodSet R \ sphereChart = ∅ from Set.subset_empty_iff.mp (fun _ h => h.2 (hgood_sub h.1)),
        measure_empty]⟩)
  have hvol_eq2 : volume.restrict sphereChart = volume.restrict (goodSet R.symm) :=
    Measure.restrict_congr_set (ae_eq_set.mpr ⟨hnull2, by
      rw [show goodSet R.symm \ sphereChart = ∅ from Set.subset_empty_iff.mp (fun _ h => h.2 (hgood_sub' h.1)),
        measure_empty]⟩)
  conv_lhs => rw [hvol_eq1, Measure.restrict_restrict (hmeas hs)]
  conv_rhs => rw [hvol_eq2, Measure.restrict_restrict hs]
  have himg : chartMap R '' (chartMap R ⁻¹' s ∩ goodSet R) = s ∩ goodSet R.symm := by
    ext q
    constructor
    · rintro ⟨p, ⟨hps, hpg⟩, rfl⟩
      exact ⟨hps, (chartMap_basic R hR_dot hpg).1⟩
    · rintro ⟨hqs, hqg⟩
      have hsymm_dot : ∀ u v, dot3 (R.symm u) (R.symm v) = dot3 u v := fun u v => by
        have := hR_dot (R.symm u) (R.symm v); simpa using this.symm
      have hp := chartMap_basic R.symm hsymm_dot hqg
      have hback : chartMap R (chartMap R.symm q) = q := by
        simpa using hp.2.2.1
      refine ⟨chartMap R.symm q, ⟨?_, ?_⟩, hback⟩
      · simpa [mem_preimage, hback] using hqs
      · simpa using hp.1
  rw [← himg]
  have hs_meas : MeasurableSet (chartMap R ⁻¹' s ∩ goodSet R) :=
    (hmeas hs).inter (isOpen_goodSet R).measurableSet
  have hfd : ∀ p ∈ chartMap R ⁻¹' s ∩ goodSet R,
      HasFDerivWithinAt (chartMap R) (fderiv ℝ (chartMap R) p) (chartMap R ⁻¹' s ∩ goodSet R) p :=
    fun p hp => (chartMap_basic R hR_dot hp.2).2.2.2.hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (chartMap R) (chartMap R ⁻¹' s ∩ goodSet R) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (chartMap_basic R hR_dot hp₁.2).2.2.1
    have h2 := (chartMap_basic R hR_dot hp₂.2).2.2.1
    rw [← h1, heq, h2]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs_meas hfd hinj]
  refine setLIntegral_congr_fun hs_meas fun p hp => ?_
  have hdet := chartMap_det R hR_dot hp.2
  rw [← ENNReal.ofReal_mul (abs_nonneg _), hdet]

private lemma aestronglyMeasurable_smooth_and_pZ {ħ r : ℝ} {g : ℝ × ℝ → ℂ}
    (hg : SmoothOnSphere g) :
    AEStronglyMeasurable g sphereMeasure ∧ AEStronglyMeasurable (pZ ħ r g) sphereMeasure := by
  obtain ⟨G, hG_cd, hg_eq⟩ := hg
  have hsc_ae : ∀ᵐ q ∂sphereMeasure, q ∈ sphereChart :=
    withDensity_absolutelyContinuous _ _ (ae_restrict_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet)
  have hsp_cont : Continuous (fun q : ℝ × ℝ => sphereParam q.1 q.2) :=
    ((Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)).prodMk
      (((Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)).prodMk
        (Real.continuous_cos.comp continuous_fst))
  have hg_aem : AEStronglyMeasurable g sphereMeasure :=
    (hG_cd.continuous.comp hsp_cont).aestronglyMeasurable.congr
      (by filter_upwards [hsc_ae] with q hq; exact (hg_eq q hq).symm)
  have hpZ_cont : Continuous (fun q : ℝ × ℝ =>
      -((Complex.I * ħ / r) * (fderiv ℝ G (sphereParam q.1 q.2)
        ((0, 0, 1) - (sphereParam q.1 q.2).2.2 • sphereParam q.1 q.2) -
        ((sphereParam q.1 q.2).2.2 : ℂ) * G (sphereParam q.1 q.2)))) := by
    have hfd_cont : Continuous (fun q : ℝ × ℝ => fderiv ℝ G (sphereParam q.1 q.2)) :=
      (hG_cd.continuous_fderiv (by simp)).comp hsp_cont
    have hvec_cont : Continuous (fun q : ℝ × ℝ =>
        ((0 : ℝ), (0 : ℝ), (1 : ℝ)) - (sphereParam q.1 q.2).2.2 • sphereParam q.1 q.2) :=
      continuous_const.sub ((continuous_snd.comp (continuous_snd.comp hsp_cont)).smul hsp_cont)
    exact (((hfd_cont.clm_apply hvec_cont).sub
      ((Complex.continuous_ofReal.comp (continuous_snd.comp (continuous_snd.comp hsp_cont))).mul
        (hG_cd.continuous.comp hsp_cont))).const_mul _).neg
  have hpZ_aem : AEStronglyMeasurable (pZ ħ r g) sphereMeasure :=
    hpZ_cont.aestronglyMeasurable.congr (by
      filter_upwards [hsc_ae] with q hq
      exact ((pX_pY_pZ_fderiv (ħ := ħ) (r := r) hG_cd hg_eq hq).2.2).symm)
  exact ⟨hg_aem, hpZ_aem⟩

private lemma deficiency_zero_of_rot
    (R : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ))
    (hR_dot : ∀ u v, dot3 (R u) (R v) = dot3 u v)
    (hnull1 : volume (sphereChart \ goodSet R) = 0)
    (hnull2 : volume (sphereChart \ goodSet R.symm) = 0)
    {ħ r s : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hs : s ≠ 0)
    {P : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)}
    (hP_conj : ∀ (G : ℝ × ℝ × ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) G →
      ∀ (f g : ℝ × ℝ → ℂ),
        (∀ p ∈ sphereChart, f p = G (R (sphereParam p.1 p.2))) →
        (∀ q ∈ sphereChart, g q = G (sphereParam q.1 q.2)) →
        ∀ p ∈ goodSet R, P f p = pZ ħ r g (chartMap R p))
    {ψ : ℝ × ℝ → ℂ} (hψ : MemLp ψ 2 sphereMeasure)
    (h_orth : ∀ f, SmoothOnSphere f →
      ∫ p, starRingEnd ℂ (ψ p) * (P f p + (s : ℂ) * Complex.I * f p) ∂sphereMeasure = 0) :
    ψ =ᵐ[sphereMeasure] 0 := by
  have hsymm_dot : ∀ u v, dot3 (R.symm u) (R.symm v) = dot3 u v := fun u v => by
    have h := hR_dot (R.symm u) (R.symm v)
    rw [R.apply_symm_apply, R.apply_symm_apply] at h
    exact h.symm
  have hmp : MeasurePreserving (chartMap R) sphereMeasure sphereMeasure :=
    measurePreserving_chartMap R hR_dot hnull1 hnull2
  have hmp_symm : MeasurePreserving (chartMap R.symm) sphereMeasure sphereMeasure :=
    measurePreserving_chartMap R.symm hsymm_dot hnull2 hnull1
  let ψ' : ℝ × ℝ → ℂ := fun q => ψ (chartMap R.symm q)
  have hψ' : MemLp ψ' 2 sphereMeasure := hψ.comp_measurePreserving hmp_symm
  have hgood_ae : ∀ᵐ p ∂sphereMeasure, p ∈ goodSet R := by
    refine withDensity_absolutelyContinuous _ _ ?_
    change (volume.restrict sphereChart) (goodSet R)ᶜ = 0
    rw [Measure.restrict_apply (isOpen_goodSet R).measurableSet.compl, inter_comm]
    exact hnull1
  have h_orth_z : ∀ g, SmoothOnSphere g →
      ∫ q, starRingEnd ℂ (ψ' q) * (pZ ħ r g q + (s : ℂ) * Complex.I * g q) ∂sphereMeasure = 0 := by
    intro g hg
    obtain ⟨hg_aem, hpZ_aem⟩ := aestronglyMeasurable_smooth_and_pZ (ħ := ħ) (r := r) hg
    obtain ⟨G, hG_cd, hg_eq⟩ := hg
    let f : ℝ × ℝ → ℂ := fun p => G (R (sphereParam p.1 p.2))
    have hf_sm : SmoothOnSphere f := ⟨G ∘ R, hG_cd.comp R.contDiff, fun p _ => rfl⟩
    have h0 := h_orth f hf_sm
    have hint_aem : AEStronglyMeasurable
        (fun q => starRingEnd ℂ (ψ' q) * (pZ ħ r g q + (s : ℂ) * Complex.I * g q))
        (Measure.map (chartMap R) sphereMeasure) := by
      rw [hmp.map_eq]
      exact (Complex.continuous_conj.comp_aestronglyMeasurable hψ'.aestronglyMeasurable).mul
        (hpZ_aem.add (hg_aem.const_mul _))
    have hmap_int : ∫ q, starRingEnd ℂ (ψ' q) * (pZ ħ r g q + (s : ℂ) * Complex.I * g q) ∂sphereMeasure =
        ∫ p, starRingEnd ℂ (ψ' (chartMap R p)) *
          (pZ ħ r g (chartMap R p) + (s : ℂ) * Complex.I * g (chartMap R p)) ∂sphereMeasure := by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable hint_aem
    rw [hmap_int, ← h0]
    refine integral_congr_ae ?_
    filter_upwards [hgood_ae] with p hp
    have hpr := chartMap_basic R hR_dot hp
    have hfp : f p = g (chartMap R p) := by
      simp only [f, ← hpr.2.1, hg_eq _ hpr.1.1]
    have hPf : P f p = pZ ħ r g (chartMap R p) := hP_conj G hG_cd f g (fun _ _ => rfl) hg_eq p hp
    have hψp : ψ' (chartMap R p) = ψ p := by
      change ψ (chartMap R.symm (chartMap R p)) = ψ p
      rw [hpr.2.2.1]
    rw [hψp, hfp, hPf]
  have hψ'_zero : ψ' =ᵐ[sphereMeasure] 0 := pZ_deficiency_zero hħ hr hs hψ' h_orth_z
  have hcomp_zero := hmp.quasiMeasurePreserving.ae_eq_comp hψ'_zero
  filter_upwards [hcomp_zero, hgood_ae] with p hp0 hp
  have hpr := chartMap_basic R hR_dot hp
  change ψ (chartMap R.symm (chartMap R p)) = 0 at hp0
  rwa [hpr.2.2.1] at hp0

private lemma pX_deficiency_zero {ħ r s : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hs : s ≠ 0)
    {ψ : ℝ × ℝ → ℂ} (hψ : MemLp ψ 2 sphereMeasure)
    (h_orth : ∀ f, SmoothOnSphere f →
      ∫ p, starRingEnd ℂ (ψ p) * (pX ħ r f p + (s : ℂ) * Complex.I * f p) ∂sphereMeasure = 0) :
    ψ =ᵐ[sphereMeasure] 0 := by
  refine deficiency_zero_of_rot rotX rotX_dot volume_diff_goodSet_rotX volume_diff_goodSet_rotY
    hħ hr hs ?_ hψ h_orth
  intro G hG f g hf hg p hp
  have hpr := chartMap_basic rotX rotX_dot hp
  have hpX := (pX_pY_pZ_fderiv (ħ := ħ) (r := r) (hG.comp rotX.contDiff) hf hp.1).1
  have hpZ := (pX_pY_pZ_fderiv (ħ := ħ) (r := r) hG hg hpr.1.1).2.2
  rw [hpX, hpZ, hpr.2.1]
  set v := sphereParam p.1 p.2
  have hfd : fderiv ℝ (G ∘ rotX) v = (fderiv ℝ G (rotX v)).comp rotX.toContinuousLinearMap :=
    ((hG.differentiable (by simp) (rotX v)).hasFDerivAt.comp v rotX.hasFDerivAt).fderiv
  rw [hfd]
  have hvec : rotX ((1, 0, 0) - v.1 • v) = (0, 0, 1) - (rotX v).2.2 • rotX v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [rotX_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hv1 : (rotX v).2.2 = v.1 := rfl
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    hvec, hv1]

private lemma pY_deficiency_zero {ħ r s : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hs : s ≠ 0)
    {ψ : ℝ × ℝ → ℂ} (hψ : MemLp ψ 2 sphereMeasure)
    (h_orth : ∀ f, SmoothOnSphere f →
      ∫ p, starRingEnd ℂ (ψ p) * (pY ħ r f p + (s : ℂ) * Complex.I * f p) ∂sphereMeasure = 0) :
    ψ =ᵐ[sphereMeasure] 0 := by
  refine deficiency_zero_of_rot rotY rotY_dot volume_diff_goodSet_rotY volume_diff_goodSet_rotX
    hħ hr hs ?_ hψ h_orth
  intro G hG f g hf hg p hp
  have hpr := chartMap_basic rotY rotY_dot hp
  have hpY := (pX_pY_pZ_fderiv (ħ := ħ) (r := r) (hG.comp rotY.contDiff) hf hp.1).2.1
  have hpZ := (pX_pY_pZ_fderiv (ħ := ħ) (r := r) hG hg hpr.1.1).2.2
  rw [hpY, hpZ, hpr.2.1]
  set v := sphereParam p.1 p.2
  have hfd : fderiv ℝ (G ∘ rotY) v = (fderiv ℝ G (rotY v)).comp rotY.toContinuousLinearMap :=
    ((hG.differentiable (by simp) (rotY v)).hasFDerivAt.comp v rotY.hasFDerivAt).fderiv
  rw [hfd]
  have hvec : rotY ((0, 1, 0) - v.2.1 • v) = (0, 0, 1) - (rotY v).2.2 • rotY v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [rotY_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hv2 : (rotY v).2.2 = v.2.1 := rfl
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    hvec, hv2]

end OMA.P_mo_37704_R1_H4

theorem OMA.solution : OMA.R_mo_37704_R1.H4 := by
  intro ħ r hħ hr P hP ψ hψ
  rcases hP with rfl | rfl | rfl
  · refine ⟨fun h => OMA.P_mo_37704_R1_H4.pX_deficiency_zero hħ hr one_ne_zero hψ ?_,
      fun h => OMA.P_mo_37704_R1_H4.pX_deficiency_zero hħ hr (neg_ne_zero.mpr one_ne_zero) hψ ?_⟩
    · intro f hf; simpa using h f hf
    · intro f hf
      have h1 := h f hf
      convert h1 using 2
      ext p; push_cast; ring
  · refine ⟨fun h => OMA.P_mo_37704_R1_H4.pY_deficiency_zero hħ hr one_ne_zero hψ ?_,
      fun h => OMA.P_mo_37704_R1_H4.pY_deficiency_zero hħ hr (neg_ne_zero.mpr one_ne_zero) hψ ?_⟩
    · intro f hf; simpa using h f hf
    · intro f hf
      have h1 := h f hf
      convert h1 using 2
      ext p; push_cast; ring
  · refine ⟨fun h => OMA.P_mo_37704_R1_H4.pZ_deficiency_zero hħ hr one_ne_zero hψ ?_,
      fun h => OMA.P_mo_37704_R1_H4.pZ_deficiency_zero hħ hr (neg_ne_zero.mpr one_ne_zero) hψ ?_⟩
    · intro f hf; simpa using h f hf
    · intro f hf
      have h1 := h f hf
      convert h1 using 2
      ext p; push_cast; ring
