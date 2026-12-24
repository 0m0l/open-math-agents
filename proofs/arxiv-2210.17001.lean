import OMAStatements.S_arxiv_2210_17001
import Mathlib

/-!
Proof of `OMA.S_arxiv_2210_17001.main`: quaternion algebra for hyperkähler `(I, J, K)`,
equatorial twistor Kähler form, `L²` soliton characterization, 3d Fueter Dirac/Weitzenböck
identity, and pointwise/integrated BPS calibration area identity.
-/

namespace Arxiv221017001Aux

open OMA.S_arxiv_2210_17001
open scoped RealInnerProductSpace

private lemma quat_alg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {I J K : V →ₗ[ℝ] V} (h : isHyperkahler I J K) :
    (∀ u : V, I (I u) = -u) ∧
    (∀ u : V, J (J u) = -u) ∧
    (∀ u : V, K (K u) = -u) ∧
    (∀ u : V, I (J u) = K u) ∧
    (∀ u : V, J (I u) = -K u) ∧
    (∀ u : V, J (K u) = I u) ∧
    (∀ u : V, K (J u) = -I u) ∧
    (∀ u : V, K (I u) = J u) ∧
    (∀ u : V, I (K u) = -J u) ∧
    (∀ u v : V, ⟪I u, v⟫ = -⟪u, I v⟫) ∧
    (∀ u v : V, ⟪J u, v⟫ = -⟪u, J v⟫) ∧
    (∀ u v : V, ⟪K u, v⟫ = -⟪u, K v⟫) := by
  rcases h with ⟨hII, hJJ, hKK, hIJK, hgI, hgJ, hgK⟩
  have hI2 : ∀ u, I (I u) = -u := fun u => by simpa using LinearMap.congr_fun hII u
  have hJ2 : ∀ u, J (J u) = -u := fun u => by simpa using LinearMap.congr_fun hJJ u
  have hK2 : ∀ u, K (K u) = -u := fun u => by simpa using LinearMap.congr_fun hKK u
  have hIJKu : ∀ u, I (J (K u)) = -u := fun u => by simpa using LinearMap.congr_fun hIJK u
  have hJK : ∀ u, J (K u) = I u := fun u => by
    have := congrArg I (hIJKu u)
    rw [hI2, map_neg] at this
    exact neg_inj.mp this
  have hIJ : ∀ u, I (J u) = K u := fun u => by
    have := hIJKu (K u)
    rw [hK2, map_neg, map_neg] at this
    exact neg_inj.mp this
  have hIK : ∀ u, I (K u) = -J u := fun u => by
    have := hJK (K u); rw [hK2, map_neg] at this; exact this.symm
  have hKJ : ∀ u, K (J u) = -I u := fun u => by
    have h1 : I (K (J u)) = u := by rw [hIK (J u), hJ2, neg_neg]
    have h2 := congrArg I h1
    rw [hI2] at h2
    exact neg_inj.mp (by rw [neg_neg]; exact h2)
  have hJI : ∀ u, J (I u) = -K u := fun u => by
    have h1 : K (J (I u)) = u := by rw [hKJ (I u), hI2, neg_neg]
    have h2 := congrArg K h1
    rw [hK2] at h2
    exact neg_inj.mp (by rw [neg_neg]; exact h2)
  have hKI' : ∀ u, K (I u) = J u := fun u => by
    have hc : K (I u) = K (J (K u)) := by rw [hJK u]
    rw [hc, hKJ (K u), hIK u, neg_neg]
  have hsI : ∀ u v, ⟪I u, v⟫ = -⟪u, I v⟫ := fun u v => by
    have := hgI u (I v); rw [hI2, inner_neg_right] at this; linarith
  have hsJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫ := fun u v => by
    have := hgJ u (J v); rw [hJ2, inner_neg_right] at this; linarith
  have hsK : ∀ u v, ⟪K u, v⟫ = -⟪u, K v⟫ := fun u v => by
    have := hgK u (K v); rw [hK2, inner_neg_right] at this; linarith
  exact ⟨hI2, hJ2, hK2, hIJ, hJI, hJK, hKJ, hKI', hIK, hsI, hsJ, hsK⟩

private lemma main_for {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I J K : V →ₗ[ℝ] V) (hh : isHyperkahler I J K) :
    (∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 →
      let T := a • I + b • J + c • K
      T.comp T = -LinearMap.id ∧
      (∀ u v : V, ⟪T u, T v⟫ = ⟪u, v⟫) ∧
      (∀ u v : V, ⟪T u, v⟫ = -⟪u, T v⟫)) ∧
    (∀ ζ : ℂ, ‖ζ‖ = 1 →
      (∀ u v : V, kahlerForm (twistorEq J K ζ) u v = (ζ⁻¹ * holSymp J K u v).re) ∧
      (∀ u v : V, kahlerForm (twistorEq J K ζ) u v = -⟪u, twistorEq J K ζ v⟫) ∧
      (∀ L : Submodule ℝ V, (∀ u ∈ L, ∀ v ∈ L, holSymp J K u v = 0) →
        ∀ u ∈ L, ∀ v ∈ L, kahlerForm (twistorEq J K ζ) u v = 0)) ∧
    (∀ u v : V,
      holSymp J K u v = -holSymp J K v u ∧
      holSymp J K (I u) v = Complex.I * holSymp J K u v ∧
      holSymp J K u (I v) = Complex.I * holSymp J K u v) ∧
    (∀ (ζ : ℂ), ‖ζ‖ = 1 →
      ∀ (ux uy : ℝ → V), Continuous ux → Continuous uy →
        (∀ ξ : ℝ → V, Continuous ξ →
          -(∫ y in (0 : ℝ)..1, kahlerForm (twistorEq J K ζ) (ξ y) (uy y)) =
            ∫ y in (0 : ℝ)..1, ⟪ξ y, twistorEq J K ζ (uy y)⟫) ∧
        ((∀ ξ : ℝ → V, Continuous ξ →
            (∫ y in (0 : ℝ)..1, ⟪ξ y, ux y⟫) -
              (∫ y in (0 : ℝ)..1, kahlerForm (twistorEq J K ζ) (ξ y) (uy y)) = 0) ↔
         (∀ y ∈ Set.Icc (0 : ℝ) 1, ux y + twistorEq J K ζ (uy y) = 0))) ∧
    (∀ (ζ : ℂ), ‖ζ‖ = 1 →
      I.comp (twistorEq J K ζ) = twistorEq J K (Complex.I * ζ) ∧
      (∀ ut ux uy : V,
        ut + I (ux + twistorEq J K ζ uy) = ut + I ux + twistorEq J K (Complex.I * ζ) uy ∧
        ‖ut + I (ux + twistorEq J K ζ uy)‖ ^ 2 =
          ‖ut‖ ^ 2 + ‖ux‖ ^ 2 + ‖uy‖ ^ 2 +
          2 * kahlerForm I ux ut +
          2 * kahlerForm (twistorEq J K (Complex.I * ζ)) uy ut +
          2 * kahlerForm (twistorEq J K ζ) uy ux)) ∧
    (∀ (ζ : ℂ), ‖ζ‖ = 1 →
      (∀ ux uy : V,
        kahlerForm (twistorEq J K ζ) ux uy ≤ (‖ux‖ ^ 2 + ‖uy‖ ^ 2) / 2 ∧
        (kahlerForm (twistorEq J K ζ) ux uy = (‖ux‖ ^ 2 + ‖uy‖ ^ 2) / 2 ↔
          ux + twistorEq J K ζ uy = 0)) ∧
      (∀ ux uy : V, ux + twistorEq J K ζ uy = 0 →
        ‖ux‖ = ‖uy‖ ∧
        ⟪ux, uy⟫ = 0 ∧
        holSymp J K ux uy = ζ * ((‖uy‖ ^ 2 : ℝ) : ℂ) ∧
        kahlerForm (twistorEq J K ζ) ux uy =
          Real.sqrt (‖ux‖ ^ 2 * ‖uy‖ ^ 2 - ⟪ux, uy⟫ ^ 2)) ∧
      (∀ (a b : ℝ) (ux uy : ℝ → ℝ → V), a ≤ b →
        Continuous (fun p : ℝ × ℝ => ux p.1 p.2) →
        Continuous (fun p : ℝ × ℝ => uy p.1 p.2) →
        (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          ux x y + twistorEq J K ζ (uy x y) = 0) →
        let Z := ∫ x in a..b, ∫ y in (0 : ℝ)..1, holSymp J K (ux x y) (uy x y)
        let area := ∫ x in a..b, ∫ y in (0 : ℝ)..1,
          Real.sqrt (‖ux x y‖ ^ 2 * ‖uy x y‖ ^ 2 - ⟪ux x y, uy x y⟫ ^ 2)
        Z = ζ * (area : ℂ) ∧ ‖Z‖ = area ∧ (Z ≠ 0 → ζ = Z / (‖Z‖ : ℂ)))) := by
  obtain ⟨hI2, hJ2, hK2, hIJ, hJI, hJK, hKJ, hKI, hIK, hsI, hsJ, hsK⟩ := quat_alg hh
  rcases hh with ⟨_, _, _, _, hgI, hgJ, hgK⟩
  have htwistor : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 →
      let T := a • I + b • J + c • K
      T.comp T = -LinearMap.id ∧
      (∀ u v : V, ⟪T u, T v⟫ = ⟪u, v⟫) ∧
      (∀ u v : V, ⟪T u, v⟫ = -⟪u, T v⟫) := by
    intro a b c h1
    dsimp only
    have hT2 : (a • I + b • J + c • K).comp (a • I + b • J + c • K) = -LinearMap.id := by
      ext u
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.neg_apply, LinearMap.id_apply, map_add, map_smul,
        hI2, hJ2, hK2, hIJ, hJI, hJK, hKJ, hKI, hIK, smul_neg]
      have hsum :
          a • (-(a • u) + -(b • K u) + c • J u) + b • (a • K u + -(b • u) + -(c • I u)) +
            c • (-(a • J u) + b • I u + -(c • u)) = -(a ^ 2 + b ^ 2 + c ^ 2) • u := by
        module
      rw [hsum, h1]; simp
    have hskew : ∀ u v : V, ⟪(a • I + b • J + c • K) u, v⟫ = -⟪u, (a • I + b • J + c • K) v⟫ := by
      intro u v
      simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hsI, hsJ, hsK]
      ring
    have hisom : ∀ u v : V, ⟪(a • I + b • J + c • K) u, (a • I + b • J + c • K) v⟫ = ⟪u, v⟫ := by
      intro u v
      rw [hskew, show (a • I + b • J + c • K) ((a • I + b • J + c • K) v) =
        ((a • I + b • J + c • K).comp (a • I + b • J + c • K)) v from rfl, hT2]
      simp [inner_neg_right]
    exact ⟨hT2, hisom, hskew⟩
  have hnorm_sq : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ.re ^ 2 + ζ.im ^ 2 = 1 := fun ζ hζ => by
    have := Complex.normSq_eq_norm_sq ζ
    rw [hζ, one_pow, Complex.normSq_apply] at this
    linarith
  have hJζ_props : ∀ ζ : ℂ, ‖ζ‖ = 1 →
      (∀ u, twistorEq J K ζ (twistorEq J K ζ u) = -u) ∧
      (∀ u v, ⟪twistorEq J K ζ u, twistorEq J K ζ v⟫ = ⟪u, v⟫) ∧
      (∀ u v, ⟪twistorEq J K ζ u, v⟫ = -⟪u, twistorEq J K ζ v⟫) := by
    intro ζ hζ
    have h := htwistor 0 ζ.re ζ.im (by linarith [hnorm_sq ζ hζ])
    have heq : (0 : ℝ) • I + ζ.re • J + ζ.im • K = twistorEq J K ζ := by
      simp [twistorEq]
    rw [heq] at h
    exact ⟨fun u => by simpa using LinearMap.congr_fun h.1 u, h.2.1, h.2.2⟩
  have homega_eq : ∀ ζ : ℂ, ‖ζ‖ = 1 →
      ∀ u v : V, kahlerForm (twistorEq J K ζ) u v = (ζ⁻¹ * holSymp J K u v).re := by
    intro ζ hζ u v
    have hns : Complex.normSq ζ = 1 := by
      rw [Complex.normSq_eq_norm_sq, hζ, one_pow]
    have hinv : ζ⁻¹ = starRingEnd ℂ ζ := by
      rw [Complex.inv_def, hns, inv_one, Complex.ofReal_one, mul_one]
    simp only [kahlerForm, twistorEq, holSymp, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_left, real_inner_smul_left, hinv, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, mul_zero, zero_mul, sub_zero, add_zero,
      one_mul, zero_add]
    ring
  have hhol_props : ∀ u v : V,
      holSymp J K u v = -holSymp J K v u ∧
      holSymp J K (I u) v = Complex.I * holSymp J K u v ∧
      holSymp J K u (I v) = Complex.I * holSymp J K u v := by
    intro u v
    have hskew : holSymp J K u v = -holSymp J K v u := by
      apply Complex.ext
      · simp [holSymp, kahlerForm, hsJ u v, real_inner_comm]
      · simp [holSymp, kahlerForm, hsK u v, real_inner_comm]
    have hI1 : holSymp J K (I u) v = Complex.I * holSymp J K u v := by
      apply Complex.ext
      · simp [holSymp, kahlerForm, hJI u, hKI u]
      · simp [holSymp, kahlerForm, hJI u, hKI u]
    have hI2' : holSymp J K u (I v) = Complex.I * holSymp J K u v := by
      apply Complex.ext
      · simp only [holSymp, kahlerForm, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
        have h1 : ⟪J u, I v⟫ = -⟪K u, v⟫ := by
          have ha := hsJ u (I v); have hb := hJI v; have hc := hsK u v
          rw [hb, inner_neg_right] at ha; linarith
        have h2 : ⟪K u, I v⟫ = ⟪J u, v⟫ := by
          have ha := hsK u (I v); have hb := hKI v; have hc := hsJ u v
          rw [hb] at ha; linarith
        linarith
      · simp only [holSymp, kahlerForm, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.add_re, Complex.mul_re]
        have h2 : ⟪K u, I v⟫ = ⟪J u, v⟫ := by
          have ha := hsK u (I v); have hb := hKI v; have hc := hsJ u v
          rw [hb] at ha; linarith
        linarith
    exact ⟨hskew, hI1, hI2'⟩
  have hIJζ : ∀ ζ : ℂ, I.comp (twistorEq J K ζ) = twistorEq J K (Complex.I * ζ) := by
    intro ζ; ext u
    simp [twistorEq, hIJ, hIK]; abel
  refine ⟨htwistor, ?_, hhol_props, ?_, ?_, ?_⟩
  · -- (2) equatorial Kähler form
    intro ζ hζ
    refine ⟨homega_eq ζ hζ, (hJζ_props ζ hζ).2.2, ?_⟩
    intro L hL u hu v hv
    rw [homega_eq ζ hζ u v, hL u hu v hv, mul_zero, Complex.zero_re]
  · -- (3) ζ-soliton lemma
    intro ζ hζ ux uy hux huy
    have hskew := (hJζ_props ζ hζ).2.2
    have hT_cont : Continuous (twistorEq J K ζ) :=
      Isometry.continuous <| Isometry.of_dist_eq fun u v => by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub,
          ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, (hJζ_props ζ hζ).2.1]
    have hcontJ : Continuous (fun y => twistorEq J K ζ (uy y)) := hT_cont.comp huy
    have hdiff : ∀ ξ : ℝ → V, Continuous ξ →
        -(∫ y in (0 : ℝ)..1, kahlerForm (twistorEq J K ζ) (ξ y) (uy y)) =
          ∫ y in (0 : ℝ)..1, ⟪ξ y, twistorEq J K ζ (uy y)⟫ := by
      intro ξ _
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp [kahlerForm, hskew (ξ y) (uy y)]
    refine ⟨hdiff, ?_⟩
    constructor
    · intro hvar
      let ξ : ℝ → V := fun y => ux y + twistorEq J K ζ (uy y)
      have hξ_cont : Continuous ξ := hux.add hcontJ
      have hzero : ∫ y in (0 : ℝ)..1, ‖ξ y‖ ^ 2 = 0 := by
        have h := hvar ξ hξ_cont
        rw [sub_eq_add_neg, hdiff ξ hξ_cont,
          ← intervalIntegral.integral_add (Continuous.intervalIntegrable (hξ_cont.inner hux) 0 1)
            (Continuous.intervalIntegrable (hξ_cont.inner hcontJ) 0 1)] at h
        convert h using 1
        refine intervalIntegral.integral_congr fun y _ => ?_
        rw [← inner_add_right, real_inner_self_eq_norm_sq]
      intro y hy
      by_contra hne
      have hpos : 0 < ‖ξ y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hfc : Continuous (fun t => ‖ξ t‖ ^ 2) := hξ_cont.norm.pow 2
      have hev : ∀ᶠ t in nhds y, ‖ξ y‖ ^ 2 / 2 ≤ ‖ξ t‖ ^ 2 :=
        (hfc.continuousAt.eventually (Ioi_mem_nhds (by linarith : ‖ξ y‖ ^ 2 / 2 < ‖ξ y‖ ^ 2))).mono
          fun t ht => le_of_lt ht
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hδ_le⟩ := hev
      let c := max (0 : ℝ) (y - δ / 2)
      let d := min (1 : ℝ) (y + δ / 2)
      have hc0 : 0 ≤ c := le_max_left _ _
      have hd1 : d ≤ 1 := min_le_left _ _
      have hcd : c < d := by
        dsimp only [c, d]
        refine lt_min ?_ ?_
        · exact max_lt (by norm_num) (by linarith [hy.2])
        · exact max_lt (by linarith [hy.1]) (by linarith)
      have hci : ∀ a₁ b₁, IntervalIntegrable (fun t => ‖ξ t‖ ^ 2) MeasureTheory.volume a₁ b₁ :=
        fun a₁ b₁ => hfc.intervalIntegrable a₁ b₁
      have hsplit : ∫ t in (0 : ℝ)..1, ‖ξ t‖ ^ 2 =
          (∫ t in (0 : ℝ)..c, ‖ξ t‖ ^ 2) + (∫ t in c..d, ‖ξ t‖ ^ 2) +
          (∫ t in d..1, ‖ξ t‖ ^ 2) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hci 0 c) (hci c d),
          intervalIntegral.integral_add_adjacent_intervals (hci 0 d) (hci d 1)]
      have h1_nn : 0 ≤ ∫ t in (0 : ℝ)..c, ‖ξ t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hc0 fun _ _ => sq_nonneg _
      have h3_nn : 0 ≤ ∫ t in d..1, ‖ξ t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hd1 fun _ _ => sq_nonneg _
      have h2_pos : 0 < ∫ t in c..d, ‖ξ t‖ ^ 2 := by
        have hlo : (∫ _t in c..d, (‖ξ y‖ ^ 2 / 2)) ≤ ∫ t in c..d, ‖ξ t‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const (hci c d) ?_
          intro t ht
          refine hδ_le ?_
          rw [Real.dist_eq, abs_lt]
          have hlo' : y - δ / 2 ≤ t := le_trans (le_max_right _ _) ht.1
          have hhi' : t ≤ y + δ / 2 := le_trans ht.2 (min_le_right _ _)
          constructor <;> linarith
        rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
        have : 0 < (d - c) * (‖ξ y‖ ^ 2 / 2) := mul_pos (sub_pos.mpr hcd) (by linarith)
        linarith
      linarith
    · intro hsol ξ hξ
      rw [sub_eq_add_neg, hdiff ξ hξ, ← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (hξ.inner hux) 0 1)
        (Continuous.intervalIntegrable (hξ.inner hcontJ) 0 1)]
      have hcongr : ∀ y ∈ Set.uIcc (0 : ℝ) 1, ⟪ξ y, ux y⟫ + ⟪ξ y, twistorEq J K ζ (uy y)⟫ = 0 := by
        intro y hy
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
        rw [← inner_add_right, hsol y hy, inner_zero_right]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  · -- (4) 3d Fueter equation & Weitzenböck identity
    intro ζ hζ
    refine ⟨hIJζ ζ, ?_⟩
    intro ut ux uy
    have heq : ut + I (ux + twistorEq J K ζ uy) = ut + I ux + twistorEq J K (Complex.I * ζ) uy := by
      rw [map_add, ← add_assoc, show I (twistorEq J K ζ uy) = (I.comp (twistorEq J K ζ)) uy from rfl,
        hIJζ ζ]
    refine ⟨heq, ?_⟩
    have hiζ_norm : ‖Complex.I * ζ‖ = 1 := by simp [hζ]
    have hI_norm : ‖I ux‖ ^ 2 = ‖ux‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hgI]
    have hJζ_norm : ‖twistorEq J K (Complex.I * ζ) uy‖ ^ 2 = ‖uy‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, (hJζ_props _ hiζ_norm).2.1]
    have hcross : ⟪I ux, twistorEq J K (Complex.I * ζ) uy⟫ = kahlerForm (twistorEq J K ζ) uy ux := by
      rw [← hIJζ ζ, LinearMap.comp_apply, hgI, real_inner_comm]
      rfl
    rw [heq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
      hI_norm, hJζ_norm, hcross, kahlerForm]
    rw [real_inner_comm ut (I ux), real_inner_comm ut (twistorEq J K (Complex.I * ζ) uy),
      real_inner_comm (I ux) (twistorEq J K (Complex.I * ζ) uy), hcross]
    simp only [kahlerForm]
    ring
  · -- (5) BPS area calibration
    intro ζ hζ
    obtain ⟨hJ2ζ, hJisom, hJskew⟩ := hJζ_props ζ hζ
    have hwirtinger : ∀ ux uy : V,
        kahlerForm (twistorEq J K ζ) ux uy ≤ (‖ux‖ ^ 2 + ‖uy‖ ^ 2) / 2 ∧
        (kahlerForm (twistorEq J K ζ) ux uy = (‖ux‖ ^ 2 + ‖uy‖ ^ 2) / 2 ↔
          ux + twistorEq J K ζ uy = 0) := by
      intro ux uy
      have hsq : ‖ux + twistorEq J K ζ uy‖ ^ 2 =
          ‖ux‖ ^ 2 + ‖uy‖ ^ 2 - 2 * kahlerForm (twistorEq J K ζ) ux uy := by
        have hTn : ‖twistorEq J K ζ uy‖ ^ 2 = ‖uy‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJisom]
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hTn,
          real_inner_comm (twistorEq J K ζ uy) ux, kahlerForm, hJskew ux uy]
        rw [real_inner_comm (twistorEq J K ζ uy) ux]; ring
      have hnn := sq_nonneg ‖ux + twistorEq J K ζ uy‖
      refine ⟨by linarith, ?_⟩
      constructor
      · intro he
        have : ‖ux + twistorEq J K ζ uy‖ ^ 2 = 0 := by linarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      · intro h0
        rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
        linarith
    have hpt : ∀ ux uy : V, ux + twistorEq J K ζ uy = 0 →
        ‖ux‖ = ‖uy‖ ∧
        ⟪ux, uy⟫ = 0 ∧
        holSymp J K ux uy = ζ * ((‖uy‖ ^ 2 : ℝ) : ℂ) ∧
        kahlerForm (twistorEq J K ζ) ux uy =
          Real.sqrt (‖ux‖ ^ 2 * ‖uy‖ ^ 2 - ⟪ux, uy⟫ ^ 2) := by
      intro ux uy h0
      have hux : ux = -twistorEq J K ζ uy := eq_neg_of_add_eq_zero_left h0
      have hnorm : ‖ux‖ = ‖uy‖ := by
        rw [hux, norm_neg, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJisom]
      have hI_self : ⟪I uy, uy⟫ = 0 := by
        have h1 := hsI uy uy
        have h2 : ⟪uy, I uy⟫ = ⟪I uy, uy⟫ := real_inner_comm _ _
        linarith
      have horth : ⟪ux, uy⟫ = 0 := by
        rw [hux, inner_neg_left]
        have h1 := hJskew uy uy
        have h2 : ⟪uy, twistorEq J K ζ uy⟫ = ⟪twistorEq J K ζ uy, uy⟫ := real_inner_comm _ _
        linarith
      have hOmega : holSymp J K ux uy = ζ * ((‖uy‖ ^ 2 : ℝ) : ℂ) := by
        have hJux : ⟪J ux, uy⟫ = ζ.re * ‖uy‖ ^ 2 := by
          rw [hux, map_neg, inner_neg_left, twistorEq, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.smul_apply, map_add, map_smul, map_smul, hJ2, hJK,
            inner_add_left, real_inner_smul_left, real_inner_smul_left,
            inner_neg_left, real_inner_self_eq_norm_sq, hI_self]
          ring
        have hKux : ⟪K ux, uy⟫ = ζ.im * ‖uy‖ ^ 2 := by
          rw [hux, map_neg, inner_neg_left, twistorEq, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.smul_apply, map_add, map_smul, map_smul, hKJ, hK2,
            inner_add_left, real_inner_smul_left, real_inner_smul_left,
            inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq, hI_self]
          ring
        apply Complex.ext <;> simp [holSymp, kahlerForm, hJux, hKux] <;> ring
      have harea : kahlerForm (twistorEq J K ζ) ux uy =
          Real.sqrt (‖ux‖ ^ 2 * ‖uy‖ ^ 2 - ⟪ux, uy⟫ ^ 2) := by
        rw [hnorm, horth, zero_pow (by norm_num), sub_zero,
          show ‖uy‖ ^ 2 * ‖uy‖ ^ 2 = (‖uy‖ ^ 2) ^ 2 by ring,
          Real.sqrt_sq (sq_nonneg _), hux, kahlerForm, map_neg, hJ2ζ, neg_neg,
          real_inner_self_eq_norm_sq]
      exact ⟨hnorm, horth, hOmega, harea⟩
    refine ⟨hwirtinger, hpt, ?_⟩
    intro a b ux uy hab hux huy hhol
    have hZ_eq : (∫ x in a..b, ∫ y in (0 : ℝ)..1, holSymp J K (ux x y) (uy x y)) =
        ζ * ((∫ x in a..b, ∫ y in (0 : ℝ)..1,
          Real.sqrt (‖ux x y‖ ^ 2 * ‖uy x y‖ ^ 2 - ⟪ux x y, uy x y⟫ ^ 2) : ℝ) : ℂ) := by
      have hinner : ∀ x ∈ Set.Icc a b,
          (∫ y in (0 : ℝ)..1, holSymp J K (ux x y) (uy x y)) =
          ζ * ((∫ y in (0 : ℝ)..1,
            Real.sqrt (‖ux x y‖ ^ 2 * ‖uy x y‖ ^ 2 - ⟪ux x y, uy x y⟫ ^ 2) : ℝ) : ℂ) := by
        intro x hx
        have hcongr : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
            holSymp J K (ux x y) (uy x y) =
            ζ * ((Real.sqrt (‖ux x y‖ ^ 2 * ‖uy x y‖ ^ 2 - ⟪ux x y, uy x y⟫ ^ 2) : ℝ) : ℂ) := by
          intro y hy
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
          obtain ⟨hn, ho, hOm, _⟩ := hpt (ux x y) (uy x y) (hhol x hx y hy)
          rw [hOm, hn, ho, zero_pow (by norm_num), sub_zero,
            show ‖uy x y‖ ^ 2 * ‖uy x y‖ ^ 2 = (‖uy x y‖ ^ 2) ^ 2 by ring,
            Real.sqrt_sq (sq_nonneg _)]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal]
      rw [intervalIntegral.integral_congr (fun x hx => hinner x (by rwa [Set.uIcc_of_le hab] at hx)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have harea_nn : 0 ≤ ∫ x in a..b, ∫ y in (0 : ℝ)..1,
        Real.sqrt (‖ux x y‖ ^ 2 * ‖uy x y‖ ^ 2 - ⟪ux x y, uy x y⟫ ^ 2) :=
      intervalIntegral.integral_nonneg hab fun x _ =>
        intervalIntegral.integral_nonneg (by norm_num) fun y _ => Real.sqrt_nonneg _
    have hnormZ :
        ‖∫ x in a..b, ∫ y in (0 : ℝ)..1, holSymp J K (ux x y) (uy x y)‖ =
        ∫ x in a..b, ∫ y in (0 : ℝ)..1,
          Real.sqrt (‖ux x y‖ ^ 2 * ‖uy x y‖ ^ 2 - ⟪ux x y, uy x y⟫ ^ 2) := by
      rw [hZ_eq, norm_mul, hζ, one_mul, Complex.norm_real, Real.norm_of_nonneg harea_nn]
    refine ⟨hZ_eq, hnormZ, ?_⟩
    intro hne
    have hnorm_ne : (‖∫ x in a..b, ∫ y in (0 : ℝ)..1, holSymp J K (ux x y) (uy x y)‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_ne_zero_iff.mpr hne)
    rw [eq_div_iff hnorm_ne, hnormZ, hZ_eq]

end Arxiv221017001Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_17001.main :=
  fun I J K h => Arxiv221017001Aux.main_for I J K h
