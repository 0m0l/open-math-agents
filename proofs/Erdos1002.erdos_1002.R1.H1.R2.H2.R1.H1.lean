import OMAReductions.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1
import Mathlib

open Filter Finset MeasureTheory ProbabilityTheory Set BigOperators
open scoped Topology ENNReal NNReal Real

namespace Erdos1002Proof

private noncomputable def cfAlpha : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x))
private noncomputable def cfDigit : ℝ → ℕ → ℕ := fun α j => ⌊1 / cfAlpha α j⌋₊
private noncomputable def convPair2 : ℝ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun α =>
  Nat.rec ((0, 1), (1, cfDigit α 0)) (fun j st =>
    (st.2, (cfDigit α (j + 1) * st.2.1 + st.1.1, cfDigit α (j + 1) * st.2.2 + st.1.2)))
private noncomputable def convPair : ℝ → ℕ → ℕ × ℕ := fun α j => (convPair2 α j).1
private noncomputable def convP : ℝ → ℕ → ℕ := fun α j => (convPair α j).1
private noncomputable def convQ : ℝ → ℕ → ℕ := fun α j => (convPair α j).2
private noncomputable def convQPrev : ℝ → ℕ → ℕ := fun α => Nat.rec 0 (fun j _ => convQ α j)
private noncomputable def convTheta : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun j th => cfAlpha α (j + 1) * th)
private noncomputable def convThetaPrev : ℝ → ℕ → ℝ := fun α => Nat.rec 1 (fun j _ => convTheta α j)
private noncomputable def sawSum : ℝ → ℕ → ℝ := fun α n => ∑ k ∈ Finset.Icc 1 n, ((1 : ℝ) / 2 - Int.fract (α * k))
private noncomputable def recN : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * cfAlpha α j⌋₊)
private noncomputable def recU : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (recN α n j) * cfAlpha α j)
private noncomputable def recErr : ℝ → ℕ → ℕ → ℝ := fun α n j => (n : ℝ) * convThetaPrev α j - Nat.cast (recN α n j)
private noncomputable def recTerm : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (recU α n j / cfAlpha α j) * (1 - recU α n j) - recU α n j / 2
private noncomputable def gaussMap : ℝ → ℝ := fun x => Int.fract (1 / x)
private noncomputable def gaussDensity : ℝ → ℝ := fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹
private noncomputable def gaussMeasure : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (gaussDensity x))
private def cylTuple : List ℕ → ℕ × ℕ × ℕ × ℕ := List.rec (0, 1, 1, 0) (fun d _ st =>
  let (p, q, p', q') := st; (q, d * q + p, q', d * q' + p'))
private noncomputable def cylMap : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; ((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y)
private noncomputable def cylWeight : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; (1 + y) / (((q + p : ℝ) + (q' + p' : ℝ) * y) * ((q : ℝ) + (q' : ℝ) * y))
private noncomputable def transferOp : (ℝ → ℝ) → ℝ → ℝ := fun g x => ∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)
private noncomputable def gaussDelta : ℝ := (1 / 4 : ℝ) * Real.exp (-3 / 2)
private noncomputable def renormP2 : (ℝ → ℝ) → ℝ → ℝ := fun g x => (transferOp (transferOp g) x - gaussDelta) / (1 - gaussDelta)
private noncomputable def gaussMixRho : ℝ := Real.sqrt (1 - gaussDelta)
private noncomputable def gaussMixC : ℝ := (Real.exp 2 - 1) / gaussMixRho
private def InCone2 : (ℝ → ℝ) → Prop := fun g => (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) ∧ Measurable g ∧ (∫ x, g x ∂gaussMeasure = 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g x ≤ Real.exp (2 * |x - y|) * g y
private noncomputable def gaussInvDensity : ℝ → ℝ := fun x => Real.log 2 * (1 + x)
private noncomputable def cylSet : List ℕ → Set ℝ := fun w => cylMap w '' Ioo (0 : ℝ) 1
private noncomputable def truncNegLog : ℝ → ℝ → ℝ := fun L x => 1 + min (-Real.log x) L
private noncomputable def eChar : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))
private noncomputable def fcoeff : (ℝ → ℂ) → ℤ → ℂ := fun g k => ∫ u in (0 : ℝ)..1, g u * eChar (-k) u
private noncomputable def fejerKernel : ℕ → ℝ → ℝ := fun K x => (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, eChar (j : ℤ) x‖ ^ 2
private noncomputable def periodicBump : ℝ → ℝ → ℝ := fun δ t => max 0 (min 1 ((2 * δ - min (Int.fract t) (1 - Int.fract t)) / δ))
private lemma integrableOn_neg_log_Ioc : IntegrableOn (fun x : ℝ => -Real.log x) (Ioc 0 1) volume := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.integrableOn_neg_log_Ioc
private lemma cylTuple_nil_eq : cylTuple [] = (0, 1, 1, 0) := rfl
private lemma cylTuple_cons_eq (d : ℕ) (r : List ℕ) : cylTuple (d :: r) = (let (p, q, p', q') := cylTuple r; (q, d * q + p, q', d * q' + p')) := rfl

private lemma isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.1
private instance : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
private lemma fejerKernel_nonneg : ∀ (K : ℕ) (x : ℝ), 0 ≤ fejerKernel K x := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.2.2.2.2.2.1
private lemma fejer_approx_2d : ∀ {K : ℕ} (hK : 1 ≤ K) {η B ε₀ : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hB : 0 ≤ B) (hε₀ : 0 ≤ ε₀)
    (g : ℝ → ℝ → ℝ) (hg_meas : Measurable (Function.uncurry g))
    (hg_per1 : ∀ x y, g (x + 1) y = g x y) (hg_per2 : ∀ x y, g x (y + 1) = g x y)
    (hg_bd : ∀ x y, |g x y| ≤ B), let S := Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ)
    let P : ℝ → ℝ → ℝ := fun x y =>
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g (x - u) (y - v) * fejerKernel K u * fejerKernel K v
    ∃ c : ℤ → ℤ → ℂ,
      c 0 0 = ((∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g u v : ℝ) : ℂ) ∧
      (∀ k₁ ∈ S, ∀ k₂ ∈ S, ‖c k₁ k₂‖ ≤ B) ∧
      (∀ x y : ℝ, P x y = (∑ k₁ ∈ S, ∑ k₂ ∈ S, c k₁ k₂ * eChar k₁ x * eChar k₂ y).re) ∧
      (∀ x y : ℝ, |P x y| ≤ B) ∧
      (∀ x y : ℝ,
        (∀ u v : ℝ, min (Int.fract u) (1 - Int.fract u) ≤ η →
          min (Int.fract v) (1 - Int.fract v) ≤ η → |g (x - u) (y - v) - g x y| ≤ ε₀) →
        |P x y - g x y| ≤ ε₀ + B / ((K : ℝ) * η ^ 2)) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private noncomputable def distInt (t : ℝ) : ℝ := min (Int.fract t) (1 - Int.fract t)

private lemma distInt_nonneg (t : ℝ) : 0 ≤ distInt t :=
  le_min (Int.fract_nonneg t) (by linarith [Int.fract_lt_one t])

private lemma distInt_le_half (t : ℝ) : distInt t ≤ 1 / 2 := by
  dsimp [distInt]; rcases le_total (Int.fract t) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

private lemma distInt_add_one (t : ℝ) : distInt (t + 1) = distInt t := by
  simp [distInt, Int.fract_add_one]

private lemma distInt_add_int (t : ℝ) (k : ℤ) : distInt (t + (k : ℝ)) = distInt t := by
  simp [distInt, Int.fract_add_intCast]

private lemma distInt_le_abs (t : ℝ) : distInt t ≤ |t| := by
  rcases le_or_gt 0 t with h | h
  · rcases lt_or_ge t 1 with h1 | h1
    · rw [distInt, Int.fract_eq_self.mpr ⟨h, h1⟩, abs_of_nonneg h]; exact min_le_left _ _
    · exact (distInt_le_half t).trans (by rw [abs_of_nonneg h]; linarith)
  · rcases le_or_gt (-1) t with h1 | h1
    · have : Int.fract t = t + 1 := by
        rw [show Int.fract t = Int.fract ((t + 1) + ((-1 : ℤ) : ℝ)) by congr 1; push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [distInt, this, abs_of_neg h]; exact (min_le_right _ _).trans (by linarith)
    · exact (distInt_le_half t).trans (by rw [abs_of_neg h]; linarith)

private lemma distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  have hrep : ∀ z : ℝ, ∃ k : ℤ, |z - (k : ℝ)| = distInt z := fun z => by
    rcases le_total (Int.fract z) (1 - Int.fract z) with h | h
    · refine ⟨⌊z⌋, ?_⟩
      rw [show z - (⌊z⌋ : ℝ) = Int.fract z by linarith [Int.fract_add_floor z],
        abs_of_nonneg (Int.fract_nonneg z), distInt, min_eq_left h]
    · refine ⟨⌊z⌋ + 1, ?_⟩
      rw [show z - ((⌊z⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract z) by push_cast; linarith [Int.fract_add_floor z],
        abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one z]), distInt, min_eq_right h]
  obtain ⟨kx, hkx⟩ := hrep x; obtain ⟨ky, hky⟩ := hrep y
  calc distInt (x - y) = distInt ((x - y) - ((kx - ky : ℤ) : ℝ)) := by
        rw [show (x - y) - ((kx - ky : ℤ) : ℝ) = (x - y) + ((ky - kx : ℤ) : ℝ) by push_cast; ring, distInt_add_int]
    _ ≤ |(x - y) - ((kx - ky : ℤ) : ℝ)| := distInt_le_abs _
    _ = |(x - (kx : ℝ)) - (y - (ky : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (kx : ℝ)| + |y - (ky : ℝ)| := abs_sub _ _
    _ = distInt x + distInt y := by rw [hkx, hky]

private lemma distInt_abs_sub (x y : ℝ) : |distInt x - distInt y| ≤ distInt (x - y) := by
  have hs : ∀ a b : ℝ, distInt (b - a) = distInt (a - b) := fun a b => by
    have h1 : distInt (-(a - b)) ≤ distInt (a - b) := by
      have := distInt_sub_le 0 (a - b); simpa [distInt] using this
    have h2 : distInt (a - b) ≤ distInt (-(a - b)) := by
      have := distInt_sub_le 0 (-(a - b)); simpa [distInt] using this
    rw [show b - a = -(a - b) by ring]; linarith
  have h1 : distInt x ≤ distInt y + distInt (x - y) := by
    have h := distInt_sub_le y (y - x)
    rw [show y - (y - x) = x by ring, hs] at h; exact h
  have h2 : distInt y ≤ distInt x + distInt (x - y) := by
    have h := distInt_sub_le x (x - y)
    rw [show x - (x - y) = y by ring] at h; exact h
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma fract_sub_eq_of_distInt_gt {x u η : ℝ} (hη : 0 ≤ η) (hη4 : η < 1 / 4)
    (hx : η < distInt x) (hu : distInt u ≤ η) :
    ∃ s : ℝ, |s| ≤ η ∧ Int.fract (x - u) = Int.fract x - s := by
  have ⟨s, hs_abs, hs_eq⟩ : ∃ s : ℝ, |s| ≤ η ∧ Int.fract (x - u) = Int.fract (x - s) := by
    rcases le_total (Int.fract u) (1 - Int.fract u) with h | h
    · refine ⟨Int.fract u, by rw [abs_of_nonneg (Int.fract_nonneg u)]; exact (min_eq_left h).symm.trans_le (by simpa [distInt] using hu), ?_⟩
      rw [show x - u = (x - Int.fract u) + ((-⌊u⌋ : ℤ) : ℝ) by push_cast; linarith [Int.fract_add_floor u],
        Int.fract_add_intCast]
    · refine ⟨-(1 - Int.fract u), by rw [abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one u])]; exact (min_eq_right h).symm.trans_le (by simpa [distInt] using hu), ?_⟩
      rw [show x - u = (x - (-(1 - Int.fract u))) + ((-(⌊u⌋ + 1) : ℤ) : ℝ) by push_cast; linarith [Int.fract_add_floor u],
        Int.fract_add_intCast]
  refine ⟨s, hs_abs, ?_⟩
  rw [hs_eq]
  have hlo : 0 ≤ Int.fract x - s := by
    have := (abs_le.mp hs_abs).2; have : η < Int.fract x := lt_of_lt_of_le hx (min_le_left _ _); linarith
  have hhi : Int.fract x - s < 1 := by
    have := (abs_le.mp hs_abs).1; have : η < 1 - Int.fract x := lt_of_lt_of_le hx (min_le_right _ _); linarith
  rw [show x - s = (Int.fract x - s) + (⌊x⌋ : ℝ) by linarith [Int.fract_add_floor x],
    Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hlo, hhi⟩]

private noncomputable def tentFn (δ t : ℝ) : ℝ := max 0 (1 - distInt t / (2 * δ))

private lemma tentFn_meas (δ : ℝ) : Measurable (tentFn δ) :=
  measurable_const.max (measurable_const.sub ((measurable_fract.min (measurable_const.sub measurable_fract)).div_const _))

private lemma tentFn_bounds {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ tentFn δ t ∧ tentFn δ t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [div_nonneg (distInt_nonneg t) (by linarith : 0 ≤ 2 * δ)])⟩

private lemma tentFn_per (δ t : ℝ) : tentFn δ (t + 1) = tentFn δ t := by simp [tentFn, distInt_add_one]

private lemma tentFn_ge_half {δ t : ℝ} (hδ : 0 < δ) (ht : distInt t ≤ δ) : 1 / 2 ≤ tentFn δ t := by
  dsimp [tentFn]; refine le_trans ?_ (le_max_right _ _)
  have : distInt t / (2 * δ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

private lemma tentFn_lip {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) : |tentFn δ x - tentFn δ y| ≤ distInt (x - y) / (2 * δ) := by
  dsimp [tentFn]
  have hm : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  calc _ ≤ |(1 - distInt x / (2 * δ)) - (1 - distInt y / (2 * δ))| := hm _ _
    _ = |distInt x - distInt y| / (2 * δ) := by
        rw [show (1 - distInt x / (2 * δ)) - (1 - distInt y / (2 * δ)) = -(distInt x - distInt y) / (2 * δ) by ring,
          abs_div, abs_neg, abs_of_pos (by linarith : 0 < 2 * δ)]
    _ ≤ distInt (x - y) / (2 * δ) := div_le_div_of_nonneg_right (distInt_abs_sub x y) (by linarith)

private lemma tentFn_integral_le {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) (c : ℝ) :
    ∫ t in (0 : ℝ)..1, tentFn δ (t - c) ≤ 4 * δ := by
  have h1 : ∫ t in (0 : ℝ)..1, tentFn δ (t - c) = ∫ t in (0 : ℝ)..1, tentFn δ t := by
    have hper : Function.Periodic (tentFn δ) 1 := tentFn_per δ
    have hsh := hper.intervalIntegral_add_eq (-c) 0
    have hrew : (fun t => tentFn δ (t - c)) = fun t => tentFn δ (t + (-c)) := funext fun t => by ring_nf
    rw [hrew, intervalIntegral.integral_comp_add_right (tentFn δ) (-c), zero_add, add_comm 1 (-c)]
    rw [zero_add] at hsh; exact hsh
  rw [h1, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hsub : ∀ t ∈ Ioo (0 : ℝ) 1,
      tentFn δ t ≤ (Ioo (0 : ℝ) (2 * δ)).indicator (fun _ => (1 : ℝ)) t +
        (Ioo (1 - 2 * δ) 1).indicator (fun _ => (1 : ℝ)) t := fun t ht => by
    have ⟨h0, h1'⟩ := ht
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨h0.le, h1'⟩
    by_cases ha : t < 2 * δ
    · rw [Set.indicator_of_mem (show t ∈ Ioo (0 : ℝ) (2 * δ) from ⟨h0, ha⟩)]
      have : 0 ≤ (Ioo (1 - 2 * δ) 1).indicator (fun _ => (1 : ℝ)) t := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      linarith [(tentFn_bounds hδ t).2]
    · by_cases hb : 1 - 2 * δ < t
      · rw [Set.indicator_of_mem (show t ∈ Ioo (1 - 2 * δ) 1 from ⟨hb, h1'⟩)]
        have : 0 ≤ (Ioo (0 : ℝ) (2 * δ)).indicator (fun _ => (1 : ℝ)) t := Set.indicator_nonneg (fun _ _ => zero_le_one) _
        linarith [(tentFn_bounds hδ t).2]
      · have hd : 2 * δ ≤ distInt t := by
          dsimp [distInt]; rw [hfr]; exact le_min (by linarith) (by linarith)
        have hz : tentFn δ t = 0 := max_eq_left (by
          have : 1 ≤ distInt t / (2 * δ) := (le_div_iff₀ (by linarith)).mpr (by linarith); linarith)
        rw [hz]; exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  calc ∫ t in Ioo (0 : ℝ) 1, tentFn δ t
      ≤ ∫ t in Ioo (0 : ℝ) 1, ((Ioo (0 : ℝ) (2 * δ)).indicator (fun _ => (1 : ℝ)) t +
          (Ioo (1 - 2 * δ) 1).indicator (fun _ => (1 : ℝ)) t) :=
        setIntegral_mono_on
          (Integrable.of_bound (tentFn_meas δ).aestronglyMeasurable 1 (Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (tentFn_bounds hδ t).1]; exact (tentFn_bounds hδ t).2))
          (((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).indicator measurableSet_Ioo).add
            ((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).indicator measurableSet_Ioo))
          measurableSet_Ioo hsub
    _ = (∫ t in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) (2 * δ)).indicator (fun _ => (1 : ℝ)) t) +
          ∫ t in Ioo (0 : ℝ) 1, (Ioo (1 - 2 * δ) 1).indicator (fun _ => (1 : ℝ)) t :=
        integral_add ((integrableOn_const (hs := by simp)).indicator measurableSet_Ioo)
          ((integrableOn_const (hs := by simp)).indicator measurableSet_Ioo)
    _ = 4 * δ := by
        have hI1 : Ioo (0 : ℝ) (2 * δ) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (2 * δ) :=
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl (by linarith))
        have hI2 : Ioo (1 - 2 * δ) 1 ∩ Ioo (0 : ℝ) 1 = Ioo (1 - 2 * δ) 1 :=
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (by linarith) le_rfl)
        rw [integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          hI1, hI2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
          Real.volume_real_Ioo_of_le (by linarith), Real.volume_real_Ioo_of_le (by linarith)]
        ring

private lemma fejer_tent_2d_trig {δ_b αw : ℝ} (hδb : 0 < δ_b) (hδb8 : δ_b < 1 / 8)
    (hα0 : 0 ≤ αw) (hα1 : αw ≤ 1) (useU : Bool) (c_shift : ℝ) :
    let η_b : ℝ := δ_b / 16
    let K_b : ℕ := Nat.ceil (8 / η_b ^ 2) + 1
    let S := Finset.Icc (-((K_b - 1 : ℕ) : ℤ)) ((K_b - 1 : ℕ) : ℤ)
    ∃ c : ℤ → ℤ → ℂ,
      (c 0 0).re ≤ 8 * δ_b ∧ 0 ≤ (c 0 0).re ∧
      (∀ k₁ ∈ S, ∀ k₂ ∈ S, ‖c k₁ k₂‖ ≤ 2) ∧
      (∀ u v : ℝ, 0 ≤ (∑ k₁ ∈ S, ∑ k₂ ∈ S, c k₁ k₂ * eChar k₁ u * eChar k₂ v).re) ∧
      (∀ u v : ℝ,
        (if useU then η_b < distInt u ∧ distInt (v - (Int.fract u + c_shift) * αw) ≤ δ_b
         else distInt (v - c_shift) ≤ δ_b) →
        1 ≤ 2 * (∑ k₁ ∈ S, ∑ k₂ ∈ S, c k₁ k₂ * eChar k₁ u * eChar k₂ v).re) := by
  intro η_b K_b S
  have hηb : 0 < η_b := by positivity
  have hηb2 : η_b ≤ 1 / 2 := by dsimp [η_b]; linarith
  have hKb1 : 1 ≤ K_b := by omega
  have hKb_ge : 8 / η_b ^ 2 ≤ (K_b : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let g : ℝ → ℝ → ℝ := fun u v =>
    if useU then 2 * tentFn δ_b (v - (Int.fract u + c_shift) * αw)
    else 2 * tentFn δ_b (v - c_shift)
  have hg_meas : Measurable (Function.uncurry g) := by
    cases useU
    · exact measurable_const.mul ((tentFn_meas δ_b).comp (measurable_snd.sub measurable_const))
    · exact measurable_const.mul ((tentFn_meas δ_b).comp
        (measurable_snd.sub (((measurable_fract.comp measurable_fst).add measurable_const).mul measurable_const)))
  have hg_per1 : ∀ x y, g (x + 1) y = g x y := fun x y => by cases useU <;> simp [g, Int.fract_add_one]
  have hg_per2 : ∀ x y, g x (y + 1) = g x y := fun x y => by
    cases useU <;> simp only [g, Bool.false_eq_true, ↓reduceIte] <;>
      rw [show ∀ z : ℝ, y + 1 - z = (y - z) + 1 from fun z => by ring, tentFn_per]
  have hg_nn : ∀ x y, 0 ≤ g x y := fun x y => by
    cases useU <;> exact mul_nonneg (by norm_num) (tentFn_bounds hδb _).1
  have hg_bd : ∀ x y, |g x y| ≤ 2 := fun x y => by
    rw [abs_of_nonneg (hg_nn x y)]
    cases useU
    · simp only [g, Bool.false_eq_true, ↓reduceIte]; linarith [(tentFn_bounds hδb (y - c_shift)).2]
    · simp only [g, ↓reduceIte]; linarith [(tentFn_bounds hδb (y - (Int.fract x + c_shift) * αw)).2]
  obtain ⟨c, hc00, hck, hPeq, _, hPerr⟩ := fejer_approx_2d hKb1 hηb hηb2 (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) g hg_meas hg_per1 hg_per2 hg_bd
  refine ⟨c, ?_, ?_, hck, ?_, ?_⟩
  · rw [hc00, Complex.ofReal_re]
    have hinner : ∀ u : ℝ, ∫ v in (0 : ℝ)..1, g u v ≤ 8 * δ_b := fun u => by
      have ht := tentFn_integral_le hδb (by linarith) (if useU then (Int.fract u + c_shift) * αw else c_shift)
      have heq : (fun v => g u v) = fun v => 2 * tentFn δ_b (v - if useU then (Int.fract u + c_shift) * αw else c_shift) :=
        funext fun v => by cases useU <;> simp [g]
      rw [heq, intervalIntegral.integral_const_mul]; linarith
    have hint_g : IntervalIntegrable (fun u => ∫ v in (0 : ℝ)..1, g u v) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hprod : Integrable (Function.uncurry g)
          ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
        Integrable.of_bound hg_meas.aestronglyMeasurable 2 (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs]; exact hg_bd p.1 p.2)
      have h1 := hprod.integral_prod_left
      have h1 := hprod.integral_prod_left
      exact h1.congr (Eventually.of_forall fun u => (intervalIntegral.integral_of_le zero_le_one).symm)
    exact (intervalIntegral.integral_mono_on zero_le_one hint_g intervalIntegrable_const fun u _ => hinner u).trans_eq (by simp)
  · rw [hc00, Complex.ofReal_re]
    exact intervalIntegral.integral_nonneg zero_le_one fun u _ =>
      intervalIntegral.integral_nonneg zero_le_one fun v _ => hg_nn u v
  · intro u v; rw [← hPeq u v]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ =>
      intervalIntegral.integral_nonneg zero_le_one fun y _ =>
        mul_nonneg (mul_nonneg (hg_nn _ _) (fejerKernel_nonneg K_b x)) (fejerKernel_nonneg K_b y)
  · intro u v hcond
    rw [← hPeq u v]
    have hosc : ∀ x y : ℝ, distInt x ≤ η_b → distInt y ≤ η_b → |g (u - x) (v - y) - g u v| ≤ 1 / 4 := fun x y hx hy => by
      cases useU
      · simp only [g, Bool.false_eq_true, ↓reduceIte, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlip := tentFn_lip hδb (v - y - c_shift) (v - c_shift)
        have hd : distInt ((v - y - c_shift) - (v - c_shift)) ≤ η_b := by
          rw [show (v - y - c_shift) - (v - c_shift) = 0 - y by ring]
          exact (distInt_sub_le 0 y).trans (by simpa [distInt] using hy)
        have h1 := hlip.trans (div_le_div_of_nonneg_right hd (by linarith))
        have h2 : η_b / (2 * δ_b) = 1 / 32 := by dsimp [η_b]; field_simp [hδb.ne']; ring
        linarith
      · simp only [g, ↓reduceIte] at hcond ⊢
        obtain ⟨su, hsu, hsu_eq⟩ := fract_sub_eq_of_distInt_gt hηb.le (by dsimp [η_b]; linarith) hcond.1 hx
        rw [hsu_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlip := tentFn_lip hδb (v - y - (Int.fract u - su + c_shift) * αw) (v - (Int.fract u + c_shift) * αw)
        have hd : distInt ((v - y - (Int.fract u - su + c_shift) * αw) - (v - (Int.fract u + c_shift) * αw)) ≤ 2 * η_b := by
          rw [show (v - y - (Int.fract u - su + c_shift) * αw) - (v - (Int.fract u + c_shift) * αw) = su * αw - y by ring]
          have h_su : distInt (su * αw) ≤ η_b :=
            (distInt_le_abs _).trans (by rw [abs_mul, abs_of_nonneg hα0]; nlinarith)
          exact (distInt_sub_le _ _).trans ((add_le_add h_su hy).trans_eq (by ring))
        have h1 := hlip.trans (div_le_div_of_nonneg_right hd (by linarith))
        have h2 : 2 * η_b / (2 * δ_b) = 1 / 16 := by dsimp [η_b]; field_simp [hδb.ne']
        linarith
    have hPe := hPerr u v hosc
    have herr_bd : (2 : ℝ) / ((K_b : ℝ) * η_b ^ 2) ≤ 1 / 4 := by
      have h1 : 8 ≤ (K_b : ℝ) * η_b ^ 2 := by
        have := (div_le_iff₀ (sq_pos_of_pos hηb)).mp hKb_ge; linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hg1 : 1 ≤ g u v := by
      cases useU
      · simp only [g, Bool.false_eq_true, ↓reduceIte] at hcond ⊢; linarith [tentFn_ge_half hδb hcond]
      · simp only [g, ↓reduceIte] at hcond ⊢; linarith [tentFn_ge_half hδb hcond.2]
    linarith [(abs_le.mp hPe).1]

end Erdos1002Proof

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.H1 := by intro δ_b αw hδb hδb8 hα0 hα1 useU c_shift; exact Erdos1002Proof.fejer_tent_2d_trig hδb hδb8 hα0 hα1 useU c_shift
