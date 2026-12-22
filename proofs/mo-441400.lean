import OMAStatements.S_mo_441400
open ENNReal renaming ofReal → 𝒜,ofReal_le_ofReal → 𝒯,toReal_ofReal → 𝒳,toReal_nonneg → 𝒶,ofReal_ne_top → 𝒷,toReal_mono → 𝒸,ofReal_mul → 𝒻,add_lt_top → 𝒾,toReal_mul → 𝓃,ofReal_add → 𝓊,mul_ne_top → 𝓋,ofReal_toReal → 𝓎,ofReal_pos → 𝓔,ofReal_one → 𝓖,add_ne_top → 𝓗,tsum_le_tsum → 𝓮,ofReal_pow → 𝓱,ofReal_tsum_of_nonneg → 𝓸,ofReal_sum_of_nonneg → 𝓼,toReal_natCast → 𝔄,ofReal_natCast → 𝔅,ofReal_lt_top → 𝔈,toReal_add → 𝔔,sum_ne_top → 𝔖,top_mul → 𝔟,tsum_comp_le_tsum_of_injective → 𝔱,top_pow → 𝔲,toReal_pos → 𝔳,tendsto_toReal → 𝔴,one_ne_top → 𝔵,ofReal_zero → 𝔶,ofReal_toReal_le → 𝔷,ofReal_eq_zero → 𝔸,mul_top → 𝔹,mul_le_mul_iff_left → 𝔾,le_tsum → 𝕀,continuous_ofReal → 𝕁
open Finset renaming Icc → 𝒦,mem_Icc → 𝒲,sum_le_sum → 𝒴,univ → 𝒵,mem_filter → 𝒿,mem_univ → 𝓅,range → 𝓌,mul_sum → 𝓍,mem_coe → 𝓚,sum_insert → 𝓛,mem_insert → 𝓜,sum_const → 𝓣,card_univ → 𝓥,sum_le_sum_of_subset → 𝓽,sum_mul → 𝓿,single_le_sum → 𝔐,sum_nonneg → 𝔚,sum_filter → 𝔛,sum_congr → 𝔞,sum_comm → 𝔢,sum_union → 𝕃,sum_singleton → 𝕄,sum_range_succ → 𝕆,sum_nbij → 𝕊,sum_image → 𝕌,mem_union → 𝕍,mem_singleton → 𝕎,mem_image → 𝕏,disjoint_left → 𝕐,Icc_subset_Icc → 𝕒,Icc_self → 𝕓,Icc_eq_empty → 𝕔
open Fintype renaming card_fin → 𝓠
open MeasureTheory renaming lintegral_finsetSum' → 𝓦
open NNReal renaming coe_pos → 𝓾,toReal → 𝔀,coe_one → 𝔦,tendsto_coe → 𝕂
open Nat renaming ceil → 𝒽,floor → 𝓀,lt_succ_of_lt → 𝓂,lt_floor_add_one → 𝓑,floor_le → 𝓪,cast_sub → 𝓫,le_ceil → 𝓰,find_spec → 𝓳,lt_of_le_of_lt → 𝓴,find_min → 𝓺,le_of_lt_succ → 𝓻,find_min' → 𝔊,cast_pos → 𝔒,cast_one → 𝔓,find → 𝔗,le_succ → 𝔙,ceil_lt_add_one → 𝔜,cast_ofNat → 𝔭,factorial → 𝔮
open Real renaming sqrt → 𝒞,log → 𝒢,exp → 𝒥,rpow_pos_of_pos → 𝒩,pi_pos → 𝒹,mul_self_sqrt → 𝓆,log_pos → 𝓈,sqrt_pos → 𝓏,exp_le_exp → 𝓒,add_one_le_exp → 𝓓,sq_sqrt → 𝓘,log_div → 𝓙,log_mul → 𝓧,exp_add → 𝓨,tendsto_log_atTop → 𝓩,volume_Ioo → 𝓬,norm_of_nonneg → 𝓲,exp_pos → 𝓵,rpow_le_rpow_of_exponent_le → 𝓷,log_le_sub_one_of_pos → 𝔁,sum_le_exp_of_nonneg → 𝔃,log_rpow → 𝔇,log_pow → 𝔍,exp_neg → 𝔎,dist_eq → 𝔏,sqrt_le_sqrt → 𝔡,exp_nat_mul → 𝔥,volume_Icc → 𝔨,log_le_log → 𝔩,rpow_zero → 𝔪,sqrt_mul → 𝔫,one_rpow → 𝔬,volume_Ioi → 𝕕,summable_nat_rpow_inv → 𝕖,sqrt_sq → 𝕗,sqrt_nonneg → 𝕘,sqrt_div → 𝕙,rpow_two → 𝕚,rpow_one → 𝕛,rpow_le_rpow → 𝕜,rpow_add → 𝕝,one_le_rpow → 𝕞,lt_sqrt → 𝕟,log_one → 𝕠,log_nonneg → 𝕡,log_le_iff_le_exp → 𝕢,log_inv → 𝕣,exp_zero → 𝕤,exp_lt_exp → 𝕥,exp_log → 𝕦,exp_le_one_iff → 𝕧,enorm_eq_ofReal → 𝕨
open Set renaming add_subset_add_left → 𝒪,mem_iUnion → 𝒬,indicator_of_mem → 𝒰,indicator_of_notMem → 𝒱,mem_ofPred_eq → 𝓁,mem_singleton_iff → 𝓇,mem_preimage → 𝓉,mem_sdiff → 𝓐,mem_Ici → 𝓢,indicator_le_self' → 𝓭,inter_subset_left → 𝓯,univ → 𝓹,mem_iInter → 𝔂,mem_image → 𝔉,mem_prod → 𝔑,mem_Ioo → 𝔘,mem_inter_iff → 𝔣,disjoint_left → 𝔤,iUnion_const → 𝔧
open Set.Subset renaming rfl → 𝓶


open OMA.S_mo_441400
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Pointwise Topology

namespace OMA.P_mo_441400

/-! ### Section 1: Scaling and Geometry -/

def openEllipse (a b : ℝ) : Set Plane :=
  {z | (z.1 / a) ^ 2 + (z.2 / b) ^ 2 < 1}

def openBox (a b : ℝ) : Set Plane :=
  Set.Ioo (-a) a ×ˢ Set.Ioo (-b) b

def diagLinearMap (a b : ℝ) : Plane →ₗ[ℝ] Plane :=
  LinearMap.prodMap (a • LinearMap.id) (b • LinearMap.id)

lemma diagLinearMap_apply (a b : ℝ) (z : Plane) :
    diagLinearMap a b z = (a * z.1, b * z.2) := rfl

lemma det_diagLinearMap (a b : ℝ) :
    LinearMap.det (diagLinearMap a b) = a * b := by
  simp [diagLinearMap, LinearMap.det_prodMap]

lemma scaledPath_add_openDisk_eq_image {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω)
    {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) :
    scaledPath X Y ω a b + openDisk R =
      diagLinearMap a b '' (scaledPath X Y ω 1 1 + openEllipse (R / a) (R / b)) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨x₁, y₁⟩, ⟨t, ht, hpath⟩, ⟨x₂, y₂⟩, hdisk, hadd⟩
    simp only [Prod.mk.injEq] at hpath
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hadd
    refine ⟨(x / a, y / b), ?_, ?_⟩
    · refine ⟨(X t ω, Y t ω), ⟨t, ht, by simp⟩, (x₂ / a, y₂ / b), ?_, ?_⟩
      · show ((x₂ / a) / (R / a)) ^ 2 + ((y₂ / b) / (R / b)) ^ 2 < 1
        have h1 : (x₂ / a) / (R / a) = x₂ / R := by field_simp [ha.ne', hR.ne']
        have h2 : (y₂ / b) / (R / b) = y₂ / R := by field_simp [hb.ne', hR.ne']
        rw [h1, h2]
        have hR2 : 0 < R ^ 2 := by positivity
        rw [div_pow, div_pow, ← add_div, div_lt_one hR2]
        exact hdisk
      · ext <;> simp only [Prod.fst_add, Prod.snd_add]
        · rw [← hadd.1, ← hpath.1]; field_simp [ha.ne']
        · rw [← hadd.2, ← hpath.2]; field_simp [hb.ne']
    · simp only [diagLinearMap_apply, Prod.mk.injEq]
      exact ⟨mul_div_cancel₀ x ha.ne', mul_div_cancel₀ y hb.ne'⟩
  · rintro ⟨⟨u, v⟩, ⟨⟨x₁, y₁⟩, ⟨t, ht, hpath⟩, ⟨x₂, y₂⟩, hell, hadd⟩, hmap⟩
    simp only [one_mul, Prod.mk.injEq] at hpath
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hadd
    simp only [diagLinearMap_apply, Prod.mk.injEq] at hmap
    refine ⟨(a * x₁, b * y₁), ⟨t, ht, by simp [hpath.1, hpath.2]⟩, (a * x₂, b * y₂), ?_, ?_⟩
    · show (a * x₂) ^ 2 + (b * y₂) ^ 2 < R ^ 2
      have hR2 : 0 < R ^ 2 := by positivity
      have h1 : x₂ / (R / a) = a * x₂ / R := by field_simp [ha.ne', hR.ne']
      have h2 : y₂ / (R / b) = b * y₂ / R := by field_simp [hb.ne', hR.ne']
      have hell' : (a * x₂ / R) ^ 2 + (b * y₂ / R) ^ 2 < 1 := by
        simpa [openEllipse, h1, h2] using hell
      rw [div_pow, div_pow, ← add_div, div_lt_one hR2] at hell'
      exact hell'
    · ext <;> simp only [Prod.fst_add, Prod.snd_add]
      · rw [← hmap.1, ← hadd.1]; ring
      · rw [← hmap.2, ← hadd.2]; ring

lemma expectedArea_scale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → ℝ) {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) :
    expectedArea P X Y a b (openDisk R) =
      (a * b) * expectedArea P X Y 1 1 (openEllipse (R / a) (R / b)) := by
  unfold expectedArea
  rw [← integral_const_mul]
  congr 1 with ω
  rw [scaledPath_add_openDisk_eq_image X Y ω ha hb hR, Measure.addHaar_image_linearMap,
    det_diagLinearMap, abs_of_pos (mul_pos ha hb), 𝓃                 ,
    𝒳                     (mul_pos ha hb).le]

lemma isOpen_openEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsOpen (openEllipse a b) := by
  unfold openEllipse
  exact isOpen_lt (by fun_prop) continuous_const

lemma isOpen_openDisk (R : ℝ) : IsOpen (openDisk R) := by
  unfold openDisk
  exact isOpen_lt (by fun_prop) continuous_const

lemma isOpen_openBox (a b : ℝ) : IsOpen (openBox a b) :=
  isOpen_Ioo.prod isOpen_Ioo

lemma openBox_subset_openEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    openBox (a / 𝒞         2) (b / 𝒞         2) ⊆ openEllipse a b := by
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  show (x / a) ^ 2 + (y / b) ^ 2 < 1
  have hs2 : 0 < 𝒞         2 := 𝓏.mpr             two_pos
  have hx : |x / a| < 1 / 𝒞         2 := by
    rw [abs_div, abs_of_pos ha, div_lt_div_iff₀ ha hs2, one_mul, ← lt_div_iff₀ hs2, abs_lt]
    exact ⟨hx1, hx2⟩
  have hy : |y / b| < 1 / 𝒞         2 := by
    rw [abs_div, abs_of_pos hb, div_lt_div_iff₀ hb hs2, one_mul, ← lt_div_iff₀ hs2, abs_lt]
    exact ⟨hy1, hy2⟩
  have hx' : (x / a) ^ 2 < 1 / 2 := by
    rw [← sq_abs (x / a)]
    have := pow_lt_pow_left₀ hx (abs_nonneg _) two_ne_zero
    simpa [div_pow, 𝓘            (by norm_num : (0 : ℝ) ≤ 2)] using this
  have hy' : (y / b) ^ 2 < 1 / 2 := by
    rw [← sq_abs (y / b)]
    have := pow_lt_pow_left₀ hy (abs_nonneg _) two_ne_zero
    simpa [div_pow, 𝓘            (by norm_num : (0 : ℝ) ≤ 2)] using this
  linarith

lemma openEllipse_subset_openDisk {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    openEllipse a b ⊆ openDisk a := by
  rintro ⟨x, y⟩ h
  show x ^ 2 + y ^ 2 < a ^ 2
  have ha2 : 0 < a ^ 2 := by positivity
  have hb2 : 0 < b ^ 2 := by positivity
  have hba2 : b ^ 2 ≤ a ^ 2 := by nlinarith
  have h1 : (y / a) ^ 2 ≤ (y / b) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg y) hb2 hba2
  have h2 : (x / a) ^ 2 + (y / a) ^ 2 < 1 := lt_of_le_of_lt (add_le_add le_rfl h1) h
  rw [div_pow, div_pow, ← add_div, div_lt_one ha2] at h2
  exact h2

lemma volume_openBox {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume (openBox a b) = 𝒜              (4 * a * b) := by
  rw [openBox, Measure.volume_eq_prod, Measure.prod_prod, 𝓬              , 𝓬              ,
    ← 𝒻                  (by linarith)]
  congr 1
  ring

lemma openBox_subset_openDisk {r : ℝ} (hr : 0 < r) :
    openBox (r / 2) (r / 2) ⊆ openDisk r := by
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  show x ^ 2 + y ^ 2 < r ^ 2
  nlinarith

lemma openDisk_subset_openBox {r : ℝ} (hr : 0 < r) :
    openDisk r ⊆ openBox r r := by
  rintro ⟨x, y⟩ h
  have h' : x ^ 2 + y ^ 2 < r ^ 2 := h
  have hx : x ^ 2 < r ^ 2 := by linarith [sq_nonneg y]
  have hy : y ^ 2 < r ^ 2 := by linarith [sq_nonneg x]
  have hx' : |x| < r := by
    have := sq_lt_sq.mp hx
    rwa [abs_of_pos hr] at this
  have hy' : |y| < r := by
    have := sq_lt_sq.mp hy
    rwa [abs_of_pos hr] at this
  exact ⟨abs_lt.mp hx', abs_lt.mp hy'⟩

lemma volume_openDisk_pos {r : ℝ} (hr : 0 < r) :
    0 < volume (openDisk r) := by
  refine lt_of_lt_of_le ?_ (measure_mono (openBox_subset_openDisk hr))
  rw [volume_openBox (half_pos hr) (half_pos hr)]
  exact 𝓔.mpr                  (by positivity)

lemma volume_openDisk_lt_top {r : ℝ} (hr : 0 < r) :
    volume (openDisk r) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (openDisk_subset_openBox hr)) ?_
  rw [volume_openBox hr hr]
  exact 𝔈                    

lemma swap_scaledPath {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω) (a b : ℝ) :
    Prod.swap '' scaledPath X Y ω a b = scaledPath Y X ω b a := by
  ext ⟨x, y⟩
  simp [scaledPath, Prod.swap]

lemma volume_image_add_right (S : Set Plane) (c : Plane) :
    volume ((fun z : Plane => z + c) '' S) = volume S := by
  rw [Set.image_add_right, measure_preimage_add_right]

lemma volume_swap_image (S : Set Plane) :
    volume (Prod.swap '' S) = volume S := by
  let L : Plane →ₗ[ℝ] Plane := LinearMap.prod (LinearMap.snd ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ)
  have hL : (L : Plane → Plane) = Prod.swap := rfl
  have hdet : |LinearMap.det L| = 1 := by
    have hL2 : L.comp L = LinearMap.id := by ext <;> simp [L]
    have hd2 : LinearMap.det L * LinearMap.det L = 1 := by
      rw [← LinearMap.det_comp, hL2, LinearMap.det_id]
    have hsq : (|LinearMap.det L|) ^ 2 = 1 := by rw [sq_abs, sq, hd2]
    nlinarith [abs_nonneg (LinearMap.det L)]
  rw [← hL, Measure.addHaar_image_linearMap, hdet, 𝓖                 , one_mul]

lemma expectedArea_swap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → ℝ) (a b : ℝ) (K : Set Plane) :
    expectedArea P X Y a b K = expectedArea P Y X b a (Prod.swap '' K) := by
  unfold expectedArea
  congr 1 with ω
  have hset : Prod.swap '' (scaledPath X Y ω a b + K) =
      scaledPath Y X ω b a + (Prod.swap '' K) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨u, v⟩, ⟨p, hp, q, hq, hpq⟩, hsw⟩
      refine ⟨Prod.swap p, ?_, Prod.swap q, ⟨q, hq, rfl⟩, ?_⟩
      · rw [← swap_scaledPath]; exact ⟨p, hp, rfl⟩
      · cases p; cases q
        simp only [Prod.mk_add_mk, Prod.swap_prod_mk, Prod.mk.injEq] at hpq hsw ⊢
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨p, hp, q, ⟨q', hq', rfl⟩, hpq⟩
      rw [← swap_scaledPath] at hp
      rcases hp with ⟨p', hp', rfl⟩
      refine ⟨p' + q', ⟨p', hp', q', hq', rfl⟩, ?_⟩
      cases p'; cases q'
      simp only [Prod.mk_add_mk, Prod.swap_prod_mk, Prod.mk.injEq] at hpq ⊢
      exact hpq
  rw [← volume_swap_image (scaledPath X Y ω a b + K), hset]

lemma swap_openDisk (R : ℝ) : Prod.swap '' openDisk R = openDisk R := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨u, v⟩, h, hsw⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hsw
    have h' : u ^ 2 + v ^ 2 < R ^ 2 := h
    show x ^ 2 + y ^ 2 < R ^ 2
    rw [← hsw.1, ← hsw.2]
    linarith
  · intro h
    have h' : x ^ 2 + y ^ 2 < R ^ 2 := h
    refine ⟨(y, x), ?_, rfl⟩
    show y ^ 2 + x ^ 2 < R ^ 2
    linarith

lemma swap_horizontalSegment (R : ℝ) :
    Prod.swap '' horizontalSegment R = verticalSegment R := by
  ext ⟨x, y⟩
  simp only [horizontalSegment, verticalSegment, 𝔉            , 𝔑           , Set.mem_Icc,
    𝓇                    , Prod.swap, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨ha, rfl⟩, rfl, rfl⟩
    exact ⟨rfl, ha⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨y, 0, ⟨hy, rfl⟩, rfl, rfl⟩

/-! ### Section 2: 1D Gaussian Bounds -/

lemma gaussianReal_Ioo_shift_le_const (v : ℝ≥0) (hv : v ≠ 0) (c δ : ℝ) (hδ : 0 < δ) :
    gaussianReal 0 v (Set.Ioo (c - δ) (c + δ)) ≤
      𝒜              (min 1 (2 * δ / 𝒞         (2 * Real.pi * v))) := by
  by_cases h1 : 1 ≤ 2 * δ / 𝒞         (2 * Real.pi * v)
  · rw [min_eq_left h1, 𝓖                 ]
    exact prob_le_one
  · push Not at h1
    rw [min_eq_right h1.le, gaussianReal_apply_eq_integral 0 hv]
    apply 𝒯                       
    have hvpos : (0 : ℝ) < v := 𝓾.mpr              (pos_iff_ne_zero.mpr hv)
    have hC : ∀ x : ℝ, gaussianPDFReal 0 v x ≤ 1 / 𝒞         (2 * Real.pi * v) := by
      intro x
      unfold gaussianPDFReal
      have h_exp : 𝒥        (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
        rw [𝕧                  , neg_div]
        have : 0 ≤ (x - 0) ^ 2 / (2 * (v : ℝ)) := by positivity
        linarith
      have h_inv : 0 ≤ (𝒞         (2 * Real.pi * v))⁻¹ := by positivity
      calc (𝒞         (2 * Real.pi * v))⁻¹ * 𝒥        (-(x - 0) ^ 2 / (2 * (v : ℝ)))
          ≤ (𝒞         (2 * Real.pi * v))⁻¹ * 1 := mul_le_mul_of_nonneg_left h_exp h_inv
        _ = 1 / 𝒞         (2 * Real.pi * v) := by rw [mul_one, one_div]
    calc ∫ x in Set.Ioo (c - δ) (c + δ), gaussianPDFReal 0 v x
        ≤ ∫ _ in Set.Ioo (c - δ) (c + δ), (1 / 𝒞         (2 * Real.pi * v)) := by
          refine setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
            (integrableOn_const (by rw [𝓬              ]; exact 𝒷                    ))
            measurableSet_Ioo (fun x _ => hC x)
      _ = (volume (Set.Ioo (c - δ) (c + δ))).toReal * (1 / 𝒞         (2 * Real.pi * v)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ = 2 * δ / 𝒞         (2 * Real.pi * v) := by
          rw [𝓬              , 𝒳                     (by linarith)]
          ring

lemma gaussianReal_tail_bound {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    gaussianReal 0 v {x | a ≤ |x|} ≤ 𝒜              (2 * 𝒥        (-a ^ 2 / (2 * v))) := by
  have hvpos : (0 : ℝ) < v := 𝓾.mpr              (pos_iff_ne_zero.mpr hv)
  have hsub : {x : ℝ | a ≤ |x|} ⊆ {x : ℝ | a ≤ x} ∪ {x : ℝ | a ≤ -x} := by
    intro x hx
    have hx' : a ≤ |x| := hx
    rcases le_or_gt 0 x with h | h
    · left; show a ≤ x; rwa [abs_of_nonneg h] at hx'
    · right; show a ≤ -x; rwa [abs_of_neg h] at hx'
  have hpos_tail : (gaussianReal 0 v {x : ℝ | a ≤ x}).toReal ≤
      𝒥        (-a ^ 2 / (2 * v)) := by
    have ht : 0 ≤ a / v := div_nonneg ha hvpos.le
    have hint : Integrable (fun x : ℝ => 𝒥        ((a / v) * x)) (gaussianReal 0 v) :=
      integrable_exp_mul_gaussianReal (a / v)
    have h1 := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) (t := a / v) a ht hint
    rw [mgf_id_gaussianReal] at h1
    have h2 : 𝒥        (-(a / v) * a) * 𝒥        (0 * (a / v) + v * (a / v) ^ 2 / 2) =
        𝒥        (-a ^ 2 / (2 * v)) := by
      rw [← 𝓨           ]
      congr 1
      field_simp [hvpos.ne']
      ring
    rwa [h2] at h1
  have hneg_tail : (gaussianReal 0 v {x : ℝ | a ≤ -x}).toReal ≤
      𝒥        (-a ^ 2 / (2 * v)) := by
    have hmap : gaussianReal 0 v {x : ℝ | a ≤ -x} = gaussianReal 0 v {x : ℝ | a ≤ x} := by
      have h0 : gaussianReal (-0 : ℝ) v = gaussianReal 0 v := by simp
      have hneg_meas : Measurable (fun x : ℝ => -x) := measurable_neg
      have hset_meas : MeasurableSet {x : ℝ | a ≤ x} := measurableSet_Ici
      conv_rhs => rw [← h0, ← gaussianReal_map_neg]
      rw [Measure.map_apply hneg_meas hset_meas]
      rfl
    rw [hmap]
    exact hpos_tail
  calc gaussianReal 0 v {x | a ≤ |x|}
      ≤ gaussianReal 0 v ({x | a ≤ x} ∪ {x | a ≤ -x}) := measure_mono hsub
    _ ≤ gaussianReal 0 v {x | a ≤ x} + gaussianReal 0 v {x | a ≤ -x} := measure_union_le _ _
    _ = 𝒜              ((gaussianReal 0 v {x | a ≤ x}).toReal +
          (gaussianReal 0 v {x | a ≤ -x}).toReal) := by
        rw [𝓊                  𝒶                     𝒶                    ,
          𝓎                     (measure_ne_top _ _),
          𝓎                     (measure_ne_top _ _)]
    _ ≤ 𝒜              (2 * 𝒥        (-a ^ 2 / (2 * v))) := by
        apply 𝒯                       
        linarith

lemma gaussianReal_abs_integral_pos :
    0 < ∫ x : ℝ, |x| ∂(gaussianReal 0 1) := by
  have hint : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
    have h1 : Integrable (fun x : ℝ => 𝒥        (1 * x)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal 1
    have h2 : Integrable (fun x : ℝ => 𝒥        ((-1) * x)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal (-1)
    refine (h1.add h2).mono' continuous_abs.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [𝓲                   (abs_nonneg x)]
    have hp := 𝓓                   x
    have hn := 𝓓                   (-x)
    have hx1 : x ≤ 𝒥        (1 * x) := by simpa using le_trans (by linarith : x ≤ x + 1) hp
    have hx2 : -x ≤ 𝒥        ((-1) * x) := by simpa using le_trans (by linarith : -x ≤ -x + 1) hn
    dsimp only [Pi.add_apply]
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]; linarith [𝓵            ((-1) * x)]
    · rw [abs_of_neg h]; linarith [𝓵            (1 * x)]
  have hpos : ∫ x in Set.Ioi (1 : ℝ), (1 : ℝ) ∂(gaussianReal 0 1) ≤
      ∫ x, |x| ∂(gaussianReal 0 1) := by
    calc ∫ x in Set.Ioi (1 : ℝ), (1 : ℝ) ∂(gaussianReal 0 1)
        ≤ ∫ x in Set.Ioi (1 : ℝ), |x| ∂(gaussianReal 0 1) := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            hint.integrableOn measurableSet_Ioi (fun x hx => ?_)
          rw [Set.mem_Ioi] at hx
          rw [abs_of_pos (by linarith)]
          linarith
      _ ≤ ∫ x, |x| ∂(gaussianReal 0 1) :=
          setIntegral_le_integral hint (ae_of_all _ fun x => abs_nonneg x)
  refine lt_of_lt_of_le ?_ hpos
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  refine 𝔳                  ?_ (measure_ne_top _ _)
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  intro h0
  rw [𝔸                     ] at h0
  have hlt : 0 < ∫ x in Set.Ioi (1 : ℝ), gaussianPDFReal 0 1 x := by
    refine setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x => gaussianPDFReal_nonneg 0 1 x)
      (integrable_gaussianPDFReal 0 1).integrableOn |>.mpr ?_
    have hsupp : Function.support (gaussianPDFReal 0 1) = 𝓹        := by
      ext x
      simp [(gaussianPDFReal_pos 0 1 x one_ne_zero).ne']
    rw [hsupp, Set.univ_inter, 𝕕              ]
    simp
  linarith

/-! ### Section 3: Dyadic Chaining, Modulus of Continuity, and L2 Area Bound -/

lemma dyadic_chain_deterministic (f : ℝ≥0 → ℝ) (hf0 : f 0 = 0)
    {h a : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hstep : ∀ (j : ℕ) (i : ℕ), i < 2 ^ j →
      |f ⟨((i + 1 : ℕ) : ℝ) * h / 2 ^ j, by positivity⟩ -
        f ⟨(i : ℝ) * h / 2 ^ j, by positivity⟩| < (1 / 4) * (3 / 4 : ℝ) ^ j * a) :
    ∀ (m : ℕ) (k : ℕ), k ≤ 2 ^ m →
      |f ⟨(k : ℝ) * h / 2 ^ m, by positivity⟩| ≤
        ∑ j ∈ 𝓌            (m + 1), (1 / 4) * (3 / 4 : ℝ) ^ j * a := by
  intro m
  induction m with
  | zero =>
    intro k hk
    interval_cases k
    · have h0 : (⟨((0 : ℕ) : ℝ) * h / 2 ^ 0, by positivity⟩ : ℝ≥0) = 0 := by ext; simp
      have hf0' : f ⟨((0 : ℕ) : ℝ) * h / 2 ^ 0, by positivity⟩ = 0 :=
        (congrArg f h0).trans hf0
      rw [hf0', abs_zero]
      simp [ha.le]
    · have h1 := hstep 0 0 (by norm_num)
      have h0 : (⟨((0 : ℕ) : ℝ) * h / 2 ^ 0, by positivity⟩ : ℝ≥0) = 0 := by ext; simp
      have hf0' : f ⟨((0 : ℕ) : ℝ) * h / 2 ^ 0, by positivity⟩ = 0 :=
        (congrArg f h0).trans hf0
      have hh' : f ⟨((0 + 1 : ℕ) : ℝ) * h / 2 ^ 0, by positivity⟩ =
          f ⟨((1 : ℕ) : ℝ) * h / 2 ^ 0, by positivity⟩ := by congr 1
      rw [hf0', sub_zero, hh'] at h1
      simpa using h1.le
  | succ m ih =>
    intro k hk
    rw [𝕆                    ]
    rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hq : q ≤ 2 ^ m := by omega
      have heq : ((q + q : ℕ) : ℝ) * h / 2 ^ (m + 1) = (q : ℝ) * h / 2 ^ m := by
        push_cast; rw [pow_succ]; ring
      have hsub : (⟨((q + q : ℕ) : ℝ) * h / 2 ^ (m + 1), by positivity⟩ : ℝ≥0) =
          ⟨(q : ℝ) * h / 2 ^ m, by positivity⟩ := Subtype.ext heq
      rw [hsub]
      exact (ih q hq).trans (le_add_of_nonneg_right (by positivity))
    · have hq : q < 2 ^ m := by
        rw [pow_succ'] at hk; omega
      have h2q : 2 * q < 2 ^ (m + 1) := by
        rw [pow_succ']; omega
      have heq : ((2 * q : ℕ) : ℝ) * h / 2 ^ (m + 1) = (q : ℝ) * h / 2 ^ m := by
        push_cast; rw [pow_succ]; ring
      have hsub : (⟨((2 * q : ℕ) : ℝ) * h / 2 ^ (m + 1), by positivity⟩ : ℝ≥0) =
          ⟨(q : ℝ) * h / 2 ^ m, by positivity⟩ := Subtype.ext heq
      have hstep' := hstep (m + 1) (2 * q) h2q
      calc |f ⟨((2 * q + 1 : ℕ) : ℝ) * h / 2 ^ (m + 1), by positivity⟩|
          ≤ |f ⟨((2 * q : ℕ) : ℝ) * h / 2 ^ (m + 1), by positivity⟩| +
            |f ⟨((2 * q + 1 : ℕ) : ℝ) * h / 2 ^ (m + 1), by positivity⟩ -
              f ⟨((2 * q : ℕ) : ℝ) * h / 2 ^ (m + 1), by positivity⟩| := by
            have := abs_add_le (f ⟨((2 * q : ℕ) : ℝ) * h / 2 ^ (m + 1), by positivity⟩)
              (f ⟨((2 * q + 1 : ℕ) : ℝ) * h / 2 ^ (m + 1), by positivity⟩ -
                f ⟨((2 * q : ℕ) : ℝ) * h / 2 ^ (m + 1), by positivity⟩)
            simpa using this
        _ ≤ (∑ j ∈ 𝓌            (m + 1), (1 / 4) * (3 / 4 : ℝ) ^ j * a) +
            (1 / 4) * (3 / 4 : ℝ) ^ (m + 1) * a := by
            rw [hsub] at hstep' ⊢
            exact add_le_add (ih q hq.le) hstep'.le

lemma geom_three_fourths_le_one (m : ℕ) :
    ∑ j ∈ 𝓌            (m + 1), (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j ≤ 1 := by
  rw [← 𝓍             , geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
  have h1 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (m + 1) := by positivity
  have h2 : (1 / 4 : ℝ) * (((3 / 4 : ℝ) ^ (m + 1) - 1) / (3 / 4 - 1)) =
      1 - (3 / 4 : ℝ) ^ (m + 1) := by ring
  linarith

lemma continuous_bound_of_dyadic (f : ℝ≥0 → ℝ) (hcont : Continuous f) (hf0 : f 0 = 0)
    {h a : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hstep : ∀ (j : ℕ) (i : ℕ), i < 2 ^ j →
      |f ⟨((i + 1 : ℕ) : ℝ) * h / 2 ^ j, by positivity⟩ -
        f ⟨(i : ℝ) * h / 2 ^ j, by positivity⟩| < (1 / 4) * (3 / 4 : ℝ) ^ j * a) :
    ∀ t : ℝ≥0, (t : ℝ) ≤ h → |f t| ≤ a := by
  intro t ht
  have hdyad : ∀ (m : ℕ) (k : ℕ), k ≤ 2 ^ m →
      |f ⟨(k : ℝ) * h / 2 ^ m, by positivity⟩| ≤ a := by
    intro m k hk
    calc |f ⟨(k : ℝ) * h / 2 ^ m, by positivity⟩|
        ≤ ∑ j ∈ 𝓌            (m + 1), (1 / 4) * (3 / 4 : ℝ) ^ j * a :=
          dyadic_chain_deterministic f hf0 hh ha hstep m k hk
      _ = (∑ j ∈ 𝓌            (m + 1), (1 / 4) * (3 / 4 : ℝ) ^ j) * a := by
          rw [𝓿             ]
      _ ≤ 1 * a := mul_le_mul_of_nonneg_right (geom_three_fourths_le_one m) ha.le
      _ = a := one_mul a
  let seq : ℕ → ℝ≥0 := fun m =>
    ⟨(𝓀         ((t : ℝ) * 2 ^ m / h) : ℝ) * h / 2 ^ m, by positivity⟩
  have hseq_le : ∀ m, |f (seq m)| ≤ a := by
    intro m
    apply hdyad m (𝓀         ((t : ℝ) * 2 ^ m / h))
    refine Nat.floor_le_of_le ?_
    have h2 : (t : ℝ) * 2 ^ m / h ≤ 2 ^ m := by
      rw [div_le_iff₀ hh]
      linarith [mul_le_mul_of_nonneg_right ht (pow_nonneg zero_le_two m)]
    have : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by norm_cast
    linarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 t) := by
    rw [← 𝕂                 ]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun m => (t : ℝ) - h / 2 ^ m)
      (h := fun _ => (t : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Tendsto (fun m : ℕ => h / (2 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      simpa using tendsto_const_nhds.sub h0
    · filter_upwards with m
      show (t : ℝ) - h / 2 ^ m ≤ (𝓀         ((t : ℝ) * 2 ^ m / h) : ℝ) * h / 2 ^ m
      have hfl := 𝓑                    ((t : ℝ) * 2 ^ m / h)
      have h2m : (0 : ℝ) < 2 ^ m := by positivity
      rw [sub_le_iff_le_add]
      have hmul := mul_le_mul_of_nonneg_right hfl.le (div_nonneg hh.le h2m.le)
      have hlhs : ((t : ℝ) * 2 ^ m / h) * (h / 2 ^ m) = (t : ℝ) := by
        field_simp [hh.ne', h2m.ne']
      have hrhs : ((𝓀         ((t : ℝ) * 2 ^ m / h) : ℝ) + 1) * (h / 2 ^ m) =
          (𝓀         ((t : ℝ) * 2 ^ m / h) : ℝ) * h / 2 ^ m + h / 2 ^ m := by ring
      rw [hlhs, hrhs] at hmul
      linarith
    · filter_upwards with m
      show (𝓀         ((t : ℝ) * 2 ^ m / h) : ℝ) * h / 2 ^ m ≤ (t : ℝ)
      have hfl := 𝓪            (by positivity : 0 ≤ (t : ℝ) * 2 ^ m / h)
      have h2m : (0 : ℝ) < 2 ^ m := by positivity
      have hmul := mul_le_mul_of_nonneg_right hfl (div_nonneg hh.le h2m.le)
      have hrhs : ((t : ℝ) * 2 ^ m / h) * (h / 2 ^ m) = (t : ℝ) := by
        field_simp [hh.ne', h2m.ne']
      have hlhs : (𝓀         ((t : ℝ) * 2 ^ m / h) : ℝ) * (h / 2 ^ m) =
          (𝓀         ((t : ℝ) * 2 ^ m / h) : ℝ) * h / 2 ^ m := by ring
      rw [hrhs, hlhs] at hmul
      linarith
  have hftend : Tendsto (fun m => |f (seq m)|) atTop (𝓝 |f t|) :=
    (continuous_abs.comp hcont).continuousAt.tendsto.comp hseq_tendsto
  exact le_of_tendsto hftend (Eventually.of_forall hseq_le)

lemma bernoulli_nine_eighths (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) / 8 ≤ (9 / 8 : ℝ) ^ j := by
  have h1 : 1 + (j : ℝ) * (1 / 8) ≤ (1 + 1 / 8 : ℝ) ^ j :=
    one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 8) j
  have h2 : (1 + 1 / 8 : ℝ) = 9 / 8 := by norm_num
  rw [h2] at h1
  push_cast
  linarith

lemma dyadic_chaining_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P)
    {h : ℝ≥0} (hh : 0 < h) {a : ℝ} (ha : 0 < a) (hcond : 512 * (h : ℝ) ≤ a ^ 2) :
    P {ω | ∃ t : ℝ≥0, t ≤ h ∧ a < |X t ω|} ≤
      𝒜              (4 * 𝒥        (-a ^ 2 / (256 * h))) := by
  have hhR : (0 : ℝ) < h := hh
  let bad : ℕ → ℕ → Set Ω := fun j i =>
    {ω | (1 / 4) * (3 / 4 : ℝ) ^ j * a ≤
      |X ⟨((i + 1 : ℕ) : ℝ) * h / 2 ^ j, by positivity⟩ ω -
        X ⟨(i : ℝ) * h / 2 ^ j, by positivity⟩ ω|}
  have hsub : {ω | ∃ t : ℝ≥0, t ≤ h ∧ a < |X t ω|} ≤ᵐ[P]
      ⋃ (j : ℕ) (i : Fin (2 ^ j)), bad j i.1 := by
    filter_upwards [hX.cont, hX.eval_zero_ae_eq_zero] with ω hcont h0
    intro ⟨t, ht, hgt⟩
    by_contra hnot
    have hnot' : ∀ (j : ℕ) (i : Fin (2 ^ j)), ω ∉ bad j i.1 :=
      fun j i h => hnot (𝒬.mpr              ⟨j, 𝒬.mpr              ⟨i, h⟩⟩)
    have hle := continuous_bound_of_dyadic (X · ω) hcont h0 hhR ha
      (fun j i hi => not_le.mp (hnot' j ⟨i, hi⟩)) t ht
    linarith
  have hbad_meas : ∀ (j : ℕ) (i : Fin (2 ^ j)),
      P (bad j i.1) ≤ 𝒜              (2 * 𝒥        (-((j + 1 : ℕ) : ℝ) * a ^ 2 / (256 * h))) := by
    intro j i
    let t₀ : ℝ≥0 := ⟨(i.1 : ℝ) * h / 2 ^ j, by positivity⟩
    let s : ℝ≥0 := ⟨(h : ℝ) / 2 ^ j, by positivity⟩
    have hs : s ≠ 0 := by
      intro hs0
      have : (h : ℝ) / 2 ^ j = 0 := congrArg 𝔀             hs0
      have : (0 : ℝ) < (h : ℝ) / 2 ^ j := by positivity
      linarith
    have hts : t₀ + s = ⟨((i.1 + 1 : ℕ) : ℝ) * h / 2 ^ j, by positivity⟩ := by
      ext
      show (i.1 : ℝ) * h / 2 ^ j + (h : ℝ) / 2 ^ j = ((i.1 + 1 : ℕ) : ℝ) * h / 2 ^ j
      push_cast; ring
    have hlaw : HasLaw (fun ω => X (t₀ + s) ω - X t₀ ω) (gaussianReal 0 s) P :=
      (hX.toIsPreBrownianReal.shift t₀).hasLaw_eval s
    have hbad_eq : bad j i.1 = (fun ω => X (t₀ + s) ω - X t₀ ω) ⁻¹'
        {x | (1 / 4) * (3 / 4 : ℝ) ^ j * a ≤ |x|} := by
      ext ω; simp [bad, hts, t₀]
    rw [hbad_eq, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
      (measurableSet_le measurable_const measurable_abs), hlaw.map_eq]
    refine (gaussianReal_tail_bound hs (by positivity)).trans ?_
    apply 𝒯                       
    apply mul_le_mul_of_nonneg_left (𝓒.mpr               ?_) (by positivity)
    have h98 := bernoulli_nine_eighths j
    have hsR : (s : ℝ) = (h : ℝ) / 2 ^ j := rfl
    rw [hsR]
    have hcoef : ((1 / 4) * (3 / 4 : ℝ) ^ j) ^ 2 * 2 ^ j = (1 / 16 : ℝ) * (9 / 8 : ℝ) ^ j := by
      rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, mul_assoc, ← mul_pow]
      norm_num
    have hrew : -((1 / 4) * (3 / 4 : ℝ) ^ j * a) ^ 2 / (2 * ((h : ℝ) / 2 ^ j)) =
        -(((1 / 4) * (3 / 4 : ℝ) ^ j) ^ 2 * 2 ^ j) * a ^ 2 / (2 * h) := by
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      field_simp [hhR.ne', h2j]
    rw [hrew, hcoef]
    have hgoal : ((j + 1 : ℕ) : ℝ) * a ^ 2 / (256 * h) ≤
        ((1 / 16 : ℝ) * (9 / 8 : ℝ) ^ j) * a ^ 2 / (2 * h) := by
      have : ((j + 1 : ℕ) : ℝ) / 128 ≤ (1 / 16 : ℝ) * (9 / 8 : ℝ) ^ j := by linarith
      have hmul := mul_le_mul_of_nonneg_right this
        (div_nonneg (sq_nonneg a) (by positivity : (0 : ℝ) ≤ 2 * h))
      have hl : ((j + 1 : ℕ) : ℝ) / 128 * (a ^ 2 / (2 * h)) =
          ((j + 1 : ℕ) : ℝ) * a ^ 2 / (256 * h) := by ring
      have hr : (1 / 16 : ℝ) * (9 / 8 : ℝ) ^ j * (a ^ 2 / (2 * h)) =
          (1 / 16 : ℝ) * (9 / 8 : ℝ) ^ j * a ^ 2 / (2 * h) := by ring
      linarith
    rw [neg_mul, neg_div, neg_mul, neg_div]
    linarith
  let x : ℝ := a ^ 2 / (256 * h)
  have hx2 : 2 ≤ x := by
    show 2 ≤ a ^ 2 / (256 * (h : ℝ))
    rw [le_div_iff₀ (by positivity)]
    linarith
  let q : ℝ := 2 * 𝒥        (-x)
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_le : q ≤ 1 / 2 := by
    have hexp2 : (4 : ℝ) ≤ 𝒥        2 := by
      have h1 := 𝓓                   (1 : ℝ)
      have h2 : (2 : ℝ) ^ 2 ≤ (𝒥        1) ^ 2 := by nlinarith
      rw [← 𝔥               ] at h2
      norm_num at h2
      exact h2
    have hexpx : (4 : ℝ) ≤ 𝒥        x := hexp2.trans (𝓒.mpr               hx2)
    have hinv : 𝒥        (-x) ≤ 1 / 4 := by
      rw [𝔎           , inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexpx
    linarith
  calc P {ω | ∃ t : ℝ≥0, t ≤ h ∧ a < |X t ω|}
      ≤ P (⋃ (j : ℕ) (i : Fin (2 ^ j)), bad j i.1) := measure_mono_ae hsub
    _ ≤ ∑' j : ℕ, P (⋃ i : Fin (2 ^ j), bad j i.1) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ∑ i : Fin (2 ^ j), P (bad j i.1) :=
        𝓮                    fun j => measure_iUnion_fintype_le _ _
    _ ≤ ∑' j : ℕ, ∑ _i : Fin (2 ^ j),
          𝒜              (2 * 𝒥        (-((j + 1 : ℕ) : ℝ) * a ^ 2 / (256 * h))) :=
        𝓮                    fun j => 𝒴                 fun i _ => hbad_meas j i
    _ = ∑' j : ℕ, 𝒜              (2 * 𝒥        (-x) * q ^ j) := by
        congr 1 with j
        rw [𝓣               , 𝓥               , 𝓠               , nsmul_eq_mul,
          ← 𝔅                     , ← 𝒻                  (by positivity)]
        congr 1
        have hpow : 𝒥        (-((j + 1 : ℕ) : ℝ) * a ^ 2 / (256 * h)) =
            𝒥        (-x) * (𝒥        (-x)) ^ j := by
          rw [← 𝔥               , ← 𝓨           ]
          congr 1
          push_cast
          simp only [x]
          ring
        rw [hpow]
        simp only [q, mul_pow, Nat.cast_pow, 𝔭             ]
        ring
    _ = 𝒜              (∑' j : ℕ, 2 * 𝒥        (-x) * q ^ j) := by
        rw [𝓸                             (fun j => by positivity)
          ((summable_geometric_of_lt_one hq_nonneg (by linarith)).mul_left _)]
    _ = 𝒜              (2 * 𝒥        (-x) * (1 - q)⁻¹) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg (by linarith)]
    _ ≤ 𝒜              (4 * 𝒥        (-x)) := by
        apply 𝒯                       
        have hinv : (1 - q)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        nlinarith [𝓵            (-x)]
    _ = 𝒜              (4 * 𝒥        (-a ^ 2 / (256 * h))) := by
        simp only [x, neg_div]

lemma modulus_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hcond : 512 ≤ (N : ℝ) * ε ^ 2) :
    P {ω | ∃ (k : Fin N) (t : ℝ≥0), ((k.1 : ℝ) / N ≤ t ∧ (t : ℝ) ≤ (k.1 + 1 : ℝ) / N) ∧
        (ε < |X t ω - X ⟨(k.1 : ℝ) / N, by positivity⟩ ω| ∨
          ε < |Y t ω - Y ⟨(k.1 : ℝ) / N, by positivity⟩ ω|)} ≤
      𝒜              (8 * (N : ℝ) * 𝒥        (-(N : ℝ) * ε ^ 2 / 256)) := by
  have hNR : (0 : ℝ) < N := 𝔒.mpr            hN
  let h : ℝ≥0 := ⟨1 / (N : ℝ), by positivity⟩
  have hh : 0 < h := by
    show (0 : ℝ) < 1 / (N : ℝ)
    positivity
  have hcond' : 512 * (h : ℝ) ≤ ε ^ 2 := by
    show 512 * (1 / (N : ℝ)) ≤ ε ^ 2
    rw [mul_one_div, div_le_iff₀ hNR]
    linarith
  have hsub : {ω | ∃ (k : Fin N) (t : ℝ≥0), ((k.1 : ℝ) / N ≤ t ∧ (t : ℝ) ≤ (k.1 + 1 : ℝ) / N) ∧
        (ε < |X t ω - X ⟨(k.1 : ℝ) / N, by positivity⟩ ω| ∨
          ε < |Y t ω - Y ⟨(k.1 : ℝ) / N, by positivity⟩ ω|)} ⊆
      ⋃ k : Fin N,
        ({ω | ∃ s : ℝ≥0, s ≤ h ∧ ε < |X (⟨(k.1 : ℝ) / N, by positivity⟩ + s) ω -
              X ⟨(k.1 : ℝ) / N, by positivity⟩ ω|} ∪
         {ω | ∃ s : ℝ≥0, s ≤ h ∧ ε < |Y (⟨(k.1 : ℝ) / N, by positivity⟩ + s) ω -
              Y ⟨(k.1 : ℝ) / N, by positivity⟩ ω|}) := by
    intro ω ⟨k, t, ⟨ht1, ht2⟩, hor⟩
    refine 𝒬.mpr              ⟨k, ?_⟩
    let t₀ : ℝ≥0 := ⟨(k.1 : ℝ) / N, by positivity⟩
    let s : ℝ≥0 := ⟨(t : ℝ) - (k.1 : ℝ) / N, by linarith⟩
    have hs : s ≤ h := by
      show (t : ℝ) - (k.1 : ℝ) / N ≤ 1 / (N : ℝ)
      have : ((k.1 + 1 : ℝ) / N) - (k.1 : ℝ) / N = 1 / (N : ℝ) := by ring
      linarith
    have hts : t₀ + s = t := by
      ext
      show (k.1 : ℝ) / N + ((t : ℝ) - (k.1 : ℝ) / N) = t
      ring
    rcases hor with hx | hy
    · left; exact ⟨s, hs, by rwa [hts]⟩
    · right; exact ⟨s, hs, by rwa [hts]⟩
  calc P _ ≤ P (⋃ k : Fin N, _) := measure_mono hsub
    _ ≤ ∑ k : Fin N, P _ := measure_iUnion_fintype_le _ _
    _ ≤ ∑ k : Fin N,
          (𝒜              (4 * 𝒥        (-ε ^ 2 / (256 * (h : ℝ)))) +
            𝒜              (4 * 𝒥        (-ε ^ 2 / (256 * (h : ℝ))))) := by
        refine 𝒴                 fun k _ => (measure_union_le _ _).trans (add_le_add ?_ ?_)
        · exact dyadic_chaining_tail (hX.shift ⟨(k.1 : ℝ) / N, by positivity⟩) hh hε hcond'
        · exact dyadic_chaining_tail (hY.shift ⟨(k.1 : ℝ) / N, by positivity⟩) hh hε hcond'
    _ = 𝒜              (8 * (N : ℝ) * 𝒥        (-(N : ℝ) * ε ^ 2 / 256)) := by
        rw [𝓣               , 𝓥               , 𝓠               , nsmul_eq_mul,
          ← 𝓊                  (by positivity) (by positivity),
          ← 𝔅                     , ← 𝒻                  (by positivity)]
        congr 1
        have hrew : -ε ^ 2 / (256 * (1 / (N : ℝ))) = -(N : ℝ) * ε ^ 2 / 256 := by
          field_simp [hNR.ne']
        show (N : ℝ) * (4 * 𝒥        (-ε ^ 2 / (256 * (1 / (N : ℝ)))) +
          4 * 𝒥        (-ε ^ 2 / (256 * (1 / (N : ℝ))))) =
          8 * (N : ℝ) * 𝒥        (-(N : ℝ) * ε ^ 2 / 256)
        rw [hrew]
        ring

lemma exp_tail_poly_summable (R : ℝ) :
    Summable (fun n : ℕ => (4 * ((n : ℝ) + 1 + R + 1) ^ 2) ^ 2 *
      (8 * 𝒥        (-((n : ℝ) ^ 2) / 256))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
    simpa [𝕚            ] using 𝕖.mpr                          (by norm_num : (1 : ℝ) < 2)
  let B : ℝ := max (|R| + 3) 1
  let C : ℝ := (4 * (2 * B) ^ 2) ^ 2 * 8 * (6 * 256 ^ 3)
  let f : ℕ → ℝ := fun n =>
    (if n = 0 then (4 * (0 + 1 + R + 1) ^ 2) ^ 2 * (8 * 𝒥        0) else 0) + C * ((n : ℝ) ^ 2)⁻¹
  have hf_sum : Summable f := by
    refine (summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn => ?_).add (h1.mul_left C)
    simp only [𝕎                   ] at hn
    simp [hn]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hf_sum
  · by_cases hn : n = 0
    · simp only [f, hn, ↓reduceIte, Nat.cast_zero, zero_pow two_ne_zero, inv_zero, mul_zero,
        add_zero, neg_zero, zero_div, le_refl]
    · simp only [f, hn, ↓reduceIte, zero_add]
      have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      have hB : 1 ≤ B := le_max_right _ _
      have habs : |(n : ℝ) + 1 + R + 1| ≤ 2 * B * n := by
        have hR : |R| + 3 ≤ B := le_max_left _ _
        have hBn : B ≤ B * (n : ℝ) := le_mul_of_one_le_right (by linarith) hnR
        have h1n : (n : ℝ) ≤ B * (n : ℝ) := le_mul_of_one_le_left (by linarith) hB
        rw [abs_le]
        constructor <;> linarith [neg_abs_le R, le_abs_self R]
      have hsq : ((n : ℝ) + 1 + R + 1) ^ 2 ≤ (2 * B * n) ^ 2 := by
        rw [← sq_abs ((n : ℝ) + 1 + R + 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hpoly : (4 * ((n : ℝ) + 1 + R + 1) ^ 2) ^ 2 ≤ (4 * (2 * B) ^ 2) ^ 2 * (n : ℝ) ^ 4 := by
        have h4 : 4 * ((n : ℝ) + 1 + R + 1) ^ 2 ≤ 4 * (2 * B) ^ 2 * (n : ℝ) ^ 2 := by
          nlinarith
        calc (4 * ((n : ℝ) + 1 + R + 1) ^ 2) ^ 2
            ≤ (4 * (2 * B) ^ 2 * (n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
          _ = (4 * (2 * B) ^ 2) ^ 2 * (n : ℝ) ^ 4 := by ring
      have hexp : 𝒥        (-((n : ℝ) ^ 2) / 256) ≤ 6 * 256 ^ 3 / (n : ℝ) ^ 6 := by
        have hx : 0 ≤ (n : ℝ) ^ 2 / 256 := by positivity
        have hsum := 𝔃                         hx 4
        have hterm : ((n : ℝ) ^ 2 / 256) ^ 3 / 6 ≤ 𝒥        ((n : ℝ) ^ 2 / 256) := by
          have hmem : (3 : ℕ) ∈ 𝓌            4 := by norm_num
          have hle := 𝔐                    (f := fun i => ((n : ℝ) ^ 2 / 256) ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) hmem
          norm_num [𝔮            ] at hle
          linarith
        have hpos_lhs : 0 < ((n : ℝ) ^ 2 / 256) ^ 3 / 6 := by positivity
        rw [neg_div, 𝔎           ]
        calc (𝒥        ((n : ℝ) ^ 2 / 256))⁻¹
            ≤ (((n : ℝ) ^ 2 / 256) ^ 3 / 6)⁻¹ := inv_anti₀ hpos_lhs hterm
          _ = 6 * 256 ^ 3 / (n : ℝ) ^ 6 := by field_simp
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      calc (4 * ((n : ℝ) + 1 + R + 1) ^ 2) ^ 2 * (8 * 𝒥        (-((n : ℝ) ^ 2) / 256))
          ≤ ((4 * (2 * B) ^ 2) ^ 2 * (n : ℝ) ^ 4) * (8 * (6 * 256 ^ 3 / (n : ℝ) ^ 6)) := by
            gcongr
        _ = C * ((n : ℝ) ^ 2)⁻¹ := by
            simp only [C]
            field_simp [hn0]

set_option maxHeartbeats 800000 in
lemma lintegral_area_sq_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P) {R : ℝ} (hR : 0 < R) :
    ∫⁻ ω, (volume (scaledPath X Y ω 1 1 + openDisk R)) ^ 2 ∂P < ⊤ := by
  classical
  let A : ℕ → Set Ω := fun n =>
    {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ ((n : ℝ) < |X t ω| ∨ (n : ℝ) < |Y t ω|)}
  let Am : ℕ → Set Ω := fun n => toMeasurable P (A n)
  have hbound : ∀ᵐ ω ∂P,
      (volume (scaledPath X Y ω 1 1 + openDisk R)) ^ 2 ≤
        𝒜              ((4 * (25 + R + 1) ^ 2) ^ 2) +
          ∑' n : ℕ, (Am (n + 25)).indicator
            (fun _ => 𝒜              ((4 * (((n + 25 : ℕ) : ℝ) + 1 + R + 1) ^ 2) ^ 2)) ω := by
    filter_upwards [hX.cont, hY.cont] with ω hXc hYc
    have hXc_bdd : BddAbove ((fun t : ℝ≥0 => |X t ω|) '' Set.Icc 0 1) :=
      (isCompact_Icc.image (continuous_abs.comp hXc)).bddAbove
    have hYc_bdd : BddAbove ((fun t : ℝ≥0 => |Y t ω|) '' Set.Icc 0 1) :=
      (isCompact_Icc.image (continuous_abs.comp hYc)).bddAbove
    obtain ⟨MX, hMX⟩ := hXc_bdd
    obtain ⟨MY, hMY⟩ := hYc_bdd
    have hex : ∃ n : ℕ, ω ∉ A n := by
      refine ⟨𝒽        (max (max MX MY) 0) + 1, fun ⟨t, ht, hor⟩ => ?_⟩
      have htIcc : t ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨bot_le, ht⟩
      have hx : |X t ω| ≤ MX := hMX ⟨t, htIcc, rfl⟩
      have hy : |Y t ω| ≤ MY := hMY ⟨t, htIcc, rfl⟩
      have hceil : max (max MX MY) 0 ≤ (𝒽        (max (max MX MY) 0) : ℝ) :=
        𝓰           _
      push_cast at hor
      rcases hor with h | h <;> linarith [le_max_left MX MY, le_max_right MX MY, le_max_left (max MX MY) 0]
    let m : ℕ := 𝔗        hex
    have hm_not : ω ∉ A m := 𝓳             hex
    have hvol_le : ∀ k : ℕ, ω ∉ A k →
        volume (scaledPath X Y ω 1 1 + openDisk R) ≤ 𝒜              (4 * ((k : ℝ) + R + 1) ^ 2) := by
      intro k hk
      have hsub : scaledPath X Y ω 1 1 + openDisk R ⊆ openBox ((k : ℝ) + R + 1) ((k : ℝ) + R + 1) := by
        rintro ⟨x, y⟩ ⟨⟨x₁, y₁⟩, ⟨t, ht, hpath⟩, ⟨x₂, y₂⟩, hdisk, hadd⟩
        simp only [one_mul, Prod.mk.injEq] at hpath
        simp only [Prod.mk_add_mk, Prod.mk.injEq] at hadd
        have hnot : ¬ ((k : ℝ) < |X t ω| ∨ (k : ℝ) < |Y t ω|) :=
          fun hor => hk ⟨t, ht.2, hor⟩
        push Not at hnot
        have hdisk_box := openDisk_subset_openBox hR hdisk
        rw [openBox, 𝔑           , 𝔘          , 𝔘          ] at hdisk_box ⊢
        have hx1 := abs_le.mp hnot.1
        have hy1 := abs_le.mp hnot.2
        constructor <;> constructor <;> linarith
      refine (measure_mono hsub).trans ?_
      rw [volume_openBox (by positivity) (by positivity)]
      apply 𝒯                       
      exact le_of_eq (by ring)
    by_cases hm25 : m ≤ 25
    · have hnot25 : ω ∉ A 25 := by
        intro ⟨t, ht, hor⟩
        exact hm_not ⟨t, ht, by
          have : (m : ℝ) ≤ 25 := Nat.cast_le.mpr hm25
          rcases hor with h | h
          · left; norm_num at h; linarith
          · right; norm_num at h; linarith⟩
      calc (volume (scaledPath X Y ω 1 1 + openDisk R)) ^ 2
          ≤ (𝒜              (4 * ((25 : ℕ) + R + 1) ^ 2)) ^ 2 := by
            gcongr; exact hvol_le 25 hnot25
        _ = 𝒜              ((4 * (25 + R + 1) ^ 2) ^ 2) := by
            rw [← 𝓱                  (by positivity)]; norm_num
        _ ≤ _ := le_self_add
    · push Not at hm25
      have hm_prev : ω ∈ Am (m - 1) := subset_toMeasurable P (A (m - 1)) (by
        by_contra hnot
        exact 𝓺            hex (by omega : m - 1 < m) hnot)
      have hm_eq : (m - 1 - 25) + 25 = m - 1 := by omega
      have hterm : 𝒜              ((4 * ((m : ℝ) + R + 1) ^ 2) ^ 2) ≤
          ∑' n : ℕ, (Am (n + 25)).indicator
            (fun _ => 𝒜              ((4 * (((n + 25 : ℕ) : ℝ) + 1 + R + 1) ^ 2) ^ 2)) ω := by
        refine le_trans ?_ (𝕀               (m - 1 - 25))
        rw [hm_eq, 𝒰                    hm_prev]
        have hmcast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
          rw [𝓫            (by omega : 1 ≤ m), 𝔓           ]; ring
        rw [hmcast]
      calc (volume (scaledPath X Y ω 1 1 + openDisk R)) ^ 2
          ≤ (𝒜              (4 * ((m : ℝ) + R + 1) ^ 2)) ^ 2 := by
            gcongr; exact hvol_le m hm_not
        _ = 𝒜              ((4 * ((m : ℝ) + R + 1) ^ 2) ^ 2) := by
            rw [← 𝓱                  (by positivity)]
        _ ≤ _ := hterm.trans le_add_self
  have hP_A : ∀ n : ℕ, P (Am (n + 25)) ≤
      𝒜              (8 * 𝒥        (-(((n + 25 : ℕ) : ℝ) ^ 2) / 256)) := by
    intro n
    rw [measure_toMeasurable]
    have hsub : A (n + 25) ⊆
        {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ ((n + 25 : ℕ) : ℝ) < |X t ω|} ∪
        {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ ((n + 25 : ℕ) : ℝ) < |Y t ω|} := by
      rintro ω ⟨t, ht, hx | hy⟩
      · left; exact ⟨t, ht, hx⟩
      · right; exact ⟨t, ht, hy⟩
    have hcond : 512 * ((1 : ℝ≥0) : ℝ) ≤ (((n + 25 : ℕ) : ℝ)) ^ 2 := by
      have : (25 : ℝ) ≤ (n : ℝ) + 25 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      simp only [𝔦             , mul_one, Nat.cast_add, 𝔭             ]
      nlinarith
    calc P (A (n + 25))
        ≤ P {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ ((n + 25 : ℕ) : ℝ) < |X t ω|} +
          P {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ ((n + 25 : ℕ) : ℝ) < |Y t ω|} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ 𝒜              (4 * 𝒥        (-(((n + 25 : ℕ) : ℝ) ^ 2) / (256 * ((1 : ℝ≥0) : ℝ)))) +
          𝒜              (4 * 𝒥        (-(((n + 25 : ℕ) : ℝ) ^ 2) / (256 * ((1 : ℝ≥0) : ℝ)))) :=
          add_le_add (dyadic_chaining_tail hX zero_lt_one (by positivity) hcond)
            (dyadic_chaining_tail hY zero_lt_one (by positivity) hcond)
      _ = 𝒜              (8 * 𝒥        (-(((n + 25 : ℕ) : ℝ) ^ 2) / 256)) := by
          rw [← 𝓊                  (by positivity) (by positivity)]
          congr 1; simp only [𝔦             , mul_one]; ring
  have hsum_fin : ∑' n : ℕ, 𝒜              ((4 * (((n + 25 : ℕ) : ℝ) + 1 + R + 1) ^ 2) ^ 2) *
      P (Am (n + 25)) < ⊤ := by
    calc ∑' n : ℕ, 𝒜              ((4 * (((n + 25 : ℕ) : ℝ) + 1 + R + 1) ^ 2) ^ 2) * P (Am (n + 25))
        ≤ ∑' n : ℕ, 𝒜              ((4 * (((n + 25 : ℕ) : ℝ) + 1 + R + 1) ^ 2) ^ 2 *
            (8 * 𝒥        (-(((n + 25 : ℕ) : ℝ) ^ 2) / 256))) := by
          refine 𝓮                    fun n => ?_
          rw [𝒻                  (by positivity)]
          gcongr
          exact hP_A n
      _ ≤ ∑' n : ℕ, 𝒜              ((4 * ((n : ℝ) + 1 + R + 1) ^ 2) ^ 2 *
            (8 * 𝒥        (-((n : ℝ) ^ 2) / 256))) := by
          exact 𝔱                                      (f := fun n : ℕ => n + 25)
            (fun a b hab => by dsimp only at hab; omega)
            (fun n => 𝒜              ((4 * ((n : ℝ) + 1 + R + 1) ^ 2) ^ 2 *
              (8 * 𝒥        (-((n : ℝ) ^ 2) / 256))))
      _ < ⊤ := by
          rw [← 𝓸                             (fun n => by positivity) (exp_tail_poly_summable R)]
          exact 𝔈                    
  calc ∫⁻ ω, (volume (scaledPath X Y ω 1 1 + openDisk R)) ^ 2 ∂P
      ≤ ∫⁻ ω, (𝒜              ((4 * (25 + R + 1) ^ 2) ^ 2) +
          ∑' n : ℕ, (Am (n + 25)).indicator
            (fun _ => 𝒜              ((4 * (((n + 25 : ℕ) : ℝ) + 1 + R + 1) ^ 2) ^ 2)) ω) ∂P :=
        lintegral_mono_ae hbound
    _ = 𝒜              ((4 * (25 + R + 1) ^ 2) ^ 2) * P 𝓹        +
          ∫⁻ ω, ∑' n : ℕ, (Am (n + 25)).indicator
            (fun _ => 𝒜              ((4 * (((n + 25 : ℕ) : ℝ) + 1 + R + 1) ^ 2) ^ 2)) ω ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const]
    _ = 𝒜              ((4 * (25 + R + 1) ^ 2) ^ 2) * 1 +
          ∑' n : ℕ, 𝒜              ((4 * (((n + 25 : ℕ) : ℝ) + 1 + R + 1) ^ 2) ^ 2) *
            P (Am (n + 25)) := by
        rw [measure_univ]
        congr 1
        rw [lintegral_tsum (fun n => (measurable_const.indicator (measurableSet_toMeasurable P _)).aemeasurable)]
        congr 1 with n
        rw [lintegral_indicator (measurableSet_toMeasurable P _), setLIntegral_const]
    _ < ⊤ := 𝒾.mpr                  ⟨by simp, hsum_fin⟩

/-! ### Section 4: Joint Measurability and Tonelli for Open Sets -/

lemma scaledPath_add_open_iff_rat {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hXc : Continuous (X · ω)) (hYc : Continuous (Y · ω)) {U : Set Plane} (hU : IsOpen U)
    (z : Plane) :
    z ∈ scaledPath X Y ω 1 1 + U ↔
      ∃ q : {q : ℚ // (0 : ℚ) ≤ q ∧ q ≤ 1},
        (z.1 - X ⟨(q.1 : ℝ), by exact_mod_cast q.2.1⟩ ω,
         z.2 - Y ⟨(q.1 : ℝ), by exact_mod_cast q.2.1⟩ ω) ∈ U := by
  constructor
  · rintro ⟨⟨x₁, y₁⟩, ⟨t, ht, hpath⟩, ⟨x₂, y₂⟩, hu, hadd⟩
    simp only [one_mul, Prod.mk.injEq] at hpath
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hadd
    have hcont : Continuous (fun s : ℝ≥0 => (z.1 - X s ω, z.2 - Y s ω)) := by fun_prop
    have hmem : (z.1 - X t ω, z.2 - Y t ω) ∈ U := by
      have h1 : x₁ + x₂ = z.1 := congrArg Prod.fst hadd
      have h2 : y₁ + y₂ = z.2 := congrArg Prod.snd hadd
      convert hu using 1
      ext <;> simp only [] <;> linarith
    have hopen : IsOpen ((fun s : ℝ≥0 => (z.1 - X s ω, z.2 - Y s ω)) ⁻¹' U) :=
      hU.preimage hcont
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨δ, hδ, hball⟩ := hopen t hmem
    -- Find a rational q in [0, 1] with |q - t| < δ
    have hlo : max (0 : ℝ) ((t : ℝ) - δ / 2) < min (1 : ℝ) ((t : ℝ) + δ / 2) := by
      have ht0 : (0 : ℝ) ≤ t := ht.1
      have ht1 : (t : ℝ) ≤ 1 := ht.2
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (le_max_left _ _).trans hq1.le
    have hq1' : q ≤ 1 := by exact_mod_cast hq2.le.trans (min_le_left _ _)
    refine ⟨⟨q, hq0, hq1'⟩, hball (Metric.mem_ball.mpr ?_)⟩
    have hlo' : (t : ℝ) - δ / 2 < (q : ℝ) := (le_max_right _ _).trans_lt hq1
    have hhi' : (q : ℝ) < (t : ℝ) + δ / 2 := hq2.trans_le (min_le_right _ _)
    have hdist : dist (q : ℝ) (t : ℝ) < δ := by
      rw [𝔏           , abs_lt]
      constructor <;> linarith
    exact hdist
  · rintro ⟨q, hq⟩
    let t : ℝ≥0 := ⟨(q.1 : ℝ), by exact_mod_cast q.2.1⟩
    have ht : t ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨bot_le, by show (q.1 : ℝ) ≤ 1; exact_mod_cast q.2.2⟩
    refine ⟨(X t ω, Y t ω), ⟨t, ht, by simp⟩, (z.1 - X t ω, z.2 - Y t ω), hq, ?_⟩
    ext <;> simp

lemma aemeasurable_volume_open {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P) {U : Set Plane} (hU : IsOpen U) :
    AEMeasurable (fun ω => volume (scaledPath X Y ω 1 1 + U)) P := by
  let Q := {q : ℚ // (0 : ℚ) ≤ q ∧ q ≤ 1}
  let f : Plane × Ω → ℝ≥0∞ := fun p =>
    ⨆ q : Q, (U.indicator (fun _ => (1 : ℝ≥0∞))
      (p.1.1 - X ⟨(q.1 : ℝ), by exact_mod_cast q.2.1⟩ p.2,
       p.1.2 - Y ⟨(q.1 : ℝ), by exact_mod_cast q.2.1⟩ p.2))
  have hf_meas : AEMeasurable f (volume.prod P) := by
    refine AEMeasurable.iSup fun q => ?_
    have hmap : AEMeasurable (fun p : Plane × Ω =>
        (p.1.1 - X ⟨(q.1 : ℝ), by exact_mod_cast q.2.1⟩ p.2,
         p.1.2 - Y ⟨(q.1 : ℝ), by exact_mod_cast q.2.1⟩ p.2)) (volume.prod P) := by
      refine AEMeasurable.prodMk ?_ ?_
      · exact (measurable_fst.comp measurable_fst).aemeasurable.sub
          ((hX.aemeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      · exact (measurable_snd.comp measurable_fst).aemeasurable.sub
          ((hY.aemeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact (measurable_const.indicator hU.measurableSet).comp_aemeasurable hmap
  have heq : (fun ω => volume (scaledPath X Y ω 1 1 + U)) =ᵐ[P]
      (fun ω => ∫⁻ z : Plane, f (z, ω) ∂volume) := by
    filter_upwards [hX.cont, hY.cont] with ω hXc hYc
    have hopen : IsOpen (scaledPath X Y ω 1 1 + U) := hU.add_left
    rw [← lintegral_indicator_one hopen.measurableSet]
    congr 1 with z
    by_cases hz : z ∈ scaledPath X Y ω 1 1 + U
    · rw [𝒰                    hz, Pi.one_apply]
      obtain ⟨q, hq⟩ := (scaledPath_add_open_iff_rat X Y ω hXc hYc hU z).mp hz
      refine le_antisymm ?_ ?_
      · refine le_trans ?_ (le_iSup (fun q : Q => U.indicator (fun _ => (1 : ℝ≥0∞))
          (z.1 - X ⟨(q.1 : ℝ), by exact_mod_cast q.2.1⟩ ω,
           z.2 - Y ⟨(q.1 : ℝ), by exact_mod_cast q.2.1⟩ ω)) q)
        rw [𝒰                    hq]
      · exact iSup_le fun q' => 𝓭                      (fun _ _ => zero_le_one) _
    · rw [𝒱                       hz]
      symm
      refine le_antisymm (iSup_le fun q => ?_) zero_le
      have hnot : (z.1 - X ⟨(q.1 : ℝ), by exact_mod_cast q.2.1⟩ ω,
          z.2 - Y ⟨(q.1 : ℝ), by exact_mod_cast q.2.1⟩ ω) ∉ U :=
        fun hq => hz ((scaledPath_add_open_iff_rat X Y ω hXc hYc hU z).mpr ⟨q, hq⟩)
      rw [𝒱                       hnot]
  exact (hf_meas.lintegral_prod_left').congr heq.symm

lemma integrable_area_openDisk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P) {R : ℝ} (hR : 0 < R) :
    Integrable (fun ω => (volume (scaledPath X Y ω 1 1 + openDisk R)).toReal) P := by
  have hmeas : AEStronglyMeasurable (fun ω => (volume (scaledPath X Y ω 1 1 + openDisk R)).toReal) P :=
    (aemeasurable_volume_open hX hY (isOpen_openDisk R)).ennreal_toReal.aestronglyMeasurable
  have hfin : ∫⁻ ω, volume (scaledPath X Y ω 1 1 + openDisk R) ∂P < ⊤ := by
    have hle : ∀ ω, volume (scaledPath X Y ω 1 1 + openDisk R) ≤
        1 + (volume (scaledPath X Y ω 1 1 + openDisk R)) ^ 2 := by
      intro ω
      rcases le_or_gt (volume (scaledPath X Y ω 1 1 + openDisk R)) 1 with h | h
      · exact h.trans le_self_add
      · have hsq : volume (scaledPath X Y ω 1 1 + openDisk R) ≤
            (volume (scaledPath X Y ω 1 1 + openDisk R)) ^ 2 := by
          rw [sq]
          exact le_mul_of_one_le_right zero_le h.le
        exact hsq.trans le_add_self
    calc ∫⁻ ω, volume (scaledPath X Y ω 1 1 + openDisk R) ∂P
        ≤ ∫⁻ ω, (1 + (volume (scaledPath X Y ω 1 1 + openDisk R)) ^ 2) ∂P :=
          lintegral_mono hle
      _ = 1 * P 𝓹        + ∫⁻ ω, (volume (scaledPath X Y ω 1 1 + openDisk R)) ^ 2 ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const]
      _ < ⊤ := 𝒾.mpr                  ⟨by simp, lintegral_area_sq_lt_top hX hY hR⟩
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hfin
  rw [𝕨                    𝒶                    ]
  exact 𝔷                       

lemma expectedArea_eq_toReal_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P) {U : Set Plane} (hU : IsOpen U)
    {R : ℝ} (hR : 0 < R) (hUR : U ⊆ openDisk R) :
    expectedArea P X Y 1 1 U =
      (∫⁻ ω, volume (scaledPath X Y ω 1 1 + U) ∂P).toReal := by
  unfold expectedArea
  have hmeas := aemeasurable_volume_open hX hY hU
  have hfin : ∀ᵐ ω ∂P, volume (scaledPath X Y ω 1 1 + U) ≠ ⊤ := by
    have hlt := (integrable_area_openDisk hX hY hR)
    have hsq := lintegral_area_sq_lt_top hX hY hR
    have hae_fin : ∀ᵐ ω ∂P, (volume (scaledPath X Y ω 1 1 + openDisk R)) ^ 2 ≠ ⊤ :=
      ae_lt_top' ((aemeasurable_volume_open hX hY (isOpen_openDisk R)).pow_const 2) hsq.ne |>.mono
        fun ω h => h.ne
    filter_upwards [hae_fin] with ω hω
    intro htop
    apply hω
    have hle : volume (scaledPath X Y ω 1 1 + U) ≤ volume (scaledPath X Y ω 1 1 + openDisk R) :=
      measure_mono (𝒪                       hUR)
    rw [htop, top_le_iff] at hle
    rw [hle]
    simp
  exact integral_toReal hmeas (hfin.mono fun ω h => lt_top_iff_ne_top.mpr h)

lemma lintegral_volume_finset_open_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    {M : ℕ} (t : Fin M → ℝ≥0) {U : Set Plane} (hU : IsOpen U) :
    ∫⁻ ω, volume (⋃ k : Fin M, (fun z : Plane => z + (X (t k) ω, Y (t k) ω)) '' U) ∂P =
      ∫⁻ z : Plane, P {ω | ∃ k : Fin M, (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ U} ∂volume := by
  let f : Plane × Ω → ℝ≥0∞ := fun p =>
    ⨆ k : Fin M, U.indicator (fun _ => (1 : ℝ≥0∞))
      (p.1.1 - X (t k) p.2, p.1.2 - Y (t k) p.2)
  have hf_meas : AEMeasurable f (volume.prod P) := by
    refine AEMeasurable.iSup fun k => ?_
    have hmap : AEMeasurable (fun p : Plane × Ω =>
        (p.1.1 - X (t k) p.2, p.1.2 - Y (t k) p.2)) (volume.prod P) := by
      refine AEMeasurable.prodMk ?_ ?_
      · exact (measurable_fst.comp measurable_fst).aemeasurable.sub
          ((hX.aemeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      · exact (measurable_snd.comp measurable_fst).aemeasurable.sub
          ((hY.aemeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact (measurable_const.indicator hU.measurableSet).comp_aemeasurable hmap
  have h1 : ∀ ω, volume (⋃ k : Fin M, (fun z : Plane => z + (X (t k) ω, Y (t k) ω)) '' U) =
      ∫⁻ z : Plane, f (z, ω) ∂volume := by
    intro ω
    have hopen : IsOpen (⋃ k : Fin M, (fun z : Plane => z + (X (t k) ω, Y (t k) ω)) '' U) :=
      isOpen_iUnion fun k => (Homeomorph.addRight _).isOpenMap U hU
    rw [← lintegral_indicator_one hopen.measurableSet]
    congr 1 with z
    by_cases hz : z ∈ ⋃ k : Fin M, (fun z : Plane => z + (X (t k) ω, Y (t k) ω)) '' U
    · rw [𝒰                    hz, Pi.one_apply]
      obtain ⟨k, u, hu, hzu⟩ := 𝒬.mp              hz
      have hsub : (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ U := by
        convert hu using 1
        cases u
        have h1 : _ = z.1 := congrArg Prod.fst hzu
        have h2 : _ = z.2 := congrArg Prod.snd hzu
        simp only [Prod.fst_add, Prod.snd_add] at h1 h2
        ext <;> simp only [] <;> linarith
      refine le_antisymm ?_ ?_
      · refine le_trans ?_ (le_iSup (fun k : Fin M => U.indicator (fun _ => (1 : ℝ≥0∞))
          (z.1 - X (t k) ω, z.2 - Y (t k) ω)) k)
        rw [𝒰                    hsub]
      · exact iSup_le fun k' => 𝓭                      (fun _ _ => zero_le_one) _
    · rw [𝒱                       hz]
      symm
      refine le_antisymm (iSup_le fun k => ?_) zero_le
      have hnot : (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∉ U := by
        intro hmem
        apply hz
        refine 𝒬.mpr              ⟨k, (z.1 - X (t k) ω, z.2 - Y (t k) ω), hmem, ?_⟩
        ext <;> simp
      rw [𝒱                       hnot]
  have h2 : ∀ z : Plane, P {ω | ∃ k : Fin M, (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ U} =
      ∫⁻ ω, f (z, ω) ∂P := by
    intro z
    have hmeas_set : NullMeasurableSet {ω | ∃ k : Fin M, (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ U} P := by
      have heq : {ω | ∃ k : Fin M, (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ U} =
          ⋃ k : Fin M, (fun ω => (z.1 - X (t k) ω, z.2 - Y (t k) ω)) ⁻¹' U := by
        ext ω; simp
      rw [heq]
      refine NullMeasurableSet.iUnion fun k => ?_
      have hm : AEMeasurable (fun ω => (z.1 - X (t k) ω, z.2 - Y (t k) ω)) P :=
        AEMeasurable.prodMk (aemeasurable_const.sub (hX.aemeasurable _))
          (aemeasurable_const.sub (hY.aemeasurable _))
      exact hm.nullMeasurable hU.measurableSet
    rw [← lintegral_indicator_one₀ hmeas_set]
    congr 1 with ω
    by_cases hω : ω ∈ {ω | ∃ k : Fin M, (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ U}
    · rw [𝒰                    hω, Pi.one_apply]
      obtain ⟨k, hk⟩ := hω
      refine le_antisymm ?_ ?_
      · refine le_trans ?_ (le_iSup (fun k : Fin M => U.indicator (fun _ => (1 : ℝ≥0∞))
          (z.1 - X (t k) ω, z.2 - Y (t k) ω)) k)
        rw [𝒰                    hk]
      · exact iSup_le fun k' => 𝓭                      (fun _ _ => zero_le_one) _
    · rw [𝒱                       hω]
      symm
      refine le_antisymm (iSup_le fun k => ?_) zero_le
      rw [𝒱                       (fun hk => hω ⟨k, hk⟩)]
  simp_rw [h1, h2]
  rw [← lintegral_prod_symm f hf_meas, lintegral_prod f hf_meas]

/-! ### Section 5: 2D Weak Markov and Discrete First-Hit Inequalities -/

lemma measure_map_prod_swap_four {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite ν₁] [SigmaFinite ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map
        (fun p : (α₁ × α₂) × (β₁ × β₂) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  let sw : (α₁ × α₂) × (β₁ × β₂) → (α₁ × β₁) × (α₂ × β₂) :=
    fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hsw : Measurable sw := by fun_prop
  symm
  refine Measure.prod_eq fun S T hS hT => ?_
  rw [Measure.map_apply hsw (hS.prod hT), ← lintegral_indicator_one (hsw (hS.prod hT))]
  rw [lintegral_prod _ (measurable_one.indicator (hsw (hS.prod hT))).aemeasurable]
  rw [lintegral_prod _ ((measurable_one.indicator (hsw (hS.prod hT))).lintegral_prod_right').aemeasurable]
  have hinner : ∀ (a₁ : α₁) (a₂ : α₂),
      ∫⁻ b, (sw ⁻¹' (S ×ˢ T)).indicator (1 : ((α₁ × α₂) × (β₁ × β₂)) → ℝ≥0∞) ((a₁, a₂), b) ∂(ν₁.prod ν₂) =
      ∫⁻ b₁, S.indicator 1 (a₁, b₁) * (∫⁻ b₂, T.indicator 1 (a₂, b₂) ∂ν₂) ∂ν₁ := by
    intro a₁ a₂
    have hm : Measurable (fun b : β₁ × β₂ =>
        (sw ⁻¹' (S ×ˢ T)).indicator (1 : ((α₁ × α₂) × (β₁ × β₂)) → ℝ≥0∞) ((a₁, a₂), b)) :=
      (measurable_one.indicator (hsw (hS.prod hT))).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm.aemeasurable]
    congr 1 with b₁
    have hmT : Measurable (fun b₂ : β₂ => T.indicator (1 : (α₂ × β₂) → ℝ≥0∞) (a₂, b₂)) :=
      (measurable_one.indicator hT).comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_const_mul _ hmT]
    congr 1 with b₂
    by_cases h1 : (a₁, b₁) ∈ S <;> by_cases h2 : (a₂, b₂) ∈ T <;>
      simp [sw, Set.indicator, h1, h2]
  have hstep1 : ∫⁻ a₁, ∫⁻ a₂, ∫⁻ b, (sw ⁻¹' (S ×ˢ T)).indicator (1 : ((α₁ × α₂) × (β₁ × β₂)) → ℝ≥0∞) ((a₁, a₂), b) ∂(ν₁.prod ν₂) ∂μ₂ ∂μ₁ =
      ∫⁻ a₁, ∫⁻ a₂, ∫⁻ b₁, S.indicator 1 (a₁, b₁) * (∫⁻ b₂, T.indicator 1 (a₂, b₂) ∂ν₂) ∂ν₁ ∂μ₂ ∂μ₁ := by
    congr 1 with a₁
    congr 1 with a₂
    exact hinner a₁ a₂
  rw [hstep1]
  have houter : ∀ a₁ : α₁,
      ∫⁻ a₂, ∫⁻ b₁, S.indicator 1 (a₁, b₁) * (∫⁻ b₂, T.indicator 1 (a₂, b₂) ∂ν₂) ∂ν₁ ∂μ₂ =
      (∫⁻ b₁, S.indicator 1 (a₁, b₁) ∂ν₁) * (∫⁻ a₂, ∫⁻ b₂, T.indicator 1 (a₂, b₂) ∂ν₂ ∂μ₂) := by
    intro a₁
    have hmul : ∀ a₂ : α₂,
        ∫⁻ b₁, S.indicator 1 (a₁, b₁) * (∫⁻ b₂, T.indicator 1 (a₂, b₂) ∂ν₂) ∂ν₁ =
        (∫⁻ b₁, S.indicator 1 (a₁, b₁) ∂ν₁) * (∫⁻ b₂, T.indicator 1 (a₂, b₂) ∂ν₂) := by
      intro a₂
      exact lintegral_mul_const _ ((measurable_one.indicator hS).comp (measurable_const.prodMk measurable_id))
    simp_rw [hmul]
    rw [lintegral_const_mul _ ((measurable_one.indicator hT).lintegral_prod_right')]
  simp_rw [houter]
  rw [lintegral_mul_const _ ((measurable_one.indicator hS).lintegral_prod_right')]
  rw [← lintegral_prod _ (measurable_one.indicator hS).aemeasurable,
    ← lintegral_prod _ (measurable_one.indicator hT).aemeasurable,
    lintegral_indicator_one hS, lintegral_indicator_one hT]

lemma indepFun_prod_swap {Ω α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A₁ : Ω → α₁} {A₂ : Ω → α₂} {B₁ : Ω → β₁} {B₂ : Ω → β₂}
    (hA₁ : AEMeasurable A₁ P) (hA₂ : AEMeasurable A₂ P)
    (hB₁ : AEMeasurable B₁ P) (hB₂ : AEMeasurable B₂ P)
    (hAB : IndepFun (fun ω => (A₁ ω, A₂ ω)) (fun ω => (B₁ ω, B₂ ω)) P)
    (hA : IndepFun A₁ A₂ P) (hB : IndepFun B₁ B₂ P) :
    IndepFun (fun ω => (A₁ ω, B₁ ω)) (fun ω => (A₂ ω, B₂ ω)) P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hA₁.prodMk hB₁) (hA₂.prodMk hB₂)]
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map (hA₁.prodMk hA₂) (hB₁.prodMk hB₂)).mp hAB
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map hA₁ hA₂).mp hA
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map hB₁ hB₂).mp hB
  have hA1B1 : P.map (fun ω => (A₁ ω, B₁ ω)) = (P.map A₁).prod (P.map B₁) := by
    have := hAB.comp measurable_fst measurable_fst
    exact (indepFun_iff_map_prod_eq_prod_map_map hA₁ hB₁).mp this
  have hA2B2 : P.map (fun ω => (A₂ ω, B₂ ω)) = (P.map A₂).prod (P.map B₂) := by
    have := hAB.comp measurable_snd measurable_snd
    exact (indepFun_iff_map_prod_eq_prod_map_map hA₂ hB₂).mp this
  let sw : (α₁ × α₂) × (β₁ × β₂) → (α₁ × β₁) × (α₂ × β₂) :=
    fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hsw : Measurable sw := by fun_prop
  have hcomp : P.map (fun ω => ((A₁ ω, B₁ ω), (A₂ ω, B₂ ω))) =
      (P.map (fun ω => ((A₁ ω, A₂ ω), (B₁ ω, B₂ ω)))).map sw := by
    rw [AEMeasurable.map_map_of_aemeasurable hsw.aemeasurable ((hA₁.prodMk hA₂).prodMk (hB₁.prodMk hB₂))]
    rfl
  rw [hcomp, h1, h2, h3, hA1B1, hA2B2]
  have : IsProbabilityMeasure (P.map A₁) := Measure.isProbabilityMeasure_map hA₁
  have : IsProbabilityMeasure (P.map A₂) := Measure.isProbabilityMeasure_map hA₂
  have : IsProbabilityMeasure (P.map B₁) := Measure.isProbabilityMeasure_map hB₁
  have : IsProbabilityMeasure (P.map B₂) := Measure.isProbabilityMeasure_map hB₂
  exact measure_map_prod_swap_four (P.map A₁) (P.map A₂) (P.map B₁) (P.map B₂)

lemma indepFun_past_increment_2d {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {k : ℕ} (t : Fin (k + 1) → ℝ≥0) {t₀ s : ℝ≥0} (ht : ∀ i, t i ≤ t₀) :
    IndepFun (fun ω => (fun i : Fin (k + 1) => (X (t i) ω, Y (t i) ω)))
      (fun ω => (X (t₀ + s) ω - X t₀ ω, Y (t₀ + s) ω - Y t₀ ω)) P := by
  let A₁ : Ω → (Fin (k + 1) → ℝ) := fun ω i => X (t i) ω
  let A₂ : Ω → ℝ := fun ω => X (t₀ + s) ω - X t₀ ω
  let B₁ : Ω → (Fin (k + 1) → ℝ) := fun ω i => Y (t i) ω
  let B₂ : Ω → ℝ := fun ω => Y (t₀ + s) ω - Y t₀ ω
  have hA₁ : AEMeasurable A₁ P := aemeasurable_pi_lambda _ fun i => hX.aemeasurable (t i)
  have hA₂ : AEMeasurable A₂ P := (hX.aemeasurable _).sub (hX.aemeasurable _)
  have hB₁ : AEMeasurable B₁ P := aemeasurable_pi_lambda _ fun i => hY.aemeasurable (t i)
  have hB₂ : AEMeasurable B₂ P := (hY.aemeasurable _).sub (hY.aemeasurable _)
  have hA : IndepFun A₁ A₂ P := by
    have hshift := (hX.toIsPreBrownianReal.indepFun_shift t₀).symm
    exact hshift.comp (measurable_pi_lambda (fun (f : Set.Iic t₀ → ℝ) i => f ⟨t i, ht i⟩)
      fun i => measurable_pi_apply (⟨t i, ht i⟩ : Set.Iic t₀)) (measurable_pi_apply s)
  have hB : IndepFun B₁ B₂ P := by
    have hshift := (hY.toIsPreBrownianReal.indepFun_shift t₀).symm
    exact hshift.comp (measurable_pi_lambda (fun (f : Set.Iic t₀ → ℝ) i => f ⟨t i, ht i⟩)
      fun i => measurable_pi_apply (⟨t i, ht i⟩ : Set.Iic t₀)) (measurable_pi_apply s)
  have hAB : IndepFun (fun ω => (A₁ ω, A₂ ω)) (fun ω => (B₁ ω, B₂ ω)) P := by
    let ψ : (ℝ≥0 → ℝ) → (Fin (k + 1) → ℝ) × ℝ :=
      fun f => (fun i => f (t i), f (t₀ + s) - f t₀)
    have hψ : Measurable ψ := Measurable.prodMk
      (measurable_pi_lambda _ fun i => measurable_pi_apply (t i))
      ((measurable_pi_apply (t₀ + s)).sub (measurable_pi_apply t₀))
    exact hXY.comp hψ hψ
  have hind := indepFun_prod_swap hA₁ hA₂ hB₁ hB₂ hAB hA hB
  let zip : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) → (Fin (k + 1) → Plane) :=
    fun p i => (p.1 i, p.2 i)
  have hzip : Measurable zip :=
    measurable_pi_lambda _ fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  exact hind.comp hzip measurable_id

lemma map_increment_2d {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    (t₀ s : ℝ≥0) :
    P.map (fun ω => (X (t₀ + s) ω - X t₀ ω, Y (t₀ + s) ω - Y t₀ ω)) =
      (gaussianReal 0 s).prod (gaussianReal 0 s) := by
  have hlawX : HasLaw (fun ω => X (t₀ + s) ω - X t₀ ω) (gaussianReal 0 s) P :=
    (hX.toIsPreBrownianReal.shift t₀).hasLaw_eval s
  have hlawY : HasLaw (fun ω => Y (t₀ + s) ω - Y t₀ ω) (gaussianReal 0 s) P :=
    (hY.toIsPreBrownianReal.shift t₀).hasLaw_eval s
  have hind : IndepFun (fun ω => X (t₀ + s) ω - X t₀ ω) (fun ω => Y (t₀ + s) ω - Y t₀ ω) P := by
    let ψ : (ℝ≥0 → ℝ) → ℝ := fun f => f (t₀ + s) - f t₀
    have hψ : Measurable ψ := (measurable_pi_apply (t₀ + s)).sub (measurable_pi_apply t₀)
    exact hXY.comp hψ hψ
  rw [(indepFun_iff_map_prod_eq_prod_map_map hlawX.aemeasurable hlawY.aemeasurable).mp hind,
    hlawX.map_eq, hlawY.map_eq]

lemma first_hit_step_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {N : ℕ} (hN : 0 < N) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (z : Plane) {k m : ℕ} (hkm : k < m) :
    let t : ℕ → ℝ≥0 := fun i => ⟨(i : ℝ) / N, by positivity⟩
    let Q := openBox δ₁ δ₂
    let H : ℕ → Set Ω := fun i => {ω | (z.1 - X (t i) ω, z.2 - Y (t i) ω) ∈ Q}
    let F : ℕ → Set Ω := fun i => H i \ ⋃ (j : Fin i), H j.1
    P (F k ∩ H m) ≤ P (F k) *
      (𝒜              (min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * ((m - k : ℕ) : ℝ) / N))) *
       𝒜              (min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * ((m - k : ℕ) : ℝ) / N)))) := by
  classical
  intro t Q H F
  let G : Ω → (Fin (k + 1) → Plane) := fun ω i => (X (t i.1) ω, Y (t i.1) ω)
  let s : ℝ≥0 := ⟨((m - k : ℕ) : ℝ) / N, by positivity⟩
  have hts : t k + s = t m := by
    ext
    show (k : ℝ) / N + ((m - k : ℕ) : ℝ) / N = (m : ℝ) / N
    rw [𝓫            hkm.le]
    ring
  have hs0 : s ≠ 0 := by
    intro h0
    have : ((m - k : ℕ) : ℝ) / N = 0 := congrArg 𝔀             h0
    have hpos : (0 : ℝ) < ((m - k : ℕ) : ℝ) / N := by
      have : 0 < m - k := by omega
      positivity
    linarith
  let Δ : Ω → Plane := fun ω => (X (t k + s) ω - X (t k) ω, Y (t k + s) ω - Y (t k) ω)
  have hG_meas : AEMeasurable G P :=
    aemeasurable_pi_lambda _ fun i => (hX.aemeasurable _).prodMk (hY.aemeasurable _)
  have hΔ_meas : AEMeasurable Δ P :=
    ((hX.aemeasurable _).sub (hX.aemeasurable _)).prodMk
      ((hY.aemeasurable _).sub (hY.aemeasurable _))
  have hind : IndepFun G Δ P :=
    indepFun_past_increment_2d hX hY hXY (fun i : Fin (k + 1) => t i.1) fun i => by
      show (i.1 : ℝ) / N ≤ (k : ℝ) / N
      have : i.1 ≤ k := 𝓻                 i.2
      gcongr
  let Sk : Set (Fin (k + 1) → Plane) :=
    {u | (z.1 - (u (Fin.last k)).1, z.2 - (u (Fin.last k)).2) ∈ Q ∧
      ∀ j : Fin k, (z.1 - (u j.castSucc).1, z.2 - (u j.castSucc).2) ∉ Q}
  have hSk_meas : MeasurableSet Sk := by
    have hQ : MeasurableSet Q := (isOpen_openBox δ₁ δ₂).measurableSet
    have hSk_eq : Sk = {u | (z.1 - (u (Fin.last k)).1, z.2 - (u (Fin.last k)).2) ∈ Q} ∩
        ⋂ j : Fin k, {u | (z.1 - (u j.castSucc).1, z.2 - (u j.castSucc).2) ∉ Q} := by
      ext u; simp [Sk]
    rw [hSk_eq]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun j => ?_)
    · exact hQ.preimage (Measurable.prodMk
        (measurable_const.sub (measurable_fst.comp (measurable_pi_apply _)))
        (measurable_const.sub (measurable_snd.comp (measurable_pi_apply _))))
    · exact (hQ.preimage (Measurable.prodMk
        (measurable_const.sub (measurable_fst.comp (measurable_pi_apply _)))
        (measurable_const.sub (measurable_snd.comp (measurable_pi_apply _))))).compl
  let E : Set ((Fin (k + 1) → Plane) × Plane) :=
    {p | p.1 ∈ Sk ∧ (z.1 - ((p.1 (Fin.last k)).1 + p.2.1),
      z.2 - ((p.1 (Fin.last k)).2 + p.2.2)) ∈ Q}
  have hE_meas : MeasurableSet E := by
    have hQ : MeasurableSet Q := (isOpen_openBox δ₁ δ₂).measurableSet
    refine (hSk_meas.preimage measurable_fst).inter ?_
    exact hQ.preimage (Measurable.prodMk
      (measurable_const.sub ((measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp measurable_fst)).add
        (measurable_fst.comp measurable_snd)))
      (measurable_const.sub ((measurable_snd.comp ((measurable_pi_apply (Fin.last k)).comp measurable_fst)).add
        (measurable_snd.comp measurable_snd))))
  have hFk_eq : F k = G ⁻¹' Sk := by
    ext ω
    simp only [F, H, G, Sk, 𝓐            , 𝒬             , not_exists, 𝓉               ,
      𝓁                , Fin.val_last, Fin.val_castSucc]
  have hFkHm_eq : F k ∩ H m = (fun ω => (G ω, Δ ω)) ⁻¹' E := by
    ext ω
    simp only [𝔣                , hFk_eq, 𝓉               , E, 𝓁                , H, G, Δ,
      Fin.val_last, hts, add_sub_cancel]
  rw [hFkHm_eq, hFk_eq,
    ← Measure.map_apply_of_aemeasurable (hG_meas.prodMk hΔ_meas) hE_meas,
    ← Measure.map_apply_of_aemeasurable hG_meas hSk_meas,
    (indepFun_iff_map_prod_eq_prod_map_map hG_meas hΔ_meas).mp hind,
    map_increment_2d hX hY hXY (t k) s]
  have : IsProbabilityMeasure (P.map G) := Measure.isProbabilityMeasure_map hG_meas
  rw [Measure.prod_apply hE_meas]
  let B : ℝ≥0∞ :=
    𝒜              (min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * ((m - k : ℕ) : ℝ) / N))) *
    𝒜              (min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * ((m - k : ℕ) : ℝ) / N)))
  have hslice : ∀ u : Fin (k + 1) → Plane,
      ((gaussianReal 0 s).prod (gaussianReal 0 s)) (Prod.mk u ⁻¹' E) ≤ Sk.indicator (fun _ => B) u := by
    intro u
    by_cases hu : u ∈ Sk
    · rw [𝒰                    hu]
      have hpre : Prod.mk u ⁻¹' E =
          Set.Ioo ((z.1 - (u (Fin.last k)).1) - δ₁) ((z.1 - (u (Fin.last k)).1) + δ₁) ×ˢ
          Set.Ioo ((z.2 - (u (Fin.last k)).2) - δ₂) ((z.2 - (u (Fin.last k)).2) + δ₂) := by
        ext ⟨v₁, v₂⟩
        simp only [𝓉               , E, 𝓁                , hu, true_and, Q, openBox,
          𝔑           , 𝔘          ]
        constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rw [hpre, Measure.prod_prod]
      have hs_eq : 2 * Real.pi * (s : ℝ) = 2 * Real.pi * ((m - k : ℕ) : ℝ) / N := by
        show 2 * Real.pi * (((m - k : ℕ) : ℝ) / N) = 2 * Real.pi * ((m - k : ℕ) : ℝ) / N
        ring
      have h1 := gaussianReal_Ioo_shift_le_const s hs0 (z.1 - (u (Fin.last k)).1) δ₁ hδ₁
      have h2 := gaussianReal_Ioo_shift_le_const s hs0 (z.2 - (u (Fin.last k)).2) δ₂ hδ₂
      rw [hs_eq] at h1 h2
      exact mul_le_mul' h1 h2
    · rw [𝒱                       hu]
      have hpre : Prod.mk u ⁻¹' E = ∅ := by
        ext v; simp [E, hu]
      rw [hpre, measure_empty]
  calc ∫⁻ u, ((gaussianReal 0 s).prod (gaussianReal 0 s)) (Prod.mk u ⁻¹' E) ∂(P.map G)
      ≤ ∫⁻ u, Sk.indicator (fun _ => B) u ∂(P.map G) := lintegral_mono hslice
    _ = B * (P.map G) Sk := by rw [lintegral_indicator hSk_meas, setLIntegral_const]
    _ = (P.map G) Sk * B := mul_comm _ _

set_option maxHeartbeats 800000 in
lemma discrete_first_hit_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {N : ℕ} (hN : 0 < N) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    let t : Fin (N + 1) → ℝ≥0 := fun i => ⟨(i.1 : ℝ) / N, by positivity⟩
    let Q := openBox δ₁ δ₂
    ((N + 1 : ℕ) : ℝ≥0∞) * volume Q ≤
      (∫⁻ z : Plane, P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ Q} ∂volume) *
      (1 + ∑ j ∈ 𝒦          1 N,
        𝒜              (min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N))) *
        𝒜              (min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)))) := by
  classical
  intro t Q
  let C : ℝ≥0∞ := 1 + ∑ j ∈ 𝒦          1 N,
    𝒜              (min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N))) *
    𝒜              (min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)))
  have hpoint : ∀ z : Plane,
      ∑ m : Fin (N + 1), P {ω | (z.1 - X (t m) ω, z.2 - Y (t m) ω) ∈ Q} ≤
        P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ Q} * C := by
    intro z
    let t' : ℕ → ℝ≥0 := fun i => ⟨(i : ℝ) / N, by positivity⟩
    let H : ℕ → Set Ω := fun i => {ω | (z.1 - X (t' i) ω, z.2 - Y (t' i) ω) ∈ Q}
    let F : ℕ → Set Ω := fun i => H i \ ⋃ (j : Fin i), H j.1
    have hdisj : Pairwise (fun i j : Fin (N + 1) => Disjoint (F i.1) (F j.1)) := by
      intro i j hij
      rw [𝔤                ]
      intro ω hωi hωj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · exact (𝓐             _).mp hωj |>.2 (𝒬.mpr              ⟨⟨i.1, hlt⟩, hωi.1⟩)
      · exact (𝓐             _).mp hωi |>.2 (𝒬.mpr              ⟨⟨j.1, hlt⟩, hωj.1⟩)
    have hF_meas : ∀ i : Fin (N + 1), NullMeasurableSet (F i.1) P := by
      intro i
      have hH_meas : ∀ r : ℕ, NullMeasurableSet (H r) P := fun r =>
        (((aemeasurable_const.sub (hX.aemeasurable _)).prodMk
          (aemeasurable_const.sub (hY.aemeasurable _))).nullMeasurable
          (isOpen_openBox δ₁ δ₂).measurableSet)
      exact (hH_meas i.1).diff (NullMeasurableSet.iUnion fun j => hH_meas j.1)
    have hunion : {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ Q} =
        ⋃ k : Fin (N + 1), F k.1 := by
      ext ω
      constructor
      · rintro ⟨k, hk⟩
        have hex : ∃ n : ℕ, ω ∈ H n := ⟨k.1, hk⟩
        let m := 𝔗        hex
        have hm_le : m ≤ k.1 := 𝔊             hex hk
        refine 𝒬.mpr              ⟨⟨m, 𝓴                  hm_le k.2⟩, 𝓳             hex, ?_⟩
        simp only [𝒬             , not_exists]
        exact fun j => 𝓺            hex j.2
      · rintro ⟨_, ⟨k, rfl⟩, hk⟩
        exact ⟨k, hk.1⟩
    have hP_union : P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ Q} =
        ∑ k : Fin (N + 1), P (F k.1) := by
      rw [hunion, measure_iUnion₀ (fun i j hij => (hdisj hij).aedisjoint) hF_meas, tsum_fintype]
    have hHm_sub : ∀ m : Fin (N + 1), H m.1 ⊆ ⋃ k ∈ 𝒵.filter           (fun k : Fin (N + 1) => k.1 ≤ m.1), (F k.1 ∩ H m.1) := by
      intro m ω hω
      have hex : ∃ n : ℕ, ω ∈ H n := ⟨m.1, hω⟩
      let k := 𝔗        hex
      have hk_le : k ≤ m.1 := 𝔊             hex hω
      refine Set.mem_iUnion₂.mpr ⟨⟨k, 𝓴                  hk_le m.2⟩,
        𝒿.mpr                 ⟨𝓅               _, hk_le⟩, ⟨𝓳             hex, ?_⟩, hω⟩
      simp only [𝒬             , not_exists]
      exact fun j => 𝓺            hex j.2
    calc ∑ m : Fin (N + 1), P (H m.1)
        ≤ ∑ m : Fin (N + 1), ∑ k ∈ 𝒵.filter           (fun k : Fin (N + 1) => k.1 ≤ m.1), P (F k.1 ∩ H m.1) := by
          refine 𝒴                 fun m _ => ?_
          exact (measure_mono (hHm_sub m)).trans (measure_biUnion_finset_le _ _)
      _ = ∑ k : Fin (N + 1), ∑ m ∈ 𝒵.filter           (fun m : Fin (N + 1) => k.1 ≤ m.1), P (F k.1 ∩ H m.1) := by
          simp_rw [𝔛                ]
          exact 𝔢              
      _ ≤ ∑ k : Fin (N + 1), P (F k.1) * C := by
          refine 𝒴                 fun k _ => ?_
          have hsplit : ∑ m ∈ 𝒵.filter           (fun m : Fin (N + 1) => k.1 ≤ m.1), P (F k.1 ∩ H m.1) =
              P (F k.1 ∩ H k.1) + ∑ m ∈ 𝒵.filter           (fun m : Fin (N + 1) => k.1 < m.1), P (F k.1 ∩ H m.1) := by
            have h1 : 𝒵.filter           (fun m : Fin (N + 1) => k.1 ≤ m.1) =
                insert k (𝒵.filter           (fun m : Fin (N + 1) => k.1 < m.1)) := by
              ext m; simp only [𝒿                , 𝓅              , true_and, 𝓜                ]
              constructor
              · intro hle
                rcases eq_or_lt_of_le hle with h | h
                · left; exact Fin.ext h.symm
                · right; exact h
              · rintro (rfl | hlt)
                · exact le_rfl
                · exact hlt.le
            rw [h1, 𝓛                 (by simp)]
          rw [hsplit]
          have hdiag : P (F k.1 ∩ H k.1) ≤ P (F k.1) * 1 := by
            rw [mul_one]; exact measure_mono 𝓯                    
          have hoff : ∑ m ∈ 𝒵.filter           (fun m : Fin (N + 1) => k.1 < m.1), P (F k.1 ∩ H m.1) ≤
              P (F k.1) * ∑ j ∈ 𝒦          1 N,
                𝒜              (min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N))) *
                𝒜              (min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N))) := by
            calc ∑ m ∈ 𝒵.filter           (fun m : Fin (N + 1) => k.1 < m.1), P (F k.1 ∩ H m.1)
                ≤ ∑ m ∈ 𝒵.filter           (fun m : Fin (N + 1) => k.1 < m.1),
                    P (F k.1) * (𝒜              (min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * ((m.1 - k.1 : ℕ) : ℝ) / N))) *
                      𝒜              (min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * ((m.1 - k.1 : ℕ) : ℝ) / N)))) := by
                  refine 𝒴                 fun m hm => ?_
                  simp only [𝒿                , 𝓅              , true_and] at hm
                  exact first_hit_step_upper hX hY hXY hN hδ₁ hδ₂ z hm
              _ = P (F k.1) * ∑ m ∈ 𝒵.filter           (fun m : Fin (N + 1) => k.1 < m.1),
                    (𝒜              (min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * ((m.1 - k.1 : ℕ) : ℝ) / N))) *
                      𝒜              (min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * ((m.1 - k.1 : ℕ) : ℝ) / N)))) := by
                  rw [← 𝓍             ]
              _ ≤ P (F k.1) * ∑ j ∈ 𝒦          1 N,
                    (𝒜              (min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N))) *
                      𝒜              (min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)))) := by
                  gcongr
                  calc ∑ m ∈ 𝒵.filter           (fun m : Fin (N + 1) => k.1 < m.1),
                        (𝒜              (min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * ((m.1 - k.1 : ℕ) : ℝ) / N))) *
                          𝒜              (min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * ((m.1 - k.1 : ℕ) : ℝ) / N))))
                      = ∑ j ∈ (𝒵.filter           (fun m : Fin (N + 1) => k.1 < m.1)).image (fun m : Fin (N + 1) => m.1 - k.1),
                        (𝒜              (min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N))) *
                          𝒜              (min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)))) := by
                        symm
                        refine 𝕌                fun m₁ hm₁ m₂ hm₂ heq => ?_
                        simp only [𝓚             , 𝒿                , 𝓅              , true_and] at hm₁ hm₂
                        exact Fin.ext (by omega)
                    _ ≤ ∑ j ∈ 𝒦          1 N, _ := by
                        refine 𝓽                           fun j hj => ?_
                        simp only [𝕏               , 𝒿                , 𝓅              , true_and] at hj
                        rcases hj with ⟨m, hm, rfl⟩
                        simp only [𝒲             ]
                        omega
          calc P (F k.1 ∩ H k.1) + ∑ m ∈ 𝒵.filter           (fun m : Fin (N + 1) => k.1 < m.1), P (F k.1 ∩ H m.1)
              ≤ P (F k.1) * 1 + P (F k.1) * ∑ j ∈ 𝒦          1 N, _ := add_le_add hdiag hoff
            _ = P (F k.1) * C := by rw [← mul_add]
      _ = P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ Q} * C := by
          rw [← 𝓿             , hP_union]
  -- Now integrate hpoint over z : Plane!
  have hlhs : ∫⁻ z : Plane, ∑ m : Fin (N + 1), P {ω | (z.1 - X (t m) ω, z.2 - Y (t m) ω) ∈ Q} ∂volume =
      ((N + 1 : ℕ) : ℝ≥0∞) * volume Q := by
    have hmeas_m : ∀ m : Fin (N + 1), AEMeasurable (fun z : Plane => P {ω | (z.1 - X (t m) ω, z.2 - Y (t m) ω) ∈ Q}) volume := by
      intro m
      have hm := lintegral_volume_finset_open_eq hX hY (fun _ : Fin 1 => t m) (isOpen_openBox δ₁ δ₂)
      let f : Plane × Ω → ℝ≥0∞ := fun p => Q.indicator 1 (p.1.1 - X (t m) p.2, p.1.2 - Y (t m) p.2)
      have hf : AEMeasurable f (volume.prod P) :=
        (measurable_const.indicator (isOpen_openBox δ₁ δ₂).measurableSet).comp_aemeasurable
          (((measurable_fst.comp measurable_fst).aemeasurable.sub
              ((hX.aemeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).prodMk
           ((measurable_snd.comp measurable_fst).aemeasurable.sub
              ((hY.aemeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
      have heq : (fun z : Plane => P {ω | (z.1 - X (t m) ω, z.2 - Y (t m) ω) ∈ Q}) =
          fun z => ∫⁻ ω, f (z, ω) ∂P := by
        ext z
        have hns : NullMeasurableSet {ω | (z.1 - X (t m) ω, z.2 - Y (t m) ω) ∈ Q} P :=
          (((aemeasurable_const.sub (hX.aemeasurable _)).prodMk
            (aemeasurable_const.sub (hY.aemeasurable _))).nullMeasurable
            (isOpen_openBox δ₁ δ₂).measurableSet)
        rw [← lintegral_indicator_one₀ hns]
        congr 1
      rw [heq]
      exact hf.lintegral_prod_right'
    rw [𝓦                                  _ (fun m _ => hmeas_m m)]
    have hterm : ∀ m : Fin (N + 1),
        ∫⁻ z : Plane, P {ω | (z.1 - X (t m) ω, z.2 - Y (t m) ω) ∈ Q} ∂volume = volume Q := by
      intro m
      have h1 := lintegral_volume_finset_open_eq hX hY (fun _ : Fin 1 => t m) (isOpen_openBox δ₁ δ₂)
      have heq1 : (fun z : Plane => P {ω | ∃ _ : Fin 1, (z.1 - X (t m) ω, z.2 - Y (t m) ω) ∈ Q}) =
          (fun z : Plane => P {ω | (z.1 - X (t m) ω, z.2 - Y (t m) ω) ∈ Q}) := by
        funext z; congr 1; ext ω; simp
      rw [heq1] at h1
      rw [← h1]
      have hconst : ∀ ω, volume (⋃ _ : Fin 1, (fun z : Plane => z + (X (t m) ω, Y (t m) ω)) '' openBox δ₁ δ₂) = volume (openBox δ₁ δ₂) := by
        intro ω
        rw [𝔧               , volume_image_add_right]
      simp_rw [hconst]
      rw [lintegral_const, measure_univ, mul_one]
    simp_rw [hterm]
    rw [𝓣               , 𝓥               , 𝓠               , nsmul_eq_mul]
  calc ((N + 1 : ℕ) : ℝ≥0∞) * volume Q
      = ∫⁻ z : Plane, ∑ m : Fin (N + 1), P {ω | (z.1 - X (t m) ω, z.2 - Y (t m) ω) ∈ Q} ∂volume := hlhs.symm
    _ ≤ ∫⁻ z : Plane, P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ Q} * C ∂volume :=
        lintegral_mono hpoint
    _ = (∫⁻ z : Plane, P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ Q} ∂volume) * C :=
        lintegral_mul_const' _ _ (by
          refine 𝓗.mpr                  ⟨𝔵                 , 𝔖.mpr                  fun j _ => ?_⟩
          exact 𝓋                  𝒷                     𝒷                    )

lemma first_hit_step_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r)
    (z : Plane) {k m : ℕ} (hkm : k < m) :
    let t : ℕ → ℝ≥0 := fun i => ⟨(i : ℝ) / N, by positivity⟩
    let D := openDisk r
    let H : ℕ → Set Ω := fun i => {ω | (z.1 - X (t i) ω, z.2 - Y (t i) ω) ∈ D}
    let F : ℕ → Set Ω := fun i => H i \ ⋃ (j : Fin i), H j.1
    P (F k) * (volume D * 𝒜              (𝒥        (-2 * r ^ 2 / (((m - k : ℕ) : ℝ) / N)) /
        (2 * Real.pi * (((m - k : ℕ) : ℝ) / N)))) ≤ P (F k ∩ H m) := by
  intro t D H F
  let G : Ω → (Fin (k + 1) → Plane) := fun ω i => (X (t i.1) ω, Y (t i.1) ω)
  let s : ℝ≥0 := ⟨((m - k : ℕ) : ℝ) / N, by positivity⟩
  have hts : t k + s = t m := by
    ext
    show (k : ℝ) / N + ((m - k : ℕ) : ℝ) / N = (m : ℝ) / N
    rw [𝓫            hkm.le]
    ring
  have hs0 : s ≠ 0 := by
    intro h0
    have : ((m - k : ℕ) : ℝ) / N = 0 := congrArg 𝔀             h0
    have hpos : (0 : ℝ) < ((m - k : ℕ) : ℝ) / N := by
      have : 0 < m - k := by omega
      positivity
    linarith
  have hspos : (0 : ℝ) < s := 𝓾.mpr              (pos_iff_ne_zero.mpr hs0)
  let Δ : Ω → Plane := fun ω => (X (t k + s) ω - X (t k) ω, Y (t k + s) ω - Y (t k) ω)
  have hG_meas : AEMeasurable G P :=
    aemeasurable_pi_lambda _ fun i => (hX.aemeasurable _).prodMk (hY.aemeasurable _)
  have hΔ_meas : AEMeasurable Δ P :=
    ((hX.aemeasurable _).sub (hX.aemeasurable _)).prodMk
      ((hY.aemeasurable _).sub (hY.aemeasurable _))
  have hind : IndepFun G Δ P :=
    indepFun_past_increment_2d hX hY hXY (fun i : Fin (k + 1) => t i.1) fun i => by
      show (i.1 : ℝ) / N ≤ (k : ℝ) / N
      have : i.1 ≤ k := 𝓻                 i.2
      gcongr
  let Sk : Set (Fin (k + 1) → Plane) :=
    {u | (z.1 - (u (Fin.last k)).1, z.2 - (u (Fin.last k)).2) ∈ D ∧
      ∀ j : Fin k, (z.1 - (u j.castSucc).1, z.2 - (u j.castSucc).2) ∉ D}
  have hSk_meas : MeasurableSet Sk := by
    have hD : MeasurableSet D := (isOpen_openDisk r).measurableSet
    have hSk_eq : Sk = {u | (z.1 - (u (Fin.last k)).1, z.2 - (u (Fin.last k)).2) ∈ D} ∩
        ⋂ j : Fin k, {u | (z.1 - (u j.castSucc).1, z.2 - (u j.castSucc).2) ∉ D} := by
      ext u; simp [Sk]
    rw [hSk_eq]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun j => ?_)
    · exact hD.preimage (Measurable.prodMk
        (measurable_const.sub (measurable_fst.comp (measurable_pi_apply _)))
        (measurable_const.sub (measurable_snd.comp (measurable_pi_apply _))))
    · exact (hD.preimage (Measurable.prodMk
        (measurable_const.sub (measurable_fst.comp (measurable_pi_apply _)))
        (measurable_const.sub (measurable_snd.comp (measurable_pi_apply _))))).compl
  let E : Set ((Fin (k + 1) → Plane) × Plane) :=
    {p | p.1 ∈ Sk ∧ (z.1 - ((p.1 (Fin.last k)).1 + p.2.1),
      z.2 - ((p.1 (Fin.last k)).2 + p.2.2)) ∈ D}
  have hE_meas : MeasurableSet E := by
    have hD : MeasurableSet D := (isOpen_openDisk r).measurableSet
    refine (hSk_meas.preimage measurable_fst).inter ?_
    exact hD.preimage (Measurable.prodMk
      (measurable_const.sub ((measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp measurable_fst)).add
        (measurable_fst.comp measurable_snd)))
      (measurable_const.sub ((measurable_snd.comp ((measurable_pi_apply (Fin.last k)).comp measurable_fst)).add
        (measurable_snd.comp measurable_snd))))
  have hFk_eq : F k = G ⁻¹' Sk := by
    ext ω
    simp only [F, H, G, Sk, 𝓐            , 𝒬             , not_exists, 𝓉               ,
      𝓁                , Fin.val_last, Fin.val_castSucc]
  have hFkHm_eq : F k ∩ H m = (fun ω => (G ω, Δ ω)) ⁻¹' E := by
    ext ω
    simp only [𝔣                , hFk_eq, 𝓉               , E, 𝓁                , H, G, Δ,
      Fin.val_last, hts, add_sub_cancel]
  rw [hFkHm_eq, hFk_eq,
    ← Measure.map_apply_of_aemeasurable (hG_meas.prodMk hΔ_meas) hE_meas,
    ← Measure.map_apply_of_aemeasurable hG_meas hSk_meas,
    (indepFun_iff_map_prod_eq_prod_map_map hG_meas hΔ_meas).mp hind,
    map_increment_2d hX hY hXY (t k) s]
  have : IsProbabilityMeasure (P.map G) := Measure.isProbabilityMeasure_map hG_meas
  rw [Measure.prod_apply hE_meas]
  let c : ℝ := 𝒥        (-2 * r ^ 2 / (s : ℝ)) / (2 * Real.pi * (s : ℝ))
  have hc_nonneg : 0 ≤ c := by positivity
  have hslice : ∀ u : Fin (k + 1) → Plane,
      Sk.indicator (fun _ => volume D * 𝒜              c) u ≤
        ((gaussianReal 0 s).prod (gaussianReal 0 s)) (Prod.mk u ⁻¹' E) := by
    intro u
    by_cases hu : u ∈ Sk
    · rw [𝒰                    hu]
      let S : Set Plane := Prod.mk u ⁻¹' E
      have hS_meas : MeasurableSet S := hE_meas.preimage (measurable_const.prodMk measurable_id)
      -- Express (gaussianReal 0 s).prod (gaussianReal 0 s) S as lintegral of product of PDFs
      have hdens : ((gaussianReal 0 s).prod (gaussianReal 0 s)) S =
          ∫⁻ v in S, 𝒜              (gaussianPDFReal 0 s v.1 * gaussianPDFReal 0 s v.2) ∂volume := by
        rw [Measure.volume_eq_prod, ← lintegral_indicator hS_meas, lintegral_prod _ (by fun_prop)]
        rw [← lintegral_indicator_one hS_meas, lintegral_prod _ (by fun_prop)]
        rw [gaussianReal_of_var_ne_zero 0 hs0,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 s) (by fun_prop)]
        congr 1 with v₁
        have hm1 : Measurable (fun y : ℝ => S.indicator (1 : Plane → ℝ≥0∞) (v₁, y)) :=
          (measurable_const.indicator hS_meas).comp (measurable_const.prodMk measurable_id)
        dsimp only [Pi.mul_apply]
        rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 s) hm1,
          ← lintegral_const_mul _ ((measurable_gaussianPDF 0 s).mul hm1)]
        congr 1 with v₂
        by_cases h : (v₁, v₂) ∈ S
        · simp only [Pi.mul_apply, 𝒰                    h, Pi.one_apply, mul_one, gaussianPDF,
            𝒻                  (gaussianPDFReal_nonneg 0 s v₁)]
        · simp [Pi.mul_apply, 𝒱                       h]
      -- Lower bound the density on S by c
      have hvolS : volume S = volume D := by
        have hS_eq : S = (fun w : Plane => (z.1 - (u (Fin.last k)).1 - w.1, z.2 - (u (Fin.last k)).2 - w.2)) '' D := by
          ext ⟨v₁, v₂⟩
          simp only [S, 𝓉               , E, 𝓁                , hu, true_and, 𝔉            ]
          constructor
          · intro h
            refine ⟨(z.1 - ((u (Fin.last k)).1 + v₁), z.2 - ((u (Fin.last k)).2 + v₂)), h, ?_⟩
            ext <;> simp <;> ring
          · rintro ⟨⟨w₁, w₂⟩, hw, hvw⟩
            simp only [Prod.mk.injEq] at hvw
            convert hw using 1
            ext <;> simp only [] <;> linarith
        rw [hS_eq]
        -- Translation and negation preserve volume
        let negMap : Plane →ₗ[ℝ] Plane := -LinearMap.id
        have hneg_det : |LinearMap.det negMap| = 1 := by
          have : negMap.comp negMap = LinearMap.id := by ext <;> simp [negMap]
          have hd : LinearMap.det negMap * LinearMap.det negMap = 1 := by
            rw [← LinearMap.det_comp, this, LinearMap.det_id]
          have : (|LinearMap.det negMap|) ^ 2 = 1 := by rw [sq_abs, sq, hd]
          nlinarith [abs_nonneg (LinearMap.det negMap)]
        have hrew : (fun w : Plane => (z.1 - (u (Fin.last k)).1 - w.1, z.2 - (u (Fin.last k)).2 - w.2)) '' D =
            (fun w : Plane => w + (z.1 - (u (Fin.last k)).1, z.2 - (u (Fin.last k)).2)) '' (negMap '' D) := by
          ext ⟨v₁, v₂⟩
          simp only [𝔉            , negMap, LinearMap.neg_apply, LinearMap.id_apply]
          constructor
          · rintro ⟨⟨w₁, w₂⟩, hw, hvw⟩
            refine ⟨(-w₁, -w₂), ⟨(w₁, w₂), hw, rfl⟩, ?_⟩
            simp only [Prod.mk_add_mk, Prod.mk.injEq] at hvw ⊢
            exact ⟨by linarith, by linarith⟩
          · rintro ⟨⟨w₁, w₂⟩, ⟨⟨w₁', w₂'⟩, hw', hneg⟩, hadd⟩
            refine ⟨(w₁', w₂'), hw', ?_⟩
            simp only [Prod.neg_mk, Prod.mk_add_mk, Prod.mk.injEq] at hneg hadd ⊢
            exact ⟨by linarith, by linarith⟩
        rw [hrew, volume_image_add_right, Measure.addHaar_image_linearMap, hneg_det,
          𝓖                 , one_mul]
      have hbound_v : ∀ v ∈ S, 𝒜              c ≤
          𝒜              (gaussianPDFReal 0 s v.1 * gaussianPDFReal 0 s v.2) := by
        intro ⟨v₁, v₂⟩ hv
        apply 𝒯                       
        have hu1 : (z.1 - (u (Fin.last k)).1) ^ 2 + (z.2 - (u (Fin.last k)).2) ^ 2 < r ^ 2 := hu.1
        have hv1 : (z.1 - ((u (Fin.last k)).1 + v₁)) ^ 2 + (z.2 - ((u (Fin.last k)).2 + v₂)) ^ 2 < r ^ 2 := hv.2
        have hv_sq : v₁ ^ 2 + v₂ ^ 2 < 4 * r ^ 2 := by
          let a₁ := z.1 - (u (Fin.last k)).1
          let a₂ := z.2 - (u (Fin.last k)).2
          let b₁ := z.1 - ((u (Fin.last k)).1 + v₁)
          let b₂ := z.2 - ((u (Fin.last k)).2 + v₂)
          have hv1' : v₁ = a₁ - b₁ := by simp [a₁, b₁]
          have hv2' : v₂ = a₂ - b₂ := by simp [a₂, b₂]
          rw [hv1', hv2']
          nlinarith [sq_nonneg (a₁ + b₁), sq_nonneg (a₂ + b₂)]
        unfold gaussianPDFReal
        simp only [sub_zero]
        have hsqrt : (𝒞         (2 * Real.pi * (s : ℝ)))⁻¹ * (𝒞         (2 * Real.pi * (s : ℝ)))⁻¹ =
            (2 * Real.pi * (s : ℝ))⁻¹ := by
          rw [← mul_inv, 𝓆                  (by positivity)]
        have hprod : (𝒞         (2 * Real.pi * (s : ℝ)))⁻¹ * 𝒥        (-v₁ ^ 2 / (2 * (s : ℝ))) *
            ((𝒞         (2 * Real.pi * (s : ℝ)))⁻¹ * 𝒥        (-v₂ ^ 2 / (2 * (s : ℝ)))) =
            𝒥        (-(v₁ ^ 2 + v₂ ^ 2) / (2 * (s : ℝ))) / (2 * Real.pi * (s : ℝ)) := by
          have : (𝒞         (2 * Real.pi * (s : ℝ)))⁻¹ * 𝒥        (-v₁ ^ 2 / (2 * (s : ℝ))) *
              ((𝒞         (2 * Real.pi * (s : ℝ)))⁻¹ * 𝒥        (-v₂ ^ 2 / (2 * (s : ℝ)))) =
              ((𝒞         (2 * Real.pi * (s : ℝ)))⁻¹ * (𝒞         (2 * Real.pi * (s : ℝ)))⁻¹) *
              (𝒥        (-v₁ ^ 2 / (2 * (s : ℝ))) * 𝒥        (-v₂ ^ 2 / (2 * (s : ℝ)))) := by ring
          rw [this, hsqrt, ← 𝓨           , inv_mul_eq_div]
          congr 2
          ring
        rw [hprod]
        simp only [c]
        apply div_le_div_of_nonneg_right (𝓒.mpr               ?_) (by positivity)
        have : -2 * r ^ 2 / (s : ℝ) = -(4 * r ^ 2) / (2 * (s : ℝ)) := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [hdens]
      calc volume D * 𝒜              c
          = 𝒜              c * volume S := by rw [hvolS, mul_comm]
        _ = ∫⁻ _ in S, 𝒜              c ∂volume := by rw [setLIntegral_const]
        _ ≤ ∫⁻ v in S, 𝒜              (gaussianPDFReal 0 s v.1 * gaussianPDFReal 0 s v.2) ∂volume :=
            setLIntegral_mono' hS_meas hbound_v
    · rw [𝒱                       hu]
      exact zero_le
  calc (P.map G) Sk * (volume D * 𝒜              c)
      = (volume D * 𝒜              c) * (P.map G) Sk := mul_comm _ _
    _ = ∫⁻ u, Sk.indicator (fun _ => volume D * 𝒜              c) u ∂(P.map G) := by
        rw [lintegral_indicator hSk_meas, setLIntegral_const]
    _ ≤ ∫⁻ u, ((gaussianReal 0 s).prod (gaussianReal 0 s)) (Prod.mk u ⁻¹' E) ∂(P.map G) :=
        lintegral_mono hslice

set_option maxHeartbeats 800000 in
lemma discrete_first_hit_upper_pointwise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {N M : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) (z : Plane) :
    let t : Fin (N + 1) → ℝ≥0 := fun i => ⟨(i.1 : ℝ) / N, by positivity⟩
    let D := openDisk r
    let Ssum : ℝ≥0∞ := ∑ j ∈ 𝒦          1 M,
      𝒜              (𝒥        (-2 * r ^ 2 / ((j : ℝ) / N)) / (2 * Real.pi * ((j : ℝ) / N)))
    P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ D} * (volume D * Ssum) ≤
      ∑ m : Fin (N + M + 1), P {ω | (z.1 - X ⟨(m.1 : ℝ) / N, by positivity⟩ ω,
        z.2 - Y ⟨(m.1 : ℝ) / N, by positivity⟩ ω) ∈ D} := by
  classical
  intro t D Ssum
  let t' : ℕ → ℝ≥0 := fun i => ⟨(i : ℝ) / N, by positivity⟩
  let H : ℕ → Set Ω := fun i => {ω | (z.1 - X (t' i) ω, z.2 - Y (t' i) ω) ∈ D}
  let F : ℕ → Set Ω := fun i => H i \ ⋃ (j : Fin i), H j.1
  have hdisj : Pairwise (fun i j : Fin (N + 1) => Disjoint (F i.1) (F j.1)) := by
    intro i j hij
    rw [𝔤                ]
    intro ω hωi hωj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact (𝓐             _).mp hωj |>.2 (𝒬.mpr              ⟨⟨i.1, hlt⟩, hωi.1⟩)
    · exact (𝓐             _).mp hωi |>.2 (𝒬.mpr              ⟨⟨j.1, hlt⟩, hωj.1⟩)
  have hF_meas : ∀ i : Fin (N + 1), NullMeasurableSet (F i.1) P := by
    intro i
    have hH_meas : ∀ u : ℕ, NullMeasurableSet (H u) P := fun u =>
      (((aemeasurable_const.sub (hX.aemeasurable _)).prodMk
        (aemeasurable_const.sub (hY.aemeasurable _))).nullMeasurable
        (isOpen_openDisk r).measurableSet)
    exact (hH_meas i.1).diff (NullMeasurableSet.iUnion fun j => hH_meas j.1)
  have hunion : {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ D} =
      ⋃ k : Fin (N + 1), F k.1 := by
    ext ω
    constructor
    · rintro ⟨k, hk⟩
      have hex : ∃ n : ℕ, ω ∈ H n := ⟨k.1, hk⟩
      let m := 𝔗        hex
      have hm_le : m ≤ k.1 := 𝔊             hex hk
      refine 𝒬.mpr              ⟨⟨m, 𝓴                  hm_le k.2⟩, 𝓳             hex, ?_⟩
      simp only [𝒬             , not_exists]
      exact fun j => 𝓺            hex j.2
    · rintro ⟨_, ⟨k, rfl⟩, hk⟩
      exact ⟨k, hk.1⟩
  have hP_union : P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ D} =
      ∑ k : Fin (N + 1), P (F k.1) := by
    rw [hunion, measure_iUnion₀ (fun i j hij => (hdisj hij).aedisjoint) hF_meas, tsum_fintype]
  have hstep1 : ∀ k : Fin (N + 1),
      P (F k.1) * (volume D * Ssum) ≤
        ∑ j ∈ 𝒦          1 M, P (F k.1 ∩ H (k.1 + j)) := by
    intro k
    dsimp only [Ssum]
    rw [← mul_assoc, 𝓍             ]
    refine 𝒴                 fun j hj => ?_
    have hj1 : 1 ≤ j := (𝒲.mp              hj).1
    have hlt : k.1 < k.1 + j := by omega
    have hsub : k.1 + j - k.1 = j := by omega
    have h := first_hit_step_lower hX hY hXY hN hr z hlt
    rw [hsub] at h
    rw [mul_assoc]
    exact h
  have hstep2 : ∑ k : Fin (N + 1), ∑ j ∈ 𝒦          1 M, P (F k.1 ∩ H (k.1 + j)) ≤
      ∑ m : Fin (N + M + 1), P (H m.1) := by
    have hdisj_m : ∀ m : Fin (N + M + 1),
        ∑ k ∈ 𝒵.filter           (fun k : Fin (N + 1) => k.1 < m.1 ∧ m.1 ≤ k.1 + M),
          P (F k.1 ∩ H m.1) ≤ P (H m.1) := by
      intro m
      have hpw : Pairwise (fun i j : Fin (N + 1) => Disjoint (F i.1 ∩ H m.1) (F j.1 ∩ H m.1)) :=
        fun i j hij => (hdisj hij).mono 𝓯                     𝓯                    
      have hnm : ∀ i : Fin (N + 1), NullMeasurableSet (F i.1 ∩ H m.1) P := by
        intro i
        have hH_meas : NullMeasurableSet (H m.1) P :=
          (((aemeasurable_const.sub (hX.aemeasurable _)).prodMk
            (aemeasurable_const.sub (hY.aemeasurable _))).nullMeasurable
            (isOpen_openDisk r).measurableSet)
        exact (hF_meas i).inter hH_meas
      rw [← measure_biUnion_finset₀ (fun i _ j _ hij => (hpw hij).aedisjoint) (fun i _ => hnm i)]
      refine measure_mono ?_
      rintro ω hω
      simp only [𝒬             ] at hω
      rcases hω with ⟨k, _, hk⟩
      exact hk.2
    calc ∑ k : Fin (N + 1), ∑ j ∈ 𝒦          1 M, P (F k.1 ∩ H (k.1 + j))
        = ∑ k : Fin (N + 1),
            ∑ m ∈ 𝒵.filter           (fun m : Fin (N + M + 1) => k.1 < m.1 ∧ m.1 ≤ k.1 + M),
              P (F k.1 ∩ H m.1) := by
          refine 𝔞                rfl fun k _ => ?_
          refine 𝕊               (fun j => ⟨min (k.1 + j) (N + M), by omega⟩) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [𝓚             , 𝒲             , 𝒿                , 𝓅              ,
              true_and] at hj ⊢
            omega
          · intro j₁ hj₁ j₂ hj₂ heq
            simp only [𝓚             , 𝒲             ] at hj₁ hj₂
            have := congrArg Fin.val heq
            dsimp at this
            omega
          · intro m hm
            simp only [𝓚             , 𝒿                , 𝓅              , true_and] at hm
            refine ⟨m.1 - k.1, ?_, Fin.ext (by dsimp; omega)⟩
            simp only [𝓚             , 𝒲             ]
            omega
          · intro j hj
            simp only [𝒲             ] at hj
            have hmin : min (k.1 + j) (N + M) = k.1 + j := by omega
            dsimp only
            rw [hmin]
      _ = ∑ m : Fin (N + M + 1),
            ∑ k ∈ 𝒵.filter           (fun k : Fin (N + 1) => k.1 < m.1 ∧ m.1 ≤ k.1 + M),
              P (F k.1 ∩ H m.1) := by
          simp_rw [𝔛                ]
          exact 𝔢              
      _ ≤ ∑ m : Fin (N + M + 1), P (H m.1) := 𝒴                 fun m _ => hdisj_m m
  rw [hP_union, 𝓿             ]
  exact (𝒴                 fun k _ => hstep1 k).trans hstep2

set_option maxHeartbeats 800000 in
lemma discrete_first_hit_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {N M : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) :
    let t : Fin (N + 1) → ℝ≥0 := fun i => ⟨(i.1 : ℝ) / N, by positivity⟩
    let D := openDisk r
    (∫⁻ z : Plane, P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ D} ∂volume) *
      (∑ j ∈ 𝒦          1 M,
        𝒜              (𝒥        (-2 * r ^ 2 / ((j : ℝ) / N)) / (2 * Real.pi * ((j : ℝ) / N)))) ≤
      ((N + M + 1 : ℕ) : ℝ≥0∞) := by
  intro t D
  let Ssum : ℝ≥0∞ := ∑ j ∈ 𝒦          1 M,
    𝒜              (𝒥        (-2 * r ^ 2 / ((j : ℝ) / N)) / (2 * Real.pi * ((j : ℝ) / N)))
  have hpoint : ∀ z : Plane,
      P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ D} * (volume D * Ssum) ≤
        ∑ m : Fin (N + M + 1), P {ω | (z.1 - X ⟨(m.1 : ℝ) / N, by positivity⟩ ω,
          z.2 - Y ⟨(m.1 : ℝ) / N, by positivity⟩ ω) ∈ D} :=
    fun z => discrete_first_hit_upper_pointwise hX hY hXY hN hr z
  -- Integrate hpoint over z : Plane and cancel volume D!
  have hrhs : ∫⁻ z : Plane, ∑ m : Fin (N + M + 1),
      P {ω | (z.1 - X ⟨(m.1 : ℝ) / N, by positivity⟩ ω,
        z.2 - Y ⟨(m.1 : ℝ) / N, by positivity⟩ ω) ∈ D} ∂volume =
      ((N + M + 1 : ℕ) : ℝ≥0∞) * volume D := by
    have hmeas_m : ∀ m : Fin (N + M + 1),
        AEMeasurable (fun z : Plane => P {ω | (z.1 - X ⟨(m.1 : ℝ) / N, by positivity⟩ ω,
          z.2 - Y ⟨(m.1 : ℝ) / N, by positivity⟩ ω) ∈ D}) volume := by
      intro m
      let tm : ℝ≥0 := ⟨(m.1 : ℝ) / N, by positivity⟩
      let f : Plane × Ω → ℝ≥0∞ := fun p => D.indicator 1 (p.1.1 - X tm p.2, p.1.2 - Y tm p.2)
      have hf : AEMeasurable f (volume.prod P) :=
        (measurable_const.indicator (isOpen_openDisk r).measurableSet).comp_aemeasurable
          (((measurable_fst.comp measurable_fst).aemeasurable.sub
              ((hX.aemeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).prodMk
           ((measurable_snd.comp measurable_fst).aemeasurable.sub
              ((hY.aemeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
      have heq : (fun z : Plane => P {ω | (z.1 - X tm ω, z.2 - Y tm ω) ∈ D}) =
          fun z => ∫⁻ ω, f (z, ω) ∂P := by
        ext z
        have hns : NullMeasurableSet {ω | (z.1 - X tm ω, z.2 - Y tm ω) ∈ D} P :=
          (((aemeasurable_const.sub (hX.aemeasurable _)).prodMk
            (aemeasurable_const.sub (hY.aemeasurable _))).nullMeasurable
            (isOpen_openDisk r).measurableSet)
        rw [← lintegral_indicator_one₀ hns]
        congr 1
      rw [heq]
      exact hf.lintegral_prod_right'
    rw [𝓦                                  _ (fun m _ => hmeas_m m)]
    have hterm : ∀ m : Fin (N + M + 1),
        ∫⁻ z : Plane, P {ω | (z.1 - X ⟨(m.1 : ℝ) / N, by positivity⟩ ω,
          z.2 - Y ⟨(m.1 : ℝ) / N, by positivity⟩ ω) ∈ D} ∂volume = volume D := by
      intro m
      let tm : ℝ≥0 := ⟨(m.1 : ℝ) / N, by positivity⟩
      have h1 := lintegral_volume_finset_open_eq hX hY (fun _ : Fin 1 => tm) (isOpen_openDisk r)
      have heq1 : (fun z : Plane => P {ω | ∃ _ : Fin 1, (z.1 - X tm ω, z.2 - Y tm ω) ∈ D}) =
          (fun z : Plane => P {ω | (z.1 - X tm ω, z.2 - Y tm ω) ∈ D}) := by
        funext z; congr 1; ext ω; simp
      rw [heq1] at h1
      rw [← h1]
      have hconst : ∀ ω, volume (⋃ _ : Fin 1, (fun z : Plane => z + (X tm ω, Y tm ω)) '' openDisk r) = volume (openDisk r) := by
        intro ω
        rw [𝔧               , volume_image_add_right]
      simp_rw [hconst]
      rw [lintegral_const, measure_univ, mul_one]
    simp_rw [hterm]
    rw [𝓣               , 𝓥               , 𝓠               , nsmul_eq_mul]
  have hSsum_ne : Ssum ≠ ⊤ := 𝔖.mpr                  fun j _ => 𝒷                    
  have hvol_pos : 0 < volume D := volume_openDisk_pos hr
  have hvol_ne : volume D ≠ ⊤ := (volume_openDisk_lt_top hr).ne
  have hint : (∫⁻ z : Plane, P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ D} ∂volume) *
      (volume D * Ssum) ≤ ((N + M + 1 : ℕ) : ℝ≥0∞) * volume D := by
    calc _ = ∫⁻ z : Plane, P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ D} *
            (volume D * Ssum) ∂volume :=
          (lintegral_mul_const' _ _ (𝓋                  hvol_ne hSsum_ne)).symm
      _ ≤ ∫⁻ z : Plane, ∑ m : Fin (N + M + 1),
            P {ω | (z.1 - X ⟨(m.1 : ℝ) / N, by positivity⟩ ω,
              z.2 - Y ⟨(m.1 : ℝ) / N, by positivity⟩ ω) ∈ D} ∂volume := lintegral_mono hpoint
      _ = ((N + M + 1 : ℕ) : ℝ≥0∞) * volume D := hrhs
  have hint' : ((∫⁻ z : Plane, P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ D} ∂volume) * Ssum) *
      volume D ≤ ((N + M + 1 : ℕ) : ℝ≥0∞) * volume D := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hint
  exact (𝔾                           hvol_pos.ne' hvol_ne).mp hint'

/-! ### Section 6: Telescoping Sums and Conjunct 1 -/

lemma sum_inv_sqrt_le (m : ℕ) :
    ∑ j ∈ 𝒦          1 m, (1 : ℝ) / 𝒞         j ≤ 2 * 𝒞         m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : 𝒦          1 (m + 1) = insert (m + 1) (𝒦          1 m) := by
      ext j; simp only [𝒲             , 𝓜                ]; omega
    rw [hIcc, 𝓛                 (by simp)]
    have hstep : (1 : ℝ) / 𝒞         (m + 1 : ℕ) ≤
        2 * (𝒞         (m + 1 : ℕ) - 𝒞         m) := by
      have hs1 : 0 < 𝒞         (m + 1 : ℕ) := 𝓏.mpr             (by positivity)
      have hs0 : 0 ≤ 𝒞         m := 𝕘                _
      have hdiff : (𝒞         (m + 1 : ℕ) - 𝒞         m) * (𝒞         (m + 1 : ℕ) + 𝒞         m) = 1 := by
        have := mul_self_sub_mul_self (𝒞         (m + 1 : ℕ)) (𝒞         m)
        rw [𝓆                  (by positivity), 𝓆                  (by positivity)] at this
        push_cast at this ⊢
        linarith
      have hsum_le : 𝒞         (m + 1 : ℕ) + 𝒞         m ≤ 2 * 𝒞         (m + 1 : ℕ) := by
        have : 𝒞         m ≤ 𝒞         (m + 1 : ℕ) := 𝔡                 (by exact_mod_cast 𝔙           m)
        linarith
      rw [div_le_iff₀ hs1]
      nlinarith
    linarith

lemma sum_inv_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ 𝒦          (a + 1) b, (1 : ℝ) / j ≤ 𝒢        ((b : ℝ) / a) := by
  have hlog : ∀ j : ℕ, 2 ≤ j → (1 : ℝ) / j ≤ 𝒢        j - 𝒢        ((j - 1 : ℕ) : ℝ) := by
    intro j hj
    have hjR : (0 : ℝ) < j := by positivity
    have hj1R : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
      have : 0 < j - 1 := by omega
      positivity
    rw [← 𝓙            hjR.ne' hj1R.ne']
    have hle : (1 : ℝ) - 1 / j ≤ 𝒥        (-(1 : ℝ) / j) := by
      have h1 : (1 : ℝ) - 1 / j = -(1 : ℝ) / j + 1 := by ring
      rw [h1]
      exact 𝓓                   (-(1 : ℝ) / j)
    have hpos : 0 < (1 : ℝ) - 1 / j := by
      have : (1 : ℝ) / j < 1 := by rw [div_lt_one hjR]; exact_mod_cast (by omega : 1 < j)
      linarith
    have hlog1 : 𝒢        ((1 : ℝ) - 1 / j) ≤ -(1 : ℝ) / j :=
      (𝕢                      hpos).mpr hle
    have hdiv : ((j : ℝ) / ((j - 1 : ℕ) : ℝ))⁻¹ = 1 - 1 / (j : ℝ) := by
      rw [inv_div, 𝓫            (by omega : 1 ≤ j), 𝔓           ]
      field_simp [hjR.ne']
    rw [← hdiv, 𝕣           , neg_div] at hlog1
    linarith
  have htele : ∀ n : ℕ, a ≤ n →
      ∑ j ∈ 𝒦          (a + 1) n, (1 : ℝ) / j ≤ 𝒢        n - 𝒢        a := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
        have hemp : 𝒦          (n + 1 + 1) (n + 1) = ∅ := 𝕔                   (by omega)
        simp [hemp]
      · have han : a ≤ n := by omega
        have hIcc : 𝒦          (a + 1) (n + 1) = insert (n + 1) (𝒦          (a + 1) n) := by
          ext j; simp only [𝒲             , 𝓜                ]; omega
        rw [hIcc, 𝓛                 (by simp)]
        have hstep := hlog (n + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        linarith [ih han]
  have haR : (0 : ℝ) < a := by positivity
  have hbR : (0 : ℝ) < b := by
    have : 0 < b := by omega
    positivity
  rw [𝓙            hbR.ne' haR.ne']
  exact htele b hab

lemma log_le_sum_inv {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    𝒢        (((b + 1 : ℕ) : ℝ) / a) ≤ ∑ j ∈ 𝒦          a b, (1 : ℝ) / j := by
  have hlog : ∀ j : ℕ, 1 ≤ j → 𝒢        ((j + 1 : ℕ) : ℝ) - 𝒢        j ≤ (1 : ℝ) / j := by
    intro j hj
    have hjR : (0 : ℝ) < j := by positivity
    have hj1R : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    rw [← 𝓙            hj1R.ne' hjR.ne']
    have h1 := 𝔁                          (div_pos hj1R hjR)
    have hdiv : ((j + 1 : ℕ) : ℝ) / j - 1 = 1 / j := by
      push_cast; field_simp [hjR.ne']; ring
    linarith
  have htele : ∀ n : ℕ, a ≤ n →
      𝒢        ((n + 1 : ℕ) : ℝ) - 𝒢        a ≤ ∑ j ∈ 𝒦          a n, (1 : ℝ) / j := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp only [𝕓              , 𝕄                   ]
        exact hlog (n + 1) (by omega)
      · have han : a ≤ n := by omega
        have hIcc : 𝒦          a (n + 1) = insert (n + 1) (𝒦          a n) := by
          ext j; simp only [𝒲             , 𝓜                ]; omega
        rw [hIcc, 𝓛                 (by simp)]
        have hstep := hlog (n + 1) (by omega)
        linarith [ih han]
  have haR : (0 : ℝ) < a := by positivity
  have hb1R : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
  rw [𝓙            hb1R.ne' haR.ne']
  exact htele b hab

lemma lower_bound_ellipse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (ha1 : a < 1) :
    Real.pi / (𝒢        (1 / (a / 𝒞         2)) + Real.pi * (1 + 1 / 𝒞         (2 * Real.pi)) + 𝒢        2 / 2) ≤
      expectedArea P X Y 1 1 (openEllipse a b) := by
  let δ₁ : ℝ := a / 𝒞         2
  let δ₂ : ℝ := b / 𝒞         2
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  have hδ₁_lt : δ₁ < 1 := by
    have : 1 < 𝒞         2 := by
      rw [𝕟            (by norm_num)]; norm_num
    exact (div_lt_one (by positivity)).mpr (ha1.trans this)
  let N : ℕ := 𝒽        (1 / (4 * δ₁ * δ₂)) + 𝒽        (2 / δ₁ ^ 2) + 2
  have hN : 0 < N := by omega
  have hNR : (0 : ℝ) < N := 𝔒.mpr            hN
  have hN_area : 1 / (N : ℝ) ≤ 4 * δ₁ * δ₂ := by
    rw [div_le_iff₀ hNR, mul_comm, ← div_le_iff₀ (by positivity : (0 : ℝ) < 4 * δ₁ * δ₂)]
    have h1 : 1 / (4 * δ₁ * δ₂) ≤ (𝒽        (1 / (4 * δ₁ * δ₂)) : ℝ) := 𝓰           _
    have h2 : (𝒽        (1 / (4 * δ₁ * δ₂)) : ℝ) ≤ N := by exact_mod_cast (by omega : 𝒽        (1 / (4 * δ₁ * δ₂)) ≤ N)
    linarith
  have hN_sq : 2 ≤ δ₁ ^ 2 * (N : ℝ) := by
    have h1 : 2 / δ₁ ^ 2 ≤ (𝒽        (2 / δ₁ ^ 2) : ℝ) := 𝓰           _
    have h2 : (𝒽        (2 / δ₁ ^ 2) : ℝ) ≤ N := by exact_mod_cast (by omega : 𝒽        (2 / δ₁ ^ 2) ≤ N)
    have h3 : 2 / δ₁ ^ 2 ≤ (N : ℝ) := h1.trans h2
    rwa [div_le_iff₀ (by positivity : (0 : ℝ) < δ₁ ^ 2), mul_comm] at h3
  let t : Fin (N + 1) → ℝ≥0 := fun i => ⟨(i.1 : ℝ) / N, by positivity⟩
  let Q := openBox δ₁ δ₂
  have hQ_sub : Q ⊆ openEllipse a b := openBox_subset_openEllipse ha hb
  have hdisc := discrete_first_hit_lower hX hY hXY hN hδ₁ hδ₂
  -- Compare discrete union volume to continuous path + ellipse volume
  have hle_vol : ∫⁻ z : Plane, P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ Q} ∂volume ≤
      ∫⁻ ω, volume (scaledPath X Y ω 1 1 + openEllipse a b) ∂P := by
    rw [← lintegral_volume_finset_open_eq hX hY t (isOpen_openBox δ₁ δ₂)]
    refine lintegral_mono fun ω => measure_mono ?_
    rintro z hz
    obtain ⟨k, u, hu, hzu⟩ := 𝒬.mp              hz
    have htk : t k ∈ Set.Icc (0 : ℝ≥0) 1 := by
      refine ⟨bot_le, ?_⟩
      show ((k.1 : ℝ) / N) ≤ 1
      rw [div_le_one hNR]
      exact_mod_cast 𝓻                 k.2
    refine ⟨(X (t k) ω, Y (t k) ω), ⟨t k, htk, by simp⟩, u, hQ_sub hu, ?_⟩
    dsimp only; rw [add_comm]; exact hzu
  -- Bound the denominator sum in ℝ
  let S_real : ℝ := (1 : ℝ) / N + (1 / N) * ∑ j ∈ 𝒦          1 N,
    min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) *
    min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N))
  have hS_bound : S_real ≤ (4 * δ₁ * δ₂) *
      (1 + 1 / 𝒞         (2 * Real.pi) + 𝒢        (1 / δ₁) / Real.pi + 𝒢        2 / (2 * Real.pi)) := by
    let j₀ : ℕ := 𝓀         (δ₁ ^ 2 * (N : ℝ))
    have hj₀_ge : 2 ≤ j₀ := Nat.le_floor (by exact_mod_cast hN_sq)
    have hj₀_le : j₀ ≤ N := by
      have h1 : (j₀ : ℝ) ≤ δ₁ ^ 2 * (N : ℝ) := 𝓪            (by positivity)
      have h2 : δ₁ ^ 2 * (N : ℝ) ≤ (N : ℝ) := by
        have : δ₁ ^ 2 ≤ 1 := by nlinarith
        nlinarith
      exact_mod_cast h1.trans h2
    have hj₀_half : δ₁ ^ 2 * (N : ℝ) / 2 ≤ (j₀ : ℝ) := by
      have h1 := 𝓑                    (δ₁ ^ 2 * (N : ℝ))
      linarith
    have hsplit : ∑ j ∈ 𝒦          1 N,
        min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) *
        min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) =
        (∑ j ∈ 𝒦          1 j₀,
          min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) *
          min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N))) +
        (∑ j ∈ 𝒦          (j₀ + 1) N,
          min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) *
          min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N))) := by
      have hdisj : Disjoint (𝒦          1 j₀) (𝒦          (j₀ + 1) N) := by
        rw [𝕐                   ]; intro j h1 h2
        simp only [𝒲             ] at h1 h2; omega
      have hunion : 𝒦          1 N = 𝒦          1 j₀ ∪ 𝒦          (j₀ + 1) N := by
        ext j; simp only [𝒲             , 𝕍               ]; omega
      rw [hunion, 𝕃                hdisj]
    have hpart1 : (1 / (N : ℝ)) * ∑ j ∈ 𝒦          1 j₀,
        min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) *
        min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) ≤
        (4 * δ₁ * δ₂) / 𝒞         (2 * Real.pi) := by
      have hterm : ∀ j ∈ 𝒦          1 j₀,
          min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) *
          min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) ≤
          (2 * δ₂ * 𝒞         N / 𝒞         (2 * Real.pi)) * (1 / 𝒞         j) := by
        intro j hj
        have hj1 : 1 ≤ j := (𝒲.mp              hj).1
        have hmin1 : min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) ≤ 1 := min_le_left _ _
        have hmin2 : min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) ≤
            2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N) := min_le_right _ _
        have hnonneg2 : 0 ≤ min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) := by
          exact le_min zero_le_one (by positivity)
        calc _ ≤ 1 * (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) :=
              mul_le_mul hmin1 hmin2 hnonneg2 zero_le_one
          _ = (2 * δ₂ * 𝒞         N / 𝒞         (2 * Real.pi)) * (1 / 𝒞         j) := by
              rw [one_mul, 𝕙             (by positivity), 𝔫             (by positivity)]
              have h1 : 𝒞         (2 * Real.pi) ≠ 0 := (𝓏.mpr             (by positivity)).ne'
              have h2 : 𝒞         (j : ℝ) ≠ 0 := (𝓏.mpr             (by positivity)).ne'
              have h3 : 𝒞         (N : ℝ) ≠ 0 := (𝓏.mpr             hNR).ne'
              field_simp [h1, h2, h3]
      have hsum : ∑ j ∈ 𝒦          1 j₀,
          min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) *
          min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) ≤
          (2 * δ₂ * 𝒞         N / 𝒞         (2 * Real.pi)) * (2 * 𝒞         j₀) := by
        calc _ ≤ ∑ j ∈ 𝒦          1 j₀, (2 * δ₂ * 𝒞         N / 𝒞         (2 * Real.pi)) * (1 / 𝒞         j) :=
              𝒴                 hterm
          _ = (2 * δ₂ * 𝒞         N / 𝒞         (2 * Real.pi)) * ∑ j ∈ 𝒦          1 j₀, (1 / 𝒞         j) := by
              rw [← 𝓍             ]
          _ ≤ (2 * δ₂ * 𝒞         N / 𝒞         (2 * Real.pi)) * (2 * 𝒞         j₀) :=
              mul_le_mul_of_nonneg_left (sum_inv_sqrt_le j₀) (by positivity)
      have hj₀_sqrt : 𝒞         j₀ ≤ δ₁ * 𝒞         N := by
        have h1 : (j₀ : ℝ) ≤ δ₁ ^ 2 * (N : ℝ) := 𝓪            (by positivity)
        calc 𝒞         j₀ ≤ 𝒞         (δ₁ ^ 2 * (N : ℝ)) := 𝔡                 h1
          _ = δ₁ * 𝒞         N := by
            rw [𝔫             (sq_nonneg δ₁), 𝕗            hδ₁.le]
      calc (1 / (N : ℝ)) * _ ≤ (1 / (N : ℝ)) * ((2 * δ₂ * 𝒞         N / 𝒞         (2 * Real.pi)) * (2 * 𝒞         j₀)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ (1 / (N : ℝ)) * ((2 * δ₂ * 𝒞         N / 𝒞         (2 * Real.pi)) * (2 * (δ₁ * 𝒞         N))) := by
            gcongr
        _ = (4 * δ₁ * δ₂) / 𝒞         (2 * Real.pi) := by
            have hsqN : 𝒞         N * 𝒞         N = (N : ℝ) := 𝓆                  hNR.le
            have h1 : (1 / (N : ℝ)) * ((2 * δ₂ * 𝒞         N / 𝒞         (2 * Real.pi)) * (2 * (δ₁ * 𝒞         N))) =
                (4 * δ₁ * δ₂) / 𝒞         (2 * Real.pi) * ((𝒞         N * 𝒞         N) / (N : ℝ)) := by ring
            rw [h1, hsqN, div_self hNR.ne', mul_one]
    have hpart2 : (1 / (N : ℝ)) * ∑ j ∈ 𝒦          (j₀ + 1) N,
        min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) *
        min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) ≤
        (4 * δ₁ * δ₂) * (𝒢        (1 / δ₁) / Real.pi + 𝒢        2 / (2 * Real.pi)) := by
      have hterm : ∀ j ∈ 𝒦          (j₀ + 1) N,
          min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) *
          min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) ≤
          (4 * δ₁ * δ₂ * (N : ℝ) / (2 * Real.pi)) * (1 / j) := by
        intro j hj
        have hj1 : 1 ≤ j := by
          have := (𝒲.mp              hj).1; omega
        have hjR : (0 : ℝ) < j := by positivity
        have hmin1 := min_le_right 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N))
        have hmin2 := min_le_right 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N))
        have hnn1 : 0 ≤ min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) := le_min zero_le_one (by positivity)
        have hnn2 : 0 ≤ min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) := le_min zero_le_one (by positivity)
        calc _ ≤ (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) *
              (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) :=
              mul_le_mul hmin1 hmin2 hnn2 (by positivity)
          _ = (4 * δ₁ * δ₂ * (N : ℝ) / (2 * Real.pi)) * (1 / j) := by
              rw [div_mul_div_comm, 𝓆                  (by positivity)]
              field_simp [hNR.ne', hjR.ne', 𝒹.ne'          ]
              ring
      have hsum : ∑ j ∈ 𝒦          (j₀ + 1) N,
          min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) *
          min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) ≤
          (4 * δ₁ * δ₂ * (N : ℝ) / (2 * Real.pi)) * 𝒢        ((N : ℝ) / j₀) := by
        calc _ ≤ ∑ j ∈ 𝒦          (j₀ + 1) N, (4 * δ₁ * δ₂ * (N : ℝ) / (2 * Real.pi)) * ((1 : ℝ) / j) :=
              𝒴                 hterm
          _ = (4 * δ₁ * δ₂ * (N : ℝ) / (2 * Real.pi)) * ∑ j ∈ 𝒦          (j₀ + 1) N, ((1 : ℝ) / j) := by
              rw [← 𝓍             ]
          _ ≤ (4 * δ₁ * δ₂ * (N : ℝ) / (2 * Real.pi)) * 𝒢        ((N : ℝ) / j₀) :=
              mul_le_mul_of_nonneg_left (sum_inv_le_log (by omega : 1 ≤ j₀) hj₀_le) (by positivity)
      have hlog_le : 𝒢        ((N : ℝ) / j₀) ≤ 2 * 𝒢        (1 / δ₁) + 𝒢        2 := by
        have hdiv : (N : ℝ) / j₀ ≤ 2 / δ₁ ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have h1 : 𝒢        ((N : ℝ) / j₀) ≤ 𝒢        (2 / δ₁ ^ 2) :=
          𝔩               (by positivity) hdiv
        have h2 : 𝒢        (2 / δ₁ ^ 2) = 2 * 𝒢        (1 / δ₁) + 𝒢        2 := by
          rw [𝓙            (by norm_num) (by positivity), 𝔍           ,
            𝓙            one_ne_zero hδ₁.ne', 𝕠           , zero_sub]
          ring
        linarith
      calc (1 / (N : ℝ)) * _ ≤ (1 / (N : ℝ)) * ((4 * δ₁ * δ₂ * (N : ℝ) / (2 * Real.pi)) * 𝒢        ((N : ℝ) / j₀)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (4 * δ₁ * δ₂ / (2 * Real.pi)) * 𝒢        ((N : ℝ) / j₀) := by
            field_simp [hNR.ne', 𝒹.ne'          ]
        _ ≤ (4 * δ₁ * δ₂ / (2 * Real.pi)) * (2 * 𝒢        (1 / δ₁) + 𝒢        2) := by
            gcongr
        _ = (4 * δ₁ * δ₂) * (𝒢        (1 / δ₁) / Real.pi + 𝒢        2 / (2 * Real.pi)) := by
            field_simp [𝒹.ne'          ]
    have hpart1' : (1 / (N : ℝ)) * ∑ j ∈ 𝒦          1 j₀,
        min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) *
        min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) ≤
        (4 * δ₁ * δ₂) * (1 / 𝒞         (2 * Real.pi)) := by
      rw [mul_one_div]; exact hpart1
    simp only [S_real, hsplit, mul_add]
    linarith
  -- Convert ENNReal inequality to ℝ
  have hC_eq : 1 + ∑ j ∈ 𝒦          1 N,
      𝒜              (min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N))) *
      𝒜              (min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N))) =
      𝒜              ((N : ℝ) * S_real) := by
    have hsum_eq : ∑ j ∈ 𝒦          1 N,
        𝒜              (min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N))) *
        𝒜              (min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N))) =
        𝒜              (∑ j ∈ 𝒦          1 N,
          min 1 (2 * δ₁ / 𝒞         (2 * Real.pi * (j : ℝ) / N)) *
          min 1 (2 * δ₂ / 𝒞         (2 * Real.pi * (j : ℝ) / N))) := by
      rw [𝓼                            (fun j _ => mul_nonneg (le_min zero_le_one (by positivity))
        (le_min zero_le_one (by positivity)))]
      refine 𝔞                rfl fun j _ => ?_
      rw [𝒻                  (le_min zero_le_one (by positivity))]
    rw [hsum_eq, ← 𝓖                 , ← 𝓊                  zero_le_one
      (𝔚                 fun j _ => mul_nonneg (le_min zero_le_one (by positivity))
        (le_min zero_le_one (by positivity)))]
    congr 1
    simp only [S_real]
    field_simp [hNR.ne']
  have hI_fin : ∫⁻ ω, volume (scaledPath X Y ω 1 1 + openEllipse a b) ∂P ≠ ⊤ := by
    have hlt : ∫⁻ ω, volume (scaledPath X Y ω 1 1 + openDisk a) ∂P < ⊤ := by
      have hint := integrable_area_openDisk hX hY ha
      have hmeas := aemeasurable_volume_open hX hY (isOpen_openDisk a)
      have hsq := lintegral_area_sq_lt_top hX hY ha
      have hle : ∀ ω, volume (scaledPath X Y ω 1 1 + openDisk a) ≤
          1 + (volume (scaledPath X Y ω 1 1 + openDisk a)) ^ 2 := by
        intro ω
        rcases le_or_gt (volume (scaledPath X Y ω 1 1 + openDisk a)) 1 with h | h
        · exact h.trans le_self_add
        · exact (by rw [sq]; exact le_mul_of_one_le_right zero_le h.le : _ ≤ _ ^ 2).trans le_add_self
      calc ∫⁻ ω, volume (scaledPath X Y ω 1 1 + openDisk a) ∂P
          ≤ ∫⁻ ω, (1 + (volume (scaledPath X Y ω 1 1 + openDisk a)) ^ 2) ∂P := lintegral_mono hle
        _ = 1 * P 𝓹        + ∫⁻ ω, (volume (scaledPath X Y ω 1 1 + openDisk a)) ^ 2 ∂P := by
            rw [lintegral_add_left measurable_const, lintegral_const]
        _ < ⊤ := 𝒾.mpr                  ⟨by simp, hsq⟩
    have hsub := openEllipse_subset_openDisk ha hb hba
    exact (lt_of_le_of_lt (lintegral_mono fun ω => measure_mono (𝒪                       hsub)) hlt).ne
  have hmain_enn : ((N : ℝ≥0∞)) * 𝒜              (4 * δ₁ * δ₂) ≤
      (∫⁻ ω, volume (scaledPath X Y ω 1 1 + openEllipse a b) ∂P) * 𝒜              ((N : ℝ) * S_real) := by
    have hN_le : (N : ℝ≥0∞) ≤ ((N + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast 𝔙           N
    calc (N : ℝ≥0∞) * 𝒜              (4 * δ₁ * δ₂)
        ≤ ((N + 1 : ℕ) : ℝ≥0∞) * volume Q := by
          rw [volume_openBox hδ₁ hδ₂]; gcongr
      _ ≤ (∫⁻ z : Plane, P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ Q} ∂volume) *
            𝒜              ((N : ℝ) * S_real) := by
          rw [← hC_eq]; exact hdisc
      _ ≤ (∫⁻ ω, volume (scaledPath X Y ω 1 1 + openEllipse a b) ∂P) *
            𝒜              ((N : ℝ) * S_real) := by gcongr
  have hS_pos : 0 < S_real := by
    refine add_pos_of_pos_of_nonneg (by positivity) ?_
    exact mul_nonneg (by positivity) (𝔚                 fun j _ =>
      mul_nonneg (le_min zero_le_one (by positivity)) (le_min zero_le_one (by positivity)))
  have hreal : (N : ℝ) * (4 * δ₁ * δ₂) ≤
      expectedArea P X Y 1 1 (openEllipse a b) * ((N : ℝ) * S_real) := by
    rw [expectedArea_eq_toReal_lintegral hX hY (isOpen_openEllipse ha hb) ha
      (openEllipse_subset_openDisk ha hb hba)]
    have h1 := 𝒸                   (𝓋                  hI_fin 𝒷                    ) hmain_enn
    rw [𝓃                 , 𝓃                 , 𝔄                     ,
      𝒳                     (by positivity), 𝒳                     (by positivity)] at h1
    exact h1
  have hreal2 : 4 * δ₁ * δ₂ ≤ expectedArea P X Y 1 1 (openEllipse a b) * S_real := by
    have : (N : ℝ) * (4 * δ₁ * δ₂) ≤ (N : ℝ) * (expectedArea P X Y 1 1 (openEllipse a b) * S_real) := by
      linarith
    exact le_of_mul_le_mul_left this hNR
  have hdenom_pos : 0 < 𝒢        (1 / δ₁) + Real.pi * (1 + 1 / 𝒞         (2 * Real.pi)) + 𝒢        2 / 2 := by
    have hlog1 : 0 < 𝒢        (1 / δ₁) := 𝓈            ((one_lt_div hδ₁).mpr hδ₁_lt)
    have hlog2 : 0 < 𝒢        2 := 𝓈            (by norm_num)
    positivity
  have hE_nonneg : 0 ≤ expectedArea P X Y 1 1 (openEllipse a b) :=
    integral_nonneg fun _ => 𝒶                    
  have hstep : 4 * δ₁ * δ₂ ≤ expectedArea P X Y 1 1 (openEllipse a b) *
      ((4 * δ₁ * δ₂) * (1 + 1 / 𝒞         (2 * Real.pi) + 𝒢        (1 / δ₁) / Real.pi + 𝒢        2 / (2 * Real.pi))) :=
    hreal2.trans (mul_le_mul_of_nonneg_left hS_bound hE_nonneg)
  have hstep2 : 1 ≤ expectedArea P X Y 1 1 (openEllipse a b) *
      (1 + 1 / 𝒞         (2 * Real.pi) + 𝒢        (1 / δ₁) / Real.pi + 𝒢        2 / (2 * Real.pi)) := by
    have : (4 * δ₁ * δ₂) * 1 ≤ (4 * δ₁ * δ₂) * (expectedArea P X Y 1 1 (openEllipse a b) *
        (1 + 1 / 𝒞         (2 * Real.pi) + 𝒢        (1 / δ₁) / Real.pi + 𝒢        2 / (2 * Real.pi))) := by
      linarith
    exact le_of_mul_le_mul_left this (by positivity)
  rw [div_le_iff₀ hdenom_pos]
  have heq : (1 + 1 / 𝒞         (2 * Real.pi) + 𝒢        (1 / δ₁) / Real.pi + 𝒢        2 / (2 * Real.pi)) * Real.pi =
      𝒢        (1 / δ₁) + Real.pi * (1 + 1 / 𝒞         (2 * Real.pi)) + 𝒢        2 / 2 := by
    field_simp [𝒹.ne'          ]; ring
  calc Real.pi = 1 * Real.pi := (one_mul _).symm
    _ ≤ (expectedArea P X Y 1 1 (openEllipse a b) *
          (1 + 1 / 𝒞         (2 * Real.pi) + 𝒢        (1 / δ₁) / Real.pi + 𝒢        2 / (2 * Real.pi))) * Real.pi :=
        mul_le_mul_of_nonneg_right hstep2 𝒹.le          
    _ = expectedArea P X Y 1 1 (openEllipse a b) *
          (𝒢        (1 / δ₁) + Real.pi * (1 + 1 / 𝒞         (2 * Real.pi)) + 𝒢        2 / 2) := by
        rw [mul_assoc, heq]

lemma ennreal_amgm {lam : ℝ} (hlam : 0 < lam) (v : ℝ≥0∞) :
    v ≤ 𝒜              lam * v ^ 2 + 𝒜              (1 / (4 * lam)) := by
  by_cases hv : v = ⊤
  · rw [hv, 𝔲               (by norm_num : 2 ≠ 0),
      𝔹               (𝓔.mpr                  hlam).ne', top_add]
  · have hv' : v = 𝒜              v.toReal := (𝓎                     hv).symm
    rw [hv', ← 𝓱                  𝒶                    ,
      ← 𝒻                  hlam.le,
      ← 𝓊                  (by positivity) (by positivity)]
    apply 𝒯                       
    have hsq : 0 ≤ (𝒞         lam * v.toReal - 1 / (2 * 𝒞         lam)) ^ 2 := sq_nonneg _
    have h1 : 𝒞         lam * 𝒞         lam = lam := 𝓆                  hlam.le
    have hsne : 𝒞         lam ≠ 0 := (𝓏.mpr             hlam).ne'
    have h2 : (𝒞         lam * v.toReal - 1 / (2 * 𝒞         lam)) ^ 2 =
        lam * v.toReal ^ 2 - v.toReal + 1 / (4 * lam) := by
      have h3 : (𝒞         lam * v.toReal - 1 / (2 * 𝒞         lam)) ^ 2 =
          (𝒞         lam * 𝒞         lam) * v.toReal ^ 2 - v.toReal +
            1 / (4 * (𝒞         lam * 𝒞         lam)) := by
        field_simp [hsne]
        ring
      rw [h3, h1]
    linarith

set_option maxHeartbeats 800000 in
lemma upper_bound_disk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {δ K : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 2 ≤ K) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      expectedArea P X Y 1 1 (openDisk ε) ≤
        ((1 + δ + ε) * Real.pi * 𝒥        (2 / K)) /
          (𝒢        (1 / (2 * ε)) + 𝒢        (δ / (2 * K)) / 2) +
        (1 / 𝒢        (1 / ε)) * ε := by
  let C₂ : ℝ := (∫⁻ ω, (volume (scaledPath X Y ω 1 1 + openDisk 1)) ^ 2 ∂P).toReal
  have hC₂_lt : ∫⁻ ω, (volume (scaledPath X Y ω 1 1 + openDisk 1)) ^ 2 ∂P < ⊤ :=
    lintegral_area_sq_lt_top hX hY zero_lt_one
  have hC₂_nn : 0 ≤ C₂ := 𝒶                    
  -- Choose ε small enough so all inequalities hold
  have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 / 4 := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε h1 h2
    exact ⟨h1, h2.2⟩
  have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * K * (2 * ε) ^ 2 < δ / 2 := by
    have hcont : Continuous (fun ε : ℝ => 2 * K * (2 * ε) ^ 2) := by fun_prop
    have htend : Tendsto (fun ε : ℝ => 2 * K * (2 * ε) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact htend.eventually (Iio_mem_nhds (by positivity))
  have hev3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 1 ≤ K * (2 * ε) ^ 2 * (512 / ε ^ 3) := by
    have htend : Tendsto (fun ε : ℝ => 2048 * K / ε) (𝓝[>] 0) atTop := by
      refine Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
    filter_upwards [self_mem_nhdsWithin, htend.eventually_ge_atTop 1] with ε hε_mem hge
    have hε : 0 < ε := hε_mem
    have heq : K * (2 * ε) ^ 2 * (512 / ε ^ 3) = 2048 * K / ε := by
      field_simp [hε.ne']; ring
    linarith
  have hev4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (C₂ + 2 * (2048 / ε ^ 3 + 3)) * 𝒥        (-2 / ε) ≤
      (1 / 𝒢        (1 / ε)) * ε := by
    have htend : Tendsto (fun ε : ℝ => (C₂ + 2 * (2048 / ε ^ 3 + 3)) * 𝒥        (-2 / ε) *
        (𝒢        (1 / ε) / ε)) (𝓝[>] 0) (𝓝 0) := by
      have hdom : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          0 ≤ (C₂ + 2 * (2048 / ε ^ 3 + 3)) * 𝒥        (-2 / ε) * (𝒢        (1 / ε) / ε) ∧
          (C₂ + 2 * (2048 / ε ^ 3 + 3)) * 𝒥        (-2 / ε) * (𝒢        (1 / ε) / ε) ≤
            (C₂ + 2 * (2048 + 3)) * 720 * ε := by
        filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε_mem hε1
        have hε : 0 < ε := hε_mem
        have hε_lt1 : ε < 1 := hε1.2
        have hlog_pos : 0 ≤ 𝒢        (1 / ε) := 𝕡               ((one_le_div hε).mpr hε_lt1.le)
        have hlog_le : 𝒢        (1 / ε) ≤ 1 / ε := by
          have := 𝔁                          (one_div_pos.mpr hε)
          linarith
        have hexp_le : 𝒥        (-2 / ε) ≤ 720 * (ε / 2) ^ 6 := by
          have hx : 0 ≤ 2 / ε := by positivity
          have hsum := 𝔃                         hx 7
          have hterm : (2 / ε) ^ 6 / 720 ≤ 𝒥        (2 / ε) := by
            have hle := 𝔐                    (f := fun i => (2 / ε) ^ i / (i.factorial : ℝ))
              (fun i _ => by positivity) (by norm_num : (6 : ℕ) ∈ 𝓌            7)
            norm_num [𝔮            ] at hle
            linarith
          rw [neg_div, 𝔎           ]
          calc (𝒥        (2 / ε))⁻¹ ≤ ((2 / ε) ^ 6 / 720)⁻¹ := inv_anti₀ (by positivity) hterm
            _ = 720 * (ε / 2) ^ 6 := by field_simp [hε.ne']
        have hC_le : C₂ + 2 * (2048 / ε ^ 3 + 3) ≤ (C₂ + 2 * (2048 + 3)) / ε ^ 3 := by
          have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε_lt1.le
          have hε3pos : 0 < ε ^ 3 := by positivity
          rw [le_div_iff₀ hε3pos]
          nlinarith [div_mul_cancel₀ (2048 : ℝ) hε3pos.ne']
        refine ⟨by positivity, ?_⟩
        calc (C₂ + 2 * (2048 / ε ^ 3 + 3)) * 𝒥        (-2 / ε) * (𝒢        (1 / ε) / ε)
            ≤ ((C₂ + 2 * (2048 + 3)) / ε ^ 3) * (720 * (ε / 2) ^ 6) * ((1 / ε) / ε) := by
              gcongr
          _ = (C₂ + 2 * (2048 + 3)) * 720 * ε * (1 / 64) := by
              field_simp [hε.ne']; ring
          _ ≤ (C₂ + 2 * (2048 + 3)) * 720 * ε := by
              have : 0 ≤ (C₂ + 2 * (2048 + 3)) * 720 * ε := by positivity
              linarith
      refine squeeze_zero' (hdom.mono fun _ h => h.1) (hdom.mono fun _ h => h.2) ?_
      have hcont : Continuous (fun ε : ℝ => (C₂ + 2 * (2048 + 3)) * 720 * ε) := by fun_prop
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
      htend.eventually (Iio_mem_nhds zero_lt_one)] with ε hε_mem hε1 hlt
    have hε : 0 < ε := hε_mem
    have hlog_pos : 0 < 𝒢        (1 / ε) := 𝓈            ((one_lt_div hε).mpr hε1.2)
    have hmul : (C₂ + 2 * (2048 / ε ^ 3 + 3)) * 𝒥        (-2 / ε) * (𝒢        (1 / ε) / ε) ≤ 1 := hlt.le
    rw [← le_div_iff₀ (div_pos hlog_pos hε)] at hmul
    have hdiv : 1 / (𝒢        (1 / ε) / ε) = (1 / 𝒢        (1 / ε)) * ε := by
      field_simp [hlog_pos.ne', hε.ne']
    linarith
  have hev5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 1 / (2048 / ε ^ 3) ≤ ε := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε_mem hε1
    have hε : 0 < ε := hε_mem
    have hεlt : ε < 1 := hε1.2
    have : 1 / (2048 / ε ^ 3) = ε ^ 3 / 2048 := by field_simp [hε.ne']
    rw [this]
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hε3 : ε ^ 3 ≤ ε := by nlinarith
    linarith
  filter_upwards [hev1, hev2, hev3, hev4, hev5] with ε ⟨hε, hε4⟩ h2K hKr h4 h5
  let r : ℝ := 2 * ε
  have hr : 0 < r := by positivity
  let N : ℕ := 𝒽        (2048 / ε ^ 3) + 2
  have hN : 0 < N := by omega
  have hNR : (0 : ℝ) < N := 𝔒.mpr            hN
  have hN_ge : 2048 / ε ^ 3 ≤ (N : ℝ) := by
    have h1 := 𝓰           (2048 / ε ^ 3)
    have h2 : (𝒽        (2048 / ε ^ 3) : ℝ) ≤ N := by exact_mod_cast (by omega : 𝒽        (2048 / ε ^ 3) ≤ N)
    linarith
  have hN_le : (N : ℝ) ≤ 2048 / ε ^ 3 + 3 := by
    have h1 := 𝔜                   (by positivity : 0 ≤ 2048 / ε ^ 3)
    have h2 : (N : ℝ) = (𝒽        (2048 / ε ^ 3) : ℝ) + 2 := by exact_mod_cast rfl
    linarith
  let M : ℕ := 𝓀         (δ * (N : ℝ))
  let j₀ : ℕ := 𝒽        (K * r ^ 2 * (N : ℝ)) + 1
  have hj₀_ge : 1 ≤ j₀ := by omega
  have hKrN : 1 ≤ K * r ^ 2 * (N : ℝ) := by
    have hN512 : 512 / ε ^ 3 ≤ (N : ℝ) :=
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans hN_ge
    have : K * r ^ 2 * (512 / ε ^ 3) ≤ K * r ^ 2 * (N : ℝ) := by gcongr
    linarith
  have hj₀_le_2 : (j₀ : ℝ) ≤ 2 * K * r ^ 2 * (N : ℝ) := by
    have h1 := 𝔜                   (by positivity : 0 ≤ K * r ^ 2 * (N : ℝ))
    have h2 : (j₀ : ℝ) = (𝒽        (K * r ^ 2 * (N : ℝ)) : ℝ) + 1 := by exact_mod_cast rfl
    have hKrN2 : 2 ≤ K * r ^ 2 * (N : ℝ) := by
      have : K * r ^ 2 * (2048 / ε ^ 3) = 8192 * K / ε := by
        simp only [r]; field_simp [hε.ne']; ring
      have : 8192 * K / ε ≥ 2 := by
        rw [ge_iff_le, le_div_iff₀ hε]; linarith
      have : K * r ^ 2 * (2048 / ε ^ 3) ≤ K * r ^ 2 * (N : ℝ) := by gcongr
      linarith
    linarith
  have hM1_ge : δ * (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
    push_cast; exact (𝓑                    (δ * (N : ℝ))).le
  have hj₀_le_M : j₀ ≤ M := by
    have h1 : (j₀ : ℝ) < δ * (N : ℝ) := by
      have : 2 * K * r ^ 2 * (N : ℝ) < (δ / 2) * (N : ℝ) :=
        mul_lt_mul_of_pos_right h2K hNR
      linarith
    have h2 : (j₀ : ℝ) < ((M + 1 : ℕ) : ℝ) := h1.trans_le hM1_ge
    have h3 : j₀ < M + 1 := by exact_mod_cast h2
    omega
  -- Now split Ω into good modulus and bad modulus!
  let B : Set Ω := {ω | ∃ (k : Fin N) (t : ℝ≥0), ((k.1 : ℝ) / N ≤ t ∧ (t : ℝ) ≤ (k.1 + 1 : ℝ) / N) ∧
    (ε / 𝒞         2 < |X t ω - X ⟨(k.1 : ℝ) / N, by positivity⟩ ω| ∨
      ε / 𝒞         2 < |Y t ω - Y ⟨(k.1 : ℝ) / N, by positivity⟩ ω|)}
  let Bm : Set Ω := toMeasurable P B
  let t : Fin (N + 1) → ℝ≥0 := fun i => ⟨(i.1 : ℝ) / N, by positivity⟩
  have hgood : ∀ ω, ω ∉ Bm →
      scaledPath X Y ω 1 1 + openDisk ε ⊆
        ⋃ k : Fin (N + 1), (fun z : Plane => z + (X (t k) ω, Y (t k) ω)) '' openDisk r := by
    intro ω hω
    have hωB : ω ∉ B := fun h => hω (subset_toMeasurable P B h)
    rintro ⟨x, y⟩ ⟨⟨x₁, y₁⟩, ⟨s, hs, hpath⟩, ⟨x₂, y₂⟩, hdisk, hadd⟩
    simp only [one_mul, Prod.mk.injEq] at hpath
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hadd
    -- Find k : Fin N such that k/N ≤ s ≤ (k+1)/N
    let k0 : ℕ := min (𝓀         ((s : ℝ) * N)) (N - 1)
    have hk0 : k0 < N := by
      have : k0 ≤ N - 1 := min_le_right _ _
      omega
    have hs_lo : (k0 : ℝ) / N ≤ (s : ℝ) := by
      rw [div_le_iff₀ hNR]
      have : (k0 : ℝ) ≤ (𝓀         ((s : ℝ) * N) : ℝ) := by exact_mod_cast min_le_left _ _
      exact this.trans (𝓪            (by positivity))
    have hs_hi : (s : ℝ) ≤ (k0 + 1 : ℝ) / N := by
      rw [le_div_iff₀ hNR]
      by_cases hfl : 𝓀         ((s : ℝ) * N) ≤ N - 1
      · have hk0_eq : k0 = 𝓀         ((s : ℝ) * N) := min_eq_left hfl
        rw [hk0_eq]
        exact (𝓑                    ((s : ℝ) * N)).le
      · push Not at hfl
        have hk0_eq : k0 = N - 1 := min_eq_right hfl.le
        rw [hk0_eq, 𝓫            (by omega : 1 ≤ N), 𝔓           ]
        have hs1 : (s : ℝ) ≤ 1 := hs.2
        linarith [mul_le_mul_of_nonneg_right hs1 hNR.le]
    have hnot : ¬ (ε / 𝒞         2 < |X s ω - X ⟨(k0 : ℝ) / N, by positivity⟩ ω| ∨
        ε / 𝒞         2 < |Y s ω - Y ⟨(k0 : ℝ) / N, by positivity⟩ ω|) :=
      fun hor => hωB ⟨⟨k0, hk0⟩, s, ⟨hs_lo, hs_hi⟩, hor⟩
    push Not at hnot
    refine 𝒬.mpr              ⟨⟨k0, 𝓂                 hk0⟩,
      (x - X (t ⟨k0, 𝓂                 hk0⟩) ω, y - Y (t ⟨k0, 𝓂                 hk0⟩) ω), ?_, ?_⟩
    · show (x - X (t ⟨k0, 𝓂                 hk0⟩) ω) ^ 2 +
        (y - Y (t ⟨k0, 𝓂                 hk0⟩) ω) ^ 2 < r ^ 2
      let dx := X s ω - X ⟨(k0 : ℝ) / N, by positivity⟩ ω
      let dy := Y s ω - Y ⟨(k0 : ℝ) / N, by positivity⟩ ω
      have hdx2 : dx ^ 2 ≤ ε ^ 2 / 2 := by
        rw [← sq_abs dx]
        have := pow_le_pow_left₀ (abs_nonneg dx) hnot.1 2
        simpa [div_pow, 𝓘            (by norm_num : (0 : ℝ) ≤ 2)] using this
      have hdy2 : dy ^ 2 ≤ ε ^ 2 / 2 := by
        rw [← sq_abs dy]
        have := pow_le_pow_left₀ (abs_nonneg dy) hnot.2 2
        simpa [div_pow, 𝓘            (by norm_num : (0 : ℝ) ≤ 2)] using this
      have hx_eq : x - X (t ⟨k0, 𝓂                 hk0⟩) ω = dx + x₂ := by
        simp only [dx, t]; linarith
      have hy_eq : y - Y (t ⟨k0, 𝓂                 hk0⟩) ω = dy + y₂ := by
        simp only [dy, t]; linarith
      rw [hx_eq, hy_eq]
      have hd : x₂ ^ 2 + y₂ ^ 2 < ε ^ 2 := hdisk
      have hr2 : r ^ 2 = 4 * ε ^ 2 := by simp [r]; ring
      rw [hr2]
      nlinarith [sq_nonneg (dx - x₂), sq_nonneg (dy - y₂)]
    · ext <;> simp
  -- Bound the integral via good part + bad part (using AM-GM on bad part!)
  let lam : ℝ := 𝒥        (-2 / ε)
  have hlam_pos : 0 < lam := 𝓵            _
  have hpoint_split : ∀ ω, volume (scaledPath X Y ω 1 1 + openDisk ε) ≤
      volume (⋃ k : Fin (N + 1), (fun z : Plane => z + (X (t k) ω, Y (t k) ω)) '' openDisk r) +
      𝒜              lam * (volume (scaledPath X Y ω 1 1 + openDisk 1)) ^ 2 +
      Bm.indicator (fun _ => 𝒜              (1 / (4 * lam))) ω := by
    intro ω
    by_cases hω : ω ∈ Bm
    · rw [𝒰                    hω]
      have hmono : volume (scaledPath X Y ω 1 1 + openDisk ε) ≤
          volume (scaledPath X Y ω 1 1 + openDisk 1) :=
        measure_mono (𝒪                       fun z hz => by
          show z.1 ^ 2 + z.2 ^ 2 < 1 ^ 2
          have hz' : z.1 ^ 2 + z.2 ^ 2 < ε ^ 2 := hz
          have : ε ^ 2 < 1 ^ 2 := by nlinarith
          linarith)
      refine hmono.trans ?_
      exact (ennreal_amgm hlam_pos _).trans (by rw [add_assoc]; exact le_add_self)
    · exact (measure_mono (hgood ω hω)).trans (le_self_add.trans le_self_add)
  -- Bound the bad event probability
  have hcond_mod : 512 ≤ (N : ℝ) * (ε / 𝒞         2) ^ 2 := by
    have hsq : (ε / 𝒞         2) ^ 2 = ε ^ 2 / 2 := by
      rw [div_pow, 𝓘            (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsq]
    have h1 : (2048 / ε ^ 3) * (ε ^ 2 / 2) ≤ (N : ℝ) * (ε ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hN_ge (by positivity)
    have h2 : (2048 / ε ^ 3) * (ε ^ 2 / 2) = 1024 / ε := by field_simp [hε.ne']; ring
    have h3 : 512 ≤ 1024 / ε := by rw [le_div_iff₀ hε]; linarith
    linarith
  have hPBm : P Bm ≤ 𝒜              (8 * (N : ℝ) * 𝒥        (-4 / ε)) := by
    rw [measure_toMeasurable]
    refine (modulus_tail_bound hX hY hN (by positivity) hcond_mod).trans ?_
    apply 𝒯                       
    apply mul_le_mul_of_nonneg_left (𝓒.mpr               ?_) (by positivity)
    have hsq : (ε / 𝒞         2) ^ 2 = ε ^ 2 / 2 := by
      rw [div_pow, 𝓘            (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsq]
    have h1 : (2048 / ε ^ 3) * (ε ^ 2 / 2) ≤ (N : ℝ) * (ε ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hN_ge (by positivity)
    have h2 : (2048 / ε ^ 3) * (ε ^ 2 / 2) = 1024 / ε := by field_simp [hε.ne']; ring
    have h3 : 4 / ε ≤ (N : ℝ) * (ε ^ 2 / 2) / 256 := by
      rw [div_le_div_iff₀ hε (by norm_num)]
      have : 1024 ≤ (N : ℝ) * (ε ^ 2 / 2) * ε := by
        have := mul_le_mul_of_nonneg_right h1 hε.le
        rw [h2, div_mul_cancel₀ _ hε.ne'] at this
        exact this
      linarith
    rw [neg_div, neg_mul, neg_div]
    linarith
  -- Bound the good discrete part
  have hdisc_up := discrete_first_hit_upper hX hY hXY (M := M) hN hr
  -- Lower bound the sum in hdisc_up
  have hsum_low : 𝒜              ((N : ℝ) * (𝒥        (-2 / K) / (2 * Real.pi)) *
      (2 * 𝒢        (1 / r) + 𝒢        (δ / (2 * K)))) ≤
      ∑ j ∈ 𝒦          1 M,
        𝒜              (𝒥        (-2 * r ^ 2 / ((j : ℝ) / N)) / (2 * Real.pi * ((j : ℝ) / N))) := by
    have hsub : 𝒦          j₀ M ⊆ 𝒦          1 M := 𝕒                     hj₀_ge le_rfl
    calc _ ≤ ∑ j ∈ 𝒦          j₀ M,
            𝒜              (𝒥        (-2 * r ^ 2 / ((j : ℝ) / N)) / (2 * Real.pi * ((j : ℝ) / N))) := by
          rw [← 𝓼                            (fun j _ => by positivity)]
          apply 𝒯                       
          have hterm : ∀ j ∈ 𝒦          j₀ M,
              (N : ℝ) * (𝒥        (-2 / K) / (2 * Real.pi)) * (1 / j) ≤
              𝒥        (-2 * r ^ 2 / ((j : ℝ) / N)) / (2 * Real.pi * ((j : ℝ) / N)) := by
            intro j hj
            have hj_ge : (j₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (𝒲.mp              hj).1
            have hjpos : (0 : ℝ) < j := by linarith [show (1 : ℝ) ≤ j₀ by exact_mod_cast hj₀_ge]
            have hKr_le : K * r ^ 2 ≤ (j : ℝ) / N := by
              rw [le_div_iff₀ hNR]
              have h1 : K * r ^ 2 * (N : ℝ) ≤ (𝒽        (K * r ^ 2 * (N : ℝ)) : ℝ) := 𝓰           _
              have h2 : (𝒽        (K * r ^ 2 * (N : ℝ)) : ℝ) ≤ (j₀ : ℝ) := by
                exact_mod_cast 𝔙           _
              linarith
            have hexp_ge : 𝒥        (-2 / K) ≤ 𝒥        (-2 * r ^ 2 / ((j : ℝ) / N)) := by
              apply 𝓒.mpr              
              have hdiv : 2 * r ^ 2 / ((j : ℝ) / N) ≤ 2 / K := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
              rw [neg_div, neg_mul, neg_div]
              linarith
            have heq : (N : ℝ) * (𝒥        (-2 / K) / (2 * Real.pi)) * (1 / j) =
                𝒥        (-2 / K) / (2 * Real.pi * ((j : ℝ) / N)) := by
              field_simp [hNR.ne', hjpos.ne', 𝒹.ne'          ]
            rw [heq]
            exact div_le_div_of_nonneg_right hexp_ge (by positivity)
          have hlog_ge : 2 * 𝒢        (1 / r) + 𝒢        (δ / (2 * K)) ≤
              𝒢        (((M + 1 : ℕ) : ℝ) / j₀) := by
            have hdiv : δ / (2 * K * r ^ 2) ≤ ((M + 1 : ℕ) : ℝ) / j₀ := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have h1 := 𝔩               (by positivity) hdiv
            have h2 : 𝒢        (δ / (2 * K * r ^ 2)) =
                2 * 𝒢        (1 / r) + 𝒢        (δ / (2 * K)) := by
              have hrew : δ / (2 * K * r ^ 2) = (δ / (2 * K)) * (1 / r) ^ 2 := by
                field_simp [hr.ne', show K ≠ 0 by linarith]
              rw [hrew, 𝓧            (by positivity) (by positivity), 𝔍           ]
              ring
            linarith
          calc (N : ℝ) * (𝒥        (-2 / K) / (2 * Real.pi)) *
                (2 * 𝒢        (1 / r) + 𝒢        (δ / (2 * K)))
              ≤ (N : ℝ) * (𝒥        (-2 / K) / (2 * Real.pi)) *
                  𝒢        (((M + 1 : ℕ) : ℝ) / j₀) := by gcongr
            _ ≤ (N : ℝ) * (𝒥        (-2 / K) / (2 * Real.pi)) *
                  ∑ j ∈ 𝒦          j₀ M, (1 : ℝ) / j := by
                gcongr; exact log_le_sum_inv hj₀_ge hj₀_le_M
            _ = ∑ j ∈ 𝒦          j₀ M, (N : ℝ) * (𝒥        (-2 / K) / (2 * Real.pi)) * (1 / j) := by
                rw [𝓍             ]
            _ ≤ ∑ j ∈ 𝒦          j₀ M,
                  𝒥        (-2 * r ^ 2 / ((j : ℝ) / N)) / (2 * Real.pi * ((j : ℝ) / N)) :=
                𝒴                 hterm
      _ ≤ _ := 𝓽                           hsub
  -- Combine discrete bound + AM-GM bound
  have hlog_pos : 0 < 𝒢        (1 / r) + 𝒢        (δ / (2 * K)) / 2 := by
    have h1 : 1 < δ / (2 * K * r ^ 2) := by
      rw [one_lt_div (by positivity)]
      linarith
    have h2 : 0 < 𝒢        (δ / (2 * K * r ^ 2)) := 𝓈            h1
    have hrew : δ / (2 * K * r ^ 2) = (δ / (2 * K)) * (1 / r) ^ 2 := by
      field_simp [hr.ne', show K ≠ 0 by linarith]
    rw [hrew, 𝓧            (by positivity) (by positivity), 𝔍           ] at h2
    linarith
  have hdisc_real : (∫⁻ ω, volume (⋃ k : Fin (N + 1),
        (fun z : Plane => z + (X (t k) ω, Y (t k) ω)) '' openDisk r) ∂P).toReal ≤
      ((1 + δ + ε) * Real.pi * 𝒥        (2 / K)) /
        (𝒢        (1 / r) + 𝒢        (δ / (2 * K)) / 2) := by
    rw [lintegral_volume_finset_open_eq hX hY t (isOpen_openDisk r)]
    let I := ∫⁻ z : Plane, P {ω | ∃ k : Fin (N + 1), (z.1 - X (t k) ω, z.2 - Y (t k) ω) ∈ openDisk r} ∂volume
    let L : ℝ := (N : ℝ) * (𝒥        (-2 / K) / (2 * Real.pi)) *
      (2 * 𝒢        (1 / r) + 𝒢        (δ / (2 * K)))
    have hL_pos : 0 < L := by
      have : 0 < 2 * 𝒢        (1 / r) + 𝒢        (δ / (2 * K)) := by linarith
      positivity
    have hIL : I * 𝒜              L ≤ ((N + M + 1 : ℕ) : ℝ≥0∞) :=
      (by gcongr : I * 𝒜              L ≤ _).trans hdisc_up
    have hI_ne : I ≠ ⊤ := by
      intro htop
      rw [htop, 𝔟               (𝓔.mpr                  hL_pos).ne'] at hIL
      exact absurd hIL (by simp)
    have hreal := 𝒸                   (by simp : ((N + M + 1 : ℕ) : ℝ≥0∞) ≠ ⊤) hIL
    rw [𝓃                 , 𝒳                     hL_pos.le, 𝔄                     ] at hreal
    have hNM1 : ((N + M + 1 : ℕ) : ℝ) ≤ (1 + δ + ε) * (N : ℝ) := by
      have hM_le : (M : ℝ) ≤ δ * (N : ℝ) := 𝓪            (by positivity)
      have h1N : (1 : ℝ) / N ≤ ε := by
        have : 1 / (N : ℝ) ≤ 1 / (2048 / ε ^ 3) := one_div_le_one_div_of_le (by positivity) hN_ge
        linarith
      have h1N' : (1 : ℝ) ≤ ε * (N : ℝ) := (div_le_iff₀ hNR).mp h1N
      push_cast
      linarith
    have hstep : I.toReal * L ≤ (1 + δ + ε) * (N : ℝ) := hreal.trans hNM1
    rw [le_div_iff₀ hlog_pos]
    have hL_eq : L = (N : ℝ) * (𝒥        (-2 / K) / Real.pi) *
        (𝒢        (1 / r) + 𝒢        (δ / (2 * K)) / 2) := by
      simp only [L]; field_simp [𝒹.ne'          ]
    rw [hL_eq] at hstep
    have hstep2 : I.toReal * (𝒥        (-2 / K) / Real.pi) *
        (𝒢        (1 / r) + 𝒢        (δ / (2 * K)) / 2) ≤ 1 + δ + ε := by
      have : (N : ℝ) * (I.toReal * (𝒥        (-2 / K) / Real.pi) *
          (𝒢        (1 / r) + 𝒢        (δ / (2 * K)) / 2)) ≤ (N : ℝ) * (1 + δ + ε) := by
        linarith
      exact le_of_mul_le_mul_left this hNR
    have hmul := mul_le_mul_of_nonneg_right hstep2 (by positivity : 0 ≤ Real.pi * 𝒥        (2 / K))
    have hcancel : (𝒥        (-2 / K) / Real.pi) * (Real.pi * 𝒥        (2 / K)) = 1 := by
      rw [div_mul_eq_mul_div, mul_comm (Real.pi), ← mul_assoc, ← 𝓨           ]
      have : -2 / K + 2 / K = 0 := by ring
      rw [this, 𝕤            , one_mul, div_self 𝒹.ne'          ]
    calc I.toReal * (𝒢        (1 / r) + 𝒢        (δ / (2 * K)) / 2)
        = (I.toReal * (𝒥        (-2 / K) / Real.pi) *
            (𝒢        (1 / r) + 𝒢        (δ / (2 * K)) / 2)) * (Real.pi * 𝒥        (2 / K)) := by
          have : I.toReal * (𝒢        (1 / r) + 𝒢        (δ / (2 * K)) / 2) *
              ((𝒥        (-2 / K) / Real.pi) * (Real.pi * 𝒥        (2 / K))) =
              (I.toReal * (𝒥        (-2 / K) / Real.pi) *
                (𝒢        (1 / r) + 𝒢        (δ / (2 * K)) / 2)) * (Real.pi * 𝒥        (2 / K)) := by ring
          rw [← this, hcancel, mul_one]
      _ ≤ (1 + δ + ε) * (Real.pi * 𝒥        (2 / K)) := hmul
      _ = (1 + δ + ε) * Real.pi * 𝒥        (2 / K) := by ring
  -- Now finish expectedArea ≤ hdisc_real + error
  rw [expectedArea_eq_toReal_lintegral hX hY (isOpen_openDisk ε) hε 𝓶             ]
  have hlint_le : ∫⁻ ω, volume (scaledPath X Y ω 1 1 + openDisk ε) ∂P ≤
      (∫⁻ ω, volume (⋃ k : Fin (N + 1), (fun z : Plane => z + (X (t k) ω, Y (t k) ω)) '' openDisk r) ∂P) +
      𝒜              lam * (∫⁻ ω, (volume (scaledPath X Y ω 1 1 + openDisk 1)) ^ 2 ∂P) +
      𝒜              (1 / (4 * lam)) * P Bm := by
    calc ∫⁻ ω, volume (scaledPath X Y ω 1 1 + openDisk ε) ∂P
        ≤ ∫⁻ ω, (volume (⋃ k : Fin (N + 1), (fun z : Plane => z + (X (t k) ω, Y (t k) ω)) '' openDisk r) +
            𝒜              lam * (volume (scaledPath X Y ω 1 1 + openDisk 1)) ^ 2 +
            Bm.indicator (fun _ => 𝒜              (1 / (4 * lam))) ω) ∂P :=
          lintegral_mono hpoint_split
      _ = (∫⁻ ω, (volume (⋃ k : Fin (N + 1), (fun z : Plane => z + (X (t k) ω, Y (t k) ω)) '' openDisk r) +
            𝒜              lam * (volume (scaledPath X Y ω 1 1 + openDisk 1)) ^ 2) ∂P) +
            ∫⁻ ω, Bm.indicator (fun _ => 𝒜              (1 / (4 * lam))) ω ∂P := by
          rw [lintegral_add_right _ (measurable_const.indicator (measurableSet_toMeasurable P B))]
      _ = (∫⁻ ω, volume (⋃ k : Fin (N + 1), (fun z : Plane => z + (X (t k) ω, Y (t k) ω)) '' openDisk r) ∂P) +
            𝒜              lam * (∫⁻ ω, (volume (scaledPath X Y ω 1 1 + openDisk 1)) ^ 2 ∂P) +
            𝒜              (1 / (4 * lam)) * P Bm := by
          rw [lintegral_add_right' _ (((aemeasurable_volume_open hX hY (isOpen_openDisk 1)).pow_const 2).const_mul _),
            lintegral_const_mul'' _ ((aemeasurable_volume_open hX hY (isOpen_openDisk 1)).pow_const 2),
            lintegral_indicator (measurableSet_toMeasurable P B), setLIntegral_const]
  have h1_ne : (∫⁻ ω, volume (⋃ k : Fin (N + 1),
      (fun z : Plane => z + (X (t k) ω, Y (t k) ω)) '' openDisk r) ∂P) ≠ ⊤ := by
    rw [lintegral_volume_finset_open_eq hX hY t (isOpen_openDisk r)]
    intro htop
    have hL_pos : 0 < (N : ℝ) * (𝒥        (-2 / K) / (2 * Real.pi)) *
        (2 * 𝒢        (1 / r) + 𝒢        (δ / (2 * K))) := by
      have : 0 < 2 * 𝒢        (1 / r) + 𝒢        (δ / (2 * K)) := by linarith
      positivity
    have hIL := (by gcongr : _ * 𝒜              ((N : ℝ) * (𝒥        (-2 / K) / (2 * Real.pi)) *
        (2 * 𝒢        (1 / r) + 𝒢        (δ / (2 * K)))) ≤ _).trans hdisc_up
    rw [htop, 𝔟               (𝓔.mpr                  hL_pos).ne'] at hIL
    exact absurd hIL (by simp)
  have h2_ne : 𝒜              lam * (∫⁻ ω, (volume (scaledPath X Y ω 1 1 + openDisk 1)) ^ 2 ∂P) ≠ ⊤ :=
    𝓋                  𝒷                     hC₂_lt.ne
  have h3_ne : 𝒜              (1 / (4 * lam)) * P Bm ≠ ⊤ :=
    𝓋                  𝒷                     (measure_ne_top _ _)
  have htoR := 𝒸                   (𝓗.mpr                  ⟨𝓗.mpr                  ⟨h1_ne, h2_ne⟩, h3_ne⟩) hlint_le
  rw [𝔔                  (𝓗.mpr                  ⟨h1_ne, h2_ne⟩) h3_ne,
    𝔔                  h1_ne h2_ne, 𝓃                 , 𝓃                 ,
    𝒳                     hlam_pos.le, 𝒳                     (by positivity)] at htoR
  have herr_le : lam * C₂ + 1 / (4 * lam) * (P Bm).toReal ≤ (1 / 𝒢        (1 / ε)) * ε := by
    have hPBm_real : (P Bm).toReal ≤ 8 * (N : ℝ) * 𝒥        (-4 / ε) := by
      have := 𝒸                   𝒷                     hPBm
      rwa [𝒳                     (by positivity)] at this
    have hterm2 : 1 / (4 * lam) * (P Bm).toReal ≤ 2 * (N : ℝ) * lam := by
      calc 1 / (4 * lam) * (P Bm).toReal
          ≤ 1 / (4 * lam) * (8 * (N : ℝ) * 𝒥        (-4 / ε)) := by gcongr
        _ = 2 * (N : ℝ) * lam := by
            have hexp4 : 𝒥        (-4 / ε) = lam * lam := by
              simp only [lam, ← 𝓨           ]; congr 1; ring
            rw [hexp4]
            field_simp [hlam_pos.ne']
            ring
    calc lam * C₂ + 1 / (4 * lam) * (P Bm).toReal
        ≤ lam * C₂ + 2 * (N : ℝ) * lam := by linarith
      _ = (C₂ + 2 * (N : ℝ)) * lam := by ring
      _ ≤ (C₂ + 2 * (2048 / ε ^ 3 + 3)) * lam := by gcongr
      _ ≤ (1 / 𝒢        (1 / ε)) * ε := h4
  linarith

lemma tendsto_div_add_const_atTop {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) (C : ℝ) :
    Tendsto (fun u => f u / (f u + C)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun u => C / f u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hf
  have h1 : Tendsto (fun u => (1 + C / f u)⁻¹) atTop (𝓝 1) := by
    have hadd : Tendsto (fun u => (1 : ℝ) + C / f u) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h0
    simpa using hadd.inv₀ (by norm_num)
  refine h1.congr' ?_
  filter_upwards [hf.eventually_gt_atTop (max 0 (-C))] with u hu
  have hp1 : 0 < f u := (le_max_left _ _).trans_lt hu
  have hp2 : 0 < f u + C := by
    have := (le_max_right (0 : ℝ) (-C)).trans_lt hu
    linarith
  have heq : 1 + C / f u = (f u + C) / f u := by field_simp [hp1.ne']
  rw [heq, inv_div]

lemma conjunct_one_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {R γ₁ γ₂ : ℝ} (hR : 0 < R) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hle : γ₁ ≤ γ₂) :
    Tendsto (fun u : ℝ => expectedSausage P X Y R γ₁ γ₂ u *
      (min γ₁ γ₂ * 𝒢        u) / (Real.pi * u ^ (γ₁ + γ₂))) atTop (𝓝 1) := by
  rw [min_eq_left hle]
  have hrew : ∀ᶠ u : ℝ in atTop,
      expectedSausage P X Y R γ₁ γ₂ u * (γ₁ * 𝒢        u) / (Real.pi * u ^ (γ₁ + γ₂)) =
      expectedArea P X Y 1 1 (openEllipse (R / u ^ γ₁) (R / u ^ γ₂)) * (γ₁ * 𝒢        u) / Real.pi := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    unfold expectedSausage
    rw [expectedArea_scale P X Y (𝒩                    hu γ₁) (𝒩                    hu γ₂) hR,
      ← 𝕝             hu]
    have hupos : 0 < u ^ (γ₁ + γ₂) := 𝒩                    hu _
    field_simp [hupos.ne', 𝒹.ne'          ]
  rw [tendsto_congr' hrew]
  -- Show liminf ≥ 1 and limsup ≤ 1 via tendsto_order
  rw [tendsto_order]
  constructor
  · intro c hc
    -- Lower bound: for u large, expectedArea * (γ₁ * log u) / π > c
    let C₀ : ℝ := Real.pi * (1 + 1 / 𝒞         (2 * Real.pi)) + 𝒢        2 / 2 + 𝒢        (𝒞         2 / R)
    have htend_low : Tendsto (fun u : ℝ => (γ₁ * 𝒢        u) / (γ₁ * 𝒢        u + C₀)) atTop (𝓝 1) :=
      tendsto_div_add_const_atTop (Tendsto.const_mul_atTop hγ₁ 𝓩                     ) C₀
    have htend_eps : Tendsto (fun u : ℝ => R / u ^ γ₁) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hγ₁)
    filter_upwards [eventually_gt_atTop (1 : ℝ), htend_eps.eventually (Iio_mem_nhds zero_lt_one),
      htend_low.eventually (Ioi_mem_nhds hc)] with u hu1 hlt1 hgt_c
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have ha : 0 < R / u ^ γ₁ := div_pos hR (𝒩                    hu0 γ₁)
    have hb : 0 < R / u ^ γ₂ := div_pos hR (𝒩                    hu0 γ₂)
    have hba : R / u ^ γ₂ ≤ R / u ^ γ₁ :=
      div_le_div_of_nonneg_left hR.le (𝒩                    hu0 γ₁)
        (𝓷                                hu1.le hle)
    have hlb := lower_bound_ellipse hX hY hXY ha hb hba hlt1
    have hlog_eq : 𝒢        (1 / ((R / u ^ γ₁) / 𝒞         2)) =
        γ₁ * 𝒢        u + 𝒢        (𝒞         2 / R) := by
      have hrew1 : 1 / ((R / u ^ γ₁) / 𝒞         2) = u ^ γ₁ * (𝒞         2 / R) := by
        have : u ^ γ₁ ≠ 0 := (𝒩                    hu0 γ₁).ne'
        field_simp [hR.ne', this]
      rw [hrew1, 𝓧            (𝒩                    hu0 γ₁).ne' (by positivity),
        𝔇             hu0]
    have hdenom_eq : 𝒢        (1 / ((R / u ^ γ₁) / 𝒞         2)) +
        Real.pi * (1 + 1 / 𝒞         (2 * Real.pi)) + 𝒢        2 / 2 = γ₁ * 𝒢        u + C₀ := by
      rw [hlog_eq]; simp only [C₀]; ring
    rw [hdenom_eq] at hlb
    have hlog_pos : 0 < γ₁ * 𝒢        u := mul_pos hγ₁ (𝓈            hu1)
    have hcalc : (γ₁ * 𝒢        u) / (γ₁ * 𝒢        u + C₀) ≤
        expectedArea P X Y 1 1 (openEllipse (R / u ^ γ₁) (R / u ^ γ₂)) * (γ₁ * 𝒢        u) / Real.pi := by
      have h1 := mul_le_mul_of_nonneg_right hlb hlog_pos.le
      have h2 := div_le_div_of_nonneg_right h1 𝒹.le          
      have hlhs : Real.pi / (γ₁ * 𝒢        u + C₀) * (γ₁ * 𝒢        u) / Real.pi =
          (γ₁ * 𝒢        u) / (γ₁ * 𝒢        u + C₀) := by
        field_simp [𝒹.ne'          ]
      linarith
    exact hgt_c.trans_le hcalc
  · intro c hc
    -- Upper bound: pick δ > 0 and K ≥ 2 so that (1 + δ) * exp(2 / K) < c
    have hpos_c : 0 < c := zero_lt_one.trans hc
    -- Choose δ = min (1/2) ((c - 1) / 4) and K large enough
    let δ : ℝ := min (1 / 2) ((c - 1) / 4)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h1δ_lt : 1 + δ < (1 + c) / 2 := by
      have : δ ≤ (c - 1) / 4 := min_le_right _ _
      linarith
    have hratio : 1 < ((1 + c) / 2) / (1 + δ) := (one_lt_div (by linarith)).mpr h1δ_lt
    let K : ℝ := max 2 (4 / 𝒢        (((1 + c) / 2) / (1 + δ)))
    have hK : 2 ≤ K := le_max_left _ _
    have hprod_lt : (1 + δ) * 𝒥        (2 / K) < c := by
      have hlog_pos : 0 < 𝒢        (((1 + c) / 2) / (1 + δ)) := 𝓈            hratio
      have h2K : 2 / K < 𝒢        (((1 + c) / 2) / (1 + δ)) := by
        have hKge : 4 / 𝒢        (((1 + c) / 2) / (1 + δ)) ≤ K := le_max_right _ _
        have hKpos : 0 < K := by linarith
        rw [div_lt_iff₀ hKpos]
        have : 4 ≤ K * 𝒢        (((1 + c) / 2) / (1 + δ)) := (div_le_iff₀ hlog_pos).mp hKge
        linarith
      have hexp : 𝒥        (2 / K) < ((1 + c) / 2) / (1 + δ) := by
        calc 𝒥        (2 / K) < 𝒥        (𝒢        (((1 + c) / 2) / (1 + δ))) := 𝕥.mpr               h2K
          _ = ((1 + c) / 2) / (1 + δ) := 𝕦            (by positivity)
      have h1 : (1 + δ) * 𝒥        (2 / K) < (1 + c) / 2 := by
        have := mul_lt_mul_of_pos_left hexp (by linarith : 0 < 1 + δ)
        rwa [mul_div_cancel₀ _ (by linarith : (1 + δ) ≠ 0)] at this
      linarith
    have htend_eps : Tendsto (fun u : ℝ => R / u ^ γ₁) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hγ₁)) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact div_pos hR (𝒩                    hu γ₁)
    have hup := htend_eps.eventually (upper_bound_disk hX hY hXY hδ0 hδ1 hK)
    have htend_rhs : Tendsto (fun u : ℝ =>
        (((1 + δ + R / u ^ γ₁) * Real.pi * 𝒥        (2 / K)) /
          (𝒢        (1 / (2 * (R / u ^ γ₁))) + 𝒢        (δ / (2 * K)) / 2) +
          (1 / 𝒢        (1 / (R / u ^ γ₁))) * (R / u ^ γ₁)) *
        (γ₁ * 𝒢        u) / Real.pi) atTop (𝓝 ((1 + δ) * 𝒥        (2 / K))) := by
      have hlog : Tendsto (fun u : ℝ => γ₁ * 𝒢        u) atTop atTop :=
        Tendsto.const_mul_atTop hγ₁ 𝓩                     
      have hterm1 : Tendsto (fun u : ℝ =>
          (1 + δ + R / u ^ γ₁) * 𝒥        (2 / K) *
          ((γ₁ * 𝒢        u) / (γ₁ * 𝒢        u + 𝒢        (1 / (2 * R)) + 𝒢        (δ / (2 * K)) / 2)))
          atTop (𝓝 ((1 + δ) * 𝒥        (2 / K))) := by
        have hA : Tendsto (fun u : ℝ => (1 + δ + R / u ^ γ₁) * 𝒥        (2 / K))
            atTop (𝓝 ((1 + δ) * 𝒥        (2 / K))) := by
          have h0 : Tendsto (fun u : ℝ => R / u ^ γ₁) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hγ₁)
          simpa using (tendsto_const_nhds.add h0).mul_const (𝒥        (2 / K))
        have hB : Tendsto (fun u : ℝ => (γ₁ * 𝒢        u) /
            (γ₁ * 𝒢        u + (𝒢        (1 / (2 * R)) + 𝒢        (δ / (2 * K)) / 2))) atTop (𝓝 1) :=
          tendsto_div_add_const_atTop hlog _
        simpa [add_assoc] using hA.mul hB
      have hterm2 : Tendsto (fun u : ℝ =>
          (1 / (γ₁ * 𝒢        u + 𝒢        (1 / R))) * (R / u ^ γ₁) * (γ₁ * 𝒢        u) / Real.pi)
          atTop (𝓝 0) := by
        have hB : Tendsto (fun u : ℝ => (γ₁ * 𝒢        u) / (γ₁ * 𝒢        u + 𝒢        (1 / R)))
            atTop (𝓝 1) :=
          tendsto_div_add_const_atTop hlog _
        have h0 : Tendsto (fun u : ℝ => R / u ^ γ₁) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hγ₁)
        have hmul : Tendsto (fun u : ℝ => (R / u ^ γ₁) * ((γ₁ * 𝒢        u) / (γ₁ * 𝒢        u + 𝒢        (1 / R))) / Real.pi)
            atTop (𝓝 0) := by
          simpa using (h0.mul hB).div_const Real.pi
        refine hmul.congr fun u => ?_
        ring
      have hsum : Tendsto (fun u : ℝ =>
          (1 + δ + R / u ^ γ₁) * 𝒥        (2 / K) *
            ((γ₁ * 𝒢        u) / (γ₁ * 𝒢        u + 𝒢        (1 / (2 * R)) + 𝒢        (δ / (2 * K)) / 2)) +
          (1 / (γ₁ * 𝒢        u + 𝒢        (1 / R))) * (R / u ^ γ₁) * (γ₁ * 𝒢        u) / Real.pi)
          atTop (𝓝 ((1 + δ) * 𝒥        (2 / K))) := by
        simpa using hterm1.add hterm2
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have h1 : 𝒢        (1 / (2 * (R / u ^ γ₁))) = γ₁ * 𝒢        u + 𝒢        (1 / (2 * R)) := by
        have hrew1 : 1 / (2 * (R / u ^ γ₁)) = u ^ γ₁ * (1 / (2 * R)) := by
          have : u ^ γ₁ ≠ 0 := (𝒩                    hu γ₁).ne'
          field_simp [hR.ne', this]
        rw [hrew1, 𝓧            (𝒩                    hu γ₁).ne' (by positivity), 𝔇             hu]
      have h2 : 𝒢        (1 / (R / u ^ γ₁)) = γ₁ * 𝒢        u + 𝒢        (1 / R) := by
        have hrew2 : 1 / (R / u ^ γ₁) = u ^ γ₁ * (1 / R) := by
          have : u ^ γ₁ ≠ 0 := (𝒩                    hu γ₁).ne'
          field_simp [hR.ne', this]
        rw [hrew2, 𝓧            (𝒩                    hu γ₁).ne' (by positivity), 𝔇             hu]
      rw [h1, h2]
      field_simp [𝒹.ne'          ]
    filter_upwards [eventually_gt_atTop (1 : ℝ), hup, htend_rhs.eventually (Iio_mem_nhds hprod_lt)] with u hu1 hup_u hrhs_u
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have ha : 0 < R / u ^ γ₁ := div_pos hR (𝒩                    hu0 γ₁)
    have hb : 0 < R / u ^ γ₂ := div_pos hR (𝒩                    hu0 γ₂)
    have hba : R / u ^ γ₂ ≤ R / u ^ γ₁ :=
      div_le_div_of_nonneg_left hR.le (𝒩                    hu0 γ₁)
        (𝓷                                hu1.le hle)
    have hmono : expectedArea P X Y 1 1 (openEllipse (R / u ^ γ₁) (R / u ^ γ₂)) ≤
        expectedArea P X Y 1 1 (openDisk (R / u ^ γ₁)) := by
      rw [expectedArea_eq_toReal_lintegral hX hY (isOpen_openEllipse ha hb) ha
            (openEllipse_subset_openDisk ha hb hba),
          expectedArea_eq_toReal_lintegral hX hY (isOpen_openDisk _) ha 𝓶             ]
      have hlt_top : ∫⁻ ω, volume (scaledPath X Y ω 1 1 + openDisk (R / u ^ γ₁)) ∂P < ⊤ := by
        have hsq := lintegral_area_sq_lt_top hX hY ha
        have hle2 : ∀ ω, volume (scaledPath X Y ω 1 1 + openDisk (R / u ^ γ₁)) ≤
            1 + (volume (scaledPath X Y ω 1 1 + openDisk (R / u ^ γ₁))) ^ 2 := by
          intro ω
          rcases le_or_gt (volume (scaledPath X Y ω 1 1 + openDisk (R / u ^ γ₁))) 1 with h | h
          · exact h.trans le_self_add
          · exact (by rw [sq]; exact le_mul_of_one_le_right zero_le h.le : _ ≤ _ ^ 2).trans le_add_self
        calc _ ≤ ∫⁻ ω, (1 + (volume (scaledPath X Y ω 1 1 + openDisk (R / u ^ γ₁))) ^ 2) ∂P :=
              lintegral_mono hle2
          _ = 1 * P 𝓹        + ∫⁻ ω, (volume (scaledPath X Y ω 1 1 + openDisk (R / u ^ γ₁))) ^ 2 ∂P := by
              rw [lintegral_add_left measurable_const, lintegral_const]
          _ < ⊤ := 𝒾.mpr                  ⟨by simp, hsq⟩
      exact 𝒸                   hlt_top.ne
        (lintegral_mono fun ω => measure_mono (𝒪                       (openEllipse_subset_openDisk ha hb hba)))
    have hlog_pos : 0 < γ₁ * 𝒢        u := mul_pos hγ₁ (𝓈            hu1)
    have hcomb := hmono.trans hup_u
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcomb hlog_pos.le) 𝒹.le          
    exact hmul.trans_lt hrhs_u

lemma conjunct_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {R : ℝ} (hR : 0 < R) :
    ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → 0 < γ₂ →
      Tendsto (fun u : ℝ => expectedSausage P X Y R γ₁ γ₂ u *
        (min γ₁ γ₂ * 𝒢        u) / (Real.pi * u ^ (γ₁ + γ₂))) atTop (𝓝 1) := by
  intro γ₁ γ₂ hγ₁ hγ₂
  rcases le_total γ₁ γ₂ with hle | hle
  · exact conjunct_one_of_le hX hY hXY hR hγ₁ hγ₂ hle
  · have hswap : (fun u : ℝ => expectedSausage P X Y R γ₁ γ₂ u *
        (min γ₁ γ₂ * 𝒢        u) / (Real.pi * u ^ (γ₁ + γ₂))) =
        (fun u : ℝ => expectedSausage P Y X R γ₂ γ₁ u *
          (min γ₂ γ₁ * 𝒢        u) / (Real.pi * u ^ (γ₂ + γ₁))) := by
      ext u
      unfold expectedSausage
      rw [expectedArea_swap P X Y (u ^ γ₁) (u ^ γ₂) (openDisk R), swap_openDisk,
        min_comm γ₁ γ₂, add_comm γ₁ γ₂]
    rw [hswap]
    exact conjunct_one_of_le hY hX hXY.symm hR hγ₂ hγ₁ hle

/-! ### Section 7: Zero Area of Brownian Path and Conjuncts 2, 3, 4 -/

lemma volume_scaledPath_ae_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P) :
    ∀ᵐ ω ∂P, volume (scaledPath X Y ω 1 1) = 0 := by
  have h1 := conjunct_one hX hY hXY zero_lt_one 1 1 zero_lt_one zero_lt_one
  have hzero : Tendsto (fun u : ℝ => expectedArea P X Y 1 1 (openDisk (1 / u))) atTop (𝓝 0) := by
    have hlog : Tendsto (fun u : ℝ => Real.pi / 𝒢        u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop 𝓩                     
    have hprod := h1.mul hlog
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hlog0 : 𝒢        u ≠ 0 := (𝓈            hu).ne'
    unfold expectedSausage
    rw [𝕛            , expectedArea_scale P X Y hu0 hu0 zero_lt_one]
    have hell : openEllipse (1 / u) (1 / u) = openDisk (1 / u) := by
      ext ⟨x, y⟩
      simp only [openEllipse, openDisk, 𝓁                ]
      have hpos : 0 < (1 / u) ^ 2 := by positivity
      rw [div_pow x, div_pow y, ← add_div, div_lt_one hpos]
    rw [hell, min_self, one_mul]
    have h2 : u ^ ((1 : ℝ) + 1) = u * u := by
      norm_num; rw [sq]
    rw [h2]
    field_simp [hu0.ne', hlog0, 𝒹.ne'          ]
  -- For each n ≥ 1, volume(scaledPath) ≤ volume(scaledPath + openDisk (1 / n))
  have hlint_zero : ∫⁻ ω, volume (scaledPath X Y ω 1 1) ∂P = 0 := by
    refine le_antisymm ?_ zero_le
    have hle : ∀ u : ℝ, 1 < u →
        ∫⁻ ω, volume (scaledPath X Y ω 1 1) ∂P ≤
          𝒜              (expectedArea P X Y 1 1 (openDisk (1 / u))) := by
      intro u hu
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hsub : ∀ ω, scaledPath X Y ω 1 1 ⊆ scaledPath X Y ω 1 1 + openDisk (1 / u) := by
        intro ω z hz
        refine ⟨z, hz, (0, 0), ?_, by simp⟩
        show (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < (1 / u) ^ 2
        simp; positivity
      rw [expectedArea_eq_toReal_lintegral hX hY (isOpen_openDisk _) (one_div_pos.mpr hu0) 𝓶             ]
      have hlt_top : ∫⁻ ω, volume (scaledPath X Y ω 1 1 + openDisk (1 / u)) ∂P < ⊤ := by
        have hsq := lintegral_area_sq_lt_top hX hY (one_div_pos.mpr hu0)
        have hle2 : ∀ ω, volume (scaledPath X Y ω 1 1 + openDisk (1 / u)) ≤
            1 + (volume (scaledPath X Y ω 1 1 + openDisk (1 / u))) ^ 2 := by
          intro ω
          rcases le_or_gt (volume (scaledPath X Y ω 1 1 + openDisk (1 / u))) 1 with h | h
          · exact h.trans le_self_add
          · exact (by rw [sq]; exact le_mul_of_one_le_right zero_le h.le : _ ≤ _ ^ 2).trans le_add_self
        calc _ ≤ ∫⁻ ω, (1 + (volume (scaledPath X Y ω 1 1 + openDisk (1 / u))) ^ 2) ∂P :=
              lintegral_mono hle2
          _ = 1 * P 𝓹        + ∫⁻ ω, (volume (scaledPath X Y ω 1 1 + openDisk (1 / u))) ^ 2 ∂P := by
              rw [lintegral_add_left measurable_const, lintegral_const]
          _ < ⊤ := 𝒾.mpr                  ⟨by simp, hsq⟩
      rw [𝓎                     hlt_top.ne]
      exact lintegral_mono fun ω => measure_mono (hsub ω)
    have htend_enn : Tendsto (fun u : ℝ => 𝒜              (expectedArea P X Y 1 1 (openDisk (1 / u))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, 𝔶                  ] using
        (𝕁.tendsto                         0).comp hzero
    exact ge_of_tendsto htend_enn (Eventually.mono (eventually_gt_atTop (1 : ℝ)) hle)
  have hmeas_path : AEMeasurable (fun ω => volume (scaledPath X Y ω 1 1)) P := by
    -- scaledPath = ⋂ n : ℕ, scaledPath + openDisk (1 / (n + 1)) for continuous paths!
    have heq : (fun ω => volume (scaledPath X Y ω 1 1)) =ᵐ[P]
        (fun ω => ⨅ n : ℕ, volume (scaledPath X Y ω 1 1 + openDisk (1 / ((n : ℝ) + 1)))) := by
      filter_upwards [hX.cont, hY.cont] with ω hXc hYc
      have hcomp : IsCompact (scaledPath X Y ω 1 1) := by
        unfold scaledPath
        exact isCompact_Icc.image (by fun_prop)
      have hinter : scaledPath X Y ω 1 1 = ⋂ n : ℕ, (scaledPath X Y ω 1 1 + openDisk (1 / ((n : ℝ) + 1))) := by
        ext z
        simp only [𝔂             ]
        constructor
        · intro hz n
          refine ⟨z, hz, (0, 0), ?_, by simp⟩
          show (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2
          simp; positivity
        · intro hz
          by_contra hnot
          have hclosed : IsClosed (scaledPath X Y ω 1 1) := hcomp.isClosed
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z hnot
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
          obtain ⟨p, hp, q, hq, hpq⟩ := hz n
          have hdist : dist p z < δ := by
            have hq2 : q.1 ^ 2 + q.2 ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 := hq
            have hq1 : |q.1| < 1 / ((n : ℝ) + 1) := by
              have : q.1 ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 := by linarith [sq_nonneg q.2]
              have h := sq_lt_sq.mp (by rwa [← sq_abs q.1, ← sq_abs (1 / ((n : ℝ) + 1)),
                abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))] at this)
              rwa [abs_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))] at h
            have hq2' : |q.2| < 1 / ((n : ℝ) + 1) := by
              have : q.2 ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 := by linarith [sq_nonneg q.1]
              have h := sq_lt_sq.mp (by rwa [← sq_abs q.2, ← sq_abs (1 / ((n : ℝ) + 1)),
                abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))] at this)
              rwa [abs_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))] at h
            rw [Prod.dist_eq, 𝔏           , 𝔏           ]
            have hpz1 : p.1 - z.1 = -q.1 := by
              have := congrArg Prod.fst hpq; dsimp at this; linarith
            have hpz2 : p.2 - z.2 = -q.2 := by
              have := congrArg Prod.snd hpq; dsimp at this; linarith
            rw [hpz1, hpz2, abs_neg, abs_neg]
            exact max_lt (hq1.trans hn) (hq2'.trans hn)
          exact hball hdist hp
      have hanti : Antitone (fun n : ℕ => scaledPath X Y ω 1 1 + openDisk (1 / ((n : ℝ) + 1))) := by
        intro m n hmn
        refine 𝒪                       fun w hw => ?_
        show w.1 ^ 2 + w.2 ^ 2 < (1 / ((m : ℝ) + 1)) ^ 2
        have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        have hle2 : (1 / ((n : ℝ) + 1)) ^ 2 ≤ (1 / ((m : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle1 2
        have hw' : w.1 ^ 2 + w.2 ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 := hw
        linarith
      have hfin0 : volume (scaledPath X Y ω 1 1 + openDisk (1 / ((0 : ℕ) + 1))) ≠ ⊤ := by
        have hcomp2 : IsCompact (scaledPath X Y ω 1 1 + Metric.closedBall (0 : Plane) 2) :=
          hcomp.add (isCompact_closedBall 0 2)
        have hsub2 : scaledPath X Y ω 1 1 + openDisk (1 / ((0 : ℕ) + 1)) ⊆
            scaledPath X Y ω 1 1 + Metric.closedBall (0 : Plane) 2 := by
          refine 𝒪                       fun w hw => ?_
          rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
          have hw1 : w.1 ^ 2 + w.2 ^ 2 < 1 := by simpa [openDisk] using hw
          have ha : |w.1| ≤ 2 := by nlinarith [sq_abs w.1, sq_nonneg w.2]
          have hb : |w.2| ≤ 2 := by nlinarith [sq_abs w.2, sq_nonneg w.1]
          exact max_le (by simpa using ha) (by simpa using hb)
        exact (lt_of_le_of_lt (measure_mono hsub2) hcomp2.measure_lt_top).ne
      conv_lhs => rw [hinter]
      rw [hanti.measure_iInter (fun n => (isOpen_openDisk _).add_left.measurableSet.nullMeasurableSet)
        ⟨0, hfin0⟩]
    exact (AEMeasurable.iInf fun n => aemeasurable_volume_open hX hY (isOpen_openDisk _)).congr heq.symm
  exact (lintegral_eq_zero_iff' hmeas_path).mp hlint_zero

set_option maxHeartbeats 800000 in
lemma conjunct_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {R : ℝ} (hR : 0 < R) :
    0 < expectedArea P X Y 1 1 (horizontalSegment R) ∧
      ∀ γ : ℝ, 0 < γ →
        Tendsto (fun u : ℝ => expectedSausage P X Y R 0 γ u / u ^ γ) atTop
          (𝓝 (expectedArea P X Y 1 1 (horizontalSegment R))) := by
  have hzero := volume_scaledPath_ae_zero hX hY hXY
  have hdom_int := integrable_area_openDisk hX hY hR
  -- First prove pointwise convergence of volume(scaledPath + openEllipse R (R / u^γ))
  -- to volume(scaledPath + horizontalSegment R) for P-a.e. ω!
  have hpt : ∀ γ : ℝ, 0 < γ → ∀ᵐ ω ∂P,
      Tendsto (fun u : ℝ => (volume (scaledPath X Y ω 1 1 + openEllipse R (R / u ^ γ))).toReal)
        atTop (𝓝 (volume (scaledPath X Y ω 1 1 + horizontalSegment R)).toReal) := by
    intro γ hγ
    filter_upwards [hX.cont, hY.cont, hzero] with ω hXc hYc hvol0
    have hcomp : IsCompact (scaledPath X Y ω 1 1) := by
      unfold scaledPath
      exact isCompact_Icc.image (by fun_prop)
    have hfin1 : volume (scaledPath X Y ω 1 1 + openDisk R) < ⊤ := by
      have hcomp2 : IsCompact (scaledPath X Y ω 1 1 + Metric.closedBall (0 : Plane) (R + 1)) :=
        hcomp.add (isCompact_closedBall 0 (R + 1))
      refine lt_of_le_of_lt (measure_mono (𝒪                       fun w hw => ?_)) hcomp2.measure_lt_top
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      have hw1 : w.1 ^ 2 + w.2 ^ 2 < R ^ 2 := hw
      have ha : |w.1| ≤ R + 1 := by nlinarith [sq_abs w.1, sq_nonneg w.2]
      have hb : |w.2| ≤ R + 1 := by nlinarith [sq_abs w.2, sq_nonneg w.1]
      exact max_le (by simpa using ha) (by simpa using hb)
    -- Use sequence u ≥ 1 via monotone intersection on Ici (1 : ℝ)
    let S : Set.Ici (1 : ℝ) → Set Plane := fun u =>
      scaledPath X Y ω 1 1 + openEllipse R (R / (u.1) ^ γ)
    have hS_anti : Antitone S := by
      intro u v huv
      refine 𝒪                       fun w hw => ?_
      show (w.1 / R) ^ 2 + (w.2 / (R / u.1 ^ γ)) ^ 2 < 1
      have hu0 : 0 < u.1 := zero_lt_one.trans_le u.2
      have hv0 : 0 < v.1 := zero_lt_one.trans_le v.2
      have hle : u.1 ^ γ ≤ v.1 ^ γ := 𝕜                 hu0.le huv hγ.le
      have h1 : (w.2 / (R / u.1 ^ γ)) ^ 2 = (u.1 ^ γ * w.2 / R) ^ 2 := by
        field_simp [hR.ne', (𝒩                    hu0 γ).ne']
      have h2 : (w.2 / (R / v.1 ^ γ)) ^ 2 = (v.1 ^ γ * w.2 / R) ^ 2 := by
        field_simp [hR.ne', (𝒩                    hv0 γ).ne']
      have hle2 : (u.1 ^ γ * w.2 / R) ^ 2 ≤ (v.1 ^ γ * w.2 / R) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, mul_pow]
        gcongr
      have hw' : (w.1 / R) ^ 2 + (w.2 / (R / v.1 ^ γ)) ^ 2 < 1 := hw
      linarith
    have hS_meas : ∀ u : Set.Ici (1 : ℝ), NullMeasurableSet (S u) volume := fun u =>
      (isOpen_openEllipse hR (div_pos hR (𝒩                    (zero_lt_one.trans_le u.2) γ))).add_left.measurableSet.nullMeasurableSet
    have hS_fin : ∃ u : Set.Ici (1 : ℝ), volume (S u) ≠ ⊤ := by
      refine ⟨⟨1, 𝓢.mpr           le_rfl⟩, ?_⟩
      have hsub : S ⟨1, 𝓢.mpr           le_rfl⟩ ⊆ scaledPath X Y ω 1 1 + openDisk R := by
        refine 𝒪                       ?_
        simpa [𝔬            , div_one] using openEllipse_subset_openDisk hR hR le_rfl
      exact (lt_of_le_of_lt (measure_mono hsub) hfin1).ne
    have htend_sub := tendsto_measure_iInter_atTop hS_meas hS_anti hS_fin
    -- Compute volume (⋂ u, S u) = volume (scaledPath + horizontalSegment R)
    have hinter_lo : scaledPath X Y ω 1 1 + (Set.Ioo (-R) R ×ˢ ({0} : Set ℝ)) ⊆ ⋂ u, S u := by
      rintro z ⟨p, hp, ⟨x, y⟩, ⟨hx, hy⟩, hpq⟩
      rw [𝓇                    ] at hy
      dsimp only at hx hy hpq
      subst hy
      rw [𝔂             ]
      intro u
      refine ⟨p, hp, (x, 0), ?_, hpq⟩
      show (x / R) ^ 2 + (0 / (R / u.1 ^ γ)) ^ 2 < 1
      rw [zero_div, zero_pow two_ne_zero, add_zero, div_pow, div_lt_one (by positivity)]
      have hxa : |x| < R := abs_lt.mpr hx
      rw [← sq_abs x, ← sq_abs R, abs_of_pos hR]
      exact pow_lt_pow_left₀ hxa (abs_nonneg x) two_ne_zero
    have hinter_hi : ⋂ u, S u ⊆ scaledPath X Y ω 1 1 + horizontalSegment R := by
      intro z hz
      rw [𝔂             ] at hz
      have hseq : ∀ n : ℕ, ∃ p ∈ scaledPath X Y ω 1 1, ∃ q ∈ openEllipse R (R / ((n + 1 : ℝ)) ^ γ), p + q = z := by
        intro n
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        exact hz ⟨(n : ℝ) + 1, 𝓢.mpr           hn1⟩
      choose p hp q hq hpq using hseq
      obtain ⟨p₀, hp₀, φ, hφ, hp_tend⟩ := hcomp.tendsto_subseq hp
      have hq_tend : Tendsto (fun n => q (φ n)) atTop (𝓝 (z - p₀)) := by
        have heq : (fun n => q (φ n)) = fun n => z - p (φ n) := by
          funext n; rw [← hpq (φ n), add_sub_cancel_left]
        rw [heq]
        exact tendsto_const_nhds.sub hp_tend
      refine ⟨p₀, hp₀, z - p₀, ?_, add_sub_cancel p₀ z⟩
      show (z - p₀).1 ∈ Set.Icc (-R) R ∧ (z - p₀).2 ∈ ({0} : Set ℝ)
      have hq1_le : ∀ n, |(q (φ n)).1| ≤ R := by
        intro n
        have h : ((q (φ n)).1 / R) ^ 2 + ((q (φ n)).2 / (R / ((φ n : ℝ) + 1) ^ γ)) ^ 2 < 1 := hq (φ n)
        have h1 : ((q (φ n)).1 / R) ^ 2 < 1 := by linarith [sq_nonneg ((q (φ n)).2 / (R / ((φ n : ℝ) + 1) ^ γ))]
        rw [div_pow, div_lt_one (by positivity)] at h1
        have h2 := sq_lt_sq.mp h1
        exact (by rwa [abs_of_pos hR] at h2 : |(q (φ n)).1| < R).le
      have hq2_le : ∀ n, |(q (φ n)).2| ≤ R / ((φ n : ℝ) + 1) ^ γ := by
        intro n
        have h : ((q (φ n)).1 / R) ^ 2 + ((q (φ n)).2 / (R / ((φ n : ℝ) + 1) ^ γ)) ^ 2 < 1 := hq (φ n)
        have hpos : 0 < R / ((φ n : ℝ) + 1) ^ γ := div_pos hR (𝒩                    (by positivity) γ)
        have h1 : ((q (φ n)).2 / (R / ((φ n : ℝ) + 1) ^ γ)) ^ 2 < 1 := by
          linarith [sq_nonneg ((q (φ n)).1 / R)]
        rw [div_pow, div_lt_one (by positivity)] at h1
        have h2 := sq_lt_sq.mp h1
        exact (by rwa [abs_of_pos hpos] at h2 : |(q (φ n)).2| < R / ((φ n : ℝ) + 1) ^ γ).le
      constructor
      · have ht1 : Tendsto (fun n => |(q (φ n)).1|) atTop (𝓝 |(z - p₀).1|) :=
          (continuous_abs.comp continuous_fst).continuousAt.tendsto.comp hq_tend
        exact abs_le.mp (le_of_tendsto ht1 (Eventually.of_forall hq1_le))
      · rw [𝓇                    ]
        have ht2 : Tendsto (fun n => |(q (φ n)).2|) atTop (𝓝 |(z - p₀).2|) :=
          (continuous_abs.comp continuous_snd).continuousAt.tendsto.comp hq_tend
        have h0 : Tendsto (fun n => R / ((φ n : ℝ) + 1) ^ γ) atTop (𝓝 0) := by
          have hφ_atTop : Tendsto (fun n => ((φ n : ℝ) + 1)) atTop atTop :=
            (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds
          exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hγ).comp hφ_atTop)
        have hle0 : |(z - p₀).2| ≤ 0 := le_of_tendsto_of_tendsto ht2 h0 (Eventually.of_forall hq2_le)
        exact abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
    have hdiff_zero : volume (scaledPath X Y ω 1 1 + horizontalSegment R) =
        volume (⋂ u, S u) := by
      refine le_antisymm ?_ (measure_mono hinter_hi)
      have hsub : scaledPath X Y ω 1 1 + horizontalSegment R ⊆
          (⋂ u, S u) ∪ ((fun z : Plane => z + (-R, 0)) '' scaledPath X Y ω 1 1) ∪
            ((fun z : Plane => z + (R, 0)) '' scaledPath X Y ω 1 1) := by
        rintro z ⟨p, hp, ⟨x, y⟩, ⟨⟨hx1, hx2⟩, hy⟩, hpq⟩
        rw [𝓇                    ] at hy
        dsimp only at hx1 hx2 hy hpq
        subst hy
        rcases eq_or_lt_of_le hx1 with rfl | hx1'
        · left; right; exact ⟨p, hp, hpq⟩
        · rcases eq_or_lt_of_le hx2 with rfl | hx2'
          · right; exact ⟨p, hp, hpq⟩
          · left; left; exact hinter_lo ⟨p, hp, (x, 0), ⟨⟨hx1', hx2'⟩, rfl⟩, hpq⟩
      calc volume (scaledPath X Y ω 1 1 + horizontalSegment R)
          ≤ volume (⋂ u, S u) + volume ((fun z : Plane => z + (-R, 0)) '' scaledPath X Y ω 1 1) +
              volume ((fun z : Plane => z + (R, 0)) '' scaledPath X Y ω 1 1) :=
            (measure_mono hsub).trans ((measure_union_le _ _).trans
              (add_le_add (measure_union_le _ _) le_rfl))
        _ = volume (⋂ u, S u) + 0 + 0 := by
            rw [volume_image_add_right, volume_image_add_right, hvol0]
        _ = volume (⋂ u, S u) := by simp
    rw [← hdiff_zero] at htend_sub
    have hfin_seg : volume (scaledPath X Y ω 1 1 + horizontalSegment R) ≠ ⊤ := by
      have hle : volume (scaledPath X Y ω 1 1 + horizontalSegment R) ≤ volume (S ⟨1, 𝓢.mpr           le_rfl⟩) := by
        rw [hdiff_zero]; exact measure_mono (Set.iInter_subset S ⟨1, 𝓢.mpr           le_rfl⟩)
      exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr (by
        have hsub : S ⟨1, 𝓢.mpr           le_rfl⟩ ⊆ scaledPath X Y ω 1 1 + openDisk R := by
          refine 𝒪                       ?_
          simpa [𝔬            , div_one] using openEllipse_subset_openDisk hR hR le_rfl
        exact (lt_of_le_of_lt (measure_mono hsub) hfin1).ne))).ne
    have htend_real : Tendsto (fun u : Set.Ici (1 : ℝ) => (volume (S u)).toReal)
        atTop (𝓝 (volume (scaledPath X Y ω 1 1 + horizontalSegment R)).toReal) :=
      (𝔴                      hfin_seg).comp htend_sub
    rw [Metric.tendsto_atTop] at htend_real ⊢
    intro ε hε
    obtain ⟨⟨u₀, hu₀⟩, hu₀_spec⟩ := htend_real ε hε
    refine ⟨u₀, fun u hu => ?_⟩
    exact hu₀_spec ⟨u, hu₀.trans hu⟩ hu
  -- Now prove the limit for any γ > 0 via Dominated Convergence!
  have hlim : ∀ γ : ℝ, 0 < γ →
      Tendsto (fun u : ℝ => expectedSausage P X Y R 0 γ u / u ^ γ) atTop
        (𝓝 (expectedArea P X Y 1 1 (horizontalSegment R))) := by
    intro γ hγ
    have hrew : ∀ᶠ u : ℝ in atTop,
        expectedSausage P X Y R 0 γ u / u ^ γ =
          expectedArea P X Y 1 1 (openEllipse R (R / u ^ γ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      unfold expectedSausage
      rw [𝔪             , expectedArea_scale P X Y zero_lt_one (𝒩                    hu γ) hR,
        one_mul, div_one, mul_div_cancel_left₀ _ (𝒩                    hu γ).ne']
    rw [tendsto_congr' hrew]
    unfold expectedArea
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω => (volume (scaledPath X Y ω 1 1 + openDisk R)).toReal) ?_ ?_ hdom_int (hpt γ hγ)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact (aemeasurable_volume_open hX hY (isOpen_openEllipse hR
        (div_pos hR (𝒩                    hu γ)))).ennreal_toReal.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      filter_upwards [ae_lt_top' (aemeasurable_volume_open hX hY (isOpen_openDisk R))
        (by
          have hsq := lintegral_area_sq_lt_top hX hY hR
          have hle2 : ∀ ω, volume (scaledPath X Y ω 1 1 + openDisk R) ≤
              1 + (volume (scaledPath X Y ω 1 1 + openDisk R)) ^ 2 := by
            intro ω
            rcases le_or_gt (volume (scaledPath X Y ω 1 1 + openDisk R)) 1 with h | h
            · exact h.trans le_self_add
            · exact (by rw [sq]; exact le_mul_of_one_le_right zero_le h.le : _ ≤ _ ^ 2).trans le_add_self
          exact (lt_of_le_of_lt (lintegral_mono hle2) (by
            rw [lintegral_add_left measurable_const, lintegral_const]
            exact 𝒾.mpr                  ⟨by simp, hsq⟩)).ne)] with ω hωfin
      rw [𝓲                   𝒶                    ]
      have hu0 : 0 < u := zero_lt_one.trans_le hu
      have h1le : 1 ≤ u ^ γ := 𝕞                hu hγ.le
      have hsub : openEllipse R (R / u ^ γ) ⊆ openDisk R :=
        openEllipse_subset_openDisk hR (div_pos hR (𝒩                    hu0 γ))
          (div_le_self hR.le h1le)
      exact 𝒸                   hωfin.ne (measure_mono (𝒪                       hsub))
  -- Finally prove 0 < expectedArea P X Y 1 1 (horizontalSegment R)!
  refine ⟨?_, hlim⟩
  -- For continuous ω, volume(scaledPath + horizontalSegment R) ≥ 2 * R * |Y 1 ω - Y 0 ω|
  have hlower : ∀ᵐ ω ∂P,
      2 * R * |Y 1 ω| ≤ (volume (scaledPath X Y ω 1 1 + horizontalSegment R)).toReal := by
    filter_upwards [hX.cont, hY.cont, hY.eval_zero_ae_eq_zero,
      ae_lt_top' (aemeasurable_volume_open hX hY (isOpen_openDisk (R + 1)))
        (by
          have hsq := lintegral_area_sq_lt_top hX hY (by positivity : 0 < R + 1)
          have hle2 : ∀ ω, volume (scaledPath X Y ω 1 1 + openDisk (R + 1)) ≤
              1 + (volume (scaledPath X Y ω 1 1 + openDisk (R + 1))) ^ 2 := by
            intro ω
            rcases le_or_gt (volume (scaledPath X Y ω 1 1 + openDisk (R + 1))) 1 with h | h
            · exact h.trans le_self_add
            · exact (by rw [sq]; exact le_mul_of_one_le_right zero_le h.le : _ ≤ _ ^ 2).trans le_add_self
          exact (lt_of_le_of_lt (lintegral_mono hle2) (by
            rw [lintegral_add_left measurable_const, lintegral_const]
            exact 𝒾.mpr                  ⟨by simp, hsq⟩)).ne)] with ω hXc hYc hY0 hfin
    have hcomp : IsCompact (scaledPath X Y ω 1 1 + horizontalSegment R) := by
      have hc1 : IsCompact (scaledPath X Y ω 1 1) := by
        unfold scaledPath; exact isCompact_Icc.image (by fun_prop)
      have hc2 : IsCompact (horizontalSegment R) := isCompact_Icc.prod isCompact_singleton
      exact hc1.add hc2
    have hmeas_S : MeasurableSet (scaledPath X Y ω 1 1 + horizontalSegment R) :=
      hcomp.isClosed.measurableSet
    have hfin_S : volume (scaledPath X Y ω 1 1 + horizontalSegment R) ≠ ⊤ :=
      hcomp.measure_lt_top.ne
    have henn : 𝒜              (2 * R * |Y 1 ω|) ≤
        volume (scaledPath X Y ω 1 1 + horizontalSegment R) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas_S]
      let a := min 0 (Y 1 ω)
      let b := max 0 (Y 1 ω)
      have hslice : ∀ y ∈ Set.Icc a b,
          𝒜              (2 * R) ≤ volume {x : ℝ | (x, y) ∈ scaledPath X Y ω 1 1 + horizontalSegment R} := by
        intro y hy
        -- By IVT on Y · ω over [0, 1]
        have hY_mem : y ∈ (Y · ω) '' Set.Icc 0 1 := by
          rcases le_total 0 (Y 1 ω) with hle | hle
          · have ha : a = 0 := min_eq_left hle
            have hb : b = Y 1 ω := max_eq_right hle
            rw [ha, hb] at hy
            have hy' : y ∈ Set.Icc (Y 0 ω) (Y 1 ω) := by rwa [hY0]
            exact intermediate_value_Icc zero_le_one hYc.continuousOn hy'
          · have ha : a = Y 1 ω := min_eq_right hle
            have hb : b = 0 := max_eq_left hle
            rw [ha, hb] at hy
            have hy' : y ∈ Set.Icc (Y 1 ω) (Y 0 ω) := by rwa [hY0]
            exact intermediate_value_Icc' zero_le_one hYc.continuousOn hy'
        obtain ⟨t, ht, hYt⟩ := hY_mem
        have hsub : Set.Icc (X t ω - R) (X t ω + R) ⊆
            {x : ℝ | (x, y) ∈ scaledPath X Y ω 1 1 + horizontalSegment R} := by
          intro x hx
          refine ⟨(X t ω, Y t ω), ⟨t, ht, by simp⟩, (x - X t ω, 0), ?_, ?_⟩
          · exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
          · ext <;> simp [hYt]
        refine le_trans ?_ (measure_mono hsub)
        rw [𝔨              ]
        apply 𝒯                       
        linarith
      calc 𝒜              (2 * R * |Y 1 ω|)
          = 𝒜              (2 * R) * volume (Set.Icc a b) := by
            rw [𝔨              , ← 𝒻                  (by positivity)]
            congr 1
            have hab : b - a = |Y 1 ω| := by
              rcases le_total 0 (Y 1 ω) with h | h
              · simp [a, b, min_eq_left h, max_eq_right h, abs_of_nonneg h]
              · simp [a, b, min_eq_right h, max_eq_left h, abs_of_nonpos h]
            rw [hab]
        _ = ∫⁻ _ in Set.Icc a b, 𝒜              (2 * R) ∂volume := by rw [setLIntegral_const]
        _ ≤ ∫⁻ y in Set.Icc a b, volume {x : ℝ | (x, y) ∈ scaledPath X Y ω 1 1 + horizontalSegment R} ∂volume :=
            setLIntegral_mono' measurableSet_Icc (fun y hy => hslice y hy)
        _ ≤ ∫⁻ y, volume {x : ℝ | (x, y) ∈ scaledPath X Y ω 1 1 + horizontalSegment R} ∂volume :=
            setLIntegral_le_lintegral _ _
    have hto := 𝒸                   hfin_S henn
    rwa [𝒳                     (by positivity)] at hto
  have hint_seg : Integrable (fun ω => (volume (scaledPath X Y ω 1 1 + horizontalSegment R)).toReal) P := by
    have hmeas_seg : AEStronglyMeasurable (fun ω => (volume (scaledPath X Y ω 1 1 + horizontalSegment R)).toReal) P :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun u => (aemeasurable_volume_open hX hY (isOpen_openEllipse hR
          (div_pos hR (𝒩                    (zero_lt_one.trans_le (le_max_left 1 u)) 1)))).ennreal_toReal.aestronglyMeasurable)
        (by
          filter_upwards [hpt 1 zero_lt_one] with ω hω
          refine hω.congr' ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
          simp [max_eq_right hu])
    refine hdom_int.mono' hmeas_seg ?_
    filter_upwards [hX.cont, hY.cont, hzero] with ω hXc hYc hvol0
    rw [𝓲                   𝒶                    ]
    have hcomp : IsCompact (scaledPath X Y ω 1 1) := by
      unfold scaledPath; exact isCompact_Icc.image (by fun_prop)
    have hfin1 : volume (scaledPath X Y ω 1 1 + openDisk R) ≠ ⊤ := by
      have hcomp2 : IsCompact (scaledPath X Y ω 1 1 + Metric.closedBall (0 : Plane) (R + 1)) :=
        hcomp.add (isCompact_closedBall 0 (R + 1))
      refine (lt_of_le_of_lt (measure_mono (𝒪                       fun w hw => ?_)) hcomp2.measure_lt_top).ne
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      have hw1 : w.1 ^ 2 + w.2 ^ 2 < R ^ 2 := hw
      have ha : |w.1| ≤ R + 1 := by nlinarith [sq_abs w.1, sq_nonneg w.2]
      have hb : |w.2| ≤ R + 1 := by nlinarith [sq_abs w.2, sq_nonneg w.1]
      exact max_le (by simpa using ha) (by simpa using hb)
    have hsub : scaledPath X Y ω 1 1 + horizontalSegment R ⊆
        (scaledPath X Y ω 1 1 + openDisk R) ∪
          ((fun z : Plane => z + (-R, 0)) '' scaledPath X Y ω 1 1) ∪
          ((fun z : Plane => z + (R, 0)) '' scaledPath X Y ω 1 1) := by
      rintro z ⟨p, hp, ⟨x, y⟩, ⟨⟨hx1, hx2⟩, hy⟩, hpq⟩
      rw [𝓇                    ] at hy
      dsimp only at hx1 hx2 hy hpq
      subst hy
      rcases eq_or_lt_of_le hx1 with rfl | hx1'
      · left; right; exact ⟨p, hp, hpq⟩
      · rcases eq_or_lt_of_le hx2 with rfl | hx2'
        · right; exact ⟨p, hp, hpq⟩
        · left; left
          refine ⟨p, hp, (x, 0), ?_, hpq⟩
          show x ^ 2 + 0 ^ 2 < R ^ 2
          have hxa : |x| < R := abs_lt.mpr ⟨hx1', hx2'⟩
          rw [zero_pow two_ne_zero, add_zero, ← sq_abs x, ← sq_abs R, abs_of_pos hR]
          exact pow_lt_pow_left₀ hxa (abs_nonneg x) two_ne_zero
    have hvol_le : volume (scaledPath X Y ω 1 1 + horizontalSegment R) ≤
        volume (scaledPath X Y ω 1 1 + openDisk R) := by
      calc volume (scaledPath X Y ω 1 1 + horizontalSegment R)
          ≤ volume (scaledPath X Y ω 1 1 + openDisk R) +
              volume ((fun z : Plane => z + (-R, 0)) '' scaledPath X Y ω 1 1) +
              volume ((fun z : Plane => z + (R, 0)) '' scaledPath X Y ω 1 1) :=
            (measure_mono hsub).trans ((measure_union_le _ _).trans
              (add_le_add (measure_union_le _ _) le_rfl))
        _ = volume (scaledPath X Y ω 1 1 + openDisk R) := by
            rw [volume_image_add_right, volume_image_add_right, hvol0]; simp
    exact 𝒸                   hfin1 hvol_le
  have hint_Y1 : Integrable (fun ω => 2 * R * |Y 1 ω|) P := by
    have h2 : MemLp (Y 1) 2 P := (hY.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two
    exact (h2.integrable one_le_two).abs.const_mul (2 * R)
  have hY1_pos : 0 < ∫ ω, 2 * R * |Y 1 ω| ∂P := by
    rw [integral_const_mul]
    have hlaw : HasLaw (Y 1) (gaussianReal 0 1) P := hY.hasLaw_eval 1
    have heq : ∫ ω, |Y 1 ω| ∂P = ∫ x : ℝ, |x| ∂(gaussianReal 0 1) := by
      rw [← hlaw.map_eq, integral_map hlaw.aemeasurable continuous_abs.aestronglyMeasurable]
    rw [heq]
    exact mul_pos (by positivity) gaussianReal_abs_integral_pos
  exact hY1_pos.trans_le (integral_mono_ae hint_Y1 hint_seg hlower)

lemma conjunct_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {R : ℝ} (hR : 0 < R) :
    0 < expectedArea P X Y 1 1 (verticalSegment R) ∧
      ∀ γ : ℝ, 0 < γ →
        Tendsto (fun u : ℝ => expectedSausage P X Y R γ 0 u / u ^ γ) atTop
          (𝓝 (expectedArea P X Y 1 1 (verticalSegment R))) := by
  have h2 := conjunct_two hY hX hXY.symm hR
  have hseg : expectedArea P Y X 1 1 (horizontalSegment R) =
      expectedArea P X Y 1 1 (verticalSegment R) := by
    rw [expectedArea_swap P Y X 1 1 (horizontalSegment R), swap_horizontalSegment]
  rw [hseg] at h2
  refine ⟨h2.1, fun γ hγ => ?_⟩
  have hrew : (fun u : ℝ => expectedSausage P X Y R γ 0 u / u ^ γ) =
      (fun u : ℝ => expectedSausage P Y X R 0 γ u / u ^ γ) := by
    ext u
    unfold expectedSausage
    rw [expectedArea_swap P X Y (u ^ γ) (u ^ (0 : ℝ)) (openDisk R), swap_openDisk]
  rw [hrew]
  exact h2.2 γ hγ

lemma conjunct_four {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → ℝ) (R : ℝ) :
    ∀ u : ℝ, 0 < u →
      expectedSausage P X Y R 0 0 u = expectedArea P X Y 1 1 (openDisk R) := by
  intro u _
  simp [expectedSausage, 𝔪             ]

end OMA.P_mo_441400

theorem OMA.solution : type_of% @OMA.S_mo_441400.main := by
  intro Ω _ P _ X Y hX hY hXY R hR
  exact ⟨OMA.P_mo_441400.conjunct_one hX hY hXY hR,
    OMA.P_mo_441400.conjunct_two hX hY hXY hR,
    OMA.P_mo_441400.conjunct_three hX hY hXY hR,
    OMA.P_mo_441400.conjunct_four P X Y R⟩
