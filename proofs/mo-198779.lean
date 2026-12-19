import OMAStatements.S_mo_198779

open OMA.S_mo_198779
namespace MO198779
open Real

lemma hsinh_pair (u v : ℝ) :
    sinh (u - v) + sinh (u + v) = 2 * cosh v * sinh u := by
  rw [sinh_sub, sinh_add]
  ring

-- The midpoint inequality extends to hyperbolic interpolation along a segment.
lemma segment_cosh {X : Type} [MetricSpace X] (hX : IsCATNegOne X)
    {x y : X} {γ : ℝ → X} (h0 : γ 0 = x) (h1 : γ 1 = y)
    (hγ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y)
    (Lpos : 0 < dist x y) (z : X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cosh (dist z (γ t)) ≤
      (sinh ((1 - t) * dist x y) * cosh (dist z x) +
        sinh (t * dist x y) * cosh (dist z y)) / sinh (dist x y) := by
  let L := dist x y
  have hL : 0 < L := Lpos
  have hsL : 0 < sinh L := by
    rw [sinh_eq]
    have := exp_lt_exp.mpr (show -L < L by linarith)
    linarith
  let F : ℝ → ℝ := fun r => cosh (dist z (γ r)) -
      (sinh ((1 - r) * L) * cosh (dist z x) +
        sinh (r * L) * cosh (dist z y)) / sinh L
  have hγc : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
    apply (show LipschitzOnWith ⟨L, hL.le⟩ γ (Set.Icc (0 : ℝ) 1) from ?_).continuousOn
    intro s hs u hu
    rw [edist_dist, edist_dist, hγ s hs u hu, Real.dist_eq, ENNReal.ofReal_mul (abs_nonneg _)]
    simp [L, mul_comm, ENNReal.ofReal_eq_coe_nnreal]
    rfl
  have hFc : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    unfold F
    fun_prop
  by_contra hn
  have hp : 0 < F t := sub_pos.mpr (lt_of_not_ge hn)
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hFc
  have hpr : 0 < F r := hp.trans_le (hmax ht)
  have hF0 : F 0 = 0 := by simp [F, h0, hsL.ne']
  have hF1 : F 1 = 0 := by simp [F, h1, hsL.ne']
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 (by
    rintro rfl
    simp [hF0] at hpr)
  have hr1 : r < 1 := lt_of_le_of_ne hr.2 (by
    rintro rfl
    simp [hF1] at hpr)
  let e := min r (1 - r)
  have he : 0 < e := lt_min hr0 (by linarith)
  have hel : e ≤ r := min_le_left _ _
  have her : e ≤ 1 - r := min_le_right _ _
  have hl : r - e ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu : r + e ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlu : dist (γ (r - e)) (γ (r + e)) / 2 = e * L := by
    rw [hγ _ hl _ hu, abs_of_nonpos (by linarith)]
    ring
  have hlr : dist (γ (r - e)) (γ r) = e * L := by
    rw [hγ _ hl _ hr, abs_of_nonpos (by linarith)]
    ring
  have hru : dist (γ r) (γ (r + e)) = e * L := by
    rw [hγ _ hr _ hu, abs_of_nonpos (by linarith)]
    ring
  have hc := hX.2 _ _ z (γ r) (hlr.trans hlu.symm) (hru.trans hlu.symm)
  rw [hlu] at hc
  have hmodel₁ :
      sinh ((1 - (r - e)) * L) + sinh ((1 - (r + e)) * L) =
        2 * cosh (e * L) * sinh ((1 - r) * L) := by
    rw [show (1 - (r - e)) * L = (1 - r) * L + e * L by ring,
      show (1 - (r + e)) * L = (1 - r) * L - e * L by ring, add_comm, hsinh_pair]
  have hmodel₂ :
      sinh ((r - e) * L) + sinh ((r + e) * L) =
        2 * cosh (e * L) * sinh (r * L) := by
    rw [sub_mul, add_mul, hsinh_pair]
  have hmodel :
      (sinh ((1 - (r - e)) * L) * cosh (dist z x) +
        sinh ((r - e) * L) * cosh (dist z y)) / sinh L +
      (sinh ((1 - (r + e)) * L) * cosh (dist z x) +
        sinh ((r + e) * L) * cosh (dist z y)) / sinh L =
      2 * cosh (e * L) *
        ((sinh ((1 - r) * L) * cosh (dist z x) +
          sinh (r * L) * cosh (dist z y)) / sinh L) := by
    linear_combination
      (cosh (dist z x) / sinh L) * hmodel₁ + (cosh (dist z y) / sinh L) * hmodel₂
  have hfmid : 2 * cosh (e * L) * F r ≤ F (r - e) + F (r + e) := by
    dsimp only [F]
    linarith [hc, hmodel]
  have hcosh : 1 < cosh (e * L) := by
    have := cosh_lt_cosh.mpr (show |(0 : ℝ)| < |e * L| by simpa [abs_of_pos (mul_pos he hL)] using mul_pos he hL)
    simpa using this
  have hfl : F (r - e) ≤ F r := hmax hl
  have hfu : F (r + e) ≤ F r := hmax hu
  have hlt : 2 * F r < 2 * cosh (e * L) * F r := by
    nlinarith only [mul_pos (sub_pos.mpr hcosh) hpr]
  linarith only [hfmid, hfl, hfu, hlt]


lemma sinh_ratio {r L : ℝ} (hL : 0 < L) (hr : r ≤ L) :
    sinh r / sinh L ≤ exp (r - L) := by
  have hs : 0 < sinh L := by
    rw [sinh_eq]
    have := exp_lt_exp.mpr (show -L < L by linarith)
    linarith
  apply (div_le_iff₀ hs).mpr
  rw [sinh_eq, sinh_eq, ← mul_div_assoc, mul_sub, ← exp_add, ← exp_add]
  rw [show r - L + L = r by ring]
  have h := exp_le_exp.mpr (show r - L + -L ≤ -r by linarith)
  linarith

lemma seg_upper {X : Type} [MetricSpace X] (hX : IsCATNegOne X)
    {x y : X} {γ : ℝ → X} (h0 : γ 0 = x) (h1 : γ 1 = y)
    (hγ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y)
    (hL : 0 < dist x y) (z : X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cosh (dist z (γ t)) ≤
      exp (-(t * dist x y)) * cosh (dist z x) +
        exp (t * dist x y - dist x y) * cosh (dist z y) := by
  have ht₀ := ht.1
  have ht₁ := ht.2
  have h₀ := sinh_ratio hL (show (1-t) * dist x y ≤ dist x y by nlinarith)
  have h₁ := sinh_ratio hL (show t * dist x y ≤ dist x y by nlinarith)
  rw [show (1-t) * dist x y - dist x y = -(t * dist x y) by ring] at h₀
  refine (segment_cosh hX h0 h1 hγ hL z ht).trans ?_
  rw [add_div, mul_div_right_comm, mul_div_right_comm (sinh (t * dist x y))]
  exact add_le_add (mul_le_mul_of_nonneg_right h₀ (by linarith [one_le_cosh (dist z x)]))
    (mul_le_mul_of_nonneg_right h₁ (by linarith [one_le_cosh (dist z y)]))

lemma cosh_le_exp_nonneg {v : ℝ} (hv : 0 ≤ v) : cosh v ≤ exp v := by
  rw [cosh_eq]
  have h := exp_le_exp.mpr (show -v ≤ v by linarith)
  linarith

lemma sq_le_cosh {v : ℝ} (hv : 0 ≤ v) : v ^ 2 ≤ 8 * (cosh v - 1) := by
  have h₁ := add_one_le_exp (v / 2)
  have h₂ := exp_le_exp.mpr (show -(v / 2) ≤ 0 by linarith)
  rw [exp_zero] at h₂
  have h₃ : v / 2 ≤ exp (v / 2) - exp (-(v / 2)) := by linarith
  have h₄ := mul_self_le_mul_self (show 0 ≤ v / 2 by positivity) h₃
  have h₅ : exp (v / 2) * exp (-(v / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h₆ : exp (v / 2) * exp (v / 2) = exp v := by rw [← exp_add, show v / 2 + v / 2 = v by ring]
  have h₇ : exp (-(v / 2)) * exp (-(v / 2)) = exp (-v) := by
    rw [← exp_add, show -(v / 2) + -(v / 2) = -v by ring]
  rw [cosh_eq]
  nlinarith only [h₄, h₅, h₆, h₇]

lemma normalized_comparison {A B D R L M : ℝ}
    (hA : 0 ≤ A) (hAM : A ≤ M) (_hB : 0 ≤ B) (hD : 0 ≤ D)
    (hR : 0 ≤ R) (hRL : R ≤ L) (hnorm : D - L ≤ B - R)
    (hF : -M ≤ D - L)
    (h : cosh B ≤ exp (-R) * cosh A + exp (R - L) * cosh D) :
    (B - R) - (D - L) ≤ (2 * exp M + 1) * exp M * exp (-R) := by
  have h₀ := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * exp (-R) by positivity)
  have h₁ : exp (B - R) ≤ 2 * exp (-R) * cosh B := by
    rw [cosh_eq, show B - R = -R + B by ring, exp_add]
    nlinarith only [mul_pos (exp_pos (-R)) (exp_pos (-B))]
  have h₂ : 2 * exp (-R) * (exp (-R) * cosh A) ≤ 2 * exp M * exp (-R) := by
    suffices h : exp (-R) * cosh A ≤ exp M by
      calc
        _ ≤ (2 * exp (-R)) * exp M := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    have hR' : exp (-R) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
    calc
      exp (-R) * cosh A ≤ 1 * cosh A :=
        mul_le_mul_of_nonneg_right hR' (by linarith [one_le_cosh A])
      _ ≤ exp M := by
        simpa using (cosh_le_exp_nonneg hA).trans (exp_le_exp.mpr hAM)
  have h₃ : 2 * exp (-R) * (exp (R - L) * cosh D) ≤ exp (D - L) + exp (-R) := by
    rw [cosh_eq]
    calc
      2 * exp (-R) * (exp (R - L) * ((exp D + exp (-D)) / 2)) =
          exp (-R) * exp (R - L) * exp D + exp (-R) * exp (R - L) * exp (-D) := by ring
      _ = exp (D - L) + exp (-L - D) := by
        rw [← exp_add (-R) (R-L),
          show -R + (R-L) = -L by ring, ← exp_add (-L) D, ← exp_add (-L) (-D)]
        rw [show -L + D = D-L by ring, show -L + -D = -L-D by ring]
      _ ≤ exp (D - L) + exp (-R) := by
        gcongr
        linarith
  have h₄ : exp (B - R) - exp (D - L) ≤ (2 * exp M + 1) * exp (-R) := by
    calc
      exp (B - R) - exp (D - L) ≤
          2 * exp (-R) * cosh B - exp (D - L) := sub_le_sub_right h₁ _
      _ ≤ _ := by nlinarith only [h₀, h₂, h₃]
  have h₅ := add_one_le_exp ((B - R) - (D - L))
  have h₆ := mul_le_mul_of_nonneg_right h₅ (exp_pos (D - L)).le
  rw [← exp_add, sub_add_cancel] at h₆
  have h₇ : exp (-M) ≤ exp (D - L) := exp_le_exp.mpr hF
  have h₈ := mul_le_mul_of_nonneg_left h₇ (sub_nonneg.mpr hnorm)
  have h₉ : ((B - R) - (D - L)) * exp (-M) ≤ (2 * exp M + 1) * exp (-R) := by
    nlinarith only [h₄, h₆, h₈]
  have h₁₀ := mul_le_mul_of_nonneg_right h₉ (exp_pos M).le
  rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, mul_right_comm (2 * exp M + 1)] at h₁₀

lemma prefix_difference {X : Type} [MetricSpace X] (hX : IsCATNegOne X)
    {x y u z : X} {M δ : ℝ}
    (hM : dist z x ≤ M) (_hδ : 0 ≤ δ)
    (hR : 0 < dist x u) (hRL : dist x u ≤ dist x y)
    (hy : dist u y ≤ dist x y - dist x u + δ) :
    |(dist z y - dist x y) - (dist z u - dist x u)| ≤
      (((2 * exp M + 1) * exp M) + (8 * exp δ + 1)) * exp (-dist x u / 2) := by
  let R := dist x u
  let L := dist x y
  have hL : 0 < L := hR.trans_le hRL
  obtain ⟨γ, h0, h1, hγ⟩ := hX.1 x y
  obtain ⟨η, e0, e1, hη⟩ := hX.1 x u
  let t := R / L
  have ht₀ : 0 ≤ t := div_nonneg hR.le hL.le
  have ht₁ : t ≤ 1 := (div_le_one hL).mpr hRL
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀, ht₁⟩
  have hh : t / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have htL : t * L = R := div_mul_cancel₀ _ hL.ne'
  have hhL : (t / 2) * L = R / 2 := by linarith only [htL]
  let p := γ t
  let q := γ (t / 2)
  let v := η (1 / 2)
  have hxp : dist x p = R := by
    rw [← h0, hγ _ hzero _ ht, zero_sub, abs_neg, abs_of_nonneg ht₀]
    exact htL
  have hxq : dist x q = R / 2 := by
    rw [← h0, hγ _ hzero _ hh, zero_sub, abs_neg, abs_of_nonneg hh.1]
    exact hhL
  have hqp : dist q p = R / 2 := by
    rw [hγ _ hh _ ht, abs_of_nonpos (by linarith), show -(t / 2 - t) = t / 2 by ring]
    exact hhL
  have hxv : dist x v = R / 2 := by
    rw [← e0, hη _ hzero _ hf]
    norm_num [R]
    ring
  have hvu : dist v u = R / 2 := by
    rw [← e1, hη _ hf _ hone]
    norm_num [R]
    ring
  have hqy : dist q y = L - R / 2 := by
    rw [← h1, hγ _ hh _ hone, abs_of_nonpos (by linarith), neg_sub, sub_mul, one_mul, hhL]
  have hbase := seg_upper hX h0 h1 hγ hL u ht
  change cosh (dist u p) ≤ exp (-(t * L)) * cosh (dist u x) +
    exp (t * L - L) * cosh (dist u y) at hbase
  rw [htL, dist_comm u x] at hbase
  have hUp : cosh (dist u p) ≤ 1 + exp δ := by
    refine hbase.trans (add_le_add ?_ ?_)
    · calc
        exp (-R) * cosh R ≤ exp (-R) * exp R :=
          mul_le_mul_of_nonneg_left (cosh_le_exp_nonneg hR.le) (exp_pos _).le
        _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    · refine (mul_le_mul_of_nonneg_left
          ((cosh_le_exp_nonneg dist_nonneg).trans (exp_le_exp.mpr hy)) (exp_pos _).le).trans ?_
      rw [← exp_add, show R - L + (L - R + δ) = δ by ring]
  have hmq := hX.2 x p v q (hxq.trans (congrArg (· / 2) hxp).symm)
    (hqp.trans (congrArg (· / 2) hxp).symm)
  have hmv := hX.2 x u p v hxv hvu
  rw [hxp, dist_comm v x, hxv] at hmq
  change 2 * cosh (R / 2) * cosh (dist p v) ≤ cosh (dist p x) + cosh (dist p u) at hmv
  rw [dist_comm p x, hxp, dist_comm p u] at hmv
  let c := cosh (R / 2)
  have hc : 0 < c := (by have := one_le_cosh (R / 2); linarith [this])
  have hid : cosh R = 2 * c ^ 2 - 1 := by
    dsimp [c]
    have h₁ : exp (R / 2) * exp (R / 2) = exp R := by
      rw [← exp_add, show R / 2 + R / 2 = R by ring]
    have h₂ : exp (-(R / 2)) * exp (-(R / 2)) = exp (-R) := by
      rw [← exp_add, show -(R / 2) + -(R / 2) = -R by ring]
    have h₃ : exp (R / 2) * exp (-(R / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [cosh_eq R, cosh_eq (R / 2)]
    nlinarith only [h₁, h₂, h₃]
  have hpv : 2 * c * cosh (dist p v) ≤ 2 * c ^ 2 + exp δ := by
    rw [hid] at hmv
    linarith only [hmv, hUp]
  have hqv : 4 * c ^ 2 * (cosh (dist v q) - 1) ≤ exp δ := by
    have h := mul_le_mul_of_nonneg_left hmq (show 0 ≤ 2 * c by positivity)
    rw [dist_comm v p] at h
    change 2 * c * (2 * c * cosh (dist v q)) ≤ 2 * c * (c + cosh (dist p v)) at h
    nlinarith only [h, hpv]
  have hcE : exp R ≤ 4 * c ^ 2 := by
    have hhE : exp (R / 2) ≤ 2 * c := by
      dsimp [c]
      rw [cosh_eq]
      linarith [exp_pos (-(R / 2))]
    have h := mul_self_le_mul_self (exp_pos (R / 2)).le hhE
    rw [← exp_add, show R / 2 + R / 2 = R by ring] at h
    nlinarith only [h]
  have hdist_sq : dist v q ^ 2 ≤ (8 * exp δ) * exp (-R) := by
    have ht₁ := mul_le_mul_of_nonneg_right hcE (sub_nonneg.mpr (one_le_cosh (dist v q)))
    have ht₂ := mul_le_mul_of_nonneg_left (sq_le_cosh (v := dist v q) dist_nonneg) (exp_pos R).le
    have ht₃ : exp R * dist v q ^ 2 ≤ 8 * exp δ := by nlinarith only [ht₁, ht₂, hqv]
    have ht₄ := mul_le_mul_of_nonneg_right ht₃ (exp_pos (-R)).le
    rwa [mul_comm (exp R), mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at ht₄
  have hdist : dist v q ≤ (8 * exp δ + 1) * exp (-R / 2) := by
    have hK : 0 < 8 * exp δ := by positivity
    have hE : exp (-R / 2) * exp (-R / 2) = exp (-R) := by
      rw [← exp_add, show -R / 2 + -R / 2 = -R by ring]
    have hK' : 8 * exp δ ≤ (8 * exp δ + 1) ^ 2 := by nlinarith only [hK, sq_nonneg (8 * exp δ)]
    have hsq := mul_le_mul_of_nonneg_right hK' (exp_pos (-R)).le
    have hD : dist v q ^ 2 ≤ ((8 * exp δ + 1) * exp (-R / 2)) ^ 2 := by
      refine hdist_sq.trans ?_
      rw [mul_pow, pow_two (exp _), hE]
      exact hsq
    exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hD
  have hN₁ := seg_upper hX h0 h1 hγ hL z hh
  change cosh (dist z q) ≤ exp (-(t / 2 * L)) * cosh (dist z x) +
    exp (t / 2 * L - L) * cosh (dist z y) at hN₁
  rw [hhL] at hN₁
  have hN₂ := seg_upper hX e0 e1 hη hR z hf
  change cosh (dist z v) ≤ exp (-((1 / 2) * R)) * cosh (dist z x) +
    exp ((1 / 2) * R - R) * cosh (dist z u) at hN₂
  rw [show (1 / 2) * R = R / 2 by ring] at hN₂
  have hy₀ : dist z y - L ≤ dist z q - R / 2 := by linarith [dist_triangle z q y]
  have hu₀ : dist z u - R ≤ dist z v - R / 2 := by linarith [dist_triangle z v u]
  have hy₁ : -M ≤ dist z y - L := by
    have := dist_triangle x z y
    rw [dist_comm x z] at this
    linarith
  have hu₁ : -M ≤ dist z u - R := by
    have := dist_triangle x z u
    rw [dist_comm x z] at this
    linarith
  have hNr : 0 ≤ R / 2 := by positivity
  have hy₂ := normalized_comparison dist_nonneg hM dist_nonneg dist_nonneg
    hNr (by linarith) hy₀ hy₁ hN₁
  have hu₂ := normalized_comparison dist_nonneg hM dist_nonneg dist_nonneg
    hNr (by linarith) hu₀ hu₁ hN₂
  have hzq := dist_triangle z v q
  have hzv := dist_triangle z q v
  rw [dist_comm q v] at hzv
  change |(dist z y - L) - (dist z u - R)| ≤ _ * exp (-R / 2)
  rw [abs_le, neg_div]
  rw [neg_div] at hdist
  constructor <;> nlinarith only [hy₀, hu₀, hy₂, hu₂, hzq, hzv, hdist]


abbrev G := FreeGroup Bool

def genA : G := FreeGroup.of false
def genB : G := FreeGroup.of true

noncomputable def generators : Finset G := {genA, genA ^ 2, genB}

lemma closure_generators : Subgroup.closure (generators : Set G) = ⊤ := by
  classical
  apply le_antisymm le_top
  rw [← FreeGroup.closure_range_of Bool]
  apply Subgroup.closure_mono
  rintro _ ⟨i, rfl⟩
  cases i <;> simp [generators, genA, genB]

-- A consecutive pair of first-generator letters can be covered by one tile.
def cost : Bool → List Bool → ℕ
  | _, [] => 0
  | _, true :: t => 1 + cost false t
  | false, false :: t => 1 + cost true t
  | true, false :: t => cost false t

lemma cost_shift (l : List Bool) :
    cost true l ≤ cost false l ∧ cost false l ≤ cost true l + 1 := by
  induction l with
  | nil => simp [cost]
  | cons i l ih =>
    cases i <;> simp only [cost] <;> omega

lemma cost_cons_le (s i : Bool) (l : List Bool) :
    cost s l ≤ cost s (i :: l) := by
  have := cost_shift l
  cases s <;> cases i <;> simp only [cost] <;> omega

lemma cost_sublist {l r : List Bool} (h : l.Sublist r) (s : Bool) :
    cost s l ≤ cost s r := by
  induction h generalizing s with
  | slnil => rfl
  | cons i h ih => exact (ih s).trans (cost_cons_le s i _)
  | cons_cons i h ih =>
      cases i <;> cases s <;> simp only [cost] <;> first | exact ih _ | exact Nat.add_le_add_left (ih _) _

lemma cost_append (s : Bool) (l r : List Bool) :
    cost s (l ++ r) ≤ cost s l + cost false r ∧
      cost s l + cost false r ≤ cost s (l ++ r) + 1 := by
  induction l generalizing s with
  | nil =>
      have := cost_shift r
      cases s <;> simp only [List.nil_append, cost] <;> omega
  | cons i l ih =>
      have h₀ := ih false
      have h₁ := ih true
      cases i <;> cases s <;> simp only [List.cons_append, cost] <;> omega

lemma cost_generator {g : G}
    (h : g ∈ generators ∨ g⁻¹ ∈ generators) :
    cost false (g.toWord.map Prod.fst) ≤ 1 := by
  classical
  have hc : ∀ u ∈ generators, cost false (u.toWord.map Prod.fst) ≤ 1 ∧
      cost false (u⁻¹.toWord.map Prod.fst) ≤ 1 := by
    intro u hu
    simp only [generators, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> decide
  rcases h with hg | hg
  · exact (hc g hg).1
  · simpa only [inv_inv] using (hc g⁻¹ hg).2

lemma cost_mul (g h : G) : cost false ((g * h).toWord.map Prod.fst) ≤
    cost false (g.toWord.map Prod.fst) + cost false (h.toWord.map Prod.fst) := by
  rw [FreeGroup.toWord_mul]
  have hs := (FreeGroup.reduce.red (L := g.toWord ++ h.toWord)).sublist.map Prod.fst
  exact (cost_sublist hs false).trans (by simpa only [List.map_append] using
    (cost_append false (g.toWord.map Prod.fst) (h.toWord.map Prod.fst)).1)

lemma cost_prod (w : List G) (hw : ∀ g ∈ w, g ∈ generators ∨ g⁻¹ ∈ generators) :
    cost false (w.prod.toWord.map Prod.fst) ≤ w.length := by
  induction w with
  | nil => simp [cost, FreeGroup.toWord_one]
  | cons g w ih =>
    rw [List.prod_cons, List.length_cons]
    have hg := cost_generator (hw g (by simp))
    have hr := ih (fun u hu => hw u (by simp [hu]))
    exact (cost_mul g w.prod).trans (by omega)

def positiveWord (l : List Bool) : G := (l.map FreeGroup.of).prod

lemma positive_append (l r : List Bool) :
    positiveWord (l ++ r) = positiveWord l * positiveWord r := by
  simp [positiveWord, List.prod_append]

lemma positive_normal (l : List Bool) :
    (positiveWord l).toWord = l.map (fun i => (i, true)) := by
  have hr : ∀ w : List Bool, FreeGroup.IsReduced (w.map (fun i => (i, true))) := by
    intro w
    induction w with
    | nil => exact List.IsChain.nil
    | cons hd tl ih =>
        cases tl with
        | nil => exact List.IsChain.singleton _
        | cons j tl => exact List.IsChain.cons_cons (fun _ => rfl) ih
  induction l with
  | nil => exact FreeGroup.toWord_one
  | cons i l ih =>
    change (FreeGroup.of i * positiveWord l).toWord = _
    rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, ih]
    exact (hr (i :: l)).reduce_eq

lemma witness_tile (l : List Bool) :
    ∃ w : List G, w.length = cost false l ∧
      (∀ g ∈ w, g ∈ generators ∨ g⁻¹ ∈ generators) ∧ w.prod = positiveWord l := by
  classical
  have hstep : ∀ {g : G} {m : ℕ} {u : G}, g ∈ generators →
      (∃ w : List G, w.length = m ∧
        (∀ g ∈ w, g ∈ generators ∨ g⁻¹ ∈ generators) ∧ w.prod = u) →
      ∃ w : List G, w.length = 1 + m ∧
        (∀ g ∈ w, g ∈ generators ∨ g⁻¹ ∈ generators) ∧ w.prod = g * u := by
    intro g m u hg ⟨w, hw, hs, hp⟩
    refine ⟨g :: w, by simp [hw, Nat.add_comm], ?_, by simp [hp]⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inl hg
    · exact hs a ha
  have ha : genA ∈ generators := by simp [generators]
  have haa : genA ^ 2 ∈ generators := by simp [generators]
  have hb : genB ∈ generators := by simp [generators]
  cases l with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons i l =>
    cases i
    · cases l with
      | nil =>
        exact ⟨[genA], rfl, by simpa using Or.inl ha, by simp [positiveWord, genA]⟩
      | cons j l =>
        cases j
        · simpa only [cost, positiveWord, List.map_cons, List.prod_cons, genA, pow_two, mul_assoc]
            using hstep haa (witness_tile l)
        · simpa only [cost, positiveWord, List.map_cons, List.prod_cons, genA]
            using hstep ha (witness_tile (true :: l))
    · simpa only [cost, positiveWord, List.map_cons, List.prod_cons, genB]
        using hstep hb (witness_tile l)
termination_by l.length

lemma word_positive (l r : List Bool) :
    wordDist generators (positiveWord l) (positiveWord (l ++ r)) = cost false r := by
  rw [wordDist, positive_append, inv_mul_cancel_left]
  obtain ⟨w, hw, hs, hp⟩ := witness_tile r
  let T : Set ℕ := {n | ∃ w : List G, w.length = n ∧
    (∀ g ∈ w, g ∈ generators ∨ g⁻¹ ∈ generators) ∧ w.prod = positiveWord r}
  change sInf T = cost false r
  have hT : cost false r ∈ T := ⟨w, hw, hs, hp⟩
  apply le_antisymm (Nat.sInf_le hT)
  have ⟨v, hv, hvs, hvp⟩ := Nat.sInf_mem (Set.nonempty_of_mem hT)
  have hc := cost_prod v hvs
  rwa [hv, hvp, positive_normal, List.map_map, show (Prod.fst ∘ fun i : Bool => (i, true)) = id from rfl,
    List.map_id] at hc

def block (n : ℕ) : List Bool := List.replicate n false ++ [true]

def blocks (n k : ℕ) : List Bool := (List.replicate k (block n)).flatten

lemma cost_even (n : ℕ) (l : List Bool) :
    cost false (List.replicate (2 * n) false ++ l) = n + cost false l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = ((2*n)+1)+1 by omega, List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append, cost, ih]
    omega

lemma cost_block_even (n : ℕ) (l : List Bool) :
    cost false (block (2*n) ++ l) = n + 1 + cost false l := by
  simp [block, List.append_assoc, cost_even, cost, Nat.add_assoc]

lemma cost_block_odd (n : ℕ) (l : List Bool) :
    cost false (block (2*n+1) ++ l) = n + 2 + cost false l := by
  have h : List.replicate (2*n+1) false = List.replicate (2*n) false ++ [false] := by
    rw [List.replicate_add]
    rfl
  rw [block, h]
  simp [List.append_assoc, cost_even, cost, Nat.add_assoc]
  omega

lemma cost_blocks_even (n k : ℕ) : cost false (blocks (2*n) k) = k * (n + 1) := by
  induction k with
  | zero => simp [blocks, cost]
  | succ k ih =>
    change cost false (block (2*n) ++ blocks (2*n) k) = _
    rw [cost_block_even, ih, Nat.succ_mul, Nat.add_comm]

lemma cost_blocks_odd (n k : ℕ) : cost false (blocks (2*n+1) k) = k * (n + 2) := by
  induction k with
  | zero => simp [blocks, cost]
  | succ k ih =>
    change cost false (block (2*n+1) ++ blocks (2*n+1) k) = _
    rw [cost_block_odd, ih, Nat.succ_mul, Nat.add_comm]


lemma prefix_increment {D : List Bool → ℝ} {v : List Bool} {e : ℝ} (_he : 0 ≤ e)
    (h : ∀ i w s, |(D (i :: (w ++ v ++ s)) - D (w ++ v ++ s)) -
      (D (i :: (w ++ v)) - D (w ++ v))| ≤ e)
    (w s t : List Bool) :
    |(D (w ++ (v ++ s)) - D (v ++ s)) -
      (D (w ++ (v ++ t)) - D (v ++ t))| ≤ w.length * (2 * e) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have h₁ := abs_le.mp (h i w s)
    have h₂ := abs_le.mp (h i w t)
    have h₃ := abs_le.mp ih
    simp only [List.append_assoc] at h₁ h₂
    simp only [List.cons_append, List.length_cons, Nat.cast_add, Nat.cast_one, abs_le]
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

lemma block_beginning {m j : ℕ} (hm : j ≤ m) (r : List Bool) :
    ∃ s, block m ++ r = List.replicate j false ++ s := by
  refine ⟨List.replicate (m - j) false ++ [true] ++ r, ?_⟩
  rw [block, ← Nat.add_sub_of_le hm, List.replicate_add]
  simp only [List.append_assoc, Nat.add_sub_cancel_left]

def next_block_increment (D : List Bool → ℝ) (n k : ℕ) : ℝ :=
  D (blocks n (k+1)) - D (blocks n k)

lemma compare_block_lengths {D : List Bool → ℝ} {j m k : ℕ} {e : ℝ}
    (he : 0 ≤ e) (hm : j ≤ m) (hk : k ≠ 0)
    (h : let v := List.replicate j false
      ∀ i w s, |(D (i :: (w ++ v ++ s)) - D (w ++ v ++ s)) -
        (D (i :: (w ++ v)) - D (w ++ v))| ≤ e) :
    |next_block_increment D (m+1) k - next_block_increment D m k -
        (D (false :: List.replicate j false) - D (List.replicate j false))| ≤
      ((m : ℝ) + 1) * (2 * e) + e := by
  let v := List.replicate j false
  have hh (n : ℕ) (hn : j ≤ n) : ∃ s, blocks n k = v ++ s := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact block_beginning hn (blocks n k')
  obtain ⟨s, hs⟩ := hh (m+1) (hm.trans (Nat.le_succ _))
  obtain ⟨t, ht⟩ := hh m hm
  obtain ⟨u, hu⟩ := block_beginning hm (blocks (m+1) k)
  have hc := prefix_increment he h (block m) s t
  rw [← hs, ← ht] at hc
  have hx := h false [] u
  simp only [List.nil_append] at hx
  change block m ++ blocks (m+1) k = v ++ u at hu
  rw [← hu] at hx
  have hm' : ((block m).length : ℝ) = (m : ℝ) + 1 := by simp [block]
  rw [hm'] at hc
  have hblock : block (m+1) = false :: block m := rfl
  change |(D (block (m+1) ++ blocks (m+1) k) - D (blocks (m+1) k)) -
    (D (block m ++ blocks m k) - D (blocks m k)) - _| ≤ _
  rw [hblock, List.cons_append]
  rcases abs_le.mp hc with ⟨hc₁,hc₂⟩
  rcases abs_le.mp hx with ⟨hx₁,hx₂⟩
  rw [abs_le]
  constructor <;> linarith only [hc₁,hc₂,hx₁,hx₂]

-- Compare the increments for three consecutive first-generator run lengths.
lemma three_block_difference {D : List Bool → ℝ} {n k : ℕ} {e : ℝ}
    (he : 0 ≤ e) (hk : k ≠ 0)
    (h : let v := List.replicate (2*n) false
      ∀ i w s, |(D (i :: (w ++ v ++ s)) - D (w ++ v ++ s)) -
        (D (i :: (w ++ v)) - D (w ++ v))| ≤ e) :
    |2 * next_block_increment D (2*n+1) k - next_block_increment D (2*n) k -
      next_block_increment D (2*n+2) k| ≤ (8 * ((n : ℝ) + 1)) * e := by
  have h₁ := abs_le.mp (compare_block_lengths he (m := 2*n) (j := 2*n) le_rfl hk h)
  have h₂ := abs_le.mp (compare_block_lengths he (m := 2*n+1) (j := 2*n) (Nat.le_succ _) hk h)
  push_cast at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

lemma exp_choice {a K C : ℝ} (ha : 0 < a) (hK : 0 < K) (hC : 0 < C) :
    ∃ n : ℕ, C < (n : ℝ) ∧
      (8 * ((n : ℝ) + 1)) * (a * K * exp (-(((n : ℝ) - C) / a) / 2)) ≤ 1 / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * C + 1) (2048 * a ^ 3 * K))
  have hnC := (le_max_left _ _).trans_lt hn
  have hnK := (le_max_right _ _).trans_lt hn
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  refine ⟨n, by linarith, ?_⟩
  let u := ((n : ℝ) - C) / a / 2
  let E := a * K * exp (-u)
  have hE : 0 < E := by dsimp [E]; positivity
  have hEu : E * exp u = a * K := by
    dsimp [E]
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have h₁ : (n : ℝ) / (8 * a) ≤ u / 2 := by
    dsimp [u]
    field_simp [ha.ne']
    linarith
  have h₂ : (n : ℝ) / (8 * a) ≤ exp (u / 2) := by
    linarith only [h₁, add_one_le_exp (u / 2)]
  have hs : ((n : ℝ) / (8 * a)) * ((n : ℝ) / (8 * a)) ≤ exp u := by
    have := mul_self_le_mul_self (show 0 ≤ (n : ℝ) / (8*a) by positivity) h₂
    rwa [← exp_add, show u / 2 + u / 2 = u by ring] at this
  have hs' := mul_le_mul_of_nonneg_left hs hE.le
  rw [hEu] at hs'
  have hb : E * (n : ℝ) ^ 2 ≤ 64 * a ^ 3 * K := by
    have hh := mul_le_mul_of_nonneg_right hs' (show 0 ≤ (8*a)^2 by positivity)
    have hid : E * ((n : ℝ) / (8 * a) * ((n : ℝ) / (8 * a))) * (8*a)^2 = E * (n : ℝ)^2 := by
      field_simp [ha.ne']
    rw [hid] at hh
    nlinarith only [hh]
  change 8 * ((n : ℝ) + 1) * (a * K * exp (-(((n : ℝ) - C) / a) / 2)) ≤ _
  rw [neg_div]
  change 8 * ((n : ℝ) + 1) * E ≤ _
  by_contra! hbad
  have hrel := mul_le_mul_of_nonneg_right (show 8 * ((n : ℝ) + 1) ≤ 16 * (n : ℝ) by linarith) hE.le
  have hnl : 1 / 32 < (n : ℝ) * E := by linarith only [hrel, hbad]
  have hfin := mul_lt_mul_of_pos_right hnl (show 0 < (n : ℝ) by linarith)
  nlinarith only [hfin, hb, hnK]

lemma displacement_contradiction {D : List Bool → ℝ} {C e : ℝ} {n : ℕ}
    (he : 0 ≤ e) (hsmall : (8 * ((n : ℝ) + 1)) * e ≤ 1 / 2)
    (hword : ∀ l, |(cost false l : ℝ) - D l| < C)
    (h : let v := List.replicate (2*n) false
      ∀ i w s, |(D (i :: (w ++ v ++ s)) - D (w ++ v ++ s)) -
        (D (i :: (w ++ v)) - D (w ++ v))| ≤ e) : False := by
  let F : ℕ → ℝ := fun k =>
    2 * D (blocks (2*n+1) k) - D (blocks (2*n) k) - D (blocks (2*n+2) k)
  have hstep (k : ℕ) (hk : k ≠ 0) : F (k+1) ≤ F k + 1/2 := by
    have hh := (abs_le.mp (three_block_difference he hk h)).2.trans hsmall
    dsimp only [next_block_increment] at hh
    dsimp only [F]
    linarith only [hh]
  have hupper (k : ℕ) : F (k+1) ≤ F 1 + (k : ℝ) / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hstep (k+1) (by omega)
      push_cast
      linarith only [ih, hh]
  have hlower (k : ℕ) : (k : ℝ) - 4 * C < F k := by
    have h₁ := abs_lt.mp (hword (blocks (2*n) k))
    have h₂ := abs_lt.mp (hword (blocks (2*n+1) k))
    have h₃ := abs_lt.mp (hword (blocks (2*n+2) k))
    rw [cost_blocks_even] at h₁
    rw [cost_blocks_odd] at h₂
    rw [show 2*n+2 = 2*(n+1) by omega, cost_blocks_even] at h₃
    push_cast at h₁ h₂ h₃
    dsimp only [F]
    rw [show 2*n+2 = 2*(n+1) by omega]
    nlinarith only [h₁.1, h₂.2, h₃.1]
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (F 1 + 4 * C))
  have hl := hlower (k+1)
  push_cast at hl
  linarith only [hupper k, hl, hk]

lemma no_rough_orbit {X : Type} [MetricSpace X] [MulAction G X]
    (x : X) (a C : ℝ) (hX : IsCATNegOne X)
    (hiso : ∀ (g : G) (y z : X), dist (g • y) (g • z) = dist y z)
    (ha : 0 < a) (hC : 0 < C)
    (hword : ∀ g h : G, |(wordDist generators g h : ℝ) - a * dist (g • x) (h • x)| < C) :
    False := by
  let D : List Bool → ℝ := fun l => a * dist x (positiveWord l • x)
  have hd (l : List Bool) : |(cost false l : ℝ) - D l| < C := by
    have hh := hword (positiveWord []) (positiveWord ([] ++ l))
    rw [word_positive] at hh
    simpa only [D, List.nil_append, show positiveWord [] = 1 from rfl, one_smul] using hh
  let M := max (dist ((genA⁻¹ : G) • x) x) (dist ((genB⁻¹ : G) • x) x)
  let δ := (1 + 3 * C) / a
  let K := (2 * exp M + 1) * exp M + (8 * exp δ + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  obtain ⟨n, hnC, hsmall⟩ := exp_choice ha hK hC
  let W := ((n : ℝ) - C) / a
  let e := a * K * exp (-W / 2)
  have hW : 0 < W := div_pos (sub_pos.mpr hnC) ha
  have he : 0 ≤ e := by dsimp [e]; positivity
  apply displacement_contradiction he hsmall hd
  dsimp only
  intro i w s
  let v := List.replicate (2*n) false
  let l := w ++ v
  let u := positiveWord l • x
  let y := positiveWord (l++s) • x
  let z := (FreeGroup.of i)⁻¹ • x
  have hm : dist z x ≤ M := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hv : cost false v = n := by simpa only [v, List.append_nil, cost, Nat.add_zero] using cost_even n []
  have hcl : n ≤ cost false l := hv ▸ cost_sublist (List.sublist_append_right w v) false
  have hclr : n ≤ cost false (l++s) :=
    hcl.trans (cost_sublist (List.sublist_append_left l s) false)
  have hWu : W ≤ dist x u := by
    have h₁ := (abs_lt.mp (hd l)).2
    have h₂ : (n : ℝ) ≤ (cost false l : ℝ) := by exact_mod_cast hcl
    apply (div_le_iff₀ ha).mpr
    change (cost false l : ℝ) - a * dist x u < C at h₁
    linarith only [h₁,h₂]
  have hWy : W ≤ dist x y := by
    have h₁ := (abs_lt.mp (hd (l++s))).2
    have h₂ : (n : ℝ) ≤ (cost false (l++s) : ℝ) := by exact_mod_cast hclr
    apply (div_le_iff₀ ha).mpr
    change (cost false (l++s) : ℝ) - a * dist x y < C at h₁
    linarith only [h₁,h₂]
  have huy : dist u y = dist x (positiveWord s • x) := by
    change dist (positiveWord l • x) (positiveWord (l++s) • x) = _
    rw [positive_append l s, mul_smul, hiso]
  have hy : dist u y ≤ dist x y - dist x u + δ := by
    have h₁ := (abs_lt.mp (hd l)).1
    have h₂ := (abs_lt.mp (hd s)).1
    have h₃ := (abs_lt.mp (hd (l++s))).2
    have hc : (cost false l : ℝ) + (cost false s : ℝ) ≤ (cost false (l++s) : ℝ) + 1 := by
      exact_mod_cast (cost_append false l s).2
    change -C < (cost false l : ℝ) - a * dist x u at h₁
    change -C < (cost false s : ℝ) - a * dist x (positiveWord s • x) at h₂
    change (cost false (l++s) : ℝ) - a * dist x y < C at h₃
    suffices h : dist x (positiveWord s • x) + (dist x u - dist x y) ≤ (1 + 3 * C) / a by
      change _ ≤ _ - _ + (1 + 3 * C) / a
      linarith only [huy, h]
    apply (le_div_iff₀ ha).mpr
    nlinarith only [h₁,h₂,h₃,hc]
  have hdiff : |(dist z y - dist x y) - (dist z u - dist x u)| ≤ K * exp (-W / 2) := by
    rcases le_total (dist x u) (dist x y) with h | h
    · exact (prefix_difference hX hm hδ (hW.trans_le hWu) h hy).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hWu])) hK.le)
    · have hy' : dist y u ≤ dist x u - dist x y + δ := by
        rw [dist_comm y u]
        linarith only [hy,h]
      rw [abs_sub_comm]
      exact (prefix_difference hX hm hδ (hW.trans_le hWy) h hy').trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hWy])) hK.le)
  have hD (r : List Bool) : D (i :: r) = a * dist z (positiveWord r • x) := by
    have hi := hiso (FreeGroup.of i) z (positiveWord r • x)
    change a * dist x ((FreeGroup.of i * positiveWord r) • x) = _
    rw [mul_smul]
    dsimp only [z] at hi
    rw [smul_smul, mul_inv_cancel, one_smul] at hi
    rw [hi]
  change |(D (i :: (l++s)) - D (l++s)) - (D (i :: l) - D l)| ≤ e
  rw [hD, hD]
  change |(a * dist z y - a * dist x y) - (a * dist z u - a * dist x u)| ≤ e
  rw [← mul_sub, ← mul_sub, ← mul_sub, abs_mul, abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_left hdiff ha.le).trans_eq (by dsimp [e]; ring)


abbrev Letter := Bool × Bool

def vertexDist (x y : G) : ℕ := ((x⁻¹ * y).toWord).length

lemma vertexDist_self (x : G) : vertexDist x x = 0 := by
  simp [vertexDist, FreeGroup.toWord_one]

lemma vertexDist_symm (x y : G) : vertexDist x y = vertexDist y x := by
  rw [vertexDist, vertexDist, show x⁻¹ * y = (y⁻¹ * x)⁻¹ by simp, FreeGroup.toWord_inv]
  simp [FreeGroup.invRev]

lemma vertexDist_left (g x y : G) : vertexDist (g*x) (g*y) = vertexDist x y := by
  simp [vertexDist, mul_assoc]

lemma vertexDist_eq_zero {x y : G} (h : vertexDist x y = 0) : x = y := by
  have hw : (x⁻¹ * y).toWord = [] := List.length_eq_zero_iff.mp h
  have hg := FreeGroup.toWord_injective (hw.trans FreeGroup.toWord_one.symm)
  exact inv_mul_eq_one.mp hg

lemma vertexDist_tri (x y z : G) : vertexDist x z ≤ vertexDist x y + vertexDist y z := by
  rw [vertexDist, vertexDist, vertexDist, show x⁻¹*z = (x⁻¹*y)*(y⁻¹*z) by group,
    FreeGroup.toWord_mul]
  simpa only [List.length_append] using (FreeGroup.reduce.red.sublist.length_le :
    (FreeGroup.reduce ((x⁻¹*y).toWord ++ (y⁻¹*z).toWord)).length ≤ _)

def overlap : List Letter → List Letter → ℕ
  | a :: xs, b :: ys => if a = b then 1 + overlap xs ys else 0
  | _, _ => 0

lemma overlap_trans (xs ys zs : List Letter) :
    min (overlap xs ys) (overlap xs zs) ≤ overlap ys zs := by
  induction xs generalizing ys zs with
  | nil => simp [overlap]
  | cons a xs ih =>
    cases ys with
    | nil => simp [overlap]
    | cons b ys =>
      cases zs with
      | nil => simp [overlap]
      | cons c zs =>
        by_cases hab : a = b
        · by_cases hac : a = c
          · subst b
            subst c
            simp only [overlap, if_true]
            have := ih ys zs
            omega
          · simp [overlap, hac]
        · simp [overlap, hab]

lemma mk_concat (xs ys : List Letter) :
    FreeGroup.mk (xs ++ ys) = FreeGroup.mk xs * FreeGroup.mk ys := rfl

lemma reduced_inv {xs : List Letter} (hx : FreeGroup.IsReduced xs) :
    FreeGroup.IsReduced (FreeGroup.invRev xs) := by
  have hh : FreeGroup.IsReduced ((FreeGroup.mk xs)⁻¹.toWord) := FreeGroup.isReduced_toWord
  rwa [FreeGroup.toWord_inv, FreeGroup.toWord_mk, hx.reduce_eq] at hh

lemma inv_word_length (xs : List Letter) : (FreeGroup.invRev xs).length = xs.length := by
  simp [FreeGroup.invRev]

lemma reduced_overlap_dist (xs ys : List Letter) (hx : FreeGroup.IsReduced xs)
    (hy : FreeGroup.IsReduced ys) :
    (((FreeGroup.mk xs)⁻¹ * FreeGroup.mk ys).toWord).length + 2 * overlap xs ys =
      xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [show FreeGroup.mk ([] : List Letter) = 1 from rfl, FreeGroup.toWord_mk,
      hy.reduce_eq, overlap]
  | cons a xs ih =>
    cases ys with
    | nil =>
      change ((FreeGroup.mk (a :: xs))⁻¹ * 1).toWord.length + 2 * overlap (a :: xs) [] = _
      rw [mul_one, FreeGroup.toWord_inv, FreeGroup.toWord_mk, hx.reduce_eq, inv_word_length]
      simp [overlap]
    | cons b ys =>
      by_cases hab : a = b
      · subst b
        have hx' : FreeGroup.IsReduced xs := (List.isChain_cons.mp hx).2
        have hy' : FreeGroup.IsReduced ys := (List.isChain_cons.mp hy).2
        have hh := ih ys hx' hy'
        have he : (FreeGroup.mk (a :: xs))⁻¹ * FreeGroup.mk (a :: ys) =
            (FreeGroup.mk xs)⁻¹ * FreeGroup.mk ys := by
          change (FreeGroup.mk [a] * FreeGroup.mk xs)⁻¹ * (FreeGroup.mk [a] * FreeGroup.mk ys) = _
          simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        rw [he]
        simp only [overlap, if_true, List.length_cons]
        omega
      · have hb : ∀ a' ∈ (FreeGroup.invRev (a :: xs)).getLast?,
            ∀ b' ∈ (b :: ys).head?, a'.1 = b'.1 → a'.2 = b'.2 := by
          intro a' ha' b' hb'
          have ha : a' = (a.1, !a.2) := by
            exact (by simpa [FreeGroup.invRev] using ha' : (a.1, !a.2) = a').symm
          have hb : b' = b := (by simpa using hb' : b = b').symm
          subst a'
          subst b'
          rcases a with ⟨a1,a2⟩
          rcases b with ⟨b1,b2⟩
          simp only [Prod.mk.injEq] at hab
          intro hh
          have he : a1 = b1 := hh
          subst b1
          cases a2 <;> cases b2 <;> simp_all
        have hc : FreeGroup.IsReduced (FreeGroup.invRev (a :: xs) ++ b :: ys) :=
          (reduced_inv hx).append hy hb
        change ((FreeGroup.mk (FreeGroup.invRev (a :: xs) ++ b :: ys)).toWord).length +
          2 * overlap (a :: xs) (b :: ys) = _
        simp [FreeGroup.toWord_mk, hc.reduce_eq, overlap, hab]

lemma vertex_overlap (x y : G) :
    vertexDist x y + 2 * overlap x.toWord y.toWord = x.toWord.length + y.toWord.length := by
  simpa only [FreeGroup.mk_toWord, vertexDist] using
    reduced_overlap_dist x.toWord y.toWord FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord

lemma vertex_four (x y z w : G) :
    vertexDist x y + vertexDist z w ≤
      max (vertexDist x z + vertexDist y w) (vertexDist x w + vertexDist y z) := by
  have shift : ∀ p q : G, vertexDist (x⁻¹*p) (x⁻¹*q) = vertexDist p q := vertexDist_left x⁻¹
  rw [← shift x y, ← shift z w, ← shift x z, ← shift y w, ← shift x w, ← shift y z,
    inv_mul_cancel]
  generalize (x⁻¹*y) = a, (x⁻¹*z) = b, (x⁻¹*w) = c
  simp only [vertexDist, inv_one, one_mul]
  change a.toWord.length + vertexDist b c ≤
    max (b.toWord.length + vertexDist a c) (c.toWord.length + vertexDist a b)
  have := overlap_trans a.toWord b.toWord c.toWord
  have := vertex_overlap a b
  have := vertex_overlap a c
  have := vertex_overlap b c
  omega


def vd (x y : G) : ℝ := vertexDist x y

lemma vd_self (x : G) : vd x x = 0 := by simp [vd, vertexDist_self]
lemma vd_nonneg (x y : G) : 0 ≤ vd x y := by unfold vd; positivity
lemma vd_symm (x y : G) : vd x y = vd y x := by simp [vd, vertexDist_symm]
lemma vd_tri (x y z : G) : vd x z ≤ vd x y + vd y z := by
  unfold vd
  exact_mod_cast vertexDist_tri x y z
lemma vd_left (g x y : G) : vd (g*x) (g*y) = vd x y := by simp [vd, vertexDist_left]
lemma vd_four (x y z w : G) :
    vd x y + vd z w ≤ max (vd x z + vd y w) (vd x w + vd y z) := by
  simpa only [vd, Nat.cast_add, Nat.cast_max] using
    (show (↑(vertexDist x y + vertexDist z w) : ℝ) ≤
      ↑(max (vertexDist x z + vertexDist y w) (vertexDist x w + vertexDist y z)) by
        exact_mod_cast vertex_four x y z w)

-- Represent a point of the Cayley tree by its distances to the vertices.
structure TreePoint where
  fn : G → ℝ
  sum_ge : ∀ x y, vd x y ≤ fn x + fn y
  attains : ∀ x, ∃ y, vd x y = fn x + fn y

lemma TreePoint.ext_fn {p q : TreePoint} (h : ∀ x, p.fn x = q.fn x) : p = q := by
  cases p
  cases q
  congr
  exact funext h

lemma TreePoint.lip (p : TreePoint) (x y : G) : p.fn x ≤ vd x y + p.fn y := by
  obtain ⟨z, hz⟩ := p.attains x
  linarith only [hz, vd_tri x y z, p.sum_ge y z]

lemma point_abs_bound (p q : TreePoint) (x : G) :
    |p.fn x - q.fn x| ≤ p.fn 1 + q.fn 1 := by
  have hp := p.lip x 1
  have hq := q.lip x 1
  have hp' := p.sum_ge x 1
  have hq' := q.sum_ge x 1
  rw [abs_le]
  constructor <;> linarith only [hp,hq,hp',hq']

noncomputable def tDist (p q : TreePoint) : ℝ := sSup (Set.range fun x => |p.fn x - q.fn x|)

lemma eval_le_tDist (p q : TreePoint) (x : G) : |p.fn x - q.fn x| ≤ tDist p q :=
  le_csSup ⟨p.fn 1 + q.fn 1, by rintro _ ⟨v,rfl⟩; exact point_abs_bound p q v⟩ ⟨x,rfl⟩

lemma tDist_le_of {p q : TreePoint} {M : ℝ} (h : ∀ x, |p.fn x - q.fn x| ≤ M) :
    tDist p q ≤ M :=
  csSup_le ⟨_, ⟨1,rfl⟩⟩ (by rintro _ ⟨v,rfl⟩; exact h v)

noncomputable instance : MetricSpace TreePoint where
  dist := tDist
  dist_self p := le_antisymm (tDist_le_of (fun _ => by simp))
    ((by simp : (0 : ℝ) ≤ |p.fn 1 - p.fn 1|).trans (eval_le_tDist p p 1))
  dist_comm p q := by simp only [tDist, abs_sub_comm (p.fn _) (q.fn _)]
  dist_triangle p q r := tDist_le_of fun x =>
    (abs_sub_le (p.fn x) (q.fn x) (r.fn x)).trans
      (add_le_add (eval_le_tDist p q x) (eval_le_tDist q r x))
  eq_of_dist_eq_zero := by
    intro p q hh
    apply TreePoint.ext_fn
    intro x
    have := eval_le_tDist p q x
    change tDist p q = 0 at hh
    rw [hh, abs_nonpos_iff, sub_eq_zero] at this
    exact this

def vertex (x : G) : TreePoint where
  fn := vd x
  sum_ge y z := by rw [← vd_symm y x]; exact vd_tri y x z
  attains y := ⟨x, by rw [vd_self, add_zero, vd_symm]⟩

lemma point_to_vertex (p : TreePoint) (x : G) : dist p (vertex x) = p.fn x := by
  refine le_antisymm (tDist_le_of (fun y => ?_)) ?_
  · change |p.fn y - vd x y| ≤ p.fn x
    have h₁ := p.sum_ge x y
    have h₂ := p.lip y x
    rw [vd_symm y x] at h₂
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  · have h := eval_le_tDist p (vertex x) x
    change |p.fn x - vd x x| ≤ dist p (vertex x) at h
    rw [vd_self, sub_zero] at h
    exact (le_abs_self _).trans h

lemma vertex_to_vertex (x y : G) : dist (vertex x) (vertex y) = vd x y :=
  point_to_vertex (vertex x) y

lemma point_formula (p : TreePoint) {x y : G} (hp : vd x y = p.fn x + p.fn y) (z : G) :
    p.fn z = max (vd x z - p.fn x) (vd y z - p.fn y) := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := p.attains z
    have hf := vd_four z w x y
    rw [hw, hp, vd_symm z x, vd_symm z y] at hf
    rcases le_total (vd x z + vd w y) (vd y z + vd w x) with h | h
    · rw [max_eq_right h] at hf
      exact (show p.fn z ≤ vd y z - p.fn y by linarith only [hf, p.sum_ge w x]).trans (le_max_right _ _)
    · rw [max_eq_left h] at hf
      exact (show p.fn z ≤ vd x z - p.fn x by linarith only [hf, p.sum_ge w y]).trans (le_max_left _ _)
  · exact max_le (by linarith only [p.sum_ge x z]) (by linarith only [p.sum_ge y z])

lemma tree_distance_formula (p q : TreePoint) {x y : G}
    (hp : vd x y = p.fn x + p.fn y) :
    dist p q = max (q.fn x - p.fn x) (q.fn y - p.fn y) := by
  let M := max (q.fn x - p.fn x) (q.fn y - p.fn y)
  have hlow (w : G) : p.fn w - q.fn w ≤ M := by
    rw [point_formula p hp w, sub_le_iff_le_add, max_le_iff]
    constructor
    · linarith only [q.sum_ge x w, show q.fn x - p.fn x ≤ M from le_max_left _ _]
    · linarith only [q.sum_ge y w, show q.fn y - p.fn y ≤ M from le_max_right _ _]
  refine le_antisymm (tDist_le_of (fun w => ?_)) ?_
  · rw [abs_le]
    obtain ⟨z,hz⟩ := q.attains w
    exact ⟨by linarith only [hz,p.sum_ge w z,hlow z], hlow w⟩
  · apply max_le
    · have h : |p.fn x - q.fn x| ≤ dist p q := eval_le_tDist p q x
      linarith only [(abs_le.mp h).1]
    · have h : |p.fn y - q.fn y| ≤ dist p q := eval_le_tDist p q y
      linarith only [(abs_le.mp h).1]

def Four (p q r s : TreePoint) : Prop :=
  dist p q + dist r s ≤ max (dist p r + dist q s) (dist p s + dist q r)

lemma extend_four (p q r s : TreePoint) (h : ∀ x : G, Four (vertex x) q r s) : Four p q r s := by
  obtain ⟨y, hp⟩ := p.attains 1
  unfold Four at *
  rw [tree_distance_formula p q hp, tree_distance_formula p r hp, tree_distance_formula p s hp]
  have h₁ := h 1
  have h₂ := h y
  rw [dist_comm (vertex 1) q, dist_comm (vertex 1) r, dist_comm (vertex 1) s,
    point_to_vertex, point_to_vertex, point_to_vertex] at h₁
  rw [dist_comm (vertex y) q, dist_comm (vertex y) r, dist_comm (vertex y) s,
    point_to_vertex, point_to_vertex, point_to_vertex] at h₂
  rw [← max_add_add_right]
  apply max_le
  · calc
      q.fn 1 - p.fn 1 + dist r s = q.fn 1 + dist r s - p.fn 1 := by ring
      _ ≤ _ := (sub_le_sub_right h₁ (p.fn 1)).trans (by
        rw [← max_sub_sub_right]
        apply max_le_max <;> linarith only [le_max_left (r.fn 1 - p.fn 1) (r.fn y - p.fn y),
          le_max_left (s.fn 1 - p.fn 1) (s.fn y - p.fn y)])
  · calc
      q.fn y - p.fn y + dist r s = q.fn y + dist r s - p.fn y := by ring
      _ ≤ _ := (sub_le_sub_right h₂ (p.fn y)).trans (by
        rw [← max_sub_sub_right]
        apply max_le_max <;> linarith only [le_max_right (r.fn 1 - p.fn 1) (r.fn y - p.fn y),
          le_max_right (s.fn 1 - p.fn 1) (s.fn y - p.fn y)])


lemma four_swap₁ (p q r s : TreePoint) : Four p q r s ↔ Four q p r s := by
  unfold Four
  rw [dist_comm p q, max_comm]
  rw [add_comm (dist q r), add_comm (dist q s)]

lemma four_swap₂ (p q r s : TreePoint) : Four p q r s ↔ Four p q s r := by
  unfold Four
  rw [dist_comm r s, max_comm]

lemma four_swap₃ (p q r s : TreePoint) : Four p q r s ↔ Four r s p q := by
  unfold Four
  rw [dist_comm p r, dist_comm q s, dist_comm p s, dist_comm q r, add_comm (dist p q),
    add_comm (dist s p)]

lemma tree_four (p q r s : TreePoint) : Four p q r s := by
  apply extend_four
  intro x
  rw [four_swap₁]
  apply extend_four
  intro y
  rw [four_swap₃]
  apply extend_four
  intro z
  rw [four_swap₁]
  apply extend_four
  intro w
  unfold Four
  simpa only [vertex_to_vertex] using vd_four w z y x

lemma abs_tree_le (p q : TreePoint) (x : G) : |p.fn x - q.fn x| ≤ dist p q :=
  eval_le_tDist p q x

noncomputable def alongTree (p q : TreePoint) (t : ℝ) (ht : 0 ≤ t) (hL : t ≤ dist p q) :
    TreePoint := by
  let L := dist p q
  let f (x : G) := max (p.fn x - t) (q.fn x - (L-t))
  have hs (x y : G) : vd x y ≤ f x + f y := by
    have hh := tree_four (vertex x) (vertex y) p q
    unfold Four at hh
    rw [vertex_to_vertex, dist_comm (vertex x) p, dist_comm (vertex x) q,
      dist_comm (vertex y) p, dist_comm (vertex y) q, point_to_vertex, point_to_vertex,
      point_to_vertex, point_to_vertex] at hh
    have h₁ (x : G) : p.fn x - t ≤ f x := le_max_left _ _
    have h₂ (x : G) : q.fn x - (L-t) ≤ f x := le_max_right _ _
    rcases le_total (p.fn x + q.fn y) (q.fn x + p.fn y) with h | h
    · rw [max_eq_right h] at hh
      linarith only [hh, h₁ y, h₂ x]
    · rw [max_eq_left h] at hh
      linarith only [hh, h₁ x, h₂ y]
  refine ⟨f, hs, ?_⟩
  intro x
  rcases le_total (p.fn x - t) (q.fn x - (L-t)) with h | h
  · obtain ⟨y,hy⟩ := q.attains x
    refine ⟨y, le_antisymm (hs x y) ?_⟩
    change f x + f y ≤ vd x y
    have hab := (abs_le.mp (abs_tree_le p q y)).2
    dsimp only [f]
    rw [max_eq_right h, hy]
    have h₀ : max (p.fn y - t) (q.fn y - (L-t)) ≤ q.fn y + (L-t) :=
      max_le (by linarith only [hab]) (by linarith only [hL])
    linarith only [h₀]
  · obtain ⟨y,hy⟩ := p.attains x
    refine ⟨y, le_antisymm (hs x y) ?_⟩
    change f x + f y ≤ vd x y
    have hab := (abs_le.mp (abs_tree_le p q y)).1
    dsimp only [f]
    rw [max_eq_left h, hy]
    have h₀ : max (p.fn y - t) (q.fn y - (L-t)) ≤ p.fn y + t :=
      max_le (by linarith only [ht]) (by linarith only [hab])
    linarith only [h₀]

lemma along_start_bound (p q : TreePoint) (t : ℝ) (ht : 0 ≤ t) (hL : t ≤ dist p q) :
    dist p (alongTree p q t ht hL) ≤ t := by
  apply tDist_le_of
  intro x
  have h := (abs_le.mp (abs_tree_le p q x)).1
  change |p.fn x - max (p.fn x - t) (q.fn x - (dist p q - t))| ≤ t
  rw [abs_le]
  constructor
  · have hh : max (p.fn x - t) (q.fn x - (dist p q - t)) ≤ p.fn x + t :=
      max_le (by linarith only [ht]) (by linarith only [h])
    linarith only [hh]
  · linarith only [le_max_left (p.fn x - t) (q.fn x - (dist p q - t))]

lemma along_end_bound (p q : TreePoint) (t : ℝ) (ht : 0 ≤ t) (hL : t ≤ dist p q) :
    dist (alongTree p q t ht hL) q ≤ dist p q - t := by
  apply tDist_le_of
  intro x
  have h := (abs_le.mp (abs_tree_le p q x)).2
  change |max (p.fn x - t) (q.fn x - (dist p q - t)) - q.fn x| ≤ dist p q - t
  rw [abs_le]
  constructor
  · linarith only [le_max_right (p.fn x - t) (q.fn x - (dist p q - t))]
  · have hh : max (p.fn x - t) (q.fn x - (dist p q - t)) ≤ q.fn x + (dist p q - t) :=
      max_le (by linarith only [h]) (by linarith only [hL])
    linarith only [hh]

lemma along_dist (p q : TreePoint) (t u : ℝ)
    (ht : 0 ≤ t) (hT : t ≤ dist p q) (hu : 0 ≤ u) (hU : u ≤ dist p q) :
    dist (alongTree p q t ht hT) (alongTree p q u hu hU) = |t-u| := by
  refine le_antisymm (tDist_le_of (fun x => ?_)) ?_
  · let f (r : ℝ) := max (p.fn x - r) (q.fn x - (dist p q - r))
    change |f t - f u| ≤ |t-u|
    have h (r s : ℝ) : f r - f s ≤ |r-s| := by
      rw [sub_le_iff_le_add]
      apply max_le
      · linarith only [neg_le_abs (r-s), le_max_left (p.fn x - s) (q.fn x - (dist p q - s))]
      · linarith only [le_abs_self (r-s), le_max_right (p.fn x - s) (q.fn x - (dist p q - s))]
    have h₁ := h t u
    have h₂ := h u t
    rw [abs_sub_comm u t] at h₂
    rw [abs_le]
    exact ⟨by linarith only [h₂], h₁⟩
  · let v := alongTree p q t ht hT
    let w := alongTree p q u hu hU
    change |t-u| ≤ dist v w
    have h₁ := dist_triangle4 p v w q
    have h₂ := dist_triangle4 p w v q
    rw [dist_comm w v] at h₂
    rw [abs_le']
    constructor <;> linarith only [h₁,h₂,along_start_bound p q t ht hT,
      along_start_bound p q u hu hU,along_end_bound p q t ht hT,along_end_bound p q u hu hU]

noncomputable def treeSegment (p q : TreePoint) (s : ℝ) : TreePoint :=
  if hs : s ∈ Set.Icc (0 : ℝ) 1 then
    alongTree p q (s * dist p q) (mul_nonneg hs.1 dist_nonneg)
      (by simpa using mul_le_mul_of_nonneg_right hs.2 (dist_nonneg : 0 ≤ dist p q))
  else p

lemma treeSegment_zero (p q : TreePoint) : treeSegment p q 0 = p := by
  unfold treeSegment
  rw [dif_pos (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)]
  exact (dist_le_zero.mp ((along_start_bound p q _ _ _).trans_eq (zero_mul _))).symm

lemma treeSegment_one (p q : TreePoint) : treeSegment p q 1 = q := by
  unfold treeSegment
  rw [dif_pos (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)]
  exact dist_le_zero.mp ((along_end_bound p q _ _ _).trans_eq (by ring))

lemma treeSegment_dist (p q : TreePoint) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (treeSegment p q s) (treeSegment p q t) = |s-t| * dist p q := by
  unfold treeSegment
  rw [dif_pos hs, dif_pos ht, along_dist, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]

lemma treeSegment_unique (p q z : TreePoint) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : dist p z = s * dist p q) (h₂ : dist z q = (1-s) * dist p q) :
    z = treeSegment p q s := by
  let w := treeSegment p q s
  have hh := tree_four p q z w
  unfold Four at hh
  have hz₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hz₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h₃ := treeSegment_dist p q hz₀ hs
  have h₄ := treeSegment_dist p q hs hz₁
  rw [treeSegment_zero, zero_sub, abs_neg, abs_of_nonneg hs.1] at h₃
  rw [treeSegment_one, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] at h₄
  rw [h₁, dist_comm q z, h₂, dist_comm q w] at hh
  change dist p w = s * dist p q at h₃
  change dist w q = (1 - s) * dist p q at h₄
  rw [h₃, h₄, max_self] at hh
  apply dist_le_zero.mp
  linarith only [hh]

lemma tree_comparison : IsCATNegOne TreePoint := by
  refine ⟨fun p q => ⟨treeSegment p q, treeSegment_zero p q, treeSegment_one p q,
    fun _ hs _ ht => treeSegment_dist p q hs ht⟩, ?_⟩
  have hc (p q z m : TreePoint) (h₁ : dist p m = dist p q / 2)
      (h₂ : dist m q = dist p q / 2) (h₃ : dist z p ≤ dist z q) :
      2 * cosh (dist p q / 2) * cosh (dist z m) ≤ cosh (dist z p) + cosh (dist z q) := by
    have h := tree_four p q z m
    unfold Four at h
    rw [h₁, dist_comm q m, h₂, dist_comm p z, dist_comm q z,
      max_eq_right (show dist z p + dist p q / 2 ≤ dist p q / 2 + dist z q by linarith only [h₃])] at h
    have hm : dist z m ≤ dist z q - dist p q / 2 := by linarith only [h]
    have hcos : cosh (dist z m) ≤ cosh (dist z q - dist p q / 2) := by
      rw [cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg (dist_nonneg.trans hm)]
      exact hm
    have ha := dist_triangle z p q
    have hb := dist_triangle p z q
    rw [dist_comm p z] at hb
    have hcos' : cosh (dist z q - dist p q) ≤ cosh (dist z p) := by
      rw [cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_le]
      constructor <;> linarith only [ha,hb]
    refine (mul_le_mul_of_nonneg_left hcos (by linarith [one_le_cosh (dist p q / 2)])).trans ?_
    rw [show 2 * cosh (dist p q / 2) * cosh (dist z q - dist p q / 2) =
        cosh (dist z q) + cosh (dist z q - dist p q) by
      have hh := congrArg₂ (· + ·) (cosh_add (dist z q - dist p q / 2) (dist p q / 2))
        (cosh_sub (dist z q - dist p q / 2) (dist p q / 2))
      rw [show dist z q - dist p q / 2 + dist p q / 2 = dist z q by ring,
        show dist z q - dist p q / 2 - dist p q / 2 = dist z q - dist p q by ring] at hh
      nlinarith only [hh]]
    linarith only [hcos']
  intro p q z m h₁ h₂
  rcases le_total (dist z p) (dist z q) with h | h
  · exact hc p q z m h₁ h₂ h
  · rw [add_comm, dist_comm p q]
    exact hc q p z m (by rw [dist_comm q m, dist_comm q p, h₂])
      (by rw [dist_comm m p, dist_comm q p, h₁]) h


lemma tree_action_exists : ∃ (Y : Type) (_ : MetricSpace Y) (_ : MulAction G Y),
    Nonempty Y ∧ IsCATNegOne Y ∧ IsCocompactIsometric (G := G) (X := Y) ∧
      ProperlyDiscontinuousSMul G Y := by
  let act (g : G) (p : TreePoint) : TreePoint :=
    { fn := fun x => p.fn (g⁻¹*x)
      sum_ge := fun x y => by simpa only [vd_left] using p.sum_ge (g⁻¹*x) (g⁻¹*y)
      attains := fun x => by
        obtain ⟨y,hy⟩ := p.attains (g⁻¹*x)
        refine ⟨g*y, ?_⟩
        rw [← vd_left g⁻¹ x (g*y), inv_mul_cancel_left]
        exact hy }
  letI : MulAction G TreePoint :=
    { smul := act
      one_smul := fun p => TreePoint.ext_fn (fun x => by
        change p.fn ((1 : G)⁻¹*x) = p.fn x
        rw [inv_one, one_mul])
      mul_smul := fun g h p => TreePoint.ext_fn (fun x => by
        change p.fn ((g*h)⁻¹*x) = p.fn (h⁻¹*(g⁻¹*x))
        rw [mul_inv_rev, mul_assoc]) }
  have hfn (g : G) (p : TreePoint) (x : G) : (g • p).fn x = p.fn (g⁻¹*x) := rfl
  have hiso (g : G) (p q : TreePoint) : dist (g • p) (g • q) = dist p q := by
    refine le_antisymm (tDist_le_of (fun x => ?_)) (tDist_le_of (fun x => ?_))
    · rw [hfn,hfn]
      exact abs_tree_le p q (g⁻¹*x)
    · have h := abs_tree_le (g • p) (g • q) (g*x)
      rwa [hfn,hfn,inv_mul_cancel_left] at h
  have hv (g x : G) : g • vertex x = vertex (g*x) := by
    apply TreePoint.ext_fn
    intro w
    change vd x (g⁻¹*w) = vd (g*x) w
    rw [← vd_left g x (g⁻¹*w), mul_inv_cancel_left]
  have hsingle (l : Letter) : (FreeGroup.mk [l]).toWord = [l] := by
    rw [FreeGroup.toWord_mk, (show FreeGroup.IsReduced [l] from List.IsChain.singleton _).reduce_eq]
  have hedg (g : G) (l : Letter) : vertexDist g (g * FreeGroup.mk [l]) = 1 := by
    rw [vertexDist, inv_mul_cancel_left, hsingle]
    rfl
  have hnext (x y : G) (hxy : vertexDist x y ≠ 0) :
      ∃ l : Letter, vertexDist (x * FreeGroup.mk [l]) y + 1 = vertexDist x y := by
    let w := (x⁻¹*y).toWord
    have hw : w ≠ [] := fun h => hxy (show w.length = 0 by rw [h]; rfl)
    obtain ⟨l,r,hr⟩ := List.exists_cons_of_ne_nil hw
    have hinv : (x * FreeGroup.mk [l])⁻¹*y = FreeGroup.mk r := by
      have hh := FreeGroup.mk_toWord (x := x⁻¹*y)
      change FreeGroup.mk w = _ at hh
      rw [hr] at hh
      change FreeGroup.mk [l] * FreeGroup.mk r = _ at hh
      rw [mul_inv_rev, mul_assoc, ← hh, inv_mul_cancel_left]
    have hred : FreeGroup.IsReduced r := by
      have hh : FreeGroup.IsReduced w := FreeGroup.isReduced_toWord
      rw [hr] at hh
      exact (List.isChain_cons.mp hh).2
    refine ⟨l, ?_⟩
    change ((x * FreeGroup.mk [l])⁻¹*y).toWord.length + 1 = w.length
    rw [hinv, FreeGroup.toWord_mk, hred.reduce_eq, hr, List.length_cons]
  have onEdge (p : TreePoint) (n : ℕ) (x y : G) (hn : vertexDist x y = n)
      (hp : vd x y = p.fn x + p.fn y) :
      ∃ g : G, ∃ l : Letter, p.fn g + p.fn (g * FreeGroup.mk [l]) = 1 := by
    induction n using Nat.strong_induction_on generalizing x y with
    | h n ih =>
      by_cases hz : n = 0
      · have he := vertexDist_eq_zero (hn.trans hz)
        subst y
        rw [vd_self] at hp
        refine ⟨x, (false,true), ?_⟩
        have hfnx : p.fn x = 0 := by linarith only [hp]
        have hvd : vd x (x * FreeGroup.mk [(false,true)]) = 1 := by unfold vd; exact_mod_cast hedg x (false,true)
        have h₁ := p.sum_ge x (x * FreeGroup.mk [(false,true)])
        have h₂ := p.lip (x * FreeGroup.mk [(false,true)]) x
        rw [vd_symm _ x, hvd] at h₂
        linarith only [h₁,h₂,hvd,hfnx]
      · obtain ⟨l,hl⟩ := hnext x y (fun h => hz (hn.symm.trans h))
        let u := x * FreeGroup.mk [l]
        have hxu : vd x u = 1 := by unfold vd; exact_mod_cast hedg x l
        have huy : vd u y + 1 = vd x y := by unfold vd; exact_mod_cast hl
        have hfu := point_formula p hp u
        rw [hxu, vd_symm y u, show vd u y - p.fn y = p.fn x - 1 by linarith only [huy,hp]] at hfu
        rcases le_total (p.fn x) 1 with h | h
        · rw [max_eq_left (by linarith only [h])] at hfu
          exact ⟨x,l,by change p.fn x + p.fn u = _; linarith only [hfu]⟩
        · rw [max_eq_right (by linarith only [h])] at hfu
          have hlen : vertexDist u y + 1 = n := hl.trans hn
          exact ih (vertexDist u y) (by omega) u y rfl
            (by linarith only [hfu,huy,hp])
  have normalize (p : TreePoint) :
      ∃ g : G, ∃ i : Bool, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        p = g • treeSegment (vertex 1) (vertex (FreeGroup.of i)) t := by
    obtain ⟨y,hy⟩ := p.attains 1
    obtain ⟨g,l,hgl⟩ := onEdge p (vertexDist 1 y) 1 y rfl hy
    have hs (g : G) (i : Bool)
        (hp : p.fn g + p.fn (g * FreeGroup.of i) = 1) :
        ∃ t ∈ Set.Icc (0 : ℝ) 1, p = g • treeSegment (vertex 1) (vertex (FreeGroup.of i)) t := by
      have hp₀ : 0 ≤ p.fn g := by
        have h := p.sum_ge g g
        rw [vd_self] at h
        linarith
      have hp₁ : p.fn g ≤ 1 := by
        have h := p.sum_ge (g * FreeGroup.of i) (g * FreeGroup.of i)
        rw [vd_self] at h
        linarith only [h,hp]
      refine ⟨p.fn g, ⟨hp₀,hp₁⟩, ?_⟩
      have hdist : dist (vertex 1) (vertex (FreeGroup.of i)) = 1 := by
        rw [vertex_to_vertex]
        have h := hedg 1 (i,true)
        rw [one_mul] at h
        unfold vd
        exact_mod_cast h
      have hEq : g⁻¹ • p = treeSegment (vertex 1) (vertex (FreeGroup.of i)) (p.fn g) := by
        apply treeSegment_unique _ _ _ ⟨hp₀,hp₁⟩
        · rw [← hiso g, smul_smul, mul_inv_cancel, one_smul, hv, mul_one, dist_comm (vertex g),
            point_to_vertex, hdist, mul_one]
        · rw [← hiso g, smul_smul, mul_inv_cancel, one_smul, hv, point_to_vertex, hdist, mul_one]
          linarith only [hp]
      rw [← hEq, smul_smul, mul_inv_cancel, one_smul]
    rcases l with ⟨i,j⟩
    cases j
    · have h₀ : FreeGroup.mk [(i,false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [h₀] at hgl
      refine ⟨g * (FreeGroup.of i)⁻¹, i, hs _ _ ?_⟩
      rwa [mul_assoc, inv_mul_cancel, mul_one, add_comm]
    · exact ⟨g,i,hs g i hgl⟩
  let Q := MulAction.orbitRel.Quotient G TreePoint
  let proj : TreePoint → Q := Quotient.mk''
  have hproj : Continuous proj := continuous_quotient_mk'
  have cover : (Set.univ : Set Q) =
      (proj ∘ treeSegment (vertex 1) (vertex genA)) '' Set.Icc 0 1 ∪
        (proj ∘ treeSegment (vertex 1) (vertex genB)) '' Set.Icc 0 1 := by
    apply Set.Subset.antisymm ?_ (Set.subset_univ _)
    intro q _
    obtain ⟨p,rfl⟩ := Quotient.exists_rep q
    obtain ⟨g,i,t,ht,hp⟩ := normalize p
    have he : proj p = proj (treeSegment (vertex 1) (vertex (FreeGroup.of i)) t) := by
      apply Quotient.sound
      change ∃ h : G, h • treeSegment (vertex 1) (vertex (FreeGroup.of i)) t = p
      exact ⟨g,hp.symm⟩
    cases i
    · exact Or.inl ⟨t,ht,he.symm⟩
    · exact Or.inr ⟨t,ht,he.symm⟩
  have hcont (g : G) : ContinuousOn (treeSegment (vertex 1) (vertex g)) (Set.Icc (0 : ℝ) 1) := by
    let L := dist (vertex 1) (vertex g)
    apply (show LipschitzOnWith ⟨L,dist_nonneg⟩ (treeSegment (vertex 1) (vertex g))
      (Set.Icc (0 : ℝ) 1) from ?_).continuousOn
    intro s hs t ht
    rw [edist_dist, edist_dist, treeSegment_dist _ _ hs ht, Real.dist_eq,
      ENNReal.ofReal_mul (abs_nonneg _)]
    simp [L, ENNReal.ofReal_eq_coe_nnreal]
    exact le_of_eq (mul_comm _ _)
  have hcomp : CompactSpace Q := by
    refine ⟨?_⟩
    rw [cover]
    exact (isCompact_Icc.image_of_continuousOn (hproj.comp_continuousOn (hcont genA))).union
      (isCompact_Icc.image_of_continuousOn (hproj.comp_continuousOn (hcont genB)))
  have hfinite (n : ℕ) : {w : List Letter | w.length ≤ n}.Finite := by
    induction n with
    | zero =>
      apply (Set.finite_singleton []).subset
      intro w hw
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    | succ n ih =>
      let S : Set (Letter × List Letter) := Set.univ ×ˢ {w | w.length ≤ n}
      have hS : S.Finite := Set.finite_univ.prod ih
      apply ((Set.finite_singleton ([] : List Letter)).union
        (hS.image (fun p => p.1 :: p.2))).subset
      intro w hw
      cases w with
      | nil => exact Or.inl rfl
      | cons a w => exact Or.inr ⟨(a,w), ⟨Set.mem_univ _, Nat.le_of_succ_le_succ hw⟩, rfl⟩
  have hproper : ProperlyDiscontinuousSMul G TreePoint := by
    constructor
    intro K L hK hL
    let o := vertex 1
    obtain ⟨A,hA⟩ := (hK.image (continuous_const.dist continuous_id : Continuous (dist o))).bddAbove
    obtain ⟨B,hB⟩ := (hL.image (continuous_const.dist continuous_id : Continuous (dist o))).bddAbove
    obtain ⟨n,hn⟩ := exists_nat_gt (A+B)
    have hF : {g : G | g.toWord.length ≤ n}.Finite :=
      Set.Finite.of_finite_image (f := FreeGroup.toWord)
        ((hfinite n).subset (by rintro _ ⟨g,hg,rfl⟩; exact hg))
        (by intro x _ y _ hxy; exact FreeGroup.toWord_injective hxy)
    refine hF.subset ?_
    intro g hg
    obtain ⟨q,⟨⟨p,hp,rfl⟩,hq⟩⟩ := hg
    have hh := dist_triangle o (g • p) (g • o)
    rw [hiso g p o, dist_comm p o, hv, mul_one, vertex_to_vertex] at hh
    have h₁ := hA (show dist o p ∈ dist o '' K from ⟨p,hp,rfl⟩)
    have h₂ := hB (show dist o (g • p) ∈ dist o '' L from ⟨_,hq,rfl⟩)
    have hf : vd 1 g ≤ (n : ℝ) := by linarith only [hh,h₁,h₂,hn]
    simpa [vd, vertexDist] using hf
  exact ⟨TreePoint, inferInstance, inferInstance, ⟨vertex 1⟩, tree_comparison, ⟨hiso,hcomp⟩, hproper⟩

end MO198779

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198779.main) := by
  intro h
  obtain ⟨X,m,act,x,a,C,hcat,hcc,ha,hC,hd⟩ :=
    h MO198779.G MO198779.generators MO198779.closure_generators MO198779.tree_action_exists
  letI : MetricSpace X := m
  letI : MulAction MO198779.G X := act
  exact MO198779.no_rough_orbit x a C hcat hcc.1 ha hC hd
