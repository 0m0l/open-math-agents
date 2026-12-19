import OMAReductions.R_mo_218508_R3

-- Step mo-218508.R3.H4: hypothesis H4 of reduction mo-218508.R3
-- Credit: @para1lel

open Set Real MeasureTheory Filter Topology

namespace OMA_mo_218508_R3_H4

private noncomputable def L (i : ℕ) : ℝ := 2 * π * (6 : ℝ) ^ i

private noncomputable def cut (i : ℕ) : ℝ := 1 / L i

private lemma L_pos (i : ℕ) : 0 < L i := by
  unfold L; positivity

private lemma cut_pos (i : ℕ) : 0 < cut i := by
  unfold cut; exact one_div_pos.mpr (L_pos i)

private lemma L_succ (i : ℕ) : L (i + 1) = 6 * L i := by
  unfold L; rw [pow_succ]; ring

private lemma cut_succ (i : ℕ) : cut (i + 1) = cut i / 6 := by
  unfold cut; rw [L_succ]; ring

private lemma cut_strictAnti : StrictAnti cut := by
  refine strictAnti_nat_of_succ_lt fun i => ?_
  rw [cut_succ]
  linarith [cut_pos i]

private lemma tendsto_cut_zero : Tendsto cut atTop (𝓝 0) := by
  have h1 : Tendsto (fun i : ℕ => (6 : ℝ) ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h2 : Tendsto L atTop atTop :=
    Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π) h1
  exact (tendsto_inv_atTop_zero.comp h2).congr fun i => by simp [cut]

private lemma cos_L (i : ℕ) : cos (L i) = 1 := by
  unfold L
  have h : 2 * π * (6 : ℝ) ^ i = ((6 ^ i : ℕ) : ℝ) * (2 * π) := by push_cast; ring
  rw [h, Real.cos_nat_mul_two_pi]

private lemma sin_L (i : ℕ) : sin (L i) = 0 := by
  unfold L
  have h : 2 * π * (6 : ℝ) ^ i = ((2 * 6 ^ i : ℕ) : ℝ) * π := by push_cast; ring
  rw [h, Real.sin_nat_mul_pi]

private lemma sin_two_L (i : ℕ) : sin (2 * L i) = 0 := by
  unfold L
  have h : 2 * (2 * π * (6 : ℝ) ^ i) = ((4 * 6 ^ i : ℕ) : ℝ) * π := by push_cast; ring
  rw [h, Real.sin_nat_mul_pi]

private lemma cos_two_L (i : ℕ) : cos (2 * L i) = 1 := by
  unfold L
  have h : 2 * (2 * π * (6 : ℝ) ^ i) = ((2 * 6 ^ i : ℕ) : ℝ) * (2 * π) := by push_cast; ring
  rw [h, Real.cos_nat_mul_two_pi]

private noncomputable def K (x : ℝ) : ℝ := |x| * (1 - cos (1 / x))

private noncomputable def g (x : ℝ) : ℝ := x * (1 - cos (1 / x))

private noncomputable def g' (x : ℝ) : ℝ := (1 - cos (1 / x)) - sin (1 / x) / x

private lemma K_neg (x : ℝ) : K (-x) = K x := by
  simp [K, div_neg, cos_neg]

private lemma K_nonneg (x : ℝ) : 0 ≤ K x :=
  mul_nonneg (abs_nonneg x) (sub_nonneg.mpr (cos_le_one _))

private lemma g'_neg (x : ℝ) : g' (-x) = g' x := by
  unfold g'
  rw [div_neg, cos_neg, sin_neg, div_neg]
  ring

private lemma K_cut (i : ℕ) : K (cut i) = 0 := by
  have hinv : 1 / cut i = L i := by unfold cut; rw [one_div_one_div]
  simp [K, hinv, cos_L]

private lemma K_neg_cut (i : ℕ) : K (-cut i) = 0 := by
  rw [K_neg, K_cut]

private lemma g'_cut (i : ℕ) : g' (cut i) = 0 := by
  have hinv : 1 / cut i = L i := by unfold cut; rw [one_div_one_div]
  simp [g', hinv, cos_L, sin_L]

private lemma g'_neg_cut (i : ℕ) : g' (-cut i) = 0 := by
  rw [g'_neg, g'_cut]

private lemma hasDerivAt_g {x : ℝ} (hx : x ≠ 0) : HasDerivAt g (g' x) x := by
  have hinv : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x ^ 2)) x := by
    simpa [one_div] using hasDerivAt_inv hx
  have hcos : HasDerivAt (fun t : ℝ => cos (1 / t)) (-sin (1 / x) * -(1 / x ^ 2)) x :=
    (hasDerivAt_cos (1 / x)).comp x hinv
  have hsub : HasDerivAt (fun t : ℝ => 1 - cos (1 / t)) (0 - (-sin (1 / x) * -(1 / x ^ 2))) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub hcos).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hmul : HasDerivAt g (1 * (1 - cos (1 / x)) + x * (0 - -sin (1 / x) * -(1 / x ^ 2))) x :=
    ((hasDerivAt_id x).mul hsub).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  refine hmul.congr_deriv ?_
  unfold g'
  field_simp [hx]
  ring

private lemma hasDerivAt_K {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt K (if 0 ≤ x then g' x else -g' x) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hnot : ¬ (0 ≤ x) := not_le.mpr hlt
    rw [if_neg hnot]
    have hev : K =ᶠ[𝓝 x] fun t => g (-t) := by
      filter_upwards [gt_mem_nhds hlt] with t ht
      have htn : t < 0 := ht
      simp [K, g, abs_of_neg htn, div_neg, cos_neg]
    have hcomp : HasDerivAt (fun t => g (-t)) (g' (-x) * (-1)) x :=
      (hasDerivAt_g (neg_ne_zero.mpr hx)).comp x (hasDerivAt_neg x)
    have hder : HasDerivAt K (g' (-x) * (-1)) x := hcomp.congr_of_eventuallyEq hev
    refine hder.congr_deriv ?_
    rw [g'_neg]; ring
  · rw [if_pos hgt.le]
    have hev : K =ᶠ[𝓝 x] g := by
      filter_upwards [lt_mem_nhds hgt] with t ht
      simp [K, g, abs_of_pos ht]
    exact (hasDerivAt_g hx).congr_of_eventuallyEq hev

private lemma continuousAt_g' {x : ℝ} (hx : x ≠ 0) : ContinuousAt g' x := by
  unfold g'
  have hinv : ContinuousAt (fun t : ℝ => 1 / t) x :=
    continuousAt_const.div continuousAt_id hx
  exact (continuousAt_const.sub (continuous_cos.continuousAt.comp hinv)).sub
    ((continuous_sin.continuousAt.comp hinv).div continuousAt_id hx)

private lemma hasDerivAt_piecewise_zero {φ h : ℝ → ℝ} {c : ℝ}
    (hφc : φ c = 0) (hhc : h c = 0) (hhd : HasDerivAt h 0 c)
    (heither : ∀ᶠ x in 𝓝 c, φ x = h x ∨ φ x = 0) :
    HasDerivAt φ 0 c := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hhd ⊢
  refine squeeze_zero_norm' ?_ (by simpa using hhd.norm)
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), φ (c + t) = h (c + t) ∨ φ (c + t) = 0 := by
    have hcont : Tendsto (fun t : ℝ => c + t) (𝓝 (0 : ℝ)) (𝓝 c) := by
      have h := (continuous_add_left c).tendsto (0 : ℝ)
      rwa [add_zero] at h
    exact (hcont.eventually heither).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev] with t ht
  simp only [hφc, hhc, sub_zero, norm_smul]
  rcases ht with h1 | h2
  · rw [h1, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
  · rw [h2, norm_zero, mul_zero]
    positivity

private lemma continuousAt_piecewise_zero {φ h : ℝ → ℝ} {c : ℝ}
    (hφc : φ c = 0) (hhc : h c = 0) (hhcont : ContinuousAt h c)
    (heither : ∀ᶠ x in 𝓝 c, |φ x| ≤ |h x|) :
    ContinuousAt φ c := by
  rw [ContinuousAt, hφc, tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Tendsto (fun x => ‖h x‖) (𝓝 c) (𝓝 0) := by
    simpa [hhc] using hhcont.norm.tendsto
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [heither] with x hx
  simpa [Real.norm_eq_abs] using hx

private noncomputable def Φ : ℕ → ℝ → ℝ
  | 0, x => if cut 0 ≤ |x| then K x else 0
  | i + 1, x => if cut (i + 1) ≤ |x| ∧ |x| ≤ cut i then K x else 0

private noncomputable def Φ' : ℕ → ℝ → ℝ
  | 0, x => if cut 0 ≤ |x| then (if 0 ≤ x then g' x else -g' x) else 0
  | i + 1, x => if cut (i + 1) ≤ |x| ∧ |x| ≤ cut i then (if 0 ≤ x then g' x else -g' x) else 0

private lemma Φ_zero (i : ℕ) : Φ i 0 = 0 := by
  cases i <;> simp [Φ, K]

private lemma Φ_nonneg (i : ℕ) (x : ℝ) : 0 ≤ Φ i x := by
  cases i with
  | zero =>
    simp only [Φ]; split_ifs; exact K_nonneg x; exact le_rfl
  | succ i =>
    simp only [Φ]; split_ifs; exact K_nonneg x; exact le_rfl

private lemma Φ_even (i : ℕ) (x : ℝ) : Φ i (-x) = Φ i x := by
  cases i with
  | zero => simp [Φ, K_neg]
  | succ i => simp [Φ, K_neg]

private lemma Φ'_odd_sq (i : ℕ) (x : ℝ) : Φ' i (-x) ^ 2 = Φ' i x ^ 2 := by
  cases i with
  | zero =>
    simp only [Φ', abs_neg]
    split_ifs <;> simp [g'_neg]
  | succ i =>
    simp only [Φ', abs_neg]
    split_ifs <;> simp [g'_neg]

private lemma hasDerivAt_Φ (i : ℕ) (x : ℝ) : HasDerivAt (Φ i) (Φ' i x) x := by
  cases i with
  | zero =>
    by_cases hgt : cut 0 < |x|
    · have hx : x ≠ 0 := by
        intro h0; subst h0; simp at hgt; linarith [cut_pos 0]
      have hge : cut 0 ≤ |x| := hgt.le
      have hev : Φ 0 =ᶠ[𝓝 x] K := by
        have hopen : IsOpen {t : ℝ | cut 0 < |t|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hgt] with t ht
        simp [Φ, ht.le]
      have hder := (hasDerivAt_K hx).congr_of_eventuallyEq hev
      simpa [Φ', hge] using hder
    · by_cases hlt : |x| < cut 0
      · have hnot : ¬ (cut 0 ≤ |x|) := not_le.mpr hlt
        have hev : Φ 0 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {t : ℝ | |t| < cut 0} := isOpen_lt continuous_abs continuous_const
          filter_upwards [hopen.mem_nhds hlt] with t ht
          simp [Φ, not_le.mpr ht]
        have hder := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
        simpa [Φ', hnot] using hder
      · have heq : |x| = cut 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hx : x ≠ 0 := by intro h0; subst h0; simp at heq; linarith [cut_pos 0]
        have hK0 : K x = 0 := by
          rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl
          · exact K_cut 0
          · exact K_neg_cut 0
        have hg'0 : g' x = 0 := by
          rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl
          · exact g'_cut 0
          · exact g'_neg_cut 0
        have hΦ'0 : Φ' 0 x = 0 := by simp [Φ', heq, hg'0]
        rw [hΦ'0]
        refine hasDerivAt_piecewise_zero (h := K) ?_ hK0 ?_ ?_
        · simp [Φ, heq, hK0]
        · have hd := hasDerivAt_K hx
          simpa [hg'0] using hd
        · refine Filter.Eventually.of_forall fun t => ?_
          simp only [Φ]; split_ifs <;> simp
  | succ i =>
    by_cases hin : cut (i + 1) < |x| ∧ |x| < cut i
    · have hx : x ≠ 0 := by
        intro h0; subst h0; simp at hin; linarith [cut_pos (i + 1)]
      have hev : Φ (i + 1) =ᶠ[𝓝 x] K := by
        have hopen : IsOpen {t : ℝ | cut (i + 1) < |t| ∧ |t| < cut i} :=
          (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
        filter_upwards [hopen.mem_nhds hin] with t ht
        simp [Φ, ht.1.le, ht.2.le]
      have hder := (hasDerivAt_K hx).congr_of_eventuallyEq hev
      simpa [Φ', hin.1.le, hin.2.le] using hder
    · by_cases hout : |x| < cut (i + 1) ∨ cut i < |x|
      · have hnot : ¬ (cut (i + 1) ≤ |x| ∧ |x| ≤ cut i) := by
          rintro ⟨h1, h2⟩; rcases hout with h3 | h3 <;> linarith
        have hev : Φ (i + 1) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {t : ℝ | |t| < cut (i + 1) ∨ cut i < |t|} :=
            (isOpen_lt continuous_abs continuous_const).union (isOpen_lt continuous_const continuous_abs)
          filter_upwards [hopen.mem_nhds hout] with t ht
          have hnt : ¬ (cut (i + 1) ≤ |t| ∧ |t| ≤ cut i) := by
            rintro ⟨h1, h2⟩; rcases ht with h3 | h3 <;> linarith
          simp [Φ, hnt]
        have hder := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
        simpa [Φ', hnot] using hder
      · have heq : |x| = cut (i + 1) ∨ |x| = cut i := by
          push Not at hin hout
          rcases eq_or_lt_of_le hout.1 with h1 | h1
          · exact Or.inl h1.symm
          · exact Or.inr (le_antisymm hout.2 (hin h1))
        have hx : x ≠ 0 := by
          intro h0; subst h0; simp at heq
          rcases heq with h | h
          · linarith [cut_pos (i + 1)]
          · linarith [cut_pos i]
        have hK0 : K x = 0 := by
          rcases heq with h | h <;> rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
          · exact K_cut (i + 1)
          · exact K_neg_cut (i + 1)
          · exact K_cut i
          · exact K_neg_cut i
        have hg'0 : g' x = 0 := by
          rcases heq with h | h <;> rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
          · exact g'_cut (i + 1)
          · exact g'_neg_cut (i + 1)
          · exact g'_cut i
          · exact g'_neg_cut i
        have hΦ'0 : Φ' (i + 1) x = 0 := by
          simp only [Φ']; split_ifs <;> simp [hg'0]
        rw [hΦ'0]
        refine hasDerivAt_piecewise_zero (h := K) ?_ hK0 ?_ ?_
        · simp only [Φ]; split_ifs <;> simp [hK0]
        · have hd := hasDerivAt_K hx
          simpa [hg'0] using hd
        · refine Filter.Eventually.of_forall fun t => ?_
          simp only [Φ]; split_ifs <;> simp

private lemma continuous_Φ' (i : ℕ) : Continuous (Φ' i) := by
  rw [continuous_iff_continuousAt]
  intro x
  cases i with
  | zero =>
    by_cases hgt : cut 0 < |x|
    · have hx : x ≠ 0 := by intro h0; subst h0; simp at hgt; linarith [cut_pos 0]
      rcases lt_or_gt_of_ne hx with hlt0 | hgt0
      · have hev : Φ' 0 =ᶠ[𝓝 x] fun t => -g' t := by
          have hopen : IsOpen {t : ℝ | cut 0 < |t| ∧ t < 0} :=
            (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_id continuous_const)
          filter_upwards [hopen.mem_nhds ⟨hgt, hlt0⟩] with t ht
          simp [Φ', ht.1.le, not_le.mpr ht.2]
        exact (continuousAt_g' hx).neg.congr hev.symm
      · have hev : Φ' 0 =ᶠ[𝓝 x] g' := by
          have hopen : IsOpen {t : ℝ | cut 0 < |t| ∧ 0 < t} :=
            (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_const continuous_id)
          filter_upwards [hopen.mem_nhds ⟨hgt, hgt0⟩] with t ht
          simp [Φ', ht.1.le, ht.2.le]
        exact (continuousAt_g' hx).congr hev.symm
    · by_cases hlt : |x| < cut 0
      · have hev : Φ' 0 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {t : ℝ | |t| < cut 0} := isOpen_lt continuous_abs continuous_const
          filter_upwards [hopen.mem_nhds hlt] with t ht
          simp [Φ', not_le.mpr ht]
        exact continuousAt_const.congr hev.symm
      · have heq : |x| = cut 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hx : x ≠ 0 := by intro h0; subst h0; simp at heq; linarith [cut_pos 0]
        have hg'0 : g' x = 0 := by
          rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl
          · exact g'_cut 0
          · exact g'_neg_cut 0
        refine continuousAt_piecewise_zero (h := g') ?_ hg'0 (continuousAt_g' hx) ?_
        · simp [Φ', heq, hg'0]
        · refine Filter.Eventually.of_forall fun t => ?_
          simp only [Φ']; split_ifs <;> simp
  | succ i =>
    by_cases hin : cut (i + 1) < |x| ∧ |x| < cut i
    · have hx : x ≠ 0 := by intro h0; subst h0; simp at hin; linarith [cut_pos (i + 1)]
      rcases lt_or_gt_of_ne hx with hlt0 | hgt0
      · have hev : Φ' (i + 1) =ᶠ[𝓝 x] fun t => -g' t := by
          have hopen : IsOpen {t : ℝ | (cut (i + 1) < |t| ∧ |t| < cut i) ∧ t < 0} :=
            ((isOpen_lt continuous_const continuous_abs).inter
              (isOpen_lt continuous_abs continuous_const)).inter
              (isOpen_lt continuous_id continuous_const)
          filter_upwards [hopen.mem_nhds ⟨hin, hlt0⟩] with t ht
          simp [Φ', ht.1.1.le, ht.1.2.le, not_le.mpr ht.2]
        exact (continuousAt_g' hx).neg.congr hev.symm
      · have hev : Φ' (i + 1) =ᶠ[𝓝 x] g' := by
          have hopen : IsOpen {t : ℝ | (cut (i + 1) < |t| ∧ |t| < cut i) ∧ 0 < t} :=
            ((isOpen_lt continuous_const continuous_abs).inter
              (isOpen_lt continuous_abs continuous_const)).inter
              (isOpen_lt continuous_const continuous_id)
          filter_upwards [hopen.mem_nhds ⟨hin, hgt0⟩] with t ht
          simp [Φ', ht.1.1.le, ht.1.2.le, ht.2.le]
        exact (continuousAt_g' hx).congr hev.symm
    · by_cases hout : |x| < cut (i + 1) ∨ cut i < |x|
      · have hev : Φ' (i + 1) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {t : ℝ | |t| < cut (i + 1) ∨ cut i < |t|} :=
            (isOpen_lt continuous_abs continuous_const).union (isOpen_lt continuous_const continuous_abs)
          filter_upwards [hopen.mem_nhds hout] with t ht
          have hnt : ¬ (cut (i + 1) ≤ |t| ∧ |t| ≤ cut i) := by
            rintro ⟨h1, h2⟩; rcases ht with h3 | h3 <;> linarith
          simp [Φ', hnt]
        exact continuousAt_const.congr hev.symm
      · have heq : |x| = cut (i + 1) ∨ |x| = cut i := by
          push Not at hin hout
          rcases eq_or_lt_of_le hout.1 with h1 | h1
          · exact Or.inl h1.symm
          · exact Or.inr (le_antisymm hout.2 (hin h1))
        have hx : x ≠ 0 := by
          intro h0; subst h0; simp at heq
          rcases heq with h | h
          · linarith [cut_pos (i + 1)]
          · linarith [cut_pos i]
        have hg'0 : g' x = 0 := by
          rcases heq with h | h <;> rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
          · exact g'_cut (i + 1)
          · exact g'_neg_cut (i + 1)
          · exact g'_cut i
          · exact g'_neg_cut i
        refine continuousAt_piecewise_zero (h := g') ?_ hg'0 (continuousAt_g' hx) ?_
        · simp only [Φ']; split_ifs <;> simp [hg'0]
        · refine Filter.Eventually.of_forall fun t => ?_
          simp only [Φ']; split_ifs <;> simp

private lemma deriv_Φ (i : ℕ) : deriv (Φ i) = Φ' i :=
  funext fun x => (hasDerivAt_Φ i x).deriv

private lemma contDiff_Φ (i : ℕ) : ContDiff ℝ 1 (Φ i) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x => (hasDerivAt_Φ i x).differentiableAt, by rw [deriv_Φ]; exact continuous_Φ' i⟩

private lemma continuous_Φ (i : ℕ) : Continuous (Φ i) :=
  (contDiff_Φ i).continuous

private lemma hasSum_Φ (x : ℝ) : HasSum (fun i => Φ i x) (|x| * (1 - cos (1 / x))) := by
  change HasSum (fun i => Φ i x) (K x)
  by_cases h0 : x = 0
  · subst h0
    have hK : K 0 = 0 := by simp [K]
    rw [hK]
    simp [Φ_zero, hasSum_zero]
  · have hax : 0 < |x| := abs_pos.mpr h0
    by_cases hge : cut 0 ≤ |x|
    · rcases eq_or_lt_of_le hge with heq | hgt
      · have hK0 : K x = 0 := by
          rcases eq_or_eq_neg_of_abs_eq heq.symm with rfl | rfl
          · exact K_cut 0
          · exact K_neg_cut 0
        have hall : ∀ i, Φ i x = 0 := by
          intro i; cases i <;> simp [Φ, hK0]
        rw [hK0]
        simp [hall, hasSum_zero]
      · have hzero : ∀ i ≠ 0, Φ i x = 0 := by
          intro i hi
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
          have hle : cut j ≤ cut 0 := cut_strictAnti.antitone (Nat.zero_le j)
          have hnot : ¬ (cut (j + 1) ≤ |x| ∧ |x| ≤ cut j) := by
            intro hc; linarith
          simp [Φ, hnot]
        have hval : Φ 0 x = K x := by simp [Φ, hge]
        rw [← hval]
        exact hasSum_single 0 hzero
    · have hlt0 : |x| < cut 0 := not_le.mp hge
      have hex : ∃ m : ℕ, cut m ≤ |x| := by
        have hev := tendsto_cut_zero.eventually (gt_mem_nhds hax)
        obtain ⟨m, hm⟩ := hev.exists
        exact ⟨m, hm.le⟩
      classical
      let m := Nat.find hex
      have hm_le : cut m ≤ |x| := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
        rw [hm0] at hm_le
        linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
      have hgt_k : |x| < cut k := by
        have hltm : k < m := by omega
        exact not_le.mp (Nat.find_min hex hltm)
      have hle_k1 : cut (k + 1) ≤ |x| := by simpa [hk] using hm_le
      rcases eq_or_lt_of_le hle_k1 with heq | hgt_k1
      · have hK0 : K x = 0 := by
          rcases eq_or_eq_neg_of_abs_eq heq.symm with rfl | rfl
          · exact K_cut (k + 1)
          · exact K_neg_cut (k + 1)
        have hall : ∀ i, Φ i x = 0 := by
          intro i; cases i <;> simp [Φ, hK0]
        rw [hK0]
        simp [hall, hasSum_zero]
      · have hzero : ∀ i ≠ k + 1, Φ i x = 0 := by
          intro i hi
          cases i with
          | zero => simp [Φ, not_le.mpr hlt0]
          | succ j =>
            have hjne : j ≠ k := fun h => hi (congrArg Nat.succ h)
            rcases lt_or_gt_of_ne hjne with hltj | hgtj
            · have h1 : j + 1 ≤ k := hltj
              have h2 : cut k ≤ cut (j + 1) := cut_strictAnti.antitone h1
              have hnot : ¬ (cut (j + 1) ≤ |x| ∧ |x| ≤ cut j) := by
                intro hc; linarith
              simp [Φ, hnot]
            · have h1 : k + 1 ≤ j := hgtj
              have h3 : cut j ≤ cut (k + 1) := cut_strictAnti.antitone h1
              have hnot : ¬ (cut (j + 1) ≤ |x| ∧ |x| ≤ cut j) := by
                intro hc; linarith
              simp [Φ, hnot]
        have hval : Φ (k + 1) x = K x := by simp [Φ, hle_k1, hgt_k.le]
        rw [← hval]
        exact hasSum_single (k + 1) hzero

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t ht => hpos t (le_of_lt (by simpa [interior_Ici] using ht)))
  simpa [h0] using hm self_mem_Ici hx hx

private lemma one_sub_cos_le_sq_div_two (t : ℝ) : 1 - cos t ≤ t ^ 2 / 2 := by
  have hnn : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 2 / 2 - (1 - cos u) := by
    have h1 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - sin u :=
      nonneg_of_deriv_nonneg (by simp)
        (fun u => ((hasDerivAt_id u).sub (hasDerivAt_sin u)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl))
        (fun u _ => sub_nonneg.mpr (cos_le_one u))
    exact nonneg_of_deriv_nonneg (by simp)
      (fun u => by
        have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u :=
          ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by norm_num)
        have hd2 : HasDerivAt (fun x : ℝ => 1 - cos x) (sin u) u :=
          (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_cos u)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
        exact (hd1.sub hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
      h1
  rcases le_total 0 t with ht | ht
  · linarith [hnn t ht]
  · have h := hnn (-t) (neg_nonneg.mpr ht)
    rw [neg_sq, cos_neg] at h
    linarith

private noncomputable def P10 (t : ℝ) : ℝ :=
  1 / 2 - t ^ 2 / 24 + t ^ 4 / 720 - t ^ 6 / 40320 + t ^ 8 / 3628800

private lemma one_sub_cos_le_P10 {t : ℝ} (ht : 0 ≤ t) :
    1 - cos t ≤ t ^ 2 * P10 t := by
  have h1 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - sin u :=
    nonneg_of_deriv_nonneg (by simp)
      (fun u => (((hasDerivAt_id u).sub (hasDerivAt_sin u)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)))
      (fun u _ => sub_nonneg.mpr (cos_le_one u))
  have h2 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 2 / 2 - 1 + cos u :=
    nonneg_of_deriv_nonneg (by simp)
      (fun u =>
        (((((hasDerivAt_pow 2 u).div_const 2).sub (hasDerivAt_const u (1 : ℝ))).add
          (hasDerivAt_cos u)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by norm_num; ring))
      h1
  have h3 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 3 / 6 - u + sin u :=
    nonneg_of_deriv_nonneg (by simp)
      (fun u =>
        (((((hasDerivAt_pow 3 u).div_const 6).sub (hasDerivAt_id u)).add
          (hasDerivAt_sin u)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by norm_num; ring))
      h2
  have h4 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 4 / 24 - u ^ 2 / 2 + 1 - cos u :=
    nonneg_of_deriv_nonneg (by simp)
      (fun u =>
        ((((((hasDerivAt_pow 4 u).div_const 24).sub
          ((hasDerivAt_pow 2 u).div_const 2)).add (hasDerivAt_const u (1 : ℝ))).sub
          (hasDerivAt_cos u)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by norm_num; ring))
      h3
  have h5 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 5 / 120 - u ^ 3 / 6 + u - sin u :=
    nonneg_of_deriv_nonneg (by simp)
      (fun u =>
        ((((((hasDerivAt_pow 5 u).div_const 120).sub
          ((hasDerivAt_pow 3 u).div_const 6)).add (hasDerivAt_id u)).sub
          (hasDerivAt_sin u)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by norm_num; ring))
      h4
  have h6 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 6 / 720 - u ^ 4 / 24 + u ^ 2 / 2 - 1 + cos u :=
    nonneg_of_deriv_nonneg (by simp)
      (fun u =>
        (((((((hasDerivAt_pow 6 u).div_const 720).sub
          ((hasDerivAt_pow 4 u).div_const 24)).add
          ((hasDerivAt_pow 2 u).div_const 2)).sub (hasDerivAt_const u (1 : ℝ))).add
          (hasDerivAt_cos u)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by norm_num; ring))
      h5
  have h7 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 7 / 5040 - u ^ 5 / 120 + u ^ 3 / 6 - u + sin u :=
    nonneg_of_deriv_nonneg (by simp)
      (fun u =>
        (((((((hasDerivAt_pow 7 u).div_const 5040).sub
          ((hasDerivAt_pow 5 u).div_const 120)).add
          ((hasDerivAt_pow 3 u).div_const 6)).sub (hasDerivAt_id u)).add
          (hasDerivAt_sin u)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by norm_num; ring))
      h6
  have h8 : ∀ u : ℝ, 0 ≤ u →
      0 ≤ u ^ 8 / 40320 - u ^ 6 / 720 + u ^ 4 / 24 - u ^ 2 / 2 + 1 - cos u :=
    nonneg_of_deriv_nonneg (by simp)
      (fun u =>
        ((((((((hasDerivAt_pow 8 u).div_const 40320).sub
          ((hasDerivAt_pow 6 u).div_const 720)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub
          ((hasDerivAt_pow 2 u).div_const 2)).add (hasDerivAt_const u (1 : ℝ))).sub
          (hasDerivAt_cos u)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by norm_num; ring))
      h7
  have h9 : ∀ u : ℝ, 0 ≤ u →
      0 ≤ u ^ 9 / 362880 - u ^ 7 / 5040 + u ^ 5 / 120 - u ^ 3 / 6 + u - sin u :=
    nonneg_of_deriv_nonneg (by simp)
      (fun u =>
        ((((((((hasDerivAt_pow 9 u).div_const 362880).sub
          ((hasDerivAt_pow 7 u).div_const 5040)).add
          ((hasDerivAt_pow 5 u).div_const 120)).sub
          ((hasDerivAt_pow 3 u).div_const 6)).add (hasDerivAt_id u)).sub
          (hasDerivAt_sin u)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by norm_num; ring))
      h8
  have h10 : ∀ u : ℝ, 0 ≤ u →
      0 ≤ u ^ 10 / 3628800 - u ^ 8 / 40320 + u ^ 6 / 720 - u ^ 4 / 24 + u ^ 2 / 2 - 1 + cos u :=
    nonneg_of_deriv_nonneg (by simp)
      (fun u =>
        (((((((((hasDerivAt_pow 10 u).div_const 3628800).sub
          ((hasDerivAt_pow 8 u).div_const 40320)).add
          ((hasDerivAt_pow 6 u).div_const 720)).sub
          ((hasDerivAt_pow 4 u).div_const 24)).add
          ((hasDerivAt_pow 2 u).div_const 2)).sub (hasDerivAt_const u (1 : ℝ))).add
          (hasDerivAt_cos u)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by norm_num; ring))
      h9
  have h := h10 t ht
  unfold P10
  linarith

private noncomputable def F_V (x : ℝ) : ℝ :=
  x * (1 - cos (1 / x)) ^ 2 - 1 / (2 * x) + sin (2 / x) / 4

private lemma hasDerivAt_F_V {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt F_V (g' x ^ 2) x := by
  have hinv : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x ^ 2)) x := by
    simpa [one_div] using hasDerivAt_inv hx
  have hinv2 : HasDerivAt (fun t : ℝ => 2 / t) (-(2 / x ^ 2)) x := by
    have h1 : HasDerivAt (fun t : ℝ => 2 / t) (2 * -(x ^ 2)⁻¹) x :=
      ((hasDerivAt_inv hx).const_mul (2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by dsimp only; rw [div_eq_mul_inv])
    exact h1.congr_deriv (by rw [div_eq_mul_inv]; ring)
  have hsub : HasDerivAt (fun t : ℝ => 1 - cos (1 / t)) (-sin (1 / x) / x ^ 2) x := by
    have hcos := (hasDerivAt_cos (1 / x)).comp x hinv
    have h1 : HasDerivAt (fun t : ℝ => 1 - cos (1 / t)) (0 - -sin (1 / x) * -(1 / x ^ 2)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub hcos).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    exact h1.congr_deriv (by ring)
  have hsq : HasDerivAt (fun t : ℝ => (1 - cos (1 / t)) ^ 2)
      (2 * (1 - cos (1 / x)) * (-sin (1 / x) / x ^ 2)) x :=
    (hsub.pow 2).congr_deriv (by norm_num)
  have ht1 : HasDerivAt (fun t : ℝ => t * (1 - cos (1 / t)) ^ 2)
      (1 * (1 - cos (1 / x)) ^ 2 + x * (2 * (1 - cos (1 / x)) * (-sin (1 / x) / x ^ 2))) x :=
    (hasDerivAt_id x).mul hsq
  have ht2 : HasDerivAt (fun t : ℝ => 1 / (2 * t)) (-(1 / (2 * x ^ 2))) x := by
    have h1 : HasDerivAt (fun t : ℝ => 1 / (2 * t)) (-(x ^ 2)⁻¹ / 2) x :=
      ((hasDerivAt_inv hx).div_const (2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by
          dsimp only; rw [one_div, mul_inv, div_eq_mul_inv, mul_comm])
    exact h1.congr_deriv (by rw [one_div, mul_inv, div_eq_mul_inv]; ring)
  have ht3 : HasDerivAt (fun t : ℝ => sin (2 / t) / 4)
      (cos (2 / x) * (-(2 / x ^ 2)) / 4) x :=
    ((hasDerivAt_sin (2 / x)).comp x hinv2).div_const 4
  have htot : HasDerivAt F_V
      (1 * (1 - cos (1 / x)) ^ 2 + x * (2 * (1 - cos (1 / x)) * (-sin (1 / x) / x ^ 2)) -
        -(1 / (2 * x ^ 2)) + cos (2 / x) * -(2 / x ^ 2) / 4) x :=
    ((ht1.sub ht2).add ht3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  refine htot.congr_deriv ?_
  have h2x : cos (2 / x) = 1 - 2 * sin (1 / x) ^ 2 := by
    rw [show (2 : ℝ) / x = 2 * (1 / x) by ring, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq (1 / x)]
  unfold g'
  rw [h2x]
  field_simp [hx]
  ring

private lemma F_V_cut (i : ℕ) : F_V (cut i) = -(L i / 2) := by
  have hinv : 1 / cut i = L i := by unfold cut; rw [one_div_one_div]
  have hinv2 : 2 / cut i = 2 * L i := by rw [div_eq_mul_inv, ← one_div, hinv]
  have hinv3 : 1 / (2 * cut i) = L i / 2 := by
    rw [show 1 / (2 * cut i) = (1 / cut i) / 2 by ring, hinv]
  unfold F_V
  rw [hinv, hinv2, hinv3, cos_L, sin_two_L]
  ring

private lemma tendsto_F_V_atTop : Tendsto F_V atTop (𝓝 0) := by
  have hinv0 : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have ht1 : Tendsto (fun x : ℝ => x * (1 - cos (1 / x)) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun x : ℝ => 1 / (4 * x ^ 3)) atTop (𝓝 0) by
      have hp : Tendsto (fun x : ℝ => (1 / x) ^ 3 / 4) atTop (𝓝 ((0 : ℝ) ^ 3 / 4)) :=
        (hinv0.pow 3).div_const 4
      simpa [one_div, inv_pow, div_eq_mul_inv] using hp)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.le (sq_nonneg _))]
    have hle : 1 - cos (1 / x) ≤ (1 / x) ^ 2 / 2 := one_sub_cos_le_sq_div_two (1 / x)
    have hnn : 0 ≤ 1 - cos (1 / x) := sub_nonneg.mpr (cos_le_one _)
    have hsq : (1 - cos (1 / x)) ^ 2 ≤ ((1 / x) ^ 2 / 2) ^ 2 :=
      pow_le_pow_left₀ hnn hle 2
    calc x * (1 - cos (1 / x)) ^ 2 ≤ x * ((1 / x) ^ 2 / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hx.le
      _ = 1 / (4 * x ^ 3) := by field_simp [hx.ne']; ring
  have ht2 : Tendsto (fun x : ℝ => 1 / (2 * x)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hinv0.div_const 2
  have ht3 : Tendsto (fun x : ℝ => sin (2 / x) / 4) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => 2 / x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv0.const_mul 2
    simpa using ((continuous_sin.continuousAt.tendsto.comp h2).div_const 4)
  have h0 : (0 : ℝ) - 0 + 0 = 0 := by norm_num
  rw [← h0]
  exact (ht1.sub ht2).add ht3

private noncomputable def G_trig (y : ℝ) : ℝ := 4 * cos y - cos (2 * y) / 4 - 15 / 4

private noncomputable def G_trig' (y : ℝ) : ℝ := -4 * sin y + sin (2 * y) / 2

private lemma G_trig_nonpos (y : ℝ) : G_trig y ≤ 0 := by
  have h : G_trig y = -(1 / 2) * (cos y - 1) * (cos y - 7) := by
    unfold G_trig
    rw [Real.cos_two_mul]
    ring
  rw [h]
  have h1 : cos y - 1 ≤ 0 := sub_nonpos.mpr (cos_le_one y)
  have h2 : cos y - 7 ≤ 0 := by linarith [cos_le_one y]
  have hprod : 0 ≤ (cos y - 1) * (cos y - 7) := mul_nonneg_of_nonpos_of_nonpos h1 h2
  linarith

private noncomputable def F_U (x : ℝ) : ℝ :=
  x ^ 3 - x ^ 4 * G_trig' (1 / x) - 4 * x ^ 5 * G_trig (1 / x)

private lemma hasDerivAt_F_U {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt F_U (2 * g x ^ 2 - 20 * x ^ 4 * G_trig (1 / x)) x := by
  have hinv : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x ^ 2)) x := by
    simpa [one_div] using hasDerivAt_inv hx
  have hG' : HasDerivAt G_trig (G_trig' (1 / x)) (1 / x) := by
    have h1 := (hasDerivAt_cos (1 / x)).const_mul (4 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => cos (2 * y) / 4) (-sin (2 * (1 / x)) * 2 / 4) (1 / x) :=
      (((hasDerivAt_cos (2 * (1 / x))).comp (1 / x)
        ((hasDerivAt_id (1 / x)).const_mul 2)).div_const 4).congr_deriv (by ring)
    have h3 : HasDerivAt G_trig (4 * -sin (1 / x) - -sin (2 * (1 / x)) * 2 / 4 - 0) (1 / x) :=
      ((h1.sub h2).sub (hasDerivAt_const (1 / x) (15 / 4 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    exact h3.congr_deriv (by unfold G_trig'; ring)
  have hG'' : HasDerivAt G_trig' (-4 * cos (1 / x) + cos (2 * (1 / x))) (1 / x) := by
    have h1 := (hasDerivAt_sin (1 / x)).const_mul (-4 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => sin (2 * y) / 2) (cos (2 * (1 / x)) * 2 / 2) (1 / x) :=
      (((hasDerivAt_sin (2 * (1 / x))).comp (1 / x)
        ((hasDerivAt_id (1 / x)).const_mul 2)).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt G_trig' (-4 * cos (1 / x) + cos (2 * (1 / x)) * 2 / 2) (1 / x) :=
      (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    exact h3.congr_deriv (by ring)
  have hcomp1 := hG''.comp x hinv
  have hcomp2 := hG'.comp x hinv
  have ht1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x :=
    (hasDerivAt_pow 3 x).congr_deriv (by norm_num)
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 4 * G_trig' (1 / t))
      (4 * x ^ 3 * G_trig' (1 / x) + x ^ 4 * ((-4 * cos (1 / x) + cos (2 * (1 / x))) * -(1 / x ^ 2))) x :=
    ((hasDerivAt_pow 4 x).mul hcomp1).congr_deriv (by norm_num)
  have ht3 : HasDerivAt (fun t : ℝ => 4 * t ^ 5 * G_trig (1 / t))
      (20 * x ^ 4 * G_trig (1 / x) + 4 * x ^ 5 * (G_trig' (1 / x) * -(1 / x ^ 2))) x := by
    have h45 : HasDerivAt (fun t : ℝ => 4 * t ^ 5) (20 * x ^ 4) x :=
      ((hasDerivAt_pow 5 x).const_mul (4 : ℝ)).congr_deriv (by norm_num; ring)
    exact h45.mul hcomp2
  have htot : HasDerivAt F_U
      (3 * x ^ 2 -
        (4 * x ^ 3 * G_trig' (1 / x) + x ^ 4 * ((-4 * cos (1 / x) + cos (2 * (1 / x))) * -(1 / x ^ 2))) -
        (20 * x ^ 4 * G_trig (1 / x) + 4 * x ^ 5 * (G_trig' (1 / x) * -(1 / x ^ 2)))) x :=
    ((ht1.sub ht2).sub ht3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  refine htot.congr_deriv ?_
  unfold g
  rw [Real.cos_two_mul]
  field_simp [hx]
  ring

private lemma F_U_cut (i : ℕ) : F_U (cut i) = cut i ^ 3 := by
  have hinv : 1 / cut i = L i := by unfold cut; rw [one_div_one_div]
  have hG : G_trig (L i) = 0 := by
    unfold G_trig; rw [cos_L, cos_two_L]; ring
  have hG' : G_trig' (L i) = 0 := by
    unfold G_trig'; rw [sin_L, sin_two_L]; ring
  unfold F_U
  rw [hinv, hG, hG']
  ring

private noncomputable def F_1 (x : ℝ) : ℝ :=
  -(1 / 2 * x⁻¹ - 1 / 36 * x⁻¹ ^ 3 + 1 / 800 * x⁻¹ ^ 5 - 17 / 423360 * x⁻¹ ^ 7 +
    31 / 32659200 * x⁻¹ ^ 9 - 1 / 59875200 * x⁻¹ ^ 11 +
    101 / 475517952000 * x⁻¹ ^ 13 - 1 / 548674560000 * x⁻¹ ^ 15 +
    1 / 111929610240000 * x⁻¹ ^ 17)

private lemma hasDerivAt_inv_pow {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    HasDerivAt (fun t : ℝ => t⁻¹ ^ n) (-(n : ℝ) * x⁻¹ ^ (n + 1)) x := by
  cases n with
  | zero =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ k =>
    have h := (hasDerivAt_pow (k + 1) x⁻¹).comp x (hasDerivAt_inv hx)
    refine h.congr_deriv ?_
    simp only [Nat.add_sub_cancel, ← inv_pow]
    ring

private lemma hasDerivAt_F_1 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt F_1 (2 * (1 / x ^ 2) * P10 (1 / x) ^ 2) x := by
  have h1 := (hasDerivAt_inv_pow hx 1).const_mul (1 / 2 : ℝ)
  have h3 := (hasDerivAt_inv_pow hx 3).const_mul (1 / 36 : ℝ)
  have h5 := (hasDerivAt_inv_pow hx 5).const_mul (1 / 800 : ℝ)
  have h7 := (hasDerivAt_inv_pow hx 7).const_mul (17 / 423360 : ℝ)
  have h9 := (hasDerivAt_inv_pow hx 9).const_mul (31 / 32659200 : ℝ)
  have h11 := (hasDerivAt_inv_pow hx 11).const_mul (1 / 59875200 : ℝ)
  have h13 := (hasDerivAt_inv_pow hx 13).const_mul (101 / 475517952000 : ℝ)
  have h15 := (hasDerivAt_inv_pow hx 15).const_mul (1 / 548674560000 : ℝ)
  have h17 := (hasDerivAt_inv_pow hx 17).const_mul (1 / 111929610240000 : ℝ)
  have htot := ((((((((h1.sub h3).add h5).sub h7).add h9).sub h11).add h13).sub h15).add h17).neg
  have htot' : HasDerivAt F_1
      (-(1 / 2 * (-(1 : ℕ) * x⁻¹ ^ (1 + 1)) - 1 / 36 * (-(3 : ℕ) * x⁻¹ ^ (3 + 1)) +
        1 / 800 * (-(5 : ℕ) * x⁻¹ ^ (5 + 1)) - 17 / 423360 * (-(7 : ℕ) * x⁻¹ ^ (7 + 1)) +
        31 / 32659200 * (-(9 : ℕ) * x⁻¹ ^ (9 + 1)) - 1 / 59875200 * (-(11 : ℕ) * x⁻¹ ^ (11 + 1)) +
        101 / 475517952000 * (-(13 : ℕ) * x⁻¹ ^ (13 + 1)) -
        1 / 548674560000 * (-(15 : ℕ) * x⁻¹ ^ (15 + 1)) +
        1 / 111929610240000 * (-(17 : ℕ) * x⁻¹ ^ (17 + 1)))) x :=
    htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [F_1])
  convert htot' using 1
  unfold P10
  rw [one_div]
  simp only [Nat.cast_ofNat]
  ring

private lemma tendsto_F_1_atTop : Tendsto F_1 atTop (𝓝 0) := by
  have hinv0 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hp : ∀ n : ℕ, 0 < n → Tendsto (fun x : ℝ => x⁻¹ ^ n) atTop (𝓝 0) := fun n hn => by
    simpa [zero_pow (Nat.ne_of_gt hn)] using hinv0.pow n
  unfold F_1
  have h1 := (hp 1 (by omega)).const_mul (1 / 2 : ℝ)
  have h3 := (hp 3 (by omega)).const_mul (1 / 36 : ℝ)
  have h5 := (hp 5 (by omega)).const_mul (1 / 800 : ℝ)
  have h7 := (hp 7 (by omega)).const_mul (17 / 423360 : ℝ)
  have h9 := (hp 9 (by omega)).const_mul (31 / 32659200 : ℝ)
  have h11 := (hp 11 (by omega)).const_mul (1 / 59875200 : ℝ)
  have h13 := (hp 13 (by omega)).const_mul (101 / 475517952000 : ℝ)
  have h15 := (hp 15 (by omega)).const_mul (1 / 548674560000 : ℝ)
  have h17 := (hp 17 (by omega)).const_mul (1 / 111929610240000 : ℝ)
  simpa using ((((((((h1.sub h3).add h5).sub h7).add h9).sub h11).add h13).sub h15).add h17).neg

private noncomputable def F_2 (x : ℝ) : ℝ := (2 * π - 1 / x) ^ 5 / 6250

private lemma hasDerivAt_F_2 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt F_2 ((2 * π - 1 / x) ^ 4 / (1250 * x ^ 2)) x := by
  have hinv : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x ^ 2)) x := by
    simpa [one_div] using hasDerivAt_inv hx
  have hsub0 : HasDerivAt (fun t : ℝ => 2 * π - 1 / t) (0 - -(1 / x ^ 2)) x :=
    ((hasDerivAt_const x (2 * π)).sub hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hsub : HasDerivAt (fun t : ℝ => 2 * π - 1 / t) (1 / x ^ 2) x := by
    convert hsub0 using 1
    ring
  have hpow0 : HasDerivAt F_2 (((5 : ℕ) : ℝ) * (2 * π - 1 / x) ^ (5 - 1) * (1 / x ^ 2) / 6250) x :=
    (((hasDerivAt_pow 5 (2 * π - 1 / x)).comp x hsub).div_const (6250 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  convert hpow0 using 1
  simp only [Nat.cast_ofNat]
  ring

private lemma integrable_and_integral_of_even {h : ℝ → ℝ} (heven : ∀ x, h (-x) = h x)
    (hIoi : IntegrableOn h (Ioi (0 : ℝ))) :
    Integrable h ∧ (∫ x : ℝ, h x) = 2 * ∫ x in Ioi (0 : ℝ), h x := by
  have hneg : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg volume
  have hpre : (fun x : ℝ => -x) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
  have hmp : MeasurePreserving (fun x : ℝ => -x) (volume.restrict (Ioi (0 : ℝ)))
      (volume.restrict (Iio (0 : ℝ))) := by
    have := hneg.restrict_preimage (s := Iio (0 : ℝ)) measurableSet_Iio
    rwa [hpre] at this
  have hIio : IntegrableOn h (Iio (0 : ℝ)) := by
    have hcomp : Integrable (h ∘ fun x : ℝ => -x) (volume.restrict (Ioi (0 : ℝ))) :=
      hIoi.congr (Filter.Eventually.of_forall fun x => (heven x).symm)
    exact (hmp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mp hcomp
  have hunion : ((Ioi (0 : ℝ) ∪ Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] univ) := by
    have hcompl : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = ({0} : Set ℝ) := by
      ext x
      simp only [mem_compl_iff, mem_union, mem_Ioi, mem_Iio, mem_singleton_iff, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun hx => ⟨hx.le, hx.ge⟩⟩
    rw [ae_eq_univ, hcompl]
    exact measure_singleton 0
  have hint_union : IntegrableOn h (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) := hIoi.union hIio
  have hint : Integrable h := by
    rw [← integrableOn_univ]
    exact hint_union.congr_set_ae hunion.symm
  have hdisj : Disjoint (Ioi (0 : ℝ)) (Iio (0 : ℝ)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [mem_Ioi.mp hx1, mem_Iio.mp hx2]
  have heq_Iio : (∫ x in Iio (0 : ℝ), h x) = ∫ x in Ioi (0 : ℝ), h x := by
    rw [← hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => heven x
  have hint_eq : (∫ x : ℝ, h x) = 2 * ∫ x in Ioi (0 : ℝ), h x := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion,
      setIntegral_union hdisj measurableSet_Iio hIoi hIio, heq_Iio, two_mul]
  exact ⟨hint, hint_eq⟩

private lemma integral_pos_of_continuous_nonneg {h : ℝ → ℝ} (hcont : Continuous h)
    (hnn : ∀ x, 0 ≤ h x) (hint : Integrable h) {x₀ : ℝ} (hpos : 0 < h x₀) :
    0 < ∫ x : ℝ, h x := by
  have hopen : IsOpen {x : ℝ | h x₀ / 2 < h x} := isOpen_lt continuous_const hcont
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen x₀ (show h x₀ / 2 < h x₀ by linarith)
  set s := Icc (x₀ - δ / 2) (x₀ + δ / 2)
  have hs_sub : s ⊆ {x : ℝ | h x₀ / 2 < h x} := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hle : (∫ x in s, (h x₀ / 2 : ℝ)) ≤ ∫ x in s, h x := by
    refine setIntegral_mono_on (integrableOn_const (by simp [s, Real.volume_Icc]))
      hint.integrableOn measurableSet_Icc fun x hx => (hs_sub hx).le
  have hle2 : (∫ x in s, h x) ≤ ∫ x : ℝ, h x :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall hnn)
  have hconst : (∫ x in s, (h x₀ / 2 : ℝ)) = δ * (h x₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul]
    have hvol : volume.real s = δ := by
      simp [s, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hδpos.le]
    rw [hvol]
  have hprod : 0 < δ * (h x₀ / 2) := by positivity
  linarith

private lemma cut0_lt_one_fifth : cut 0 < (1 / 5 : ℝ) := by
  unfold cut L
  have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
  rw [pow_zero, mul_one, one_div_lt (by positivity) (by positivity)]
  linarith

private lemma piece0_U :
    Integrable (fun x : ℝ => Φ 0 x ^ 2) ∧
      0 < (∫ x : ℝ, Φ 0 x ^ 2) ∧
      (∫ x : ℝ, Φ 0 x ^ 2) ≤ π / 3 := by
  have ha0 : 0 < cut 0 := cut_pos 0
  have hcut5 : cut 0 < (1 / 5 : ℝ) := cut0_lt_one_fifth
  have hmaj_Ioi : IntegrableOn (fun x : ℝ => 2 * (1 / x ^ 2) * P10 (1 / x) ^ 2) (Ioi (1 / 5 : ℝ)) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := F_1)
      (fun x hx => hasDerivAt_F_1 (by linarith [mem_Ici.mp hx]))
      (fun x hx => by positivity)
      tendsto_F_1_atTop
  have hmaj_int : (∫ x in Ioi (1 / 5 : ℝ), 2 * (1 / x ^ 2) * P10 (1 / x) ^ 2) = -F_1 (1 / 5) := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (1 / 5 : ℝ)) (g := F_1)
      (fun x hx => hasDerivAt_F_1 (by linarith [mem_Ici.mp hx]))
      (fun x hx => by positivity)
      tendsto_F_1_atTop
    simpa using h
  have hbound_tail : ∀ x ∈ Ioi (1 / 5 : ℝ), 2 * g x ^ 2 ≤ 2 * (1 / x ^ 2) * P10 (1 / x) ^ 2 := by
    intro x hx
    have hxpos : 0 < x := by linarith [mem_Ioi.mp hx]
    have hinv_pos : 0 ≤ 1 / x := by positivity
    have hle := one_sub_cos_le_P10 hinv_pos
    have hnn : 0 ≤ 1 - cos (1 / x) := sub_nonneg.mpr (cos_le_one _)
    have hsq : (1 - cos (1 / x)) ^ 2 ≤ ((1 / x) ^ 2 * P10 (1 / x)) ^ 2 :=
      pow_le_pow_left₀ hnn hle 2
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * x ^ 2)
    have hL : 2 * g x ^ 2 = 2 * x ^ 2 * (1 - cos (1 / x)) ^ 2 := by unfold g; ring
    have hR : 2 * x ^ 2 * ((1 / x) ^ 2 * P10 (1 / x)) ^ 2 =
        2 * (1 / x ^ 2) * P10 (1 / x) ^ 2 := by
      field_simp [hxpos.ne']
    linarith
  have hcont_Φ0sq : Continuous (fun x : ℝ => Φ 0 x ^ 2) := (continuous_Φ 0).pow 2
  have htail_int : IntegrableOn (fun x : ℝ => 2 * g x ^ 2) (Ioi (1 / 5 : ℝ)) := by
    have hae : AEStronglyMeasurable (fun x : ℝ => 2 * g x ^ 2) (volume.restrict (Ioi (1 / 5 : ℝ))) := by
      have hcont_g : ContinuousOn (fun x : ℝ => 2 * g x ^ 2) (Ioi (1 / 5 : ℝ)) := by
        intro x hx
        have hxne : x ≠ 0 := by linarith [mem_Ioi.mp hx]
        exact (((hasDerivAt_g hxne).continuousAt.pow 2).const_mul 2).continuousWithinAt
      exact hcont_g.aestronglyMeasurable measurableSet_Ioi
    refine hmaj_Ioi.mono' hae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hbound_tail x hx
  have htail_Φ0 : IntegrableOn (fun x : ℝ => Φ 0 x ^ 2) (Ioi (1 / 5 : ℝ)) := by
    have h1 : IntegrableOn (fun x : ℝ => g x ^ 2) (Ioi (1 / 5 : ℝ)) := by
      have hdiv : Integrable (fun x : ℝ => 2 * g x ^ 2 / 2) (volume.restrict (Ioi (1 / 5 : ℝ))) :=
        htail_int.div_const 2
      exact hdiv.congr (Filter.Eventually.of_forall fun x => by ring)
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hxgt : cut 0 < x := hcut5.trans (mem_Ioi.mp hx)
    have hxpos : 0 < x := ha0.trans hxgt
    simp [Φ, K, g, abs_of_pos hxpos, hxgt.le]
  have hmid_Φ0 : IntegrableOn (fun x : ℝ => Φ 0 x ^ 2) (Ioc (0 : ℝ) (1 / 5)) :=
    (hcont_Φ0sq.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hIoi_Φ0 : IntegrableOn (fun x : ℝ => Φ 0 x ^ 2) (Ioi (0 : ℝ)) := by
    have hunion : Ioc (0 : ℝ) (1 / 5) ∪ Ioi (1 / 5 : ℝ) = Ioi (0 : ℝ) :=
      Ioc_union_Ioi_eq_Ioi (by norm_num)
    rw [← hunion]
    exact hmid_Φ0.union htail_Φ0
  obtain ⟨hint_all, heq_all⟩ := integrable_and_integral_of_even
    (fun x => by rw [Φ_even]) hIoi_Φ0
  have hpos_all : 0 < ∫ x : ℝ, Φ 0 x ^ 2 := by
    have h1pi : cut 0 < 1 / π := by
      unfold cut L; rw [pow_zero, mul_one, one_div_lt (by positivity) (by positivity)]
      linarith [Real.pi_pos]
    have hval : 0 < Φ 0 (1 / π) ^ 2 := by
      have hpos1 : 0 < 1 / π := by positivity
      have hinv : 1 / (1 / π) = π := one_div_one_div π
      have hΦ : Φ 0 (1 / π) = 2 / π := by
        change (if cut 0 ≤ |1 / π| then |1 / π| * (1 - cos (1 / (1 / π))) else 0) = 2 / π
        rw [abs_of_pos hpos1, if_pos h1pi.le, hinv, cos_pi]
        ring
      rw [hΦ]
      positivity
    exact integral_pos_of_continuous_nonneg hcont_Φ0sq (fun x => sq_nonneg _) hint_all hval
  have hle_pi3 : (∫ x : ℝ, Φ 0 x ^ 2) ≤ π / 3 := by
    rw [heq_all]
    have hunion1 : Ioc (0 : ℝ) (cut 0) ∪ Ioi (cut 0) = Ioi (0 : ℝ) :=
      Ioc_union_Ioi_eq_Ioi ha0.le
    have hdisj1 : Disjoint (Ioc (0 : ℝ) (cut 0)) (Ioi (cut 0)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx1.2 hx2
    have hIoc0_int : IntegrableOn (fun x : ℝ => Φ 0 x ^ 2) (Ioc (0 : ℝ) (cut 0)) :=
      hIoi_Φ0.mono_set (Ioc_subset_Ioi_self)
    have hIoi0_int : IntegrableOn (fun x : ℝ => Φ 0 x ^ 2) (Ioi (cut 0)) :=
      hIoi_Φ0.mono_set (Ioi_subset_Ioi ha0.le)
    have hzero1 : (∫ x in Ioc (0 : ℝ) (cut 0), Φ 0 x ^ 2) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hxpos : 0 < x := hx.1
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · simp [Φ, abs_of_pos ha0, K_cut 0]
      · simp [Φ, abs_of_pos hxpos, not_le.mpr hlt]
    rw [← hunion1, setIntegral_union hdisj1 measurableSet_Ioi hIoc0_int hIoi0_int, hzero1, zero_add]
    have hunion2 : Ioc (cut 0) (1 / 5) ∪ Ioi (1 / 5 : ℝ) = Ioi (cut 0) :=
      Ioc_union_Ioi_eq_Ioi hcut5.le
    have hdisj2 : Disjoint (Ioc (cut 0) (1 / 5)) (Ioi (1 / 5 : ℝ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx1.2 hx2
    have hIoc2_int : IntegrableOn (fun x : ℝ => Φ 0 x ^ 2) (Ioc (cut 0) (1 / 5)) :=
      hIoi0_int.mono_set Ioc_subset_Ioi_self
    rw [← hunion2, setIntegral_union hdisj2 measurableSet_Ioi hIoc2_int htail_Φ0, mul_add]
    have hpart1 : 2 * (∫ x in Ioc (cut 0) (1 / 5), Φ 0 x ^ 2) ≤ (2 * π - 5) ^ 5 / 6250 := by
      have heq_g : 2 * (∫ x in Ioc (cut 0) (1 / 5), Φ 0 x ^ 2) =
          ∫ x in (cut 0)..(1 / 5 : ℝ), 2 * g x ^ 2 := by
        rw [intervalIntegral.integral_of_le hcut5.le, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        have hxpos : 0 < x := ha0.trans hx.1
        simp [Φ, K, g, abs_of_pos hxpos, hx.1.le]
      rw [heq_g]
      have hint_g : IntervalIntegrable (fun x : ℝ => 2 * g x ^ 2) volume (cut 0) (1 / 5) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcut5.le]
        have h2 : IntegrableOn (fun x : ℝ => 2 * Φ 0 x ^ 2) (Ioc (cut 0) (1 / 5)) :=
          hIoc2_int.const_mul 2
        refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioc
        have hxpos : 0 < x := ha0.trans hx.1
        simp [Φ, K, g, abs_of_pos hxpos, hx.1.le]
      have hcont_F2' : ContinuousOn (fun x : ℝ => (2 * π - 1 / x) ^ 4 / (1250 * x ^ 2))
          (Icc (cut 0) (1 / 5)) := by
        intro x hx
        have hxne : x ≠ 0 := (ha0.trans_le hx.1).ne'
        have h1 : ContinuousAt (fun t : ℝ => (2 * π - 1 / t) ^ 4) x :=
          (continuousAt_const.sub (continuousAt_const.div continuousAt_id hxne)).pow 4
        have h2 : ContinuousAt (fun t : ℝ => 1250 * t ^ 2) x :=
          continuousAt_const.mul (continuousAt_id.pow 2)
        exact (h1.div h2 (by positivity)).continuousWithinAt
      have hint_F2' : IntervalIntegrable (fun x : ℝ => (2 * π - 1 / x) ^ 4 / (1250 * x ^ 2))
          volume (cut 0) (1 / 5) :=
        hcont_F2'.intervalIntegrable_of_Icc hcut5.le
      have hmono : (∫ x in (cut 0)..(1 / 5 : ℝ), 2 * g x ^ 2) ≤
          ∫ x in (cut 0)..(1 / 5 : ℝ), (2 * π - 1 / x) ^ 4 / (1250 * x ^ 2) := by
        refine intervalIntegral.integral_mono_on hcut5.le hint_g hint_F2' fun x hx => ?_
        have hxpos : 0 < x := ha0.trans_le hx.1
        have hle_cos : 1 - cos (1 / x) ≤ (2 * π - 1 / x) ^ 2 / 2 := by
          have hcos : cos (1 / x) = cos (2 * π - 1 / x) := by
            rw [Real.cos_two_pi_sub]
          rw [hcos]
          exact one_sub_cos_le_sq_div_two (2 * π - 1 / x)
        have hnn : 0 ≤ 1 - cos (1 / x) := sub_nonneg.mpr (cos_le_one _)
        have hsq : (1 - cos (1 / x)) ^ 2 ≤ ((2 * π - 1 / x) ^ 2 / 2) ^ 2 :=
          pow_le_pow_left₀ hnn hle_cos 2
        have hx4 : x ^ 4 ≤ (1 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hxpos.le hx.2 4
        have h2x2 : 2 * g x ^ 2 ≤ 2 * x ^ 2 * ((2 * π - 1 / x) ^ 2 / 2) ^ 2 := by
          have hL : 2 * g x ^ 2 = 2 * x ^ 2 * (1 - cos (1 / x)) ^ 2 := by unfold g; ring
          rw [hL]
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
        have hstep : 2 * x ^ 2 * ((2 * π - 1 / x) ^ 2 / 2) ^ 2 =
            x ^ 4 * ((2 * π - 1 / x) ^ 4 / (2 * x ^ 2)) := by
          field_simp [hxpos.ne']
        have hstep2 : x ^ 4 * ((2 * π - 1 / x) ^ 4 / (2 * x ^ 2)) ≤
            (1 / 5 : ℝ) ^ 4 * ((2 * π - 1 / x) ^ 4 / (2 * x ^ 2)) :=
          mul_le_mul_of_nonneg_right hx4 (by positivity)
        have hstep3 : (1 / 5 : ℝ) ^ 4 * ((2 * π - 1 / x) ^ 4 / (2 * x ^ 2)) =
            (2 * π - 1 / x) ^ 4 / (1250 * x ^ 2) := by ring
        linarith
      have hftc : (∫ x in (cut 0)..(1 / 5 : ℝ), (2 * π - 1 / x) ^ 4 / (1250 * x ^ 2)) =
          F_2 (1 / 5) - F_2 (cut 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx => hasDerivAt_F_2 (by
            have h1 := hx.1; rw [min_eq_left hcut5.le] at h1; linarith))
          hint_F2'
      have hF2_a0 : F_2 (cut 0) = 0 := by
        unfold F_2 cut L; simp
      have hF2_5 : F_2 (1 / 5) = (2 * π - 5) ^ 5 / 6250 := by
        unfold F_2; norm_num
      linarith
    have hpart2 : 2 * (∫ x in Ioi (1 / 5 : ℝ), Φ 0 x ^ 2) ≤ -F_1 (1 / 5) := by
      have heq_g : 2 * (∫ x in Ioi (1 / 5 : ℝ), Φ 0 x ^ 2) =
          ∫ x in Ioi (1 / 5 : ℝ), 2 * g x ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hxgt : cut 0 < x := hcut5.trans (mem_Ioi.mp hx)
        have hxpos : 0 < x := ha0.trans hxgt
        simp [Φ, K, g, abs_of_pos hxpos, hxgt.le]
      rw [heq_g, ← hmaj_int]
      refine setIntegral_mono_on htail_int hmaj_Ioi measurableSet_Ioi hbound_tail
    have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
    have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
    have hpow5 : (2 * π - 5) ^ 5 / 6250 ≤ (2 * 3.1416 - 5) ^ 5 / 6250 := by
      have hnn : 0 ≤ 2 * π - 5 := by linarith
      have hle : 2 * π - 5 ≤ 2 * 3.1416 - 5 := by linarith
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn hle 5) (by norm_num)
    have hnum : (2 * 3.1416 - 5 : ℝ) ^ 5 / 6250 + (-F_1 (1 / 5)) ≤ 3.1415 / 3 := by
      unfold F_1
      norm_num
    linarith
  exact ⟨hint_all, hpos_all, hle_pi3⟩

private lemma piece0_V :
    Integrable (fun x : ℝ => deriv (Φ 0) x ^ 2) ∧
      (∫ x : ℝ, deriv (Φ 0) x ^ 2) = 2 * π := by
  rw [deriv_Φ]
  have ha0 : 0 < cut 0 := cut_pos 0
  have hIoi_g' : IntegrableOn (fun x : ℝ => g' x ^ 2) (Ioi (cut 0)) :=
    integrableOn_Ioi_deriv_of_nonneg' (g := F_V)
      (fun x hx => hasDerivAt_F_V (ha0.trans_le (mem_Ici.mp hx)).ne')
      (fun x _ => sq_nonneg _)
      tendsto_F_V_atTop
  have hint_g' : (∫ x in Ioi (cut 0), g' x ^ 2) = π := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' (g := F_V)
      (fun x hx => hasDerivAt_F_V (ha0.trans_le (mem_Ici.mp hx)).ne')
      (fun x _ => sq_nonneg _)
      tendsto_F_V_atTop
    rw [F_V_cut 0] at h
    unfold L at h
    simpa [pow_zero] using h
  have hIoi_tail : IntegrableOn (fun x : ℝ => Φ' 0 x ^ 2) (Ioi (cut 0)) := by
    refine hIoi_g'.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hxpos : 0 < x := ha0.trans (mem_Ioi.mp hx)
    simp [Φ', abs_of_pos hxpos, hxpos.le, (mem_Ioi.mp hx).le]
  have hIoc_head : IntegrableOn (fun x : ℝ => Φ' 0 x ^ 2) (Ioc (0 : ℝ) (cut 0)) :=
    (((continuous_Φ' 0).pow 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hIoi_all : IntegrableOn (fun x : ℝ => Φ' 0 x ^ 2) (Ioi (0 : ℝ)) := by
    have hunion : Ioc (0 : ℝ) (cut 0) ∪ Ioi (cut 0) = Ioi (0 : ℝ) :=
      Ioc_union_Ioi_eq_Ioi ha0.le
    rw [← hunion]
    exact hIoc_head.union hIoi_tail
  obtain ⟨hint_all, heq_all⟩ := integrable_and_integral_of_even
    (fun x => Φ'_odd_sq 0 x) hIoi_all
  refine ⟨hint_all, ?_⟩
  rw [heq_all]
  have hunion : Ioc (0 : ℝ) (cut 0) ∪ Ioi (cut 0) = Ioi (0 : ℝ) :=
    Ioc_union_Ioi_eq_Ioi ha0.le
  have hdisj : Disjoint (Ioc (0 : ℝ) (cut 0)) (Ioi (cut 0)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx1.2 hx2
  have hzero : (∫ x in Ioc (0 : ℝ) (cut 0), Φ' 0 x ^ 2) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · simp [Φ', abs_of_pos ha0, ha0.le, g'_cut 0]
    · simp [Φ', abs_of_pos hx.1, not_le.mpr hlt]
  have htail_eq : (∫ x in Ioi (cut 0), Φ' 0 x ^ 2) = π := by
    rw [← hint_g']
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hxpos : 0 < x := ha0.trans (mem_Ioi.mp hx)
    simp [Φ', abs_of_pos hxpos, hxpos.le, (mem_Ioi.mp hx).le]
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hIoc_head hIoi_tail,
    hzero, zero_add, htail_eq]

private lemma setIntegral_subset_of_compl_zero {f : ℝ → ℝ} {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : t ⊆ s) (hf : IntegrableOn f s)
    (hzero : ∀ x ∈ s, x ∉ t → f x = 0) :
    (∫ x in t, f x) = ∫ x in s, f x := by
  have hunion : t ∪ (s \ t) = s := union_sdiff_cancel hst
  have hdisj : Disjoint t (s \ t) := disjoint_sdiff_self_right
  have h1 : IntegrableOn f t := hf.mono_set hst
  have h2 : IntegrableOn f (s \ t) := hf.mono_set sdiff_subset
  have hz : (∫ x in s \ t, f x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => hzero x hx.1 hx.2
  rw [← hunion, setIntegral_union hdisj (hs.diff ht) h1 h2, hz, add_zero]

private lemma integrable_compact_even_piece (i : ℕ) {h : ℝ → ℝ} (hcont : Continuous h)
    (hzero : ∀ x, cut i < |x| → h x = 0) : Integrable h := by
  have hcs : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -cut i) (b := cut i)) ?_
    intro x hx
    rw [Function.mem_support] at hx
    have hle : |x| ≤ cut i := by
      by_contra hlt
      exact hx (hzero x (lt_of_not_ge hlt))
    exact abs_le.mp hle
  exact hcont.integrable_of_hasCompactSupport hcs

private lemma piece_succ_U (i : ℕ) :
    Integrable (fun x : ℝ => Φ (i + 1) x ^ 2) ∧
      0 < (∫ x : ℝ, Φ (i + 1) x ^ 2) ∧
      (∫ x : ℝ, Φ (i + 1) x ^ 2) ≤ 1 / L i ^ 3 := by
  have ha1 : 0 < cut (i + 1) := cut_pos (i + 1)
  have hlt : cut (i + 1) < cut i := cut_strictAnti (Nat.lt_succ_self i)
  have hcont : Continuous (fun x : ℝ => Φ (i + 1) x ^ 2) := (continuous_Φ (i + 1)).pow 2
  have hint : Integrable (fun x : ℝ => Φ (i + 1) x ^ 2) := by
    refine integrable_compact_even_piece i hcont fun x hx => ?_
    have hnot : ¬ (cut (i + 1) ≤ |x| ∧ |x| ≤ cut i) := fun hc => not_lt.mpr hc.2 hx
    simp [Φ, hnot]
  have hpos : 0 < ∫ x : ℝ, Φ (i + 1) x ^ 2 := by
    set x₀ : ℝ := 1 / (L i + π)
    have hL : 0 < L i := L_pos i
    have hx₀_pos : 0 < x₀ := by positivity
    have hlo : cut (i + 1) < x₀ := by
      unfold cut
      rw [L_succ]
      have hpi_lt : π < 5 * L i := by
        unfold L
        have h1 : (1 : ℝ) ≤ (6 : ℝ) ^ i := one_le_pow₀ (by norm_num)
        nlinarith [Real.pi_pos]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hhi : x₀ < cut i := by
      unfold cut
      exact one_div_lt_one_div_of_lt hL (by linarith [Real.pi_pos])
    have hval : 0 < Φ (i + 1) x₀ ^ 2 := by
      have hinv : 1 / x₀ = L i + π := one_div_one_div _
      have hcos : cos (L i + π) = -1 := by rw [Real.cos_add_pi, cos_L]
      have hΦ : Φ (i + 1) x₀ = 2 * x₀ := by
        simp [Φ, K, abs_of_pos hx₀_pos, hlo.le, hhi.le, hinv, hcos]
        ring
      rw [hΦ]
      positivity
    exact integral_pos_of_continuous_nonneg hcont (fun x => sq_nonneg _) hint hval
  have hle : (∫ x : ℝ, Φ (i + 1) x ^ 2) ≤ 1 / L i ^ 3 := by
    have heq := (integrable_and_integral_of_even (fun x => by rw [Φ_even]) hint.integrableOn).2
    rw [heq]
    have hIoi_eq : (∫ x in Ioi (0 : ℝ), Φ (i + 1) x ^ 2) =
        ∫ x in cut (i + 1)..cut i, g x ^ 2 := by
      have hsub : Ioc (cut (i + 1)) (cut i) ⊆ Ioi (0 : ℝ) := fun x hx => ha1.trans hx.1
      have hzero : ∀ x ∈ Ioi (0 : ℝ), x ∉ Ioc (cut (i + 1)) (cut i) → Φ (i + 1) x ^ 2 = 0 := by
        intro x hx hnot
        have hxpos : 0 < x := hx
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hnot
        rcases hnot with h1 | h2
        · rcases eq_or_lt_of_le h1 with rfl | h1lt
          · simp [Φ, abs_of_pos ha1, K_cut (i + 1)]
          · have : ¬ (cut (i + 1) ≤ |x| ∧ |x| ≤ cut i) := fun hc => by
              rw [abs_of_pos hxpos] at hc; linarith
            simp [Φ, this]
        · have : ¬ (cut (i + 1) ≤ |x| ∧ |x| ≤ cut i) := fun hc => by
            rw [abs_of_pos hxpos] at hc; linarith
          simp [Φ, this]
      rw [← setIntegral_subset_of_compl_zero measurableSet_Ioi measurableSet_Ioc hsub
          hint.integrableOn hzero,
        ← intervalIntegral.integral_of_le hlt.le]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [uIoc_of_le hlt.le] at hx
      have hxpos : 0 < x := ha1.trans hx.1
      simp [Φ, K, g, abs_of_pos hxpos, hx.1.le, hx.2]
    rw [hIoi_eq, ← intervalIntegral.integral_const_mul]
    have hcont_g : ContinuousOn (fun x : ℝ => 2 * g x ^ 2) (Icc (cut (i + 1)) (cut i)) := by
      intro x hx
      have hxne : x ≠ 0 := (ha1.trans_le hx.1).ne'
      exact (((hasDerivAt_g hxne).continuousAt.pow 2).const_mul 2).continuousWithinAt
    have hcont_FU' : ContinuousOn (fun x : ℝ => 2 * g x ^ 2 - 20 * x ^ 4 * G_trig (1 / x))
        (Icc (cut (i + 1)) (cut i)) := by
      intro x hx
      have hxne : x ≠ 0 := (ha1.trans_le hx.1).ne'
      have hG : ContinuousAt (fun t : ℝ => G_trig (1 / t)) x := by
        unfold G_trig
        have hinv : ContinuousAt (fun t : ℝ => 1 / t) x := continuousAt_const.div continuousAt_id hxne
        exact ((continuous_cos.continuousAt.comp hinv).const_mul 4 |>.sub
          ((continuous_cos.continuousAt.comp (hinv.const_mul 2)).div_const 4)).sub continuousAt_const
      exact (hcont_g x hx).sub
        (((continuousAt_const.mul (continuousAt_id.pow 4)).mul hG).continuousWithinAt)
    have hmono : (∫ x in cut (i + 1)..cut i, 2 * g x ^ 2) ≤
        ∫ x in cut (i + 1)..cut i, (2 * g x ^ 2 - 20 * x ^ 4 * G_trig (1 / x)) := by
      refine intervalIntegral.integral_mono_on hlt.le
        (hcont_g.intervalIntegrable_of_Icc hlt.le)
        (hcont_FU'.intervalIntegrable_of_Icc hlt.le) fun x hx => ?_
      have hG := G_trig_nonpos (1 / x)
      have hprod : 20 * x ^ 4 * G_trig (1 / x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hG
      linarith
    have hftc : (∫ x in cut (i + 1)..cut i, (2 * g x ^ 2 - 20 * x ^ 4 * G_trig (1 / x))) =
        F_U (cut i) - F_U (cut (i + 1)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hasDerivAt_F_U (by
          have h1 := hx.1; rw [min_eq_left hlt.le] at h1; linarith))
        (hcont_FU'.intervalIntegrable_of_Icc hlt.le)
    rw [F_U_cut i, F_U_cut (i + 1)] at hftc
    have hc3 : cut i ^ 3 = 1 / L i ^ 3 := by unfold cut; rw [one_div_pow]
    have hc3_pos : 0 ≤ cut (i + 1) ^ 3 := pow_nonneg ha1.le 3
    linarith
  exact ⟨hint, hpos, hle⟩

private lemma piece_succ_V (i : ℕ) :
    Integrable (fun x : ℝ => deriv (Φ (i + 1)) x ^ 2) ∧
      (∫ x : ℝ, deriv (Φ (i + 1)) x ^ 2) = 5 * L i := by
  rw [deriv_Φ]
  have ha1 : 0 < cut (i + 1) := cut_pos (i + 1)
  have hlt : cut (i + 1) < cut i := cut_strictAnti (Nat.lt_succ_self i)
  have hcont : Continuous (fun x : ℝ => Φ' (i + 1) x ^ 2) := (continuous_Φ' (i + 1)).pow 2
  have hint : Integrable (fun x : ℝ => Φ' (i + 1) x ^ 2) := by
    refine integrable_compact_even_piece i hcont fun x hx => ?_
    have hnot : ¬ (cut (i + 1) ≤ |x| ∧ |x| ≤ cut i) := fun hc => not_lt.mpr hc.2 hx
    simp [Φ', hnot]
  refine ⟨hint, ?_⟩
  have heq := (integrable_and_integral_of_even (fun x => Φ'_odd_sq (i + 1) x) hint.integrableOn).2
  rw [heq]
  have hIoi_eq : (∫ x in Ioi (0 : ℝ), Φ' (i + 1) x ^ 2) =
      ∫ x in cut (i + 1)..cut i, g' x ^ 2 := by
    have hsub : Ioc (cut (i + 1)) (cut i) ⊆ Ioi (0 : ℝ) := fun x hx => ha1.trans hx.1
    have hzero : ∀ x ∈ Ioi (0 : ℝ), x ∉ Ioc (cut (i + 1)) (cut i) → Φ' (i + 1) x ^ 2 = 0 := by
      intro x hx hnot
      have hxpos : 0 < x := hx
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hnot
      rcases hnot with h1 | h2
      · rcases eq_or_lt_of_le h1 with rfl | h1lt
        · simp [Φ', abs_of_pos ha1, ha1.le, g'_cut (i + 1)]
        · have : ¬ (cut (i + 1) ≤ |x| ∧ |x| ≤ cut i) := fun hc => by
            rw [abs_of_pos hxpos] at hc; linarith
          simp [Φ', this]
      · have : ¬ (cut (i + 1) ≤ |x| ∧ |x| ≤ cut i) := fun hc => by
          rw [abs_of_pos hxpos] at hc; linarith
        simp [Φ', this]
    rw [← setIntegral_subset_of_compl_zero measurableSet_Ioi measurableSet_Ioc hsub
        hint.integrableOn hzero,
      ← intervalIntegral.integral_of_le hlt.le]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [uIoc_of_le hlt.le] at hx
    have hxpos : 0 < x := ha1.trans hx.1
    simp [Φ', abs_of_pos hxpos, hxpos.le, hx.1.le, hx.2]
  rw [hIoi_eq]
  have hcont_g' : ContinuousOn (fun x : ℝ => g' x ^ 2) (Icc (cut (i + 1)) (cut i)) := fun x hx =>
    ((continuousAt_g' (ha1.trans_le hx.1).ne').pow 2).continuousWithinAt
  have hftc : (∫ x in cut (i + 1)..cut i, g' x ^ 2) = F_V (cut i) - F_V (cut (i + 1)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hasDerivAt_F_V (by
        have h1 := hx.1; rw [min_eq_left hlt.le] at h1; linarith))
      (hcont_g'.intervalIntegrable_of_Icc hlt.le)
  rw [hftc, F_V_cut i, F_V_cut (i + 1), L_succ]
  ring

end OMA_mo_218508_R3_H4

theorem OMA.solution : OMA.R_mo_218508_R3.H4 := by
  refine ⟨OMA_mo_218508_R3_H4.Φ,
    fun i => Real.sqrt (∫ x : ℝ, OMA_mo_218508_R3_H4.Φ i x ^ 2),
    fun i => Real.sqrt (∫ x : ℝ, deriv (OMA_mo_218508_R3_H4.Φ i) x ^ 2),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨OMA_mo_218508_R3_H4.contDiff_Φ i,
      OMA_mo_218508_R3_H4.Φ_zero i,
      OMA_mo_218508_R3_H4.Φ_nonneg i,
      OMA_mo_218508_R3_H4.Φ_even i, ?_, ?_⟩
    · cases i with
      | zero => exact OMA_mo_218508_R3_H4.piece0_U.1
      | succ j => exact (OMA_mo_218508_R3_H4.piece_succ_U j).1
    · cases i with
      | zero => exact OMA_mo_218508_R3_H4.piece0_V.1
      | succ j => exact (OMA_mo_218508_R3_H4.piece_succ_V j).1
  · exact OMA_mo_218508_R3_H4.hasSum_Φ
  · intro i
    have hUpos : 0 < ∫ x : ℝ, OMA_mo_218508_R3_H4.Φ i x ^ 2 := by
      cases i with
      | zero => exact OMA_mo_218508_R3_H4.piece0_U.2.1
      | succ j => exact (OMA_mo_218508_R3_H4.piece_succ_U j).2.1
    have hVpos : 0 < ∫ x : ℝ, deriv (OMA_mo_218508_R3_H4.Φ i) x ^ 2 := by
      cases i with
      | zero =>
        rw [OMA_mo_218508_R3_H4.piece0_V.2]
        positivity
      | succ j =>
        rw [(OMA_mo_218508_R3_H4.piece_succ_V j).2]
        have := OMA_mo_218508_R3_H4.L_pos j
        positivity
    exact ⟨Real.sqrt_pos.mpr hUpos, Real.sqrt_pos.mpr hVpos,
      (Real.sq_sqrt hUpos.le).symm, (Real.sq_sqrt hVpos.le).symm⟩
  · have hU := OMA_mo_218508_R3_H4.piece0_U
    have hV := OMA_mo_218508_R3_H4.piece0_V
    rw [mul_pow, Real.sq_sqrt hU.2.1.le, Real.sq_sqrt (by rw [hV.2]; positivity), hV.2]
    have hle := hU.2.2
    nlinarith [Real.pi_pos]
  · intro i
    have hU := OMA_mo_218508_R3_H4.piece_succ_U i
    have hV := OMA_mo_218508_R3_H4.piece_succ_V i
    have hLpos := OMA_mo_218508_R3_H4.L_pos i
    rw [mul_pow, Real.sq_sqrt hU.2.1.le, Real.sq_sqrt (by rw [hV.2]; positivity), hV.2]
    calc (∫ x : ℝ, OMA_mo_218508_R3_H4.Φ (i + 1) x ^ 2) * (5 * OMA_mo_218508_R3_H4.L i)
        ≤ (1 / OMA_mo_218508_R3_H4.L i ^ 3) * (5 * OMA_mo_218508_R3_H4.L i) :=
          mul_le_mul_of_nonneg_right hU.2.2 (by positivity)
      _ = 5 / (2 * π) ^ 2 * (1 / 36 : ℝ) ^ i := by
          unfold OMA_mo_218508_R3_H4.L
          have hpow : ((6 : ℝ) ^ i) ^ 2 = (36 : ℝ) ^ i := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have hne : (6 : ℝ) ^ i ≠ 0 := by positivity
          have hpi : π ≠ 0 := Real.pi_ne_zero
          rw [one_div_pow, ← hpow]
          field_simp [hne, hpi]
