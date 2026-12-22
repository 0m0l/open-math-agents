import OMAReductions.R_mo_177018_R1

open OMA.S_mo_177018
open MeasureTheory Filter Topology
open scoped BigOperators Polynomial

namespace OMA.P_mo_177018

/-! ### Part 1: Basic properties of `reflect` -/

lemma reflect_add_two (r : ℝ) : reflect (r + 2) = reflect r := by
  unfold reflect
  have h : (r + 2) / 2 = r / 2 + 1 := by ring
  rw [h, Int.fract_add_one]

lemma reflect_add_two_mul_int (r : ℝ) (k : ℤ) : reflect (r + 2 * k) = reflect r := by
  unfold reflect
  have h : (r + 2 * (k : ℝ)) / 2 = r / 2 + k := by ring
  rw [h, Int.fract_add_intCast]

lemma reflect_sub_two_mul_int (r : ℝ) (k : ℤ) : reflect (r - 2 * k) = reflect r := by
  have h : r - 2 * (k : ℝ) = r + 2 * ((-k : ℤ) : ℝ) := by push_cast; ring
  rw [h, reflect_add_two_mul_int]

lemma reflect_eq_of_mem_Icc {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : reflect r = r := by
  unfold reflect
  by_cases hr1 : r = 1
  · subst hr1
    have hfl : ⌊(1 : ℝ) / 2⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [Int.fract, hfl]
    norm_num
  · have hr1' : r < 1 := lt_of_le_of_ne h1 hr1
    have hfl : ⌊r / 2⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    rw [Int.fract, hfl]
    simp only [Int.cast_zero, sub_zero]
    have : 2 * (r / 2) - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos this]
    ring

lemma reflect_eq_of_mem_Icc_one_two {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) : reflect r = 2 - r := by
  by_cases hr2 : r = 2
  · subst hr2
    have h := reflect_add_two 0
    simp only [zero_add] at h
    rw [h, reflect_eq_of_mem_Icc (le_refl 0) (by norm_num)]
    norm_num
  · have hr2' : r < 2 := lt_of_le_of_ne h2 hr2
    unfold reflect
    have hfl : ⌊r / 2⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    rw [Int.fract, hfl]
    simp only [Int.cast_zero, sub_zero]
    have : 0 ≤ 2 * (r / 2) - 1 := by linarith
    rw [abs_of_nonneg this]
    ring

lemma reflect_neg (r : ℝ) : reflect (-r) = reflect r := by
  let k : ℤ := ⌊r / 2⌋
  have hk0 : 0 ≤ r - 2 * k := by
    have := Int.floor_le (r / 2)
    linarith
  have hk2 : r - 2 * k < 2 := by
    have := Int.lt_floor_add_one (r / 2)
    linarith
  have h1 : reflect r = reflect (r - 2 * k) := (reflect_sub_two_mul_int r k).symm
  have h2 : reflect (-r) = reflect (2 - (r - 2 * k)) := by
    have : 2 - (r - 2 * (k : ℝ)) = -r + 2 * ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [this, reflect_add_two_mul_int]
  rw [h1, h2]
  by_cases hle : r - 2 * (k : ℝ) ≤ 1
  · rw [reflect_eq_of_mem_Icc hk0 hle,
        reflect_eq_of_mem_Icc_one_two (by linarith) (by linarith)]
    ring
  · push Not at hle
    rw [reflect_eq_of_mem_Icc_one_two (le_of_lt hle) (le_of_lt hk2),
        reflect_eq_of_mem_Icc (by linarith) (by linarith)]

lemma reflect_eq_abs_of_mem_Icc {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) : reflect u = |u| := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, reflect_eq_of_mem_Icc hu h2]
  · push Not at hu
    rw [abs_of_neg hu, ← reflect_neg, reflect_eq_of_mem_Icc (by linarith) (by linarith)]

lemma exists_int_reflect_eq_abs (r : ℝ) :
    ∃ k : ℤ, -1 ≤ r - 2 * k ∧ r - 2 * k ≤ 1 ∧ reflect r = |r - 2 * k| := by
  let m : ℤ := ⌊r / 2⌋
  have hm0 : 0 ≤ r - 2 * m := by have := Int.floor_le (r / 2); linarith
  have hm2 : r - 2 * m < 2 := by have := Int.lt_floor_add_one (r / 2); linarith
  by_cases hle : r - 2 * (m : ℝ) ≤ 1
  · refine ⟨m, by linarith, hle, ?_⟩
    rw [← reflect_sub_two_mul_int r m, reflect_eq_abs_of_mem_Icc (by linarith) hle]
  · push Not at hle
    refine ⟨m + 1, ?_, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · rw [← reflect_sub_two_mul_int r (m + 1), reflect_eq_abs_of_mem_Icc]
      · push_cast; linarith
      · push_cast; linarith

lemma reflect_mem_Icc (r : ℝ) : reflect r ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨k, h1, h2, hr⟩ := exists_int_reflect_eq_abs r
  rw [hr]
  exact ⟨abs_nonneg _, abs_le.mpr ⟨h1, h2⟩⟩

lemma reflect_nonneg (r : ℝ) : 0 ≤ reflect r := (reflect_mem_Icc r).1
lemma reflect_le_one (r : ℝ) : reflect r ≤ 1 := (reflect_mem_Icc r).2

lemma reflect_le_abs_sub_two_mul (r : ℝ) (k : ℤ) : reflect r ≤ |r - 2 * k| := by
  obtain ⟨m, h1, h2, hr⟩ := exists_int_reflect_eq_abs r
  rw [hr]
  by_cases hmk : m = k
  · subst hmk; exact le_refl _
  · have hge : (1 : ℤ) ≤ |m - k| := Int.one_le_abs (sub_ne_zero.mpr hmk)
    have hgeR : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by exact_mod_cast hge
    have habs : |r - 2 * (m : ℝ)| ≤ 1 := abs_le.mpr ⟨h1, h2⟩
    have htri : 2 * |(m : ℝ) - (k : ℝ)| ≤ |r - 2 * (k : ℝ)| + |r - 2 * (m : ℝ)| := by
      have : 2 * ((m : ℝ) - (k : ℝ)) = (r - 2 * (k : ℝ)) - (r - 2 * (m : ℝ)) := by ring
      calc 2 * |(m : ℝ) - (k : ℝ)| = |2 * ((m : ℝ) - (k : ℝ))| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ = |(r - 2 * (k : ℝ)) - (r - 2 * (m : ℝ))| := by rw [this]
        _ ≤ |r - 2 * (k : ℝ)| + |r - 2 * (m : ℝ)| := abs_sub _ _
    linarith

lemma reflect_lipschitz (r₁ r₂ : ℝ) : |reflect r₁ - reflect r₂| ≤ |r₁ - r₂| := by
  rw [abs_le]
  constructor
  · obtain ⟨k₁, _, _, hr₁⟩ := exists_int_reflect_eq_abs r₁
    have h2 := reflect_le_abs_sub_two_mul r₂ k₁
    have htri : |r₂ - 2 * (k₁ : ℝ)| ≤ |r₂ - r₁| + |r₁ - 2 * (k₁ : ℝ)| := by
      have : r₂ - 2 * (k₁ : ℝ) = (r₂ - r₁) + (r₁ - 2 * (k₁ : ℝ)) := by ring
      rw [this]; exact abs_add_le _ _
    rw [abs_sub_comm r₂ r₁] at htri
    linarith
  · obtain ⟨k₂, _, _, hr₂⟩ := exists_int_reflect_eq_abs r₂
    have h1 := reflect_le_abs_sub_two_mul r₁ k₂
    have htri : |r₁ - 2 * (k₂ : ℝ)| ≤ |r₁ - r₂| + |r₂ - 2 * (k₂ : ℝ)| := by
      have : r₁ - 2 * (k₂ : ℝ) = (r₁ - r₂) + (r₂ - 2 * (k₂ : ℝ)) := by ring
      rw [this]; exact abs_add_le _ _
    linarith

lemma reflect_add_one (r : ℝ) : reflect (r + 1) = 1 - reflect r := by
  obtain ⟨k, h1, h2, hr⟩ := exists_int_reflect_eq_abs r
  rw [hr]
  have hshift : reflect (r + 1) = reflect ((r - 2 * (k : ℝ)) + 1) := by
    have : r - 2 * (k : ℝ) + 1 = (r + 1) - 2 * (k : ℝ) := by ring
    rw [this, reflect_sub_two_mul_int]
  rw [hshift]
  set u := r - 2 * (k : ℝ)
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, reflect_eq_of_mem_Icc_one_two (by linarith) (by linarith)]
    ring
  · push Not at hu
    rw [abs_of_neg hu, reflect_eq_of_mem_Icc (by linarith) (by linarith)]
    ring

lemma reflect_eq_zero_iff (r : ℝ) : reflect r = 0 ↔ ∃ k : ℤ, r = 2 * k := by
  constructor
  · intro h
    obtain ⟨k, _, _, hr⟩ := exists_int_reflect_eq_abs r
    rw [h] at hr
    have : r - 2 * (k : ℝ) = 0 := abs_eq_zero.mp hr.symm
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    have := reflect_sub_two_mul_int (2 * (k : ℝ)) k
    rw [sub_self, reflect_eq_of_mem_Icc (le_refl 0) (by norm_num)] at this
    exact this.symm

lemma exists_sign_int_reflect (r : ℝ) :
    ∃ (s k : ℤ), (s = 1 ∨ s = -1) ∧ r = 2 * k + s * reflect r := by
  obtain ⟨k, _, _, hr⟩ := exists_int_reflect_eq_abs r
  by_cases h : 0 ≤ r - 2 * (k : ℝ)
  · refine ⟨1, k, Or.inl rfl, ?_⟩
    rw [hr, abs_of_nonneg h]; push_cast; ring
  · push Not at h
    refine ⟨-1, k, Or.inr rfl, ?_⟩
    rw [hr, abs_of_neg h]; push_cast; ring

lemma reflect_sub_le_imp {r₁ r₂ ε : ℝ} (h : |reflect r₁ - reflect r₂| ≤ ε) :
    (∃ k : ℤ, |r₁ - r₂ - 2 * k| ≤ ε) ∨ (∃ k : ℤ, |r₁ + r₂ - 2 * k| ≤ ε) := by
  obtain ⟨k₁, _, _, hr₁⟩ := exists_int_reflect_eq_abs r₁
  obtain ⟨k₂, _, _, hr₂⟩ := exists_int_reflect_eq_abs r₂
  set u₁ := r₁ - 2 * (k₁ : ℝ)
  set u₂ := r₂ - 2 * (k₂ : ℝ)
  rw [hr₁, hr₂] at h
  by_cases h1 : 0 ≤ u₁ <;> by_cases h2 : 0 ≤ u₂
  · left
    refine ⟨k₁ - k₂, ?_⟩
    rw [abs_of_nonneg h1, abs_of_nonneg h2] at h
    have : r₁ - r₂ - 2 * ((k₁ - k₂ : ℤ) : ℝ) = u₁ - u₂ := by push_cast; ring
    rw [this]; exact h
  · right
    push Not at h2
    refine ⟨k₁ + k₂, ?_⟩
    rw [abs_of_nonneg h1, abs_of_neg h2] at h
    have : r₁ + r₂ - 2 * ((k₁ + k₂ : ℤ) : ℝ) = u₁ + u₂ := by push_cast; ring
    rw [this]; simpa [sub_neg_eq_add] using h
  · right
    push Not at h1
    refine ⟨k₁ + k₂, ?_⟩
    rw [abs_of_neg h1, abs_of_nonneg h2] at h
    have : r₁ + r₂ - 2 * ((k₁ + k₂ : ℤ) : ℝ) = -(u₁ + u₂) * (-1) := by push_cast; ring
    have h' : |u₁ + u₂| ≤ ε := by
      have : -u₁ - u₂ = -(u₁ + u₂) := by ring
      rw [this, abs_neg] at h; exact h
    have h'' : r₁ + r₂ - 2 * ((k₁ + k₂ : ℤ) : ℝ) = u₁ + u₂ := by push_cast; ring
    rw [h'']; exact h'
  · left
    push Not at h1 h2
    refine ⟨k₁ - k₂, ?_⟩
    rw [abs_of_neg h1, abs_of_neg h2] at h
    have h' : |u₁ - u₂| ≤ ε := by
      have : -u₁ - -u₂ = -(u₁ - u₂) := by ring
      rw [this, abs_neg] at h; exact h
    have h'' : r₁ - r₂ - 2 * ((k₁ - k₂ : ℤ) : ℝ) = u₁ - u₂ := by push_cast; ring
    rw [h'']; exact h'

lemma reflect_three_sub_le (s : ℝ) : |reflect s - reflect (3 * s)| ≤ 2 / 3 := by
  obtain ⟨k, h1, h2, _⟩ := exists_int_reflect_eq_abs s
  set u := s - 2 * (k : ℝ)
  have hs : reflect s = reflect |u| := by
    rw [← reflect_sub_two_mul_int s k, reflect_eq_abs_of_mem_Icc h1 h2,
        reflect_eq_of_mem_Icc (abs_nonneg u) (abs_le.mpr ⟨h1, h2⟩)]
  have h3s : reflect (3 * s) = reflect (3 * |u|) := by
    have h3 : 3 * s = 3 * u + 2 * ((3 * k : ℤ) : ℝ) := by push_cast; ring
    rw [h3, reflect_add_two_mul_int]
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu]
    · push Not at hu
      rw [abs_of_neg hu, ← reflect_neg]; ring_nf
  rw [hs, h3s]
  set w := |u|
  have hw0 : 0 ≤ w := abs_nonneg u
  have hw1 : w ≤ 1 := abs_le.mpr ⟨h1, h2⟩
  rw [reflect_eq_of_mem_Icc hw0 hw1]
  by_cases h13 : w ≤ 1 / 3
  · rw [reflect_eq_of_mem_Icc (by linarith) (by linarith)]
    rw [abs_le]; constructor <;> linarith
  · by_cases h23 : w ≤ 2 / 3
    · rw [reflect_eq_of_mem_Icc_one_two (by linarith) (by linarith)]
      rw [abs_le]; constructor <;> linarith
    · have hshift : reflect (3 * w) = reflect (3 * w - 2) := by
        have := reflect_sub_two_mul_int (3 * w) 1
        simpa using this.symm
      rw [hshift, reflect_eq_of_mem_Icc (by linarith) (by linarith)]
      rw [abs_le]; constructor <;> linarith

/-! ### Part 2: Continuous Kronecker theorem on `(ι → AddCircle 2)` -/

instance fact_zero_lt_two : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

noncomputable def torusChar {ι : Type*} [Fintype ι] (c : ι → ℤ) :
    C(ι → AddCircle (2 : ℝ), ℂ) where
  toFun x := ∏ i, fourier (T := (2 : ℝ)) (c i) (x i)
  continuous_toFun :=
    continuous_finsetProd Finset.univ fun i _ =>
      (fourier (T := (2 : ℝ)) (c i)).continuous.comp (continuous_apply i)

lemma torusChar_apply {ι : Type*} [Fintype ι] (c : ι → ℤ) (x : ι → AddCircle (2 : ℝ)) :
    torusChar c x = ∏ i, fourier (T := (2 : ℝ)) (c i) (x i) := rfl

lemma torusChar_zero {ι : Type*} [Fintype ι] :
    torusChar (ι := ι) 0 = 1 := by
  ext x
  simp [torusChar_apply, fourier_zero]

lemma torusChar_add {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ℤ) :
    torusChar (c₁ + c₂) = torusChar c₁ * torusChar c₂ := by
  ext x
  simp only [torusChar_apply, Pi.add_apply, ContinuousMap.mul_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact fourier_add

lemma torusChar_neg {ι : Type*} [Fintype ι] (c : ι → ℤ) :
    torusChar (-c) = star (torusChar c) := by
  ext x
  simp only [torusChar_apply, Pi.neg_apply, ContinuousMap.star_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact fourier_neg

noncomputable def torusSubalgebra (ι : Type*) [Fintype ι] :
    StarSubalgebra ℂ C(ι → AddCircle (2 : ℝ), ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range (torusChar (ι := ι)))
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range (torusChar (ι := ι))) ≤
      star (Algebra.adjoin ℂ (Set.range (torusChar (ι := ι))))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨c, rfl⟩
    exact Algebra.subset_adjoin ⟨-c, torusChar_neg c⟩

lemma torusSubalgebra_coe (ι : Type*) [Fintype ι] :
    Subalgebra.toSubmodule (torusSubalgebra ι).toSubalgebra =
      Submodule.span ℂ (Set.range (torusChar (ι := ι))) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ⟨0, torusChar_zero⟩ ?_ hx
  rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
  exact ⟨c₁ + c₂, torusChar_add c₁ c₂⟩

lemma torusSubalgebra_separatesPoints (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (torusSubalgebra ι).SeparatesPoints := by
  intro x y hxy
  have hex : ∃ i, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  obtain ⟨i, hi⟩ := hex
  refine ⟨_, ⟨torusChar (Pi.single i 1), Algebra.subset_adjoin ⟨Pi.single i 1, rfl⟩, rfl⟩, ?_⟩
  dsimp only [torusChar_apply]
  have hprod : ∀ z : ι → AddCircle (2 : ℝ),
      (∏ j : ι, fourier (T := (2 : ℝ)) ((Pi.single i (1 : ℤ) : ι → ℤ) j) (z j)) =
        fourier (T := (2 : ℝ)) 1 (z i) := by
    intro z
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji, fourier_zero]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  rw [hprod x, hprod y, fourier_one, fourier_one]
  contrapose hi
  exact AddCircle.injective_toCircle (by norm_num) (Subtype.ext hi)

lemma span_torusChar_closure_eq_top (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Submodule.span ℂ (Set.range (torusChar (ι := ι)))).topologicalClosure = ⊤ := by
  rw [← torusSubalgebra_coe]
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (torusSubalgebra ι) (torusSubalgebra_separatesPoints ι)
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·) h

noncomputable def torusHaar (ι : Type*) [Fintype ι] : Measure (ι → AddCircle (2 : ℝ)) :=
  Measure.pi (fun _ : ι => AddCircle.haarAddCircle (T := (2 : ℝ)))

instance torusHaar_isProbabilityMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (torusHaar ι) := by
  unfold torusHaar
  infer_instance

lemma integral_fourier_haarAddCircle (k : ℤ) :
    ∫ u : AddCircle (2 : ℝ), fourier (T := (2 : ℝ)) k u ∂AddCircle.haarAddCircle =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp [fourier_zero]
  · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index hk (by norm_num : (0 : ℝ) < 2))

lemma integral_torusChar {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℤ) :
    ∫ x, torusChar c x ∂(torusHaar ι) = if c = 0 then 1 else 0 := by
  unfold torusHaar
  simp_rw [torusChar_apply]
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  simp_rw [integral_fourier_haarAddCircle]
  split_ifs with hc
  · subst hc
    simp
  · have hex : ∃ i, c i ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma torusChar_flow_eval {ι : Type*} [Fintype ι] (c : ι → ℤ) (v : ι → ℝ) (t : ℝ) :
    torusChar c (fun i => ((t * v i : ℝ) : AddCircle (2 : ℝ))) =
      Complex.exp ((Complex.I * (Real.pi * ∑ i, (c i : ℝ) * v i)) * (t : ℂ)) := by
  rw [torusChar_apply]
  have hterm : ∀ i : ι,
      fourier (T := (2 : ℝ)) (c i) ((t * v i : ℝ) : AddCircle (2 : ℝ)) =
        Complex.exp (Complex.I * (Real.pi * ((c i : ℝ) * v i)) * (t : ℂ)) := by
    intro i
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  simp_rw [hterm, ← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  ring

lemma tendsto_time_avg_torusChar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (hv : ∀ c : ι → ℤ, (∑ i, (c i : ℝ) * v i) = 0 → ∀ i, c i = 0)
    (c : ι → ℤ) :
    Tendsto
      (fun T : ℝ => (T : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..T, torusChar c (fun i => ((t * v i : ℝ) : AddCircle (2 : ℝ))))
      atTop (nhds (∫ x, torusChar c x ∂(torusHaar ι))) := by
  rw [integral_torusChar]
  simp_rw [torusChar_flow_eval]
  split_ifs with hc
  · subst hc
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero,
      Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hT)
    rw [Complex.real_smul, mul_one]
    exact (inv_mul_cancel₀ hT').symm
  · set ω : ℝ := ∑ i, (c i : ℝ) * v i
    have hω : ω ≠ 0 := by
      intro h0
      exact hc (funext (hv c h0))
    set a : ℂ := Complex.I * ((Real.pi * ω : ℝ) : ℂ)
    have ha : a ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hω)
    have hint : ∀ T : ℝ,
        (∫ t in (0 : ℝ)..T, Complex.exp (a * (t : ℂ))) =
          (Complex.exp (a * (T : ℂ)) - 1) / a := by
      intro T
      have h := integral_exp_mul_complex ha (a := (0 : ℝ)) (b := T)
      simpa using h
    have hnorm : ∀ T : ℝ, 0 < T →
        ‖(T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp (a * (t : ℂ))‖ ≤ 2 / (‖a‖ * T) := by
      intro T hT
      rw [hint T, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hT),
        norm_div]
      have hexp_re : (a * (T : ℂ)).re = 0 := by
        simp [a, Complex.mul_re]
      have hexp_norm : ‖Complex.exp (a * (T : ℂ))‖ = 1 := by
        rw [Complex.norm_exp, hexp_re, Real.exp_zero]
      have hsub : ‖Complex.exp (a * (T : ℂ)) - 1‖ ≤ 2 := by
        calc ‖Complex.exp (a * (T : ℂ)) - 1‖
            ≤ ‖Complex.exp (a * (T : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [hexp_norm, norm_one]
          _ = 2 := by norm_num
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      calc T⁻¹ * (‖Complex.exp (a * (T : ℂ)) - 1‖ / ‖a‖)
          ≤ T⁻¹ * (2 / ‖a‖) := by gcongr
        _ = 2 / (‖a‖ * T) := by field_simp
    have hlim : Tendsto (fun T : ℝ => 2 / (‖a‖ * T)) atTop (nhds 0) := by
      have h1 : Tendsto (fun T : ℝ => ‖a‖ * T) atTop atTop :=
        Tendsto.const_mul_atTop (norm_pos_iff.mpr ha) tendsto_id
      exact tendsto_const_nhds.div_atTop h1
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hEq : (fun t : ℝ => Complex.exp (Complex.I * (Real.pi * ∑ i, (c i : ℝ) * v i) * (t : ℂ))) =
        (fun t : ℝ => Complex.exp (a * (t : ℂ))) := by
      ext t; simp [a, ω]
    rw [hEq]
    exact hnorm T hT

lemma tendsto_time_avg_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (hv : ∀ c : ι → ℤ, (∑ i, (c i : ℝ) * v i) = 0 → ∀ i, c i = 0)
    (P : C(ι → AddCircle (2 : ℝ), ℂ))
    (hP : P ∈ Submodule.span ℂ (Set.range (torusChar (ι := ι)))) :
    Tendsto
      (fun T : ℝ => (T : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..T, P (fun i => ((t * v i : ℝ) : AddCircle (2 : ℝ))))
      atTop (nhds (∫ x, P x ∂(torusHaar ι))) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨c, rfl⟩
    exact tendsto_time_avg_torusChar v hv c
  · simp [tendsto_const_nhds]
  · intro f g _ _ hf hg
    have hcont : ∀ (h : C(ι → AddCircle (2 : ℝ), ℂ)),
        Continuous (fun t : ℝ => h (fun i => ((t * v i : ℝ) : AddCircle (2 : ℝ)))) := fun h =>
      h.continuous.comp (continuous_pi fun i =>
        AddCircle.continuous_mk' _ |>.comp (continuous_id.mul continuous_const))
    have hadd : ∀ T : ℝ,
        (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, (f + g) (fun i => ((t * v i : ℝ) : AddCircle (2 : ℝ))) =
          ((T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, f (fun i => ((t * v i : ℝ) : AddCircle (2 : ℝ)))) +
          ((T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, g (fun i => ((t * v i : ℝ) : AddCircle (2 : ℝ)))) := by
      intro T
      simp only [ContinuousMap.add_apply]
      rw [intervalIntegral.integral_add ((hcont f).intervalIntegrable 0 T)
        ((hcont g).intervalIntegrable 0 T), mul_add]
    simp_rw [hadd]
    have hint_add : ∫ x, (f + g) x ∂(torusHaar ι) =
        (∫ x, f x ∂(torusHaar ι)) + (∫ x, g x ∂(torusHaar ι)) := by
      simp only [ContinuousMap.add_apply]
      exact integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [hint_add]
    exact hf.add hg
  · intro a f _ hf
    have hsmul : ∀ T : ℝ,
        (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, (a • f) (fun i => ((t * v i : ℝ) : AddCircle (2 : ℝ))) =
          a * ((T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, f (fun i => ((t * v i : ℝ) : AddCircle (2 : ℝ)))) := by
      intro T
      simp only [ContinuousMap.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
      ring
    simp_rw [hsmul]
    have hint_smul : ∫ x, (a • f) x ∂(torusHaar ι) = a * ∫ x, f x ∂(torusHaar ι) := by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
    rw [hint_smul]
    exact hf.const_mul a

lemma integral_bump_pos (z : AddCircle (2 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ u : AddCircle (2 : ℝ), max 0 (ε - dist u z) ∂AddCircle.haarAddCircle := by
  have hcont : Continuous (fun u : AddCircle (2 : ℝ) => max 0 (ε - dist u z)) :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hnonneg : ∀ u, 0 ≤ max 0 (ε - dist u z) := fun _ => le_max_left _ _
  have hint : Integrable (fun u : AddCircle (2 : ℝ) => max 0 (ε - dist u z))
      AddCircle.haarAddCircle :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpos_at : 0 < max 0 (ε - dist z z) := by simp [hε]
  have hopen : IsOpen {u : AddCircle (2 : ℝ) | 0 < max 0 (ε - dist u z)} :=
    isOpen_lt continuous_const hcont
  have hne : ({u : AddCircle (2 : ℝ) | 0 < max 0 (ε - dist u z)}).Nonempty := ⟨z, hpos_at⟩
  have hμpos : 0 < AddCircle.haarAddCircle {u : AddCircle (2 : ℝ) | 0 < max 0 (ε - dist u z)} :=
    hopen.measure_pos AddCircle.haarAddCircle hne
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hint]
  have hsub : {u : AddCircle (2 : ℝ) | 0 < max 0 (ε - dist u z)} ⊆
      Function.support (fun u : AddCircle (2 : ℝ) => max 0 (ε - dist u z)) := by
    intro u hu
    exact ne_of_gt hu
  exact lt_of_lt_of_le hμpos (measure_mono hsub)

lemma kronecker_dense {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (hv : ∀ c : ι → ℤ, (∑ i, (c i : ℝ) * v i) = 0 → ∀ i, c i = 0)
    (z : ι → AddCircle (2 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, dist ((t * v i : ℝ) : AddCircle (2 : ℝ)) (z i) < ε := by
  by_contra hnone
  push Not at hnone
  let g : ι → AddCircle (2 : ℝ) → ℝ := fun i u => max 0 (ε - dist u (z i))
  let f : C(ι → AddCircle (2 : ℝ), ℂ) :=
    { toFun := fun x => ((∏ i, g i (x i) : ℝ) : ℂ)
      continuous_toFun :=
        Complex.continuous_ofReal.comp <|
          continuous_finsetProd Finset.univ fun i _ =>
            (continuous_const.max (continuous_const.sub
              ((continuous_apply i).dist continuous_const))) }
  have hIf : ∫ x, f x ∂(torusHaar ι) =
      ((∏ i, ∫ u, g i u ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
    have hcont_g : Continuous (fun x : ι → AddCircle (2 : ℝ) => ∏ i, g i (x i)) :=
      continuous_finsetProd Finset.univ fun i _ =>
        continuous_const.max (continuous_const.sub ((continuous_apply i).dist continuous_const))
    have hint_g : Integrable (fun x : ι → AddCircle (2 : ℝ) => ∏ i, g i (x i)) (torusHaar ι) :=
      hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hclm := Complex.ofRealCLM.integral_comp_comm hint_g
    change ∫ x, Complex.ofRealCLM (∏ i, g i (x i)) ∂(torusHaar ι) = _
    rw [hclm]
    change ((∫ x, ∏ i, g i (x i) ∂(torusHaar ι) : ℝ) : ℂ) = _
    congr 1
    unfold torusHaar
    exact MeasureTheory.integral_fintype_prod_eq_prod g
  set I : ℝ := ∏ i, ∫ u, g i u ∂AddCircle.haarAddCircle
  have hIpos : 0 < I := Finset.prod_pos fun i _ => integral_bump_pos (z i) hε
  have hf_zero : ∀ t : ℝ, 0 ≤ t → f (fun i => ((t * v i : ℝ) : AddCircle (2 : ℝ))) = 0 := by
    intro t ht
    obtain ⟨i, hi⟩ := hnone t ht
    change ((∏ j, g j ((t * v j : ℝ) : AddCircle (2 : ℝ)) : ℝ) : ℂ) = 0
    have hgi : g i ((t * v i : ℝ) : AddCircle (2 : ℝ)) = 0 :=
      max_eq_left (by linarith)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hgi, Complex.ofReal_zero]
  have hdense := span_torusChar_closure_eq_top ι
  have hf_mem : f ∈ closure ((Submodule.span ℂ (Set.range (torusChar (ι := ι))) : Set C(ι → AddCircle (2 : ℝ), ℂ))) := by
    change f ∈ (Submodule.span ℂ (Set.range (torusChar (ι := ι)))).topologicalClosure
    rw [hdense]; trivial
  obtain ⟨P, hP_mem, hP_dist⟩ := Metric.mem_closure_iff.mp hf_mem (I / 4) (by linarith)
  rw [dist_eq_norm] at hP_dist
  have hP_pt : ∀ x, ‖P x - f x‖ ≤ I / 4 := by
    intro x
    calc ‖P x - f x‖ = ‖(P - f) x‖ := rfl
      _ ≤ ‖P - f‖ := ContinuousMap.norm_coe_le_norm (P - f) x
      _ = ‖f - P‖ := norm_sub_rev P f
      _ ≤ I / 4 := le_of_lt hP_dist
  have hIP_diff : ‖(∫ x, P x ∂(torusHaar ι)) - (I : ℂ)‖ ≤ I / 4 := by
    rw [← hIf, ← integral_sub
      (P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    calc ‖∫ x, (P x - f x) ∂(torusHaar ι)‖
        ≤ ∫ x, ‖P x - f x‖ ∂(torusHaar ι) := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, (I / 4) ∂(torusHaar ι) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const _) (ae_of_all _ hP_pt)
      _ = I / 4 := by simp
  have hIP_ge : 3 * I / 4 ≤ ‖∫ x, P x ∂(torusHaar ι)‖ := by
    have htri := norm_sub_norm_le (I : ℂ) (∫ x, P x ∂(torusHaar ι))
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hIpos)] at htri
    rw [norm_sub_rev] at hIP_diff
    linarith
  have havg_le : ∀ T : ℝ, 0 < T →
      ‖(T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, P (fun i => ((t * v i : ℝ) : AddCircle (2 : ℝ)))‖ ≤ I / 4 := by
    intro T hT
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hT)]
    have hbound : ‖∫ t in (0 : ℝ)..T, P (fun i => ((t * v i : ℝ) : AddCircle (2 : ℝ)))‖ ≤
        (I / 4) * |T - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      have ht0 : 0 ≤ t := by
        rw [Set.uIoc_of_le (le_of_lt hT)] at ht
        exact le_of_lt ht.1
      have h0 := hf_zero t ht0
      have := hP_pt (fun i => ((t * v i : ℝ) : AddCircle (2 : ℝ)))
      rwa [h0, sub_zero] at this
    rw [sub_zero, abs_of_pos hT] at hbound
    calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, P (fun i => ((t * v i : ℝ) : AddCircle (2 : ℝ)))‖
        ≤ T⁻¹ * ((I / 4) * T) := by gcongr
      _ = I / 4 := by field_simp
  have htend := (tendsto_time_avg_span v hv P hP_mem).norm
  have hIP_le : ‖∫ x, P x ∂(torusHaar ι)‖ ≤ I / 4 :=
    le_of_tendsto htend (eventually_gt_atTop (0 : ℝ) |>.mono fun T hT => havg_le T hT)
  linarith

lemma abs_reflect_sub_lt_of_addCircle_dist_lt {a b ε : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hdist : dist (a : AddCircle (2 : ℝ)) (b : AddCircle (2 : ℝ)) < ε) :
    |reflect a - b| < ε := by
  have hsub : dist ((a - b : ℝ) : AddCircle (2 : ℝ)) 0 < ε := by
    simpa [dist_eq_norm, QuotientAddGroup.mk_sub] using hdist
  rw [dist_zero_right, AddCircle.norm_eq] at hsub
  set k : ℤ := round ((2 : ℝ)⁻¹ * (a - b))
  have h1 : |reflect a - b| ≤ |a - b - 2 * (k : ℝ)| := by
    have : reflect (b + 2 * (k : ℝ)) = b := by
      rw [reflect_add_two_mul_int, reflect_eq_of_mem_Icc hb0 hb1]
    conv_lhs => rw [← this]
    calc |reflect a - reflect (b + 2 * (k : ℝ))|
        ≤ |a - (b + 2 * (k : ℝ))| := reflect_lipschitz _ _
      _ = |a - b - 2 * (k : ℝ)| := by ring_nf
  have hk' : |a - b - 2 * (k : ℝ)| < ε := by
    simpa [mul_comm] using hsub
  exact lt_of_le_of_lt h1 hk'

/-! ### Part 3: Conjunct 1 -/

lemma visitsEveryConfiguration_of_noIntegerRelation {n d : ℕ} (x v : Configuration n d)
    (hv : NoIntegerRelation v) : VisitsEveryConfiguration x v := by
  intro y hy ε hε
  let v' : Fin n × Fin d → ℝ := fun p => v p.1 p.2
  have hv' : ∀ c : Fin n × Fin d → ℤ, (∑ p, (c p : ℝ) * v' p) = 0 → ∀ p, c p = 0 := by
    intro c hc p
    have hc' : (∑ i : Fin n, ∑ j : Fin d, (c (i, j) : ℝ) * v i j) = 0 := by
      rw [← Fintype.sum_prod_type']; exact hc
    exact hv (fun i j => c (i, j)) hc' p.1 p.2
  let z : Fin n × Fin d → AddCircle (2 : ℝ) := fun p => ((y p.1 p.2 - x p.1 p.2 : ℝ) : AddCircle (2 : ℝ))
  obtain ⟨t, ht, hdist⟩ := kronecker_dense v' hv' z hε
  refine ⟨t, ht, fun i j => ?_⟩
  have h1 := hdist (i, j)
  have h2 : dist ((x i j + t * v i j : ℝ) : AddCircle (2 : ℝ)) ((y i j : ℝ) : AddCircle (2 : ℝ)) < ε := by
    have heq : dist ((x i j + t * v i j : ℝ) : AddCircle (2 : ℝ)) ((y i j : ℝ) : AddCircle (2 : ℝ)) =
        dist ((t * v i j : ℝ) : AddCircle (2 : ℝ)) ((y i j - x i j : ℝ) : AddCircle (2 : ℝ)) := by
      simp only [dist_eq_norm, ← QuotientAddGroup.mk_sub]
      congr 2; ring
    rw [heq]; exact h1
  exact abs_reflect_sub_lt_of_addCircle_dist_lt (hy i j).1 (hy i j).2 h2

lemma noIntegerRelation_of_visitsEveryConfiguration {n d : ℕ} (x v : Configuration n d)
    (hvis : VisitsEveryConfiguration x v) : NoIntegerRelation v := by
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i₀, j₀, hcij⟩ := hne
  set a : ℝ := (c i₀ j₀ : ℝ)
  have ha : a ≠ 0 := Int.cast_ne_zero.mpr hcij
  set C : ℝ := ∑ i : Fin n, ∑ j : Fin d, (c i j : ℝ) * x i j
  let S : Set ℝ := {z : ℝ | ∃ k : ℤ, a * z = C + 2 * (k : ℝ) ∨ -a * z = C + 2 * (k : ℝ)}
  have hS_cnt : S.Countable := by
    have h1 : ({z : ℝ | ∃ k : ℤ, a * z = C + 2 * (k : ℝ)}).Countable := by
      refine (Set.countable_range (fun k : ℤ => (C + 2 * (k : ℝ)) / a)).mono ?_
      rintro z ⟨k, hk⟩
      exact ⟨k, by field_simp [ha]; linarith⟩
    have h2 : ({z : ℝ | ∃ k : ℤ, -a * z = C + 2 * (k : ℝ)}).Countable := by
      refine (Set.countable_range (fun k : ℤ => (C + 2 * (k : ℝ)) / (-a))).mono ?_
      rintro z ⟨k, hk⟩
      have hna : -a ≠ 0 := neg_ne_zero.mpr ha
      exact ⟨k, by field_simp [hna]; linarith⟩
    have hS_eq : S = {z : ℝ | ∃ k : ℤ, a * z = C + 2 * (k : ℝ)} ∪
        {z : ℝ | ∃ k : ℤ, -a * z = C + 2 * (k : ℝ)} := by
      ext z; simp [S, exists_or]
    rw [hS_eq]
    exact h1.union h2
  have hIcc_unc : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
    intro hcnt
    have hcard := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
    have hIcc_card : Cardinal.mk (Set.Icc (0 : ℝ) 1) = Cardinal.continuum :=
      Cardinal.mk_Icc_real (by norm_num : (0 : ℝ) < 1)
    rw [hIcc_card] at hcard
    exact not_lt_of_ge hcard Cardinal.aleph0_lt_continuum
  have hex : ∃ y₀ ∈ Set.Icc (0 : ℝ) 1, y₀ ∉ S := by
    by_contra h
    push Not at h
    exact hIcc_unc (hS_cnt.mono h)
  obtain ⟨y₀, hy₀_mem, hy₀_not⟩ := hex
  have hpos1 : 0 < reflect (a * y₀ - C) := by
    refine lt_of_le_of_ne (reflect_nonneg _) ?_
    intro h0
    obtain ⟨k, hk⟩ := (reflect_eq_zero_iff _).mp h0.symm
    exact hy₀_not ⟨k, Or.inl (by linarith)⟩
  have hpos2 : 0 < reflect (-a * y₀ - C) := by
    refine lt_of_le_of_ne (reflect_nonneg _) ?_
    intro h0
    obtain ⟨k, hk⟩ := (reflect_eq_zero_iff _).mp h0.symm
    exact hy₀_not ⟨k, Or.inr (by linarith)⟩
  set δ : ℝ := min (reflect (a * y₀ - C)) (reflect (-a * y₀ - C))
  have hδ : 0 < δ := lt_min hpos1 hpos2
  set M : ℝ := ∑ i : Fin n, ∑ j : Fin d, |(c i j : ℝ)|
  have hM_pos : 0 < M := by
    have hterm : 0 < |(c i₀ j₀ : ℝ)| := abs_pos.mpr ha
    have hle : |(c i₀ j₀ : ℝ)| ≤ M := by
      calc |(c i₀ j₀ : ℝ)| ≤ ∑ j : Fin d, |(c i₀ j : ℝ)| :=
            Finset.single_le_sum (f := fun j => |(c i₀ j : ℝ)|) (fun j _ => abs_nonneg _) (Finset.mem_univ j₀)
        _ ≤ ∑ i : Fin n, ∑ j : Fin d, |(c i j : ℝ)| :=
            Finset.single_le_sum (f := fun i => ∑ j : Fin d, |(c i j : ℝ)|)
              (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i₀)
    linarith
  let y : Configuration n d := fun i j => if i = i₀ ∧ j = j₀ then y₀ else 0
  have hy : y ∈ unitCube n d := by
    intro i j
    dsimp [y]
    split_ifs
    · exact hy₀_mem
    · exact ⟨le_refl 0, by norm_num⟩
  obtain ⟨t, ht, hclose⟩ := hvis y hy (δ / (2 * M)) (by positivity)
  have hsk : ∀ i j, ∃ (s k : ℤ), (s = 1 ∨ s = -1) ∧
      x i j + t * v i j = 2 * (k : ℝ) + (s : ℝ) * position x v t i j :=
    fun i j => exists_sign_int_reflect (x i j + t * v i j)
  choose s k hs hsk_eq using hsk
  have hsum_eq : (∑ i : Fin n, ∑ j : Fin d, (c i j : ℝ) * (s i j : ℝ) * position x v t i j) - C =
      2 * ((-(∑ i : Fin n, ∑ j : Fin d, c i j * k i j) : ℤ) : ℝ) := by
    have h1 : (∑ i : Fin n, ∑ j : Fin d, (c i j : ℝ) * (x i j + t * v i j)) = C := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have htv : (∑ i : Fin n, ∑ j : Fin d, (c i j : ℝ) * (t * v i j)) = 0 := by
        have : ∀ i j, (c i j : ℝ) * (t * v i j) = t * ((c i j : ℝ) * v i j) := fun _ _ => by ring
        simp_rw [this, ← Finset.mul_sum, hc, mul_zero]
      rw [htv, add_zero]
    have h2 : (∑ i : Fin n, ∑ j : Fin d, (c i j : ℝ) * (x i j + t * v i j)) =
        2 * ((∑ i : Fin n, ∑ j : Fin d, c i j * k i j : ℤ) : ℝ) +
          ∑ i : Fin n, ∑ j : Fin d, (c i j : ℝ) * (s i j : ℝ) * position x v t i j := by
      simp_rw [hsk_eq, mul_add, Finset.sum_add_distrib]
      congr 1
      · push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    push_cast at h2 ⊢
    linarith
  have href0 : reflect ((∑ i : Fin n, ∑ j : Fin d, (c i j : ℝ) * (s i j : ℝ) * position x v t i j) - C) = 0 :=
    (reflect_eq_zero_iff _).mpr ⟨-(∑ i : Fin n, ∑ j : Fin d, c i j * k i j), hsum_eq⟩
  have hsum_y : (∑ i : Fin n, ∑ j : Fin d, (c i j : ℝ) * (s i j : ℝ) * y i j) =
      (s i₀ j₀ : ℝ) * a * y₀ := by
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp only [y, a, and_self, ↓reduceIte]; ring
      · intro j _ hj; simp [y, hj]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [y, hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hdiff_lt : |(∑ i : Fin n, ∑ j : Fin d, (c i j : ℝ) * (s i j : ℝ) * position x v t i j) -
      (s i₀ j₀ : ℝ) * a * y₀| ≤ δ / 2 := by
    rw [← hsum_y, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin n, (∑ j : Fin d, (c i j : ℝ) * (s i j : ℝ) * position x v t i j -
            ∑ j : Fin d, (c i j : ℝ) * (s i j : ℝ) * y i j)|
        ≤ ∑ i : Fin n, |∑ j : Fin d, (c i j : ℝ) * (s i j : ℝ) * position x v t i j -
            ∑ j : Fin d, (c i j : ℝ) * (s i j : ℝ) * y i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin d, |(c i j : ℝ) * (s i j : ℝ) * (position x v t i j - y i j)| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          calc |∑ j : Fin d, ((c i j : ℝ) * (s i j : ℝ) * position x v t i j -
                  (c i j : ℝ) * (s i j : ℝ) * y i j)|
              ≤ ∑ j : Fin d, |(c i j : ℝ) * (s i j : ℝ) * position x v t i j -
                  (c i j : ℝ) * (s i j : ℝ) * y i j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin d, |(c i j : ℝ) * (s i j : ℝ) * (position x v t i j - y i j)| := by
                refine Finset.sum_congr rfl fun j _ => by ring_nf
      _ ≤ ∑ i : Fin n, ∑ j : Fin d, |(c i j : ℝ)| * (δ / (2 * M)) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hs1 : |(s i j : ℝ)| = 1 := by
            rcases hs i j with h1 | h1 <;> rw [h1] <;> norm_num
          rw [abs_mul, abs_mul, hs1, mul_one]
          exact mul_le_mul_of_nonneg_left (le_of_lt (hclose i j)) (abs_nonneg _)
      _ = M * (δ / (2 * M)) := by
          simp_rw [← Finset.sum_mul, M]
      _ = δ / 2 := by field_simp [ne_of_gt hM_pos]
  have hlip := reflect_lipschitz ((s i₀ j₀ : ℝ) * a * y₀ - C)
    ((∑ i : Fin n, ∑ j : Fin d, (c i j : ℝ) * (s i j : ℝ) * position x v t i j) - C)
  rw [href0, sub_zero, abs_of_nonneg (reflect_nonneg _)] at hlip
  have hsub_eq : ((s i₀ j₀ : ℝ) * a * y₀ - C) -
      ((∑ i : Fin n, ∑ j : Fin d, (c i j : ℝ) * (s i j : ℝ) * position x v t i j) - C) =
      -((∑ i : Fin n, ∑ j : Fin d, (c i j : ℝ) * (s i j : ℝ) * position x v t i j) -
        (s i₀ j₀ : ℝ) * a * y₀) := by ring
  rw [hsub_eq, abs_neg] at hlip
  have hge_δ : δ ≤ reflect ((s i₀ j₀ : ℝ) * a * y₀ - C) := by
    rcases hs i₀ j₀ with h1 | h1
    · rw [h1]; simp only [Int.cast_one, one_mul]; exact min_le_left _ _
    · rw [h1]; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]; rw [← neg_mul]; exact min_le_right _ _
  linarith

lemma conjunct1 :
    ∀ (n d : ℕ) (x v : Configuration n d), x ∈ unitCube n d →
      (VisitsEveryConfiguration x v ↔ NoIntegerRelation v) :=
  fun _ _ x v _ =>
    ⟨noIntegerRelation_of_visitsEveryConfiguration x v,
     visitsEveryConfiguration_of_noIntegerRelation x v⟩

/-! ### Part 4: Conjunct 2 -/

lemma separation_le_sqrt_d {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j, a j ∈ Set.Icc 0 1) (hb : ∀ j, b j ∈ Set.Icc 0 1) :
    separation a b ≤ Real.sqrt d := by
  unfold separation
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j : Fin d, (a j - b j) ^ 2
      ≤ ∑ _j : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : |a j - b j| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [(ha j).1, (ha j).2, (hb j).1, (hb j).2]
        nlinarith [sq_abs (a j - b j), abs_nonneg (a j - b j)]
    _ = d := by simp

lemma conjunct2 :
    ∀ (n d : ℕ), 2 ≤ n → 0 < d → ∀ (x v : Configuration n d),
      x ∈ unitCube n d → NoIntegerRelation v →
      (∀ i : Fin n, IsLUB {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
        ∀ j : Fin n, j ≠ i → r ≤ separation (position x v t i) (position x v t j)}
        (Real.sqrt d)) ∧
      IsGLB {vol : ℝ | ∃ t side : ℝ, 0 ≤ t ∧ 0 ≤ side ∧
        FitsInSubcube (position x v t) side ∧ vol = side ^ d} 0 := by
  intro n d hn hd x v _ hv
  have hvis : VisitsEveryConfiguration x v :=
    visitsEveryConfiguration_of_noIntegerRelation x v hv
  constructor
  · intro i
    constructor
    · rintro r ⟨t, _, hr⟩
      have hex : ∃ j : Fin n, j ≠ i := by
        by_cases h0 : (⟨0, by omega⟩ : Fin n) = i
        · refine ⟨⟨1, by omega⟩, ?_⟩
          intro h1
          have : (0 : ℕ) = 1 := congr_arg Fin.val (h0.trans h1.symm)
          omega
        · exact ⟨⟨0, by omega⟩, h0⟩
      obtain ⟨j, hji⟩ := hex
      calc r ≤ separation (position x v t i) (position x v t j) := hr j hji
        _ ≤ Real.sqrt d :=
            separation_le_sqrt_d (fun k => reflect_mem_Icc _) (fun k => reflect_mem_Icc _)
    · intro b hb
      by_contra hlt
      push Not at hlt
      have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
      set ε : ℝ := min (1 / 4) ((Real.sqrt d - b) / (4 * Real.sqrt d))
      have hε : 0 < ε := lt_min (by norm_num) (by positivity)
      let y : Configuration n d := fun k _ => if k = i then 0 else 1
      have hy : y ∈ unitCube n d := by
        intro k _
        dsimp [y]
        split_ifs <;> exact ⟨by norm_num, by norm_num⟩
      obtain ⟨t, ht, hclose⟩ := hvis y hy ε hε
      have hsep : ∀ j : Fin n, j ≠ i → (1 - 2 * ε) * Real.sqrt d ≤
          separation (position x v t i) (position x v t j) := by
        intro j hji
        have h12 : 0 ≤ 1 - 2 * ε := by
          have : ε ≤ 1 / 4 := min_le_left _ _
          linarith
        have hsq : ((1 - 2 * ε) * Real.sqrt d) ^ 2 ≤
            ∑ k : Fin d, (position x v t i k - position x v t j k) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          calc (1 - 2 * ε) ^ 2 * (d : ℝ)
              = ∑ _k : Fin d, (1 - 2 * ε) ^ 2 := by simp [mul_comm]
            _ ≤ ∑ k : Fin d, (position x v t i k - position x v t j k) ^ 2 := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hi := hclose i k
                have hj := hclose j k
                simp only [y, if_pos rfl, if_neg hji] at hi hj
                rw [abs_lt] at hi hj
                have hdiff : 1 - 2 * ε ≤ position x v t j k - position x v t i k := by linarith
                nlinarith
        calc (1 - 2 * ε) * Real.sqrt d
            = Real.sqrt (((1 - 2 * ε) * Real.sqrt d) ^ 2) :=
              (Real.sqrt_sq (mul_nonneg h12 (le_of_lt hsd_pos))).symm
          _ ≤ Real.sqrt (∑ k : Fin d, (position x v t i k - position x v t j k) ^ 2) :=
              Real.sqrt_le_sqrt hsq
      have hmem : (1 - 2 * ε) * Real.sqrt d ∈
          {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ ∀ j : Fin n, j ≠ i →
            r ≤ separation (position x v t i) (position x v t j)} := ⟨t, ht, hsep⟩
      have hle_b : (1 - 2 * ε) * Real.sqrt d ≤ b := hb hmem
      have hε_le : ε ≤ (Real.sqrt d - b) / (4 * Real.sqrt d) := min_le_right _ _
      have h2ε : 2 * ε * Real.sqrt d ≤ (Real.sqrt d - b) / 2 := by
        have := mul_le_mul_of_nonneg_right hε_le (by positivity : 0 ≤ 2 * Real.sqrt d)
        have heq : (Real.sqrt d - b) / (4 * Real.sqrt d) * (2 * Real.sqrt d) =
            (Real.sqrt d - b) / 2 := by field_simp [ne_of_gt hsd_pos]; ring
        linarith
      linarith
  · constructor
    · rintro vol ⟨_, side, _, hside, _, rfl⟩
      exact pow_nonneg hside d
    · intro b hb
      by_contra hlt
      push Not at hlt
      set ε : ℝ := min (1 / 4) (min (1 / 2) (b / 4))
      have hε : 0 < ε := lt_min (by norm_num) (lt_min (by norm_num) (by linarith))
      let y : Configuration n d := fun _ _ => 1 / 2
      have hy : y ∈ unitCube n d := fun _ _ => ⟨by norm_num, by norm_num⟩
      obtain ⟨t, ht, hclose⟩ := hvis y hy ε hε
      have hfit : FitsInSubcube (position x v t) (2 * ε) := by
        refine ⟨fun _ => 1 / 2 - ε, fun j => ⟨?_, ?_, fun i => ?_⟩⟩
        · have : ε ≤ 1 / 4 := min_le_left _ _; linarith
        · have : ε ≤ 1 / 4 := min_le_left _ _; linarith
        · have := abs_lt.mp (hclose i j)
          dsimp [y] at this
          exact ⟨by linarith, by linarith⟩
      have hmem : (2 * ε) ^ d ∈ {vol : ℝ | ∃ t side : ℝ, 0 ≤ t ∧ 0 ≤ side ∧
          FitsInSubcube (position x v t) side ∧ vol = side ^ d} :=
        ⟨t, 2 * ε, ht, by linarith, hfit, rfl⟩
      have hble : b ≤ (2 * ε) ^ d := hb hmem
      have h2ε_le1 : 2 * ε ≤ 1 := by
        have : ε ≤ 1 / 4 := min_le_left _ _; linarith
      have hpow_le : (2 * ε) ^ d ≤ 2 * ε := by
        calc (2 * ε) ^ d ≤ (2 * ε) ^ 1 := pow_le_pow_of_le_one (by linarith) h2ε_le1 hd
          _ = 2 * ε := pow_one _
      have hε_b : ε ≤ b / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith

/-! ### Part 5: Conjunct 3 -/

lemma reflect_quarter_max (r : ℝ) :
    2 / 3 ≤ max (max (reflect r) (1 - reflect r))
      (max (reflect (r + 1 / 2)) (1 - reflect (r + 1 / 2))) := by
  obtain ⟨k, h1, h2, hr⟩ := exists_int_reflect_eq_abs r
  set u := r - 2 * (k : ℝ)
  have hr' : reflect r = |u| := hr
  have hr2 : reflect (r + 1 / 2) = reflect (u + 1 / 2) := by
    have : u + 1 / 2 = (r + 1 / 2) - 2 * (k : ℝ) := by ring
    rw [this, reflect_sub_two_mul_int]
  rw [hr', hr2]
  by_cases hu0 : 0 ≤ u
  · rw [abs_of_nonneg hu0]
    by_cases hu1 : u ≤ 1 / 2
    · rw [reflect_eq_of_mem_Icc (by linarith) (by linarith)]
      by_cases hu2 : u ≤ 1 / 4
      · exact le_trans (by linarith : (2 : ℝ) / 3 ≤ 1 - u) (le_trans (le_max_right _ _) (le_max_left _ _))
      · exact le_trans (by linarith : (2 : ℝ) / 3 ≤ u + 1 / 2) (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [reflect_eq_of_mem_Icc_one_two (by linarith) (by linarith)]
      by_cases hu2 : u ≤ 3 / 4
      · exact le_trans (by linarith : (2 : ℝ) / 3 ≤ 2 - (u + 1 / 2)) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (by linarith : (2 : ℝ) / 3 ≤ u) (le_trans (le_max_left _ _) (le_max_left _ _))
  · push Not at hu0
    rw [abs_of_neg hu0]
    by_cases hu1 : u ≤ -1 / 2
    · rw [← reflect_neg, reflect_eq_of_mem_Icc (by linarith) (by linarith)]
      by_cases hu2 : u ≤ -3 / 4
      · exact le_trans (by linarith : (2 : ℝ) / 3 ≤ -u) (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact le_trans (by linarith : (2 : ℝ) / 3 ≤ 1 - -(u + 1 / 2)) (le_trans (le_max_right _ _) (le_max_right _ _))
    · rw [reflect_eq_of_mem_Icc (by linarith) (by linarith)]
      by_cases hu2 : u ≤ -1 / 4
      · exact le_trans (by linarith : (2 : ℝ) / 3 ≤ 1 - (u + 1 / 2)) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (by linarith : (2 : ℝ) / 3 ≤ 1 - -u) (le_trans (le_max_right _ _) (le_max_left _ _))

lemma exists_reflect_diff_ge_two_thirds_pos {x₀ x₁ a b : ℝ} (ha : 0 < a) (hb : a < b) :
    ∃ t : ℝ, 0 ≤ t ∧ 2 / 3 ≤ |reflect (x₀ + t * a) - reflect (x₁ + t * b)| := by
  have hb_pos : 0 < b := lt_trans ha hb
  by_cases hirr : Irrational (b / a)
  · let v : Fin 2 → ℝ := ![a, b]
    have hv : ∀ c : Fin 2 → ℤ, (∑ i, (c i : ℝ) * v i) = 0 → ∀ i, c i = 0 := by
      intro c hc
      rw [Fin.sum_univ_two] at hc
      dsimp [v] at hc
      have hc1 : c 1 = 0 := by
        by_contra h1
        have h1' : (c 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
        have hba : b / a = -((c 0 : ℚ) / (c 1 : ℚ) : ℚ) := by
          push_cast
          field_simp [ne_of_gt ha, h1']
          linarith
        exact hirr ⟨-((c 0 : ℚ) / (c 1 : ℚ)), by rw [Rat.cast_neg, hba]⟩
      have hc0 : c 0 = 0 := by
        rw [hc1, Int.cast_zero, zero_mul, add_zero] at hc
        exact Int.cast_eq_zero.mp (mul_eq_zero.mp hc |>.resolve_right (ne_of_gt ha))
      intro i; fin_cases i <;> assumption
    let z : Fin 2 → AddCircle (2 : ℝ) := ![((-x₀ : ℝ) : AddCircle (2 : ℝ)), ((1 - x₁ : ℝ) : AddCircle (2 : ℝ))]
    obtain ⟨t, ht, hdist⟩ := kronecker_dense v hv z (by norm_num : (0 : ℝ) < 1 / 6)
    refine ⟨t, ht, ?_⟩
    have h0 : |reflect (x₀ + t * a) - 0| < 1 / 6 := by
      have hd := hdist 0
      dsimp [v, z] at hd
      refine abs_reflect_sub_lt_of_addCircle_dist_lt (le_refl 0) (by norm_num) ?_
      have heq : dist ((x₀ + t * a : ℝ) : AddCircle (2 : ℝ)) ((0 : ℝ) : AddCircle (2 : ℝ)) =
          dist ((t * a : ℝ) : AddCircle (2 : ℝ)) ((-x₀ : ℝ) : AddCircle (2 : ℝ)) := by
        simp only [dist_eq_norm, ← QuotientAddGroup.mk_sub]; congr 2; ring
      rw [heq]; exact hd
    have h1 : |reflect (x₁ + t * b) - 1| < 1 / 6 := by
      have hd := hdist 1
      dsimp [v, z] at hd
      refine abs_reflect_sub_lt_of_addCircle_dist_lt (by norm_num) (le_refl 1) ?_
      have heq : dist ((x₁ + t * b : ℝ) : AddCircle (2 : ℝ)) ((1 : ℝ) : AddCircle (2 : ℝ)) =
          dist ((t * b : ℝ) : AddCircle (2 : ℝ)) ((1 - x₁ : ℝ) : AddCircle (2 : ℝ)) := by
        simp only [dist_eq_norm, ← QuotientAddGroup.mk_sub]; congr 2; ring
      rw [heq]; exact hd
    rw [abs_lt] at h0 h1
    rw [le_abs]
    right; linarith
  · rw [Irrational, not_not] at hirr
    obtain ⟨r, hr⟩ := hirr
    have hr_gt : (1 : ℚ) < r := by
      have : (1 : ℝ) < (r : ℝ) := by
        rw [hr]; exact (one_lt_div ha).mpr hb
      exact_mod_cast this
    have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt
    set q : ℕ := r.num.natAbs
    set p : ℕ := r.den
    have hp_pos : 0 < p := r.pos
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
    have hq_eq : (q : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
    have hcop : Nat.Coprime q p := r.reduced
    have hba_eq : b / a = (q : ℝ) / (p : ℝ) := by
      rw [← hr, Rat.cast_def]
      congr 1
      exact_mod_cast hq_eq.symm
    have hpq : p < q := by
      have h1 : (1 : ℝ) < (q : ℝ) / (p : ℝ) := by
        rw [← hba_eq]; exact (one_lt_div ha).mpr hb
      have h2 : (p : ℝ) < (q : ℝ) := (one_lt_div (Nat.cast_pos.mpr hp_pos)).mp h1
      exact_mod_cast h2
    have hba_mul : b * (p : ℝ) = a * (q : ℝ) := by
      have := (div_eq_div_iff (ne_of_gt ha) (Nat.cast_ne_zero.mpr (ne_of_gt hp_pos))).mp hba_eq
      linarith
    by_cases hq3 : 3 ≤ q
    · obtain ⟨m₀, hm₀⟩ := exists_nat_gt (|x₁| / 2 + 1)
      have hm₀_ge : ∀ m : ℕ, 0 ≤ (2 * ((m₀ + m : ℕ) : ℝ) + 1 - x₁) / b := by
        intro m
        refine div_nonneg ?_ (le_of_lt hb_pos)
        have hle : x₁ ≤ |x₁| := le_abs_self x₁
        have : (m₀ : ℝ) ≤ ((m₀ + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m₀ m
        linarith
      set α : ℝ := x₀ + (2 * (m₀ : ℝ) + 1 - x₁) * ((p : ℝ) / (q : ℝ))
      set k : ℤ := round (α * (q : ℝ) / 2)
      have hk_dist : |α * (q : ℝ) / 2 - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have hq_pos : 0 < q := by omega
      have hcop' : Nat.Coprime p q := hcop.symm
      have : NeZero q := ⟨ne_of_gt hq_pos⟩
      let u : (ZMod q)ˣ := ZMod.unitOfCoprime p hcop'
      let m_zmod : ZMod q := (u⁻¹ : (ZMod q)ˣ) * (-k : ZMod q)
      set m : ℕ := m_zmod.val
      have hm_cong : ((p * m : ℕ) : ZMod q) = (-k : ZMod q) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        change (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) * (-k : ZMod q)) = (-k : ZMod q)
        rw [← mul_assoc, Units.mul_inv, one_mul]
      have hdvd : (q : ℤ) ∣ ((p * m : ℕ) : ℤ) + k := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have : ((p : ZMod q) * (m : ZMod q)) = (-k : ZMod q) := by
          simpa [Nat.cast_mul] using hm_cong
        rw [this, neg_add_cancel]
      obtain ⟨r₀, hr₀⟩ := hdvd
      set t : ℝ := (2 * ((m₀ + m : ℕ) : ℝ) + 1 - x₁) / b
      refine ⟨t, hm₀_ge m, ?_⟩
      have h1_val : x₁ + t * b = 2 * ((m₀ + m : ℕ) : ℝ) + 1 := by
        dsimp [t]; field_simp [ne_of_gt hb_pos]; ring
      have href1 : reflect (x₁ + t * b) = 1 := by
        rw [h1_val]
        have : 2 * ((m₀ + m : ℕ) : ℝ) + 1 = 1 + 2 * (((m₀ + m : ℕ) : ℤ) : ℝ) := by push_cast; ring
        rw [this, reflect_add_two_mul_int, reflect_eq_of_mem_Icc (by norm_num) (le_refl 1)]
      have h0_val : x₀ + t * a = α + 2 * ((p * m : ℕ) : ℝ) / (q : ℝ) := by
        have hab_eq : a / b = (p : ℝ) / (q : ℝ) := by
          rw [div_eq_div_iff (ne_of_gt hb_pos) (Nat.cast_ne_zero.mpr (ne_of_gt hq_pos))]
          linarith
        have ht_a : t * a = (2 * ((m₀ + m : ℕ) : ℝ) + 1 - x₁) * ((p : ℝ) / (q : ℝ)) := by
          dsimp [t]; rw [div_mul_eq_mul_div, mul_div_assoc, hab_eq]
        rw [ht_a]
        dsimp [α]
        push_cast
        ring
      have h0_diff : x₀ + t * a - 2 * (r₀ : ℝ) = α - 2 * (k : ℝ) / (q : ℝ) := by
        rw [h0_val]
        have hr₀R : ((p * m : ℕ) : ℝ) + (k : ℝ) = (q : ℝ) * (r₀ : ℝ) := by exact_mod_cast hr₀
        have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq_pos)
        field_simp [hqR]
        linarith
      have href0 : reflect (x₀ + t * a) ≤ 1 / (q : ℝ) := by
        calc reflect (x₀ + t * a) ≤ |x₀ + t * a - 2 * (r₀ : ℝ)| := reflect_le_abs_sub_two_mul _ r₀
          _ = |α - 2 * (k : ℝ) / (q : ℝ)| := by rw [h0_diff]
          _ = (2 / (q : ℝ)) * |α * (q : ℝ) / 2 - (k : ℝ)| := by
              have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
              rw [← abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hqR), ← abs_mul]
              congr 1; field_simp [ne_of_gt hqR]
          _ ≤ (2 / (q : ℝ)) * (1 / 2) := by
              gcongr
          _ = 1 / (q : ℝ) := by
              have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq_pos)
              field_simp [hqR]
      have hq3R : (1 : ℝ) / (q : ℝ) ≤ 1 / 3 := by
        have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        exact one_div_le_one_div_of_le (by norm_num) this
      rw [href1, le_abs]
      right; linarith
    · have hq2 : q = 2 := by omega
      have hp1 : p = 1 := by omega
      have hb2a : b = 2 * a := by
        rw [hq2, hp1] at hba_mul
        norm_num at hba_mul
        linarith
      obtain ⟨m, hm⟩ := exists_nat_gt (|x₁| / 2 + 1)
      have hge0 : ∀ j : ℕ, 0 ≤ (((2 * m + j : ℕ) : ℝ) - x₁) / (2 * a) := by
        intro j
        refine div_nonneg ?_ (by linarith)
        have : x₁ ≤ |x₁| := le_abs_self x₁
        have : (2 * m : ℝ) ≤ ((2 * m + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right (2 * m) j
        linarith
      set r : ℝ := x₀ + (m : ℝ) - x₁ / 2
      have hmax := reflect_quarter_max r
      have hcase : ∀ j : ℕ, ∃ t : ℝ, 0 ≤ t ∧
          x₁ + t * b = ((2 * m + j : ℕ) : ℝ) ∧
          x₀ + t * a = r + (j : ℝ) / 2 := by
        intro j
        refine ⟨(((2 * m + j : ℕ) : ℝ) - x₁) / (2 * a), hge0 j, ?_, ?_⟩
        · rw [hb2a]; field_simp [ne_of_gt ha]; ring
        · dsimp [r]; push_cast; field_simp [ne_of_gt ha]; ring
      rcases le_max_iff.mp hmax with hleft | hright
      · rcases le_max_iff.mp hleft with h0 | h2
        · obtain ⟨t, ht, h1, h0'⟩ := hcase 0
          refine ⟨t, ht, ?_⟩
          rw [h1, h0']
          have href1 : reflect (((2 * m + 0 : ℕ) : ℝ)) = 0 := by
            rw [reflect_eq_zero_iff]; refine ⟨m, ?_⟩; push_cast; ring
          rw [href1, sub_zero, abs_of_nonneg (reflect_nonneg _)]
          simpa using h0
        · obtain ⟨t, ht, h1, h0'⟩ := hcase 2
          refine ⟨t, ht, ?_⟩
          rw [h1, h0']
          have href1 : reflect (((2 * m + 2 : ℕ) : ℝ)) = 0 := by
            rw [reflect_eq_zero_iff]; refine ⟨m + 1, ?_⟩; push_cast; ring
          have href0 : reflect (r + (2 : ℕ) / 2) = 1 - reflect r := by
            norm_num; exact reflect_add_one r
          rw [href1, href0, sub_zero, abs_of_nonneg (by linarith [reflect_le_one r])]
          exact h2
      · rcases le_max_iff.mp hright with h1 | h3
        · obtain ⟨t, ht, h1', h0'⟩ := hcase 3
          refine ⟨t, ht, ?_⟩
          rw [h1', h0']
          have href1 : reflect (((2 * m + 3 : ℕ) : ℝ)) = 1 := by
            have : ((2 * m + 3 : ℕ) : ℝ) = 1 + 2 * ((m + 1 : ℤ) : ℝ) := by push_cast; ring
            rw [this, reflect_add_two_mul_int, reflect_eq_of_mem_Icc (by norm_num) (le_refl 1)]
          have href0 : reflect (r + (3 : ℕ) / 2) = 1 - reflect (r + 1 / 2) := by
            have : r + ((3 : ℕ) : ℝ) / 2 = (r + 1 / 2) + 1 := by norm_num; ring
            rw [this, reflect_add_one]
          rw [href1, href0]
          have : 1 - reflect (r + 1 / 2) - 1 = -reflect (r + 1 / 2) := by ring
          rw [this, abs_neg, abs_of_nonneg (reflect_nonneg _)]
          exact h1
        · obtain ⟨t, ht, h1', h0'⟩ := hcase 1
          refine ⟨t, ht, ?_⟩
          rw [h1', h0']
          have href1 : reflect (((2 * m + 1 : ℕ) : ℝ)) = 1 := by
            have : ((2 * m + 1 : ℕ) : ℝ) = 1 + 2 * ((m : ℤ) : ℝ) := by push_cast; ring
            rw [this, reflect_add_two_mul_int, reflect_eq_of_mem_Icc (by norm_num) (le_refl 1)]
          rw [href1, Nat.cast_one, le_abs]
          right; linarith

lemma exists_reflect_diff_ge_two_thirds {x₀ x₁ a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : |a| ≠ |b|) :
    ∃ t : ℝ, 0 ≤ t ∧ 2 / 3 ≤ |reflect (x₀ + t * a) - reflect (x₁ + t * b)| := by
  have hsign : ∀ x v : ℝ, ∃ x' : ℝ, ∀ t : ℝ, reflect (x + t * v) = reflect (x' + t * |v|) := by
    intro x v
    by_cases hv : 0 ≤ v
    · exact ⟨x, fun t => by rw [abs_of_nonneg hv]⟩
    · push Not at hv
      refine ⟨-x, fun t => ?_⟩
      rw [abs_of_neg hv, ← reflect_neg]
      congr 1; ring
  obtain ⟨x₀', hx₀'⟩ := hsign x₀ a
  obtain ⟨x₁', hx₁'⟩ := hsign x₁ b
  simp_rw [hx₀', hx₁']
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact exists_reflect_diff_ge_two_thirds_pos (abs_pos.mpr ha) hlt
  · obtain ⟨t, ht, hdiff⟩ := exists_reflect_diff_ge_two_thirds_pos (abs_pos.mpr hb) hgt
    rw [abs_sub_comm] at hdiff
    exact ⟨t, ht, hdiff⟩

lemma conjunct3 :
    ∀ (x v : Configuration 2 2), x ∈ unitCube 2 2 →
      MeetsSpeedAndAngleConditions v → ∃ t : ℝ, 0 ≤ t ∧
        2 / 3 ≤ separation (position x v t 0) (position x v t 1) := by
  intro x v _ ⟨hspd, _, hirr⟩
  have hne0 : ∀ i j, v i j ≠ 0 := by
    intro i j h0
    have h := hirr i j
    unfold axisAngle at h
    rw [h0, zero_div, Real.arccos_zero] at h
    have heq : Real.pi / 2 / Real.pi = ((1 / 2 : ℚ) : ℝ) := by
      push_cast; field_simp [Real.pi_ne_zero]
    rw [heq] at h
    exact h ⟨1 / 2, rfl⟩
  have hex : ∃ j : Fin 2, |v 0 j| ≠ |v 1 j| := by
    by_contra h
    push Not at h
    have hsep : separation (v 0) 0 = separation (v 1) 0 := by
      unfold separation
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.zero_apply, sub_zero]
      rw [← sq_abs (v 0 j), ← sq_abs (v 1 j), h j]
    have h01 : (0 : Fin 2) = 1 := hspd hsep
    exact absurd h01 (by decide)
  obtain ⟨j, hj⟩ := hex
  obtain ⟨t, ht, hdiff⟩ := exists_reflect_diff_ge_two_thirds (hne0 0 j) (hne0 1 j) hj
  refine ⟨t, ht, ?_⟩
  calc (2 : ℝ) / 3 ≤ |position x v t 0 j - position x v t 1 j| := hdiff
    _ = Real.sqrt ((position x v t 0 j - position x v t 1 j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ separation (position x v t 0) (position x v t 1) := by
        unfold separation
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (f := fun k => (position x v t 0 k - position x v t 1 k) ^ 2)
            (fun k _ => sq_nonneg _) (Finset.mem_univ j))

/-! ### Part 6: Conjunct 4 -/

noncomputable def chebPoly : ℕ → ℤ[X]
  | 0 => 2
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * chebPoly (n + 1) - chebPoly n

lemma chebPoly_eval_two_cos (n : ℕ) (φ : ℝ) :
    Polynomial.aeval (2 * Real.cos φ) (chebPoly n) = 2 * Real.cos (n * φ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [chebPoly, map_ofNat]
    | 1 => simp [chebPoly]
    | m + 2 =>
      simp only [chebPoly, map_sub, map_mul, Polynomial.aeval_X]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have h1 : ((m + 2 : ℕ) : ℝ) * φ = ((m + 1 : ℕ) : ℝ) * φ + φ := by push_cast; ring
      have h2 : (m : ℝ) * φ = ((m + 1 : ℕ) : ℝ) * φ - φ := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring

lemma chebPoly_monic_and_degree : ∀ n : ℕ, 1 ≤ n →
    (chebPoly n).Monic ∧ (chebPoly n).natDegree = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
    | 2 =>
      have h2 : chebPoly 2 = Polynomial.X ^ 2 - 2 := by
        simp [chebPoly, pow_two]
      rw [h2]
      have hmon : (Polynomial.X ^ 2 - (2 : ℤ[X])).Monic := by
        refine Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2) ?_
        have hdeg2 : (2 : ℤ[X]).degree ≤ 0 := Polynomial.degree_C_le
        have hdegX : (Polynomial.X ^ 2 : ℤ[X]).degree = 2 := Polynomial.degree_X_pow 2
        rw [hdegX]
        exact lt_of_le_of_lt hdeg2 (by decide)
      have hdeg : (Polynomial.X ^ 2 - (2 : ℤ[X])).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · simp
      exact ⟨hmon, hdeg⟩
    | m + 3 =>
      obtain ⟨hmon1, hdeg1⟩ := ih (m + 2) (by omega) (by omega)
      obtain ⟨hmon0, hdeg0⟩ := ih (m + 1) (by omega) (by omega)
      have hXm : (Polynomial.X * chebPoly (m + 2)).Monic :=
        Polynomial.monic_X.mul hmon1
      have hXdeg : (Polynomial.X * chebPoly (m + 2)).natDegree = m + 3 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hmon1.ne_zero,
          Polynomial.natDegree_X, hdeg1]
        omega
      have hlt_deg : (chebPoly (m + 1)).degree < (Polynomial.X * chebPoly (m + 2)).degree := by
        rw [Polynomial.degree_eq_natDegree hmon0.ne_zero,
          Polynomial.degree_eq_natDegree hXm.ne_zero, hdeg0, hXdeg]
        exact_mod_cast (by omega : m + 1 < m + 3)
      refine ⟨hXm.sub_of_left hlt_deg, ?_⟩
      change (Polynomial.X * chebPoly (m + 2) - chebPoly (m + 1)).natDegree = m + 3
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact hXdeg
      · rw [hdeg0, hXdeg]; omega

lemma irrational_arccos_div_pi_of_cos_sq {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1)
    {p : ℤ} {q : ℕ} (hq : 1 < q) (hcop : IsCoprime (2 * p) (q : ℤ))
    (hcos2 : 2 * u ^ 2 - 1 = (p : ℝ) / (q : ℝ)) :
    Irrational (Real.arccos u / Real.pi) := by
  intro ⟨r, hr⟩
  set θ : ℝ := Real.arccos u
  have hcosθ : Real.cos θ = u := Real.cos_arccos hu1 hu2
  have hcos2θ : 2 * Real.cos (2 * θ) = (2 * p : ℝ) / (q : ℝ) := by
    rw [Real.cos_two_mul, hcosθ, hcos2]
    ring
  set b : ℕ := r.den
  have hb_pos : 0 < b := r.pos
  have h2bθ : (b : ℝ) * (2 * θ) = (2 * r.num : ℤ) * Real.pi := by
    have hr' : θ / Real.pi = (r.num : ℝ) / (b : ℝ) := by
      rw [← hr, Rat.cast_def]
    have hθ : θ = ((r.num : ℝ) / (b : ℝ)) * Real.pi := by
      have := (div_eq_iff Real.pi_ne_zero).mp hr'
      exact this
    rw [hθ]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hb_pos)]
  have hcos_b : Real.cos ((b : ℝ) * (2 * θ)) = 1 := by
    rw [h2bθ, Real.cos_int_mul_pi]
    have heven : Even (2 * r.num) := ⟨r.num, by ring⟩
    simp [heven.neg_one_zpow]
  let f : ℤ[X] := chebPoly b - 2
  have hmon_b := (chebPoly_monic_and_degree b hb_pos).1
  have hdeg_b := (chebPoly_monic_and_degree b hb_pos).2
  have hf_mon : f.Monic := by
    refine hmon_b.sub_of_left ?_
    have h1 : (2 : ℤ[X]).degree ≤ 0 := Polynomial.degree_C_le
    have h2 : (chebPoly b).degree = (b : ℕ) := by
      rw [Polynomial.degree_eq_natDegree hmon_b.ne_zero, hdeg_b]
    rw [h2]
    have : (0 : WithBot ℕ) < (b : WithBot ℕ) := by exact_mod_cast hb_pos
    exact lt_of_le_of_lt h1 this
  let α : ℚ := (2 * p : ℚ) / (q : ℚ)
  have hα_root : Polynomial.aeval α f = 0 := by
    have hreal : Polynomial.aeval (α : ℝ) f = 0 := by
      have hαR : (α : ℝ) = 2 * Real.cos (2 * θ) := by
        dsimp [α]; push_cast; exact hcos2θ.symm
      rw [hαR]
      simp only [f, map_sub, map_ofNat]
      rw [chebPoly_eval_two_cos b (2 * θ), hcos_b]
      norm_num
    have hmap : (Polynomial.aeval α f : ℝ) = Polynomial.aeval (α : ℝ) f := by
      change algebraMap ℚ ℝ (Polynomial.aeval α f) = Polynomial.aeval (algebraMap ℚ ℝ α) f
      exact (Polynomial.aeval_algebraMap_apply ℝ α f).symm
    exact Rat.cast_eq_zero.mp (hmap.trans hreal)
  obtain ⟨z, hz, _⟩ := exists_integer_of_is_root_of_monic hf_mon hα_root
  have hqz : (q : ℤ) * z = 2 * p := by
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (2 * p : ℚ) / (q : ℚ) = (z : ℚ) := by simpa [α] using hz
    have h2 : (2 * p : ℚ) = (z : ℚ) * (q : ℚ) := (div_eq_iff hq0).mp h1
    have h3 : ((q : ℤ) * z : ℚ) = (2 * p : ℚ) := by push_cast; linarith
    exact_mod_cast h3
  have hdvd : (q : ℤ) ∣ 2 * p := ⟨z, hqz.symm⟩
  have hunit : IsUnit (q : ℤ) := hcop.symm.isUnit_of_dvd hdvd
  rw [Int.isUnit_iff] at hunit
  omega

lemma exampleVelocity_sep0 : separation (exampleVelocity 0) 0 = Real.sqrt 5 := by
  unfold separation exampleVelocity
  rw [Fin.sum_univ_two]
  norm_num

lemma exampleVelocity_sep1 : separation (exampleVelocity 1) 0 = Real.sqrt 37 := by
  unfold separation exampleVelocity
  rw [Fin.sum_univ_two]
  norm_num

lemma meetsSpeedAndAngleConditions_exampleVelocity :
    MeetsSpeedAndAngleConditions exampleVelocity := by
  have h5_ge : (2 : ℝ) ≤ Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have h37_ge : (6 : ℝ) ≤ Real.sqrt 37 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 37), Real.sqrt_nonneg 37]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · change separation (exampleVelocity 0) 0 = separation (exampleVelocity 1) 0 at hij
      rw [exampleVelocity_sep0, exampleVelocity_sep1] at hij
      have : (5 : ℝ) = 37 := by
        have := congr_arg (· ^ 2) hij
        simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
               Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 37)] using this
      norm_num at this
    · change separation (exampleVelocity 1) 0 = separation (exampleVelocity 0) 0 at hij
      rw [exampleVelocity_sep0, exampleVelocity_sep1] at hij
      have : (37 : ℝ) = 5 := by
        have := congr_arg (· ^ 2) hij
        simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
               Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 37)] using this
      norm_num at this
    · rfl
  · intro p q hpq
    have hcos : ∀ i j, Real.cos (axisAngle exampleVelocity i j) =
        exampleVelocity i j / separation (exampleVelocity i) 0 := by
      intro i j
      unfold axisAngle
      refine Real.cos_arccos ?_ ?_
      · fin_cases i <;> fin_cases j
        · change (-1 : ℝ) ≤ exampleVelocity 0 0 / separation (exampleVelocity 0) 0
          rw [exampleVelocity_sep0]; simp only [exampleVelocity]; norm_num
          have : (0 : ℝ) ≤ (Real.sqrt 5)⁻¹ := by positivity
          linarith
        · change (-1 : ℝ) ≤ exampleVelocity 0 1 / separation (exampleVelocity 0) 0
          rw [exampleVelocity_sep0]; simp only [exampleVelocity]; norm_num
          have : (0 : ℝ) ≤ 2 / Real.sqrt 5 := by positivity
          linarith
        · change (-1 : ℝ) ≤ exampleVelocity 1 0 / separation (exampleVelocity 1) 0
          rw [exampleVelocity_sep1]; simp only [exampleVelocity]; norm_num
          have : (0 : ℝ) ≤ (Real.sqrt 37)⁻¹ := by positivity
          linarith
        · change (-1 : ℝ) ≤ exampleVelocity 1 1 / separation (exampleVelocity 1) 0
          rw [exampleVelocity_sep1]; simp only [exampleVelocity]; norm_num
          have : (0 : ℝ) ≤ 6 / Real.sqrt 37 := by positivity
          linarith
      · fin_cases i <;> fin_cases j
        · change exampleVelocity 0 0 / separation (exampleVelocity 0) 0 ≤ 1
          rw [exampleVelocity_sep0]; simp only [exampleVelocity]; norm_num
          exact inv_le_one_of_one_le₀ (by linarith)
        · change exampleVelocity 0 1 / separation (exampleVelocity 0) 0 ≤ 1
          rw [exampleVelocity_sep0]; simp only [exampleVelocity]; norm_num
          exact div_le_one_of_le₀ h5_ge (Real.sqrt_nonneg 5)
        · change exampleVelocity 1 0 / separation (exampleVelocity 1) 0 ≤ 1
          rw [exampleVelocity_sep1]; simp only [exampleVelocity]; norm_num
          exact inv_le_one_of_one_le₀ (by linarith)
        · change exampleVelocity 1 1 / separation (exampleVelocity 1) 0 ≤ 1
          rw [exampleVelocity_sep1]; simp only [exampleVelocity]; norm_num
          exact div_le_one_of_le₀ h37_ge (Real.sqrt_nonneg 37)
    have hsq := congr_arg (fun t => (Real.cos t) ^ 2) hpq
    dsimp only at hsq
    rw [hcos, hcos] at hsq
    rcases p with ⟨i₁, j₁⟩
    rcases q with ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      try rfl
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, exampleVelocity, exampleVelocity_sep0,
        exampleVelocity_sep1, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 37)] at hsq
      norm_num at hsq
  · intro i j
    fin_cases i <;> fin_cases j
    · change Irrational (axisAngle exampleVelocity 0 0 / Real.pi)
      unfold axisAngle
      rw [exampleVelocity_sep0]; simp only [exampleVelocity]; norm_num
      refine irrational_arccos_div_pi_of_cos_sq
        (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity))
        (inv_le_one_of_one_le₀ (by linarith))
        (p := -3) (q := 5) (by norm_num) (by decide) ?_
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    · change Irrational (axisAngle exampleVelocity 0 1 / Real.pi)
      unfold axisAngle
      rw [exampleVelocity_sep0]; simp only [exampleVelocity]; norm_num
      refine irrational_arccos_div_pi_of_cos_sq
        (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity))
        (div_le_one_of_le₀ h5_ge (Real.sqrt_nonneg 5))
        (p := 3) (q := 5) (by norm_num) (by decide) ?_
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    · change Irrational (axisAngle exampleVelocity 1 0 / Real.pi)
      unfold axisAngle
      rw [exampleVelocity_sep1]; simp only [exampleVelocity]; norm_num
      refine irrational_arccos_div_pi_of_cos_sq
        (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity))
        (inv_le_one_of_one_le₀ (by linarith))
        (p := -35) (q := 37) (by norm_num) (by decide) ?_
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 37)]; norm_num
    · change Irrational (axisAngle exampleVelocity 1 1 / Real.pi)
      unfold axisAngle
      rw [exampleVelocity_sep1]; simp only [exampleVelocity]; norm_num
      refine irrational_arccos_div_pi_of_cos_sq
        (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity))
        (div_le_one_of_le₀ h37_ge (Real.sqrt_nonneg 37))
        (p := 35) (q := 37) (by norm_num) (by decide) ?_
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 37)]; norm_num

lemma volume_box_pos (a b : Configuration 2 2) (hab : ∀ i j, a i j < b i j) :
    0 < volume {x : Configuration 2 2 | ∀ i j, x i j ∈ Set.Ioo (a i j) (b i j)} := by
  have heq : {x : Configuration 2 2 | ∀ i j, x i j ∈ Set.Ioo (a i j) (b i j)} =
      Set.univ.pi (fun i => Set.univ.pi (fun j => Set.Ioo (a i j) (b i j))) := by
    ext x; simp
  rw [heq, MeasureTheory.volume_pi, Measure.pi_pi]
  rw [pos_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  rw [MeasureTheory.volume_pi, Measure.pi_pi]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  rw [Real.volume_Ioo]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i j)))

lemma sep_le_sum_abs (a b : Fin 2 → ℝ) :
    separation a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  unfold separation
  rw [Fin.sum_univ_two]
  have hnonneg : 0 ≤ |a 0 - b 0| + |a 1 - b 1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  calc Real.sqrt ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2)
      ≤ Real.sqrt ((|a 0 - b 0| + |a 1 - b 1|) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        nlinarith [sq_abs (a 0 - b 0), sq_abs (a 1 - b 1), abs_nonneg (a 0 - b 0), abs_nonneg (a 1 - b 1)]
    _ = |a 0 - b 0| + |a 1 - b 1| := Real.sqrt_sq hnonneg

lemma conjunct4b :
    ∀ ε : ℝ, 0 < ε → 0 < volume {x : Configuration 2 2 | x ∈ unitCube 2 2 ∧
      CollisionFree x exampleVelocity ∧ ∀ t : ℝ, 0 ≤ t →
        separation (position x exampleVelocity t 0) (position x exampleVelocity t 1) <
          2 / 3 + ε} := by
  intro ε hε
  set δ : ℝ := min (ε / 10) (1 / 100)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 100 := min_le_right _ _
  have hδε : δ ≤ ε / 10 := min_le_left _ _
  let a : Configuration 2 2 := ![![1 / 4 - δ, 1 / 6 - δ], ![1 / 4, 1 / 2 - δ]]
  let b : Configuration 2 2 := ![![1 / 4, 1 / 6 + δ], ![1 / 4 + δ, 1 / 2 + δ]]
  have hab : ∀ i j, a i j < b i j := by
    intro i j; fin_cases i <;> fin_cases j <;> dsimp [a, b] <;> linarith
  refine lt_of_lt_of_le (volume_box_pos a b hab) (measure_mono ?_)
  intro x hx
  have h00 := hx 0 0; have h01 := hx 0 1; have h10 := hx 1 0; have h11 := hx 1 1
  dsimp [a, b] at h00 h01 h10 h11
  rw [Set.mem_Ioo] at h00 h01 h10 h11
  obtain ⟨h00l, h00r⟩ := h00; obtain ⟨h01l, h01r⟩ := h01
  obtain ⟨h10l, h10r⟩ := h10; obtain ⟨h11l, h11r⟩ := h11
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · change 0 ≤ x 0 0 ∧ x 0 0 ≤ 1; exact ⟨by linarith, by linarith⟩
    · change 0 ≤ x 0 1 ∧ x 0 1 ≤ 1; exact ⟨by linarith, by linarith⟩
    · change 0 ≤ x 1 0 ∧ x 1 0 ≤ 1; exact ⟨by linarith, by linarith⟩
    · change 0 ≤ x 1 1 ∧ x 1 1 ≤ 1; exact ⟨by linarith, by linarith⟩
  · intro t _ i j hij hcol
    have hcol0 : position x exampleVelocity t 0 0 = position x exampleVelocity t 1 0 := by
      have := congr_fun hcol 0
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact this
      · exact this.symm
      · exact absurd rfl hij
    have hcol1 : position x exampleVelocity t 0 1 = position x exampleVelocity t 1 1 := by
      have := congr_fun hcol 1
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact this
      · exact this.symm
      · exact absurd rfl hij
    simp only [position, exampleVelocity] at hcol0 hcol1
    norm_num at hcol0 hcol1
    have h0diff : |reflect (x 0 0 + t) - reflect (x 1 0 + t)| ≤ 0 := by
      rw [hcol0, sub_self, abs_zero]
    rcases reflect_sub_le_imp h0diff with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk0 : x 0 0 - x 1 0 = 2 * (k : ℝ) := by
        have := abs_nonpos_iff.mp hk; linarith
      have hneg : -2 < 2 * (k : ℝ) := by linarith
      have hpos : 2 * (k : ℝ) < 0 := by linarith
      have hk_gt : (-1 : ℤ) < k := by
        have : (-1 : ℝ) < (k : ℝ) := by linarith
        exact_mod_cast this
      have hk_lt : k < (0 : ℤ) := by
        have : (k : ℝ) < (0 : ℝ) := by linarith
        exact_mod_cast this
      omega
    · have hk0 : x 0 0 + x 1 0 + 2 * t = 2 * (k : ℝ) := by
        have := abs_nonpos_iff.mp hk; linarith
      have ht2 : 2 * t = 2 * (k : ℝ) - (x 0 0 + x 1 0) := by linarith
      have hy0 : reflect (x 0 1 + t * 2) = reflect (x 0 1 - x 0 0 - x 1 0) := by
        have : x 0 1 + t * 2 = (x 0 1 - x 0 0 - x 1 0) + 2 * (k : ℝ) := by linarith
        rw [this, reflect_add_two_mul_int]
      have hy1 : reflect (x 1 1 + t * 6) = reflect (x 1 1 - 3 * (x 0 0 + x 1 0)) := by
        have : x 1 1 + t * 6 = (x 1 1 - 3 * (x 0 0 + x 1 0)) + 2 * ((3 * k : ℤ) : ℝ) := by
          push_cast; linarith
        rw [this, reflect_add_two_mul_int]
      rw [hy0, hy1] at hcol1
      have hval0 : reflect (x 0 1 - x 0 0 - x 1 0) < 1 / 2 := by
        rw [reflect_eq_abs_of_mem_Icc (by linarith) (by linarith)]
        rw [abs_lt]; constructor <;> linarith
      have hval1 : 1 / 2 < reflect (x 1 1 - 3 * (x 0 0 + x 1 0)) := by
        have hlip := reflect_lipschitz (x 1 1 - 3 * (x 0 0 + x 1 0)) (-1)
        have hrefm1 : reflect (-1) = 1 := by
          rw [reflect_neg, reflect_eq_of_mem_Icc (by norm_num) (le_refl 1)]
        rw [hrefm1] at hlip
        have hdist : |(x 1 1 - 3 * (x 0 0 + x 1 0)) - (-1)| ≤ 4 * δ := by
          rw [abs_le]; constructor <;> linarith
        rw [abs_le] at hlip
        linarith
      linarith
  · intro t _
    calc separation (position x exampleVelocity t 0) (position x exampleVelocity t 1)
        ≤ |position x exampleVelocity t 0 0 - position x exampleVelocity t 1 0| +
          |position x exampleVelocity t 0 1 - position x exampleVelocity t 1 1| :=
          sep_le_sum_abs _ _
      _ < 2 / 3 + ε := by
          simp only [position, exampleVelocity]
          norm_num
          have hx_diff : |reflect (x 0 0 + t) - reflect (x 1 0 + t)| ≤ 2 * δ := by
            calc |reflect (x 0 0 + t) - reflect (x 1 0 + t)|
                ≤ |(x 0 0 + t) - (x 1 0 + t)| := reflect_lipschitz _ _
              _ = |x 0 0 - x 1 0| := by ring_nf
              _ ≤ 2 * δ := by rw [abs_le]; constructor <;> linarith
          have hy_diff : |reflect (x 0 1 + t * 2) - reflect (x 1 1 + t * 6)| ≤ 2 / 3 + 4 * δ := by
            have h3 : |reflect (x 0 1 + t * 2) - reflect (3 * (x 0 1 + t * 2))| ≤ 2 / 3 :=
              reflect_three_sub_le (x 0 1 + t * 2)
            have hlip : |reflect (3 * (x 0 1 + t * 2)) - reflect (x 1 1 + t * 6)| ≤ 4 * δ := by
              calc |reflect (3 * (x 0 1 + t * 2)) - reflect (x 1 1 + t * 6)|
                  ≤ |3 * (x 0 1 + t * 2) - (x 1 1 + t * 6)| := reflect_lipschitz _ _
                _ = |3 * x 0 1 - x 1 1| := by ring_nf
                _ ≤ 4 * δ := by rw [abs_le]; constructor <;> linarith
            calc |reflect (x 0 1 + t * 2) - reflect (x 1 1 + t * 6)|
                ≤ |reflect (x 0 1 + t * 2) - reflect (3 * (x 0 1 + t * 2))| +
                  |reflect (3 * (x 0 1 + t * 2)) - reflect (x 1 1 + t * 6)| := abs_sub_le _ _ _
              _ ≤ 2 / 3 + 4 * δ := add_le_add h3 hlip
          linarith

lemma conjunct4c :
    0 < volume {x : Configuration 2 2 | x ∈ unitCube 2 2 ∧
      CollisionFree x exampleVelocity ∧ ∀ t : ℝ, 0 ≤ t →
        ¬ FitsInSubcube (position x exampleVelocity t) (1 / 20)} := by
  let δ : ℝ := 1 / 100
  let a : Configuration 2 2 := ![![1 / 4 - δ, 1 / 10], ![3 / 4 - δ, 9 / 10 - δ]]
  let b : Configuration 2 2 := ![![1 / 4 + δ, 1 / 10 + δ], ![3 / 4 + δ, 9 / 10]]
  have hab : ∀ i j, a i j < b i j := by
    intro i j; fin_cases i <;> fin_cases j <;> dsimp [a, b, δ] <;> norm_num
  refine lt_of_lt_of_le (volume_box_pos a b hab) (measure_mono ?_)
  intro x hx
  have h00 := hx 0 0; have h01 := hx 0 1; have h10 := hx 1 0; have h11 := hx 1 1
  dsimp [a, b, δ] at h00 h01 h10 h11
  rw [Set.mem_Ioo] at h00 h01 h10 h11
  obtain ⟨h00l, h00r⟩ := h00; obtain ⟨h01l, h01r⟩ := h01
  obtain ⟨h10l, h10r⟩ := h10; obtain ⟨h11l, h11r⟩ := h11
  have hnot_close : ∀ t : ℝ, 0 ≤ t →
      1 / 20 < |position x exampleVelocity t 0 0 - position x exampleVelocity t 1 0| ∨
      1 / 20 < |position x exampleVelocity t 0 1 - position x exampleVelocity t 1 1| := by
    intro t _
    by_contra h
    push Not at h
    obtain ⟨hx_le, hy_le⟩ := h
    simp only [position, exampleVelocity] at hx_le hy_le
    norm_num at hx_le hy_le
    rcases reflect_sub_le_imp hx_le with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [abs_le] at hk
      have hlo : -2 < 2 * (k : ℝ) := by linarith
      have hhi : 2 * (k : ℝ) < 0 := by linarith
      have hk1 : (-1 : ℤ) < k := by
        have : (-1 : ℝ) < (k : ℝ) := by linarith
        exact_mod_cast this
      have hk2 : k < (0 : ℤ) := by
        have : (k : ℝ) < (0 : ℝ) := by linarith
        exact_mod_cast this
      omega
    · set e : ℝ := (x 0 0 + t) + (x 1 0 + t) - 2 * (k : ℝ)
      have he : |e| ≤ 1 / 20 := hk
      have h2t : 2 * t = 2 * (k : ℝ) - (x 0 0 + x 1 0) + e := by dsimp [e]; linarith
      have hy0_lip : |reflect (x 0 1 + t * 2) - reflect (x 0 1 - x 0 0 - x 1 0)| ≤ 1 / 20 := by
        have hper : reflect (x 0 1 + t * 2) = reflect ((x 0 1 - x 0 0 - x 1 0) + e) := by
          have : x 0 1 + t * 2 = ((x 0 1 - x 0 0 - x 1 0) + e) + 2 * (k : ℝ) := by linarith
          rw [this, reflect_add_two_mul_int]
        rw [hper]
        calc |reflect ((x 0 1 - x 0 0 - x 1 0) + e) - reflect (x 0 1 - x 0 0 - x 1 0)|
            ≤ |((x 0 1 - x 0 0 - x 1 0) + e) - (x 0 1 - x 0 0 - x 1 0)| := reflect_lipschitz _ _
          _ = |e| := by ring_nf
          _ ≤ 1 / 20 := he
      have hy1_lip : |reflect (x 1 1 + t * 6) - reflect (x 1 1 - 3 * (x 0 0 + x 1 0))| ≤ 3 / 20 := by
        have hper : reflect (x 1 1 + t * 6) = reflect ((x 1 1 - 3 * (x 0 0 + x 1 0)) + 3 * e) := by
          have : x 1 1 + t * 6 = ((x 1 1 - 3 * (x 0 0 + x 1 0)) + 3 * e) + 2 * ((3 * k : ℤ) : ℝ) := by
            push_cast; linarith
          rw [this, reflect_add_two_mul_int]
        rw [hper]
        calc |reflect ((x 1 1 - 3 * (x 0 0 + x 1 0)) + 3 * e) - reflect (x 1 1 - 3 * (x 0 0 + x 1 0))|
            ≤ |((x 1 1 - 3 * (x 0 0 + x 1 0)) + 3 * e) - (x 1 1 - 3 * (x 0 0 + x 1 0))| :=
              reflect_lipschitz _ _
          _ = 3 * |e| := by
              have : (x 1 1 - 3 * (x 0 0 + x 1 0)) + 3 * e - (x 1 1 - 3 * (x 0 0 + x 1 0)) = 3 * e := by ring
              rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          _ ≤ 3 / 20 := by linarith
      have hy0_val : 4 / 5 < reflect (x 0 1 - x 0 0 - x 1 0) := by
        rw [reflect_eq_abs_of_mem_Icc (by linarith) (by linarith)]
        rw [abs_of_neg (by linarith)]
        linarith
      have hy1_val : reflect (x 1 1 - 3 * (x 0 0 + x 1 0)) < 1 / 5 := by
        have hshift : reflect (x 1 1 - 3 * (x 0 0 + x 1 0)) =
            reflect (x 1 1 - 3 * (x 0 0 + x 1 0) + 2 * (1 : ℤ)) :=
          (reflect_add_two_mul_int _ 1).symm
        rw [hshift]
        push_cast
        rw [reflect_eq_abs_of_mem_Icc (by linarith) (by linarith)]
        rw [abs_lt]; constructor <;> linarith
      rw [abs_le] at hy0_lip hy1_lip hy_le
      linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · change 0 ≤ x 0 0 ∧ x 0 0 ≤ 1; exact ⟨by linarith, by linarith⟩
    · change 0 ≤ x 0 1 ∧ x 0 1 ≤ 1; exact ⟨by linarith, by linarith⟩
    · change 0 ≤ x 1 0 ∧ x 1 0 ≤ 1; exact ⟨by linarith, by linarith⟩
    · change 0 ≤ x 1 1 ∧ x 1 1 ≤ 1; exact ⟨by linarith, by linarith⟩
  · intro t ht i j hij hcol
    have h01 : position x exampleVelocity t 0 = position x exampleVelocity t 1 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hcol
      · exact hcol.symm
      · exact absurd rfl hij
    rcases hnot_close t ht with h0 | h1
    · rw [congr_fun h01 0, sub_self, abs_zero] at h0; linarith
    · rw [congr_fun h01 1, sub_self, abs_zero] at h1; linarith
  · intro t ht ⟨corner, hcorner⟩
    rcases hnot_close t ht with h0 | h1
    · have h0' := (hcorner 0).2.2 0
      have h1' := (hcorner 0).2.2 1
      have : |position x exampleVelocity t 0 0 - position x exampleVelocity t 1 0| ≤ 1 / 20 := by
        rw [abs_le]; constructor <;> linarith [h0'.1, h0'.2, h1'.1, h1'.2]
      linarith
    · have h0' := (hcorner 1).2.2 0
      have h1' := (hcorner 1).2.2 1
      have : |position x exampleVelocity t 0 1 - position x exampleVelocity t 1 1| ≤ 1 / 20 := by
        rw [abs_le]; constructor <;> linarith [h0'.1, h0'.2, h1'.1, h1'.2]
      linarith

end OMA.P_mo_177018

theorem OMA.root_main : type_of% @OMA.S_mo_177018.main :=
  ⟨OMA.P_mo_177018.conjunct1,
   OMA.P_mo_177018.conjunct2,
   OMA.P_mo_177018.conjunct3,
   ⟨OMA.P_mo_177018.meetsSpeedAndAngleConditions_exampleVelocity,
    OMA.P_mo_177018.conjunct4b,
    OMA.P_mo_177018.conjunct4c⟩⟩

theorem OMA.solution : OMA.R_mo_177018_R1.H2 := by
  unfold OMA.R_mo_177018_R1.H2
  intro n d x v hx hvis
  exact (OMA.root_main.1 n d x v hx).mp hvis
