import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1_H2_R1

-- Step wp-in-parallelohedron.R1.H1.R1.H2.R1.H3
-- Credit: @para1lel

namespace OMA.P_wp_in_parallelohedron_R1_H1_R1_H2_R1_H3

open Set Module
open scoped RealInnerProductSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Standard 3D cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (x y : E3) : E3 :=
  WithLp.toLp 2 ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

lemma inner_E3 (x y : E3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma inner_E2 (x y : E2) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma cross3_antisymm (x y : E3) : cross3 x y = -cross3 y x := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

lemma inner_cross3_left (x y : E3) : ⟪cross3 x y, x⟫ = 0 := by
  rw [inner_E3]
  simp [cross3]
  ring

lemma inner_cross3_right (x y : E3) : ⟪cross3 x y, y⟫ = 0 := by
  rw [inner_E3]
  simp [cross3]
  ring

lemma cross3_self (x : E3) : cross3 x x = 0 := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

lemma cross3_smul_right (c : ℝ) (x y : E3) : cross3 x (c • y) = c • cross3 x y := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

lemma cross3_eq_zero_iff {x y : E3} (hx : x ≠ 0) :
    cross3 x y = 0 ↔ ∃ c : ℝ, y = c • x := by
  constructor
  · intro h
    have h0 : x 1 * y 2 - x 2 * y 1 = 0 := by
      have := congrArg (fun z : E3 => z 0) h; simpa [cross3] using this
    have h1 : x 2 * y 0 - x 0 * y 2 = 0 := by
      have := congrArg (fun z : E3 => z 1) h; simpa [cross3] using this
    have h2 : x 0 * y 1 - x 1 * y 0 = 0 := by
      have := congrArg (fun z : E3 => z 2) h; simpa [cross3] using this
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      ext i
      fin_cases i <;> simp [hall]
    rcases hne with hne0 | hne1 | hne2
    · refine ⟨y 0 / x 0, ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ hne0]
      · change y 1 = (y 0 / x 0) * x 1
        field_simp [hne0]; linarith
      · change y 2 = (y 0 / x 0) * x 2
        field_simp [hne0]; linarith
    · refine ⟨y 1 / x 1, ?_⟩
      ext i; fin_cases i
      · change y 0 = (y 1 / x 1) * x 0
        field_simp [hne1]; linarith
      · simp [div_mul_cancel₀ _ hne1]
      · change y 2 = (y 1 / x 1) * x 2
        field_simp [hne1]; linarith
    · refine ⟨y 2 / x 2, ?_⟩
      ext i; fin_cases i
      · change y 0 = (y 2 / x 2) * x 0
        field_simp [hne2]; linarith
      · change y 1 = (y 2 / x 2) * x 1
        field_simp [hne2]; linarith
      · simp [div_mul_cancel₀ _ hne2]
  · rintro ⟨c, rfl⟩
    rw [cross3_smul_right, cross3_self, smul_zero]

lemma inner_cross3_eq_zero_iff {x y z : E3} (hxy : cross3 x y ≠ 0) :
    ⟪cross3 x y, z⟫ = 0 ↔ ∃ a b : ℝ, z = a • x + b • y := by
  constructor
  · intro hz
    have hne : (cross3 x y) 0 ≠ 0 ∨ (cross3 x y) 1 ≠ 0 ∨ (cross3 x y) 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hxy
      ext i
      fin_cases i <;> simp [hall]
    rw [inner_E3] at hz
    have hc0 : (cross3 x y) 0 = x 1 * y 2 - x 2 * y 1 := rfl
    have hc1 : (cross3 x y) 1 = x 2 * y 0 - x 0 * y 2 := rfl
    have hc2 : (cross3 x y) 2 = x 0 * y 1 - x 1 * y 0 := rfl
    rw [hc0, hc1, hc2] at hz hne
    rcases hne with h0 | h1 | h2
    · refine ⟨(z 1 * y 2 - z 2 * y 1) / (x 1 * y 2 - x 2 * y 1),
        (x 1 * z 2 - x 2 * z 1) / (x 1 * y 2 - x 2 * y 1), ?_⟩
      ext i; fin_cases i
      · change z 0 = _ * x 0 + _ * y 0
        apply mul_left_cancel₀ h0
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h0, ← mul_assoc, mul_div_cancel₀ _ h0]
        linear_combination hz
      · change z 1 = _ * x 1 + _ * y 1
        apply mul_left_cancel₀ h0
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h0, ← mul_assoc, mul_div_cancel₀ _ h0]
        ring
      · change z 2 = _ * x 2 + _ * y 2
        apply mul_left_cancel₀ h0
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h0, ← mul_assoc, mul_div_cancel₀ _ h0]
        ring
    · refine ⟨(z 2 * y 0 - z 0 * y 2) / (x 2 * y 0 - x 0 * y 2),
        (x 2 * z 0 - x 0 * z 2) / (x 2 * y 0 - x 0 * y 2), ?_⟩
      ext i; fin_cases i
      · change z 0 = _ * x 0 + _ * y 0
        apply mul_left_cancel₀ h1
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1, ← mul_assoc, mul_div_cancel₀ _ h1]
        ring
      · change z 1 = _ * x 1 + _ * y 1
        apply mul_left_cancel₀ h1
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1, ← mul_assoc, mul_div_cancel₀ _ h1]
        linear_combination hz
      · change z 2 = _ * x 2 + _ * y 2
        apply mul_left_cancel₀ h1
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1, ← mul_assoc, mul_div_cancel₀ _ h1]
        ring
    · refine ⟨(z 0 * y 1 - z 1 * y 0) / (x 0 * y 1 - x 1 * y 0),
        (x 0 * z 1 - x 1 * z 0) / (x 0 * y 1 - x 1 * y 0), ?_⟩
      ext i; fin_cases i
      · change z 0 = _ * x 0 + _ * y 0
        apply mul_left_cancel₀ h2
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h2, ← mul_assoc, mul_div_cancel₀ _ h2]
        ring
      · change z 1 = _ * x 1 + _ * y 1
        apply mul_left_cancel₀ h2
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h2, ← mul_assoc, mul_div_cancel₀ _ h2]
        ring
      · change z 2 = _ * x 2 + _ * y 2
        apply mul_left_cancel₀ h2
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h2, ← mul_assoc, mul_div_cancel₀ _ h2]
        linear_combination hz
  · rintro ⟨a, b, rfl⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_cross3_left, inner_cross3_right]
    ring

lemma collin_of_orth_cross3 {x y w : E3} (hxy : cross3 x y ≠ 0)
    (hx : ⟪w, x⟫ = 0) (hy : ⟪w, y⟫ = 0) :
    ∃ c : ℝ, w = c • cross3 x y := by
  have h1 : cross3 (cross3 x y) w = 0 := by
    have hx' := hx; have hy' := hy
    rw [inner_E3] at hx' hy'
    ext i; fin_cases i
    · change (x 2 * y 0 - x 0 * y 2) * w 2 - (x 0 * y 1 - x 1 * y 0) * w 1 = 0
      linear_combination y 0 * hx' - x 0 * hy'
    · change (x 0 * y 1 - x 1 * y 0) * w 0 - (x 1 * y 2 - x 2 * y 1) * w 2 = 0
      linear_combination y 1 * hx' - x 1 * hy'
    · change (x 1 * y 2 - x 2 * y 1) * w 1 - (x 2 * y 0 - x 0 * y 2) * w 0 = 0
      linear_combination y 2 * hx' - x 2 * hy'
  exact (cross3_eq_zero_iff hxy).mp h1

/-- Centered zonotope generated by `v : Fin r → E3`. -/
def zono {r : ℕ} (v : Fin r → E3) : Set E3 :=
  {x | ∃ t : Fin r → ℝ, (∀ i, |t i| ≤ 1) ∧ ∑ i, t i • v i = x}

/-- Support function of `zono v`. -/
noncomputable def hVal {r : ℕ} (v : Fin r → E3) (n : E3) : ℝ :=
  ∑ i : Fin r, |⟪n, v i⟫|

lemma zono_compact {r : ℕ} (v : Fin r → E3) : IsCompact (zono v) := by
  have hbox : IsCompact ({t : Fin r → ℝ | ∀ i, |t i| ≤ 1}) := by
    have heq : {t : Fin r → ℝ | ∀ i, |t i| ≤ 1} = Set.univ.pi (fun _ : Fin r => Set.Icc (-1 : ℝ) 1) := by
      ext t; simp [abs_le, Pi.le_def, forall_and]
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : Continuous (fun t : Fin r → ℝ => ∑ i, t i • v i) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  exact hbox.image hcont

lemma zono_convex {r : ℕ} (v : Fin r → E3) : Convex ℝ (zono v) := by
  rintro x ⟨t, ht, rfl⟩ y ⟨s, hs, rfl⟩ a b ha hb hab
  refine ⟨fun i => a * t i + b * s i, fun i => ?_, ?_⟩
  · calc |a * t i + b * s i|
        ≤ |a * t i| + |b * s i| := abs_add_le _ _
      _ = a * |t i| + b * |s i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by nlinarith [ht i, hs i]
      _ = 1 := by linarith
  · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, smul_smul, smul_smul]

lemma zono_neg_mem {r : ℕ} {v : Fin r → E3} {x : E3} (hx : x ∈ zono v) : -x ∈ zono v := by
  rcases hx with ⟨t, ht, rfl⟩
  refine ⟨fun i => -t i, fun i => by simpa using ht i, ?_⟩
  simp [Finset.sum_neg_distrib]

lemma inner_le_hVal_of_mem_zono {r : ℕ} {v : Fin r → E3} {x : E3} (hx : x ∈ zono v) (n : E3) :
    ⟪n, x⟫ ≤ hVal v n := by
  rcases hx with ⟨t, ht, rfl⟩
  rw [inner_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_inner_smul_right]
  calc t i * ⟪n, v i⟫ ≤ |t i * ⟪n, v i⟫| := le_abs_self _
    _ = |t i| * |⟪n, v i⟫| := abs_mul _ _
    _ ≤ 1 * |⟪n, v i⟫| := mul_le_mul_of_nonneg_right (ht i) (abs_nonneg _)
    _ = |⟪n, v i⟫| := one_mul _

lemma hVal_achieved {r : ℕ} (v : Fin r → E3) (n : E3) :
    ∃ x ∈ zono v, ⟪n, x⟫ = hVal v n := by
  let t : Fin r → ℝ := fun i => if 0 ≤ ⟪n, v i⟫ then 1 else -1
  refine ⟨∑ i, t i • v i, ⟨t, fun i => by dsimp [t]; split_ifs <;> norm_num, rfl⟩, ?_⟩
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right]
  dsimp [t]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

lemma hVal_smul {r : ℕ} (v : Fin r → E3) {c : ℝ} (hc : 0 ≤ c) (n : E3) :
    hVal v (c • n) = c * hVal v n := by
  simp only [hVal, real_inner_smul_left, abs_mul, abs_of_nonneg hc, Finset.mul_sum]

/-- Candidate facet normals of `zono v`: nonzero cross products of pairs of generators. -/
noncomputable def normalSet {r : ℕ} (v : Fin r → E3) : Finset E3 :=
  open scoped Classical in
  ((Finset.univ ×ˢ Finset.univ).image (fun p : Fin r × Fin r => cross3 (v p.1) (v p.2))).filter
    (· ≠ 0)

lemma mem_normalSet {r : ℕ} {v : Fin r → E3} {a b : Fin r} (h : cross3 (v a) (v b) ≠ 0) :
    cross3 (v a) (v b) ∈ normalSet v := by
  classical
  simp only [normalSet, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and]
  exact ⟨⟨(a, b), rfl⟩, h⟩

lemma inner_eq_zero_of_span {r : ℕ} {v : Fin r → E3}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) {w : E3}
    (hw : ∀ i, ⟪w, v i⟫ = 0) : w = 0 := by
  have hmem : w ∈ (Submodule.span ℝ (Set.range v))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    have hker : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker (innerₗ E3 w) := by
      rw [Submodule.span_le]
      rintro - ⟨i, rfl⟩
      exact hw i
    exact hker hz
  rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  exact hmem

/-- Exact H-representation of a full-dimensional 3D zonotope. -/
theorem mem_zono_iff_normals {r : ℕ} {v : Fin r → E3}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) (x : E3) :
    x ∈ zono v ↔ ∀ n ∈ normalSet v, ⟪n, x⟫ ≤ hVal v n := by
  classical
  constructor
  · intro hx n _
    exact inner_le_hVal_of_mem_zono hx n
  · intro hle
    by_contra hx
    obtain ⟨f, u, hfx, hfu⟩ :=
      geometric_hahn_banach_point_closed (zono_convex v) (zono_compact v).isClosed hx
    let w₀ : E3 := -((InnerProductSpace.toDual ℝ E3).symm f)
    have hw₀_strict : hVal v w₀ < ⟪w₀, x⟫ := by
      obtain ⟨z, hz, hzh⟩ := hVal_achieved v w₀
      have h1 : f z = -⟪w₀, z⟫ := by
        simp [w₀, inner_neg_left]
      have h2 : f x = -⟪w₀, x⟫ := by
        simp [w₀, inner_neg_left]
      have hz1 := hfu z hz
      linarith
    let rankOf : E3 → ℕ := fun w =>
      Module.finrank ℝ (Submodule.span ℝ {z : E3 | ∃ i : Fin r, v i = z ∧ ⟪w, v i⟫ = 0})
    have hgood_ne : ∃ w : E3, hVal v w < ⟪w, x⟫ := ⟨w₀, hw₀_strict⟩
    let S : Set ℕ := {k | ∃ w : E3, hVal v w < ⟪w, x⟫ ∧ rankOf w = k}
    have hSne : S.Nonempty := ⟨rankOf w₀, w₀, hw₀_strict, rfl⟩
    have hSbdd : BddAbove S := ⟨3, by
      rintro k ⟨w, _, rfl⟩
      calc rankOf w ≤ Module.finrank ℝ E3 := Submodule.finrank_le _
        _ = 3 := by simp [E3]⟩
    let kmax := sSup S
    have hkmax_mem : kmax ∈ S := Nat.sSup_mem hSne hSbdd
    obtain ⟨w, hw_strict, hw_rank⟩ := hkmax_mem
    have hw_ne : w ≠ 0 := by
      intro h0
      subst h0
      simp [hVal] at hw_strict
    let Zspan : Submodule ℝ E3 :=
      Submodule.span ℝ {z : E3 | ∃ i : Fin r, v i = z ∧ ⟪w, v i⟫ = 0}
    have hZ_lt3 : Module.finrank ℝ Zspan < 3 := by
      by_contra hge
      have hfin : Module.finrank ℝ E3 = 3 := by simp [E3]
      have htop : Zspan = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) (by omega))
      have hw0 : w = 0 := by
        have hmem : w ∈ Zspanᗮ := by
          rw [Submodule.mem_orthogonal']
          intro z hz
          have hle_ker : Zspan ≤ LinearMap.ker (innerₗ E3 w) := by
            rw [Submodule.span_le]
            rintro - ⟨i, rfl, hi⟩
            exact hi
          exact hle_ker hz
        rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      exact hw_ne hw0
    have hk_eq2 : Module.finrank ℝ Zspan = 2 := by
      by_contra hne2
      have hle1 : Module.finrank ℝ Zspan ≤ 1 := by omega
      have horth_dim : 2 ≤ Module.finrank ℝ Zspanᗮ := by
        have hadd := Submodule.finrank_add_finrank_orthogonal Zspan
        have hfin : Module.finrank ℝ E3 = 3 := by simp [E3]
        omega
      have hw_orth : w ∈ Zspanᗮ := by
        rw [Submodule.mem_orthogonal']
        intro z hz
        have hle_ker : Zspan ≤ LinearMap.ker (innerₗ E3 w) := by
          rw [Submodule.span_le]
          rintro - ⟨i, rfl, hi⟩
          exact hi
        exact hle_ker hz
      have hnot_sub : ¬ (Zspanᗮ ≤ Submodule.span ℝ {w}) := by
        intro hsub
        have := Submodule.finrank_mono hsub
        have h1 : Module.finrank ℝ (Submodule.span ℝ {w}) ≤ 1 := by
          rw [finrank_span_singleton hw_ne]
        omega
      rw [SetLike.not_le_iff_exists] at hnot_sub
      obtain ⟨d, hd_orth, hd_not_span⟩ := hnot_sub
      have hd_zero : ∀ i, ⟪w, v i⟫ = 0 → ⟪d, v i⟫ = 0 := by
        intro i hi
        have hv : v i ∈ Zspan := Submodule.subset_span ⟨i, rfl, hi⟩
        exact (Submodule.mem_orthogonal' Zspan d).mp hd_orth _ hv
      let I : Finset (Fin r) := Finset.univ.filter (fun i => ⟪w, v i⟫ ≠ 0)
      have hI_ne : I.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hw_ne
        apply inner_eq_zero_of_span hspan
        intro i
        by_contra hni
        have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩
        rw [hemp] at hi
        exact Finset.notMem_empty _ hi
      let ratio : Fin r → ℝ := fun i => ⟪d, v i⟫ / ⟪w, v i⟫
      obtain ⟨i1, hi1, hmin⟩ := Finset.exists_min_image I ratio hI_ne
      obtain ⟨i2, hi2, hmax⟩ := Finset.exists_max_image I ratio hI_ne
      have hr_lt : ratio i1 < ratio i2 := by
        by_contra hge
        have heq_r : ratio i1 = ratio i2 := le_antisymm (hmin i2 hi2) (not_lt.mp hge)
        have hd_eq : d = ratio i1 • w := by
          apply sub_eq_zero.mp
          apply inner_eq_zero_of_span hspan
          intro i
          rw [inner_sub_left, real_inner_smul_left]
          by_cases hi : ⟪w, v i⟫ = 0
          · rw [hd_zero i hi, hi, mul_zero, sub_zero]
          · have himem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            have hri : ratio i = ratio i1 :=
              le_antisymm (heq_r ▸ hmax i himem) (hmin i himem)
            have : ⟪d, v i⟫ = ratio i1 * ⟪w, v i⟫ := by
              rw [← hri]; dsimp [ratio]; exact (div_mul_cancel₀ _ hi).symm
            linarith
        exact hd_not_span (hd_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w)))
      let w1 : E3 := d - ratio i1 • w
      let w2 : E3 := ratio i2 • w - d
      have hsum_w : w1 + w2 = (ratio i2 - ratio i1) • w := by
        dsimp [w1, w2]; rw [sub_smul]; abel
      have hsum_h : hVal v w1 + hVal v w2 = (ratio i2 - ratio i1) * hVal v w := by
        simp only [hVal, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : ⟪w, v i⟫ = 0
        · have h1 : ⟪w1, v i⟫ = 0 := by
            simp [w1, inner_sub_left, real_inner_smul_left, hd_zero i hi, hi]
          have h2 : ⟪w2, v i⟫ = 0 := by
            simp [w2, inner_sub_left, real_inner_smul_left, hd_zero i hi, hi]
          rw [h1, h2, hi]; simp
        · have himem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          have h1 : ⟪w1, v i⟫ = (ratio i - ratio i1) * ⟪w, v i⟫ := by
            dsimp [w1, ratio]
            rw [inner_sub_left, real_inner_smul_left]
            field_simp [hi]
          have h2 : ⟪w2, v i⟫ = (ratio i2 - ratio i) * ⟪w, v i⟫ := by
            dsimp [w2, ratio]
            rw [inner_sub_left, real_inner_smul_left]
            field_simp [hi]
          have hlo : 0 ≤ ratio i - ratio i1 := sub_nonneg.mpr (hmin i himem)
          have hhi : 0 ≤ ratio i2 - ratio i := sub_nonneg.mpr (hmax i himem)
          rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg hlo, abs_of_nonneg hhi]
          ring
      have hsum_inner : ⟪w1, x⟫ + ⟪w2, x⟫ = (ratio i2 - ratio i1) * ⟪w, x⟫ := by
        rw [← inner_add_left, hsum_w, real_inner_smul_left]
      have hpos_diff : 0 < (ratio i2 - ratio i1) * (⟪w, x⟫ - hVal v w) :=
        mul_pos (sub_pos.mpr hr_lt) (sub_pos.mpr hw_strict)
      have hcases : hVal v w1 < ⟪w1, x⟫ ∨ hVal v w2 < ⟪w2, x⟫ := by
        by_contra hboth
        push Not at hboth
        linarith
      have hrank_inc : ∀ (w' : E3) (i0 : Fin r),
          (∀ i, ⟪w, v i⟫ = 0 → ⟪w', v i⟫ = 0) →
          ⟪w, v i0⟫ ≠ 0 → ⟪w', v i0⟫ = 0 →
          rankOf w < rankOf w' := by
        intro w' i0 hsub hni0 hzi0
        let Z' : Submodule ℝ E3 :=
          Submodule.span ℝ {z : E3 | ∃ i : Fin r, v i = z ∧ ⟪w', v i⟫ = 0}
        have hleZ : Zspan ≤ Z' := Submodule.span_mono fun z ⟨i, hi, hzi⟩ => ⟨i, hi, hsub i hzi⟩
        have hltZ : Zspan < Z' := lt_of_le_of_ne hleZ fun heq => by
          have hv0 : v i0 ∈ Z' := Submodule.subset_span ⟨i0, rfl, hzi0⟩
          rw [← heq] at hv0
          exact hni0 ((Submodule.mem_orthogonal' Zspan w).mp hw_orth _ hv0)
        exact Submodule.finrank_lt_finrank_of_lt hltZ
      rcases hcases with hw1 | hw2
      · have hgt : rankOf w < rankOf w1 :=
          hrank_inc w1 i1 (fun i hi => by
            simp [w1, inner_sub_left, real_inner_smul_left, hd_zero i hi, hi])
            (Finset.mem_filter.mp hi1).2
            (by
              have hi1' := (Finset.mem_filter.mp hi1).2
              dsimp [w1, ratio]
              rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hi1', sub_self])
        have hle_max : rankOf w1 ≤ kmax := le_csSup hSbdd ⟨w1, hw1, rfl⟩
        omega
      · have hgt : rankOf w < rankOf w2 :=
          hrank_inc w2 i2 (fun i hi => by
            simp [w2, inner_sub_left, real_inner_smul_left, hd_zero i hi, hi])
            (Finset.mem_filter.mp hi2).2
            (by
              have hi2' := (Finset.mem_filter.mp hi2).2
              dsimp [w2, ratio]
              rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hi2', sub_self])
        have hle_max : rankOf w2 ≤ kmax := le_csSup hSbdd ⟨w2, hw2, rfl⟩
        omega
    -- Now finrank Zspan = 2, so there exist two generators v a, v b in Zspan with cross3 (v a) (v b) ≠ 0
    have hex_pair : ∃ a b : Fin r, ⟪w, v a⟫ = 0 ∧ ⟪w, v b⟫ = 0 ∧ cross3 (v a) (v b) ≠ 0 := by
      by_contra hno
      push Not at hno
      have hsub1 : ∃ z0 : E3, Zspan ≤ Submodule.span ℝ {z0} := by
        by_cases hem : ∃ a : Fin r, ⟪w, v a⟫ = 0 ∧ v a ≠ 0
        · obtain ⟨a, ha0, hane⟩ := hem
          refine ⟨v a, Submodule.span_le.mpr ?_⟩
          rintro - ⟨b, rfl, hb0⟩
          obtain ⟨c, hc⟩ := (cross3_eq_zero_iff hane).mp (hno a b ha0 hb0)
          rw [hc]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        · push Not at hem
          refine ⟨0, Submodule.span_le.mpr ?_⟩
          rintro - ⟨b, rfl, hb0⟩
          rw [hem b hb0]
          exact Submodule.zero_mem _
      obtain ⟨z0, hz0⟩ := hsub1
      have hle1 : Module.finrank ℝ (Submodule.span ℝ {z0}) ≤ 1 := by
        by_cases hz : z0 = 0
        · subst hz
          rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
          exact zero_le_one
        · rw [finrank_span_singleton hz]
      have := (Submodule.finrank_mono hz0).trans hle1
      omega
    obtain ⟨a, b, ha0, hb0, hcr⟩ := hex_pair
    obtain ⟨c, hc⟩ := collin_of_orth_cross3 hcr ha0 hb0
    have hc_ne : c ≠ 0 := by
      rintro rfl; exact hw_ne (by simpa using hc)
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · have hcr' : cross3 (v b) (v a) ≠ 0 := by
        rw [cross3_antisymm]; exact neg_ne_zero.mpr hcr
      have hw_eq : w = (-c) • cross3 (v b) (v a) := by
        rw [hc, cross3_antisymm, smul_neg, neg_smul]
      have hbad := hle (cross3 (v b) (v a)) (mem_normalSet hcr')
      rw [hw_eq, hVal_smul v (by linarith), real_inner_smul_left] at hw_strict
      nlinarith
    · have hbad := hle (cross3 (v a) (v b)) (mem_normalSet hcr)
      rw [hc, hVal_smul v hc_pos.le, real_inner_smul_left] at hw_strict
      nlinarith

theorem mem_interior_zono_iff_normals {r : ℕ} {v : Fin r → E3}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) (x : E3) :
    x ∈ interior (zono v) ↔ ∀ n ∈ normalSet v, ⟪n, x⟫ < hVal v n := by
  constructor
  · intro hx n hn
    have hne : n ≠ 0 := (Finset.mem_filter.mp hn).2
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    let δ : ℝ := ε / (2 * ‖n‖)
    have hδ : 0 < δ := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hne))
    have hmem : x + δ • n ∈ zono v := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ.le]
      dsimp [δ]
      have hnn : ‖n‖ ≠ 0 := (norm_pos_iff.mpr hne).ne'
      field_simp [hnn]
      linarith
    have hle := inner_le_hVal_of_mem_zono hmem n
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < δ * ‖n‖ ^ 2 := mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hne))
    linarith
  · intro hlt
    let U : Set E3 := ⋂ n ∈ normalSet v, {y : E3 | ⟪n, y⟫ < hVal v n}
    have hUopen : IsOpen U :=
      (normalSet v).finite_toSet.isOpen_biInter fun n _ =>
        isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hUsub : U ⊆ zono v := by
      intro y hy
      rw [mem_zono_iff_normals hspan]
      intro n hn
      have hyn : ∀ i ∈ normalSet v, ⟪i, y⟫ < hVal v i := by
        simpa [U] using hy
      exact le_of_lt (hyn n hn)
    have hxU : x ∈ U := by simpa [U] using hlt
    exact interior_maximal hUsub hUopen hxU

/-! ### Section 3: Venkov belt theorem (`s ≤ 3` planes through every generator) -/

/-- Complex representation of a 2D vector. -/
def toC (y : E2) : ℂ := ⟨y 0, y 1⟩

/-- Unit vector in `E2` at angle `ψ`. -/
noncomputable def dir (ψ : ℝ) : E2 := WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ]

lemma norm_dir (ψ : ℝ) : ‖dir ψ‖ = 1 := by
  have hsq : ‖dir ψ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_E2]
    change Real.cos ψ * Real.cos ψ + Real.sin ψ * Real.sin ψ = 1
    linarith [Real.cos_sq_add_sin_sq ψ]
  nlinarith [norm_nonneg (dir ψ)]

lemma inner_dir_dir (a b : ℝ) : ⟪dir a, dir b⟫ = Real.cos (b - a) := by
  rw [inner_E2]
  change Real.cos a * Real.cos b + Real.sin a * Real.sin b = Real.cos (b - a)
  rw [Real.cos_sub]
  ring

lemma dir_add_pi (ψ : ℝ) : dir (ψ + Real.pi) = -dir ψ := by
  ext i; fin_cases i
  · change Real.cos (ψ + Real.pi) = -Real.cos ψ; exact Real.cos_add_pi ψ
  · change Real.sin (ψ + Real.pi) = -Real.sin ψ; exact Real.sin_add_pi ψ

lemma dir_sub_pi (ψ : ℝ) : dir (ψ - Real.pi) = -dir ψ := by
  ext i; fin_cases i
  · change Real.cos (ψ - Real.pi) = -Real.cos ψ; exact Real.cos_sub_pi ψ
  · change Real.sin (ψ - Real.pi) = -Real.sin ψ; exact Real.sin_sub_pi ψ

lemma dir_add_two_pi (ψ : ℝ) : dir (ψ + 2 * Real.pi) = dir ψ := by
  ext i; fin_cases i
  · change Real.cos (ψ + 2 * Real.pi) = Real.cos ψ; exact Real.cos_add_two_pi ψ
  · change Real.sin (ψ + 2 * Real.pi) = Real.sin ψ; exact Real.sin_add_two_pi ψ

lemma norm_toC (y : E2) : ‖toC y‖ = ‖y‖ := by
  have h1 : ‖toC y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [toC, sq]
  have h2 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_E2]
    ring
  nlinarith [norm_nonneg (toC y), norm_nonneg y]

lemma toC_ne_zero {y : E2} (hy : y ≠ 0) : toC y ≠ 0 := by
  intro h
  apply hy
  have h0 : ‖y‖ = 0 := by rw [← norm_toC, h, norm_zero]
  exact norm_eq_zero.mp h0

lemma dir_arg_of_norm_one {y : E2} (hy : ‖y‖ = 1) : dir (toC y).arg = y := by
  have hn : ‖toC y‖ = 1 := by rw [norm_toC, hy]
  ext i; fin_cases i
  · change Real.cos (toC y).arg = y 0
    have := Complex.norm_mul_cos_arg (toC y)
    rw [hn, one_mul] at this
    exact this
  · change Real.sin (toC y).arg = y 1
    have := Complex.norm_mul_sin_arg (toC y)
    rw [hn, one_mul] at this
    exact this

lemma arg_dir_of_mem_Ioc {ψ : ℝ} (hψ : ψ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (toC (dir ψ)).arg = ψ := by
  have h : toC (dir ψ) = Complex.cos ψ + Complex.sin ψ * Complex.I := by
    apply Complex.ext <;> simp [toC, dir, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [h]
  exact Complex.arg_cos_add_sin_mul_I hψ

lemma dir_inj_of_mem_Ioc {a b : ℝ} (ha : a ∈ Set.Ioc (-Real.pi) Real.pi)
    (hb : b ∈ Set.Ioc (-Real.pi) Real.pi) (h : dir a = dir b) : a = b := by
  rw [← arg_dir_of_mem_Ioc ha, ← arg_dir_of_mem_Ioc hb, h]

lemma arg_neg_of_le_zero {z : ℂ} (hz : z ≠ 0) (h : z.arg ≤ 0) :
    (-z).arg = z.arg + Real.pi := by
  by_cases him : z.im < 0
  · exact Complex.arg_neg_eq_arg_add_pi_of_im_neg him
  · push Not at him
    have him0 : z.im = 0 := by
      by_contra hne
      have hpos : 0 < z.im := lt_of_le_of_ne him (Ne.symm hne)
      have hsin_pos : 0 < Real.sin z.arg := by
        have h1 := Complex.norm_mul_sin_arg z
        have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        nlinarith
      have hsin_nonpos : Real.sin z.arg ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le h (Complex.neg_pi_lt_arg z).le
      linarith
    have hre_pos : 0 < z.re := by
      by_contra hle
      push Not at hle
      have hre_neg : z.re < 0 := lt_of_le_of_ne hle fun hr => hz (Complex.ext hr him0)
      have harg_pi : z.arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre_neg, him0⟩
      linarith [Real.pi_pos]
    have h0 : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre_pos.le, him0⟩
    have hneg : (-z).arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨by simp [hre_pos], by simp [him0]⟩
    linarith

lemma arg_neg_of_pos {z : ℂ} (h : 0 < z.arg) :
    (-z).arg = z.arg - Real.pi := by
  by_cases him : 0 < z.im
  · exact Complex.arg_neg_eq_arg_sub_pi_of_im_pos him
  · push Not at him
    have him0 : z.im = 0 := by
      by_contra hne
      have hneg : z.im < 0 := lt_of_le_of_ne him hne
      have harg_neg : z.arg < 0 := Complex.arg_neg_iff.mpr hneg
      linarith
    have hre_neg : z.re < 0 := by
      by_contra hge
      push Not at hge
      have h0 : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hge, him0⟩
      linarith
    have hpi : z.arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre_neg, him0⟩
    have hneg0 : (-z).arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨by simp [hre_neg.le], by simp [him0]⟩
    linarith

lemma mem_lattice_iff_int_coords (b₀ : Basis (Fin 3) ℝ E3) (x : E3) :
    x ∈ OMA.S_wp_in_parallelohedron.lattice b₀ ↔ ∀ j : Fin 3, ∃ n : ℤ, b₀.repr x j = n := by
  constructor
  · intro hx
    have hx' : x ∈ Submodule.span ℤ (Set.range b₀) := hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨c, rfl⟩ := hx'
    intro j
    refine ⟨c j, ?_⟩
    simp [map_sum, map_zsmul, Basis.repr_self, Finsupp.single_apply]
  · intro hx
    choose n hn using hx
    change x ∈ Submodule.span ℤ (Set.range b₀)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨n, ?_⟩
    apply b₀.repr.injective
    ext j
    simp [map_sum, map_zsmul, Basis.repr_self, Finsupp.single_apply, hn j]

lemma lattice_inter_closedBall_finite (b₀ : Basis (Fin 3) ℝ E3) (R : ℝ) :
    ({x : E3 | x ∈ OMA.S_wp_in_parallelohedron.lattice b₀ ∧ ‖x‖ ≤ R}).Finite := by
  let L : E3 →L[ℝ] (Fin 3 → ℝ) := b₀.equivFun.toLinearMap.toContinuousLinearMap
  let M : ℤ := Int.ceil (‖L‖ * max R 0) + 1
  let box : Finset (Fin 3 → ℤ) := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-M) M)
  have hsub : {x : E3 | x ∈ OMA.S_wp_in_parallelohedron.lattice b₀ ∧ ‖x‖ ≤ R} ⊆
      (fun c : Fin 3 → ℤ => ∑ j : Fin 3, c j • b₀ j) '' (box : Set (Fin 3 → ℤ)) := by
    intro x ⟨hxL, hxR⟩
    have hcoords := (mem_lattice_iff_int_coords b₀ x).mp hxL
    choose c hc using hcoords
    refine ⟨c, ?_, ?_⟩
    · rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have hnorm : |(c j : ℝ)| ≤ ‖L‖ * max R 0 := by
        have h1 : |(c j : ℝ)| = ‖L x j‖ := by
          rw [Real.norm_eq_abs]; dsimp [L]; rw [← hc j]
        have h2 : ‖L x j‖ ≤ ‖L x‖ := norm_le_pi_norm (L x) j
        have h3 : ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
        have h4 : ‖x‖ ≤ max R 0 := le_trans hxR (le_max_left R 0)
        calc |(c j : ℝ)| = ‖L x j‖ := h1
          _ ≤ ‖L x‖ := h2
          _ ≤ ‖L‖ * ‖x‖ := h3
          _ ≤ ‖L‖ * max R 0 := mul_le_mul_of_nonneg_left h4 (norm_nonneg L)
      have hleM : (c j : ℝ) ≤ (M : ℝ) := by
        have hceil := Int.le_ceil (‖L‖ * max R 0)
        have h1 : (c j : ℝ) ≤ |(c j : ℝ)| := le_abs_self _
        have hM : (M : ℝ) = (Int.ceil (‖L‖ * max R 0) : ℝ) + 1 := by simp [M]
        linarith
      have hgeM : -(M : ℝ) ≤ (c j : ℝ) := by
        have hceil := Int.le_ceil (‖L‖ * max R 0)
        have h1 : -(c j : ℝ) ≤ |(c j : ℝ)| := neg_le_abs _
        have hM : (M : ℝ) = (Int.ceil (‖L‖ * max R 0) : ℝ) + 1 := by simp [M]
        linarith
      exact ⟨by exact_mod_cast hgeM, by exact_mod_cast hleM⟩
    · apply b₀.repr.injective
      ext j
      simp [map_sum, map_zsmul, Basis.repr_self, Finsupp.single_apply, hc j]
  exact (box.finite_toSet.image _).subset hsub

lemma cos_neg_of_mem_Ioo_pi_div_two {a : ℝ} (h1 : Real.pi / 2 < a) (h2 : a < 3 * Real.pi / 2) :
    Real.cos a < 0 := by
  have h : Real.cos a = -Real.cos (a - Real.pi) := by
    rw [Real.cos_sub_pi, neg_neg]
  rw [h, neg_lt_zero]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

lemma cos_pos_of_abs_lt_pi_div_two {a : ℝ} (h1 : -(Real.pi / 2) < a) (h2 : a < Real.pi / 2) :
    0 < Real.cos a :=
  Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩

lemma eq_of_norm_one_inner_eq_one {u w : E2} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (h : ⟪u, w⟫ = 1) :
    u = w := by
  have hwu : ⟪w, u⟫ = 1 := by rw [real_inner_comm]; exact h
  have hsq : ‖u - w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hw, h, hwu]
    ring
  have h0 : ‖u - w‖ = 0 := by nlinarith [norm_nonneg (u - w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

lemma eq_neg_of_norm_one_inner_eq_neg_one {u w : E2} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (h : ⟪u, w⟫ = -1) : u = -w := by
  apply eq_of_norm_one_inner_eq_one hu (by simpa using hw)
  rw [inner_neg_right, h, neg_neg]


/-- Orthonormal frame for the 2D orthogonal complement of a nonzero vector in `E3`. -/
lemma orth_frame_exists {v₀ : E3} (hv₀ : v₀ ≠ 0) :
    ∃ e1 e2 : E3, ⟪e1, e1⟫ = 1 ∧ ⟪e2, e2⟫ = 1 ∧ ⟪e1, e2⟫ = 0 ∧
      ⟪e1, v₀⟫ = 0 ∧ ⟪e2, v₀⟫ = 0 ∧
      ∀ z : E3, ⟪z, v₀⟫ = 0 → ⟪e1, z⟫ • e1 + ⟪e2, z⟫ • e2 = z := by
  let W : Submodule ℝ E3 := (Submodule.span ℝ {v₀})ᗮ
  have hdimW : Module.finrank ℝ W = 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v₀})
    have h1 : Module.finrank ℝ (Submodule.span ℝ {v₀}) = 1 := finrank_span_singleton hv₀
    have h3 : Module.finrank ℝ E3 = 3 := by simp [E3]
    change Module.finrank ℝ (Submodule.span ℝ {v₀})ᗮ = 2
    omega
  let Borth : OrthonormalBasis (Fin 2) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hdimW)
  refine ⟨(Borth 0 : E3), (Borth 1 : E3), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ‖(Borth 0 : E3)‖ = 1 := Borth.orthonormal.1 0
    rw [real_inner_self_eq_norm_sq, h1]; norm_num
  · have h1 : ‖(Borth 1 : E3)‖ = 1 := Borth.orthonormal.1 1
    rw [real_inner_self_eq_norm_sq, h1]; norm_num
  · exact Borth.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Borth 0).2
  · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Borth 1).2
  · intro z hz
    have hzW : z ∈ W := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hz
    have hrepr := Borth.sum_repr ⟨z, hzW⟩
    have hval := congrArg Subtype.val hrepr
    rw [Fin.sum_univ_two] at hval
    simpa [Submodule.coe_inner, OrthonormalBasis.repr_apply_apply] using hval

/-- Cyclic index helpers on `Fin (2 * s)` for `s ≥ 2`. -/
def cycPrev {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) : Fin (2 * s) :=
  if h : j.1 = 0 then ⟨2 * s - 1, by omega⟩ else ⟨j.1 - 1, by omega⟩

def cycNext {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) : Fin (2 * s) :=
  if h : j.1 + 1 < 2 * s then ⟨j.1 + 1, h⟩ else ⟨0, by omega⟩

def cycOpp {s : ℕ} (_hs : 2 ≤ s) (j : Fin (2 * s)) : Fin (2 * s) :=
  if h : j.1 < s then ⟨j.1 + s, by omega⟩ else ⟨j.1 - s, by omega⟩

lemma cycPrev_val {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    (cycPrev hs j).1 = if j.1 = 0 then 2 * s - 1 else j.1 - 1 := by
  dsimp [cycPrev]; split_ifs <;> rfl

lemma cycNext_val {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    (cycNext hs j).1 = if j.1 + 1 < 2 * s then j.1 + 1 else 0 := by
  dsimp [cycNext]; split_ifs <;> rfl

lemma cycOpp_val {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    (cycOpp hs j).1 = if j.1 < s then j.1 + s else j.1 - s := by
  dsimp [cycOpp]; split_ifs <;> rfl

lemma cycPrev_cycNext {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    cycPrev hs (cycNext hs j) = j := by
  have := j.2; ext
  by_cases h : j.1 + 1 < 2 * s
  · simp [cycPrev_val, cycNext_val, h]
  · simp [cycPrev_val, cycNext_val, h]; omega

lemma cycNext_cycPrev {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    cycNext hs (cycPrev hs j) = j := by
  have := j.2; ext; rw [cycNext_val, cycPrev_val]; split_ifs <;> omega

lemma cycOpp_cycOpp {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    cycOpp hs (cycOpp hs j) = j := by
  have := j.2; ext; rw [cycOpp_val, cycOpp_val]; split_ifs <;> omega

lemma cycOpp_cycNext {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    cycOpp hs (cycNext hs j) = cycNext hs (cycOpp hs j) := by
  have := j.2; ext; rw [cycOpp_val, cycNext_val, cycNext_val, cycOpp_val]; split_ifs <;> omega

lemma cycOpp_cycPrev {s : ℕ} (hs : 2 ≤ s) (j : Fin (2 * s)) :
    cycOpp hs (cycPrev hs j) = cycPrev hs (cycOpp hs j) := by
  have := j.2; ext; rw [cycOpp_val, cycPrev_val, cycPrev_val, cycOpp_val]; split_ifs <;> omega

lemma sum_cyc_theta {s : ℕ} (hs : 2 ≤ s) (φ : Fin (2 * s) → ℝ) :
    ∑ j : Fin (2 * s),
      (if j.1 = 0 then φ ⟨0, by omega⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩
        else φ j - φ (cycPrev hs j)) = 2 * Real.pi := by
  let gφ : ℕ → ℝ := fun k => if h : k < 2 * s then φ ⟨k, h⟩ else 0
  have htele : ∑ k ∈ Finset.range (2 * s - 1), (gφ (k + 1) - gφ k) =
      gφ (2 * s - 1) - gφ 0 := Finset.sum_range_sub gφ (2 * s - 1)
  have h1 : ∑ j : Fin (2 * s),
      (if j.1 = 0 then φ ⟨0, by omega⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩
        else φ j - φ (cycPrev hs j)) =
      ∑ k ∈ Finset.range (2 * s), if h : k < 2 * s then
        (if k = 0 then φ ⟨0, by omega⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩
          else φ ⟨k, h⟩ - φ (cycPrev hs ⟨k, h⟩)) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.2]
  have hrange : Finset.range (2 * s) = Finset.range ((2 * s - 1) + 1) := by congr 1; omega
  rw [h1, hrange, Finset.sum_range_succ', add_comm]
  have htail : ∑ k ∈ Finset.range (2 * s - 1),
      (if h : k + 1 < 2 * s then
        (if k + 1 = 0 then φ ⟨0, by omega⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩
          else φ ⟨k + 1, h⟩ - φ (cycPrev hs ⟨k + 1, h⟩)) else 0) =
      ∑ k ∈ Finset.range (2 * s - 1), (gφ (k + 1) - gφ k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < 2 * s - 1 := Finset.mem_range.mp hk
    have hk1 : k + 1 < 2 * s := by omega
    have hk0 : k < 2 * s := by omega
    have hp : cycPrev hs ⟨k + 1, hk1⟩ = ⟨k, hk0⟩ := by
      ext; rw [cycPrev_val]; dsimp only; rw [if_neg (by omega)]; omega
    rw [dif_pos hk1, if_neg (by omega), hp]
    dsimp [gφ]
    rw [dif_pos hk1, dif_pos hk0]
  rw [htail, htele]
  have h0 : 0 < 2 * s := by omega
  have hlast : 2 * s - 1 < 2 * s := by omega
  dsimp [gφ]
  rw [if_pos h0, dif_pos hlast, dif_pos h0]
  ring


/-- Any nonempty set of active vertical normals at a point of `zono v` consists of either a
single normal `{k}` or a consecutive pair `{cycPrev hs k, k}`. -/
lemma active_normals_class {r s : ℕ} (hs : 2 ≤ s) {v : Fin r → E3} {i₀ : Fin r}
    {ι : E2 → E3} {π : E3 → E2}
    (hι_inner : ∀ y z, ⟪ι y, z⟫ = ⟪y, π z⟫)
    (hπ_ne : ∀ i, i ≠ i₀ → π (v i) ≠ 0)
    {φ : Fin (2 * s) → ℝ}
    (hφ_mem : ∀ j, φ j ∈ Set.Ioc (-Real.pi) Real.pi)
    (hφ_strict : StrictMono φ)
    (hφ_opp : ∀ j, φ (cycOpp hs j) = if j.1 < s then φ j + Real.pi else φ j - Real.pi)
    {θ : Fin (2 * s) → ℝ}
    (hθ_def : ∀ j, θ j = if j.1 = 0 then φ ⟨0, by omega⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩
      else φ j - φ (cycPrev hs j))
    (hθ_pos : ∀ j, 0 < θ j)
    (hdir_next : ∀ j, dir (φ j + θ (cycNext hs j)) = dir (φ (cycNext hs j)))
    (hun_orth : ∀ j, ∃ i : Fin r, i ≠ i₀ ∧ ⟪dir (φ j), π (v i)⟫ = 0)
    {z : E3} (hz : z ∈ zono v)
    (A : Finset (Fin (2 * s)))
    (hA_spec : ∀ k ∈ A, ⟪ι (dir (φ k)), z⟫ = hVal v (ι (dir (φ k))))
    (hA_ne : A.Nonempty) :
    (∃ k, A = {k}) ∨ (∃ k, A = {cycPrev hs k, k}) := by
  have hun_inj : Function.Injective (fun j => dir (φ j)) :=
    fun a b hab => hφ_strict.injective (dir_inj_of_mem_Ioc (hφ_mem a) (hφ_mem b) hab)
  have hun_opp : ∀ j, dir (φ (cycOpp hs j)) = -dir (φ j) := by
    intro j; rw [hφ_opp j]; split_ifs
    · exact dir_add_pi _
    · exact dir_sub_pi _
  obtain ⟨t, ht, htz⟩ := hz
  have hforce : ∀ k ∈ A, ∀ i : Fin r, ⟪dir (φ k), π (v i)⟫ ≠ 0 →
      t i * ⟪dir (φ k), π (v i)⟫ = |⟪dir (φ k), π (v i)⟫| := by
    intro k hk i _
    have heq : ⟪ι (dir (φ k)), ∑ m, t m • v m⟫ = hVal v (ι (dir (φ k))) := by
      rw [htz]; exact hA_spec k hk
    rw [inner_sum] at heq
    have hle_all : ∀ m ∈ (Finset.univ : Finset (Fin r)),
        ⟪ι (dir (φ k)), t m • v m⟫ ≤ |⟪ι (dir (φ k)), v m⟫| := by
      intro m _
      rw [real_inner_smul_right]
      calc t m * ⟪ι (dir (φ k)), v m⟫ ≤ |t m * ⟪ι (dir (φ k)), v m⟫| := le_abs_self _
        _ = |t m| * |⟪ι (dir (φ k)), v m⟫| := abs_mul _ _
        _ ≤ 1 * |⟪ι (dir (φ k)), v m⟫| := mul_le_mul_of_nonneg_right (ht m) (abs_nonneg _)
        _ = |⟪ι (dir (φ k)), v m⟫| := one_mul _
    have hEq := (Finset.sum_eq_sum_iff_of_le hle_all).mp heq i (Finset.mem_univ i)
    rw [real_inner_smul_right, hι_inner] at hEq
    exact hEq
  have hA_adj : ∀ a ∈ A, ∀ b ∈ A, a = b ∨ b = cycNext hs a ∨ a = cycNext hs b := by
    intro a ha b hb
    by_contra hnot
    push Not at hnot
    obtain ⟨hab, hbna, hanb⟩ := hnot
    by_cases hbopp : b = cycOpp hs a
    · obtain ⟨i, hi, hio⟩ := hun_orth (cycNext hs a)
      have hna_ne : ⟪dir (φ a), π (v i)⟫ ≠ 0 := by
        intro hz0
        have ha1 : ‖dir (φ a)‖ = 1 := norm_dir _
        have hna1 : ‖dir (φ (cycNext hs a))‖ = 1 := norm_dir _
        have h1 : (dir (φ a)) 0 * (π (v i)) 0 + (dir (φ a)) 1 * (π (v i)) 1 = 0 := by
          rwa [inner_E2] at hz0
        have h2 : (dir (φ (cycNext hs a))) 0 * (π (v i)) 0 +
            (dir (φ (cycNext hs a))) 1 * (π (v i)) 1 = 0 := by rwa [inner_E2] at hio
        have hpi_ne : (π (v i)) 0 ≠ 0 ∨ (π (v i)) 1 ≠ 0 := by
          by_contra hall; push Not at hall; apply hπ_ne i hi
          ext m; fin_cases m <;> simp [hall]
        have hdet : (dir (φ a)) 0 * (dir (φ (cycNext hs a))) 1 -
            (dir (φ a)) 1 * (dir (φ (cycNext hs a))) 0 = 0 := by
          rcases hpi_ne with h0 | h1'
          · apply mul_left_cancel₀ h0
            linear_combination (dir (φ (cycNext hs a))) 1 * h1 - (dir (φ a)) 1 * h2
          · apply mul_left_cancel₀ h1'
            linear_combination (dir (φ a)) 0 * h2 - (dir (φ (cycNext hs a))) 0 * h1
        have hsq1 : (dir (φ a)) 0 ^ 2 + (dir (φ a)) 1 ^ 2 = 1 := by
          have := congrArg (fun z => z ^ 2) ha1
          rw [← real_inner_self_eq_norm_sq, inner_E2] at this; linarith
        have hsq2 : (dir (φ (cycNext hs a))) 0 ^ 2 + (dir (φ (cycNext hs a))) 1 ^ 2 = 1 := by
          have := congrArg (fun z => z ^ 2) hna1
          rw [← real_inner_self_eq_norm_sq, inner_E2] at this; linarith
        have hinner_sq : ⟪dir (φ a), dir (φ (cycNext hs a))⟫ ^ 2 = 1 := by
          rw [inner_E2]; nlinarith
        rcases sq_eq_one_iff.mp hinner_sq with hpos | hneg
        · have ha2 := a.2; have heq := hun_inj (eq_of_norm_one_inner_eq_one ha1 hna1 hpos)
          have hval := congrArg Fin.val heq
          simp only [cycNext_val] at hval; split_ifs at hval <;> omega
        · have ha2 := a.2; have heq := eq_neg_of_norm_one_inner_eq_neg_one ha1 hna1 hneg
          rw [← hun_opp] at heq
          have hval := congrArg Fin.val (hun_inj heq)
          simp only [cycOpp_val, cycNext_val] at hval; split_ifs at hval <;> omega
      have hfa := hforce a ha i hna_ne
      have hfb := hforce b hb i (by rw [hbopp, hun_opp, inner_neg_left]; exact neg_ne_zero.mpr hna_ne)
      rw [hbopp, hun_opp, inner_neg_left, abs_neg] at hfb
      have hpos : 0 < |⟪dir (φ a), π (v i)⟫| := abs_pos.mpr hna_ne
      linarith
    · -- Shorter open arc `< π` contains `cycNext hs a'`
      have hex_between : ∃ a' b' c : Fin (2 * s), a' ∈ A ∧ b' ∈ A ∧
          ∃ dc db : ℝ, 0 < dc ∧ dc < db ∧ db < Real.pi ∧
            dir (φ c) = dir (φ a' + dc) ∧ dir (φ b') = dir (φ a' + db) := by
        have ha2 := a.2; have hb2 := b.2
        have hab_val : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        let dab : ℕ := if a.1 < b.1 then b.1 - a.1 else b.1 + 2 * s - a.1
        have hdab_gt1 : 1 < dab := by
          by_contra hle
          have h1 : dab = 1 := by dsimp [dab] at hle ⊢; split_ifs at hle ⊢ <;> omega
          apply hbna; ext; rw [cycNext_val]; dsimp [dab] at h1; split_ifs at h1 ⊢ <;> omega
        have hdab_lt : dab < 2 * s - 1 := by
          by_contra hge
          have h1 : dab = 2 * s - 1 := by dsimp [dab] at hge ⊢; split_ifs at hge ⊢ <;> omega
          apply hanb; ext; rw [cycNext_val]; dsimp [dab] at h1; split_ifs at h1 ⊢ <;> omega
        have hdab_nes : dab ≠ s := by
          intro hse; apply hbopp; ext; rw [cycOpp_val]; dsimp [dab] at hse; split_ifs at hse ⊢ <;> omega
        have hstep_arc : ∀ x y : Fin (2 * s), x ∈ A → y ∈ A →
            let dxy := if x.1 < y.1 then y.1 - x.1 else y.1 + 2 * s - x.1
            1 < dxy → dxy < s →
            ∃ dc db : ℝ, 0 < dc ∧ dc < db ∧ db < Real.pi ∧
              dir (φ (cycNext hs x)) = dir (φ x + dc) ∧ dir (φ y) = dir (φ x + db) := by
          intro x y _ _ dxy hd1 hds
          have hx2 := x.2; have hy2 := y.2
          refine ⟨θ (cycNext hs x),
            if x.1 < y.1 then φ y - φ x else φ y + 2 * Real.pi - φ x,
            hθ_pos (cycNext hs x), ?_, ?_, (hdir_next x).symm, ?_⟩
          · split_ifs with hlt
            · have hnx_lt : cycNext hs x < y := by
                change (cycNext hs x).1 < y.1
                rw [cycNext_val]; dsimp [dxy] at hd1 hds ⊢; split_ifs at hd1 hds ⊢ <;> omega
              have hnx_ne0 : (cycNext hs x).1 ≠ 0 := by rw [cycNext_val]; split_ifs <;> omega
              rw [hθ_def, if_neg hnx_ne0, cycPrev_cycNext]
              linarith [hφ_strict hnx_lt]
            · by_cases hnx0 : (cycNext hs x).1 = 0
              · have hx_last : x = ⟨2 * s - 1, by omega⟩ := by
                  ext; change x.1 = 2 * s - 1; rw [cycNext_val] at hnx0; by_cases h1 : x.1 + 1 < 2 * s
                  · rw [if_pos h1] at hnx0; omega
                  · omega
                have hy_pos : (⟨0, by omega⟩ : Fin (2 * s)) < y := by
                  change 0 < y.1; rw [cycNext_val] at hnx0; dsimp [dxy] at hd1; by_cases h1 : x.1 + 1 < 2 * s
                  · rw [if_pos h1] at hnx0; omega
                  · split_ifs at hd1; all_goals omega
                rw [hθ_def, if_pos hnx0, hx_last]
                linarith [hφ_strict hy_pos]
              · rw [hθ_def, if_neg hnx0, cycPrev_cycNext]
                linarith [(hφ_mem (cycNext hs x)).2, (hφ_mem y).1]
          · split_ifs with hlt
            · by_cases hx_lt_s : x.1 < s
              · have hlt_opp : y < cycOpp hs x := by
                  change y.1 < (cycOpp hs x).1
                  rw [cycOpp_val]; dsimp [dxy] at hds; simp [hlt, hx_lt_s] at hds ⊢; omega
                have := hφ_strict hlt_opp
                rw [hφ_opp x, if_pos hx_lt_s] at this
                linarith
              · have hox : cycOpp hs x < x := by
                  change (cycOpp hs x).1 < x.1
                  rw [cycOpp_val]; simp [hx_lt_s]; omega
                have hφx_pos : 0 < φ x := by
                  have h1 := (hφ_mem (cycOpp hs x)).1
                  rw [hφ_opp x, if_neg hx_lt_s] at h1
                  linarith
                linarith [(hφ_mem y).2]
            · have hx_ge_s : ¬ x.1 < s := by dsimp [dxy] at hds; simp [hlt] at hds; omega
              have hlt_opp : y < cycOpp hs x := by
                change y.1 < (cycOpp hs x).1
                rw [cycOpp_val]; dsimp [dxy] at hds; simp [hlt, hx_ge_s] at hds ⊢; omega
              have := hφ_strict hlt_opp
              rw [hφ_opp x, if_neg hx_ge_s] at this
              linarith
          · split_ifs
            · congr 1; ring
            · have : φ x + (φ y + 2 * Real.pi - φ x) = φ y + 2 * Real.pi := by ring
              rw [this, dir_add_two_pi]
        by_cases hshort : dab < s
        · exact ⟨a, b, cycNext hs a, ha, hb, hstep_arc a b ha hb hdab_gt1 hshort⟩
        · have hd1' : 1 < (if b.1 < a.1 then a.1 - b.1 else a.1 + 2 * s - b.1) := by
            dsimp [dab] at hdab_lt; split_ifs at hdab_lt ⊢ <;> omega
          have hds' : (if b.1 < a.1 then a.1 - b.1 else a.1 + 2 * s - b.1) < s := by
            dsimp [dab] at hshort hdab_nes; split_ifs at hshort hdab_nes ⊢ <;> omega
          exact ⟨b, a, cycNext hs b, hb, ha, hstep_arc b a hb ha hd1' hds'⟩
      obtain ⟨a', b', c, ha', hb', dc, db, hdc_pos, hdc_lt, hdb_lt, hunc, hunb⟩ := hex_between
      have hcomb : Real.sin db • dir (φ c) =
          Real.sin (db - dc) • dir (φ a') + Real.sin dc • dir (φ b') := by
        rw [hunc, hunb]
        ext m; fin_cases m
        · change Real.sin db * Real.cos (φ a' + dc) =
            Real.sin (db - dc) * Real.cos (φ a') + Real.sin dc * Real.cos (φ a' + db)
          rw [Real.cos_add, Real.cos_add, Real.sin_sub]; ring
        · change Real.sin db * Real.sin (φ a' + dc) =
            Real.sin (db - dc) * Real.sin (φ a') + Real.sin dc * Real.sin (φ a' + db)
          rw [Real.sin_add, Real.sin_add, Real.sin_sub]; ring
      obtain ⟨i, hi, hio⟩ := hun_orth c
      have hsin1 : 0 < Real.sin (db - dc) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsin2 : 0 < Real.sin dc := Real.sin_pos_of_pos_of_lt_pi hdc_pos (by linarith)
      have hrel : Real.sin (db - dc) * ⟪dir (φ a'), π (v i)⟫ +
          Real.sin dc * ⟪dir (φ b'), π (v i)⟫ = 0 := by
        have h1 := congrArg (fun u => ⟪u, π (v i)⟫) hcomb
        rw [real_inner_smul_left, hio, mul_zero, inner_add_left,
          real_inner_smul_left, real_inner_smul_left] at h1
        exact h1.symm
      have ha'_ne : ⟪dir (φ a'), π (v i)⟫ ≠ 0 := by
        intro hz0
        have hinner_ac : ⟪dir (φ a'), dir (φ c)⟫ = Real.cos dc := by
          rw [hunc, inner_dir_dir]; ring_nf
        have hcos_sq_lt : Real.cos dc ^ 2 < 1 := by
          nlinarith [Real.cos_sq_add_sin_sq dc, sq_pos_of_ne_zero hsin2.ne']
        have h1 : (dir (φ a')) 0 * (π (v i)) 0 + (dir (φ a')) 1 * (π (v i)) 1 = 0 := by
          rwa [inner_E2] at hz0
        have h2 : (dir (φ c)) 0 * (π (v i)) 0 + (dir (φ c)) 1 * (π (v i)) 1 = 0 := by
          rwa [inner_E2] at hio
        have hpi_ne : (π (v i)) 0 ≠ 0 ∨ (π (v i)) 1 ≠ 0 := by
          by_contra hall; push Not at hall; apply hπ_ne i hi
          ext m; fin_cases m <;> simp [hall]
        have hdet : (dir (φ a')) 0 * (dir (φ c)) 1 - (dir (φ a')) 1 * (dir (φ c)) 0 = 0 := by
          rcases hpi_ne with h0 | h1'
          · apply mul_left_cancel₀ h0; linear_combination (dir (φ c)) 1 * h1 - (dir (φ a')) 1 * h2
          · apply mul_left_cancel₀ h1'; linear_combination (dir (φ a')) 0 * h2 - (dir (φ c)) 0 * h1
        have hsq1 : (dir (φ a')) 0 ^ 2 + (dir (φ a')) 1 ^ 2 = 1 := by
          have := congrArg (fun u => u ^ 2) (norm_dir (φ a'))
          rw [← real_inner_self_eq_norm_sq, inner_E2] at this; linarith
        have hsq2 : (dir (φ c)) 0 ^ 2 + (dir (φ c)) 1 ^ 2 = 1 := by
          have := congrArg (fun u => u ^ 2) (norm_dir (φ c))
          rw [← real_inner_self_eq_norm_sq, inner_E2] at this; linarith
        have hsq_eq : ⟪dir (φ a'), dir (φ c)⟫ ^ 2 = 1 := by rw [inner_E2]; nlinarith
        rw [hinner_ac] at hsq_eq
        linarith
      have hb'_ne : ⟪dir (φ b'), π (v i)⟫ ≠ 0 := by
        intro hz0; rw [hz0, mul_zero, add_zero] at hrel
        exact ha'_ne ((mul_eq_zero.mp hrel).resolve_left hsin1.ne')
      have hfa' := hforce a' ha' i ha'_ne
      have hfb' := hforce b' hb' i hb'_ne
      have h1 : Real.sin (db - dc) * |⟪dir (φ a'), π (v i)⟫| +
          Real.sin dc * |⟪dir (φ b'), π (v i)⟫| = 0 := by
        rw [← hfa', ← hfb']
        linear_combination t i * hrel
      have hpos : 0 < Real.sin (db - dc) * |⟪dir (φ a'), π (v i)⟫| +
          Real.sin dc * |⟪dir (φ b'), π (v i)⟫| :=
        add_pos (mul_pos hsin1 (abs_pos.mpr ha'_ne)) (mul_pos hsin2 (abs_pos.mpr hb'_ne))
      linarith
  obtain ⟨a, ha⟩ := hA_ne
  by_cases hex : ∃ b ∈ A, b ≠ a
  · obtain ⟨b, hb, hba⟩ := hex
    have hadj := hA_adj a ha b hb
    have hnot3 : ∀ c ∈ A, c = a ∨ c = b := by
      intro c hc
      by_contra hcab; push Not at hcab
      have hca := hA_adj a ha c hc
      have hcb := hA_adj b hb c hc
      rcases hadj with rfl | hb_na | ha_nb
      · exact hba rfl
      · rcases hca with rfl | hc_na | ha_nc
        · exact hcab.1 rfl
        · exact hcab.2 (hc_na.trans hb_na.symm)
        · rcases hcb with rfl | hc_nb | hb_nc
          · exact hcab.2 rfl
          · have h1 : cycNext hs (cycNext hs (cycNext hs a)) = a := by
              rw [← hb_na, ← hc_nb, ha_nc]
            have ha2 := a.2; have hb2 := b.2; have hval := congrArg Fin.val h1
            simp only [cycNext_val] at hval; split_ifs at hval <;> omega
          · exact hba (hb_nc.trans ha_nc.symm)
      · rcases hcb with rfl | hc_nb | hb_nc
        · exact hcab.2 rfl
        · exact hcab.1 (hc_nb.trans ha_nb.symm)
        · rcases hca with rfl | hc_na | ha_nc
          · exact hcab.1 rfl
          · have h1 : cycNext hs (cycNext hs (cycNext hs b)) = b := by
              rw [← ha_nb, ← hc_na, hb_nc]
            have ha2 := a.2; have hb2 := b.2; have hval := congrArg Fin.val h1
            simp only [cycNext_val] at hval; split_ifs at hval <;> omega
          · exact hba (hb_nc.trans ha_nc.symm)
    rcases hadj with rfl | hb_na | ha_nb
    · exact absurd rfl hba
    · refine Or.inr ⟨b, ?_⟩
      ext c; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hc => (hnot3 c hc).imp (fun h => by rw [h, hb_na, cycPrev_cycNext]) id,
        fun h => h.elim (fun h => by rw [h, hb_na, cycPrev_cycNext]; exact ha) (fun h => h ▸ hb)⟩
    · refine Or.inr ⟨a, ?_⟩
      ext c; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hc => (hnot3 c hc).symm.imp (fun h => by rw [h, ha_nb, cycPrev_cycNext]) id,
        fun h => h.elim (fun h => by rw [h, ha_nb, cycPrev_cycNext]; exact hb) (fun h => h ▸ ha)⟩
  · push Not at hex
    refine Or.inl ⟨a, ?_⟩
    ext c; simp only [Finset.mem_singleton]
    exact ⟨fun hc => hex c hc, fun hc => hc ▸ ha⟩

/-- Pure 2D cone-tiling bound: around any vertex `j` of a symmetric `2*s`-gon (`s ≥ 2`),
three consecutive turning angles sum to at least `π`. -/
lemma cone_triple_ge_pi {s : ℕ} (hs : 2 ≤ s)
    {φ θ : Fin (2 * s) → ℝ}
    (hφ_mem : ∀ k, φ k ∈ Set.Ioc (-Real.pi) Real.pi)
    (hφ_strict : StrictMono φ)
    (hφ_opp : ∀ k, φ (cycOpp hs k) = if k.1 < s then φ k + Real.pi else φ k - Real.pi)
    (hθ_pos : ∀ k, 0 < θ k)
    (hθ_lt_pi : ∀ k, θ k < Real.pi)
    (hθ_opp : ∀ k, θ (cycOpp hs k) = θ k)
    (hcos_prev : ∀ k ψ, Real.cos (ψ - φ (cycPrev hs k)) = Real.cos (ψ - (φ k - θ k)))
    (hcos_next : ∀ k ψ, Real.cos (ψ - φ (cycNext hs k)) = Real.cos (ψ - (φ k + θ (cycNext hs k))))
    (hcos_opp : ∀ k ψ, Real.cos (ψ - φ (cycOpp hs k)) = -Real.cos (ψ - φ k))
    {Λ : Finset E3} {good : E3 → Prop} {A : E3 → Finset (Fin (2 * s))}
    (j : Fin (2 * s))
    (h0Λ : (0 : E3) ∈ Λ) (h0good : good 0) (hA0 : A 0 = {cycPrev hs j, j})
    (hA_ne : ∀ lam ∈ Λ, good lam → (A lam).Nonempty)
    (hA_class : ∀ lam ∈ Λ, good lam → (∃ k, A lam = {k}) ∨ (∃ k, A lam = {cycPrev hs k, k}))
    (hdisj : ∀ lam1 ∈ Λ, ∀ lam2 ∈ Λ, lam1 ≠ lam2 → good lam1 → good lam2 →
      ∀ ψ : ℝ, ¬ ((∀ k ∈ A lam1, Real.cos (ψ - φ k) < 0) ∧
        (∀ k ∈ A lam2, Real.cos (ψ - φ k) < 0)))
    (hex_ray : ∀ (ψ₀ sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∃ lam ∈ Λ, good lam ∧
        (∀ k ∈ A lam, Real.cos (ψ₀ - φ k) ≤ 0) ∧
        (∀ k ∈ A lam, Real.cos (ψ₀ - φ k) = 0 → Real.sin (ψ₀ - φ k) = sgn) ∧
        (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          ∀ k ∈ A lam, Real.cos (ψ₀ + sgn * ε - φ k) < 0)) :
    Real.pi ≤ θ (cycPrev hs j) + θ j + θ (cycNext hs j) := by
  have hun_inj : Function.Injective (fun k => dir (φ k)) :=
    fun a b hab => hφ_strict.injective (dir_inj_of_mem_Ioc (hφ_mem a) (hφ_mem b) hab)
  have hun_opp : ∀ k, dir (φ (cycOpp hs k)) = -dir (φ k) := by
    intro k; rw [hφ_opp k]; split_ifs
    · exact dir_add_pi _
    · exact dir_sub_pi _
  have hboundary_zero : ∀ (lam1 lam2 : E3) (ψ₀ sgn : ℝ),
      lam1 ∈ Λ → lam2 ∈ Λ → lam1 ≠ lam2 → good lam1 → good lam2 →
      (∀ k ∈ A lam1, Real.cos (ψ₀ - φ k) ≤ 0) →
      (∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε, 0 < ε → ε < ε₁ →
        ∀ k ∈ A lam2, Real.cos (ψ₀ - sgn * ε - φ k) < 0) →
      ∃ k ∈ A lam1, Real.cos (ψ₀ - φ k) = 0 := by
    intro lam1 lam2 ψ₀ sgn hlam1 hlam2 hne hg1 hg2 hle1 ⟨ε₁, hε₁, h2⟩
    by_contra hno; push Not at hno
    have hlt1 : ∀ k ∈ A lam1, Real.cos (ψ₀ - φ k) < 0 :=
      fun k hk => lt_of_le_of_ne (hle1 k hk) (hno k hk)
    have hper : ∀ k ∈ A lam1, ∃ δk : ℝ, 0 < δk ∧ ∀ ε, 0 < ε → ε < δk →
        Real.cos (ψ₀ - sgn * ε - φ k) < 0 := by
      intro k hk
      have hcont : ContinuousAt (fun ε : ℝ => Real.cos (ψ₀ - sgn * ε - φ k)) 0 :=
        Real.continuous_cos.continuousAt.comp
          (((continuous_const.sub (continuous_const.mul continuous_id)).sub continuous_const).continuousAt)
      have hnhds : {ε : ℝ | Real.cos (ψ₀ - sgn * ε - φ k) < 0} ∈ nhds (0 : ℝ) :=
        hcont.preimage_mem_nhds (isOpen_gt' 0 |>.mem_nhds (by simpa using hlt1 k hk))
      obtain ⟨δk, hδk, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨δk, hδk, fun ε hε hlt => hball ?_⟩
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hε]; exact hlt
    choose δf hδf_pos hδf_ok using hper
    obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image (A lam1)
      (fun k => if h : k ∈ A lam1 then δf k h else 1) (hA_ne lam1 hlam1 hg1)
    let ε₂ := δf k0 hk0
    have hε₂ : 0 < ε₂ := hδf_pos k0 hk0
    let ε := min ε₁ ε₂ / 2
    have hε_pos : 0 < ε := by positivity
    have hεm : ε < min ε₁ ε₂ := by dsimp [ε]; linarith [lt_min hε₁ hε₂]
    have hε1 : ε < ε₁ := lt_of_lt_of_le hεm (min_le_left _ _)
    have hε2 : ε < ε₂ := lt_of_lt_of_le hεm (min_le_right _ _)
    refine hdisj lam1 hlam1 lam2 hlam2 hne hg1 hg2 (ψ₀ - sgn * ε) ⟨?_, h2 ε hε_pos hε1⟩
    intro k hk
    have hle := hmin k hk
    simp only [hk0, hk, ↓reduceDIte] at hle
    exact hδf_ok k hk ε hε_pos (lt_of_lt_of_le hε2 hle)
  -- 1. Step across left boundary `ψL = φ j + π/2` in direction `-1`
  let ψL : ℝ := φ j + Real.pi / 2
  obtain ⟨lam1, hlam1, hg1, hle1, hsin1, ε1, hε1, hopen1⟩ := hex_ray ψL (-1) (Or.inr rfl)
  have hlam1_ne0 : lam1 ≠ 0 := by
    rintro rfl
    let e := min ε1 (Real.pi / 4) / 2
    have h := hopen1 e (by positivity)
      (lt_of_lt_of_le (show e < min ε1 (Real.pi / 4) by dsimp [e]; linarith [lt_min hε1 (show 0 < Real.pi / 4 by positivity)]) (min_le_left _ _))
      j (by rw [hA0]; simp)
    have he_lt : e < Real.pi / 4 :=
      lt_of_lt_of_le (show e < min ε1 (Real.pi / 4) by dsimp [e]; linarith [lt_min hε1 (show 0 < Real.pi / 4 by positivity)]) (min_le_right _ _)
    have hrew : ψL + -1 * e - φ j = Real.pi / 2 - e := by dsimp [ψL]; ring
    rw [hrew, Real.cos_pi_div_two_sub] at h
    have hsp : 0 < Real.sin e := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have h0_open_L : ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε →
      ∀ k ∈ A 0, Real.cos (ψL - (-1) * t - φ k) < 0 := by
    refine ⟨Real.pi - θ j, sub_pos.mpr (hθ_lt_pi j), fun t ht hlt k hk => ?_⟩
    rw [hA0, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | hk_eq
    · rw [hcos_prev]; exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψL]; linarith [hθ_pos j]) (by dsimp [ψL]; linarith)
    · rw [hk_eq]; exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψL]; linarith) (by dsimp [ψL]; linarith [hθ_pos j])
  obtain ⟨k1, hk1_mem, hk1_cos⟩ :=
    hboundary_zero lam1 0 ψL (-1) hlam1 h0Λ hlam1_ne0 hg1 h0good hle1 h0_open_L
  have hk1_sin : Real.sin (ψL - φ k1) = -1 := hsin1 k1 hk1_mem hk1_cos
  have hk1_eq : k1 = cycOpp hs j := by
    have hrew : ψL - φ k1 = (φ j - φ k1) + Real.pi / 2 := by dsimp [ψL]; ring
    rw [hrew, Real.sin_add_pi_div_two] at hk1_sin
    have hinner : ⟪dir (φ k1), dir (φ j)⟫ = -1 := by rw [inner_dir_dir]; exact hk1_sin
    have heq : dir (φ k1) = dir (φ (cycOpp hs j)) := by
      rw [hun_opp]; exact eq_neg_of_norm_one_inner_eq_neg_one (norm_dir _) (norm_dir _) hinner
    exact hun_inj heq
  rw [hk1_eq] at hk1_mem
  have hA1_cases : A lam1 = {cycOpp hs j} ∨ A lam1 = {cycOpp hs j, cycNext hs (cycOpp hs j)} := by
    rcases hA_class lam1 hlam1 hg1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk] at hk1_mem ⊢; rw [Finset.mem_singleton] at hk1_mem; exact Or.inl (by rw [hk1_mem])
    · rw [hk] at hk1_mem ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hk1_mem
      rcases hk1_mem with h1 | h1
      · exact Or.inr (by rw [h1, cycNext_cycPrev])
      · exfalso
        have hle_p := hle1 (cycPrev hs (cycOpp hs j)) (by rw [hk, h1]; simp)
        have hval : Real.cos (ψL - φ (cycPrev hs (cycOpp hs j))) = Real.sin (θ j) := by
          rw [hcos_prev (cycOpp hs j), hθ_opp j]
          have : Real.cos (ψL - (φ (cycOpp hs j) - θ j)) =
              Real.cos ((ψL + θ j) - φ (cycOpp hs j)) := by congr 1; ring
          rw [this, hcos_opp]
          have h2 : ψL + θ j - φ j = θ j + Real.pi / 2 := by dsimp [ψL]; ring
          rw [h2, Real.cos_add_pi_div_two, neg_neg]
        rw [hval] at hle_p
        linarith [Real.sin_pos_of_pos_of_lt_pi (hθ_pos j) (hθ_lt_pi j)]
  rcases hA1_cases with hA1_half | hA1_vert
  · -- Subcase 1: `A lam1 = {opp j}`
    let ψL' : ℝ := φ j - Real.pi / 2
    obtain ⟨lam1', hlam1', hg1', hle1', hsin1', ε1', hε1', hopen1'⟩ := hex_ray ψL' (-1) (Or.inr rfl)
    have hlam1'_ne1 : lam1' ≠ lam1 := by
      rintro rfl
      let e := min ε1' (Real.pi / 4) / 2
      have h := hopen1' e (by positivity)
        (lt_of_lt_of_le (show e < min ε1' (Real.pi / 4) by dsimp [e]; linarith [lt_min hε1' (show 0 < Real.pi / 4 by positivity)]) (min_le_left _ _))
        (cycOpp hs j) (by rw [hA1_half]; simp)
      rw [hcos_opp] at h
      have hrew : ψL' + -1 * e - φ j = -(e + Real.pi / 2) := by dsimp [ψL']; ring
      rw [hrew, Real.cos_neg, Real.cos_add_pi_div_two, neg_neg] at h
      have he_lt : e < Real.pi / 4 :=
        lt_of_lt_of_le (show e < min ε1' (Real.pi / 4) by dsimp [e]; linarith [lt_min hε1' (show 0 < Real.pi / 4 by positivity)]) (min_le_right _ _)
      have hsp : 0 < Real.sin e := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      linarith
    have hlam1'_ne0 : lam1' ≠ 0 := by
      rintro rfl
      have h := hle1' (cycPrev hs j) (by rw [hA0]; simp)
      rw [hcos_prev] at h
      have hrew : ψL' - (φ j - θ j) = θ j - Real.pi / 2 := by dsimp [ψL']; ring
      rw [hrew] at h
      have hpos : 0 < Real.cos (θ j - Real.pi / 2) := cos_pos_of_abs_lt_pi_div_two (by linarith [hθ_pos j]) (by linarith [hθ_lt_pi j])
      linarith
    have h1_open_L' : ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε →
        ∀ k ∈ A lam1, Real.cos (ψL' - (-1) * t - φ k) < 0 := by
      refine ⟨Real.pi, Real.pi_pos, fun t ht hlt k hk => ?_⟩
      rw [hA1_half, Finset.mem_singleton] at hk; subst hk; rw [hcos_opp]
      have hrew : ψL' - -1 * t - φ j = t - Real.pi / 2 := by dsimp [ψL']; ring
      rw [hrew]; have hpos : 0 < Real.cos (t - Real.pi / 2) := cos_pos_of_abs_lt_pi_div_two (by linarith) (by linarith); linarith
    obtain ⟨k1', hk1'_mem, hk1'_cos⟩ :=
      hboundary_zero lam1' lam1 ψL' (-1) hlam1' hlam1 hlam1'_ne1 hg1' hg1 hle1' h1_open_L'
    have hk1'_sin : Real.sin (ψL' - φ k1') = -1 := hsin1' k1' hk1'_mem hk1'_cos
    have hk1'_eq : k1' = j := by
      have hrew : ψL' - φ k1' = (φ j - φ k1') - Real.pi / 2 := by dsimp [ψL']; ring
      rw [hrew, Real.sin_sub_pi_div_two] at hk1'_sin
      have hinner : ⟪dir (φ k1'), dir (φ j)⟫ = 1 := by rw [inner_dir_dir]; linarith
      exact hun_inj (eq_of_norm_one_inner_eq_one (norm_dir _) (norm_dir _) hinner)
    rw [hk1'_eq] at hk1'_mem
    have h0_mid : ∀ k ∈ A 0, Real.cos ((φ j + Real.pi - θ j / 2) - φ k) < 0 := by
      intro k hk; rw [hA0, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | hk_eq
      · rw [hcos_prev]
        exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
      · rw [hk_eq]
        exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
    have hA1'_eq : A lam1' = {j, cycNext hs j} := by
      rcases hA_class lam1' hlam1' hg1' with ⟨k, hk⟩ | ⟨k, hk⟩
      · exfalso; rw [hk, Finset.mem_singleton] at hk1'_mem; rw [← hk1'_mem] at hk
        refine hdisj lam1' hlam1' 0 h0Λ hlam1'_ne0 hg1' h0good (φ j + Real.pi - θ j / 2) ⟨?_, h0_mid⟩
        intro k' hk'; rw [hk, Finset.mem_singleton] at hk'; rw [hk']
        exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
      · rw [hk] at hk1'_mem ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hk1'_mem
        rcases hk1'_mem with h1 | h1
        · rw [h1, cycNext_cycPrev]
        · exfalso; rw [← h1] at hk
          refine hdisj lam1' hlam1' 0 h0Λ hlam1'_ne0 hg1' h0good (φ j + Real.pi - θ j / 2) ⟨?_, h0_mid⟩
          intro k' hk'; rw [hk] at hk'; exact h0_mid k' (by rw [hA0]; exact hk')
    by_contra hlt_all; push Not at hlt_all
    have hlt_pair : θ j + θ (cycNext hs j) < Real.pi := by linarith [hθ_pos (cycPrev hs j)]
    let ψstar : ℝ := φ j + Real.pi + (θ (cycNext hs j) - θ j) / 2
    refine hdisj lam1' hlam1' 0 h0Λ hlam1'_ne0 hg1' h0good ψstar ⟨?_, ?_⟩
    · intro k hk; rw [hA1'_eq, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with hk_eq | rfl
      · rw [hk_eq]; exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith [hθ_pos (cycNext hs j)])
          (by dsimp [ψstar]; linarith [hθ_pos j])
      · rw [hcos_next]
        exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith)
          (by dsimp [ψstar]; linarith [hθ_pos j, hθ_pos (cycNext hs j)])
    · intro k hk; rw [hA0, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | hk_eq
      · rw [hcos_prev]
        exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith [hθ_pos j, hθ_pos (cycNext hs j)])
          (by dsimp [ψstar]; linarith)
      · rw [hk_eq]; exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith [hθ_pos (cycNext hs j)])
          (by dsimp [ψstar]; linarith [hθ_pos j])
  -- 2. Step across right boundary `ψR = φ j - θ j + 3π/2` in direction `+1`
  let ψR : ℝ := φ j - θ j + 3 * Real.pi / 2
  obtain ⟨lam2, hlam2, hg2, hle2, hsin2, ε2, hε2, hopen2⟩ := hex_ray ψR 1 (Or.inl rfl)
  have hlam2_ne0 : lam2 ≠ 0 := by
    rintro rfl
    let e := min ε2 (Real.pi / 4) / 2
    have h := hopen2 e (by positivity)
      (lt_of_lt_of_le (show e < min ε2 (Real.pi / 4) by dsimp [e]; linarith [lt_min hε2 (show 0 < Real.pi / 4 by positivity)]) (min_le_left _ _))
      (cycPrev hs j) (by rw [hA0]; simp)
    rw [hcos_prev] at h
    have hrew : ψR + 1 * e - (φ j - θ j) = (e + Real.pi / 2) + Real.pi := by dsimp [ψR]; ring
    rw [hrew, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg] at h
    have he_lt : e < Real.pi / 4 :=
      lt_of_lt_of_le (show e < min ε2 (Real.pi / 4) by dsimp [e]; linarith [lt_min hε2 (show 0 < Real.pi / 4 by positivity)]) (min_le_right _ _)
    have hsp : 0 < Real.sin e := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have h0_open_R : ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε →
      ∀ k ∈ A 0, Real.cos (ψR - 1 * t - φ k) < 0 := by
    refine ⟨Real.pi - θ j, sub_pos.mpr (hθ_lt_pi j), fun t ht hlt k hk => ?_⟩
    rw [hA0, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | hk_eq
    · rw [hcos_prev]; exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψR]; linarith [hθ_pos j]) (by dsimp [ψR]; linarith)
    · rw [hk_eq]; exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψR]; linarith) (by dsimp [ψR]; linarith [hθ_pos j])
  obtain ⟨k2, hk2_mem, hk2_cos⟩ :=
    hboundary_zero lam2 0 ψR 1 hlam2 h0Λ hlam2_ne0 hg2 h0good hle2 h0_open_R
  have hk2_sin : Real.sin (ψR - φ k2) = 1 := hsin2 k2 hk2_mem hk2_cos
  have hk2_eq : k2 = cycOpp hs (cycPrev hs j) := by
    have hsin_prev : Real.sin (ψR - φ k2) = -Real.cos (φ (cycPrev hs j) - φ k2) := by
      have h1 : Real.cos (ψR - φ k2 - Real.pi / 2) = Real.sin (ψR - φ k2) := by
        rw [Real.cos_sub_pi_div_two]
      rw [← h1]
      have h2 : Real.cos (ψR - φ k2 - Real.pi / 2) =
          Real.cos ((φ k2 + Real.pi) - (φ j - θ j)) := by
        rw [show ψR - φ k2 - Real.pi / 2 = ((φ j - θ j) - (φ k2 + Real.pi)) + 2 * Real.pi by dsimp [ψR]; ring,
          Real.cos_add_two_pi, ← Real.cos_neg]
        congr 1; ring
      rw [h2, ← hcos_prev, ← Real.cos_neg]
      have h3 : -((φ k2 + Real.pi) - φ (cycPrev hs j)) = (φ (cycPrev hs j) - φ k2) - Real.pi := by ring
      rw [h3, Real.cos_sub_pi]
    rw [hsin_prev] at hk2_sin
    have hinner : ⟪dir (φ k2), dir (φ (cycPrev hs j))⟫ = -1 := by rw [inner_dir_dir]; linarith
    have heq : dir (φ k2) = dir (φ (cycOpp hs (cycPrev hs j))) := by
      rw [hun_opp]; exact eq_neg_of_norm_one_inner_eq_neg_one (norm_dir _) (norm_dir _) hinner
    exact hun_inj heq
  rw [hk2_eq] at hk2_mem
  have hA2_cases : A lam2 = {cycOpp hs (cycPrev hs j)} ∨
      A lam2 = {cycPrev hs (cycOpp hs (cycPrev hs j)), cycOpp hs (cycPrev hs j)} := by
    rcases hA_class lam2 hlam2 hg2 with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk] at hk2_mem ⊢; rw [Finset.mem_singleton] at hk2_mem; exact Or.inl (by rw [hk2_mem])
    · rw [hk] at hk2_mem ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hk2_mem
      rcases hk2_mem with h1 | h1
      · exfalso
        have hnj : cycNext hs (cycOpp hs (cycPrev hs j)) = cycOpp hs j := by
          rw [← cycOpp_cycNext, cycNext_cycPrev]
        have hmem_oj : cycOpp hs j ∈ A lam2 := by rw [hk, ← hnj, h1, cycNext_cycPrev]; simp
        have hle_oj := hle2 (cycOpp hs j) hmem_oj
        rw [hcos_opp] at hle_oj
        have hrew : ψR - φ j = (Real.pi / 2 - θ j) + Real.pi := by dsimp [ψR]; ring
        rw [hrew, Real.cos_add_pi, Real.cos_pi_div_two_sub, neg_neg] at hle_oj
        linarith [Real.sin_pos_of_pos_of_lt_pi (hθ_pos j) (hθ_lt_pi j)]
      · exact Or.inr (by rw [h1])
  rcases hA2_cases with hA2_half | hA2_vert
  · -- Subcase 2: `A lam2 = {opp (prev j)}`
    let ψR' : ℝ := φ j - θ j + Real.pi / 2
    obtain ⟨lam2', hlam2', hg2', hle2', hsin2', ε2', hε2', hopen2'⟩ := hex_ray ψR' 1 (Or.inl rfl)
    have hlam2'_ne2 : lam2' ≠ lam2 := by
      rintro rfl
      let e := min ε2' (Real.pi / 4) / 2
      have h := hopen2' e (by positivity)
        (lt_of_lt_of_le (show e < min ε2' (Real.pi / 4) by dsimp [e]; linarith [lt_min hε2' (show 0 < Real.pi / 4 by positivity)]) (min_le_left _ _))
        (cycOpp hs (cycPrev hs j)) (by rw [hA2_half]; simp)
      rw [hcos_opp, hcos_prev] at h
      have hrew : ψR' + 1 * e - (φ j - θ j) = e + Real.pi / 2 := by dsimp [ψR']; ring
      rw [hrew, Real.cos_add_pi_div_two, neg_neg] at h
      have he_lt : e < Real.pi / 4 :=
        lt_of_lt_of_le (show e < min ε2' (Real.pi / 4) by dsimp [e]; linarith [lt_min hε2' (show 0 < Real.pi / 4 by positivity)]) (min_le_right _ _)
      have hsp : 0 < Real.sin e := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      linarith
    have hlam2'_ne0 : lam2' ≠ 0 := by
      rintro rfl
      have h := hle2' j (by rw [hA0]; simp)
      have hrew : ψR' - φ j = Real.pi / 2 - θ j := by dsimp [ψR']; ring
      rw [hrew] at h
      have hpos : 0 < Real.cos (Real.pi / 2 - θ j) := cos_pos_of_abs_lt_pi_div_two (by linarith [hθ_lt_pi j]) (by linarith [hθ_pos j])
      linarith
    have h2_open_R' : ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε →
        ∀ k ∈ A lam2, Real.cos (ψR' - 1 * t - φ k) < 0 := by
      refine ⟨Real.pi, Real.pi_pos, fun t ht hlt k hk => ?_⟩
      rw [hA2_half, Finset.mem_singleton] at hk; subst hk; rw [hcos_opp, hcos_prev]
      have hrew : ψR' - 1 * t - (φ j - θ j) = Real.pi / 2 - t := by dsimp [ψR']; ring
      rw [hrew]; have hpos : 0 < Real.cos (Real.pi / 2 - t) := cos_pos_of_abs_lt_pi_div_two (by linarith) (by linarith); linarith
    obtain ⟨k2', hk2'_mem, hk2'_cos⟩ :=
      hboundary_zero lam2' lam2 ψR' 1 hlam2' hlam2 hlam2'_ne2 hg2' hg2 hle2' h2_open_R'
    have hk2'_sin : Real.sin (ψR' - φ k2') = 1 := hsin2' k2' hk2'_mem hk2'_cos
    have hk2'_eq : k2' = cycPrev hs j := by
      have h1 : Real.cos (ψR' - φ k2' - Real.pi / 2) = Real.sin (ψR' - φ k2') := by
        rw [Real.cos_sub_pi_div_two]
      rw [← h1] at hk2'_sin
      have h2 : Real.cos (ψR' - φ k2' - Real.pi / 2) = Real.cos (φ (cycPrev hs j) - φ k2') := by
        rw [← Real.cos_neg, ← Real.cos_neg (φ (cycPrev hs j) - φ k2'),
          show -(φ (cycPrev hs j) - φ k2') = φ k2' - φ (cycPrev hs j) by ring, hcos_prev]
        congr 1; dsimp [ψR']; ring
      rw [h2] at hk2'_sin
      have hinner : ⟪dir (φ k2'), dir (φ (cycPrev hs j))⟫ = 1 := by rw [inner_dir_dir]; exact hk2'_sin
      exact hun_inj (eq_of_norm_one_inner_eq_one (norm_dir _) (norm_dir _) hinner)
    rw [hk2'_eq] at hk2'_mem
    have h0_mid : ∀ k ∈ A 0, Real.cos ((φ j + Real.pi - θ j / 2) - φ k) < 0 := by
      intro k hk; rw [hA0, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | hk_eq
      · rw [hcos_prev]
        exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
      · rw [hk_eq]
        exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
    have hA2'_eq : A lam2' = {cycPrev hs (cycPrev hs j), cycPrev hs j} := by
      rcases hA_class lam2' hlam2' hg2' with ⟨k, hk⟩ | ⟨k, hk⟩
      · exfalso; rw [hk, Finset.mem_singleton] at hk2'_mem; rw [← hk2'_mem] at hk
        refine hdisj lam2' hlam2' 0 h0Λ hlam2'_ne0 hg2' h0good (φ j + Real.pi - θ j / 2) ⟨?_, h0_mid⟩
        intro k' hk'; rw [hk, Finset.mem_singleton] at hk'; rw [hk', hcos_prev]
        exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
      · rw [hk] at hk2'_mem ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hk2'_mem
        rcases hk2'_mem with h1 | h1
        · exfalso
          have hkeq : k = j := by rw [← cycNext_cycPrev hs k, ← h1, cycNext_cycPrev]
          rw [hkeq] at hk
          refine hdisj lam2' hlam2' 0 h0Λ hlam2'_ne0 hg2' h0good (φ j + Real.pi - θ j / 2) ⟨?_, h0_mid⟩
          intro k' hk'; rw [hk] at hk'; exact h0_mid k' (by rw [hA0]; exact hk')
        · rw [← h1]
    by_contra hlt_all; push Not at hlt_all
    have hlt_pair : θ (cycPrev hs j) + θ j < Real.pi := by linarith [hθ_pos (cycNext hs j)]
    let ψstar : ℝ := φ j + Real.pi - (θ j + θ (cycPrev hs j)) / 2
    refine hdisj lam2' hlam2' 0 h0Λ hlam2'_ne0 hg2' h0good ψstar ⟨?_, ?_⟩
    · intro k hk; rw [hA2'_eq, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · rw [hcos_prev (cycPrev hs j)]
        have hrew : Real.cos (ψstar - (φ (cycPrev hs j) - θ (cycPrev hs j))) =
            Real.cos ((ψstar + θ (cycPrev hs j)) - φ (cycPrev hs j)) := by congr 1; ring
        rw [hrew, hcos_prev j]
        exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith [hθ_pos j, hθ_pos (cycPrev hs j)])
          (by dsimp [ψstar]; linarith)
      · rw [hcos_prev j]
        exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith [hθ_pos j])
          (by dsimp [ψstar]; linarith [hθ_pos (cycPrev hs j)])
    · intro k hk; rw [hA0, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | hk_eq
      · rw [hcos_prev j]
        exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith [hθ_pos j])
          (by dsimp [ψstar]; linarith [hθ_pos (cycPrev hs j)])
      · rw [hk_eq]; exact cos_neg_of_mem_Ioo_pi_div_two (by dsimp [ψstar]; linarith)
          (by dsimp [ψstar]; linarith [hθ_pos j, hθ_pos (cycPrev hs j)])
  -- 3. Both `lam1` and `lam2` are vertex cones
  have hlam1_ne2 : lam1 ≠ lam2 := by
    intro heq
    have hmem : cycOpp hs j ∈ A lam2 := by rw [← heq, hA1_vert]; simp
    rw [hA2_vert, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1
    · have hj2 := j.2; have hval := congrArg Fin.val h1; simp only [cycOpp_val, cycPrev_val] at hval; split_ifs at hval <;> omega
    · have hj2 := j.2; have hval := congrArg Fin.val h1; simp only [cycOpp_val, cycPrev_val] at hval; split_ifs at hval <;> omega
  by_contra hlt_all; push Not at hlt_all
  let ψstar : ℝ := φ j + (θ (cycNext hs j) - θ j - θ (cycPrev hs j)) / 2
  refine hdisj lam1 hlam1 lam2 hlam2 hlam1_ne2 hg1 hg2 ψstar ⟨?_, ?_⟩
  · intro k hk; rw [hA1_vert, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [hcos_opp]
      have hpos : 0 < Real.cos (ψstar - φ j) := cos_pos_of_abs_lt_pi_div_two
        (by dsimp [ψstar]; linarith [hθ_pos (cycNext hs j)])
        (by dsimp [ψstar]; linarith [hθ_pos j, hθ_pos (cycPrev hs j)])
      linarith
    · rw [hcos_next (cycOpp hs j), ← cycOpp_cycNext, hθ_opp (cycNext hs j)]
      have hrew : Real.cos (ψstar - (φ (cycOpp hs j) + θ (cycNext hs j))) =
          Real.cos ((ψstar - θ (cycNext hs j)) - φ (cycOpp hs j)) := by congr 1; ring
      rw [hrew, hcos_opp]
      have hpos : 0 < Real.cos (ψstar - θ (cycNext hs j) - φ j) := cos_pos_of_abs_lt_pi_div_two
        (by dsimp [ψstar]; linarith)
        (by dsimp [ψstar]; linarith [hθ_pos j, hθ_pos (cycPrev hs j), hθ_pos (cycNext hs j)])
      linarith
  · intro k hk; rw [hA2_vert, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [hcos_prev (cycOpp hs (cycPrev hs j)), hθ_opp (cycPrev hs j)]
      have hrew : Real.cos (ψstar - (φ (cycOpp hs (cycPrev hs j)) - θ (cycPrev hs j))) =
          Real.cos ((ψstar + θ (cycPrev hs j)) - φ (cycOpp hs (cycPrev hs j))) := by congr 1; ring
      rw [hrew, hcos_opp, hcos_prev j]
      have hpos : 0 < Real.cos (ψstar + θ (cycPrev hs j) - (φ j - θ j)) := cos_pos_of_abs_lt_pi_div_two
        (by dsimp [ψstar]; linarith [hθ_pos (cycNext hs j), hθ_pos j, hθ_pos (cycPrev hs j)])
        (by dsimp [ψstar]; linarith)
      linarith
    · rw [hcos_opp, hcos_prev j]
      have hpos : 0 < Real.cos (ψstar - (φ j - θ j)) := cos_pos_of_abs_lt_pi_div_two
        (by dsimp [ψstar]; linarith [hθ_pos (cycNext hs j), hθ_pos j])
        (by dsimp [ψstar]; linarith [hθ_pos (cycPrev hs j)])
      linarith

/-- Local cone tiling around a generic point of vertical edge `j` yields
`π ≤ θ (prev j) + θ j + θ (next j)`. -/
lemma edge_triple_ge_pi {r s : ℕ} (hs : 2 ≤ s) {v : Fin r → E3} {i₀ : Fin r}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    {b₀ : Basis (Fin 3) ℝ E3}
    (hcov : ∀ x : E3, ∃ lam ∈ OMA.S_wp_in_parallelohedron.lattice b₀, x - lam ∈ zono v)
    (hpack : ∀ lam1 ∈ OMA.S_wp_in_parallelohedron.lattice b₀,
      ∀ lam2 ∈ OMA.S_wp_in_parallelohedron.lattice b₀, lam1 ≠ lam2 →
      Disjoint ((fun x => lam1 + x) '' interior (zono v)) ((fun x => lam2 + x) '' interior (zono v)))
    {ι : E2 → E3} {π : E3 → E2}
    (hι_inner : ∀ y z, ⟪ι y, z⟫ = ⟪y, π z⟫)
    (hι_v₀ : ∀ y, ⟪ι y, v i₀⟫ = 0)
    (hι_norm : ∀ y, ‖ι y‖ = ‖y‖)
    (hπ_ι : ∀ y, π (ι y) = y)
    (hπ_ne : ∀ i, i ≠ i₀ → π (v i) ≠ 0)
    {Uvert : Finset E2}
    (hU_orth : ∀ u ∈ Uvert, ∃ i : Fin r, i ≠ i₀ ∧ ⟪u, π (v i)⟫ = 0)
    (hU_of_orth : ∀ i : Fin r, i ≠ i₀ → ∀ u : E2, ‖u‖ = 1 → ⟪u, π (v i)⟫ = 0 → u ∈ Uvert)
    (hvert_normal : ∀ n ∈ normalSet v, ⟪n, v i₀⟫ = 0 → ∃ c : ℝ, 0 < c ∧ ∃ u ∈ Uvert, n = c • ι u)
    {φ θ : Fin (2 * s) → ℝ}
    (hφ_mem : ∀ k, φ k ∈ Set.Ioc (-Real.pi) Real.pi)
    (hφ_strict : StrictMono φ)
    (hφ_opp : ∀ k, φ (cycOpp hs k) = if k.1 < s then φ k + Real.pi else φ k - Real.pi)
    (hun_mem : ∀ k, dir (φ k) ∈ Uvert)
    (hun_surj : ∀ u ∈ Uvert, ∃ k : Fin (2 * s), dir (φ k) = u)
    (hθ_def : ∀ k, θ k = if k.1 = 0 then φ ⟨0, by omega⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩
      else φ k - φ (cycPrev hs k))
    (hθ_pos : ∀ k, 0 < θ k)
    (hθ_lt_pi : ∀ k, θ k < Real.pi)
    (hθ_opp : ∀ k, θ (cycOpp hs k) = θ k)
    (hdir_prev : ∀ k, dir (φ k - θ k) = dir (φ (cycPrev hs k)))
    (hdir_next : ∀ k, dir (φ k + θ (cycNext hs k)) = dir (φ (cycNext hs k)))
    (hcos_prev : ∀ k ψ, Real.cos (ψ - φ (cycPrev hs k)) = Real.cos (ψ - (φ k - θ k)))
    (hcos_next : ∀ k ψ, Real.cos (ψ - φ (cycNext hs k)) = Real.cos (ψ - (φ k + θ (cycNext hs k))))
    (hcos_opp : ∀ k ψ, Real.cos (ψ - φ (cycOpp hs k)) = -Real.cos (ψ - φ k))
    (j : Fin (2 * s)) :
    Real.pi ≤ θ (cycPrev hs j) + θ j + θ (cycNext hs j) := by
  classical
  let v₀ : E3 := v i₀
  let un : Fin (2 * s) → E2 := fun k => dir (φ k)
  have h2s : 0 < 2 * s := by omega
  let ψmid : ℝ := φ j - θ j / 2
  have hno_zero : ∀ (i : Fin r), i ≠ i₀ → ∀ t ∈ Set.Ioo (φ j - θ j) (φ j),
      ⟪dir t, π (v i)⟫ ≠ 0 := by
    intro i hi t ht hzero
    obtain ⟨k, hk⟩ := hun_surj (dir t) (hU_of_orth i hi (dir t) (norm_dir t) hzero)
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, h2s⟩ := by ext; exact hj0
      have hθ0 : θ j = φ ⟨0, h2s⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩ := by
        rw [hθ_def j]; simp [hj0]
      rw [hθ0, hj_eq] at ht
      by_cases htlo : -Real.pi < t
      · have htk : t = φ k := dir_inj_of_mem_Ioc
          ⟨htlo, le_trans ht.2.le (hφ_mem ⟨0, h2s⟩).2⟩ (hφ_mem k) hk.symm
        have hle : φ ⟨0, h2s⟩ ≤ φ k := hφ_strict.monotone (show (⟨0, h2s⟩ : Fin (2 * s)) ≤ k from Nat.zero_le k.1)
        linarith [ht.2]
      · push Not at htlo
        have htk : t + 2 * Real.pi = φ k := dir_inj_of_mem_Ioc
          ⟨by linarith [ht.1, (hφ_mem ⟨2 * s - 1, by omega⟩).1], by linarith⟩
          (hφ_mem k) (by rw [dir_add_two_pi]; exact hk.symm)
        have hle : φ k ≤ φ ⟨2 * s - 1, by omega⟩ :=
          hφ_strict.monotone (by change k.1 ≤ 2 * s - 1; omega)
        linarith [ht.1]
    · have hθj : θ j = φ j - φ (cycPrev hs j) := by rw [hθ_def j]; simp [hj0]
      rw [hθj] at ht
      have htk : t = φ k := dir_inj_of_mem_Ioc
        ⟨lt_trans (hφ_mem (cycPrev hs j)).1 (by linarith [ht.1]), le_trans ht.2.le (hφ_mem j).2⟩
        (hφ_mem k) hk.symm
      have hlt1 : (cycPrev hs j).1 < k.1 := hφ_strict.lt_iff_lt.mp (by linarith [ht.1])
      have hlt2 : k.1 < j.1 := hφ_strict.lt_iff_lt.mp (by linarith [ht.2])
      have hpval : (cycPrev hs j).1 = j.1 - 1 := by rw [cycPrev_val]; split_ifs; all_goals omega
      omega
  have hcont_dir : Continuous dir := by
    have : dir = fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t] := rfl
    rw [this]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi fun k => by fin_cases k <;> [exact Real.continuous_cos; exact Real.continuous_sin])
  have hsign_end : ∀ (i : Fin r), i ≠ i₀ → ∀ t0 : ℝ, (t0 = φ j ∨ t0 = φ j - θ j) →
      (if 0 ≤ ⟪dir ψmid, π (v i)⟫ then (1 : ℝ) else -1) * ⟪dir t0, π (v i)⟫ =
        |⟪dir t0, π (v i)⟫| := by
    intro i hi t0 ht0
    let g : ℝ → ℝ := fun t => ⟪dir t, π (v i)⟫
    have hg_cont : Continuous g := hcont_dir.inner continuous_const
    by_cases hz : g t0 = 0
    · change (if 0 ≤ g ψmid then (1 : ℝ) else -1) * g t0 = |g t0|; rw [hz]; simp
    · have hmid_ne : g ψmid ≠ 0 := hno_zero i hi ψmid ⟨by dsimp [ψmid]; linarith [hθ_pos j], by dsimp [ψmid]; linarith [hθ_pos j]⟩
      have hsame : (0 < g ψmid ∧ 0 < g t0) ∨ (g ψmid < 0 ∧ g t0 < 0) := by
        by_contra hdiff
        have h0in : (0 : ℝ) ∈ Set.Icc (min (g (min ψmid t0)) (g (max ψmid t0)))
            (max (g (min ψmid t0)) (g (max ψmid t0))) := by
          rcases ht0 with rfl | rfl
          · have hm1 : min ψmid (φ j) = ψmid := min_eq_left (by dsimp [ψmid]; linarith [hθ_pos j])
            have hm2 : max ψmid (φ j) = φ j := max_eq_right (by dsimp [ψmid]; linarith [hθ_pos j])
            rw [hm1, hm2]
            rcases lt_or_gt_of_ne hmid_ne with hm | hm <;> rcases lt_or_gt_of_ne hz with hr | hr
            · exact absurd (Or.inr ⟨hm, hr⟩) hdiff
            · simp [min_eq_left (by linarith : g ψmid ≤ g (φ j)), max_eq_right (by linarith : g ψmid ≤ g (φ j)), hm.le, hr.le]
            · simp [min_eq_right (by linarith : g (φ j) ≤ g ψmid), max_eq_left (by linarith : g (φ j) ≤ g ψmid), hm.le, hr.le]
            · exact absurd (Or.inl ⟨hm, hr⟩) hdiff
          · have hm1 : min ψmid (φ j - θ j) = φ j - θ j := min_eq_right (by dsimp [ψmid]; linarith [hθ_pos j])
            have hm2 : max ψmid (φ j - θ j) = ψmid := max_eq_left (by dsimp [ψmid]; linarith [hθ_pos j])
            rw [hm1, hm2]
            rcases lt_or_gt_of_ne hmid_ne with hm | hm <;> rcases lt_or_gt_of_ne hz with hl | hl
            · exact absurd (Or.inr ⟨hm, hl⟩) hdiff
            · simp [min_eq_right (by linarith : g ψmid ≤ g (φ j - θ j)), max_eq_left (by linarith : g ψmid ≤ g (φ j - θ j)), hm.le, hl.le]
            · simp [min_eq_left (by linarith : g (φ j - θ j) ≤ g ψmid), max_eq_right (by linarith : g (φ j - θ j) ≤ g ψmid), hm.le, hl.le]
            · exact absurd (Or.inl ⟨hm, hl⟩) hdiff
        have hsub : Set.Icc (min (g (min ψmid t0)) (g (max ψmid t0)))
            (max (g (min ψmid t0)) (g (max ψmid t0))) ⊆ g '' Set.Icc (min ψmid t0) (max ψmid t0) := by
          rcases le_total (g (min ψmid t0)) (g (max ψmid t0)) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle]
            exact intermediate_value_Icc (min_le_max) hg_cont.continuousOn
          · rw [min_eq_right hle, max_eq_left hle]
            exact intermediate_value_Icc' (min_le_max) hg_cont.continuousOn
        obtain ⟨t, ht, hgt⟩ := hsub h0in
        have hne_t0 : t ≠ t0 := fun he => hz (he ▸ hgt)
        rcases ht0 with rfl | rfl
        · have hm1 : min ψmid (φ j) = ψmid := min_eq_left (by dsimp [ψmid]; linarith [hθ_pos j])
          have hm2 : max ψmid (φ j) = φ j := max_eq_right (by dsimp [ψmid]; linarith [hθ_pos j])
          rw [hm1, hm2] at ht
          exact hno_zero i hi t ⟨by dsimp [ψmid] at ht; linarith [ht.1, hθ_pos j], lt_of_le_of_ne ht.2 hne_t0⟩ hgt
        · have hm1 : min ψmid (φ j - θ j) = φ j - θ j := min_eq_right (by dsimp [ψmid]; linarith [hθ_pos j])
          have hm2 : max ψmid (φ j - θ j) = ψmid := max_eq_left (by dsimp [ψmid]; linarith [hθ_pos j])
          rw [hm1, hm2] at ht
          exact hno_zero i hi t ⟨lt_of_le_of_ne ht.1 hne_t0.symm, by dsimp [ψmid] at ht; linarith [ht.2, hθ_pos j]⟩ hgt
      change (if 0 ≤ g ψmid then (1 : ℝ) else -1) * g t0 = |g t0|
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos h1.le, one_mul, abs_of_pos h2]
      · rw [if_neg (not_le.mpr h1), neg_one_mul, abs_of_neg h2]
  let σ : Fin r → ℝ := fun i => if 0 ≤ ⟪dir ψmid, π (v i)⟫ then 1 else -1
  let p_j : E3 := ∑ i ∈ Finset.univ.erase i₀, σ i • v i
  have hedge_mem : ∀ t : ℝ, |t| ≤ 1 → p_j + t • v₀ ∈ zono v := by
    intro t ht
    refine ⟨fun i => if i = i₀ then t else σ i, fun i => ?_, ?_⟩
    · dsimp only; split_ifs
      · exact ht
      · dsimp [σ]; split_ifs <;> norm_num
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte, add_comm]
      congr 1; refine Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  have hedge_j : ∀ t : ℝ, ⟪ι (un j), p_j + t • v₀⟫ = hVal v (ι (un j)) := by
    intro t
    rw [inner_add_right, real_inner_smul_right, hι_v₀, mul_zero, add_zero]
    dsimp [p_j, hVal]
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hι_v₀, abs_zero, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [real_inner_smul_right, hι_inner]
    exact hsign_end i (Finset.ne_of_mem_erase hi) (φ j) (Or.inl rfl)
  have hedge_prev : ∀ t : ℝ, ⟪ι (un (cycPrev hs j)), p_j + t • v₀⟫ = hVal v (ι (un (cycPrev hs j))) := by
    intro t
    rw [inner_add_right, real_inner_smul_right, hι_v₀, mul_zero, add_zero]
    dsimp [p_j, hVal]
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hι_v₀, abs_zero, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [real_inner_smul_right, hι_inner]; dsimp only [un]; rw [← hdir_prev j]
    exact hsign_end i (Finset.ne_of_mem_erase hi) (φ j - θ j) (Or.inr rfl)
  let R : ℝ := ‖p_j‖ + ‖v₀‖ + (∑ i : Fin r, ‖v i‖) + 2
  have hΛ_finite : ({lam : E3 | lam ∈ OMA.S_wp_in_parallelohedron.lattice b₀ ∧ ‖lam‖ ≤ R}).Finite :=
    lattice_inter_closedBall_finite b₀ R
  let Λ : Finset E3 := hΛ_finite.toFinset
  have hΛ_mem : ∀ lam, lam ∈ Λ ↔ lam ∈ OMA.S_wp_in_parallelohedron.lattice b₀ ∧ ‖lam‖ ≤ R := by
    intro lam; simp [Λ]
  have hzono_bound : ∀ z ∈ zono v, ‖z‖ ≤ ∑ i : Fin r, ‖v i‖ := by
    rintro z ⟨t, ht, rfl⟩
    calc ‖∑ i, t i • v i‖ ≤ ∑ i, ‖t i • v i‖ := norm_sum_le _ _
      _ = ∑ i, |t i| * ‖v i‖ := by simp [norm_smul]
      _ ≤ ∑ i, 1 * ‖v i‖ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ht i) (norm_nonneg _)
      _ = ∑ i, ‖v i‖ := by simp
  let badT : Finset ℝ :=
    (Λ ×ˢ (normalSet v).filter (fun n => ⟪n, v₀⟫ ≠ 0)).image
      (fun p => (hVal v p.2 - ⟪p.2, p_j - p.1⟫) / ⟪p.2, v₀⟫)
  obtain ⟨t₀, ht₀_mem, ht₀_good⟩ : ∃ t₀ ∈ Set.Ioo (-1 : ℝ) 1, t₀ ∉ (badT : Set ℝ) :=
    ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).sdiff badT.finite_toSet).nonempty
  let x : E3 := p_j + t₀ • v₀
  have hx_mem : x ∈ zono v := hedge_mem t₀ (abs_le.mpr ⟨ht₀_mem.1.le, ht₀_mem.2.le⟩)
  have hnonvert_strict : ∀ lam ∈ Λ, x - lam ∈ zono v →
      ∀ n ∈ normalSet v, ⟪n, v₀⟫ ≠ 0 → ⟪n, x - lam⟫ < hVal v n := by
    intro lam hlam hxsub n hn hnv
    refine lt_of_le_of_ne (inner_le_hVal_of_mem_zono hxsub n) fun heq => ht₀_good ?_
    rw [Finset.mem_coe]
    refine Finset.mem_image.mpr ⟨(lam, n), Finset.mem_product.mpr
      ⟨hlam, Finset.mem_filter.mpr ⟨hn, hnv⟩⟩, ?_⟩
    have hxsplit : x - lam = (p_j - lam) + t₀ • v₀ := by dsimp [x]; abel
    rw [hxsplit, inner_add_right, real_inner_smul_right] at heq
    have : t₀ * ⟪n, v₀⟫ = hVal v n - ⟪n, p_j - lam⟫ := by linarith
    rw [← this, mul_div_cancel_right₀ _ hnv]
  let A : E3 → Finset (Fin (2 * s)) := fun lam =>
    Finset.univ.filter (fun k => ⟪ι (un k), x - lam⟫ = hVal v (ι (un k)))
  have hA_class_raw : ∀ lam, x - lam ∈ zono v → (A lam).Nonempty →
      (∃ k, A lam = {k}) ∨ (∃ k, A lam = {cycPrev hs k, k}) := fun lam hxsub hne =>
    active_normals_class hs hι_inner hπ_ne hφ_mem hφ_strict hφ_opp
      hθ_def hθ_pos hdir_next (fun k => hU_orth (un k) (hun_mem k))
      hxsub (A lam) (fun k hk => (Finset.mem_filter.mp hk).2) hne
  have hA0 : A 0 = {cycPrev hs j, j} := by
    have hsub : {cycPrev hs j, j} ⊆ A 0 := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero]
      rcases hk with rfl | rfl
      · exact hedge_prev t₀
      · exact hedge_j t₀
    have hne_pj : cycPrev hs j ≠ j := by
      have hj2 := j.2; intro heq; have hval := congrArg Fin.val heq; simp only [cycPrev_val] at hval; split_ifs at hval <;> omega
    rcases hA_class_raw 0 (by simpa using hx_mem) ⟨j, hsub (by simp)⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h1 := hsub (by simp : cycPrev hs j ∈ ({cycPrev hs j, j} : Finset _))
      have h2 := hsub (by simp : j ∈ ({cycPrev hs j, j} : Finset _))
      rw [hk, Finset.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hne_pj
    · rw [hk] at hsub ⊢
      have h1 := hsub (by simp : cycPrev hs j ∈ ({cycPrev hs j, j} : Finset _))
      have h2 := hsub (by simp : j ∈ ({cycPrev hs j, j} : Finset _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h2 with rfl | rfl
      · rcases h1 with h1 | h1
        · exact absurd h1 hne_pj
        · have h2step : k = cycNext hs (cycNext hs k) := by
            have := congrArg (cycNext hs) (congrArg (cycNext hs) h1)
            rwa [cycNext_cycPrev, cycNext_cycPrev] at this
          have hk2 := k.2
          have hval := congrArg Fin.val h2step; simp only [cycNext_val] at hval; split_ifs at hval <;> omega
      · rfl
  have hlocal_int : ∀ lam ∈ Λ, x - lam ∈ zono v →
      ∃ δ : ℝ, 0 < δ ∧ ∀ y : E2, ‖y‖ < δ →
        (∀ k ∈ A lam, ⟪un k, y⟫ < 0) → (x + ι y) - lam ∈ interior (zono v) := by
    intro lam hlam hxsub
    let Nslack : Finset E3 := (normalSet v).filter (fun n => ⟪n, x - lam⟫ < hVal v n)
    have hother : ∀ n ∈ normalSet v, n ∉ Nslack → ∃ c : ℝ, 0 < c ∧ ∃ k ∈ A lam, n = c • ι (un k) := by
      intro n hn hns
      have hge : hVal v n ≤ ⟪n, x - lam⟫ := by
        by_contra hlt; exact hns (Finset.mem_filter.mpr ⟨hn, not_le.mp hlt⟩)
      have heq : ⟪n, x - lam⟫ = hVal v n := le_antisymm (inner_le_hVal_of_mem_zono hxsub n) hge
      have hnv₀ : ⟪n, v₀⟫ = 0 := by
        by_contra hne; exact (hnonvert_strict lam hlam hxsub n hn hne).ne heq
      obtain ⟨c, hc, u, huU, hnu⟩ := hvert_normal n hn hnv₀
      obtain ⟨k, rfl⟩ := hun_surj u huU
      refine ⟨c, hc, k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnu⟩
      rw [hnu, real_inner_smul_left, hVal_smul v hc.le] at heq; exact mul_left_cancel₀ hc.ne' heq
    have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ n ∈ Nslack, ∀ y : E2, ‖y‖ < δ →
        ⟪n, (x + ι y) - lam⟫ < hVal v n := by
      by_cases hemp : Nslack = ∅
      · exact ⟨1, one_pos, fun n hn => by rw [hemp] at hn; exact absurd hn (Finset.notMem_empty _)⟩
      · let margin : E3 → ℝ := fun n => (hVal v n - ⟪n, x - lam⟫) / (‖n‖ + 1)
        obtain ⟨n₀, hn₀, hmin⟩ := Finset.exists_min_image Nslack margin
          (Finset.nonempty_iff_ne_empty.mpr hemp)
        refine ⟨margin n₀, div_pos (sub_pos.mpr (Finset.mem_filter.mp hn₀).2) (by positivity),
          fun n hn y hy => ?_⟩
        have hsplit : (x + ι y) - lam = (x - lam) + ι y := by abel
        rw [hsplit, inner_add_right]
        have hcs : ⟪n, ι y⟫ ≤ ‖n‖ * ‖y‖ := by
          calc ⟪n, ι y⟫ ≤ |⟪n, ι y⟫| := le_abs_self _
            _ ≤ ‖n‖ * ‖ι y‖ := abs_real_inner_le_norm n (ι y)
            _ = ‖n‖ * ‖y‖ := by rw [hι_norm]
        have h1 : ‖y‖ < margin n := lt_of_lt_of_le hy (hmin n hn)
        have hn1 : 0 < ‖n‖ + 1 := by positivity
        have hm : (‖n‖ + 1) * ‖y‖ < hVal v n - ⟪n, x - lam⟫ := by
          have := mul_lt_mul_of_pos_left h1 hn1
          dsimp [margin] at this; rwa [mul_div_cancel₀ _ hn1.ne'] at this
        nlinarith [norm_nonneg y]
    obtain ⟨δ, hδ, hslack⟩ := hex_δ
    refine ⟨δ, hδ, fun y hy hcone => ?_⟩
    rw [mem_interior_zono_iff_normals hspan]
    intro n hn
    by_cases hns : n ∈ Nslack
    · exact hslack n hns y hy
    · obtain ⟨c, hc, k, hk, rfl⟩ := hother n hn hns
      have hsplit : (x + ι y) - lam = (x - lam) + ι y := by abel
      rw [hsplit, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        (Finset.mem_filter.mp hk).2, hVal_smul v hc.le, hι_inner, hπ_ι]
      nlinarith [hcone k hk]
  have hdisj_cones : ∀ lam1 ∈ Λ, ∀ lam2 ∈ Λ, lam1 ≠ lam2 →
      x - lam1 ∈ zono v → x - lam2 ∈ zono v →
      ∀ ψ : ℝ, ¬ ((∀ k ∈ A lam1, Real.cos (ψ - φ k) < 0) ∧
        (∀ k ∈ A lam2, Real.cos (ψ - φ k) < 0)) := by
    intro lam1 hlam1 lam2 hlam2 hne hx1 hx2 ψ ⟨h1, h2⟩
    obtain ⟨δ1, hδ1, hloc1⟩ := hlocal_int lam1 hlam1 hx1
    obtain ⟨δ2, hδ2, hloc2⟩ := hlocal_int lam2 hlam2 hx2
    let ε : ℝ := min δ1 δ2 / 2
    have hε : 0 < ε := by positivity
    let y : E2 := ε • dir ψ
    have hy1 : ‖y‖ < δ1 := by
      dsimp [y]; rw [norm_smul, Real.norm_of_nonneg hε.le, norm_dir, mul_one]
      exact lt_of_lt_of_le (show ε < min δ1 δ2 by dsimp [ε]; linarith [lt_min hδ1 hδ2]) (min_le_left _ _)
    have hy2 : ‖y‖ < δ2 := by
      dsimp [y]; rw [norm_smul, Real.norm_of_nonneg hε.le, norm_dir, mul_one]
      exact lt_of_lt_of_le (show ε < min δ1 δ2 by dsimp [ε]; linarith [lt_min hδ1 hδ2]) (min_le_right _ _)
    have hm1 : (x + ι y) - lam1 ∈ interior (zono v) := hloc1 y hy1 fun k hk => by
      dsimp [y]; rw [real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hε (by simpa [un, inner_dir_dir] using h1 k hk)
    have hm2 : (x + ι y) - lam2 ∈ interior (zono v) := hloc2 y hy2 fun k hk => by
      dsimp [y]; rw [real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hε (by simpa [un, inner_dir_dir] using h2 k hk)
    have hdisj := hpack lam1 ((hΛ_mem lam1).mp hlam1).1 lam2 ((hΛ_mem lam2).mp hlam2).1 hne
    exact Set.disjoint_left.mp hdisj
      ⟨(x + ι y) - lam1, hm1, add_sub_cancel _ _⟩ ⟨(x + ι y) - lam2, hm2, add_sub_cancel _ _⟩
  have h0Λ : (0 : E3) ∈ Λ := by
    rw [hΛ_mem]; refine ⟨Submodule.zero_mem _, ?_⟩; rw [norm_zero]
    have hsum_nn : 0 ≤ ∑ i : Fin r, ‖v i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    dsimp [R]; linarith [norm_nonneg p_j, norm_nonneg v₀]
  have hA_ne : ∀ lam ∈ Λ, x - lam ∈ zono v → (A lam).Nonempty := by
    intro lam hlam hxsub
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    by_cases hl0 : lam = 0
    · subst hl0; rw [hA0] at hemp; exact Finset.insert_ne_empty _ _ hemp
    · refine hdisj_cones lam hlam 0 h0Λ hl0 hxsub (by simpa using hx_mem)
        (φ j + Real.pi - θ j / 2) ⟨fun k hk => by rw [hemp] at hk; exact absurd hk (Finset.notMem_empty _), ?_⟩
      intro k hk; rw [hA0, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | hk_eq
      · rw [hcos_prev]
        exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
      · rw [hk_eq]; exact cos_neg_of_mem_Ioo_pi_div_two (by linarith [hθ_pos j, hθ_lt_pi j]) (by linarith [hθ_pos j, hθ_lt_pi j])
  have hcov_dir : ∀ ψ : ℝ, ∃ lam ∈ Λ, x - lam ∈ zono v ∧
      ∀ k ∈ A lam, Real.cos (ψ - φ k) ≤ 0 := by
    intro ψ
    let seq : ℕ → E3 := fun m => x + ((m + 1 : ℝ)⁻¹) • ι (dir ψ)
    have hex_lam : ∀ m : ℕ, ∃ lam ∈ Λ, seq m - lam ∈ zono v := by
      intro m
      obtain ⟨lam, hlamL, hmem⟩ := hcov (seq m)
      refine ⟨lam, (hΛ_mem lam).mpr ⟨hlamL, ?_⟩, hmem⟩
      have hseq_norm : ‖seq m‖ ≤ ‖p_j‖ + ‖v₀‖ + 1 := by
        dsimp [seq, x]
        have ht0_le : |t₀| ≤ 1 := abs_le.mpr ⟨ht₀_mem.1.le, ht₀_mem.2.le⟩
        have hinv_le : ((m + 1 : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        calc ‖p_j + t₀ • v₀ + ((m + 1 : ℝ)⁻¹) • ι (dir ψ)‖
            ≤ ‖p_j + t₀ • v₀‖ + ‖((m + 1 : ℝ)⁻¹) • ι (dir ψ)‖ := norm_add_le _ _
          _ ≤ (‖p_j‖ + ‖t₀ • v₀‖) + ((m + 1 : ℝ)⁻¹) * ‖ι (dir ψ)‖ := by
              gcongr
              · exact norm_add_le _ _
              · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          _ ≤ ‖p_j‖ + 1 * ‖v₀‖ + 1 * 1 := by
              rw [norm_smul, Real.norm_eq_abs, hι_norm, norm_dir]; nlinarith [norm_nonneg v₀]
          _ = ‖p_j‖ + ‖v₀‖ + 1 := by ring
      have hlam_eq : lam = seq m - (seq m - lam) := by abel
      rw [hlam_eq]
      calc ‖seq m - (seq m - lam)‖ ≤ ‖seq m‖ + ‖seq m - lam‖ := norm_sub_le _ _
        _ ≤ (‖p_j‖ + ‖v₀‖ + 1) + ∑ i : Fin r, ‖v i‖ := add_le_add hseq_norm (hzono_bound _ hmem)
        _ ≤ R := by dsimp [R]; linarith
    choose lamSeq hlamSeq_mem hlamSeq_zono using hex_lam
    obtain ⟨⟨lam, hlam⟩, hinf_sub⟩ := Finite.exists_infinite_fiber (fun m : ℕ => (⟨lamSeq m, hlamSeq_mem m⟩ : {u // u ∈ Λ}))
    have hinf : {m : ℕ | lamSeq m = lam}.Infinite := (Set.infinite_coe_iff.mp hinf_sub).mono fun m (hm : (⟨lamSeq m, hlamSeq_mem m⟩ : {u // u ∈ Λ}) = ⟨lam, hlam⟩) => congrArg Subtype.val hm
    have hxsub : x - lam ∈ zono v := by
      have htend : Filter.Tendsto (fun m : ℕ => seq m - lam) Filter.atTop (nhds (x - lam)) := by
        have h0 : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 := h0.smul_const (ι (dir ψ)); rw [zero_smul] at h1
        have h2 := h1.const_add (x - lam); rw [add_zero] at h2
        exact h2.congr fun m => by dsimp [seq]; abel
      have hfreq : ∃ᶠ m in Filter.atTop, seq m - lam ∈ zono v := by
        rw [Filter.frequently_atTop]; intro N
        obtain ⟨m, hmS, hge⟩ := hinf.exists_gt N
        exact ⟨m, hge.le, (show lamSeq m = lam from hmS) ▸ hlamSeq_zono m⟩
      exact (zono_compact v).isClosed.mem_of_frequently_of_tendsto hfreq htend
    refine ⟨lam, hlam, hxsub, fun k hk => ?_⟩
    obtain ⟨m, hmS, _⟩ := hinf.exists_gt 0
    have hzm : seq m - lam ∈ zono v := (show lamSeq m = lam from hmS) ▸ hlamSeq_zono m
    have hle := inner_le_hVal_of_mem_zono hzm (ι (un k))
    have hsplit : seq m - lam = (x - lam) + ((m + 1 : ℝ)⁻¹) • ι (dir ψ) := by dsimp [seq]; abel
    rw [hsplit, inner_add_right, (Finset.mem_filter.mp hk).2, real_inner_smul_right,
      hι_inner, hπ_ι] at hle
    have hcos : ⟪un k, dir ψ⟫ = Real.cos (ψ - φ k) := inner_dir_dir _ _
    rw [hcos] at hle
    have hpos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := by positivity
    nlinarith
  have hex_cone_at_ray : ∀ (ψ₀ sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∃ lam ∈ Λ, x - lam ∈ zono v ∧
        (∀ k ∈ A lam, Real.cos (ψ₀ - φ k) ≤ 0) ∧
        (∀ k ∈ A lam, Real.cos (ψ₀ - φ k) = 0 → Real.sin (ψ₀ - φ k) = sgn) ∧
        (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          ∀ k ∈ A lam, Real.cos (ψ₀ + sgn * ε - φ k) < 0) := by
    intro ψ₀ sgn hsgn
    choose lamSeq hlamSeq_mem hlamSeq_zono hlamSeq_cos using
      fun m : ℕ => hcov_dir (ψ₀ + sgn / (m + 1 : ℝ))
    obtain ⟨⟨lam, hlam⟩, hinf_sub⟩ :=
      Finite.exists_infinite_fiber (fun m : ℕ => (⟨lamSeq m, hlamSeq_mem m⟩ : {u // u ∈ Λ}))
    have hinf : {m : ℕ | lamSeq m = lam}.Infinite := (Set.infinite_coe_iff.mp hinf_sub).mono fun m (hm : (⟨lamSeq m, hlamSeq_mem m⟩ : {u // u ∈ Λ}) = ⟨lam, hlam⟩) => congrArg Subtype.val hm
    obtain ⟨m0, hm0, _⟩ := hinf.exists_gt 0
    have hxsub : x - lam ∈ zono v := (show lamSeq m0 = lam from hm0) ▸ hlamSeq_zono m0
    have hle0 : ∀ k ∈ A lam, Real.cos (ψ₀ - φ k) ≤ 0 := by
      intro k hk
      have htend : Filter.Tendsto (fun m : ℕ => Real.cos (ψ₀ + sgn / (m + 1 : ℝ) - φ k))
          Filter.atTop (nhds (Real.cos (ψ₀ - φ k))) := by
        have h0 : Filter.Tendsto (fun m : ℕ => sgn / (m + 1 : ℝ)) Filter.atTop (nhds 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul sgn
        have h1 := ((h0.const_add ψ₀).sub (tendsto_const_nhds (x := φ k))); rw [add_zero] at h1
        exact Real.continuous_cos.continuousAt.tendsto.comp h1
      have hfreq : ∃ᶠ m : ℕ in Filter.atTop, Real.cos (ψ₀ + sgn / ((m : ℝ) + 1) - φ k) ≤ 0 := by
        rw [Filter.frequently_atTop]; intro N
        obtain ⟨m, hmS, hge⟩ := hinf.exists_gt N
        have hm_eq : lamSeq m = lam := hmS
        refine ⟨m, hge.le, ?_⟩
        rw [← hm_eq] at hk
        exact hlamSeq_cos m k hk
      exact isClosed_Iic.mem_of_frequently_of_tendsto hfreq htend
    have hsin0 : ∀ k ∈ A lam, Real.cos (ψ₀ - φ k) = 0 → Real.sin (ψ₀ - φ k) = sgn := by
      intro k hk hcz
      obtain ⟨m, hmS, hm_gt⟩ := hinf.exists_gt 2
      have hm_eq : lamSeq m = lam := hmS
      have hcm : Real.cos (ψ₀ + sgn / (m + 1 : ℝ) - φ k) ≤ 0 := by
        rw [← hm_eq] at hk; exact hlamSeq_cos m k hk
      have hrew : ψ₀ + sgn / (m + 1 : ℝ) - φ k = (ψ₀ - φ k) + sgn / (m + 1 : ℝ) := by ring
      rw [hrew, Real.cos_add, hcz, zero_mul, zero_sub] at hcm
      have hsin_sq : Real.sin (ψ₀ - φ k) ^ 2 = 1 := by
        nlinarith [Real.cos_sq_add_sin_sq (ψ₀ - φ k), hcz]
      have hlt_pi : (m + 1 : ℝ)⁻¹ < Real.pi := by
        have hm3 : (3 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (show 3 ≤ m + 1 by omega)
        have hinv : (m + 1 : ℝ)⁻¹ ≤ 1 / 3 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hm3
        linarith [Real.pi_gt_three]
      have hsin_pos : 0 < Real.sin ((m + 1 : ℝ)⁻¹) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt_pi
      rcases hsgn with rfl | rfl
      · rw [one_div] at hcm
        rcases sq_eq_one_iff.mp hsin_sq with h1 | h1 <;> nlinarith
      · have hsm : Real.sin (-1 / (m + 1 : ℝ)) = -Real.sin ((m + 1 : ℝ)⁻¹) := by
          rw [neg_div, one_div, Real.sin_neg]
        rw [hsm] at hcm
        rcases sq_eq_one_iff.mp hsin_sq with h1 | h1 <;> nlinarith
    have hper : ∀ k ∈ A lam, ∃ δk : ℝ, 0 < δk ∧ ∀ ε : ℝ, 0 < ε → ε < δk →
        Real.cos (ψ₀ + sgn * ε - φ k) < 0 := by
      intro k hk
      by_cases hcz : Real.cos (ψ₀ - φ k) = 0
      · have hsz := hsin0 k hk hcz
        refine ⟨Real.pi / 2, by positivity, fun ε hε hlt => ?_⟩
        have hrew : ψ₀ + sgn * ε - φ k = (ψ₀ - φ k) + sgn * ε := by ring
        rw [hrew, Real.cos_add, hcz, zero_mul, zero_sub, hsz]
        have hsp : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
        rcases hsgn with rfl | rfl
        · rw [one_mul, one_mul]; linarith
        · rw [neg_one_mul, neg_one_mul, Real.sin_neg]; linarith
      · have hlt0 : Real.cos (ψ₀ - φ k) < 0 := lt_of_le_of_ne (hle0 k hk) hcz
        have hcont : ContinuousAt (fun ε : ℝ => Real.cos (ψ₀ + sgn * ε - φ k)) 0 :=
          Real.continuous_cos.continuousAt.comp
            (((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const).continuousAt)
        have hnhds : {ε : ℝ | Real.cos (ψ₀ + sgn * ε - φ k) < 0} ∈ nhds (0 : ℝ) :=
          hcont.preimage_mem_nhds (isOpen_gt' 0 |>.mem_nhds (by simpa using hlt0))
        obtain ⟨δk, hδk, hball⟩ := Metric.mem_nhds_iff.mp hnhds
        refine ⟨δk, hδk, fun ε hε hlt => hball ?_⟩
        rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hε]; exact hlt
    choose δf hδf_pos hδf_ok using hper
    obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image (A lam)
      (fun k => if h : k ∈ A lam then δf k h else 1) (hA_ne lam hlam hxsub)
    refine ⟨lam, hlam, hxsub, hle0, hsin0, δf k0 hk0, hδf_pos k0 hk0, fun ε hε hlt k hk => ?_⟩
    have hle := hmin k hk; simp only [hk0, hk, ↓reduceDIte] at hle
    exact hδf_ok k hk ε hε (lt_of_lt_of_le hlt hle)
  exact cone_triple_ge_pi hs hφ_mem hφ_strict hφ_opp hθ_pos hθ_lt_pi hθ_opp
    hcos_prev hcos_next hcos_opp j h0Λ (by simpa using hx_mem) hA0 hA_ne
    (fun lam hlam hxsub => hA_class_raw lam hxsub (hA_ne lam hlam hxsub))
    hdisj_cones hex_cone_at_ray

/-- Venkov belt theorem in dimension 3: through any generator `v i₀` of a lattice-tiling
zonotope with pairwise non-parallel nonzero generators, at most 3 distinct planes are spanned
by `v i₀` and another generator. -/
theorem belt_le_three {r : ℕ} {v : Fin r → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hpar : OMA.S_wp_in_parallelohedron.IsParallelohedron (zono v))
    (i₀ : Fin r) :
    ¬ ∃ f : Fin 4 → Fin r, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0 := by
  classical
  obtain ⟨_, _, b₀, hcov, hpack⟩ := hpar
  let v₀ : E3 := v i₀
  have hv₀ : v₀ ≠ 0 := hv_ne i₀
  obtain ⟨e1, e2, he11, he22, he12, he1v₀, he2v₀, hframe⟩ := orth_frame_exists hv₀
  let ι : E2 → E3 := fun y => y 0 • e1 + y 1 • e2
  let π : E3 → E2 := fun z => WithLp.toLp 2 ![⟪e1, z⟫, ⟪e2, z⟫]
  have hι_inner : ∀ (y : E2) (z : E3), ⟪ι y, z⟫ = ⟪y, π z⟫ := by
    intro y z; rw [inner_E2]
    change ⟪y 0 • e1 + y 1 • e2, z⟫ = y 0 * ⟪e1, z⟫ + y 1 * ⟪e2, z⟫
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hι_v₀ : ∀ y : E2, ⟪ι y, v₀⟫ = 0 := by
    intro y; change ⟪y 0 • e1 + y 1 • e2, v₀⟫ = 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he1v₀, he2v₀]; ring
  have hι_norm : ∀ y : E2, ‖ι y‖ = ‖y‖ := by
    intro y
    have he21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact he12
    have hsq : ‖ι y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_E2]
      change ⟪y 0 • e1 + y 1 • e2, y 0 • e1 + y 1 • e2⟫ = y 0 * y 0 + y 1 * y 1
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        he11, he22, he12, he21]; ring
    nlinarith [norm_nonneg (ι y), norm_nonneg y]
  have hπ_ι : ∀ y : E2, π (ι y) = y := by
    intro y; ext m; fin_cases m
    · change ⟪e1, y 0 • e1 + y 1 • e2⟫ = y 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, he11, he12]; ring
    · change ⟪e2, y 0 • e1 + y 1 • e2⟫ = y 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm e1 e2, he12, he22]; ring
  have hι_π_of_orth : ∀ z : E3, ⟪z, v₀⟫ = 0 → ι (π z) = z := fun z hz => hframe z hz
  have hι_smul : ∀ (c : ℝ) (y : E2), ι (c • y) = c • ι y := by
    intro c y; dsimp [ι]; rw [smul_add, smul_smul, smul_smul]
  have hπ_ne : ∀ i : Fin r, i ≠ i₀ → π (v i) ≠ 0 := by
    intro i hi h0
    have he1z : ⟪e1, v i⟫ = 0 := by have := congrArg (fun z : E2 => z 0) h0; simpa [π] using this
    have he2z : ⟪e2, v i⟫ = 0 := by have := congrArg (fun z : E2 => z 1) h0; simpa [π] using this
    have hWorth : v i ∈ (Submodule.span ℝ {v₀})ᗮᗮ := by
      rw [Submodule.mem_orthogonal']
      intro w hw
      have hwrepr := hframe w (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw)
      rw [← hwrepr, real_inner_comm, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        he1z, he2z]; ring
    rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hWorth
    obtain ⟨c, hc⟩ := hWorth
    exact hv_nonpar i₀ i hi.symm ((cross3_eq_zero_iff hv₀).mpr ⟨c, hc.symm⟩)
  -- Unit vertical normals in `E2`
  let rot90 : E2 → E2 := fun y => WithLp.toLp 2 ![-y 1, y 0]
  have hrot90_orth : ∀ y : E2, ⟪rot90 y, y⟫ = 0 := by
    intro y; rw [inner_E2]; change (-y 1) * y 0 + y 0 * y 1 = 0; ring
  have hrot90_norm : ∀ y : E2, ‖rot90 y‖ = ‖y‖ := by
    intro y
    have hsq : ‖rot90 y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_E2, inner_E2]
      change (-y 1) * (-y 1) + y 0 * y 0 = y 0 * y 0 + y 1 * y 1; ring
    nlinarith [norm_nonneg (rot90 y), norm_nonneg y]
  let uOf : Fin r → E2 := fun i => (‖π (v i)‖⁻¹) • rot90 (π (v i))
  let Uvert : Finset E2 :=
    ((Finset.univ.erase i₀).image uOf) ∪ ((Finset.univ.erase i₀).image (fun i => -uOf i))
  have hU_norm : ∀ u ∈ Uvert, ‖u‖ = 1 := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
      have hne : ‖π (v i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hπ_ne i (Finset.ne_of_mem_erase hi))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hrot90_norm]
      exact inv_mul_cancel₀ hne
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
      have hne : ‖π (v i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hπ_ne i (Finset.ne_of_mem_erase hi))
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hrot90_norm]
      exact inv_mul_cancel₀ hne
  have hU_neg : ∀ u ∈ Uvert, -u ∈ Uvert := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
      rw [neg_neg]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have hU_orth : ∀ u ∈ Uvert, ∃ i : Fin r, i ≠ i₀ ∧ ⟪u, π (v i)⟫ = 0 := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
      exact ⟨i, Finset.ne_of_mem_erase hi, by dsimp [uOf]; rw [real_inner_smul_left, hrot90_orth, mul_zero]⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
      exact ⟨i, Finset.ne_of_mem_erase hi, by
        dsimp [uOf]; rw [inner_neg_left, real_inner_smul_left, hrot90_orth, mul_zero, neg_zero]⟩
  have hU_of_orth : ∀ (i : Fin r), i ≠ i₀ → ∀ u : E2, ‖u‖ = 1 → ⟪u, π (v i)⟫ = 0 → u ∈ Uvert := by
    intro i hi u hu1 huo
    have hne : π (v i) ≠ 0 := hπ_ne i hi
    have h1 : u 0 * (π (v i)) 0 + u 1 * (π (v i)) 1 = 0 := by rwa [inner_E2] at huo
    have h2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have := congrArg (fun x => x ^ 2) hu1; rw [← real_inner_self_eq_norm_sq, inner_E2] at this; linarith
    have h3 : (π (v i)) 0 ^ 2 + (π (v i)) 1 ^ 2 = ‖π (v i)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_E2]; ring
    have hsq : (u 0 * (π (v i)) 1 - u 1 * (π (v i)) 0) ^ 2 = ‖π (v i)‖ ^ 2 := by nlinarith
    have hpm : u 0 * (π (v i)) 1 - u 1 * (π (v i)) 0 = ‖π (v i)‖ ∨
        u 0 * (π (v i)) 1 - u 1 * (π (v i)) 0 = -‖π (v i)‖ := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    have hn0 : ‖π (v i)‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have hmem_erase : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
    rcases hpm with hp | hm
    · have heq : u = -uOf i := by
        ext k; fin_cases k
        · change u 0 = -(‖π (v i)‖⁻¹ * -(π (v i)) 1)
          apply mul_left_cancel₀ (pow_ne_zero 2 hn0)
          have hrhs : ‖π (v i)‖ ^ 2 * -(‖π (v i)‖⁻¹ * -(π (v i)) 1) = ‖π (v i)‖ * (π (v i)) 1 := by
            field_simp [hn0]
          rw [hrhs, ← h3]; linear_combination (π (v i)) 0 * h1 + (π (v i)) 1 * hp
        · change u 1 = -(‖π (v i)‖⁻¹ * (π (v i)) 0)
          apply mul_left_cancel₀ (pow_ne_zero 2 hn0)
          have hrhs : ‖π (v i)‖ ^ 2 * -(‖π (v i)‖⁻¹ * (π (v i)) 0) = -(‖π (v i)‖ * (π (v i)) 0) := by
            field_simp [hn0]
          rw [hrhs, ← h3]; linear_combination (π (v i)) 1 * h1 - (π (v i)) 0 * hp
      rw [heq]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hmem_erase, rfl⟩)
    · have heq : u = uOf i := by
        ext k; fin_cases k
        · change u 0 = ‖π (v i)‖⁻¹ * -(π (v i)) 1
          apply mul_left_cancel₀ (pow_ne_zero 2 hn0)
          have hrhs : ‖π (v i)‖ ^ 2 * (‖π (v i)‖⁻¹ * -(π (v i)) 1) = -(‖π (v i)‖ * (π (v i)) 1) := by
            field_simp [hn0]
          rw [hrhs, ← h3]; linear_combination (π (v i)) 0 * h1 + (π (v i)) 1 * hm
        · change u 1 = ‖π (v i)‖⁻¹ * (π (v i)) 0
          apply mul_left_cancel₀ (pow_ne_zero 2 hn0)
          have hrhs : ‖π (v i)‖ ^ 2 * (‖π (v i)‖⁻¹ * (π (v i)) 0) = ‖π (v i)‖ * (π (v i)) 0 := by
            field_simp [hn0]
          rw [hrhs, ← h3]; linear_combination (π (v i)) 1 * h1 - (π (v i)) 0 * hm
      rw [heq]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hmem_erase, rfl⟩)
  have hvert_normal : ∀ n ∈ normalSet v, ⟪n, v₀⟫ = 0 →
      ∃ c : ℝ, 0 < c ∧ ∃ u ∈ Uvert, n = c • ι u := by
    intro n hn hnv₀
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hn
    obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hmem
    have hπn_ne : π (cross3 (v a) (v b)) ≠ 0 := by
      intro h0; apply hne
      have := hι_π_of_orth (cross3 (v a) (v b)) hnv₀
      rw [h0] at this; simpa [ι] using this.symm
    have hab : a ≠ b := by rintro rfl; exact hne (cross3_self _)
    have hex_ne : ∃ k : Fin r, k ≠ i₀ ∧ ⟪cross3 (v a) (v b), v k⟫ = 0 := by
      by_cases ha : a = i₀
      · exact ⟨b, fun hb => hab (ha.trans hb.symm), inner_cross3_right _ _⟩
      · exact ⟨a, ha, inner_cross3_left _ _⟩
    obtain ⟨k, hk, hko⟩ := hex_ne
    let c : ℝ := ‖π (cross3 (v a) (v b))‖
    have hc : 0 < c := norm_pos_iff.mpr hπn_ne
    let u : E2 := c⁻¹ • π (cross3 (v a) (v b))
    have hu1 : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
      exact inv_mul_cancel₀ hc.ne'
    have huo : ⟪u, π (v k)⟫ = 0 := by
      dsimp [u]; rw [real_inner_smul_left, ← hι_inner, hι_π_of_orth _ hnv₀, hko, mul_zero]
    refine ⟨c, hc, u, hU_of_orth k hk u hu1 huo, ?_⟩
    rw [← hι_smul]
    have hcu : c • u = π (cross3 (v a) (v b)) := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    rw [hcu, hι_π_of_orth _ hnv₀]
  let Ulo : Finset E2 := Uvert.filter (fun u => (toC u).arg ≤ 0)
  let s : ℕ := Ulo.card
  have hUlo_neg : ∀ u ∈ Uvert, (toC u).arg ≤ 0 ↔ 0 < (toC (-u)).arg := by
    intro u hu
    have hne : toC u ≠ 0 := toC_ne_zero (norm_ne_zero_iff.mp (by rw [hU_norm u hu]; norm_num))
    have htoCneg : toC (-u) = -(toC u) := by apply Complex.ext <;> simp [toC]
    rw [htoCneg]
    constructor
    · intro hle; rw [arg_neg_of_le_zero hne hle]; linarith [Complex.neg_pi_lt_arg (toC u)]
    · intro hpos; by_contra hgt; push Not at hgt; rw [arg_neg_of_pos hgt] at hpos
      linarith [Complex.arg_le_pi (toC u)]
  rintro ⟨f, hf_ne, hf_noncop⟩
  have hs_ge4 : 4 ≤ s := by
    let g : Fin 4 → E2 := fun a => if (toC (uOf (f a))).arg ≤ 0 then uOf (f a) else -uOf (f a)
    have hg_mem : ∀ a : Fin 4, g a ∈ Ulo := by
      intro a
      have hfa : f a ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hf_ne a, Finset.mem_univ _⟩
      have huU : uOf (f a) ∈ Uvert := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f a, hfa, rfl⟩)
      dsimp [g]; split_ifs with h
      · exact Finset.mem_filter.mpr ⟨huU, h⟩
      · exact Finset.mem_filter.mpr ⟨hU_neg _ huU,
          (hUlo_neg (-uOf (f a)) (hU_neg _ huU)).mpr (by simpa using lt_of_not_ge h)⟩
    have hg_inj : Function.Injective g := by
      intro a b hab; by_contra hne
      have hga : ⟪g a, π (v (f a))⟫ = 0 := by
        dsimp [g]; split_ifs
        · dsimp [uOf]; rw [real_inner_smul_left, hrot90_orth, mul_zero]
        · dsimp [uOf]; rw [inner_neg_left, real_inner_smul_left, hrot90_orth, mul_zero, neg_zero]
      have hgb : ⟪g b, π (v (f b))⟫ = 0 := by
        dsimp [g]; split_ifs
        · dsimp [uOf]; rw [real_inner_smul_left, hrot90_orth, mul_zero]
        · dsimp [uOf]; rw [inner_neg_left, real_inner_smul_left, hrot90_orth, mul_zero, neg_zero]
      rw [← hab] at hgb
      have hga1 : ‖g a‖ = 1 := hU_norm _ (Finset.mem_filter.mp (hg_mem a)).1
      have hιg_ne : ι (g a) ≠ 0 := by
        intro h0; have := hι_norm (g a); rw [h0, norm_zero, hga1] at this; norm_num at this
      have hcr : cross3 (v i₀) (v (f a)) ≠ 0 := hv_nonpar i₀ (f a) (hf_ne a).symm
      obtain ⟨c, hc⟩ := collin_of_orth_cross3 hcr (hι_v₀ (g a)) (by rw [hι_inner]; exact hga)
      have hc0 : c ≠ 0 := by rintro rfl; exact hιg_ne (by simpa using hc)
      have hzb : ⟪ι (g a), v (f b)⟫ = 0 := by rw [hι_inner]; exact hgb
      rw [hc, real_inner_smul_left] at hzb
      exact hf_noncop a b hne ((mul_eq_zero.mp hzb).resolve_left hc0)
    have hcard : 4 = (Finset.univ.image g).card := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
    have hsub : Finset.univ.image g ⊆ Ulo := by
      intro u hu; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu; exact hg_mem a
    have := Finset.card_le_card hsub; omega
  have hs_ge2 : 2 ≤ s := by omega
  have h2s_pos : 0 < 2 * s := by omega
  let alo : Finset ℝ := Ulo.image (fun u => (toC u).arg)
  have halo_card : alo.card = s := by
    apply Finset.card_image_of_injOn
    intro u₁ hu₁ u₂ hu₂ harg
    have h1 := dir_arg_of_norm_one (hU_norm u₁ (Finset.mem_filter.mp hu₁).1)
    have h2 := dir_arg_of_norm_one (hU_norm u₂ (Finset.mem_filter.mp hu₂).1)
    dsimp at harg; rw [← h1, ← h2, harg]
  let φlo : Fin s ↪o ℝ := alo.orderEmbOfFin halo_card
  have hφlo_mem : ∀ k : Fin s, φlo k ∈ Set.Ioc (-Real.pi) 0 := by
    intro k
    obtain ⟨u, hu, harg⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem alo halo_card k)
    rw [← harg]; exact ⟨Complex.neg_pi_lt_arg _, (Finset.mem_filter.mp hu).2⟩
  have hφlo_dir : ∀ k : Fin s, dir (φlo k) ∈ Ulo := by
    intro k
    obtain ⟨u, hu, harg⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem alo halo_card k)
    rw [← harg, dir_arg_of_norm_one (hU_norm u (Finset.mem_filter.mp hu).1)]; exact hu
  let φ : Fin (2 * s) → ℝ := fun j =>
    if h : j.1 < s then φlo ⟨j.1, h⟩ else φlo ⟨j.1 - s, by omega⟩ + Real.pi
  let un : Fin (2 * s) → E2 := fun j => dir (φ j)
  have hφ_mem : ∀ j, φ j ∈ Set.Ioc (-Real.pi) Real.pi := by
    intro j; dsimp [φ]; split_ifs with h
    · have := hφlo_mem ⟨j.1, h⟩; exact ⟨this.1, le_trans this.2 Real.pi_pos.le⟩
    · have := hφlo_mem ⟨j.1 - s, by omega⟩; exact ⟨by linarith [this.1, Real.pi_pos], by linarith [this.2]⟩
  have hφ_strict : StrictMono φ := by
    intro a b hab; dsimp [φ]; split_ifs with ha hb hb
    · exact φlo.strictMono hab
    · linarith [(hφlo_mem ⟨a.1, ha⟩).2, (hφlo_mem ⟨b.1 - s, by omega⟩).1]
    · omega
    · linarith [φlo.strictMono (show (⟨a.1 - s, by omega⟩ : Fin s) < ⟨b.1 - s, by omega⟩ from
        by change a.1 - s < b.1 - s; omega)]
  have hφ_opp : ∀ j : Fin (2 * s),
      φ (cycOpp hs_ge2 j) = if j.1 < s then φ j + Real.pi else φ j - Real.pi := by
    intro ⟨j, hj⟩
    by_cases h : j < s
    · have ho : (cycOpp hs_ge2 ⟨j, hj⟩).1 = j + s := by rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
      simp only [φ, h, ↓reduceDIte, ↓reduceIte, ho, show ¬ j + s < s by omega, add_tsub_cancel_right]
    · have ho : (cycOpp hs_ge2 ⟨j, hj⟩).1 = j - s := by rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
      simp only [φ, h, ↓reduceDIte, ↓reduceIte, ho, show j - s < s by omega, add_sub_cancel_right]
  have hun_opp : ∀ j, un (cycOpp hs_ge2 j) = -un j := by
    intro j; dsimp [un]; rw [hφ_opp j]; split_ifs
    · exact dir_add_pi _
    · exact dir_sub_pi _
  have hun_mem : ∀ j, un j ∈ Uvert := by
    intro j; dsimp [un, φ]; split_ifs with h
    · exact (Finset.mem_filter.mp (hφlo_dir ⟨j.1, h⟩)).1
    · rw [dir_add_pi]; exact hU_neg _ (Finset.mem_filter.mp (hφlo_dir ⟨j.1 - s, by omega⟩)).1
  have hun_surj : ∀ u ∈ Uvert, ∃ j : Fin (2 * s), un j = u := by
    intro u hu
    by_cases hle : (toC u).arg ≤ 0
    · have hmem : (toC u).arg ∈ alo :=
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hle⟩, rfl⟩
      have hmem' : (toC u).arg ∈ (alo : Set ℝ) := hmem
      rw [← Finset.range_orderEmbOfFin alo halo_card] at hmem'
      obtain ⟨k, hk⟩ := hmem'
      refine ⟨⟨k.1, by omega⟩, ?_⟩
      change dir (if h : k.1 < s then φlo ⟨k.1, h⟩ else φlo ⟨k.1 - s, _⟩ + Real.pi) = u
      rw [dif_pos k.2, Fin.eta, hk]
      exact dir_arg_of_norm_one (hU_norm u hu)
    · have hneg_lo : -u ∈ Ulo := Finset.mem_filter.mpr
        ⟨hU_neg u hu, (hUlo_neg (-u) (hU_neg u hu)).mpr (by simpa using lt_of_not_ge hle)⟩
      have hmem : (toC (-u)).arg ∈ (alo : Set ℝ) := Finset.mem_image.mpr ⟨-u, hneg_lo, rfl⟩
      rw [← Finset.range_orderEmbOfFin alo halo_card] at hmem
      obtain ⟨k, hk⟩ := hmem
      refine ⟨⟨k.1 + s, by omega⟩, ?_⟩
      change dir (if h : k.1 + s < s then φlo ⟨k.1 + s, h⟩ else φlo ⟨k.1 + s - s, _⟩ + Real.pi) = u
      rw [dif_neg (by omega), show (⟨k.1 + s - s, by omega⟩ : Fin s) = k from by ext; dsimp only; omega, hk,
        dir_add_pi, dir_arg_of_norm_one (hU_norm (-u) (hU_neg u hu)), neg_neg]
  let θ : Fin (2 * s) → ℝ := fun j =>
    if j.1 = 0 then φ ⟨0, h2s_pos⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩
    else φ j - φ (cycPrev hs_ge2 j)
  have hθ_pos : ∀ j, 0 < θ j := by
    intro j; dsimp [θ]; split_ifs with h0
    · linarith [(hφ_mem ⟨0, h2s_pos⟩).1, (hφ_mem ⟨2 * s - 1, by omega⟩).2]
    · have hlt : cycPrev hs_ge2 j < j := by
        change (cycPrev hs_ge2 j).1 < j.1; rw [cycPrev_val]; split_ifs; all_goals omega
      linarith [hφ_strict hlt]
  have hθ_lt_pi : ∀ j, θ j < Real.pi := by
    intro j; dsimp [θ]; split_ifs with h0
    · have hlast : φ ⟨2 * s - 1, by omega⟩ = φ ⟨s - 1, by omega⟩ + Real.pi := by
        have := hφ_opp ⟨s - 1, by omega⟩
        have ho : cycOpp hs_ge2 ⟨s - 1, by omega⟩ = ⟨2 * s - 1, by omega⟩ := by
          ext; rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
        rw [ho] at this; simpa [show s - 1 < s by omega] using this
      linarith [hφ_strict (show (⟨0, h2s_pos⟩ : Fin (2 * s)) < ⟨s - 1, by omega⟩ from by change 0 < s - 1; omega)]
    · by_cases hjs : j.1 < s
      · have h1 := (hφ_mem (cycPrev hs_ge2 j)).1
        have h2 : φ j ≤ 0 := by dsimp [φ]; simp only [hjs, ↓reduceDIte]; exact (hφlo_mem ⟨j.1, hjs⟩).2
        linarith
      · by_cases hjeq : j.1 = s
        · have hp : cycPrev hs_ge2 j = ⟨s - 1, by omega⟩ := by ext; rw [cycPrev_val]; dsimp only; split_ifs; all_goals omega
          have hj_eq : j = cycOpp hs_ge2 ⟨0, h2s_pos⟩ := by ext; rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
          have hφj : φ j = φ ⟨0, h2s_pos⟩ + Real.pi := by rw [hj_eq, hφ_opp]; simp only [show 0 < s by omega, ↓reduceIte]
          rw [hp, hφj]
          linarith [hφ_strict (show (⟨0, h2s_pos⟩ : Fin (2 * s)) < ⟨s - 1, by omega⟩ from by change 0 < s - 1; omega)]
        · have hp : cycPrev hs_ge2 j = ⟨j.1 - 1, by omega⟩ := by ext; rw [cycPrev_val]; dsimp only; split_ifs; all_goals omega
          rw [hp]; dsimp [φ]
          simp only [show ¬ j.1 < s by omega, show ¬ j.1 - 1 < s by omega, ↓reduceDIte]
          linarith [(hφlo_mem ⟨j.1 - 1 - s, by omega⟩).1, (hφlo_mem ⟨j.1 - s, by omega⟩).2]
  have hθ_opp : ∀ j, θ (cycOpp hs_ge2 j) = θ j := by
    intro ⟨j, hj⟩
    by_cases h0 : j = 0
    · subst h0
      have ho : cycOpp hs_ge2 ⟨0, hj⟩ = ⟨s, by omega⟩ := by ext; rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
      have hpo : cycPrev hs_ge2 ⟨s, by omega⟩ = ⟨s - 1, by omega⟩ := by ext; rw [cycPrev_val]; dsimp only; split_ifs; all_goals omega
      have hlast : φ ⟨2 * s - 1, by omega⟩ = φ ⟨s - 1, by omega⟩ + Real.pi := by
        have := hφ_opp ⟨s - 1, by omega⟩
        have h' : cycOpp hs_ge2 ⟨s - 1, by omega⟩ = ⟨2 * s - 1, by omega⟩ := by
          ext; rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
        rw [h'] at this; simpa [show s - 1 < s by omega] using this
      have hs_val : φ ⟨s, by omega⟩ = φ ⟨0, hj⟩ + Real.pi := by
        have := hφ_opp ⟨0, hj⟩; rw [ho] at this; simpa [show 0 < s by omega] using this
      dsimp [θ]; simp only [ho, show s ≠ 0 by omega, ↓reduceIte, hpo, hs_val, hlast]; ring
    · by_cases hjs : j = s
      · subst hjs
        have ho : cycOpp hs_ge2 ⟨s, hj⟩ = ⟨0, h2s_pos⟩ := by ext; rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
        have hp : cycPrev hs_ge2 ⟨s, hj⟩ = ⟨s - 1, by omega⟩ := by ext; rw [cycPrev_val]; dsimp only; split_ifs; all_goals omega
        have hlast : φ ⟨2 * s - 1, by omega⟩ = φ ⟨s - 1, by omega⟩ + Real.pi := by
          have := hφ_opp ⟨s - 1, by omega⟩
          have h' : cycOpp hs_ge2 ⟨s - 1, by omega⟩ = ⟨2 * s - 1, by omega⟩ := by
            ext; rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
          rw [h'] at this; simpa [show s - 1 < s by omega] using this
        have hs_val : φ ⟨s, hj⟩ = φ ⟨0, h2s_pos⟩ + Real.pi := by
          have := hφ_opp ⟨0, h2s_pos⟩
          have h' : cycOpp hs_ge2 ⟨0, h2s_pos⟩ = ⟨s, hj⟩ := by ext; rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
          rw [h'] at this; simpa [show 0 < s by omega] using this
        dsimp [θ]; simp only [ho, ↓reduceIte, show s ≠ 0 by omega, hp, hs_val, hlast]; ring
      · have hone : (cycOpp hs_ge2 ⟨j, hj⟩).1 ≠ 0 := by rw [cycOpp_val]; dsimp only; split_ifs; all_goals omega
        have hprev_lt : (cycPrev hs_ge2 ⟨j, hj⟩).1 < s ↔ j < s := by rw [cycPrev_val]; dsimp only; split_ifs; all_goals omega
        dsimp [θ]; simp only [hone, h0, ↓reduceIte, ← cycOpp_cycPrev, hφ_opp, hprev_lt]
        split_ifs <;> ring
  have hθ_sum : ∑ j : Fin (2 * s), θ j = 2 * Real.pi := sum_cyc_theta hs_ge2 φ
  have hdir_prev : ∀ k, dir (φ k - θ k) = un (cycPrev hs_ge2 k) := by
    intro k; dsimp [θ, un]; split_ifs with h0
    · have hk0 : k = ⟨0, h2s_pos⟩ := by ext; exact h0
      have hp0 : cycPrev hs_ge2 k = ⟨2 * s - 1, by omega⟩ := by ext; rw [cycPrev_val]; dsimp only; split_ifs; all_goals omega
      rw [hp0, hk0]
      have : φ ⟨0, h2s_pos⟩ - (φ ⟨0, h2s_pos⟩ + 2 * Real.pi - φ ⟨2 * s - 1, by omega⟩) +
          2 * Real.pi = φ ⟨2 * s - 1, by omega⟩ := by ring
      rw [← dir_add_two_pi, this]
    · simp
  have hdir_next : ∀ k, dir (φ k + θ (cycNext hs_ge2 k)) = un (cycNext hs_ge2 k) := by
    intro k
    have hdiff : φ (cycNext hs_ge2 k) - θ (cycNext hs_ge2 k) = φ k ∨
        φ (cycNext hs_ge2 k) - θ (cycNext hs_ge2 k) = φ k - 2 * Real.pi := by
      dsimp [θ]; split_ifs with h0
      · have hnk : cycNext hs_ge2 k = ⟨0, h2s_pos⟩ := by ext; exact h0
        have hk : k = ⟨2 * s - 1, by omega⟩ := by
          have := cycPrev_cycNext hs_ge2 k; rw [hnk] at this
          rw [← this]; ext; rw [cycPrev_val]; dsimp only; split_ifs; all_goals omega
        rw [hnk, hk]; right; ring
      · rw [cycPrev_cycNext]; left; ring
    rcases hdiff with h | h
    · dsimp [un]; congr 1; linarith
    · dsimp [un]; have : φ k + θ (cycNext hs_ge2 k) = φ (cycNext hs_ge2 k) + 2 * Real.pi := by linarith
      rw [this, dir_add_two_pi]
  have hcos_prev : ∀ k ψ, Real.cos (ψ - φ (cycPrev hs_ge2 k)) = Real.cos (ψ - (φ k - θ k)) := by
    intro k ψ; rw [← inner_dir_dir, ← inner_dir_dir, hdir_prev]
  have hcos_next : ∀ k ψ, Real.cos (ψ - φ (cycNext hs_ge2 k)) = Real.cos (ψ - (φ k + θ (cycNext hs_ge2 k))) := by
    intro k ψ; rw [← inner_dir_dir, ← inner_dir_dir, hdir_next]
  have hcos_opp : ∀ k ψ, Real.cos (ψ - φ (cycOpp hs_ge2 k)) = -Real.cos (ψ - φ k) := by
    intro k ψ; rw [← inner_dir_dir, ← inner_dir_dir]; change ⟪un (cycOpp hs_ge2 k), dir ψ⟫ = -⟪un k, dir ψ⟫
    rw [hun_opp, inner_neg_left]
  -- Apply `edge_triple_ge_pi` at every vertical edge `j`
  have htriple : ∀ j : Fin (2 * s), Real.pi ≤ θ (cycPrev hs_ge2 j) + θ j + θ (cycNext hs_ge2 j) :=
    fun j => edge_triple_ge_pi hs_ge2 hspan hcov hpack hι_inner hι_v₀ hι_norm hπ_ι hπ_ne
      hU_orth hU_of_orth hvert_normal hφ_mem hφ_strict hφ_opp hun_mem hun_surj
      (fun k => rfl) hθ_pos hθ_lt_pi hθ_opp hdir_prev hdir_next hcos_prev hcos_next hcos_opp j
  have hsum3 : (2 * s : ℝ) * Real.pi ≤ 3 * ∑ j : Fin (2 * s), θ j := by
    have h1 : ∑ j : Fin (2 * s), Real.pi ≤
        ∑ j : Fin (2 * s), (θ (cycPrev hs_ge2 j) + θ j + θ (cycNext hs_ge2 j)) :=
      Finset.sum_le_sum fun j _ => htriple j
    have hprev_sum : ∑ j : Fin (2 * s), θ (cycPrev hs_ge2 j) = ∑ j : Fin (2 * s), θ j :=
      Fintype.sum_equiv ⟨cycPrev hs_ge2, cycNext hs_ge2, cycNext_cycPrev hs_ge2, cycPrev_cycNext hs_ge2⟩ _ _ fun _ => rfl
    have hnext_sum : ∑ j : Fin (2 * s), θ (cycNext hs_ge2 j) = ∑ j : Fin (2 * s), θ j :=
      Fintype.sum_equiv ⟨cycNext hs_ge2, cycPrev hs_ge2, cycPrev_cycNext hs_ge2, cycNext_cycPrev hs_ge2⟩ _ _ fun _ => rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, hprev_sum, hnext_sum] at h1
    push_cast at h1 ⊢
    linarith
  rw [hθ_sum] at hsum3
  have hs_le3 : (2 * s : ℝ) ≤ 6 := by nlinarith [Real.pi_pos]
  have hs_nat : 2 * s ≤ 6 := by exact_mod_cast (show (2 * s : ℝ) ≤ ((6 : ℕ) : ℝ) by simpa using hs_le3)
  omega


/-! ### Section 4: Projective classification (`r ≤ 6`) and `K4` unimodular scaling -/

/-- The 6-vector `K4` incidence matrix in `ℤ³`, whose every `3 × 3` minor is in `{-1, 0, 1}`. -/
def K4 (i : Fin 6) (k : Fin 3) : ℤ :=
  match i.1, k.1 with
  | 0, 0 => 1 | 0, 1 => 0  | 0, 2 => 0
  | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => 0
  | 2, 0 => 0 | 2, 1 => 0  | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => 0
  | 4, 0 => 1 | 4, 1 => 0  | 4, 2 => -1
  | 5, 0 => 0 | 5, 1 => 1  | 5, 2 => -1
  | _, _ => 0

/-- Explicit `3 × 3` integer determinant for three rows of `K4`. -/
def det3Z_K4 (a b c : Fin 6) : ℤ :=
  K4 a 0 * (K4 b 1 * K4 c 2 - K4 b 2 * K4 c 1) -
  K4 a 1 * (K4 b 0 * K4 c 2 - K4 b 2 * K4 c 0) +
  K4 a 2 * (K4 b 0 * K4 c 1 - K4 b 1 * K4 c 0)

lemma K4_det3Z_mem : ∀ a b c : Fin 6,
    det3Z_K4 a b c = -1 ∨ det3Z_K4 a b c = 0 ∨ det3Z_K4 a b c = 1 := by
  decide

lemma K4_sum_val (B : Basis (Fin 3) ℝ E3) (k : Fin 6) (s : ℤ) :
    ∑ j : Fin 3, ((s * K4 k j : ℤ) : ℝ) • B j =
      match k with
      | 0 => (s : ℝ) • B 0
      | 1 => (s : ℝ) • B 1
      | 2 => (s : ℝ) • B 2
      | 3 => (s : ℝ) • (B 0 - B 1)
      | 4 => (s : ℝ) • (B 0 - B 2)
      | 5 => (s : ℝ) • (B 1 - B 2) := by
  fin_cases k <;> (rw [Fin.sum_univ_three]; simp [K4, sub_eq_add_neg, smul_add])

lemma inner_cross3_cyc (x y z : E3) : ⟪cross3 x y, z⟫ = ⟪cross3 y z, x⟫ := by
  rw [inner_E3, inner_E3]
  change (x 1 * y 2 - x 2 * y 1) * z 0 + (x 2 * y 0 - x 0 * y 2) * z 1 +
      (x 0 * y 1 - x 1 * y 0) * z 2 =
    (y 1 * z 2 - y 2 * z 1) * x 0 + (y 2 * z 0 - y 0 * z 2) * x 1 +
      (y 0 * z 1 - y 1 * z 0) * x 2
  ring

lemma inner_cross3_swap (x y z : E3) : ⟪cross3 x y, z⟫ = -⟪cross3 y x, z⟫ := by
  rw [cross3_antisymm, inner_neg_left]

lemma basis_of_not_cop {x y z : E3} (h : ⟪cross3 x y, z⟫ ≠ 0) :
    ∃ B : Basis (Fin 3) ℝ E3, B 0 = x ∧ B 1 = y ∧ B 2 = z := by
  have hli : LinearIndependent ℝ ![x, y, z] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hc
    have hc2 : c 2 = 0 := by
      have h0 := congrArg (fun w => ⟪cross3 x y, w⟫) hc
      rw [inner_zero_right, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        inner_cross3_left, inner_cross3_right] at h0
      have : c 2 * ⟪cross3 x y, z⟫ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right h
    have hc0 : c 0 = 0 := by
      have h0 := congrArg (fun w => ⟪cross3 y z, w⟫) hc
      rw [inner_zero_right, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        inner_cross3_left, inner_cross3_right, ← inner_cross3_cyc] at h0
      have : c 0 * ⟪cross3 x y, z⟫ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right h
    have hc1 : c 1 = 0 := by
      have h0 := congrArg (fun w => ⟪cross3 z x, w⟫) hc
      rw [inner_zero_right, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        inner_cross3_left, inner_cross3_right, ← inner_cross3_cyc, ← inner_cross3_cyc] at h0
      have : c 1 * ⟪cross3 x y, z⟫ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right h
    intro i; fin_cases i <;> assumption
  let B : Basis (Fin 3) ℝ E3 := basisOfLinearIndependentOfCardEqFinrank hli (by simp [E3])
  exact ⟨B, by simp [B], by simp [B], by simp [B]⟩

lemma basis_smul (B : Basis (Fin 3) ℝ E3) (c : Fin 3 → ℝ) (hc : ∀ i, c i ≠ 0) :
    ∃ B' : Basis (Fin 3) ℝ E3, ∀ i, B' i = c i • B i :=
  ⟨B.unitsSMul (fun i => Units.mk0 (c i) (hc i)), fun i => by simp [Basis.unitsSMul]⟩

lemma basis_K4_4b (B : Basis (Fin 3) ℝ E3) :
    ∃ B' : Basis (Fin 3) ℝ E3, B' 0 = B 0 + B 1 + B 2 ∧ B' 1 = B 1 + B 2 ∧ B' 2 = B 2 := by
  have hli : LinearIndependent ℝ ![B 0 + B 1 + B 2, B 1 + B 2, B 2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hc
    have h0 := congrArg (fun w => B.repr w 0) hc
    have h1 := congrArg (fun w => B.repr w 1) hc
    have h2 := congrArg (fun w => B.repr w 2) hc
    simp at h0 h1 h2
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    intro i; fin_cases i <;> assumption
  let B' : Basis (Fin 3) ℝ E3 := basisOfLinearIndependentOfCardEqFinrank hli (by simp [E3])
  exact ⟨B', by simp [B'], by simp [B'], by simp [B']⟩

/-- Any embedding of scaled generators into `± K4` yields unimodularity for all bases. -/
lemma unimodular_of_K4_embed {r : ℕ} {v : Fin r → E3}
    (B : Basis (Fin 3) ℝ E3) (α : Fin r → ℝ) (idx : Fin r → Fin 6) (sgn : Fin r → ℤ)
    (hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (hrep : ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k) :
    ∀ (I : Fin 3 → Fin r) (b : Basis (Fin 3) ℝ E3),
      (∀ j, b j = (α (I j))⁻¹ • v (I j)) →
      ∀ i j, ∃ n : ℤ, b.repr ((α i)⁻¹ • v i) j = n := by
  intro I b hb i
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of (fun k j => sgn (I j) * K4 (idx (I j)) k)
  let Mr : Matrix (Fin 3) (Fin 3) ℝ := M.map (Int.castRingHom ℝ)
  have hMdet_mem : M.det = -1 ∨ M.det = 0 ∨ M.det = 1 := by
    have hdet : M.det = (sgn (I 0) * sgn (I 1) * sgn (I 2)) *
        det3Z_K4 (idx (I 0)) (idx (I 1)) (idx (I 2)) := by
      rw [Matrix.det_fin_three]
      dsimp [M, det3Z_K4]
      ring
    rw [hdet]
    have hk := K4_det3Z_mem (idx (I 0)) (idx (I 1)) (idx (I 2))
    rcases hsgn (I 0) with h0 | h0 <;> rcases hsgn (I 1) with h1 | h1 <;>
      rcases hsgn (I 2) with h2 | h2 <;> rcases hk with hd | hd | hd <;>
      simp [h0, h1, h2, hd]
  have hB_repr_sum : ∀ (f : Fin 3 → ℝ) (k : Fin 3),
      B.repr (∑ x : Fin 3, f x • B x) k = f k := by
    intro f k
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun j k => b.repr (B k) j)
  have hMN : Mr * N = 1 := by
    ext k1 k2
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : B k2 = ∑ j : Fin 3, b.repr (B k2) j • b j := (b.sum_repr (B k2)).symm
    have hcoord := congrArg (fun w => B.repr w k1) hsum
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply] at hcoord
    rw [show (if k1 = k2 then (1 : ℝ) else 0) = if k2 = k1 then 1 else 0 by simp [eq_comm], hcoord]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbj : B.repr (b j) k1 = Mr k1 j := by
      rw [hb j, hrep (I j), hB_repr_sum]
      rfl
    rw [hbj, mul_comm]; rfl
  have hMdet_ne : M.det ≠ 0 := by
    intro h0
    have hMr0 : Mr.det = 0 := by
      have : Mr.det = ((M.det : ℤ) : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) M).symm
      rw [this, h0]; simp
    have h1 := congrArg Matrix.det hMN
    rw [Matrix.det_mul, hMr0, zero_mul, Matrix.det_one] at h1
    norm_num at h1
  have hMdet_unit : M.det = 1 ∨ M.det = -1 := by
    rcases hMdet_mem with h | h | h
    · exact Or.inr h
    · exact absurd h hMdet_ne
    · exact Or.inl h
  let c : Fin 3 → ℝ := fun j => b.repr ((α i)⁻¹ • v i) j
  let y : Fin 3 → ℤ := fun k => sgn i * K4 (idx i) k
  have hMc : ∀ k : Fin 3, ∑ j : Fin 3, (M k j : ℝ) * c j = (y k : ℝ) := by
    intro k
    have hsum : (α i)⁻¹ • v i = ∑ j : Fin 3, c j • b j := (b.sum_repr _).symm
    have h1 := congrArg (fun w => B.repr w k) hsum
    have h2 : B.repr ((α i)⁻¹ • v i) k = (y k : ℝ) := by
      rw [hrep i, hB_repr_sum]
    rw [h2] at h1
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbj : B.repr (b j) k = (M k j : ℝ) := by
      rw [hb j, hrep (I j), hB_repr_sum]; rfl
    rw [hbj, mul_comm]
  have hadj := Matrix.adjugate_mul M
  intro j0
  refine ⟨M.det * ∑ k : Fin 3, M.adjugate j0 k * y k, ?_⟩
  have hprod : ((M.det : ℤ) : ℝ) * c j0 = ((∑ k : Fin 3, M.adjugate j0 k * y k : ℤ) : ℝ) := by
    have hsum_eq : ∑ k : Fin 3, (M.adjugate j0 k : ℝ) * (y k : ℝ) =
        ∑ j : Fin 3, (∑ k : Fin 3, (M.adjugate j0 k : ℝ) * (M k j : ℝ)) * c j := by
      calc ∑ k : Fin 3, (M.adjugate j0 k : ℝ) * (y k : ℝ)
          = ∑ k : Fin 3, (M.adjugate j0 k : ℝ) * (∑ j : Fin 3, (M k j : ℝ) * c j) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hMc k]
        _ = ∑ k : Fin 3, ∑ j : Fin 3, (M.adjugate j0 k : ℝ) * (M k j : ℝ) * c j := by
            refine Finset.sum_congr rfl fun k _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin 3, ∑ k : Fin 3, (M.adjugate j0 k : ℝ) * (M k j : ℝ) * c j :=
            Finset.sum_comm
        _ = ∑ j : Fin 3, (∑ k : Fin 3, (M.adjugate j0 k : ℝ) * (M k j : ℝ)) * c j := by
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    have hdiag : ∀ j : Fin 3,
        ∑ k : Fin 3, (M.adjugate j0 k : ℝ) * (M k j : ℝ) = if j0 = j then (M.det : ℝ) else 0 := by
      intro j
      have hent := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ => A j0 j) hadj
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at hent
      have hent' := congrArg (Int.cast (R := ℝ)) hent
      simp only [Int.cast_sum, Int.cast_mul, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Int.cast_ite, Int.cast_zero] at hent'
      exact hent'
    simp only [hdiag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum_eq
    rw [Int.cast_sum]
    simp only [Int.cast_mul]
    exact hsum_eq.symm
  rw [Int.cast_mul]
  change c j0 = ((M.det : ℤ) : ℝ) * ((∑ k : Fin 3, M.adjugate j0 k * y k : ℤ) : ℝ)
  rcases hMdet_unit with h1 | h1
  · rw [h1] at hprod ⊢; simp at hprod ⊢; exact hprod
  · rw [h1] at hprod ⊢; simp at hprod ⊢; linarith

/-- Helper: write a vector in terms of a positive scale and sign `±1` times a target vector. -/
lemma scale_sign_of_nonzero {c : ℝ} (hc : c ≠ 0) (w : E3) :
    ∃ (α : ℝ) (s : ℤ), 0 < α ∧ (s = 1 ∨ s = -1) ∧ α⁻¹ • (c • w) = (s : ℝ) • w := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · refine ⟨-c, -1, by linarith, Or.inr rfl, ?_⟩
    rw [smul_smul]; congr 1
    have : (-c)⁻¹ * c = -1 := by field_simp [hc]
    simpa using this
  · refine ⟨c, 1, hpos, Or.inl rfl, ?_⟩
    rw [smul_smul]; congr 1
    have : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
    simpa using this

/-- Coplanarity predicate for three indexed vectors in `ℝ³`. -/
def cop {r : ℕ} (v : Fin r → E3) (a b c : Fin r) : Prop :=
  ⟪cross3 (v a) (v b), v c⟫ = 0

lemma cop_sym12 {r : ℕ} {v : Fin r → E3} {a b c : Fin r} (h : cop v a b c) : cop v b a c := by
  dsimp [cop] at h ⊢; rw [inner_cross3_swap]; linarith

lemma cop_cyc {r : ℕ} {v : Fin r → E3} {a b c : Fin r} (h : cop v a b c) : cop v b c a := by
  dsimp [cop] at h ⊢; rw [← inner_cross3_cyc]; exact h

lemma cop_sym23 {r : ℕ} {v : Fin r → E3} {a b c : Fin r} (h : cop v a b c) : cop v a c b :=
  cop_cyc (cop_sym12 h)

lemma cop_self_right {r : ℕ} {v : Fin r → E3} (a b : Fin r) : cop v a b b := by
  dsimp [cop]; rw [inner_cross3_right]

lemma cop_self_13 {r : ℕ} {v : Fin r → E3} (a b : Fin r) : cop v a b a := by
  dsimp [cop]; rw [inner_cross3_left]

lemma cop_self_12 {r : ℕ} {v : Fin r → E3} (a b : Fin r) : cop v a a b := by
  dsimp [cop]; rw [cross3_self, inner_zero_left]

lemma cop_iff_span {r : ℕ} {v : Fin r → E3}
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    {a b c : Fin r} (hab : a ≠ b) :
    cop v a b c ↔ v c ∈ Submodule.span ℝ ({v a, v b} : Set E3) := by
  rw [show cop v a b c ↔ ⟪cross3 (v a) (v b), v c⟫ = 0 from Iff.rfl,
    inner_cross3_eq_zero_iff (hv_nonpar a b hab), Submodule.mem_span_pair]
  simp only [eq_comm]

lemma finrank_span_pair_of_cross3_ne {x y : E3} (hxy : cross3 x y ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set E3)) = 2 := by
  have hli : LinearIndependent ℝ ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf; rw [Fin.sum_univ_two] at hf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hf
    have hne_y : y ≠ 0 := by rintro rfl; exact hxy (by ext i; fin_cases i <;> simp [cross3])
    have hfx : f 0 = 0 := by
      by_contra h0
      have hx_eq : x = (-f 1 / f 0) • y := by
        have : f 0 • x = (-f 1) • y := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hf
        calc x = (f 0)⁻¹ • (f 0 • x) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (f 0)⁻¹ • ((-f 1) • y) := by rw [this]
          _ = (-f 1 / f 0) • y := by rw [smul_smul]; congr 1; ring
      exact hxy (by rw [cross3_antisymm, neg_eq_zero]; exact (cross3_eq_zero_iff hne_y).mpr ⟨_, hx_eq⟩)
    have hfy : f 1 = 0 := by
      rw [hfx, zero_smul, zero_add] at hf
      exact (smul_eq_zero.mp hf).resolve_right hne_y
    intro i; fin_cases i <;> assumption
  have hrg : Set.range ![x, y] = {x, y} := by ext w; simp [or_comm]
  rw [← hrg, finrank_span_eq_card hli, Fintype.card_fin]

lemma cop_trans {r : ℕ} {v : Fin r → E3}
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    {p a b c : Fin r} (hpa : p ≠ a) (hpb : p ≠ b)
    (hab : cop v p a b) (hac : cop v p a c) : cop v p b c := by
  have hspa : Submodule.span ℝ ({v p, v b} : Set E3) = Submodule.span ℝ ({v p, v a} : Set E3) := by
    have hle : Submodule.span ℝ ({v p, v b} : Set E3) ≤ Submodule.span ℝ ({v p, v a} : Set E3) := by
      rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact (cop_iff_span hv_nonpar hpa).mp hab
    exact Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_pair_of_cross3_ne (hv_nonpar p b hpb),
              finrank_span_pair_of_cross3_ne (hv_nonpar p a hpa)])
  rw [cop_iff_span hv_nonpar hpb, hspa]
  exact (cop_iff_span hv_nonpar hpa).mp hac

lemma exists_off_plane {r : ℕ} {v : Fin r → E3}
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    {a b : Fin r} (hab : a ≠ b) : ∃ e : Fin r, ¬ cop v a b e := by
  classical
  by_contra hall; push Not at hall
  have hle : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ ({v a, v b} : Set E3) := by
    rw [Submodule.span_le]
    rintro - ⟨e, rfl⟩
    exact (cop_iff_span hv_nonpar hab).mp (hall e)
  rw [hspan] at hle
  have h3 : Module.finrank ℝ E3 ≤ Module.finrank ℝ (Submodule.span ℝ ({v a, v b} : Set E3)) := by
    have := Submodule.finrank_mono hle
    rwa [finrank_top] at this
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({v a, v b} : Set E3)) = 2 :=
    finrank_span_pair_of_cross3_ne (hv_nonpar a b hab)
  have hfin : Module.finrank ℝ E3 = 3 := by simp [E3]
  omega

lemma no_four_coplanar {r : ℕ} {v : Fin r → E3}
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin r, ¬ ∃ f : Fin 4 → Fin r, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0)
    {a b c d : Fin r} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hc : cop v a b c) (hd : cop v a b d) : False := by
  classical
  obtain ⟨e, he⟩ := exists_off_plane hv_nonpar hspan hab
  have hne_e : ∀ x ∈ ({a, b, c, d} : Finset (Fin r)), x ≠ e := by
    intro x hx hxe
    rw [hxe] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h
    · rw [h] at he; exact he (cop_self_13 a b)
    · rw [h] at he; exact he (cop_self_right a b)
    · rw [h] at he; exact he hc
    · rw [h] at he; exact he hd
  have hspan_pair : ∀ x ∈ ({a, b, c, d} : Finset (Fin r)),
      ∀ y ∈ ({a, b, c, d} : Finset (Fin r)), x ≠ y → ¬ cop v e x y := by
    intro x hx y hy hxy hcop
    have hxin : v x ∈ Submodule.span ℝ ({v a, v b} : Set E3) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact (cop_iff_span hv_nonpar hab).mp hc
      · exact (cop_iff_span hv_nonpar hab).mp hd
    have hyin : v y ∈ Submodule.span ℝ ({v a, v b} : Set E3) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact (cop_iff_span hv_nonpar hab).mp hc
      · exact (cop_iff_span hv_nonpar hab).mp hd
    have he_in : v e ∈ Submodule.span ℝ ({v x, v y} : Set E3) :=
      (cop_iff_span hv_nonpar hxy).mp (cop_cyc hcop)
    have hsub : Submodule.span ℝ ({v x, v y} : Set E3) ≤ Submodule.span ℝ ({v a, v b} : Set E3) := by
      rw [Submodule.span_le]; rintro w (rfl | rfl) <;> assumption
    exact he ((cop_iff_span hv_nonpar hab).mpr (hsub he_in))
  let f : Fin 4 → Fin r := ![a, b, c, d]
  have hf_mem : ∀ k : Fin 4, f k ∈ ({a, b, c, d} : Finset (Fin r)) := by
    intro k; fin_cases k <;> simp [f]
  have hf_inj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first | exact hab hij | exact hac hij | exact had hij | exact hbc hij | exact hbd hij |
        exact hcd hij | exact hab hij.symm | exact hac hij.symm | exact had hij.symm |
        exact hbc hij.symm | exact hbd hij.symm | exact hcd hij.symm
  exact hbelt e ⟨f, fun k => hne_e (f k) (hf_mem k),
    fun i j hij => hspan_pair (f i) (hf_mem i) (f j) (hf_mem j) (fun heq => hij (hf_inj heq))⟩

lemma card_ge_three_of_span {r : ℕ} {v : Fin r → E3}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) : 3 ≤ r := by
  classical
  by_contra hlt
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ r := by
    calc Module.finrank ℝ (Submodule.span ℝ (Set.range v))
        ≤ (Set.range v).toFinset.card := by simpa using finrank_span_le_card (Set.range v)
      _ ≤ r := by
        have : (Set.range v).toFinset = Finset.univ.image v := by ext; simp
        rw [this]; exact Finset.card_image_le.trans (by simp)
  rw [hspan, finrank_top] at hle
  have h3 : Module.finrank ℝ E3 = 3 := by simp [E3]
  omega

lemma four_has_cop_pair {r : ℕ} {v : Fin r → E3}
    (hbelt : ∀ i₀ : Fin r, ¬ ∃ f : Fin 4 → Fin r, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0)
    {p a b c d : Fin r} (hpa : p ≠ a) (hpb : p ≠ b) (hpc : p ≠ c) (hpd : p ≠ d) :
    cop v p a b ∨ cop v p a c ∨ cop v p a d ∨ cop v p b c ∨ cop v p b d ∨ cop v p c d := by
  by_contra hnone; push Not at hnone
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hnone
  let f : Fin 4 → Fin r := ![a, b, c, d]
  refine hbelt p ⟨f, fun k => by fin_cases k <;> simp [f, hpa.symm, hpb.symm, hpc.symm, hpd.symm], ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  · exact h1
  · exact h2
  · exact h3
  · exact fun h => h1 (cop_sym23 h)
  · exact h4
  · exact h5
  · exact fun h => h2 (cop_sym23 h)
  · exact fun h => h4 (cop_sym23 h)
  · exact h6
  · exact fun h => h3 (cop_sym23 h)
  · exact fun h => h5 (cop_sym23 h)
  · exact fun h => h6 (cop_sym23 h)

lemma not_on_line_of_cop {r : ℕ} {v : Fin r → E3}
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    {p0 x a b : Fin r} (hab : a ≠ b) (hpa : p0 ≠ a)
    (hcop_ab : cop v p0 a b) (hnc_ax : ¬ cop v p0 a x) : ¬ cop v x a b := by
  intro hxab
  have hxin : v x ∈ Submodule.span ℝ ({v a, v b} : Set E3) :=
    (cop_iff_span hv_nonpar hab).mp (cop_cyc hxab)
  have hsub : Submodule.span ℝ ({v a, v b} : Set E3) ≤ Submodule.span ℝ ({v p0, v a} : Set E3) := by
    rw [Submodule.span_le]; rintro w (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · exact (cop_iff_span hv_nonpar hpa).mp hcop_ab
  exact hnc_ax ((cop_iff_span hv_nonpar hpa).mpr (hsub hxin))

/-- Fano plane impossibility in `ℝ³`: seven vectors forming a Fano configuration cannot exist. -/
lemma fano_contradiction {r : ℕ} {v : Fin r → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin r, ¬ ∃ f : Fin 4 → Fin r, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0)
    {p0 p1 q1 p2 q2 r3 s3 : Fin r}
    (hp0p1 : p0 ≠ p1) (hp0q1 : p0 ≠ q1) (hp0p2 : p0 ≠ p2) (_hp0q2 : p0 ≠ q2)
    (hp0r3 : p0 ≠ r3) (hp0s3 : p0 ≠ s3)
    (hq1_ne : q1 ≠ p1) (hq2_ne : q2 ≠ p2) (hr3s3 : r3 ≠ s3)
    (hcop1 : cop v p0 p1 q1) (hcop2 : cop v p0 p2 q2) (hcop3 : cop v p0 r3 s3)
    (hnc12 : ¬ cop v p0 p1 p2) (hnc_p1_q2 : ¬ cop v p0 p1 q2)
    (hnc_q1_p2 : ¬ cop v p0 q1 p2) (hnc_q1_q2 : ¬ cop v p0 q1 q2)
    (hnc1r : ¬ cop v p0 p1 r3) (hnc1s : ¬ cop v p0 p1 s3)
    (hnc2r : ¬ cop v p0 p2 r3) (hnc2s : ¬ cop v p0 p2 s3)
    (hncq1r : ¬ cop v p0 q1 r3) (hncq1s : ¬ cop v p0 q1 s3)
    (hncq2r : ¬ cop v p0 q2 r3) (hncq2s : ¬ cop v p0 q2 s3)
    (hp1p2r3 : cop v p1 p2 r3) : False := by
  have hne_nc : ∀ {x y}, ¬ cop v p0 x y → x ≠ y := fun {x _} h hxy => h (hxy ▸ cop_self_right p0 x)
  have hp1p2 : p1 ≠ p2 := hne_nc hnc12
  have hp1_q2_s3 : cop v p1 q2 s3 := by
    have h := four_has_cop_pair hbelt hp0p1.symm (hne_nc hnc_p1_q2) (hne_nc hnc1r) (hne_nc hnc1s)
    rcases h with h | h | h | h | h | h
    · exact absurd (cop_sym12 h) hnc_p1_q2
    · exact absurd (cop_sym12 h) hnc1r
    · exact absurd (cop_sym12 h) hnc1s
    · exact absurd h (fun hc =>
        no_four_coplanar hv_nonpar hspan hbelt hp1p2 (hne_nc hnc1r) (hne_nc hnc_p1_q2)
          (hne_nc hnc2r) hq2_ne.symm (hne_nc hncq2r).symm hp1p2r3
          (cop_trans hv_nonpar (hne_nc hnc1r) hp1p2 (cop_sym23 hp1p2r3) (cop_sym23 hc)))
    · exact h
    · exact absurd h (not_on_line_of_cop hv_nonpar hr3s3 hp0r3 hcop3 (fun hc => hnc1r (cop_sym23 hc)))
  have hq1_p2_s3 : cop v q1 p2 s3 := by
    have h := four_has_cop_pair hbelt hp0q1.symm (hne_nc hnc_q1_p2) (hne_nc hncq1r) (hne_nc hncq1s)
    rcases h with h | h | h | h | h | h
    · exact absurd (cop_sym12 h) hnc_q1_p2
    · exact absurd (cop_sym12 h) hncq1r
    · exact absurd (cop_sym12 h) hncq1s
    · exact absurd h (fun hc =>
        no_four_coplanar hv_nonpar hspan hbelt (hne_nc hnc2r) hp1p2.symm (hne_nc hnc_q1_p2).symm
          (hne_nc hnc1r).symm (hne_nc hncq1r).symm hq1_ne.symm
          (cop_cyc hp1p2r3) (cop_cyc hc))
    · exact h
    · exact absurd h (not_on_line_of_cop hv_nonpar hr3s3 hp0r3 hcop3 (fun hc => hncq1r (cop_sym23 hc)))
  have hq1_q2_r3 : cop v q1 q2 r3 := by
    have h := four_has_cop_pair hbelt hp0q1.symm (hne_nc hnc_q1_q2) (hne_nc hncq1r) (hne_nc hncq1s)
    rcases h with h | h | h | h | h | h
    · exact absurd (cop_sym12 h) hnc_q1_q2
    · exact absurd (cop_sym12 h) hncq1r
    · exact absurd (cop_sym12 h) hncq1s
    · exact h
    · exact absurd h (fun hc =>
        no_four_coplanar hv_nonpar hspan hbelt (hne_nc hncq2s) (hne_nc hnc_p1_q2).symm
          (hne_nc hnc_q1_q2).symm (hne_nc hnc1s).symm (hne_nc hncq1s).symm hq1_ne.symm
          (cop_cyc hp1_q2_s3) (cop_cyc hc))
    · exact absurd h (not_on_line_of_cop hv_nonpar hr3s3 hp0r3 hcop3 (fun hc => hncq1r (cop_sym23 hc)))
  obtain ⟨B, hB0, hB1, hB2⟩ := basis_of_not_cop hnc12
  let c0 := B.repr (v s3) 0
  let c1 := B.repr (v s3) 1
  let c2 := B.repr (v s3) 2
  have hs3_eq : v s3 = c0 • v p0 + c1 • v p1 + c2 • v p2 := by
    have := (B.sum_repr (v s3)).symm
    rw [Fin.sum_univ_three, hB0, hB1, hB2] at this
    simpa [c0, c1, c2, add_assoc] using this
  have hc0_ne : c0 ≠ 0 := by
    intro hc0; apply (no_four_coplanar hv_nonpar hspan hbelt hp1p2 (hne_nc hnc1r) (hne_nc hnc1s)
      (hne_nc hnc2r) (hne_nc hnc2s) hr3s3 hp1p2r3)
    rw [cop_iff_span hv_nonpar hp1p2, hs3_eq, hc0, zero_smul, zero_add]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hc1_ne : c1 ≠ 0 := by
    intro hc1; apply hnc2s
    rw [cop_iff_span hv_nonpar hp0p2, hs3_eq, hc1, zero_smul, add_zero]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hc2_ne : c2 ≠ 0 := by
    intro hc2; apply hnc1s
    rw [cop_iff_span hv_nonpar hp0p1, hs3_eq, hc2, zero_smul, add_zero]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  obtain ⟨E, hE⟩ := basis_smul B ![c0, c1, c2] (fun k => by fin_cases k <;> assumption)
  have hE0 : E 0 = c0 • v p0 := by simpa [hB0] using hE 0
  have hE1 : E 1 = c1 • v p1 := by simpa [hB1] using hE 1
  have hE2 : E 2 = c2 • v p2 := by simpa [hB2] using hE 2
  have hs3E : v s3 = E 0 + E 1 + E 2 := by rw [hE0, hE1, hE2]; exact hs3_eq
  have hq1E : ∃ t1 : ℝ, t1 ≠ 0 ∧ v q1 = t1 • (E 0 + E 1) := by
    obtain ⟨a1, b1, h1⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p0 p1 hp0p1)).mp hcop1
    obtain ⟨a2, b2, h2⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p2 s3 (hne_nc hnc2s))).mp
      (cop_cyc hq1_p2_s3)
    have h1' : v q1 = (a1 / c0) • E 0 + (b1 / c1) • E 1 := by
      rw [h1, hE0, hE1, smul_smul, smul_smul, div_mul_cancel₀ _ hc0_ne, div_mul_cancel₀ _ hc1_ne]
    have h2' : v q1 = b2 • E 0 + b2 • E 1 + (a2 / c2 + b2) • E 2 := by
      rw [h2, hs3E, smul_add, smul_add, add_smul,
        show a2 • v p2 = (a2 / c2) • E 2 by rw [hE2, smul_smul, div_mul_cancel₀ _ hc2_ne]]
      abel
    have heq0 := congrArg (fun w => E.repr w 0) (h1'.symm.trans h2')
    have heq1 := congrArg (fun w => E.repr w 1) (h1'.symm.trans h2')
    simp at heq0 heq1
    refine ⟨b2, ?_, ?_⟩
    · rintro rfl; apply hv_ne q1; rw [h1', heq0, heq1, zero_smul, zero_smul, add_zero]
    · rw [h1', heq0, heq1, smul_add]
  have hq2E : ∃ t2 : ℝ, t2 ≠ 0 ∧ v q2 = t2 • (E 0 + E 2) := by
    obtain ⟨a1, b1, h1⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p0 p2 hp0p2)).mp hcop2
    obtain ⟨a2, b2, h2⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p1 s3 (hne_nc hnc1s))).mp
      (cop_sym23 hp1_q2_s3)
    have h1' : v q2 = (a1 / c0) • E 0 + (b1 / c2) • E 2 := by
      rw [h1, hE0, hE2, smul_smul, smul_smul, div_mul_cancel₀ _ hc0_ne, div_mul_cancel₀ _ hc2_ne]
    have h2' : v q2 = b2 • E 0 + (a2 / c1 + b2) • E 1 + b2 • E 2 := by
      rw [h2, hs3E, smul_add, smul_add, add_smul,
        show a2 • v p1 = (a2 / c1) • E 1 by rw [hE1, smul_smul, div_mul_cancel₀ _ hc1_ne]]
      abel
    have heq0 := congrArg (fun w => E.repr w 0) (h1'.symm.trans h2')
    have heq2 := congrArg (fun w => E.repr w 2) (h1'.symm.trans h2')
    simp at heq0 heq2
    refine ⟨b2, ?_, ?_⟩
    · rintro rfl; apply hv_ne q2; rw [h1', heq0, heq2, zero_smul, zero_smul, add_zero]
    · rw [h1', heq0, heq2, smul_add]
  have hr3E : ∃ t3 : ℝ, t3 ≠ 0 ∧ v r3 = t3 • (E 1 + E 2) := by
    obtain ⟨a1, b1, h1⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p1 p2 hp1p2)).mp hp1p2r3
    obtain ⟨a2, b2, h2⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p0 s3 hp0s3)).mp (cop_sym23 hcop3)
    have h1' : v r3 = (a1 / c1) • E 1 + (b1 / c2) • E 2 := by
      rw [h1, hE1, hE2, smul_smul, smul_smul, div_mul_cancel₀ _ hc1_ne, div_mul_cancel₀ _ hc2_ne]
    have h2' : v r3 = (a2 / c0 + b2) • E 0 + b2 • E 1 + b2 • E 2 := by
      rw [h2, hs3E, smul_add, smul_add, add_smul,
        show a2 • v p0 = (a2 / c0) • E 0 by rw [hE0, smul_smul, div_mul_cancel₀ _ hc0_ne]]
      abel
    have heq1 := congrArg (fun w => E.repr w 1) (h1'.symm.trans h2')
    have heq2 := congrArg (fun w => E.repr w 2) (h1'.symm.trans h2')
    simp at heq1 heq2
    refine ⟨b2, ?_, ?_⟩
    · rintro rfl; apply hv_ne r3; rw [h1', heq1, heq2, zero_smul, zero_smul, add_zero]
    · rw [h1', heq1, heq2, smul_add]
  obtain ⟨t1, _, hq1_val⟩ := hq1E
  obtain ⟨t2, _, hq2_val⟩ := hq2E
  obtain ⟨t3, ht3, hr3_val⟩ := hr3E
  obtain ⟨a, b, hab⟩ := (inner_cross3_eq_zero_iff (hv_nonpar q1 q2 (hne_nc hnc_q1_q2))).mp hq1_q2_r3
  rw [hr3_val, hq1_val, hq2_val, smul_smul, smul_smul] at hab
  have heq0 := congrArg (fun w => E.repr w 0) hab
  have heq1 := congrArg (fun w => E.repr w 1) hab
  have heq2 := congrArg (fun w => E.repr w 2) hab
  simp at heq0 heq1 heq2
  exact ht3 (by linarith)

/-- Lemma 4.2: at most 6 pairwise non-parallel vectors in `ℝ³` satisfy the belt-size ≤ 3 condition. -/
lemma card_le_six_of_belt_le_three {r : ℕ} {v : Fin r → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin r, ¬ ∃ f : Fin 4 → Fin r, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0) : r ≤ 6 := by
  classical
  by_contra hge7
  push Not at hge7
  let p0 : Fin r := ⟨0, by omega⟩
  let S : Finset (Fin r) := Finset.univ.erase p0
  have hS_card : 6 ≤ S.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  let cl : Fin r → Finset (Fin r) := fun x => S.filter (fun y => cop v p0 x y)
  have hcl_le2 : ∀ x ∈ S, (cl x).card ≤ 2 := by
    intro x hx; by_contra hgt2
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (show 3 ≤ (cl x).card by omega)
    rw [Finset.card_eq_three] at ht_card
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ht_card
    have ha := ht_sub (by simp : a ∈ ({a, b, c} : Finset _))
    have hb := ht_sub (by simp : b ∈ ({a, b, c} : Finset _))
    have hc := ht_sub (by simp : c ∈ ({a, b, c} : Finset _))
    have hpa : p0 ≠ a := (Finset.ne_of_mem_erase (Finset.mem_filter.mp ha).1).symm
    have hpb : p0 ≠ b := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hb).1).symm
    have hpc : p0 ≠ c := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hc).1).symm
    have hpx : p0 ≠ x := (Finset.ne_of_mem_erase hx).symm
    exact no_four_coplanar hv_nonpar hspan hbelt hpa hpb hpc hab hac hbc
      (cop_trans hv_nonpar hpx hpa (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      (cop_trans hv_nonpar hpx hpa (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2)
  obtain ⟨p1, hp1⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  let S1 : Finset (Fin r) := S \ cl p1
  have hS1_card : 4 ≤ S1.card := by
    have h1 : (cl p1).card ≤ 2 := hcl_le2 p1 hp1
    have h2 := Finset.card_sdiff_add_card_inter S (cl p1)
    have h3 : (S ∩ cl p1).card ≤ (cl p1).card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [S1]; omega
  obtain ⟨p2, hp2⟩ : S1.Nonempty := Finset.card_pos.mp (by omega)
  have hp2S : p2 ∈ S := (Finset.mem_sdiff.mp hp2).1
  let S2 : Finset (Fin r) := S1 \ cl p2
  have hS2_card : 2 ≤ S2.card := by
    have h1 : (cl p2).card ≤ 2 := hcl_le2 p2 hp2S
    have h2 := Finset.card_sdiff_add_card_inter S1 (cl p2)
    have h3 : (S1 ∩ cl p2).card ≤ (cl p2).card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [S2]; omega
  obtain ⟨p3, hp3⟩ : S2.Nonempty := Finset.card_pos.mp (by omega)
  have hp3S1 : p3 ∈ S1 := (Finset.mem_sdiff.mp hp3).1
  have hp3S : p3 ∈ S := (Finset.mem_sdiff.mp hp3S1).1
  have hnc12 : ¬ cop v p0 p1 p2 := fun h => (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨hp2S, h⟩)
  have hnc13 : ¬ cop v p0 p1 p3 := fun h => (Finset.mem_sdiff.mp hp3S1).2 (Finset.mem_filter.mpr ⟨hp3S, h⟩)
  have hnc23 : ¬ cop v p0 p2 p3 := fun h => (Finset.mem_sdiff.mp hp3).2 (Finset.mem_filter.mpr ⟨hp3S, h⟩)
  have hcover_S : S ⊆ cl p1 ∪ cl p2 ∪ cl p3 := by
    intro x hx; by_contra hnot; simp only [Finset.mem_union, not_or] at hnot
    have hx1 : ¬ cop v p0 p1 x := fun h => hnot.1.1 (Finset.mem_filter.mpr ⟨hx, h⟩)
    have hx2 : ¬ cop v p0 p2 x := fun h => hnot.1.2 (Finset.mem_filter.mpr ⟨hx, h⟩)
    have hx3 : ¬ cop v p0 p3 x := fun h => hnot.2 (Finset.mem_filter.mpr ⟨hx, h⟩)
    let f : Fin 4 → Fin r := ![p1, p2, p3, x]
    refine hbelt p0 ⟨f, fun k => by
      fin_cases k <;> simp [f, Finset.ne_of_mem_erase hp1, Finset.ne_of_mem_erase hp2S,
        Finset.ne_of_mem_erase hp3S, Finset.ne_of_mem_erase hx], ?_⟩
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    · exact hnc12
    · exact hnc13
    · exact hx1
    · exact fun h => hnc12 (cop_sym23 h)
    · exact hnc23
    · exact hx2
    · exact fun h => hnc13 (cop_sym23 h)
    · exact fun h => hnc23 (cop_sym23 h)
    · exact hx3
    · exact fun h => hx1 (cop_sym23 h)
    · exact fun h => hx2 (cop_sym23 h)
    · exact fun h => hx3 (cop_sym23 h)
  have hcards_eq2 : (cl p1).card = 2 ∧ (cl p2).card = 2 ∧ (cl p3).card = 2 := by
    have h1 := hcl_le2 p1 hp1
    have h2 := hcl_le2 p2 hp2S
    have h3 := hcl_le2 p3 hp3S
    have hu := Finset.card_le_card hcover_S
    have hu1 := Finset.card_union_le (cl p1 ∪ cl p2) (cl p3)
    have hu2 := Finset.card_union_le (cl p1) (cl p2)
    omega
  have hex_mate : ∀ x ∈ S, (cl x).card = 2 → ∃ y ∈ S, y ≠ x ∧ cop v p0 x y := by
    intro x hx hcard
    have hx_in : x ∈ cl x := Finset.mem_filter.mpr ⟨hx, cop_self_right p0 x⟩
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < ((cl x).erase x).card by
      rw [Finset.card_erase_of_mem hx_in, hcard]; norm_num)
    exact ⟨y, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).1,
      Finset.ne_of_mem_erase hy, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2⟩
  obtain ⟨q1, hq1S, hq1_ne, hcop1⟩ := hex_mate p1 hp1 hcards_eq2.1
  obtain ⟨q2, hq2S, hq2_ne, hcop2⟩ := hex_mate p2 hp2S hcards_eq2.2.1
  obtain ⟨q3, hq3S, hq3_ne, hcop3⟩ := hex_mate p3 hp3S hcards_eq2.2.2
  have hne_p0 : ∀ x ∈ S, p0 ≠ x := fun x hx => (Finset.ne_of_mem_erase hx).symm
  have hne_nc : ∀ {x y}, ¬ cop v p0 x y → x ≠ y := fun {x _} h hxy => h (hxy ▸ cop_self_right p0 x)
  have hnc_cls : ∀ {a b x y}, a ∈ S → b ∈ S → x ∈ S → y ∈ S →
      ¬ cop v p0 a b → cop v p0 a x → cop v p0 b y → ¬ cop v p0 x y := by
    intro a b x y ha hb hx hy hnab hax hby hxy
    have h1 : cop v p0 a y := cop_trans hv_nonpar (hne_p0 x hx) (hne_p0 a ha) (cop_sym23 hax) hxy
    exact hnab (cop_sym23 (cop_trans hv_nonpar (hne_p0 y hy) (hne_p0 b hb) (cop_sym23 hby) (cop_sym23 h1)))
  have hnc_q1_p2 := hnc_cls hp1 hp2S hq1S hp2S hnc12 hcop1 (cop_self_right p0 p2)
  have hnc_q1_q2 := hnc_cls hp1 hp2S hq1S hq2S hnc12 hcop1 hcop2
  have hnc_q1_p3 := hnc_cls hp1 hp3S hq1S hp3S hnc13 hcop1 (cop_self_right p0 p3)
  have hnc_q1_q3 := hnc_cls hp1 hp3S hq1S hq3S hnc13 hcop1 hcop3
  have hnc_p1_q2 := hnc_cls hp1 hp2S hp1 hq2S hnc12 (cop_self_right p0 p1) hcop2
  have hnc_p1_q3 := hnc_cls hp1 hp3S hp1 hq3S hnc13 (cop_self_right p0 p1) hcop3
  have hnc_p2_q3 := hnc_cls hp2S hp3S hp2S hq3S hnc23 (cop_self_right p0 p2) hcop3
  have hnc_q2_p3 := hnc_cls hp2S hp3S hq2S hp3S hnc23 hcop2 (cop_self_right p0 p3)
  have hnc_q2_q3 := hnc_cls hp2S hp3S hq2S hq3S hnc23 hcop2 hcop3
  have hp1_pair_p2 : cop v p1 p2 p3 ∨ cop v p1 p2 q3 := by
    have h := four_has_cop_pair hbelt (hne_p0 p1 hp1).symm (hne_nc hnc12) (hne_nc hnc13) (hne_nc hnc_p1_q3)
    rcases h with h | h | h | h | h | h
    · exact absurd (cop_sym12 h) hnc12
    · exact absurd (cop_sym12 h) hnc13
    · exact absurd (cop_sym12 h) hnc_p1_q3
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (not_on_line_of_cop hv_nonpar hq3_ne.symm (hne_p0 p3 hp3S) hcop3
        (fun hc => hnc13 (cop_sym23 hc)))
  rcases hp1_pair_p2 with h | h
  · exact fano_contradiction hv_ne hv_nonpar hspan hbelt
      (hne_p0 p1 hp1) (hne_p0 q1 hq1S) (hne_p0 p2 hp2S) (hne_p0 q2 hq2S)
      (hne_p0 p3 hp3S) (hne_p0 q3 hq3S) hq1_ne hq2_ne hq3_ne.symm
      hcop1 hcop2 hcop3 hnc12 hnc_p1_q2 hnc_q1_p2 hnc_q1_q2
      hnc13 hnc_p1_q3 hnc23 hnc_p2_q3 hnc_q1_p3 hnc_q1_q3 hnc_q2_p3 hnc_q2_q3 h
  · exact fano_contradiction hv_ne hv_nonpar hspan hbelt
      (hne_p0 p1 hp1) (hne_p0 q1 hq1S) (hne_p0 p2 hp2S) (hne_p0 q2 hq2S)
      (hne_p0 q3 hq3S) (hne_p0 p3 hp3S) hq1_ne hq2_ne hq3_ne
      hcop1 hcop2 (cop_sym23 hcop3) hnc12 hnc_p1_q2 hnc_q1_p2 hnc_q1_q2
      hnc_p1_q3 hnc13 hnc_p2_q3 hnc23 hnc_q1_q3 hnc_q1_p3 hnc_q2_q3 hnc_q2_p3 h

lemma embed_K4_r3 {v : Fin 3 → E3}
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 3 → ℝ) (idx : Fin 3 → Fin 6) (sgn : Fin 3 → ℤ),
      (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
  have hnc : ¬ cop v 0 1 2 := by
    obtain ⟨e, he⟩ := exists_off_plane hv_nonpar hspan (by decide : (0 : Fin 3) ≠ 1)
    fin_cases e
    · exact absurd (cop_self_13 0 1) he
    · exact absurd (cop_self_right 0 1) he
    · exact he
  obtain ⟨B, hB0, hB1, hB2⟩ := basis_of_not_cop hnc
  refine ⟨B, fun _ => 1, ![0, 1, 2], fun _ => 1, fun _ => one_pos, fun _ => Or.inl rfl, ?_⟩
  intro i; fin_cases i
  · rw [inv_one, one_smul, K4_sum_val]; simp [hB0]
  · rw [inv_one, one_smul, K4_sum_val]; simp [hB1]
  · rw [inv_one, one_smul, K4_sum_val]; simp [hB2]

lemma embed_K4_r4 {v : Fin 4 → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 4 → ℝ) (idx : Fin 4 → Fin 6) (sgn : Fin 4 → ℤ),
      (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
  obtain ⟨e, he⟩ := exists_off_plane hv_nonpar hspan (by decide : (0 : Fin 4) ≠ 1)
  have hex_3 : ∃ a b c d : Fin 4,
      ¬ cop v a b c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d ∧
      ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d := by
    fin_cases e
    · exact absurd (cop_self_13 0 1) he
    · exact absurd (cop_self_right 0 1) he
    · exact ⟨0, 1, 2, 3, he, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 1, 3, 2, he, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
  obtain ⟨a, b, c, d, hnc, had, hbd, hcd, hall⟩ := hex_3
  have hab : a ≠ b := by rintro rfl; exact hnc (cop_self_12 a c)
  have hac : a ≠ c := by rintro rfl; exact hnc (cop_self_13 a b)
  have hbc : b ≠ c := by rintro rfl; exact hnc (cop_self_right a b)
  obtain ⟨B0, hB0a, hB0b, hB0c⟩ := basis_of_not_cop hnc
  let c0 := B0.repr (v d) 0
  let c1 := B0.repr (v d) 1
  let c2 := B0.repr (v d) 2
  have hvd : v d = c0 • v a + c1 • v b + c2 • v c := by
    have := (B0.sum_repr (v d)).symm
    rw [Fin.sum_univ_three, hB0a, hB0b, hB0c] at this
    simpa [c0, c1, c2, add_assoc] using this
  have h4_planar : ∀ {x y z : Fin 4} {cx cy : ℝ},
      ¬ cop v x y z → x ≠ d → y ≠ d → z ≠ d → (∀ i : Fin 4, i = x ∨ i = y ∨ i = z ∨ i = d) →
      cx ≠ 0 → cy ≠ 0 → v d = cx • v x + cy • v y →
      ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 4 → ℝ) (idx : Fin 4 → Fin 6) (sgn : Fin 4 → ℤ),
        (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
        ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
    intro x y z cx cy hnc' hxd hyd hzd hall' hcx hcy hvd'
    have hxy : x ≠ y := by rintro rfl; exact hnc' (cop_self_12 x z)
    have hxz : x ≠ z := by rintro rfl; exact hnc' (cop_self_13 x y)
    have hyz : y ≠ z := by rintro rfl; exact hnc' (cop_self_right x y)
    obtain ⟨B1, hB1x, hB1y, hB1z⟩ := basis_of_not_cop hnc'
    obtain ⟨B, hB⟩ := basis_smul B1 ![cx, -cy, 1] (by intro k; fin_cases k <;> simp [hcx, hcy])
    have hB0 : B 0 = cx • v x := by simpa [hB1x] using hB 0
    have hB1 : B 1 = (-cy) • v y := by simpa [hB1y] using hB 1
    have hB2 : B 2 = v z := by simpa [hB1z] using hB 2
    obtain ⟨αx, sx, hαx, hsx, hvx⟩ := scale_sign_of_nonzero (inv_ne_zero hcx) (B 0)
    obtain ⟨αy, sy, hαy, hsy, hvy⟩ := scale_sign_of_nonzero (inv_ne_zero (neg_ne_zero.mpr hcy)) (B 1)
    refine ⟨B,
      fun i => if i = x then αx else if i = y then αy else 1,
      fun i => if i = x then 0 else if i = y then 1 else if i = z then 2 else 3,
      fun i => if i = x then sx else if i = y then sy else 1,
      fun i => by dsimp only; split_ifs <;> first | exact hαx | exact hαy | exact one_pos,
      fun i => by dsimp only; split_ifs <;> first | exact hsx | exact hsy | exact Or.inl rfl, ?_⟩
    intro i
    rcases hall' i with hi | hi | hi | hi
    · rw [hi]; simp only [↓reduceIte, K4_sum_val]
      have : v x = cx⁻¹ • B 0 := by rw [hB0, smul_smul, inv_mul_cancel₀ hcx, one_smul]
      rw [this]; exact hvx
    · rw [hi]; simp only [hxy.symm, ↓reduceIte, K4_sum_val]
      have : v y = (-cy)⁻¹ • B 1 := by rw [hB1, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hcy), one_smul]
      rw [this]; exact hvy
    · rw [hi]; simp only [hxz.symm, hyz.symm, ↓reduceIte, K4_sum_val, inv_one, one_smul, Int.cast_one, hB2]
    · rw [hi]; simp only [hxd.symm, hyd.symm, hzd.symm, ↓reduceIte, K4_sum_val, inv_one, one_smul, Int.cast_one]
      rw [hvd', hB0, hB1, neg_smul, sub_neg_eq_add]
  by_cases hc2 : c2 = 0
  · have hc0 : c0 ≠ 0 := by
      intro h0; rw [h0, hc2, zero_smul, zero_smul, zero_add, add_zero] at hvd
      exact hv_nonpar b d hbd ((cross3_eq_zero_iff (hv_ne b)).mpr ⟨c1, hvd⟩)
    have hc1 : c1 ≠ 0 := by
      intro h1; rw [h1, hc2, zero_smul, zero_smul, add_zero, add_zero] at hvd
      exact hv_nonpar a d had ((cross3_eq_zero_iff (hv_ne a)).mpr ⟨c0, hvd⟩)
    exact h4_planar hnc had hbd hcd hall hc0 hc1 (by rw [hvd, hc2, zero_smul, add_zero])
  · by_cases hc1 : c1 = 0
    · have hc0 : c0 ≠ 0 := by
        intro h0; rw [h0, hc1, zero_smul, zero_smul, zero_add, zero_add] at hvd
        exact hv_nonpar c d hcd ((cross3_eq_zero_iff (hv_ne c)).mpr ⟨c2, hvd⟩)
      exact h4_planar (fun h => hnc (cop_sym23 h)) had hcd hbd
        (fun i => by rcases hall i with rfl | rfl | rfl | rfl <;> tauto) hc0 hc2
        (by rw [hvd, hc1, zero_smul, add_zero])
    · by_cases hc0 : c0 = 0
      · exact h4_planar (fun h => hnc (cop_cyc (cop_cyc h))) hbd hcd had
          (fun i => by rcases hall i with rfl | rfl | rfl | rfl <;> tauto) hc1 hc2
          (by rw [hvd, hc0, zero_smul, zero_add])
      · obtain ⟨E, hE⟩ := basis_smul B0 ![c0, c1, c2] (by intro k; fin_cases k <;> assumption)
        obtain ⟨B, hB0, hB1, hB2⟩ := basis_K4_4b E
        have hEa : E 0 = c0 • v a := by simpa [hB0a] using hE 0
        have hEb : E 1 = c1 • v b := by simpa [hB0b] using hE 1
        have hEc : E 2 = c2 • v c := by simpa [hB0c] using hE 2
        have he0_eq : E 0 = B 0 - B 1 := by rw [hB0, hB1]; abel
        have he1_eq : E 1 = B 1 - B 2 := by rw [hB1, hB2]; abel
        have he2_eq : E 2 = B 2 := hB2.symm
        have hvd_eq : v d = B 0 := by rw [hvd, ← hEa, ← hEb, ← hEc, hB0]
        obtain ⟨αa, sa, hαa, hsa, hva⟩ := scale_sign_of_nonzero (inv_ne_zero hc0) (B 0 - B 1)
        obtain ⟨αb, sb, hαb, hsb, hvb⟩ := scale_sign_of_nonzero (inv_ne_zero hc1) (B 1 - B 2)
        obtain ⟨αc, sc, hαc, hsc, hvc⟩ := scale_sign_of_nonzero (inv_ne_zero hc2) (B 2)
        refine ⟨B,
          fun i => if i = a then αa else if i = b then αb else if i = c then αc else 1,
          fun i => if i = a then 3 else if i = b then 5 else if i = c then 2 else 0,
          fun i => if i = a then sa else if i = b then sb else if i = c then sc else 1,
          fun i => by dsimp only; split_ifs <;> first | exact hαa | exact hαb | exact hαc | exact one_pos,
          fun i => by dsimp only; split_ifs <;> first | exact hsa | exact hsb | exact hsc | exact Or.inl rfl, ?_⟩
        intro i
        rcases hall i with hi | hi | hi | hi
        · rw [hi]; simp only [↓reduceIte, K4_sum_val]
          have : v a = c0⁻¹ • (B 0 - B 1) := by rw [← he0_eq, hEa, smul_smul, inv_mul_cancel₀ hc0, one_smul]
          rw [this]; exact hva
        · rw [hi]; simp only [hab.symm, ↓reduceIte, K4_sum_val]
          have : v b = c1⁻¹ • (B 1 - B 2) := by rw [← he1_eq, hEb, smul_smul, inv_mul_cancel₀ hc1, one_smul]
          rw [this]; exact hvb
        · rw [hi]; simp only [hac.symm, hbc.symm, ↓reduceIte, K4_sum_val]
          have : v c = c2⁻¹ • B 2 := by rw [← he2_eq, hEc, smul_smul, inv_mul_cancel₀ hc2, one_smul]
          rw [this]; exact hvc
        · rw [hi]; simp only [had.symm, hbd.symm, hcd.symm, ↓reduceIte, K4_sum_val, inv_one, one_smul, Int.cast_one, hvd_eq]

lemma embed_K4_r5 {v : Fin 5 → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin 5, ¬ ∃ f : Fin 4 → Fin 5, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0) :
    ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 5 → ℝ) (idx : Fin 5 → Fin 6) (sgn : Fin 5 → ℤ),
      (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
  have hex_triple : ∃ a b c d e : Fin 5,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      cop v a b c ∧ ∀ i : Fin 5, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e := by
    have h := four_has_cop_pair hbelt (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 2)
      (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4)
    rcases h with h | h | h | h | h | h
    · exact ⟨0, 1, 2, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, h, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 1, 3, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, h, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 1, 4, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, h, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 2, 3, 1, 4, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, h, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 2, 4, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, h, fun i => by fin_cases i <;> simp⟩
    · exact ⟨0, 3, 4, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, h, fun i => by fin_cases i <;> simp⟩
  obtain ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, hcab, hall⟩ := hex_triple
  have hd_off : ¬ cop v a b d := fun h => no_four_coplanar hv_nonpar hspan hbelt hab hac had hbc hbd hcd hcab h
  have hnot_d_pair : ∀ x y : Fin 5, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → x ≠ y →
      ¬ cop v d x y := by
    intro x y hx hy hxy hcop
    have hdx : v d ∈ Submodule.span ℝ ({v x, v y} : Set E3) := (cop_iff_span hv_nonpar hxy).mp (cop_cyc hcop)
    have hsub : Submodule.span ℝ ({v x, v y} : Set E3) ≤ Submodule.span ℝ ({v a, v b} : Set E3) := by
      rw [Submodule.span_le]; rintro w (rfl | rfl)
      · rcases hx with rfl | rfl | rfl
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · exact (cop_iff_span hv_nonpar hab).mp hcab
      · rcases hy with rfl | rfl | rfl
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · exact (cop_iff_span hv_nonpar hab).mp hcab
    exact hd_off ((cop_iff_span hv_nonpar hab).mpr (hsub hdx))
  have h5_build : ∀ {p0 p1 p2 p3 p4 : Fin 5},
      p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p0 ≠ p4 → p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 →
      p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      cop v p0 p1 p2 → cop v p0 p3 p4 → ¬ cop v p0 p1 p3 →
      (∀ i : Fin 5, i = p0 ∨ i = p1 ∨ i = p2 ∨ i = p3 ∨ i = p4) →
      ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 5 → ℝ) (idx : Fin 5 → Fin 6) (sgn : Fin 5 → ℤ),
        (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
        ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
    intro p0 p1 p2 p3 p4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hc12 hc34 hnc13 hall5
    obtain ⟨a1, b1, hp2⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p0 p1 h01)).mp hc12
    obtain ⟨a2, b2, hp4⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p0 p3 h03)).mp hc34
    have ha1 : a1 ≠ 0 := by
      rintro rfl; rw [zero_smul, zero_add] at hp2
      exact hv_nonpar p1 p2 h12 ((cross3_eq_zero_iff (hv_ne p1)).mpr ⟨b1, hp2⟩)
    have hb1 : b1 ≠ 0 := by
      rintro rfl; rw [zero_smul, add_zero] at hp2
      exact hv_nonpar p0 p2 h02 ((cross3_eq_zero_iff (hv_ne p0)).mpr ⟨a1, hp2⟩)
    have ha2 : a2 ≠ 0 := by
      rintro rfl; rw [zero_smul, zero_add] at hp4
      exact hv_nonpar p3 p4 h34 ((cross3_eq_zero_iff (hv_ne p3)).mpr ⟨b2, hp4⟩)
    have hb2 : b2 ≠ 0 := by
      rintro rfl; rw [zero_smul, add_zero] at hp4
      exact hv_nonpar p0 p4 h04 ((cross3_eq_zero_iff (hv_ne p0)).mpr ⟨a2, hp4⟩)
    obtain ⟨B0, hB00, hB01, hB02⟩ := basis_of_not_cop hnc13
    have hc1_ne : -(b1 / a1) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hb1 ha1)
    have hc2_ne : -(b2 / a2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hb2 ha2)
    obtain ⟨B, hB⟩ := basis_smul B0 ![1, -(b1 / a1), -(b2 / a2)]
      (by intro k; fin_cases k <;> simp [hc1_ne, hc2_ne])
    have hB0 : B 0 = v p0 := by simpa [hB00] using hB 0
    have hB1 : B 1 = (-(b1 / a1)) • v p1 := by simpa [hB01] using hB 1
    have hB2 : B 2 = (-(b2 / a2)) • v p3 := by simpa [hB02] using hB 2
    obtain ⟨α1, s1, hα1, hs1, hv1⟩ := scale_sign_of_nonzero (inv_ne_zero hc1_ne) (B 1)
    obtain ⟨α2, s2, hα2, hs2, hv2⟩ := scale_sign_of_nonzero ha1 (B 0 - B 1)
    obtain ⟨α3, s3, hα3, hs3, hv3⟩ := scale_sign_of_nonzero (inv_ne_zero hc2_ne) (B 2)
    obtain ⟨α4, s4, hα4, hs4, hv4⟩ := scale_sign_of_nonzero ha2 (B 0 - B 2)
    refine ⟨B,
      fun i => if i = p0 then 1 else if i = p1 then α1 else if i = p2 then α2 else if i = p3 then α3 else α4,
      fun i => if i = p0 then 0 else if i = p1 then 1 else if i = p2 then 3 else if i = p3 then 2 else 4,
      fun i => if i = p0 then 1 else if i = p1 then s1 else if i = p2 then s2 else if i = p3 then s3 else s4,
      fun i => by dsimp only; split_ifs <;> first | exact one_pos | exact hα1 | exact hα2 | exact hα3 | exact hα4,
      fun i => by dsimp only; split_ifs <;> first | exact Or.inl rfl | exact hs1 | exact hs2 | exact hs3 | exact hs4, ?_⟩
    intro i
    rcases hall5 i with hi | hi | hi | hi | hi
    · rw [hi]; simp only [↓reduceIte, K4_sum_val, inv_one, one_smul, Int.cast_one, hB0]
    · rw [hi]; simp only [h01.symm, ↓reduceIte, K4_sum_val]
      have : v p1 = (-(b1 / a1))⁻¹ • B 1 := by rw [hB1, smul_smul, inv_mul_cancel₀ hc1_ne, one_smul]
      rw [this]; exact hv1
    · rw [hi]; simp only [h02.symm, h12.symm, ↓reduceIte, K4_sum_val]
      have : v p2 = a1 • (B 0 - B 1) := by
        rw [hp2, hB0, hB1, neg_smul, sub_neg_eq_add, smul_add, smul_smul, mul_div_cancel₀ _ ha1]
      rw [this]; exact hv2
    · rw [hi]; simp only [h03.symm, h13.symm, h23.symm, ↓reduceIte, K4_sum_val]
      have : v p3 = (-(b2 / a2))⁻¹ • B 2 := by rw [hB2, smul_smul, inv_mul_cancel₀ hc2_ne, one_smul]
      rw [this]; exact hv3
    · rw [hi]; simp only [h04.symm, h14.symm, h24.symm, h34.symm, ↓reduceIte, K4_sum_val]
      have : v p4 = a2 • (B 0 - B 2) := by
        rw [hp4, hB0, hB2, neg_smul, sub_neg_eq_add, smul_add, smul_smul, mul_div_cancel₀ _ ha2]
      rw [this]; exact hv4
  have hd4 := four_has_cop_pair hbelt had.symm hbd.symm hcd.symm hde
  rcases hd4 with h | h | h | h | h | h
  · exact absurd h (hnot_d_pair a b (Or.inl rfl) (Or.inr (Or.inl rfl)) hab)
  · exact absurd h (hnot_d_pair a c (Or.inl rfl) (Or.inr (Or.inr rfl)) hac)
  · exact h5_build hab hac had hae hbc hbd hbe hcd hce hde hcab (cop_sym12 h) hd_off hall
  · exact absurd h (hnot_d_pair b c (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hbc)
  · exact h5_build hab.symm hbc hbd hbe hac had hae hcd hce hde
      (cop_sym12 hcab) (cop_sym12 h) (fun hc => hd_off (cop_sym12 hc))
      (fun i => by rcases hall i with rfl | rfl | rfl | rfl | rfl <;> tauto)
  · exact h5_build hac.symm hbc.symm hcd hce hab had hae hbd hbe hde
      (cop_cyc (cop_cyc hcab)) (cop_sym12 h)
      (fun hc => hnot_d_pair c a (Or.inr (Or.inr rfl)) (Or.inl rfl) hac.symm (cop_cyc (cop_cyc hc)))
      (fun i => by rcases hall i with rfl | rfl | rfl | rfl | rfl <;> tauto)

lemma embed_K4_r6_finish {v : Fin 6 → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin 6, ¬ ∃ f : Fin 4 → Fin 6, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0)
    {p0 p1 q1 r2 s2 p3 : Fin 6}
    (hp0p1 : p0 ≠ p1) (hp0q1 : p0 ≠ q1) (hp0r2 : p0 ≠ r2) (hp0s2 : p0 ≠ s2) (hp0p3 : p0 ≠ p3)
    (hq1_ne : q1 ≠ p1) (hr2s2 : r2 ≠ s2)
    (hcop1 : cop v p0 p1 q1) (hcop2 : cop v p0 r2 s2)
    (hnc1r : ¬ cop v p0 p1 r2) (hnc1s : ¬ cop v p0 p1 s2)
    (hncq1r : ¬ cop v p0 q1 r2) (hncq1s : ¬ cop v p0 q1 s2)
    (hnc13 : ¬ cop v p0 p1 p3) (hncq13 : ¬ cop v p0 q1 p3)
    (hncr3 : ¬ cop v p0 r2 p3) (hncs3 : ¬ cop v p0 s2 p3)
    (hp3p1r2 : cop v p3 p1 r2)
    (hall6 : ∀ i : Fin 6, i = p0 ∨ i = p1 ∨ i = q1 ∨ i = r2 ∨ i = s2 ∨ i = p3) :
    ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 6 → ℝ) (idx : Fin 6 → Fin 6) (sgn : Fin 6 → ℤ),
      (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
  have hne_nc : ∀ {x y}, ¬ cop v p0 x y → x ≠ y := fun {x _} h hxy => h (hxy ▸ cop_self_right p0 x)
  have hp1r2 : p1 ≠ r2 := hne_nc hnc1r
  have hp1s2 : p1 ≠ s2 := hne_nc hnc1s
  have hp1p3 : p1 ≠ p3 := hne_nc hnc13
  have hq1r2 : q1 ≠ r2 := hne_nc hncq1r
  have hq1s2 : q1 ≠ s2 := hne_nc hncq1s
  have hq1p3 : q1 ≠ p3 := hne_nc hncq13
  have hr2p3 : r2 ≠ p3 := hne_nc hncr3
  have hs2p3 : s2 ≠ p3 := hne_nc hncs3
  have hp3q1s2 : cop v p3 q1 s2 := by
    have h := four_has_cop_pair hbelt hp0p3.symm hq1p3.symm hr2p3.symm hs2p3.symm
    rcases h with h | h | h | h | h | h
    · exact absurd (cop_sym12 h) (fun hc => hncq13 (cop_sym23 hc))
    · exact absurd (cop_sym12 h) (fun hc => hncr3 (cop_sym23 hc))
    · exact absurd (cop_sym12 h) (fun hc => hncs3 (cop_sym23 hc))
    · exact absurd h (fun hc =>
        no_four_coplanar hv_nonpar hspan hbelt hp1p3.symm hr2p3.symm hq1p3.symm
          hp1r2 hq1_ne.symm hq1r2.symm hp3p1r2
          (cop_trans hv_nonpar hr2p3.symm hp1p3.symm (cop_sym23 hp3p1r2) (cop_sym23 hc)))
    · exact h
    · exact absurd h (not_on_line_of_cop hv_nonpar hr2s2 hp0r2 hcop2 hncr3)
  obtain ⟨a1, a2, hp3_eq⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p1 r2 hp1r2)).mp (cop_cyc hp3p1r2)
  obtain ⟨b0, b1, hq1_eq⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p0 p1 hp0p1)).mp hcop1
  obtain ⟨c0, c2, hs2_eq⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p0 r2 hp0r2)).mp hcop2
  have ha1 : a1 ≠ 0 := by rintro rfl; rw [zero_smul, zero_add] at hp3_eq
                          exact hv_nonpar r2 p3 hr2p3 ((cross3_eq_zero_iff (hv_ne r2)).mpr ⟨a2, hp3_eq⟩)
  have ha2 : a2 ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at hp3_eq
                          exact hv_nonpar p1 p3 hp1p3 ((cross3_eq_zero_iff (hv_ne p1)).mpr ⟨a1, hp3_eq⟩)
  have hb0 : b0 ≠ 0 := by rintro rfl; rw [zero_smul, zero_add] at hq1_eq
                          exact hv_nonpar p1 q1 hq1_ne.symm ((cross3_eq_zero_iff (hv_ne p1)).mpr ⟨b1, hq1_eq⟩)
  have hb1 : b1 ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at hq1_eq
                          exact hv_nonpar p0 q1 hp0q1 ((cross3_eq_zero_iff (hv_ne p0)).mpr ⟨b0, hq1_eq⟩)
  obtain ⟨B0, hB00, hB01, hB02⟩ := basis_of_not_cop hnc1r
  let d0 : ℝ := -(b0 / b1) * a1
  have hd0 : d0 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb0 hb1)) ha1
  obtain ⟨B, hB⟩ := basis_smul B0 ![d0, a1, -a2] (by intro k; fin_cases k <;> simp [hd0, ha1, ha2])
  have hB0 : B 0 = d0 • v p0 := by simpa [hB00] using hB 0
  have hB1 : B 1 = a1 • v p1 := by simpa [hB01] using hB 1
  have hB2 : B 2 = (-a2) • v r2 := by simpa [hB02] using hB 2
  have hp3B : v p3 = B 1 - B 2 := by rw [hp3_eq, hB1, hB2, neg_smul, sub_neg_eq_add]
  have hq1B : v q1 = (-(b1 / a1)) • (B 0 - B 1) := by
    rw [hq1_eq, hB0, hB1, smul_sub, smul_smul, smul_smul]
    have h1 : -(b1 / a1) * d0 = b0 := by dsimp [d0]; field_simp [hb1, ha1]
    have h2 : -(b1 / a1) * a1 = -b1 := by field_simp [ha1]
    rw [h1, h2, neg_smul, sub_neg_eq_add]
  have hs2B : ∃ w : ℝ, w ≠ 0 ∧ v s2 = w • (B 0 - B 2) := by
    obtain ⟨u, t, hut⟩ := (inner_cross3_eq_zero_iff (hv_nonpar p3 q1 hq1p3.symm)).mp hp3q1s2
    have h1 : v s2 = (c0 / d0) • B 0 + (-c2 / a2) • B 2 := by
      rw [hs2_eq, hB0, hB2, smul_smul, smul_smul, div_mul_cancel₀ _ hd0]
      congr 1; congr 1; field_simp [ha2]
    have h2 : v s2 = (t * (-(b1 / a1))) • B 0 + (u - t * (-(b1 / a1))) • B 1 + (-u) • B 2 := by
      rw [hut, hp3B, hq1B, smul_smul, smul_sub, smul_sub, sub_smul, neg_smul]; abel
    have heq0 := congrArg (fun z => B.repr z 0) (h1.symm.trans h2)
    have heq1 := congrArg (fun z => B.repr z 1) (h1.symm.trans h2)
    have heq2 := congrArg (fun z => B.repr z 2) (h1.symm.trans h2)
    simp at heq0 heq1 heq2
    refine ⟨u, ?_, ?_⟩
    · rintro rfl
      have ht0 : -(t * (b1 / a1)) = 0 := by linarith
      apply hv_ne s2; rw [h1, heq0, heq2, ht0]; simp
    · rw [h1, heq0, heq2, show -(t * (b1 / a1)) = u by linarith, smul_sub, sub_eq_add_neg, neg_smul]
  obtain ⟨w, hw, hs2_val⟩ := hs2B
  obtain ⟨α0, s0, hα0, hs0, hv0⟩ := scale_sign_of_nonzero (inv_ne_zero hd0) (B 0)
  obtain ⟨α1, s1, hα1, hs1, hv1⟩ := scale_sign_of_nonzero (inv_ne_zero ha1) (B 1)
  obtain ⟨αq1, sq1, hαq1, hsq1, hvq1⟩ :=
    scale_sign_of_nonzero (neg_ne_zero.mpr (div_ne_zero hb1 ha1)) (B 0 - B 1)
  obtain ⟨αr2, sr2, hαr2, hsr2, hvr2⟩ :=
    scale_sign_of_nonzero (inv_ne_zero (neg_ne_zero.mpr ha2)) (B 2)
  obtain ⟨αs2, ss2, hαs2, hss2, hvs2⟩ := scale_sign_of_nonzero hw (B 0 - B 2)
  refine ⟨B,
    fun i => if i = p0 then α0 else if i = p1 then α1 else if i = q1 then αq1
      else if i = r2 then αr2 else if i = s2 then αs2 else 1,
    fun i => if i = p0 then 0 else if i = p1 then 1 else if i = q1 then 3
      else if i = r2 then 2 else if i = s2 then 4 else 5,
    fun i => if i = p0 then s0 else if i = p1 then s1 else if i = q1 then sq1
      else if i = r2 then sr2 else if i = s2 then ss2 else 1,
    fun i => by dsimp only; split_ifs <;> first | exact hα0 | exact hα1 | exact hαq1 | exact hαr2 | exact hαs2 | exact one_pos,
    fun i => by dsimp only; split_ifs <;> first | exact hs0 | exact hs1 | exact hsq1 | exact hsr2 | exact hss2 | exact Or.inl rfl, ?_⟩
  intro i
  rcases hall6 i with hi | hi | hi | hi | hi | hi
  · rw [hi]; simp only [↓reduceIte, K4_sum_val]
    have : v p0 = d0⁻¹ • B 0 := by rw [hB0, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    rw [this]; exact hv0
  · rw [hi]; simp only [hp0p1.symm, ↓reduceIte, K4_sum_val]
    have : v p1 = a1⁻¹ • B 1 := by rw [hB1, smul_smul, inv_mul_cancel₀ ha1, one_smul]
    rw [this]; exact hv1
  · rw [hi]; simp only [hp0q1.symm, hq1_ne, ↓reduceIte, K4_sum_val]
    rw [hq1B]; exact hvq1
  · rw [hi]; simp only [hp0r2.symm, hp1r2.symm, hq1r2.symm, ↓reduceIte, K4_sum_val]
    have : v r2 = (-a2)⁻¹ • B 2 := by rw [hB2, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr ha2), one_smul]
    rw [this]; exact hvr2
  · rw [hi]; simp only [hp0s2.symm, hp1s2.symm, hq1s2.symm, hr2s2.symm, ↓reduceIte, K4_sum_val]
    rw [hs2_val]; exact hvs2
  · rw [hi]; simp only [hp0p3.symm, hp1p3.symm, hq1p3.symm, hr2p3.symm, hs2p3.symm, ↓reduceIte,
      K4_sum_val, inv_one, one_smul, Int.cast_one, hp3B]

lemma embed_K4_r6_build {v : Fin 6 → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin 6, ¬ ∃ f : Fin 4 → Fin 6, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0)
    {p0 : Fin 6} {S : Finset (Fin 6)} (hS_def : S = Finset.univ.erase p0)
    {cl : Fin 6 → Finset (Fin 6)} (hcl_mem : ∀ x y, y ∈ cl x ↔ y ∈ S ∧ cop v p0 x y)
    (p1 p2 p3 : Fin 6) (hp1 : p1 ∈ S) (hp2 : p2 ∈ S) (hp3 : p3 ∈ S)
    (hnc_12 : ¬ cop v p0 p1 p2) (hnc_13 : ¬ cop v p0 p1 p3) (hnc_23 : ¬ cop v p0 p2 p3)
    (hc1 : (cl p1).card = 2) (hc2 : (cl p2).card = 2) (hc3 : (cl p3).card = 1)
    (hunion : cl p1 ∪ cl p2 ∪ cl p3 = S) :
    ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 6 → ℝ) (idx : Fin 6 → Fin 6) (sgn : Fin 6 → ℤ),
      (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
  classical
  have hex_mate : ∀ x ∈ S, (cl x).card = 2 → ∃ y ∈ S, y ≠ x ∧ cop v p0 x y := by
    intro x hx hc
    have hx_in : x ∈ cl x := (hcl_mem x x).mpr ⟨hx, cop_self_right p0 x⟩
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < ((cl x).erase x).card by
      rw [Finset.card_erase_of_mem hx_in, hc]; norm_num)
    have hy_cl := (hcl_mem x y).mp (Finset.mem_of_mem_erase hy)
    exact ⟨y, hy_cl.1, Finset.ne_of_mem_erase hy, hy_cl.2⟩
  obtain ⟨q1, hq1S, hq1_ne, hcop1⟩ := hex_mate p1 hp1 hc1
  obtain ⟨q2, hq2S, hq2_ne, hcop2⟩ := hex_mate p2 hp2 hc2
  have hne_p0 : ∀ x ∈ S, p0 ≠ x := fun x hx => by
    rw [hS_def] at hx; exact (Finset.ne_of_mem_erase hx).symm
  have hcl1_eq : cl p1 = {p1, q1} := (Finset.eq_of_subset_of_card_le (by
    intro z hz; rw [hcl_mem]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz <;> rw [hz]
    · exact ⟨hp1, cop_self_right p0 p1⟩
    · exact ⟨hq1S, hcop1⟩) (by rw [hc1, Finset.card_pair hq1_ne.symm])).symm
  have hcl2_eq : cl p2 = {p2, q2} := (Finset.eq_of_subset_of_card_le (by
    intro z hz; rw [hcl_mem]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz <;> rw [hz]
    · exact ⟨hp2, cop_self_right p0 p2⟩
    · exact ⟨hq2S, hcop2⟩) (by rw [hc2, Finset.card_pair hq2_ne.symm])).symm
  have hcl3_eq : cl p3 = {p3} := (Finset.eq_of_subset_of_card_le (by
    intro z hz; rw [hcl_mem]; rw [Finset.mem_singleton] at hz; rw [hz]
    exact ⟨hp3, cop_self_right p0 p3⟩) (by rw [hc3, Finset.card_singleton])).symm
  have hall6 : ∀ i : Fin 6, i = p0 ∨ i = p1 ∨ i = q1 ∨ i = p2 ∨ i = q2 ∨ i = p3 := by
    intro i
    by_cases hi0 : i = p0
    · exact Or.inl hi0
    · have hiS : i ∈ S := by rw [hS_def]; exact Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩
      rw [← hunion, hcl1_eq, hcl2_eq, hcl3_eq] at hiS
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hiS
      rcases hiS with ((h | h) | (h | h)) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hnc_cls : ∀ {a b x y}, a ∈ S → b ∈ S → x ∈ S → y ∈ S →
      ¬ cop v p0 a b → cop v p0 a x → cop v p0 b y → ¬ cop v p0 x y := by
    intro a b x y ha hb hx hy hnab hax hby hxy
    have h1 : cop v p0 a y := cop_trans hv_nonpar (hne_p0 x hx) (hne_p0 a ha) (cop_sym23 hax) hxy
    exact hnab (cop_sym23 (cop_trans hv_nonpar (hne_p0 y hy) (hne_p0 b hb) (cop_sym23 hby) (cop_sym23 h1)))
  have hne_nc : ∀ {x y}, ¬ cop v p0 x y → x ≠ y := fun {x _} h hxy => h (hxy ▸ cop_self_right p0 x)
  have hnc_q1_p2 := hnc_cls hp1 hp2 hq1S hp2 hnc_12 hcop1 (cop_self_right p0 p2)
  have hnc_q1_q2 := hnc_cls hp1 hp2 hq1S hq2S hnc_12 hcop1 hcop2
  have hnc_p1_q2 := hnc_cls hp1 hp2 hp1 hq2S hnc_12 (cop_self_right p0 p1) hcop2
  have hnc_q1_p3 := hnc_cls hp1 hp3 hq1S hp3 hnc_13 hcop1 (cop_self_right p0 p3)
  have hnc_q2_p3 := hnc_cls hp2 hp3 hq2S hp3 hnc_23 hcop2 (cop_self_right p0 p3)
  have hp3_p1 : cop v p3 p1 p2 ∨ cop v p3 p1 q2 := by
    have h := four_has_cop_pair hbelt (hne_p0 p3 hp3).symm (hne_nc hnc_13).symm
      (hne_nc hnc_23).symm (hne_nc hnc_q2_p3).symm
    rcases h with h | h | h | h | h | h
    · exact absurd (cop_sym12 h) (fun hc => hnc_13 (cop_sym23 hc))
    · exact absurd (cop_sym12 h) (fun hc => hnc_23 (cop_sym23 hc))
    · exact absurd (cop_sym12 h) (fun hc => hnc_q2_p3 (cop_sym23 hc))
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (not_on_line_of_cop hv_nonpar hq2_ne.symm (hne_p0 p2 hp2) hcop2 hnc_23)
  rcases hp3_p1 with h | h
  · exact embed_K4_r6_finish hv_ne hv_nonpar hspan hbelt
      (hne_p0 p1 hp1) (hne_p0 q1 hq1S) (hne_p0 p2 hp2) (hne_p0 q2 hq2S) (hne_p0 p3 hp3)
      hq1_ne hq2_ne.symm hcop1 hcop2 hnc_12 hnc_p1_q2 hnc_q1_p2 hnc_q1_q2
      hnc_13 hnc_q1_p3 hnc_23 hnc_q2_p3 h hall6
  · exact embed_K4_r6_finish hv_ne hv_nonpar hspan hbelt
      (hne_p0 p1 hp1) (hne_p0 q1 hq1S) (hne_p0 q2 hq2S) (hne_p0 p2 hp2) (hne_p0 p3 hp3)
      hq1_ne hq2_ne hcop1 (cop_sym23 hcop2) hnc_p1_q2 hnc_12 hnc_q1_q2 hnc_q1_p2
      hnc_13 hnc_q1_p3 hnc_q2_p3 hnc_23 h
      (fun i => by
        rcases hall6 i with h' | h' | h' | h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))

lemma embed_K4_r6 {v : Fin 6 → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin 6, ¬ ∃ f : Fin 4 → Fin 6, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0) :
    ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin 6 → ℝ) (idx : Fin 6 → Fin 6) (sgn : Fin 6 → ℤ),
      (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
  classical
  let p0 : Fin 6 := 0
  let S : Finset (Fin 6) := Finset.univ.erase p0
  let cl : Fin 6 → Finset (Fin 6) := fun x => S.filter (fun y => cop v p0 x y)
  have hcl_le2 : ∀ x ∈ S, (cl x).card ≤ 2 := by
    intro x hx; by_contra hgt2
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (show 3 ≤ (cl x).card by omega)
    rw [Finset.card_eq_three] at ht_card
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ht_card
    have ha := ht_sub (by simp : a ∈ ({a, b, c} : Finset _))
    have hb := ht_sub (by simp : b ∈ ({a, b, c} : Finset _))
    have hc := ht_sub (by simp : c ∈ ({a, b, c} : Finset _))
    have hpa : p0 ≠ a := (Finset.ne_of_mem_erase (Finset.mem_filter.mp ha).1).symm
    have hpb : p0 ≠ b := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hb).1).symm
    have hpc : p0 ≠ c := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hc).1).symm
    have hpx : p0 ≠ x := (Finset.ne_of_mem_erase hx).symm
    exact no_four_coplanar hv_nonpar hspan hbelt hpa hpb hpc hab hac hbc
      (cop_trans hv_nonpar hpx hpa (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      (cop_trans hv_nonpar hpx hpa (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2)
  have hS_card : S.card = 5 := by decide
  obtain ⟨u1, hu1⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  let S1 := S \ cl u1
  have hS1_card : 3 ≤ S1.card := by
    have h1 := hcl_le2 u1 hu1
    have h2 := Finset.card_sdiff_add_card_inter S (cl u1)
    have h3 : (S ∩ cl u1).card ≤ (cl u1).card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [S1]; omega
  obtain ⟨u2, hu2⟩ : S1.Nonempty := Finset.card_pos.mp (by omega)
  have hu2S : u2 ∈ S := (Finset.mem_sdiff.mp hu2).1
  let S2 := S1 \ cl u2
  have hS2_card : 1 ≤ S2.card := by
    have h1 := hcl_le2 u2 hu2S
    have h2 := Finset.card_sdiff_add_card_inter S1 (cl u2)
    have h3 : (S1 ∩ cl u2).card ≤ (cl u2).card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [S2]; omega
  obtain ⟨u3, hu3⟩ : S2.Nonempty := Finset.card_pos.mp (by omega)
  have hu3S1 : u3 ∈ S1 := (Finset.mem_sdiff.mp hu3).1
  have hu3S : u3 ∈ S := (Finset.mem_sdiff.mp hu3S1).1
  have hnc12 : ¬ cop v p0 u1 u2 := fun h => (Finset.mem_sdiff.mp hu2).2 (Finset.mem_filter.mpr ⟨hu2S, h⟩)
  have hnc13 : ¬ cop v p0 u1 u3 := fun h => (Finset.mem_sdiff.mp hu3S1).2 (Finset.mem_filter.mpr ⟨hu3S, h⟩)
  have hnc23 : ¬ cop v p0 u2 u3 := fun h => (Finset.mem_sdiff.mp hu3).2 (Finset.mem_filter.mpr ⟨hu3S, h⟩)
  have hcover_S : S ⊆ cl u1 ∪ cl u2 ∪ cl u3 := by
    intro x hx; by_contra hnot; simp only [Finset.mem_union, not_or] at hnot
    have hx1 : ¬ cop v p0 u1 x := fun h => hnot.1.1 (Finset.mem_filter.mpr ⟨hx, h⟩)
    have hx2 : ¬ cop v p0 u2 x := fun h => hnot.1.2 (Finset.mem_filter.mpr ⟨hx, h⟩)
    have hx3 : ¬ cop v p0 u3 x := fun h => hnot.2 (Finset.mem_filter.mpr ⟨hx, h⟩)
    let f : Fin 4 → Fin 6 := ![u1, u2, u3, x]
    refine hbelt p0 ⟨f, fun k => by
      fin_cases k <;> simp [f, Finset.ne_of_mem_erase hu1, Finset.ne_of_mem_erase hu2S,
        Finset.ne_of_mem_erase hu3S, Finset.ne_of_mem_erase hx], ?_⟩
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    · exact hnc12
    · exact hnc13
    · exact hx1
    · exact fun h => hnc12 (cop_sym23 h)
    · exact hnc23
    · exact hx2
    · exact fun h => hnc13 (cop_sym23 h)
    · exact fun h => hnc23 (cop_sym23 h)
    · exact hx3
    · exact fun h => hx1 (cop_sym23 h)
    · exact fun h => hx2 (cop_sym23 h)
    · exact fun h => hx3 (cop_sym23 h)
  have hdisj_cl : ∀ a b, a ∈ S → b ∈ S → ¬ cop v p0 a b → Disjoint (cl a) (cl b) := by
    intro a b ha hb hnab
    rw [Finset.disjoint_left]; intro z hza hzb
    have hpa : p0 ≠ a := (Finset.ne_of_mem_erase ha).symm
    have hpz : p0 ≠ z := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hza).1).symm
    exact hnab (cop_trans hv_nonpar hpz hpa (cop_sym23 (Finset.mem_filter.mp hza).2)
      (cop_sym23 (Finset.mem_filter.mp hzb).2))
  have hunion_eq : cl u1 ∪ cl u2 ∪ cl u3 = S := Finset.Subset.antisymm (by
    intro x hx; simp only [Finset.mem_union] at hx
    rcases hx with (h | h) | h <;> exact (Finset.mem_filter.mp h).1) hcover_S
  have hcl_sum5 : (cl u1).card + (cl u2).card + (cl u3).card = 5 := by
    have hdisj12 := hdisj_cl u1 u2 hu1 hu2S hnc12
    have hdisj13 := hdisj_cl u1 u3 hu1 hu3S hnc13
    have hdisj23 := hdisj_cl u2 u3 hu2S hu3S hnc23
    have hc := congrArg Finset.card hunion_eq
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.card_union_of_disjoint hdisj12, hS_card] at hc
    exact hc
  have hcl_pos : ∀ x ∈ S, 1 ≤ (cl x).card := fun x hx =>
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, cop_self_right p0 x⟩⟩
  have hc1_le := hcl_le2 u1 hu1
  have hc2_le := hcl_le2 u2 hu2S
  have hc3_le := hcl_le2 u3 hu3S
  have hc1_ge := hcl_pos u1 hu1
  have hc2_ge := hcl_pos u2 hu2S
  have hc3_ge := hcl_pos u3 hu3S
  by_cases h1 : (cl u3).card = 1
  · have hc1 : (cl u1).card = 2 := by omega
    have hc2 : (cl u2).card = 2 := by omega
    exact embed_K4_r6_build (S := S) (cl := cl) hv_ne hv_nonpar hspan hbelt rfl
      (fun _ _ => Finset.mem_filter) u1 u2 u3 hu1 hu2S hu3S hnc12 hnc13 hnc23 hc1 hc2 h1 hunion_eq
  · by_cases h2 : (cl u2).card = 1
    · have hc1 : (cl u1).card = 2 := by omega
      have hc3 : (cl u3).card = 2 := by omega
      have hu' : cl u1 ∪ cl u3 ∪ cl u2 = S := by
        rw [← hunion_eq]; ext x; simp only [Finset.mem_union]; tauto
      exact embed_K4_r6_build (S := S) (cl := cl) hv_ne hv_nonpar hspan hbelt rfl
        (fun _ _ => Finset.mem_filter) u1 u3 u2 hu1 hu3S hu2S hnc13 hnc12
        (fun h => hnc23 (cop_sym23 h)) hc1 hc3 h2 hu'
    · have hc2 : (cl u2).card = 2 := by omega
      have hc3 : (cl u3).card = 2 := by omega
      have hc1 : (cl u1).card = 1 := by omega
      have hu' : cl u2 ∪ cl u3 ∪ cl u1 = S := by
        rw [← hunion_eq]; ext x; simp only [Finset.mem_union]; tauto
      exact embed_K4_r6_build (S := S) (cl := cl) hv_ne hv_nonpar hspan hbelt rfl
        (fun _ _ => Finset.mem_filter) u2 u3 u1 hu2S hu3S hu1 hnc23
        (fun h => hnc12 (cop_sym23 h)) (fun h => hnc13 (cop_sym23 h)) hc2 hc3 hc1 hu'

/-- Projective classification of `r` pairwise non-parallel nonzero vectors in `ℝ³` spanning `ℝ³`
such that every vector lies in at most 3 spanned planes: they rescale to a unimodular system. -/
theorem unimodular_of_belt_le_three {r : ℕ} {v : Fin r → E3}
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_nonpar : ∀ i j, i ≠ j → cross3 (v i) (v j) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hbelt : ∀ i₀ : Fin r, ¬ ∃ f : Fin 4 → Fin r, (∀ a, f a ≠ i₀) ∧
      ∀ a b : Fin 4, a ≠ b → ⟪cross3 (v i₀) (v (f a)), v (f b)⟫ ≠ 0) :
    ∃ α : Fin r → ℝ, (∀ i, 0 < α i) ∧
      ∀ (I : Fin 3 → Fin r) (b : Basis (Fin 3) ℝ E3),
        (∀ j, b j = (α (I j))⁻¹ • v (I j)) →
        ∀ i j, ∃ n : ℤ, b.repr ((α i)⁻¹ • v i) j = n := by
  have hr_ge3 : 3 ≤ r := card_ge_three_of_span hspan
  have hr_le6 : r ≤ 6 := card_le_six_of_belt_le_three hv_ne hv_nonpar hspan hbelt
  have hex_embed : ∃ (B : Basis (Fin 3) ℝ E3) (α : Fin r → ℝ) (idx : Fin r → Fin 6) (sgn : Fin r → ℤ),
      (∀ i, 0 < α i) ∧ (∀ i, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ i, (α i)⁻¹ • v i = ∑ k : Fin 3, ((sgn i * K4 (idx i) k : ℤ) : ℝ) • B k := by
    have hr_cases : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl
    · exact embed_K4_r3 hv_nonpar hspan
    · exact embed_K4_r4 hv_ne hv_nonpar hspan
    · exact embed_K4_r5 hv_ne hv_nonpar hspan hbelt
    · exact embed_K4_r6 hv_ne hv_nonpar hspan hbelt
  obtain ⟨B, α, idx, sgn, hα, hsgn, hrep⟩ := hex_embed
  exact ⟨α, hα, unimodular_of_K4_embed B α idx sgn hsgn hrep⟩


/-! ### Section 5: Shift removal, parallel/zero collapse, and final theorem -/

lemma isParallelohedron_shift {m : ℕ} (c : E3) (u : Fin m → E3)
    (hP : OMA.S_wp_in_parallelohedron.IsParallelohedron
      {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i, t i • u i = x}) :
    OMA.S_wp_in_parallelohedron.IsParallelohedron (zono u) := by
  classical
  let Q : Set E3 := {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i, t i • u i = x}
  have hZeq : zono u = (fun x => -c + x) '' Q := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨c + ∑ i, t i • u i, ⟨t, ht, rfl⟩, neg_add_cancel_left c _⟩
    · rintro ⟨x, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, (neg_add_cancel_left c _).symm⟩
  obtain ⟨⟨S, hSQ⟩, hIntQ, b, hcov, hpack⟩ := hP
  have hIntEq : interior (zono u) = (fun x => -c + x) '' interior Q := by
    rw [hZeq]
    simpa [Homeomorph.addLeft] using ((Homeomorph.addLeft (-c)).image_interior Q).symm
  refine ⟨⟨S.image (fun x => -c + x), ?_⟩, ?_, b, ?_, ?_⟩
  · have haff := AffineMap.image_convexHull (AffineEquiv.constVAdd ℝ E3 (-c)).toAffineMap (S : Set E3)
    have hcoe : ((S.image (fun x => -c + x) : Finset E3) : Set E3) =
        (AffineEquiv.constVAdd ℝ E3 (-c)).toAffineMap '' (S : Set E3) := by
      ext y; simp [AffineEquiv.constVAdd_apply, vadd_eq_add]
    rw [hcoe, ← haff, ← hSQ, hZeq]
    rfl
  · rw [hIntEq]
    exact hIntQ.image _
  · intro x
    obtain ⟨v, hv, hxv⟩ := hcov (x + c)
    refine ⟨v, hv, ?_⟩
    rw [hZeq]
    exact ⟨x + c - v, hxv, by
      dsimp only
      rw [sub_eq_add_neg, add_comm x c, add_assoc, ← add_assoc (-c), neg_add_cancel, zero_add,
        ← sub_eq_add_neg]⟩
  · intro v hv w hw hvw
    rw [Set.disjoint_left]
    rintro y ⟨z1, hz1, rfl⟩ ⟨z2, hz2, hEq⟩
    rw [hIntEq] at hz1 hz2
    obtain ⟨q1, hq1, rfl⟩ := hz1
    obtain ⟨q2, hq2, rfl⟩ := hz2
    dsimp only at hEq
    have hqeq : v + q1 = w + q2 := by
      calc v + q1 = (v + (-c + q1)) + c := by rw [add_assoc, add_comm (-c) q1, add_assoc, neg_add_cancel, add_zero]
        _ = (w + (-c + q2)) + c := by rw [← hEq]
        _ = w + q2 := by rw [add_assoc, add_comm (-c) q2, add_assoc, neg_add_cancel, add_zero]
    exact Set.disjoint_left.mp (hpack v hv w hw hvw) ⟨q1, hq1, rfl⟩ ⟨q2, hq2, hqeq.symm⟩

/-- Lexicographic positivity in `ℝ³`, selecting a canonical representative for each line. -/
def isLexPos (x : E3) : Prop :=
  0 < x 0 ∨ (x 0 = 0 ∧ 0 < x 1) ∨ (x 0 = 0 ∧ x 1 = 0 ∧ 0 < x 2)

lemma isLexPos_or_neg {x : E3} (hx : x ≠ 0) : isLexPos x ∨ isLexPos (-x) := by
  by_cases h0 : x 0 = 0
  · by_cases h1 : x 1 = 0
    · have h2 : x 2 ≠ 0 := by
        intro h2; apply hx; ext i; fin_cases i <;> assumption
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · exact Or.inr (Or.inr (Or.inr ⟨by simp [h0], by simp [h1], by simp [hlt]⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨h0, h1, hgt⟩))
    · rcases lt_or_gt_of_ne h1 with hlt | hgt
      · exact Or.inr (Or.inr (Or.inl ⟨by simp [h0], by simp [hlt]⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨h0, hgt⟩))
  · rcases lt_or_gt_of_ne h0 with hlt | hgt
    · exact Or.inr (Or.inl (by simp [hlt]))
    · exact Or.inl (Or.inl hgt)

lemma not_isLexPos_and_neg {x : E3} (h1 : isLexPos x) (h2 : isLexPos (-x)) : False := by
  rcases h1 with h | ⟨h0, h⟩ | ⟨h0, h1', h⟩ <;>
    rcases h2 with g | ⟨g0, g⟩ | ⟨g0, g1', g⟩ <;>
    simp only [PiLp.neg_apply] at * <;> linarith

lemma isLexPos_smul {t : ℝ} {x : E3} (ht : 0 < t) (hx : isLexPos x) : isLexPos (t • x) := by
  rcases hx with h | ⟨h0, h⟩ | ⟨h0, h1, h⟩
  · exact Or.inl (by simp [mul_pos ht h])
  · exact Or.inr (Or.inl ⟨by simp [h0], by simp [mul_pos ht h]⟩)
  · exact Or.inr (Or.inr ⟨by simp [h0], by simp [h1], by simp [mul_pos ht h]⟩)

/-- Canonical lexicographically-positive unit direction vector for any nonzero vector in `ℝ³`. -/
noncomputable def canonDir (x : E3) : E3 :=
  by classical exact if isLexPos x then ‖x‖⁻¹ • x else (-‖x‖⁻¹) • x

lemma canonDir_norm {x : E3} (hx : x ≠ 0) : ‖canonDir x‖ = 1 := by
  classical
  dsimp [canonDir]
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma canonDir_lexPos {x : E3} (hx : x ≠ 0) : isLexPos (canonDir x) := by
  classical
  dsimp [canonDir]
  split_ifs with h
  · exact isLexPos_smul (inv_pos.mpr (norm_pos_iff.mpr hx)) h
  · have hneg : isLexPos (-x) := (isLexPos_or_neg hx).resolve_left h
    rw [show (-‖x‖⁻¹) • x = ‖x‖⁻¹ • (-x) by rw [neg_smul, smul_neg]]
    exact isLexPos_smul (inv_pos.mpr (norm_pos_iff.mpr hx)) hneg

/-- Canonical sign `±1` such that `x = (canonSign x * ‖x‖) • canonDir x` for `x ≠ 0`. -/
noncomputable def canonSign (x : E3) : ℝ :=
  by classical exact if isLexPos x then 1 else -1

lemma canonSign_cases (x : E3) : canonSign x = 1 ∨ canonSign x = -1 := by
  classical dsimp [canonSign]; split_ifs <;> simp

lemma eq_canonSign_norm_smul_canonDir {x : E3} (hx : x ≠ 0) :
    x = (canonSign x * ‖x‖) • canonDir x := by
  classical
  dsimp [canonSign, canonDir]
  split_ifs
  · rw [one_mul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  · rw [smul_smul]; simp [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma cross3_eq_zero_of_canonDir_eq {x y : E3} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : canonDir x = canonDir y) : cross3 x y = 0 := by
  rw [eq_canonSign_norm_smul_canonDir hx, eq_canonSign_norm_smul_canonDir hy, h]
  rw [cross3_smul_right, cross3_antisymm, cross3_smul_right, cross3_self, smul_zero, neg_zero, smul_zero]

lemma canonDir_eq_of_cross3_eq_zero {x y : E3} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : cross3 x y = 0) : canonDir x = canonDir y := by
  obtain ⟨c, rfl⟩ := (cross3_eq_zero_iff hx).mp h
  have hc : c ≠ 0 := by rintro rfl; exact hy (zero_smul _ _)
  have hdx : canonDir x ≠ 0 := fun h0 => by have := canonDir_norm hx; rw [h0, norm_zero] at this; norm_num at this
  have hpar : canonDir (c • x) = (c * canonSign x * ‖x‖ / (canonSign (c • x) * ‖c • x‖)) • canonDir x := by
    have h1 := eq_canonSign_norm_smul_canonDir hx
    have h2 := eq_canonSign_norm_smul_canonDir hy
    have hs : canonSign (c • x) * ‖c • x‖ ≠ 0 := by
      rcases canonSign_cases (c • x) with hs1 | hs1 <;>
        simp [hs1, norm_ne_zero_iff.mpr hy]
    calc canonDir (c • x)
        = (canonSign (c • x) * ‖c • x‖)⁻¹ • (c • x) := by
          rw [← one_smul ℝ (canonDir (c • x)), ← inv_mul_cancel₀ hs, mul_smul, ← h2]
      _ = (canonSign (c • x) * ‖c • x‖)⁻¹ • (c • ((canonSign x * ‖x‖) • canonDir x)) := by rw [← h1]
      _ = (c * canonSign x * ‖x‖ / (canonSign (c • x) * ‖c • x‖)) • canonDir x := by
          rw [smul_smul, smul_smul]; congr 1; ring
  set t := c * canonSign x * ‖x‖ / (canonSign (c • x) * ‖c • x‖)
  have htn : |t| = 1 := by
    have := congrArg norm hpar
    rw [canonDir_norm hy, norm_smul, Real.norm_eq_abs, canonDir_norm hx, mul_one] at this
    exact this.symm
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp htn with ht1 | ht1
  · rw [ht1, one_smul] at hpar; exact hpar.symm
  · rw [ht1, neg_one_smul] at hpar
    exact False.elim (not_isLexPos_and_neg (canonDir_lexPos hx) (hpar ▸ canonDir_lexPos hy))

/-- Main theorem for `wp-in-parallelohedron.R1.H1.R1.H2.R1.H3`: McMullen's unimodular scaling
criterion for 3D space-tiling zonotopes. -/
theorem unimodular_scaling_3d : OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1.H3 := by
  classical
  intro m c u hspan hP_shift
  have hP : OMA.S_wp_in_parallelohedron.IsParallelohedron (zono u) :=
    isParallelohedron_shift c u hP_shift
  -- Collapse nonzero generators by canonical direction `canonDir`
  let nz : Finset (Fin m) := Finset.univ.filter (fun i => u i ≠ 0)
  let D : Finset E3 := nz.image (fun i => canonDir (u i))
  let r : ℕ := D.card
  let eD : Fin r ≃ D := D.equivFin.symm
  let dir : Fin r → E3 := fun k => (eD k : E3)
  let cls : Fin r → Finset (Fin m) := fun k => nz.filter (fun i => canonDir (u i) = dir k)
  let S : Fin r → ℝ := fun k => ∑ i ∈ cls k, ‖u i‖
  let v : Fin r → E3 := fun k => S k • dir k
  have hdir_prop : ∀ k : Fin r, ∃ i ∈ nz, canonDir (u i) = dir k := by
    intro k
    have hk : dir k ∈ D := (eD k).2
    simpa [D] using hk
  have hdir_norm : ∀ k : Fin r, ‖dir k‖ = 1 := by
    intro k; obtain ⟨i, hi, heq⟩ := hdir_prop k
    rw [← heq]; exact canonDir_norm (Finset.mem_filter.mp hi).2
  have hdir_lex : ∀ k : Fin r, isLexPos (dir k) := by
    intro k; obtain ⟨i, hi, heq⟩ := hdir_prop k
    rw [← heq]; exact canonDir_lexPos (Finset.mem_filter.mp hi).2
  have hS_pos : ∀ k : Fin r, 0 < S k := by
    intro k
    obtain ⟨i0, hi0, heq0⟩ := hdir_prop k
    have hi0_cls : i0 ∈ cls k := Finset.mem_filter.mpr ⟨hi0, heq0⟩
    have hpos0 : 0 < ‖u i0‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hi0).2
    exact Finset.sum_pos (fun i hi => norm_pos_iff.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
      ⟨i0, hi0_cls⟩
  have hv_ne : ∀ k : Fin r, v k ≠ 0 := by
    intro k h0
    have := congrArg norm h0
    rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (hS_pos k), hdir_norm k, mul_one] at this
    linarith [hS_pos k]
  have hv_nonpar : ∀ k1 k2 : Fin r, k1 ≠ k2 → cross3 (v k1) (v k2) ≠ 0 := by
    intro k1 k2 hne h0
    have hdir_cross : cross3 (dir k1) (dir k2) = 0 := by
      have : cross3 (v k1) (v k2) = (S k1 * S k2) • cross3 (dir k1) (dir k2) := by
        dsimp [v]
        ext i; fin_cases i <;> simp [cross3] <;> ring
      rw [this] at h0
      exact (smul_eq_zero.mp h0).resolve_left (mul_ne_zero (hS_pos k1).ne' (hS_pos k2).ne')
    have hd1 : dir k1 ≠ 0 := fun h => by have := hdir_norm k1; rw [h, norm_zero] at this; norm_num at this
    have hd2 : dir k2 ≠ 0 := fun h => by have := hdir_norm k2; rw [h, norm_zero] at this; norm_num at this
    obtain ⟨t, ht⟩ := (cross3_eq_zero_iff hd1).mp hdir_cross
    have htn : |t| = 1 := by
      have := congrArg norm ht
      rw [hdir_norm k2, norm_smul, Real.norm_eq_abs, hdir_norm k1, mul_one] at this
      exact this.symm
    have hdeq : dir k1 = dir k2 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp htn with rfl | rfl
      · rw [one_smul] at ht; exact ht.symm
      · rw [neg_one_smul] at ht
        exact False.elim (not_isLexPos_and_neg (hdir_lex k1) (ht ▸ hdir_lex k2))
    exact hne (eD.injective (Subtype.ext hdeq))
  -- Map each nonzero `i` to its direction index `kOf i hi`
  let kOf : ∀ i : Fin m, u i ≠ 0 → Fin r := fun i hi =>
    eD.symm ⟨canonDir (u i), Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
  have hdir_kOf : ∀ (i : Fin m) (hi : u i ≠ 0), dir (kOf i hi) = canonDir (u i) := by
    intro i hi; dsimp [dir, kOf]; simp
  have hv_span : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [← top_le_iff, ← hspan, Submodule.span_le]
    rintro - ⟨i, rfl⟩
    by_cases hi : u i = 0
    · rw [hi]; exact Submodule.zero_mem _
    · let k := kOf i hi
      have heq : u i = (canonSign (u i) * ‖u i‖ / S k) • v k := by
        dsimp [v]
        rw [smul_smul, div_mul_cancel₀ _ (hS_pos k).ne', hdir_kOf i hi]
        exact eq_canonSign_norm_smul_canonDir hi
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  -- Partition sum helper: `∑ i : Fin m, f i = ∑ k : Fin r, ∑ i ∈ cls k, f i` when `f i = 0` for `u i = 0`
  have hsum_part : ∀ (f : Fin m → E3), (∀ i, u i = 0 → f i = 0) →
      ∑ i : Fin m, f i = ∑ k : Fin r, ∑ i ∈ cls k, f i := by
    intro f hf0
    have h1 : ∑ i : Fin m, f i = ∑ i ∈ nz, f i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : u i = 0 <;> simp [hi, hf0]
    rw [h1]
    have hbij : ∑ k : Fin r, ∑ i ∈ cls k, f i =
        ∑ d ∈ D, ∑ i ∈ nz.filter (fun i => canonDir (u i) = d), f i := by
      refine Finset.sum_bij (fun k _ => dir k) (fun k _ => (eD k).2)
        (fun k1 _ k2 _ h => eD.injective (Subtype.ext h))
        (fun d hd => ⟨eD.symm ⟨d, hd⟩, Finset.mem_univ _, by simp [dir]⟩)
        (fun _ _ => rfl)
    rw [hbij, ← Finset.sum_fiberwise_of_maps_to (g := fun i => canonDir (u i))
      (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)]
  -- Show `zono v = zono u`
  have hzono_eq : zono v = zono u := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩
      let s : Fin m → ℝ := fun i =>
        if hi : u i = 0 then 0 else canonSign (u i) * t (kOf i hi)
      refine ⟨s, fun i => ?_, ?_⟩
      · dsimp [s]; split_ifs with hi
        · simp
        · rw [abs_mul]
          have hs1 : |canonSign (u i)| = 1 := by rcases canonSign_cases (u i) with h | h <;> simp [h]
          rw [hs1, one_mul]; exact ht _
      · rw [hsum_part (fun i => s i • u i) (fun i hi => by rw [hi, smul_zero])]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hterm : ∀ i ∈ cls k, s i • u i = (t k * ‖u i‖) • dir k := by
          intro i hi
          have hi_nz : u i ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have hdi : canonDir (u i) = dir k := (Finset.mem_filter.mp hi).2
          have hk_eq : kOf i hi_nz = k := by
            apply eD.injective; apply Subtype.ext; simpa [dir, kOf] using hdi
          have hsq : canonSign (u i) * canonSign (u i) = 1 := by
            rcases canonSign_cases (u i) with h | h <;> simp [h]
          dsimp [s]; simp only [hi_nz, ↓reduceDIte, hk_eq]
          conv_lhs => arg 2; rw [eq_canonSign_norm_smul_canonDir hi_nz, hdi]
          rw [smul_smul]; congr 1
          calc canonSign (u i) * t k * (canonSign (u i) * ‖u i‖)
              = (canonSign (u i) * canonSign (u i)) * (t k * ‖u i‖) := by ring
            _ = t k * ‖u i‖ := by rw [hsq, one_mul]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Finset.mul_sum]
        dsimp [v, S]; rw [smul_smul]
    · rintro ⟨s, hs, rfl⟩
      let t : Fin r → ℝ := fun k => (∑ i ∈ cls k, s i * canonSign (u i) * ‖u i‖) / S k
      refine ⟨t, fun k => ?_, ?_⟩
      · dsimp [t]
        rw [abs_div, abs_of_pos (hS_pos k), div_le_one (hS_pos k)]
        calc |∑ i ∈ cls k, s i * canonSign (u i) * ‖u i‖|
            ≤ ∑ i ∈ cls k, |s i * canonSign (u i) * ‖u i‖| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ cls k, ‖u i‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hsg : |canonSign (u i)| = 1 := by rcases canonSign_cases (u i) with h | h <;> simp [h]
              rw [abs_mul, abs_mul, hsg, mul_one, abs_of_nonneg (norm_nonneg _)]
              simpa using mul_le_mul_of_nonneg_right (hs i) (norm_nonneg (u i))
      · rw [hsum_part (fun i => s i • u i) (fun i hi => by rw [hi, smul_zero])]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hterm : ∀ i ∈ cls k, s i • u i = (s i * canonSign (u i) * ‖u i‖) • dir k := by
          intro i hi
          have hi_nz : u i ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have hdi : canonDir (u i) = dir k := (Finset.mem_filter.mp hi).2
          conv_lhs => rw [eq_canonSign_norm_smul_canonDir hi_nz, hdi]
          rw [smul_smul]; congr 1; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
        dsimp [t, v]
        rw [smul_smul, div_mul_cancel₀ _ (hS_pos k).ne']
  -- Apply Venkov's belt theorem (`belt_le_three`) and projective classification (`unimodular_of_belt_le_three`)
  have hbelt := belt_le_three hv_ne hv_nonpar hv_span (hzono_eq.symm ▸ hP)
  obtain ⟨α, hα, huni⟩ := unimodular_of_belt_le_three hv_ne hv_nonpar hv_span hbelt
  -- Lift positive scalings `α : Fin r → ℝ` back to `a : Fin m → ℝ`
  let a : Fin m → ℝ := fun i =>
    if hi : u i = 0 then 1 else (‖u i‖ / S (kOf i hi)) * α (kOf i hi)
  have ha_pos : ∀ i : Fin m, 0 < a i := by
    intro i; dsimp [a]; split_ifs with hi
    · exact one_pos
    · exact mul_pos (div_pos (norm_pos_iff.mpr hi) (hS_pos _)) (hα _)
  have ha_rel : ∀ (i : Fin m) (hi : u i ≠ 0),
      (a i)⁻¹ • u i = canonSign (u i) • ((α (kOf i hi))⁻¹ • v (kOf i hi)) := by
    intro i hi
    let k := kOf i hi
    have hnorm : ‖u i‖ ≠ 0 := norm_ne_zero_iff.mpr hi
    have hSk : S k ≠ 0 := (hS_pos k).ne'
    have hαk : α k ≠ 0 := (hα k).ne'
    dsimp [a, v]
    simp only [hi, ↓reduceDIte]
    conv_lhs => arg 2; rw [eq_canonSign_norm_smul_canonDir hi, ← hdir_kOf i hi]
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [hnorm, hSk, hαk]
  refine ⟨a, ha_pos, ?_⟩
  intro I b hb i j
  have hI_ne : ∀ l : Fin 3, u (I l) ≠ 0 := by
    intro l h0
    have hbl : b l = 0 := by rw [hb l, h0, smul_zero]
    exact b.ne_zero l hbl
  let J : Fin 3 → Fin r := fun l => kOf (I l) (hI_ne l)
  let σj : Fin 3 → ℝ := fun l => canonSign (u (I l))
  have hσj_sq : ∀ l : Fin 3, σj l * σj l = 1 := by
    intro l; rcases canonSign_cases (u (I l)) with h | h <;> simp [σj, h]
  have hσj_ne : ∀ l : Fin 3, σj l ≠ 0 := by
    intro l; rcases canonSign_cases (u (I l)) with h | h <;> simp [σj, h]
  let b' : Basis (Fin 3) ℝ E3 := b.unitsSMul (fun l => Units.mk0 (σj l) (hσj_ne l))
  have hb'_eq : ∀ l : Fin 3, b' l = (α (J l))⁻¹ • v (J l) := by
    intro l
    have : b' l = σj l • b l := by simp [b', Basis.unitsSMul]
    rw [this, hb l, ha_rel (I l) (hI_ne l), smul_smul, hσj_sq l, one_smul]
  have hrepr_rel : ∀ w : E3, b.repr w j = σj j * b'.repr w j := by
    intro w
    have h1 : w = ∑ l : Fin 3, (b'.repr w l * σj l) • b l := by
      calc w = ∑ l : Fin 3, b'.repr w l • b' l := (b'.sum_repr w).symm
        _ = ∑ l : Fin 3, (b'.repr w l * σj l) • b l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            have : b' l = σj l • b l := by simp [b', Basis.unitsSMul]
            rw [this, smul_smul]
    have h2 := congrArg (fun z => b.repr z j) h1
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h2
    linarith
  by_cases hi : u i = 0
  · refine ⟨0, ?_⟩
    rw [hi, smul_zero, map_zero]; simp
  · obtain ⟨n, hn⟩ := huni J b' hb'_eq (kOf i hi) j
    have hval : b.repr ((a i)⁻¹ • u i) j = σj j * (canonSign (u i) * (n : ℝ)) := by
      rw [hrepr_rel, ha_rel i hi, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hn]
    rcases canonSign_cases (u (I j)) with h1 | h1 <;> rcases canonSign_cases (u i) with h2 | h2
    · exact ⟨n, by rw [hval]; simp [σj, h1, h2]⟩
    · exact ⟨-n, by rw [hval]; simp [σj, h1, h2]⟩
    · exact ⟨-n, by rw [hval]; simp [σj, h1, h2]⟩
    · exact ⟨n, by rw [hval]; simp [σj, h1, h2]⟩

end OMA.P_wp_in_parallelohedron_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1.H3 :=
  OMA.P_wp_in_parallelohedron_R1_H1_R1_H2_R1_H3.unimodular_scaling_3d
