import OMAStatements.S_mo_443715

/-!
# Proof of Equivariant Classifying Space and Manifold Models (mo-443715)

Complete first-principles proof of `OMA.S_mo_443715.main`.
-/

namespace OMA.S_mo_443715

/-! ### Helper Lemmas for Circle and Complex Norms -/

private theorem circle_ext {u v : Circle} (h : u.val = v.val) : u = v := by
  cases u; cases v; simp only [Circle.mk.injEq]; exact h

private theorem circle_val_one : (1 : Circle).val = 1 := rfl
private theorem circle_val_mul (u v : Circle) : (u * v).val = u.val * v.val := rfl

private theorem circle_val_ne_zero (u : Circle) : u.val ≠ 0 := by
  intro h
  have h1 := u.normSq_eq
  rw [h, map_zero] at h1
  exact zero_ne_one h1

private theorem normSq_eq_zero_iff (z : ℂ) : Complex.normSq z = 0 ↔ z = 0 :=
  Complex.normSq_eq_zero

private theorem normSq_pos_of_ne_zero {z : ℂ} (hz : z ≠ 0) : 0 < Complex.normSq z :=
  lt_of_le_of_ne (Complex.normSq_nonneg z) (Ne.symm (mt (normSq_eq_zero_iff z).mp hz))

private theorem unitaryRep_act_zero {G : Type*} [Group G] {d : ℕ}
    (ρ : UnitaryRep G d) (g : G) : ρ.act g 0 = 0 := by
  have h := ρ.act_smul g (0 : ℂ) 0
  simpa using h

/-! ### Helper Lemmas for $\mathcal{U}$: Norm, Metric, Triangle Inequality, and Continuity -/

private theorem univNormSq_nonneg {G : Type*} [Group G] {F : RepFamily G}
    (v : UniverseVec F) : 0 ≤ univNormSq v :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

private theorem univNormSq_eq_sum_of_sub {G : Type*} [Group G] {F : RepFamily G}
    (v : UniverseVec F) (S : Finset (UnivIdx F)) (hS : v.support ⊆ S) :
    univNormSq v = ∑ idx ∈ S, Complex.normSq (v idx) := by
  unfold univNormSq
  rw [Finsupp.sum]
  exact Finset.sum_subset hS (fun idx _ hn => by
    rw [Finsupp.notMem_support_iff.mp hn, map_zero])

private theorem univNormSq_eq_zero_iff {G : Type*} [Group G] {F : RepFamily G}
    (v : UniverseVec F) : univNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext idx
    have hle : Complex.normSq (v idx) ≤ univNormSq v := by
      by_cases hm : idx ∈ v.support
      · exact Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (v i)) hm
      · rw [Finsupp.notMem_support_iff.mp hm, map_zero]
        exact univNormSq_nonneg v
    have h0 : Complex.normSq (v idx) = 0 :=
      le_antisymm (h ▸ hle) (Complex.normSq_nonneg _)
    exact (normSq_eq_zero_iff (v idx)).mp h0
  · intro h
    subst h
    unfold univNormSq
    simp

private noncomputable def univNorm {G : Type*} [Group G] {F : RepFamily G}
    (v : UniverseVec F) : ℝ :=
  Real.sqrt (univNormSq v)

private theorem univNorm_sq {G : Type*} [Group G] {F : RepFamily G}
    (v : UniverseVec F) : univNorm v ^ 2 = univNormSq v :=
  Real.sq_sqrt (univNormSq_nonneg v)

private theorem univNorm_pos_of_ne_zero {G : Type*} [Group G] {F : RepFamily G}
    {v : UniverseVec F} (hv : v ≠ 0) : 0 < univNorm v := by
  unfold univNorm
  rw [Real.sqrt_pos]
  exact lt_of_le_of_ne (univNormSq_nonneg v) (Ne.symm (mt (univNormSq_eq_zero_iff v).mp hv))

private theorem smulUniv_apply {G : Type*} [Group G] {F : RepFamily G}
    (c : ℂ) (v : UniverseVec F) (idx : UnivIdx F) :
    smulUniv c v idx = c * v idx :=
  Finsupp.mapRange_apply

private theorem smulUniv_zero_left {G : Type*} [Group G] {F : RepFamily G}
    (v : UniverseVec F) : smulUniv 0 v = 0 := by
  ext idx; simp [smulUniv_apply]

private theorem smulUniv_one_left {G : Type*} [Group G] {F : RepFamily G}
    (v : UniverseVec F) : smulUniv 1 v = v := by
  ext idx; simp [smulUniv_apply]

private theorem univNormSq_smulUniv {G : Type*} [Group G] {F : RepFamily G}
    (c : ℂ) (v : UniverseVec F) :
    univNormSq (smulUniv c v) = Complex.normSq c * univNormSq v := by
  have hsub : (smulUniv c v).support ⊆ v.support := by
    intro idx hidx
    rw [Finsupp.mem_support_iff, smulUniv_apply] at hidx
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hidx)
  rw [univNormSq_eq_sum_of_sub _ v.support hsub, univNormSq_eq_sum_of_sub v v.support (Finset.Subset.refl _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  rw [smulUniv_apply, map_mul]

private theorem univNorm_smulUniv_ofReal {G : Type*} [Group G] {F : RepFamily G}
    (r : ℝ) (v : UniverseVec F) :
    univNorm (smulUniv (r : ℂ) v) = |r| * univNorm v := by
  unfold univNorm
  rw [univNormSq_smulUniv, Complex.normSq_ofReal, Real.sqrt_mul (mul_self_nonneg r),
    Real.sqrt_mul_self_eq_abs]

private theorem complex_normSq_add_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (z w : ℂ) :
    Complex.normSq (z + w) ≤ (1 + b / a) * Complex.normSq z + (1 + a / b) * Complex.normSq w := by
  have hdiff :
      ((1 + b / a) * Complex.normSq z + (1 + a / b) * Complex.normSq w) - Complex.normSq (z + w) =
      (1 / (a * b)) * Complex.normSq ((b : ℂ) * z - (a : ℂ) * w) := by
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring
  have hnonneg : 0 ≤ (1 / (a * b)) * Complex.normSq ((b : ℂ) * z - (a : ℂ) * w) :=
    mul_nonneg (one_div_nonneg.mpr (le_of_lt (mul_pos ha hb))) (Complex.normSq_nonneg _)
  linarith

private theorem univNorm_add_le {G : Type*} [Group G] {F : RepFamily G}
    (u v : UniverseVec F) : univNorm (u + v) ≤ univNorm u + univNorm v := by
  by_cases hu : u = 0
  · subst hu; simp [univNorm, univNormSq]
  by_cases hv : v = 0
  · subst hv; simp [univNorm, univNormSq]
  have ha : 0 < univNorm u := univNorm_pos_of_ne_zero hu
  have hb : 0 < univNorm v := univNorm_pos_of_ne_zero hv
  let S : Finset (UnivIdx F) := u.support ∪ v.support
  have hsub_u : u.support ⊆ S := Finset.subset_union_left
  have hsub_v : v.support ⊆ S := Finset.subset_union_right
  have hsub_uv : (u + v).support ⊆ S := Finset.Subset.trans Finsupp.support_add (Finset.Subset.refl _)
  have hsq : univNormSq (u + v) ≤ (univNorm u + univNorm v) ^ 2 := by
    rw [univNormSq_eq_sum_of_sub (u + v) S hsub_uv]
    calc ∑ idx ∈ S, Complex.normSq ((u + v) idx)
        ≤ ∑ idx ∈ S, ((1 + univNorm v / univNorm u) * Complex.normSq (u idx) +
            (1 + univNorm u / univNorm v) * Complex.normSq (v idx)) := by
          refine Finset.sum_le_sum (fun idx _ => ?_)
          exact complex_normSq_add_bound (univNorm u) (univNorm v) ha hb (u idx) (v idx)
      _ = (1 + univNorm v / univNorm u) * univNormSq u +
          (1 + univNorm u / univNorm v) * univNormSq v := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← univNormSq_eq_sum_of_sub u S hsub_u, ← univNormSq_eq_sum_of_sub v S hsub_v]
      _ = (univNorm u + univNorm v) ^ 2 := by
          rw [← univNorm_sq u, ← univNorm_sq v]
          have ha0 : univNorm u ≠ 0 := ne_of_gt ha
          have hb0 : univNorm v ≠ 0 := ne_of_gt hb
          field_simp
          ring
  have hadd_nn : 0 ≤ univNorm u + univNorm v := add_nonneg (le_of_lt ha) (le_of_lt hb)
  calc univNorm (u + v) = Real.sqrt (univNormSq (u + v)) := rfl
    _ ≤ Real.sqrt ((univNorm u + univNorm v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = univNorm u + univNorm v := Real.sqrt_sq hadd_nn

private theorem abs_univNorm_sub_le {G : Type*} [Group G] {F : RepFamily G}
    (u v : UniverseVec F) : |univNorm u - univNorm v| ≤ univNorm (u - v) := by
  have h1 : univNorm u ≤ univNorm (u - v) + univNorm v := by
    have : u = (u - v) + v := (sub_add_cancel u v).symm
    conv_lhs => rw [this]
    exact univNorm_add_le (u - v) v
  have h2 : univNorm v ≤ univNorm (v - u) + univNorm u := by
    have : v = (v - u) + u := (sub_add_cancel v u).symm
    conv_lhs => rw [this]
    exact univNorm_add_le (v - u) u
  have hsymm : univNorm (v - u) = univNorm (u - v) := by
    have : v - u = smulUniv ((-1 : ℝ) : ℂ) (u - v) := by
      ext idx; simp [smulUniv_apply]
    rw [this, univNorm_smulUniv_ofReal]
    simp
  rw [hsymm] at h2
  rw [abs_le]
  constructor <;> linarith

private noncomputable def normalizeUniv {G : Type*} [Group G] {F : RepFamily G}
    (v : UniverseVec F) (hv : v ≠ 0) : EG F :=
  ⟨smulUniv ((univNorm v : ℂ)⁻¹) v, by
    rw [univNormSq_smulUniv, map_inv₀, Complex.normSq_ofReal]
    have hpos : 0 < univNorm v := univNorm_pos_of_ne_zero hv
    have hsq : univNorm v * univNorm v = univNormSq v := by
      rw [← pow_two, univNorm_sq]
    rw [hsq]
    exact inv_mul_cancel₀ (ne_of_gt (lt_of_le_of_ne (univNormSq_nonneg v)
      (Ne.symm (mt (univNormSq_eq_zero_iff v).mp hv))))⟩

private theorem normalizeUniv_eq_of_eq {G : Type*} [Group G] {F : RepFamily G}
    {v₁ v₂ : UniverseVec F} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) (heq : v₁ = v₂) :
    normalizeUniv v₁ h₁ = normalizeUniv v₂ h₂ := by
  subst heq; rfl

private theorem univDist_normalize_le {G : Type*} [Group G] {F : RepFamily G}
    (u u₀ : UniverseVec F) (hu : u ≠ 0) (hu₀ : u₀ ≠ 0) :
    univDist (normalizeUniv u hu).1 (normalizeUniv u₀ hu₀).1 ≤
      2 * univDist u u₀ / univNorm u₀ := by
  have hnu : 0 < univNorm u := univNorm_pos_of_ne_zero hu
  have hnu0 : 0 < univNorm u₀ := univNorm_pos_of_ne_zero hu₀
  have hnu_ne : univNorm u ≠ 0 := ne_of_gt hnu
  have hnu0_ne : univNorm u₀ ≠ 0 := ne_of_gt hnu0
  have hsplit : (normalizeUniv u hu).1 - (normalizeUniv u₀ hu₀).1 =
      smulUniv (((univNorm u₀)⁻¹ : ℝ) : ℂ) (u - u₀) +
      smulUniv ((((univNorm u)⁻¹ - (univNorm u₀)⁻¹ : ℝ)) : ℂ) u := by
    ext idx
    simp only [Finsupp.sub_apply, Finsupp.add_apply, normalizeUniv, smulUniv_apply]
    push_cast
    ring
  change univNorm ((normalizeUniv u hu).1 - (normalizeUniv u₀ hu₀).1) ≤
    2 * univNorm (u - u₀) / univNorm u₀
  rw [hsplit]
  calc univNorm (smulUniv (((univNorm u₀)⁻¹ : ℝ) : ℂ) (u - u₀) +
        smulUniv ((((univNorm u)⁻¹ - (univNorm u₀)⁻¹ : ℝ)) : ℂ) u)
      ≤ univNorm (smulUniv (((univNorm u₀)⁻¹ : ℝ) : ℂ) (u - u₀)) +
        univNorm (smulUniv ((((univNorm u)⁻¹ - (univNorm u₀)⁻¹ : ℝ)) : ℂ) u) :=
        univNorm_add_le _ _
    _ = |(univNorm u₀)⁻¹| * univNorm (u - u₀) +
        |(univNorm u)⁻¹ - (univNorm u₀)⁻¹| * univNorm u := by
        rw [univNorm_smulUniv_ofReal, univNorm_smulUniv_ofReal]
    _ = univNorm (u - u₀) / univNorm u₀ + |univNorm u₀ - univNorm u| / univNorm u₀ := by
        rw [abs_of_pos (inv_pos.mpr hnu0), inv_mul_eq_div]
        congr 1
        have hsub : (univNorm u)⁻¹ - (univNorm u₀)⁻¹ =
            (univNorm u₀ - univNorm u) / (univNorm u * univNorm u₀) := by
          field_simp
        rw [hsub, abs_div, abs_of_pos (mul_pos hnu hnu0)]
        field_simp
    _ ≤ univNorm (u - u₀) / univNorm u₀ + univNorm (u - u₀) / univNorm u₀ := by
        have habs : |univNorm u₀ - univNorm u| ≤ univNorm (u - u₀) := by
          rw [abs_sub_comm]; exact abs_univNorm_sub_le u u₀
        linarith [div_le_div_of_nonneg_right habs (le_of_lt hnu0)]
    _ = 2 * univNorm (u - u₀) / univNorm u₀ := by ring

private noncomputable def linHom {G : Type*} [Group G] {F : RepFamily G}
    {S : Type*} (A B : S → EG F)
    (hne : ∀ (t : UnitInterval) (x : S),
      smulUniv ((1 - t.1 : ℝ) : ℂ) (A x).1 + smulUniv ((t.1 : ℝ) : ℂ) (B x).1 ≠ 0)
    (t : UnitInterval) (x : S) : EG F :=
  normalizeUniv
    (smulUniv ((1 - t.1 : ℝ) : ℂ) (A x).1 + smulUniv ((t.1 : ℝ) : ℂ) (B x).1)
    (hne t x)

private theorem normalized_lin_homotopy_continuous {G : Type*} [Group G] {F : RepFamily G}
    {S : Type*} (dS : S → S → ℝ) (A B : S → EG F)
    (hA : IsMetricContinuousMap dS A) (hB : IsMetricContinuousMap dS B)
    (hne : ∀ (t : UnitInterval) (x : S),
      smulUniv ((1 - t.1 : ℝ) : ℂ) (A x).1 + smulUniv ((t.1 : ℝ) : ℂ) (B x).1 ≠ 0) :
    IsMetricContinuousHomotopy dS (linHom A B hne) := by
  intro t₀ x₀ ε hε
  let w : UnitInterval → S → UniverseVec F :=
    fun t x => smulUniv ((1 - t.1 : ℝ) : ℂ) (A x).1 + smulUniv ((t.1 : ℝ) : ℂ) (B x).1
  have hr₀ : 0 < univNorm (w t₀ x₀) := univNorm_pos_of_ne_zero (hne t₀ x₀)
  have hε₁ : 0 < ε * univNorm (w t₀ x₀) / 6 := by positivity
  rcases hA x₀ (ε * univNorm (w t₀ x₀) / 6) hε₁ with ⟨δA, hδA, hA_cont⟩
  rcases hB x₀ (ε * univNorm (w t₀ x₀) / 6) hε₁ with ⟨δB, hδB, hB_cont⟩
  refine ⟨min (ε * univNorm (w t₀ x₀) / 6) (min δA δB), by positivity, ?_⟩
  intro t x ht hx
  have ht' : |t.1 - t₀.1| < ε * univNorm (w t₀ x₀) / 6 :=
    lt_of_lt_of_le ht (min_le_left _ _)
  have hxA : dS x x₀ < δA :=
    lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_left _ _))
  have hxB : dS x x₀ < δB :=
    lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_right _ _))
  have hAx : univNorm ((A x).1 - (A x₀).1) < ε * univNorm (w t₀ x₀) / 6 := hA_cont x hxA
  have hBx : univNorm ((B x).1 - (B x₀).1) < ε * univNorm (w t₀ x₀) / 6 := hB_cont x hxB
  have hdiff : w t x - w t₀ x₀ =
      smulUniv (((t.1 - t₀.1 : ℝ)) : ℂ) ((B x₀).1 - (A x₀).1) +
      (smulUniv ((1 - t.1 : ℝ) : ℂ) ((A x).1 - (A x₀).1) +
       smulUniv ((t.1 : ℝ) : ℂ) ((B x).1 - (B x₀).1)) := by
    ext idx
    change ((1 - t.1 : ℝ) : ℂ) * (A x).1 idx + ((t.1 : ℝ) : ℂ) * (B x).1 idx -
        (((1 - t₀.1 : ℝ) : ℂ) * (A x₀).1 idx + ((t₀.1 : ℝ) : ℂ) * (B x₀).1 idx) =
      ((t.1 - t₀.1 : ℝ) : ℂ) * ((B x₀).1 idx - (A x₀).1 idx) +
      (((1 - t.1 : ℝ) : ℂ) * ((A x).1 idx - (A x₀).1 idx) +
       ((t.1 : ℝ) : ℂ) * ((B x).1 idx - (B x₀).1 idx))
    push_cast
    ring
  have hBA : univNorm ((B x₀).1 - (A x₀).1) ≤ 2 := by
    have hsub : (B x₀).1 - (A x₀).1 = (B x₀).1 + smulUniv ((-1 : ℝ) : ℂ) (A x₀).1 := by
      ext idx; simp [smulUniv_apply, sub_eq_add_neg]
    rw [hsub]
    calc univNorm ((B x₀).1 + smulUniv ((-1 : ℝ) : ℂ) (A x₀).1)
        ≤ univNorm (B x₀).1 + univNorm (smulUniv ((-1 : ℝ) : ℂ) (A x₀).1) :=
          univNorm_add_le _ _
      _ = univNorm (B x₀).1 + |-1| * univNorm (A x₀).1 := by rw [univNorm_smulUniv_ofReal]
      _ = 1 + 1 := by
          unfold univNorm
          rw [(B x₀).2, (A x₀).2]
          norm_num
      _ = 2 := by norm_num
  have hdist_w : univDist (w t x) (w t₀ x₀) < ε * univNorm (w t₀ x₀) / 2 := by
    change univNorm (w t x - w t₀ x₀) < _
    rw [hdiff]
    have h1 : univNorm (smulUniv ((t.1 - t₀.1 : ℝ) : ℂ) ((B x₀).1 - (A x₀).1)) ≤
        |t.1 - t₀.1| * 2 := by
      rw [univNorm_smulUniv_ofReal]
      exact mul_le_mul_of_nonneg_left hBA (abs_nonneg _)
    have h2 : univNorm (smulUniv ((1 - t.1 : ℝ) : ℂ) ((A x).1 - (A x₀).1)) ≤
        (1 - t.1) * (ε * univNorm (w t₀ x₀) / 6) := by
      rw [univNorm_smulUniv_ofReal, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
      exact mul_le_mul_of_nonneg_left (le_of_lt hAx) (sub_nonneg.mpr t.2.2)
    have h3 : univNorm (smulUniv ((t.1 : ℝ) : ℂ) ((B x).1 - (B x₀).1)) ≤
        t.1 * (ε * univNorm (w t₀ x₀) / 6) := by
      rw [univNorm_smulUniv_ofReal, abs_of_nonneg t.2.1]
      exact mul_le_mul_of_nonneg_left (le_of_lt hBx) t.2.1
    have htri1 := univNorm_add_le
      (smulUniv ((t.1 - t₀.1 : ℝ) : ℂ) ((B x₀).1 - (A x₀).1))
      (smulUniv ((1 - t.1 : ℝ) : ℂ) ((A x).1 - (A x₀).1) +
       smulUniv ((t.1 : ℝ) : ℂ) ((B x).1 - (B x₀).1))
    have htri2 := univNorm_add_le
      (smulUniv ((1 - t.1 : ℝ) : ℂ) ((A x).1 - (A x₀).1))
      (smulUniv ((t.1 : ℝ) : ℂ) ((B x).1 - (B x₀).1))
    linarith
  have hnorm_le := univDist_normalize_le (w t x) (w t₀ x₀) (hne t x) (hne t₀ x₀)
  calc univDist (normalizeUniv (w t x) (hne t x)).1 (normalizeUniv (w t₀ x₀) (hne t₀ x₀)).1
      ≤ 2 * univDist (w t x) (w t₀ x₀) / univNorm (w t₀ x₀) := hnorm_le
    _ < 2 * (ε * univNorm (w t₀ x₀) / 2) / univNorm (w t₀ x₀) := by
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hdist_w (by norm_num)) hr₀
    _ = ε := by
        have hr0_ne : univNorm (w t₀ x₀) ≠ 0 := ne_of_gt hr₀
        field_simp

private noncomputable def concatHom {S α : Type*}
    (H₁ H₂ : UnitInterval → S → α) (t : UnitInterval) (x : S) : α :=
  if h : t.1 ≤ 1 / 2 then
    H₁ ⟨2 * t.1, by linarith [t.2.1], by linarith⟩ x
  else
    H₂ ⟨2 * t.1 - 1, by linarith, by linarith [t.2.2]⟩ x

private theorem concatHom_zero {S α : Type*} (H₁ H₂ : UnitInterval → S → α) (x : S) :
    concatHom H₁ H₂ ⟨0, le_rfl, zero_le_one⟩ x = H₁ ⟨0, le_rfl, zero_le_one⟩ x := by
  unfold concatHom
  have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [dif_pos hle]
  congr 1; apply Subtype.ext; norm_num

private theorem concatHom_one {S α : Type*} (H₁ H₂ : UnitInterval → S → α) (x : S) :
    concatHom H₁ H₂ ⟨1, zero_le_one, le_rfl⟩ x = H₂ ⟨1, zero_le_one, le_rfl⟩ x := by
  unfold concatHom
  have hgt : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  rw [dif_neg hgt]
  congr 1; apply Subtype.ext; norm_num

private theorem concatHom_continuous {G : Type*} [Group G] {F : RepFamily G}
    {S : Type*} (dS : S → S → ℝ) (H₁ H₂ : UnitInterval → S → EG F)
    (h1 : IsMetricContinuousHomotopy dS H₁) (h2 : IsMetricContinuousHomotopy dS H₂)
    (hmatch : ∀ x, H₁ ⟨1, zero_le_one, le_rfl⟩ x = H₂ ⟨0, le_rfl, zero_le_one⟩ x) :
    IsMetricContinuousHomotopy dS (concatHom H₁ H₂) := by
  intro t₀ x₀ ε hε
  by_cases hlt : t₀.1 < 1 / 2
  · rcases h1 ⟨2 * t₀.1, by linarith [t₀.2.1], by linarith⟩ x₀ ε hε with ⟨δ₁, hδ₁, h1c⟩
    refine ⟨min (1 / 2 - t₀.1) (δ₁ / 2), by positivity, ?_⟩
    intro t x ht hx
    have htle : t.1 ≤ 1 / 2 := by
      have := (abs_lt.mp (lt_of_lt_of_le ht (min_le_left _ _))).2
      linarith
    have ht0le : t₀.1 ≤ 1 / 2 := le_of_lt hlt
    unfold concatHom
    rw [dif_pos htle, dif_pos ht0le]
    apply h1c
    · have := lt_of_lt_of_le ht (min_le_right _ _)
      change |2 * t.1 - 2 * t₀.1| < δ₁
      rw [show 2 * t.1 - 2 * t₀.1 = 2 * (t.1 - t₀.1) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · exact lt_of_lt_of_le hx (le_trans (min_le_right _ _) (by linarith))
  · by_cases hgt : 1 / 2 < t₀.1
    · rcases h2 ⟨2 * t₀.1 - 1, by linarith, by linarith [t₀.2.2]⟩ x₀ ε hε with ⟨δ₂, hδ₂, h2c⟩
      refine ⟨min (t₀.1 - 1 / 2) (δ₂ / 2), by positivity, ?_⟩
      intro t x ht hx
      have htgt : ¬ t.1 ≤ 1 / 2 := by
        have := (abs_lt.mp (lt_of_lt_of_le ht (min_le_left _ _))).1
        linarith
      have ht0gt : ¬ t₀.1 ≤ 1 / 2 := not_le.mpr hgt
      unfold concatHom
      rw [dif_neg htgt, dif_neg ht0gt]
      apply h2c
      · have := lt_of_lt_of_le ht (min_le_right _ _)
        change |(2 * t.1 - 1) - (2 * t₀.1 - 1)| < δ₂
        rw [show (2 * t.1 - 1) - (2 * t₀.1 - 1) = 2 * (t.1 - t₀.1) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      · exact lt_of_lt_of_le hx (le_trans (min_le_right _ _) (by linarith))
    · have ht0_eq : t₀.1 = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      rcases h1 ⟨1, zero_le_one, le_rfl⟩ x₀ ε hε with ⟨δ₁, hδ₁, h1c⟩
      rcases h2 ⟨0, le_rfl, zero_le_one⟩ x₀ ε hε with ⟨δ₂, hδ₂, h2c⟩
      refine ⟨min (δ₁ / 2) (δ₂ / 2), by positivity, ?_⟩
      intro t x ht hx
      have ht0le : t₀.1 ≤ 1 / 2 := le_of_eq ht0_eq
      have hval0 : concatHom H₁ H₂ t₀ x₀ = H₁ ⟨1, zero_le_one, le_rfl⟩ x₀ := by
        unfold concatHom
        rw [dif_pos ht0le]
        congr 1; apply Subtype.ext; change 2 * t₀.1 = 1; linarith
      rw [hval0]
      unfold concatHom
      split_ifs with htle
      · apply h1c
        · have := lt_of_lt_of_le ht (min_le_left _ _)
          change |2 * t.1 - 1| < δ₁
          rw [show 2 * t.1 - 1 = 2 * (t.1 - t₀.1) by linarith, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        · exact lt_of_lt_of_le hx (le_trans (min_le_left _ _) (by linarith))
      · rw [hmatch x₀]
        apply h2c
        · have := lt_of_lt_of_le ht (min_le_right _ _)
          change |(2 * t.1 - 1) - 0| < δ₂
          rw [show (2 * t.1 - 1) - 0 = 2 * (t.1 - t₀.1) by linarith, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        · exact lt_of_lt_of_le hx (le_trans (min_le_right _ _) (by linarith))

/-! ### Part 1: Smooth Affine Manifold Atlas and Projective-Linear $G$-Action on $\mathbb{CP}^{d-1}$ -/

private theorem chartMap_mk {d : ℕ} (k : Fin d) (v : UnitSphere d) (hv : v.1 k ≠ 0) :
    (chartMap d k ⟨Quotient.mk (sphereSetoid d) v, hv⟩).1 = fun j => v.1 j / v.1 k := by
  unfold chartMap
  change (if h : v.1 k ≠ 0 then (⟨fun j => v.1 j / v.1 k, div_self h⟩ : { w : Fin d → ℂ // w k = 1 })
    else ⟨fun _ => 1, rfl⟩).1 = _
  rw [dif_pos hv]

private theorem part1_atlas (d : ℕ) :
    (∀ p : CP d, ∃ k : Fin d, chartDom d k p) ∧
    (∀ (k : Fin d) (p : { p : CP d // chartDom d k p }),
      chartInv d k (chartMap d k p) = p) ∧
    (∀ (k : Fin d) (w : { w : Fin d → ℂ // w k = 1 }),
      chartMap d k (chartInv d k w) = w) ∧
    (∀ (k m : Fin d) (w : { w : Fin d → ℂ // w k = 1 })
      (hm : chartDom d m (chartInv d k w).1),
      (chartMap d m ⟨(chartInv d k w).1, hm⟩).1 = fun j => w.1 j / w.1 m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    refine Quotient.inductionOn p (fun v => ?_)
    by_contra hnone
    push Not at hnone
    have hzero : finNormSq v.1 = 0 := by
      unfold finNormSq
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have hk : v.1 k = 0 := by
        by_contra hne
        exact hnone k hne
      rw [hk, map_zero]
    rw [v.2] at hzero
    exact one_ne_zero hzero
  · intro k ⟨p, hp⟩
    refine Quotient.inductionOn p (fun v hv => ?_) hp
    apply Subtype.ext
    change (chartInv d k (chartMap d k ⟨Quotient.mk (sphereSetoid d) v, hv⟩)).1 =
      Quotient.mk (sphereSetoid d) v
    have hvk : v.1 k ≠ 0 := hv
    have hw : (chartMap d k ⟨Quotient.mk (sphereSetoid d) v, hv⟩).1 =
        fun j => v.1 j / v.1 k := by
      exact chartMap_mk k v hvk
    have hn_pos : 0 < Complex.normSq (v.1 k) := normSq_pos_of_ne_zero hvk
    have hfn : finNormSq (chartMap d k ⟨Quotient.mk (sphereSetoid d) v, hv⟩).1 =
        (Complex.normSq (v.1 k))⁻¹ := by
      rw [hw]
      unfold finNormSq
      simp_rw [map_div₀, div_eq_mul_inv]
      rw [← Finset.sum_mul]
      change finNormSq v.1 * (Complex.normSq (v.1 k))⁻¹ = _
      rw [v.2, one_mul]
    have hsq : Real.sqrt (finNormSq (chartMap d k ⟨Quotient.mk (sphereSetoid d) v, hv⟩).1) =
        (Real.sqrt (Complex.normSq (v.1 k)))⁻¹ := by
      rw [hfn, Real.sqrt_inv]
    let u : Circle := ⟨v.1 k / (Real.sqrt (Complex.normSq (v.1 k)) : ℂ), by
      rw [map_div₀, Complex.normSq_ofReal, Real.mul_self_sqrt (le_of_lt hn_pos)]
      exact div_self (ne_of_gt hn_pos)⟩
    apply Quotient.sound
    refine ⟨u, Subtype.ext (by
      ext j
      change u.val * (((Real.sqrt (finNormSq (chartMap d k ⟨Quotient.mk (sphereSetoid d) v, hv⟩).1) : ℂ)⁻¹) *
        (chartMap d k ⟨Quotient.mk (sphereSetoid d) v, hv⟩).1 j) = v.1 j
      rw [hsq, hw]
      have hsne : (Real.sqrt (Complex.normSq (v.1 k)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hn_pos))
      simp only [u, Complex.ofReal_inv, inv_inv]
      field_simp)⟩
  · intro k w
    apply Subtype.ext
    ext j
    have hpos : 0 < finNormSq w.1 := by
      have hle : Complex.normSq (w.1 k) ≤ finNormSq w.1 :=
        Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (w.1 i)) (Finset.mem_univ k)
      have h1 : Complex.normSq (w.1 k) = 1 := by rw [w.2, Complex.normSq_one]
      linarith
    have hsne : (Real.sqrt (finNormSq w.1) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos)))
    have hne : (Real.sqrt (finNormSq w.1) : ℂ)⁻¹ * w.1 k ≠ 0 := by
      rw [w.2, mul_one]; exact hsne
    let v : UnitSphere d := ⟨((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) • w.1, by
      change ∑ i : Fin d, Complex.normSq (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) * w.1 i) = 1
      simp_rw [map_mul, map_inv₀, Complex.normSq_ofReal]
      rw [← Finset.mul_sum, Real.mul_self_sqrt (le_of_lt hpos)]
      exact inv_mul_cancel₀ (ne_of_gt hpos)⟩
    have hcm : (chartMap d k ⟨Quotient.mk (sphereSetoid d) v, hne⟩).1 j = v.1 j / v.1 k :=
      congrFun (chartMap_mk k v hne) j
    change (chartMap d k ⟨Quotient.mk (sphereSetoid d) v, hne⟩).1 j = w.1 j
    rw [hcm]
    change ((Real.sqrt (finNormSq w.1) : ℂ)⁻¹ * w.1 j) /
      ((Real.sqrt (finNormSq w.1) : ℂ)⁻¹ * w.1 k) = w.1 j
    rw [mul_div_mul_left _ _ hsne, w.2, div_one]
  · intro k m w hm
    ext j
    have hpos : 0 < finNormSq w.1 := by
      have hle : Complex.normSq (w.1 k) ≤ finNormSq w.1 :=
        Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (w.1 i)) (Finset.mem_univ k)
      have h1 : Complex.normSq (w.1 k) = 1 := by rw [w.2, Complex.normSq_one]
      linarith
    have hsne : (Real.sqrt (finNormSq w.1) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos)))
    have hne : (Real.sqrt (finNormSq w.1) : ℂ)⁻¹ * w.1 m ≠ 0 := hm
    let v : UnitSphere d := ⟨((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) • w.1, by
      change ∑ i : Fin d, Complex.normSq (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) * w.1 i) = 1
      simp_rw [map_mul, map_inv₀, Complex.normSq_ofReal]
      rw [← Finset.mul_sum, Real.mul_self_sqrt (le_of_lt hpos)]
      exact inv_mul_cancel₀ (ne_of_gt hpos)⟩
    have hcm : (chartMap d m ⟨Quotient.mk (sphereSetoid d) v, hne⟩).1 j = v.1 j / v.1 m :=
      congrFun (chartMap_mk m v hne) j
    change (chartMap d m ⟨Quotient.mk (sphereSetoid d) v, hne⟩).1 j = w.1 j / w.1 m
    rw [hcm]
    change ((Real.sqrt (finNormSq w.1) : ℂ)⁻¹ * w.1 j) /
      ((Real.sqrt (finNormSq w.1) : ℂ)⁻¹ * w.1 m) = w.1 j / w.1 m
    rw [mul_div_mul_left _ _ hsne]

private theorem part1_action_charts {G : Type} [Group G] (d : ℕ) (ρ : UnitaryRep G d)
    (g : G) (k m : Fin d) (w : { w : Fin d → ℂ // w k = 1 })
    (hm : chartDom d m (cpAct ρ g (chartInv d k w).1)) :
    (chartMap d m ⟨cpAct ρ g (chartInv d k w).1, hm⟩).1 =
      fun j => ρ.act g w.1 j / ρ.act g w.1 m := by
  ext j
  have hpos : 0 < finNormSq w.1 := by
    have hle : Complex.normSq (w.1 k) ≤ finNormSq w.1 :=
      Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (w.1 i)) (Finset.mem_univ k)
    have h1 : Complex.normSq (w.1 k) = 1 := by rw [w.2, Complex.normSq_one]
    linarith
  have hsne : (Real.sqrt (finNormSq w.1) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos)))
  have hne : ρ.act g (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) • w.1) m ≠ 0 := hm
  let v : UnitSphere d := ⟨ρ.act g (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) • w.1), by
    rw [ρ.act_normSq]
    change ∑ i : Fin d, Complex.normSq (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) * w.1 i) = 1
    simp_rw [map_mul, map_inv₀, Complex.normSq_ofReal]
    rw [← Finset.mul_sum, Real.mul_self_sqrt (le_of_lt hpos)]
    exact inv_mul_cancel₀ (ne_of_gt hpos)⟩
  have hcm : (chartMap d m ⟨Quotient.mk (sphereSetoid d) v, hne⟩).1 j = v.1 j / v.1 m :=
    congrFun (chartMap_mk m v hne) j
  change (chartMap d m ⟨Quotient.mk (sphereSetoid d) v, hne⟩).1 j =
    ρ.act g w.1 j / ρ.act g w.1 m
  rw [hcm]
  change (ρ.act g (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) • w.1) j) /
    (ρ.act g (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) • w.1) m) =
    ρ.act g w.1 j / ρ.act g w.1 m
  rw [ρ.act_smul]
  change (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) * ρ.act g w.1 j) /
    (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) * ρ.act g w.1 m) = _
  rw [mul_div_mul_left _ _ hsne]

/-! ### Part 2: Smooth Coordinate-Subspace Embeddings and Colimit Universal Property -/

private theorem shellPairs_mem_iff_p (m : ℕ) (p : ℕ × ℕ) :
    p ∈ shellPairs m ↔ max p.1 p.2 = m := by
  unfold shellPairs
  simp only [List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact max_eq_left (Nat.lt_succ_iff.mp hr)
    · exact max_eq_right (Nat.le_of_lt hk)
  · intro h
    by_cases hle : p.2 ≤ p.1
    · left
      have hm : p.1 = m := by rwa [max_eq_left hle] at h
      exact ⟨p.2, Nat.lt_succ_iff.mpr (hm ▸ hle), Prod.ext hm.symm rfl⟩
    · right
      have hlt : p.1 < p.2 := Nat.lt_of_not_le hle
      have hm : p.2 = m := by rwa [max_eq_right (Nat.le_of_lt hlt)] at h
      exact ⟨p.1, hm ▸ hlt, Prod.ext rfl hm.symm⟩

private theorem allPairsUpTo_mem_iff_p (n : ℕ) (p : ℕ × ℕ) :
    p ∈ allPairsUpTo n ↔ max p.1 p.2 ≤ n := by
  induction n with
  | zero =>
    change p ∈ shellPairs 0 ↔ max p.1 p.2 ≤ 0
    rw [shellPairs_mem_iff_p]; omega
  | succ n ih =>
    change p ∈ allPairsUpTo n ++ shellPairs (n + 1) ↔ max p.1 p.2 ≤ n + 1
    rw [List.mem_append, ih, shellPairs_mem_iff_p]; omega

private theorem stageIdxList_nodup_p {G : Type*} [Group G] (F : RepFamily G) (n : ℕ) :
    (stageIdxList F n).Nodup := by
  have hshell_nd : ∀ m, (shellPairs m).Nodup := by
    intro m; unfold shellPairs; rw [List.nodup_append]
    refine ⟨(List.nodup_range).map (fun _ _ h => (Prod.mk.inj h).2),
      (List.nodup_range).map (fun _ _ h => (Prod.mk.inj h).1), ?_⟩
    intro p₁ hp1 p₂ hp2 heq; subst heq
    rcases List.mem_map.mp hp1 with ⟨r, _, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨k, hk, heq2⟩
    have hkm : k = m := (Prod.mk.inj heq2).1
    have hlt : k < m := List.mem_range.mp hk
    omega
  have hall_nd : (allPairsUpTo n).Nodup := by
    induction n with
    | zero => exact hshell_nd 0
    | succ m ih =>
      change (allPairsUpTo m ++ shellPairs (m + 1)).Nodup
      rw [List.nodup_append]
      refine ⟨ih, hshell_nd (m + 1), ?_⟩
      intro p₁ hp1 p₂ hp2 heq; subst heq
      have h1 := (allPairsUpTo_mem_iff_p m p₁).mp hp1
      have h2 := (shellPairs_mem_iff_p (m + 1) p₁).mp hp2; omega
  unfold stageIdxList; rw [List.nodup_flatMap]
  refine ⟨fun p _ => (List.nodup_finRange (F.dim p.2)).map (fun j₁ j₂ heq => by
      have h2 : (⟨p.2, j₁⟩ : Σ r : ℕ, Fin (F.dim r)) = ⟨p.2, j₂⟩ := by injection heq
      exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2),
    hall_nd.pairwise_of_forall_ne (fun p₁ _ p₂ _ hne => by
      intro idx h1 h2
      rcases List.mem_map.mp h1 with ⟨j₁, _, rfl⟩
      rcases List.mem_map.mp h2 with ⟨j₂, _, heq⟩
      apply hne
      exact Prod.ext (congrArg Sigma.fst heq).symm
        (congrArg (fun x : UnivIdx F => x.2.1) heq).symm)⟩

private theorem stageIdxList_mem_iff_p {G : Type*} [Group G] (F : RepFamily G) (n : ℕ)
    (idx : UnivIdx F) : idx ∈ stageIdxList F n ↔ max idx.1 idx.2.1 ≤ n := by
  unfold stageIdxList; rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hm⟩
    rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
    exact (allPairsUpTo_mem_iff_p n p).mp hp
  · intro hle
    exact ⟨(idx.1, idx.2.1), (allPairsUpTo_mem_iff_p n (idx.1, idx.2.1)).mpr hle,
      List.mem_map.mpr ⟨idx.2.2, List.mem_finRange _, rfl⟩⟩

private theorem stageToUniv_apply_get_p {G : Type*} [Group G] (F : RepFamily G) (n : ℕ)
    (v : Fin (stageDim F n) → ℂ) (i : Fin (stageDim F n)) :
    stageToUniv F n v (stageIdxList F n)[i] = v i := by
  unfold stageToUniv
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp [Finsupp.single_eq_same]
  · intro j _ hji
    exact Finsupp.single_eq_of_ne (fun heq =>
      hji (Fin.ext ((List.Nodup.getElem_inj_iff (stageIdxList_nodup_p F n)).mp heq.symm)))
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem stageToUniv_apply_not_mem_p {G : Type*} [Group G] (F : RepFamily G) (n : ℕ)
    (v : Fin (stageDim F n) → ℂ) (idx : UnivIdx F) (h : idx ∉ stageIdxList F n) :
    stageToUniv F n v idx = 0 := by
  unfold stageToUniv
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero (fun j _ => Finsupp.single_eq_of_ne (fun heq =>
    h (heq ▸ List.getElem_mem j.2)))

private theorem stageDim_le_succ_p {G : Type*} [Group G] (F : RepFamily G) (n : ℕ) :
    stageDim F n ≤ stageDim F (n + 1) := by
  change (stageIdxList F n).length ≤ (stageIdxList F (n + 1)).length
  unfold stageIdxList
  change _ ≤ ((allPairsUpTo n ++ shellPairs (n + 1)).flatMap _).length
  rw [List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

private theorem stageIdxList_succ_getElem {G : Type*} [Group G] (F : RepFamily G) (n : ℕ)
    (i : Fin (stageDim F n)) :
    (stageIdxList F (n + 1))[i.1]'(Nat.lt_of_lt_of_le i.2 (stageDim_le_succ_p F n)) =
      (stageIdxList F n)[i.1] := by
  have heq : stageIdxList F (n + 1) = stageIdxList F n ++
      (shellPairs (n + 1)).flatMap (fun p =>
        (List.finRange (F.dim p.2)).map (fun j => (⟨p.1, p.2, j⟩ : UnivIdx F))) := by
    unfold stageIdxList
    change (allPairsUpTo n ++ shellPairs (n + 1)).flatMap _ = _
    rw [List.flatMap_append]
  simp only [heq]
  exact List.getElem_append_left i.2

private theorem stageToUniv_padVec {G : Type*} [Group G] (F : RepFamily G) (n : ℕ)
    (h : stageDim F n ≤ stageDim F (n + 1)) (v : Fin (stageDim F n) → ℂ) :
    stageToUniv F (n + 1) (padVec h v) = stageToUniv F n v := by
  ext idx
  by_cases hm : idx ∈ stageIdxList F n
  · rcases List.mem_iff_getElem.mp hm with ⟨k, hk, rfl⟩
    have h1 : stageToUniv F n v ((stageIdxList F n)[k]'hk) = v ⟨k, hk⟩ :=
      stageToUniv_apply_get_p F n v ⟨k, hk⟩
    have hk' : k < stageDim F (n + 1) := Nat.lt_of_lt_of_le hk h
    have hget : (stageIdxList F (n + 1))[k]'hk' = (stageIdxList F n)[k]'hk :=
      stageIdxList_succ_getElem F n ⟨k, hk⟩
    have h2 : stageToUniv F (n + 1) (padVec h v) ((stageIdxList F (n + 1))[k]'hk') =
        padVec h v ⟨k, hk'⟩ :=
      stageToUniv_apply_get_p F (n + 1) (padVec h v) ⟨k, hk'⟩
    rw [h1, ← hget, h2]
    unfold padVec
    exact dif_pos hk
  · rw [stageToUniv_apply_not_mem_p F n v idx hm]
    by_cases hm2 : idx ∈ stageIdxList F (n + 1)
    · rcases List.mem_iff_getElem.mp hm2 with ⟨k, hk, rfl⟩
      have h2 : stageToUniv F (n + 1) (padVec h v) ((stageIdxList F (n + 1))[k]'hk) =
          padVec h v ⟨k, hk⟩ :=
        stageToUniv_apply_get_p F (n + 1) (padVec h v) ⟨k, hk⟩
      rw [h2]
      unfold padVec
      have hge : ¬ k < stageDim F n := by
        intro hlt
        have hget : (stageIdxList F (n + 1))[k]'hk = (stageIdxList F n)[k]'hlt :=
          stageIdxList_succ_getElem F n ⟨k, hlt⟩
        exact hm (hget ▸ List.getElem_mem hlt)
      simp [hge]
    · exact stageToUniv_apply_not_mem_p F (n + 1) (padVec h v) idx hm2

private theorem stageToUniv_stageRep {G : Type*} [Group G] (F : RepFamily G) (n : ℕ)
    (g : G) (v : Fin (stageDim F n) → ℂ) :
    stageToUniv F n ((stageRep F n).act g v) = univAct F g (stageToUniv F n v) := by
  ext idx
  by_cases hm : idx ∈ stageIdxList F n
  · rcases List.mem_iff_getElem.mp hm with ⟨k, hk, rfl⟩
    exact stageToUniv_apply_get_p F n ((stageRep F n).act g v) ⟨k, hk⟩
  · rw [stageToUniv_apply_not_mem_p F n _ idx hm]
    symm
    change (F.rep idx.2.1).act g (fun j => stageToUniv F n v ⟨idx.1, idx.2.1, j⟩) idx.2.2 = 0
    have hzero : (fun j : Fin (F.dim idx.2.1) => stageToUniv F n v ⟨idx.1, idx.2.1, j⟩) = 0 := by
      ext j
      apply stageToUniv_apply_not_mem_p
      intro hmem
      exact hm ((stageIdxList_mem_iff_p F n idx).mpr
        ((stageIdxList_mem_iff_p F n ⟨idx.1, idx.2.1, j⟩).mp hmem))
    rw [hzero, unitaryRep_act_zero]; rfl

private theorem part2_stage_props {G : Type} [Group G] (F : RepFamily G) (n : ℕ) :
    Function.Injective (stageEmbed F n) ∧
    (∀ g p, stageEmbed F n (cpAct (stageRep F n) g p) =
      cpAct (stageRep F (n + 1)) g (stageEmbed F n p)) ∧
    (∀ (h : stageDim F n ≤ stageDim F (n + 1))
      (k : Fin (stageDim F n)) (w : { w : Fin (stageDim F n) → ℂ // w k = 1 })
      (hm : chartDom (stageDim F (n + 1)) (Fin.castLE h k)
        (stageEmbed F n (chartInv (stageDim F n) k w).1)),
      (chartMap (stageDim F (n + 1)) (Fin.castLE h k)
        ⟨stageEmbed F n (chartInv (stageDim F n) k w).1, hm⟩).1 =
          padVec h w.1) ∧
    (∀ p, toBG F (n + 1) (stageEmbed F n p) = toBG F n p) ∧
    Function.Injective (toBG F n) ∧
    (∀ g p, toBG F n (cpAct (stageRep F n) g p) = bgAct F g (toBG F n p)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p₁ p₂ heq
    refine Quotient.inductionOn₂ p₁ p₂ (fun v₁ v₂ hq => ?_) heq
    rcases Quotient.exact hq with ⟨u, hu⟩
    apply Quotient.sound
    refine ⟨u, Subtype.ext (by
      ext i
      have hi := congrFun (congrArg Subtype.val hu) (Fin.castLE (stageDim_le_succ_p F n) i)
      change u.val * padVec (stageDim_le_succ_p F n) v₁.1 (Fin.castLE _ i) =
        padVec (stageDim_le_succ_p F n) v₂.1 (Fin.castLE _ i) at hi
      unfold padVec at hi
      change u.val * v₁.1 i = v₂.1 i
      simpa [i.2] using hi)⟩
  · intro g p
    refine Quotient.inductionOn p (fun v => ?_)
    apply Quotient.sound
    refine ⟨1, Subtype.ext (by
      ext j
      change (1 : ℂ) * padVec (stageDim_le_succ_p F n) ((stageRep F n).act g v.1) j =
        (stageRep F (n + 1)).act g (padVec (stageDim_le_succ_p F n) v.1) j
      rw [one_mul]
      have h1 := congrArg (fun u : UniverseVec F => u (stageIdxList F (n + 1))[j])
        (stageToUniv_padVec F n (stageDim_le_succ_p F n) ((stageRep F n).act g v.1))
      rw [stageToUniv_apply_get_p F (n + 1)] at h1
      rw [h1, stageToUniv_stageRep, ← stageToUniv_padVec F n (stageDim_le_succ_p F n) v.1]
      rfl)⟩
  · intro h k w hm
    ext j
    have hpos : 0 < finNormSq w.1 := by
      have hle : Complex.normSq (w.1 k) ≤ finNormSq w.1 :=
        Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (w.1 i)) (Finset.mem_univ k)
      have h1 : Complex.normSq (w.1 k) = 1 := by rw [w.2, Complex.normSq_one]
      linarith
    have hsne : (Real.sqrt (finNormSq w.1) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos)))
    have hne : padVec (stageDim_le_succ_p F n) (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) • w.1)
        (Fin.castLE h k) ≠ 0 := hm
    let v : UnitSphere (stageDim F (n + 1)) :=
      ⟨padVec (stageDim_le_succ_p F n) (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) • w.1), by
        have hnorm : finNormSq (padVec (stageDim_le_succ_p F n) (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) • w.1)) =
            finNormSq (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) • w.1) := by
          unfold finNormSq padVec
          let S : Finset (Fin (stageDim F (n + 1))) := Finset.univ.image (Fin.castLE (stageDim_le_succ_p F n))
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hnot => by
            have hge : ¬ j.1 < stageDim F n := fun hlt =>
              hnot (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [hge])]
          dsimp only [S]
          rw [Finset.sum_image]
          · exact Finset.sum_congr rfl (fun i _ => by simp [i.2])
          · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (fun x : Fin (stageDim F (n + 1)) => x.val) heq)
        rw [hnorm]
        change ∑ i : Fin (stageDim F n), Complex.normSq (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) * w.1 i) = 1
        simp_rw [map_mul, map_inv₀, Complex.normSq_ofReal]
        rw [← Finset.mul_sum, Real.mul_self_sqrt (le_of_lt hpos)]
        exact inv_mul_cancel₀ (ne_of_gt hpos)⟩
    have hcm : (chartMap (stageDim F (n + 1)) (Fin.castLE h k)
        ⟨Quotient.mk (sphereSetoid (stageDim F (n + 1))) v, hne⟩).1 j =
        v.1 j / v.1 (Fin.castLE h k) :=
      congrFun (chartMap_mk (Fin.castLE h k) v hne) j
    change (chartMap (stageDim F (n + 1)) (Fin.castLE h k)
      ⟨Quotient.mk (sphereSetoid (stageDim F (n + 1))) v, hne⟩).1 j = padVec h w.1 j
    rw [hcm]
    change padVec (stageDim_le_succ_p F n) (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) • w.1) j /
      padVec (stageDim_le_succ_p F n) (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) • w.1) (Fin.castLE h k) =
      padVec h w.1 j
    unfold padVec
    have hklt : (Fin.castLE h k).1 < stageDim F n := k.2
    rw [dif_pos hklt]
    have hkeq : (⟨(Fin.castLE h k).1, hklt⟩ : Fin (stageDim F n)) = k := Fin.ext rfl
    rw [hkeq]
    change (if hj : j.1 < stageDim F n then ((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) * w.1 ⟨j.1, hj⟩ else 0) /
      (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) * w.1 k) = _
    rw [w.2, mul_one]
    split_ifs with hj
    · exact mul_div_cancel_left₀ _ hsne
    · exact zero_div _
  · intro p
    refine Quotient.inductionOn p (fun v => ?_)
    apply Quotient.sound
    refine ⟨1, Subtype.ext (by
      change smulUniv (1 : ℂ) (stageToUniv F (n + 1) (padVec (stageDim_le_succ_p F n) v.1)) =
        stageToUniv F n v.1
      rw [smulUniv_one_left, stageToUniv_padVec])⟩
  · intro p₁ p₂ heq
    refine Quotient.inductionOn₂ p₁ p₂ (fun v₁ v₂ hq => ?_) heq
    rcases Quotient.exact hq with ⟨u, hu⟩
    apply Quotient.sound
    refine ⟨u, Subtype.ext (by
      ext i
      have hi := congrArg (fun x : EG F => x.1 (stageIdxList F n)[i]) hu
      change u.val * stageToUniv F n v₁.1 (stageIdxList F n)[i] =
        stageToUniv F n v₂.1 (stageIdxList F n)[i] at hi
      rw [stageToUniv_apply_get_p, stageToUniv_apply_get_p] at hi
      exact hi)⟩
  · intro g p
    refine Quotient.inductionOn p (fun v => ?_)
    apply Quotient.sound
    refine ⟨1, Subtype.ext (by
      change smulUniv (1 : ℂ) (stageToUniv F n ((stageRep F n).act g v.1)) =
        univAct F g (stageToUniv F n v.1)
      rw [smulUniv_one_left, stageToUniv_stageRep])⟩

private def stageEmbedIter {G : Type*} [Group G] (F : RepFamily G) :
    ∀ (n k : ℕ), CP (stageDim F n) → CP (stageDim F (n + k))
  | _, 0, p => p
  | n, k + 1, p => stageEmbed F (n + k) (stageEmbedIter F n k p)

private theorem toBG_stageEmbedIter {G : Type*} [Group G] (F : RepFamily G)
    (n k : ℕ) (p : CP (stageDim F n)) :
    toBG F (n + k) (stageEmbedIter F n k p) = toBG F n p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change toBG F (n + k + 1) (stageEmbed F (n + k) (stageEmbedIter F n k p)) = toBG F n p
    have hstep : ∀ q, toBG F (n + k + 1) (stageEmbed F (n + k) q) = toBG F (n + k) q := by
      intro q
      refine Quotient.inductionOn q (fun v => Quotient.sound ⟨1, Subtype.ext (by
        change smulUniv (1 : ℂ) (stageToUniv F (n + k + 1) (padVec (stageDim_le_succ_p F (n + k)) v.1)) =
          stageToUniv F (n + k) v.1
        rw [smulUniv_one_left, stageToUniv_padVec])⟩)
    rw [hstep, ih]

private theorem compat_stageEmbedIter {G : Type*} [Group G] (F : RepFamily G) {Z : Type*}
    (f : ∀ n : ℕ, CP (stageDim F n) → Z)
    (hf : ∀ n p, f (n + 1) (stageEmbed F n p) = f n p)
    (n k : ℕ) (p : CP (stageDim F n)) :
    f (n + k) (stageEmbedIter F n k p) = f n p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (n + k + 1) (stageEmbed F (n + k) (stageEmbedIter F n k p)) = f n p
    rw [hf, ih]

private theorem part2_colimit {G : Type} [Group G] (F : RepFamily G) :
    (∀ p : BG F, ∃ (n : ℕ) (q : CP (stageDim F n)), toBG F n q = p) ∧
    (∀ (Z : Type) (zAct : G → Z → Z)
      (f : ∀ n : ℕ, CP (stageDim F n) → Z),
      (∀ n p, f (n + 1) (stageEmbed F n p) = f n p) →
      (∀ n g p, f n (cpAct (stageRep F n) g p) = zAct g (f n p)) →
      ∃! Fbar : BG F → Z,
        (∀ n q, Fbar (toBG F n q) = f n q) ∧
        (∀ g p, Fbar (bgAct F g p) = zAct g (Fbar p))) := by
  have hexhaust : ∀ p : BG F, ∃ (n : ℕ) (q : CP (stageDim F n)), toBG F n q = p := by
    intro p
    refine Quotient.inductionOn p (fun v => ?_)
    let n : ℕ := v.1.support.sup (fun idx => max idx.1 idx.2.1)
    have hsupp : ∀ idx, idx ∉ stageIdxList F n → v.1 idx = 0 := by
      intro idx hnot
      by_contra hne
      have hmem : idx ∈ v.1.support := Finsupp.mem_support_iff.mpr hne
      have hle : max idx.1 idx.2.1 ≤ n :=
        Finset.le_sup (f := fun idx : UnivIdx F => max idx.1 idx.2.1) hmem
      exact hnot ((stageIdxList_mem_iff_p F n idx).mpr hle)
    have hret : stageToUniv F n (univToStage F n v.1) = v.1 := by
      ext idx
      by_cases hm : idx ∈ stageIdxList F n
      · rcases List.mem_iff_getElem.mp hm with ⟨k, hk, rfl⟩
        exact stageToUniv_apply_get_p F n (univToStage F n v.1) ⟨k, hk⟩
      · rw [stageToUniv_apply_not_mem_p F n _ idx hm, hsupp idx hm]
    have hnorm : finNormSq (univToStage F n v.1) = 1 := by
      have hst : univNormSq (stageToUniv F n (univToStage F n v.1)) =
          finNormSq (univToStage F n v.1) := by
        unfold univNormSq finNormSq
        rw [Finsupp.sum]
        let S : Finset (UnivIdx F) :=
          Finset.univ.image (fun i : Fin (stageDim F n) => (stageIdxList F n)[i])
        have hsub : (stageToUniv F n (univToStage F n v.1)).support ⊆ S := by
          intro idx hidx
          have hne : stageToUniv F n (univToStage F n v.1) idx ≠ 0 :=
            Finsupp.mem_support_iff.mp hidx
          have hm : idx ∈ stageIdxList F n := by
            by_contra hn; exact hne (stageToUniv_apply_not_mem_p F n _ idx hn)
          rcases List.mem_iff_getElem.mp hm with ⟨k, hk, rfl⟩
          exact Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
        rw [Finset.sum_subset hsub (fun idx _ hn => by
          rw [Finsupp.notMem_support_iff.mp hn, map_zero])]
        dsimp only [S]
        rw [Finset.sum_image]
        · exact Finset.sum_congr rfl (fun i _ => by rw [stageToUniv_apply_get_p])
        · intro i₁ _ i₂ _ heq
          exact Fin.ext ((List.Nodup.getElem_inj_iff (stageIdxList_nodup_p F n)).mp heq)
      rw [← hst, hret, v.2]
    refine ⟨n, Quotient.mk (sphereSetoid (stageDim F n)) ⟨univToStage F n v.1, hnorm⟩, ?_⟩
    apply Quotient.sound
    refine ⟨1, Subtype.ext (by
      change smulUniv (1 : ℂ) (stageToUniv F n (univToStage F n v.1)) = v.1
      rw [smulUniv_one_left, hret])⟩
  refine ⟨hexhaust, ?_⟩
  intro Z zAct f hcompat hequiv
  have hwell : ∀ (n₁ n₂ : ℕ) (q₁ : CP (stageDim F n₁)) (q₂ : CP (stageDim F n₂)),
      toBG F n₁ q₁ = toBG F n₂ q₂ → f n₁ q₁ = f n₂ q₂ := by
    intro n₁ n₂ q₁ q₂ heq
    by_cases hle : n₁ ≤ n₂
    · rcases Nat.exists_eq_add_of_le hle with ⟨k, hk⟩
      subst hk
      have hto : toBG F (n₁ + k) (stageEmbedIter F n₁ k q₁) = toBG F (n₁ + k) q₂ := by
        rw [toBG_stageEmbedIter, heq]
      have hq : stageEmbedIter F n₁ k q₁ = q₂ := (part2_stage_props F (n₁ + k)).2.2.2.2.1 hto
      rw [← compat_stageEmbedIter F f hcompat n₁ k q₁, hq]
    · have hle2 : n₂ ≤ n₁ := Nat.le_of_not_le hle
      rcases Nat.exists_eq_add_of_le hle2 with ⟨k, hk⟩
      subst hk
      have hto : toBG F (n₂ + k) (stageEmbedIter F n₂ k q₂) = toBG F (n₂ + k) q₁ := by
        rw [toBG_stageEmbedIter, heq]
      have hq : stageEmbedIter F n₂ k q₂ = q₁ := (part2_stage_props F (n₂ + k)).2.2.2.2.1 hto
      rw [← compat_stageEmbedIter F f hcompat n₂ k q₂, hq]
  let Fbar : BG F → Z := fun p =>
    f (Classical.choose (hexhaust p)) (Classical.choose (Classical.choose_spec (hexhaust p)))
  have hFbar_toBG : ∀ n q, Fbar (toBG F n q) = f n q := by
    intro n q
    exact hwell _ n _ q (Classical.choose_spec (Classical.choose_spec (hexhaust (toBG F n q))))
  refine ⟨Fbar, ⟨hFbar_toBG, ?_⟩, ?_⟩
  · intro g p
    rcases hexhaust p with ⟨n, q, rfl⟩
    rw [← (part2_stage_props F n).2.2.2.2.2 g q, hFbar_toBG, hFbar_toBG, hequiv]
  · intro Fbar' ⟨hF', _⟩
    funext p
    rcases hexhaust p with ⟨n, q, rfl⟩
    rw [hF' n q, hFbar_toBG n q]

/-! ### Part 3: Principal $S^1$-Bundle Structure and Local Trivializations -/

private theorem part3_principal_bundle {G : Type} [Group G] (F : RepFamily G) :
    (∀ (u : Circle) (v : EG F), circleActEG u v = v → u = 1) ∧
    (∀ (idx : UnivIdx F),
      ∃ (triv : { v : EG F // v.1 idx ≠ 0 } → { p : BG F // bgChartDom F idx p } × Circle)
        (inv : { p : BG F // bgChartDom F idx p } × Circle → { v : EG F // v.1 idx ≠ 0 }),
        (∀ x, inv (triv x) = x) ∧
        (∀ y, triv (inv y) = y) ∧
        (∀ x, (triv x).1.1 = projBG F x.1) ∧
        (∀ (u : Circle) (x : { v : EG F // v.1 idx ≠ 0 })
          (hne : (circleActEG u x.1).1 idx ≠ 0),
          triv ⟨circleActEG u x.1, hne⟩ = ((triv x).1, u * (triv x).2))) := by
  refine ⟨?_, ?_⟩
  · intro u v hu
    have hne : v.1 ≠ 0 := by
      intro h0
      have := v.2
      rw [h0] at this
      unfold univNormSq at this
      simp at this
    have hex : ∃ idx : UnivIdx F, v.1 idx ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hne; ext idx; exact hnone idx
    rcases hex with ⟨idx, hidx⟩
    have hmul : u.val * v.1 idx = v.1 idx := congrArg (fun x : EG F => x.1 idx) hu
    have hval : u.val = 1 := mul_right_cancel₀ hidx (by rw [hmul, one_mul])
    exact circle_ext hval
  · intro idx
    let phase : ∀ z : ℂ, z ≠ 0 → Circle := fun z hz =>
      ⟨z / (Real.sqrt (Complex.normSq z) : ℂ), by
        have hpos : 0 < Complex.normSq z := normSq_pos_of_ne_zero hz
        rw [map_div₀, Complex.normSq_ofReal, Real.mul_self_sqrt (le_of_lt hpos)]
        exact div_self (ne_of_gt hpos)⟩
    have hphase_mul : ∀ (u : Circle) (z : ℂ) (hz : z ≠ 0),
        phase (u.val * z) (mul_ne_zero (circle_val_ne_zero u) hz) = u * phase z hz := by
      intro u z hz
      apply circle_ext
      change (u.val * z) / (Real.sqrt (Complex.normSq (u.val * z)) : ℂ) =
        u.val * (z / (Real.sqrt (Complex.normSq z) : ℂ))
      rw [map_mul, u.normSq_eq, one_mul, mul_div_assoc]
    have hphase_inv : ∀ (z : ℂ) (hz : z ≠ 0),
        (phase z hz)⁻¹.val = (Real.sqrt (Complex.normSq z) : ℂ) / z := by
      intro z hz
      have hpos : 0 < Complex.normSq z := normSq_pos_of_ne_zero hz
      have hsne : (Real.sqrt (Complex.normSq z) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
      have hmul : (phase z hz)⁻¹.val * (phase z hz).val = 1 := by
        rw [← circle_val_mul, inv_mul_cancel, circle_val_one]
      have hmul2 : ((Real.sqrt (Complex.normSq z) : ℂ) / z) * (phase z hz).val = 1 := by
        change ((Real.sqrt (Complex.normSq z) : ℂ) / z) *
          (z / (Real.sqrt (Complex.normSq z) : ℂ)) = 1
        field_simp
      exact mul_right_cancel₀ (circle_val_ne_zero (phase z hz)) (hmul.trans hmul2.symm)
    let triv : { v : EG F // v.1 idx ≠ 0 } → { p : BG F // bgChartDom F idx p } × Circle :=
      fun x => (⟨projBG F x.1, x.2⟩, phase (x.1.1 idx) x.2)
    let secVec : BG F → UniverseVec F :=
      Quotient.lift
        (fun v : EG F =>
          if h : v.1 idx ≠ 0 then
            (circleActEG (phase (v.1 idx) h)⁻¹ v).1
          else
            0)
        (fun v w ⟨u, hu⟩ => by
          have hv : u.val * v.1 idx = w.1 idx := congrArg (fun x : EG F => x.1 idx) hu
          have hiff : v.1 idx ≠ 0 ↔ w.1 idx ≠ 0 := by
            rw [← hv, mul_ne_zero_iff]
            exact ⟨fun h => ⟨circle_val_ne_zero u, h⟩, fun h => h.2⟩
          by_cases hvi : v.1 idx ≠ 0
          · have hwi : w.1 idx ≠ 0 := hiff.mp hvi
            simp only [dif_pos hvi, dif_pos hwi]
            ext i
            have hwi_eq : phase (w.1 idx) hwi = u * phase (v.1 idx) hvi := by
              have h1 := hphase_mul u (v.1 idx) hvi
              have : phase (w.1 idx) hwi = phase (u.val * v.1 idx) (mul_ne_zero (circle_val_ne_zero u) hvi) := by
                apply circle_ext; simp only [phase, hv]
              exact this.trans h1
            have hi : u.val * v.1 i = w.1 i := congrArg (fun x : EG F => x.1 i) hu
            change (phase (v.1 idx) hvi)⁻¹.val * v.1 i = (phase (w.1 idx) hwi)⁻¹.val * w.1 i
            rw [hwi_eq, mul_inv_rev, ← hi]
            change (phase (v.1 idx) hvi)⁻¹.val * v.1 i =
              ((phase (v.1 idx) hvi)⁻¹.val * u⁻¹.val) * (u.val * v.1 i)
            rw [mul_assoc, ← mul_assoc u⁻¹.val, ← circle_val_mul, inv_mul_cancel,
              circle_val_one, one_mul]
          · have hwi : ¬ w.1 idx ≠ 0 := fun h => hvi (hiff.mpr h)
            simp only [dif_neg hvi, dif_neg hwi])
    have hsecVec_eq : ∀ (v : EG F) (hv : v.1 idx ≠ 0),
        secVec (projBG F v) = (circleActEG (phase (v.1 idx) hv)⁻¹ v).1 := by
      intro v hv
      change (if h : v.1 idx ≠ 0 then _ else _) = _
      rw [dif_pos hv]
    let sec : { p : BG F // bgChartDom F idx p } → EG F := fun p =>
      ⟨secVec p.1, by
        rcases p with ⟨p, hp⟩
        refine Quotient.inductionOn p (fun v hv => ?_) hp
        change univNormSq (secVec (projBG F v)) = 1
        rw [hsecVec_eq v hv]
        exact (circleActEG (phase (v.1 idx) hv)⁻¹ v).2⟩
    have hsec_eq : ∀ (v : EG F) (hv : v.1 idx ≠ 0),
        sec ⟨projBG F v, hv⟩ = circleActEG (phase (v.1 idx) hv)⁻¹ v := by
      intro v hv
      exact Subtype.ext (hsecVec_eq v hv)
    have hsec_ne : ∀ (p : { p : BG F // bgChartDom F idx p }), (sec p).1 idx ≠ 0 := by
      intro ⟨p, hp⟩
      refine Quotient.inductionOn p (fun v hv => ?_) hp
      change (sec ⟨projBG F v, hv⟩).1 idx ≠ 0
      rw [hsec_eq v hv]
      exact mul_ne_zero (circle_val_ne_zero _) hv
    let inv : { p : BG F // bgChartDom F idx p } × Circle → { v : EG F // v.1 idx ≠ 0 } :=
      fun y => ⟨circleActEG y.2 (sec y.1), mul_ne_zero (circle_val_ne_zero y.2) (hsec_ne y.1)⟩
    refine ⟨triv, inv, ?_, ?_, fun _ => rfl, ?_⟩
    · intro ⟨v, hv⟩
      apply Subtype.ext; apply Subtype.ext; ext i
      change (phase (v.1 idx) hv).val * (sec ⟨projBG F v, hv⟩).1 i = v.1 i
      rw [hsec_eq v hv]
      change (phase (v.1 idx) hv).val * ((phase (v.1 idx) hv)⁻¹.val * v.1 i) = v.1 i
      rw [← mul_assoc, ← circle_val_mul, mul_inv_cancel, circle_val_one, one_mul]
    · intro ⟨⟨p, hp⟩, u⟩
      refine Quotient.inductionOn p (fun v hv => ?_) hp
      apply Prod.ext
      · apply Subtype.ext
        change projBG F (circleActEG u (sec ⟨projBG F v, hv⟩)) = projBG F v
        rw [hsec_eq v hv]
        apply Quotient.sound
        refine ⟨(u * (phase (v.1 idx) hv)⁻¹)⁻¹, Subtype.ext (by
          ext i
          change ((u * (phase (v.1 idx) hv)⁻¹)⁻¹).val *
            (u.val * ((phase (v.1 idx) hv)⁻¹.val * v.1 i)) = v.1 i
          rw [← mul_assoc u.val, ← circle_val_mul u, ← mul_assoc, ← circle_val_mul,
            inv_mul_cancel, circle_val_one, one_mul])⟩
      · apply circle_ext
        change (circleActEG u (sec ⟨projBG F v, hv⟩)).1 idx /
          (Real.sqrt (Complex.normSq ((circleActEG u (sec ⟨projBG F v, hv⟩)).1 idx)) : ℂ) = u.val
        rw [hsec_eq v hv]
        have hpos : 0 < Complex.normSq (v.1 idx) := normSq_pos_of_ne_zero hv
        have hval : (circleActEG u (circleActEG (phase (v.1 idx) hv)⁻¹ v)).1 idx =
            u.val * (Real.sqrt (Complex.normSq (v.1 idx)) : ℂ) := by
          change u.val * ((phase (v.1 idx) hv)⁻¹.val * v.1 idx) = _
          rw [hphase_inv (v.1 idx) hv, div_mul_cancel₀ _ hv]
        have hspos : 0 < Real.sqrt (Complex.normSq (v.1 idx)) := Real.sqrt_pos.mpr hpos
        rw [hval, map_mul, u.normSq_eq, one_mul, Complex.normSq_ofReal,
          Real.sqrt_mul_self (le_of_lt hspos)]
        exact mul_div_cancel_right₀ u.val (Complex.ofReal_ne_zero.mpr (ne_of_gt hspos))
    · intro u ⟨v, hv⟩ hne
      apply Prod.ext
      · apply Subtype.ext
        change projBG F (circleActEG u v) = projBG F v
        exact Quotient.sound ⟨u⁻¹, Subtype.ext (by
          ext i
          change u⁻¹.val * (u.val * v.1 i) = v.1 i
          rw [← mul_assoc, ← circle_val_mul, inv_mul_cancel, circle_val_one, one_mul])⟩
      · exact hphase_mul u (v.1 idx) hv

/-! ### Part 4: Elmendorf--Lashof--May Universality (Contractibility of Twisted Fixed-Point Spheres) -/

private noncomputable def shiftMap {G : Type*} [Group G] {F : RepFamily G}
    (f : ℕ → ℕ) (v : UniverseVec F) : UniverseVec F :=
  v.mapDomain (fun idx => ⟨f idx.1, idx.2.1, idx.2.2⟩)

private theorem shiftMap_inj {G : Type*} [Group G] {F : RepFamily G}
    {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (fun idx : UnivIdx F => (⟨f idx.1, idx.2.1, idx.2.2⟩ : UnivIdx F)) := by
  intro a b heq
  rcases a with ⟨k₁, r₁, j₁⟩
  rcases b with ⟨k₂, r₂, j₂⟩
  have hk : k₁ = k₂ := hf (congrArg Sigma.fst heq)
  subst hk
  have h2 : (⟨r₁, j₁⟩ : Σ r : ℕ, Fin (F.dim r)) = ⟨r₂, j₂⟩ := by injection heq
  exact congrArg (Sigma.mk k₁) h2

private theorem shiftMap_apply_eq {G : Type*} [Group G] {F : RepFamily G}
    {f : ℕ → ℕ} (hf : Function.Injective f) (v : UniverseVec F) (k r : ℕ) (j : Fin (F.dim r)) :
    shiftMap f v ⟨f k, r, j⟩ = v ⟨k, r, j⟩ :=
  Finsupp.mapDomain_apply (shiftMap_inj hf) v ⟨k, r, j⟩

private theorem shiftMap_apply_not_mem {G : Type*} [Group G] {F : RepFamily G}
    {f : ℕ → ℕ} (v : UniverseVec F) (idx : UnivIdx F)
    (h : ∀ k, f k ≠ idx.1) : shiftMap f v idx = 0 := by
  unfold shiftMap
  exact Finsupp.mapDomain_of_notMem_range v idx (by
    rintro ⟨a, ha⟩
    exact h a.1 (congrArg Sigma.fst ha))

private theorem univNormSq_shiftMap {G : Type*} [Group G] {F : RepFamily G}
    {f : ℕ → ℕ} (hf : Function.Injective f) (v : UniverseVec F) :
    univNormSq (shiftMap f v) = univNormSq v := by
  unfold univNormSq shiftMap
  rw [Finsupp.sum_mapDomain_index_inj (shiftMap_inj hf)]

private theorem shiftMap_sub {G : Type*} [Group G] {F : RepFamily G}
    (f : ℕ → ℕ) (v w : UniverseVec F) :
    shiftMap f (v - w) = shiftMap f v - shiftMap f w :=
  Finsupp.mapDomain_sub

private theorem shiftMap_smulUniv {G : Type*} [Group G] {F : RepFamily G}
    {f : ℕ → ℕ} (hf : Function.Injective f) (c : ℂ) (v : UniverseVec F) :
    shiftMap f (smulUniv c v) = smulUniv c (shiftMap f v) := by
  ext idx
  by_cases hex : ∃ k, f k = idx.1
  · rcases hex with ⟨k, hk⟩
    rcases idx with ⟨k', r, j⟩
    dsimp only at hk; subst hk
    rw [shiftMap_apply_eq hf, smulUniv_apply, smulUniv_apply, shiftMap_apply_eq hf]
  · push Not at hex
    rw [shiftMap_apply_not_mem _ _ hex, smulUniv_apply, shiftMap_apply_not_mem _ _ hex, mul_zero]

private theorem univAct_shiftMap {G : Type*} [Group G] (F : RepFamily G)
    {f : ℕ → ℕ} (hf : Function.Injective f) (g : G) (v : UniverseVec F) :
    univAct F g (shiftMap f v) = shiftMap f (univAct F g v) := by
  ext idx
  by_cases hex : ∃ k, f k = idx.1
  · rcases hex with ⟨k, hk⟩
    rcases idx with ⟨k', r, j⟩
    dsimp only at hk; subst hk
    rw [shiftMap_apply_eq hf]
    change (F.rep r).act g (fun j' => shiftMap f v ⟨f k, r, j'⟩) j =
      (F.rep r).act g (fun j' => v ⟨k, r, j'⟩) j
    have hfun : (fun j' : Fin (F.dim r) => shiftMap f v ⟨f k, r, j'⟩) =
        fun j' => v ⟨k, r, j'⟩ := by
      ext j'; exact shiftMap_apply_eq hf v k r j'
    rw [hfun]
  · push Not at hex
    rw [shiftMap_apply_not_mem _ _ hex]
    change (F.rep idx.2.1).act g (fun j' => shiftMap f v ⟨idx.1, idx.2.1, j'⟩) idx.2.2 = 0
    have hzero : (fun j' : Fin (F.dim idx.2.1) => shiftMap f v ⟨idx.1, idx.2.1, j'⟩) = 0 := by
      ext j'; exact shiftMap_apply_not_mem v ⟨idx.1, idx.2.1, j'⟩ hex
    rw [hzero, unitaryRep_act_zero]; rfl

private theorem univAct_add {G : Type*} [Group G] (F : RepFamily G) (g : G)
    (v w : UniverseVec F) :
    univAct F g (v + w) = univAct F g v + univAct F g w := by
  ext idx
  change (F.rep idx.2.1).act g (fun j => (v + w) ⟨idx.1, idx.2.1, j⟩) idx.2.2 =
    (F.rep idx.2.1).act g (fun j => v ⟨idx.1, idx.2.1, j⟩) idx.2.2 +
    (F.rep idx.2.1).act g (fun j => w ⟨idx.1, idx.2.1, j⟩) idx.2.2
  have hfun : (fun j : Fin (F.dim idx.2.1) => (v + w) ⟨idx.1, idx.2.1, j⟩) =
      (fun j => v ⟨idx.1, idx.2.1, j⟩) + (fun j => w ⟨idx.1, idx.2.1, j⟩) := by
    ext j; rfl
  rw [hfun, (F.rep idx.2.1).act_add]; rfl

private theorem univAct_smulUniv {G : Type*} [Group G] (F : RepFamily G) (g : G)
    (c : ℂ) (v : UniverseVec F) :
    univAct F g (smulUniv c v) = smulUniv c (univAct F g v) := by
  ext idx
  change (F.rep idx.2.1).act g (fun j => c * v ⟨idx.1, idx.2.1, j⟩) idx.2.2 =
    c * (F.rep idx.2.1).act g (fun j => v ⟨idx.1, idx.2.1, j⟩) idx.2.2
  have hfun : (fun j : Fin (F.dim idx.2.1) => c * v ⟨idx.1, idx.2.1, j⟩) =
      c • (fun j => v ⟨idx.1, idx.2.1, j⟩) := by
    ext j; rfl
  rw [hfun, (F.rep idx.2.1).act_smul]; rfl

private theorem disjoint_combo_ne_zero {G : Type*} [Group G] {F : RepFamily G}
    (u v : EG F) (hdisj : ∀ idx, u.1 idx = 0 ∨ v.1 idx = 0) (t : UnitInterval) :
    smulUniv ((1 - t.1 : ℝ) : ℂ) u.1 + smulUniv ((t.1 : ℝ) : ℂ) v.1 ≠ 0 := by
  intro h0
  have hnorm : univNormSq (smulUniv ((1 - t.1 : ℝ) : ℂ) u.1 + smulUniv ((t.1 : ℝ) : ℂ) v.1) =
      (1 - t.1) ^ 2 + t.1 ^ 2 := by
    let S : Finset (UnivIdx F) := u.1.support ∪ v.1.support
    have hsub1 : (smulUniv ((1 - t.1 : ℝ) : ℂ) u.1).support ⊆ S := by
      intro idx hidx
      rw [Finsupp.mem_support_iff, smulUniv_apply] at hidx
      exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hidx))
    have hsub2 : (smulUniv ((t.1 : ℝ) : ℂ) v.1).support ⊆ S := by
      intro idx hidx
      rw [Finsupp.mem_support_iff, smulUniv_apply] at hidx
      exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hidx))
    have hsub : (smulUniv ((1 - t.1 : ℝ) : ℂ) u.1 + smulUniv ((t.1 : ℝ) : ℂ) v.1).support ⊆ S :=
      Finset.Subset.trans Finsupp.support_add (Finset.union_subset hsub1 hsub2)
    rw [univNormSq_eq_sum_of_sub _ S hsub]
    have hpt : ∀ idx ∈ S,
        Complex.normSq ((smulUniv ((1 - t.1 : ℝ) : ℂ) u.1 + smulUniv ((t.1 : ℝ) : ℂ) v.1) idx) =
        (1 - t.1) ^ 2 * Complex.normSq (u.1 idx) + t.1 ^ 2 * Complex.normSq (v.1 idx) := by
      intro idx _
      change Complex.normSq (((1 - t.1 : ℝ) : ℂ) * u.1 idx + ((t.1 : ℝ) : ℂ) * v.1 idx) = _
      rcases hdisj idx with hu0 | hv0
      · rw [hu0, mul_zero, zero_add, map_mul, Complex.normSq_ofReal, map_zero, mul_zero,
          zero_add, pow_two]
      · rw [hv0, mul_zero, add_zero, map_mul, Complex.normSq_ofReal, map_zero, mul_zero,
          add_zero, pow_two]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← univNormSq_eq_sum_of_sub u.1 S Finset.subset_union_left,
      ← univNormSq_eq_sum_of_sub v.1 S Finset.subset_union_right, u.2, v.2, mul_one, mul_one]
  rw [h0, (univNormSq_eq_zero_iff 0).mpr rfl] at hnorm
  have hpos : 0 < (1 - t.1) ^ 2 + t.1 ^ 2 := by nlinarith
  linarith

private theorem part4_contractible {G : Type} [Group G] (F : RepFamily G)
    (H : G → Prop) (α : G → Circle) (hchar : HasCharVector F H α) :
    ∃ (e : TwistedFixed F H α)
      (hom : UnitInterval → TwistedFixed F H α → TwistedFixed F H α),
      (∀ v, hom ⟨0, le_rfl, zero_le_one⟩ v = v) ∧
      (∀ v, hom ⟨1, zero_le_one, le_rfl⟩ v = e) ∧
      IsMetricContinuousHomotopy (fun v w : TwistedFixed F H α => univDist v.1.1 w.1.1)
        (fun t v => (hom t v).1) := by
  rcases hchar with ⟨r, w, hwnorm, hwchar⟩
  let eVec : UniverseVec F := ∑ j : Fin (F.dim r), Finsupp.single (⟨0, r, j⟩ : UnivIdx F) (w j)
  have heVec_get : ∀ j : Fin (F.dim r), eVec ⟨0, r, j⟩ = w j := by
    intro j
    unfold eVec
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · simp [Finsupp.single_eq_same]
    · intro j' _ hj'
      exact Finsupp.single_eq_of_ne (fun heq => by
        have h2 : (⟨r, j⟩ : Σ r' : ℕ, Fin (F.dim r')) = ⟨r, j'⟩ := by injection heq
        exact hj' (eq_of_heq (Sigma.mk.inj_iff.mp h2).2).symm)
    · intro h; exact absurd (Finset.mem_univ j) h
  have heVec_other : ∀ idx : UnivIdx F, (idx.1 ≠ 0 ∨ idx.2.1 ≠ r) → eVec idx = 0 := by
    intro idx hor
    unfold eVec
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero (fun j _ => Finsupp.single_eq_of_ne (fun heq => by
      rcases hor with h1 | h2
      · exact h1 (congrArg Sigma.fst heq)
      · exact h2 (congrArg (fun x : UnivIdx F => x.2.1) heq)))
  have heVec_norm : univNormSq eVec = 1 := by
    let S : Finset (UnivIdx F) :=
      Finset.univ.image (fun j : Fin (F.dim r) => (⟨0, r, j⟩ : UnivIdx F))
    have hsub : eVec.support ⊆ S := by
      intro idx hidx
      have hne : eVec idx ≠ 0 := Finsupp.mem_support_iff.mp hidx
      have h0 : idx.1 = 0 := by
        by_contra h1; exact hne (heVec_other idx (Or.inl h1))
      have hr : idx.2.1 = r := by
        by_contra h2; exact hne (heVec_other idx (Or.inr h2))
      rcases idx with ⟨k', r', j'⟩
      dsimp only at h0 hr; subst h0; subst hr
      exact Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩
    rw [univNormSq_eq_sum_of_sub eVec S hsub]
    dsimp only [S]
    rw [Finset.sum_image]
    · calc ∑ j : Fin (F.dim r), Complex.normSq (eVec ⟨0, r, j⟩)
          = finNormSq w := Finset.sum_congr rfl (fun j _ => by rw [heVec_get])
        _ = 1 := hwnorm
    · intro j₁ _ j₂ _ heq
      have h2 : (⟨r, j₁⟩ : Σ r' : ℕ, Fin (F.dim r')) = ⟨r, j₂⟩ := by injection heq
      exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
  let e : TwistedFixed F H α :=
    ⟨⟨eVec, heVec_norm⟩, fun h hh => by
      ext idx
      by_cases h0 : idx.1 = 0 ∧ idx.2.1 = r
      · rcases idx with ⟨k', r', j'⟩
        dsimp only at h0; rcases h0 with ⟨hk', hr'⟩
        subst hk'; subst r'
        change (F.rep r).act h (fun j => eVec ⟨0, r, j⟩) j' = (α h).val * eVec ⟨0, r, j'⟩
        have hfun : (fun j : Fin (F.dim r) => eVec ⟨0, r, j⟩) = w := by ext j; exact heVec_get j
        rw [hfun, heVec_get, hwchar h hh]; rfl
      · have hor : idx.1 ≠ 0 ∨ idx.2.1 ≠ r := by tauto
        rw [smulUniv_apply, heVec_other idx hor, mul_zero]
        change (F.rep idx.2.1).act h (fun j => eVec ⟨idx.1, idx.2.1, j⟩) idx.2.2 = 0
        have hzero : (fun j : Fin (F.dim idx.2.1) => eVec ⟨idx.1, idx.2.1, j⟩) = 0 := by
          ext j; exact heVec_other ⟨idx.1, idx.2.1, j⟩ hor
        rw [hzero, unitaryRep_act_zero]; rfl⟩
  let shiftEG : TwistedFixed F H α → EG F := fun v =>
    ⟨shiftMap Nat.succ v.1.1, by rw [univNormSq_shiftMap Nat.succ_injective, v.1.2]⟩
  have hne1 : ∀ (t : UnitInterval) (v : TwistedFixed F H α),
      smulUniv ((1 - t.1 : ℝ) : ℂ) v.1.1 + smulUniv ((t.1 : ℝ) : ℂ) (shiftEG v).1 ≠ 0 := by
    intro t v h0
    by_cases ht1 : t.1 = 1
    · have hs0 : (shiftEG v).1 = 0 := by
        rw [ht1] at h0
        simpa [smulUniv_zero_left, smulUniv_one_left] using h0
      have := (shiftEG v).2
      rw [hs0, (univNormSq_eq_zero_iff 0).mpr rfl] at this
      exact zero_ne_one this
    · have h1mt : ((1 - t.1 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm ht1))
      have hvzero : ∀ k r' (j : Fin (F.dim r')), v.1.1 ⟨k, r', j⟩ = 0 := by
        intro k
        induction k with
        | zero =>
          intro r' j
          have hpt := congrArg (fun u : UniverseVec F => u ⟨0, r', j⟩) h0
          change ((1 - t.1 : ℝ) : ℂ) * v.1.1 ⟨0, r', j⟩ +
            ((t.1 : ℝ) : ℂ) * shiftMap Nat.succ v.1.1 ⟨0, r', j⟩ = 0 at hpt
          rw [shiftMap_apply_not_mem v.1.1 ⟨0, r', j⟩ (fun k => Nat.succ_ne_zero k),
            mul_zero, add_zero] at hpt
          exact (mul_eq_zero.mp hpt).resolve_left h1mt
        | succ k ih =>
          intro r' j
          have hpt := congrArg (fun u : UniverseVec F => u ⟨k + 1, r', j⟩) h0
          change ((1 - t.1 : ℝ) : ℂ) * v.1.1 ⟨k + 1, r', j⟩ +
            ((t.1 : ℝ) : ℂ) * shiftMap Nat.succ v.1.1 ⟨k + 1, r', j⟩ = 0 at hpt
          rw [shiftMap_apply_eq Nat.succ_injective, ih r' j, mul_zero, add_zero] at hpt
          exact (mul_eq_zero.mp hpt).resolve_left h1mt
      have hv0 : v.1.1 = 0 := by ext ⟨k, r', j⟩; exact hvzero k r' j
      have := v.1.2
      rw [hv0, (univNormSq_eq_zero_iff 0).mpr rfl] at this
      exact zero_ne_one this
  have hne2 : ∀ (t : UnitInterval) (v : TwistedFixed F H α),
      smulUniv ((1 - t.1 : ℝ) : ℂ) (shiftEG v).1 + smulUniv ((t.1 : ℝ) : ℂ) e.1.1 ≠ 0 := by
    intro t v
    refine disjoint_combo_ne_zero (shiftEG v) e.1 (fun idx => ?_) t
    by_cases h0 : idx.1 = 0
    · left; exact shiftMap_apply_not_mem v.1.1 idx (fun k => by rw [h0]; exact Nat.succ_ne_zero k)
    · right; exact heVec_other idx (Or.inl h0)
  let H₁EG : UnitInterval → TwistedFixed F H α → EG F := linHom (fun v => v.1) shiftEG hne1
  let H₂EG : UnitInterval → TwistedFixed F H α → EG F := linHom shiftEG (fun _ => e.1) hne2
  have hH₁_tf : ∀ t v h, H h → univAct F h (H₁EG t v).1 = smulUniv (α h).val (H₁EG t v).1 := by
    intro t v h hh
    change univAct F h (smulUniv _ (smulUniv _ v.1.1 + smulUniv _ (shiftMap Nat.succ v.1.1))) =
      smulUniv (α h).val (smulUniv _ (smulUniv _ v.1.1 + smulUniv _ (shiftMap Nat.succ v.1.1)))
    rw [univAct_smulUniv, univAct_add, univAct_smulUniv, univAct_smulUniv,
      univAct_shiftMap F Nat.succ_injective, v.2 h hh, shiftMap_smulUniv Nat.succ_injective]
    ext idx; simp only [Finsupp.add_apply, smulUniv_apply]; ring
  have hH₂_tf : ∀ t v h, H h → univAct F h (H₂EG t v).1 = smulUniv (α h).val (H₂EG t v).1 := by
    intro t v h hh
    change univAct F h (smulUniv _ (smulUniv _ (shiftMap Nat.succ v.1.1) + smulUniv _ e.1.1)) =
      smulUniv (α h).val (smulUniv _ (smulUniv _ (shiftMap Nat.succ v.1.1) + smulUniv _ e.1.1))
    rw [univAct_smulUniv, univAct_add, univAct_smulUniv, univAct_smulUniv,
      univAct_shiftMap F Nat.succ_injective, v.2 h hh, shiftMap_smulUniv Nat.succ_injective,
      e.2 h hh]
    ext idx; simp only [Finsupp.add_apply, smulUniv_apply]; ring
  let H₁ : UnitInterval → TwistedFixed F H α → TwistedFixed F H α :=
    fun t v => ⟨H₁EG t v, hH₁_tf t v⟩
  let H₂ : UnitInterval → TwistedFixed F H α → TwistedFixed F H α :=
    fun t v => ⟨H₂EG t v, hH₂_tf t v⟩
  refine ⟨e, concatHom H₁ H₂, ?_, ?_, ?_⟩
  · intro v
    rw [concatHom_zero]
    apply Subtype.ext; apply Subtype.ext
    change (normalizeUniv _ (hne1 ⟨0, le_rfl, zero_le_one⟩ v)).1 = v.1.1
    have hw : smulUniv ((1 - (0 : ℝ) : ℝ) : ℂ) v.1.1 +
        smulUniv (((0 : ℝ) : ℝ) : ℂ) (shiftEG v).1 = v.1.1 := by
      ext idx; simp [smulUniv_apply]
    change smulUniv ((univNorm _ : ℂ)⁻¹) _ = v.1.1
    rw [hw]
    have hnv : univNorm v.1.1 = 1 := by unfold univNorm; rw [v.1.2, Real.sqrt_one]
    rw [hnv, Complex.ofReal_one, inv_one, smulUniv_one_left]
  · intro v
    rw [concatHom_one]
    apply Subtype.ext; apply Subtype.ext
    change (normalizeUniv _ (hne2 ⟨1, zero_le_one, le_rfl⟩ v)).1 = e.1.1
    have hw : smulUniv ((1 - (1 : ℝ) : ℝ) : ℂ) (shiftEG v).1 +
        smulUniv (((1 : ℝ) : ℝ) : ℂ) e.1.1 = e.1.1 := by
      ext idx; simp [smulUniv_apply]
    change smulUniv ((univNorm _ : ℂ)⁻¹) _ = e.1.1
    rw [hw]
    have hne_norm : univNorm e.1.1 = 1 := by unfold univNorm; rw [e.1.2, Real.sqrt_one]
    rw [hne_norm, Complex.ofReal_one, inv_one, smulUniv_one_left]
  · have hval : (fun t (v : TwistedFixed F H α) => (concatHom H₁ H₂ t v).1) =
        concatHom H₁EG H₂EG := by
      funext t v; unfold concatHom; split_ifs <;> rfl
    rw [hval]
    let dTF : TwistedFixed F H α → TwistedFixed F H α → ℝ := fun v w => univDist v.1.1 w.1.1
    have hIdCont : IsMetricContinuousMap dTF (fun v => v.1) :=
      fun _ ε hε => ⟨ε, hε, fun _ hx => hx⟩
    have hShiftCont : IsMetricContinuousMap dTF shiftEG := by
      intro x₀ ε hε
      refine ⟨ε, hε, fun x hx => ?_⟩
      change univDist (shiftMap Nat.succ x.1.1) (shiftMap Nat.succ x₀.1.1) < ε
      unfold univDist
      rw [← shiftMap_sub, univNormSq_shiftMap Nat.succ_injective]
      exact hx
    have hConstCont : IsMetricContinuousMap dTF (fun _ => e.1) := by
      intro _ ε hε
      refine ⟨1, zero_lt_one, fun _ _ => ?_⟩
      unfold univDist; rw [sub_self, (univNormSq_eq_zero_iff 0).mpr rfl, Real.sqrt_zero]; exact hε
    have h1c : IsMetricContinuousHomotopy dTF H₁EG :=
      normalized_lin_homotopy_continuous dTF (fun v => v.1) shiftEG hIdCont hShiftCont hne1
    have h2c : IsMetricContinuousHomotopy dTF H₂EG :=
      normalized_lin_homotopy_continuous dTF shiftEG (fun _ => e.1) hShiftCont hConstCont hne2
    refine concatHom_continuous dTF H₁EG H₂EG h1c h2c (fun v => ?_)
    have hw1 : smulUniv ((1 - (1 : ℝ) : ℝ) : ℂ) v.1.1 +
        smulUniv (((1 : ℝ) : ℝ) : ℂ) (shiftEG v).1 = (shiftEG v).1 := by
      ext idx; simp [smulUniv_apply]
    have hw2 : smulUniv ((1 - (0 : ℝ) : ℝ) : ℂ) (shiftEG v).1 +
        smulUniv (((0 : ℝ) : ℝ) : ℂ) e.1.1 = (shiftEG v).1 := by
      ext idx; simp [smulUniv_apply]
    exact normalizeUniv_eq_of_eq (hne1 ⟨1, zero_le_one, le_rfl⟩ v) (hne2 ⟨0, le_rfl, zero_le_one⟩ v)
      (hw1.trans hw2.symm)

/-! ### Part 5: Homotopy Uniqueness of $(G \times S^1)$-Equivariant Classifying Bundle Maps -/

private theorem even_shift_ne_zero {G : Type*} [Group G] {F : RepFamily G}
    (v : EG F) (t : UnitInterval) :
    smulUniv ((1 - t.1 : ℝ) : ℂ) v.1 +
      smulUniv ((t.1 : ℝ) : ℂ) (shiftMap (fun k => 2 * k) v.1) ≠ 0 := by
  have hev_inj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
  intro h0
  by_cases ht1 : t.1 = 1
  · have hs0 : shiftMap (fun k => 2 * k) v.1 = 0 := by
      rw [ht1] at h0; simpa [smulUniv_zero_left, smulUniv_one_left] using h0
    have hnorm := univNormSq_shiftMap hev_inj v.1
    rw [hs0, (univNormSq_eq_zero_iff 0).mpr rfl, v.2] at hnorm
    exact zero_ne_one hnorm
  · have h1mt : ((1 - t.1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm ht1))
    have hvzero : ∀ k r (j : Fin (F.dim r)), v.1 ⟨k, r, j⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro r j
        have hpt := congrArg (fun u : UniverseVec F => u ⟨k, r, j⟩) h0
        change ((1 - t.1 : ℝ) : ℂ) * v.1 ⟨k, r, j⟩ +
          ((t.1 : ℝ) : ℂ) * shiftMap (fun m => 2 * m) v.1 ⟨k, r, j⟩ = 0 at hpt
        by_cases hk0 : k = 0
        · subst hk0
          have h20 : (0 : ℕ) = 2 * 0 := rfl
          rw [h20, shiftMap_apply_eq hev_inj] at hpt
          have : (((1 - t.1 : ℝ) : ℂ) + ((t.1 : ℝ) : ℂ)) * v.1 ⟨0, r, j⟩ = 0 := by
            rw [add_mul]; exact hpt
          have h1 : (((1 - t.1 : ℝ) : ℂ) + ((t.1 : ℝ) : ℂ)) = 1 := by push_cast; ring
          rw [h1, one_mul] at this
          exact this
        · by_cases heven : k % 2 = 0
          · have hk2 : k = 2 * (k / 2) := by omega
            have hlt : k / 2 < k := by omega
            have hget : shiftMap (fun m => 2 * m) v.1 ⟨k, r, j⟩ = v.1 ⟨k / 2, r, j⟩ := by
              conv_lhs => rw [hk2]
              exact shiftMap_apply_eq hev_inj v.1 (k / 2) r j
            rw [hget, ih (k / 2) hlt r j, mul_zero, add_zero] at hpt
            exact (mul_eq_zero.mp hpt).resolve_left h1mt
          · rw [shiftMap_apply_not_mem v.1 ⟨k, r, j⟩ (fun m hm => by dsimp only at hm; omega),
              mul_zero, add_zero] at hpt
            exact (mul_eq_zero.mp hpt).resolve_left h1mt
    have hv0 : v.1 = 0 := by ext ⟨k, r, j⟩; exact hvzero k r j
    have := v.2
    rw [hv0, (univNormSq_eq_zero_iff 0).mpr rfl] at this
    exact zero_ne_one this

private theorem odd_shift_ne_zero {G : Type*} [Group G] {F : RepFamily G}
    (v : EG F) (t : UnitInterval) :
    smulUniv ((1 - t.1 : ℝ) : ℂ) (shiftMap (fun k => 2 * k + 1) v.1) +
      smulUniv ((t.1 : ℝ) : ℂ) v.1 ≠ 0 := by
  have hodd_inj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp only at h; omega
  intro h0
  by_cases ht0 : t.1 = 0
  · have hs0 : shiftMap (fun k => 2 * k + 1) v.1 = 0 := by
      rw [ht0] at h0; simpa [smulUniv_zero_left, smulUniv_one_left] using h0
    have hnorm := univNormSq_shiftMap hodd_inj v.1
    rw [hs0, (univNormSq_eq_zero_iff 0).mpr rfl, v.2] at hnorm
    exact zero_ne_one hnorm
  · have ht_ne : ((t.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have hvzero : ∀ k r (j : Fin (F.dim r)), v.1 ⟨k, r, j⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro r j
        have hpt := congrArg (fun u : UniverseVec F => u ⟨k, r, j⟩) h0
        change ((1 - t.1 : ℝ) : ℂ) * shiftMap (fun m => 2 * m + 1) v.1 ⟨k, r, j⟩ +
          ((t.1 : ℝ) : ℂ) * v.1 ⟨k, r, j⟩ = 0 at hpt
        by_cases hodd : k % 2 = 1
        · have hk2 : k = 2 * (k / 2) + 1 := by omega
          have hlt : k / 2 < k := by omega
          have hget : shiftMap (fun m => 2 * m + 1) v.1 ⟨k, r, j⟩ = v.1 ⟨k / 2, r, j⟩ := by
            conv_lhs => rw [hk2]
            exact shiftMap_apply_eq hodd_inj v.1 (k / 2) r j
          rw [hget, ih (k / 2) hlt r j, mul_zero, zero_add] at hpt
          exact (mul_eq_zero.mp hpt).resolve_left ht_ne
        · rw [shiftMap_apply_not_mem v.1 ⟨k, r, j⟩ (fun m hm => by dsimp only at hm; omega),
            mul_zero, zero_add] at hpt
          exact (mul_eq_zero.mp hpt).resolve_left ht_ne
    have hv0 : v.1 = 0 := by ext ⟨k, r, j⟩; exact hvzero k r j
    have := v.2
    rw [hv0, (univNormSq_eq_zero_iff 0).mpr rfl] at this
    exact zero_ne_one this

private theorem univNorm_univAct {G : Type*} [Group G] (F : RepFamily G) (g : G)
    (v : UniverseVec F) : univNorm (univAct F g v) = univNorm v := by
  unfold univNorm
  congr 1
  let P : Finset (ℕ × ℕ) := v.support.image (fun idx => (idx.1, idx.2.1))
  have hsum : ∀ (u : UniverseVec F),
      (∀ idx ∈ u.support, (idx.1, idx.2.1) ∈ P) →
      univNormSq u = ∑ p ∈ P, finNormSq (fun j : Fin (F.dim p.2) => u ⟨p.1, p.2, j⟩) := by
    intro u hu
    unfold univNormSq finNormSq
    rw [Finsupp.sum]
    let S : Finset (UnivIdx F) := P.biUnion (fun p =>
      Finset.univ.image (fun j : Fin (F.dim p.2) => (⟨p.1, p.2, j⟩ : UnivIdx F)))
    have hsub : u.support ⊆ S := by
      intro idx hidx
      exact Finset.mem_biUnion.mpr ⟨(idx.1, idx.2.1), hu idx hidx,
        Finset.mem_image.mpr ⟨idx.2.2, Finset.mem_univ _, rfl⟩⟩
    rw [Finset.sum_subset hsub (fun idx _ hn => by
      rw [Finsupp.notMem_support_iff.mp hn, map_zero])]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_image]
      intro j₁ _ j₂ _ heq
      have h2 : (⟨p.2, j₁⟩ : Σ r : ℕ, Fin (F.dim r)) = ⟨p.2, j₂⟩ := by injection heq
      exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro idx h1 h2
      rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j₂, _, heq⟩
      apply hne
      exact Prod.ext (congrArg Sigma.fst heq).symm
        (congrArg (fun x : UnivIdx F => x.2.1) heq).symm
  have hP1 : ∀ idx ∈ (univAct F g v).support, (idx.1, idx.2.1) ∈ P := by
    intro idx hidx
    have hne : univAct F g v idx ≠ 0 := Finsupp.mem_support_iff.mp hidx
    by_contra hnot
    have hzero : (fun j : Fin (F.dim idx.2.1) => v ⟨idx.1, idx.2.1, j⟩) = 0 := by
      ext j
      by_contra hvne
      exact hnot (Finset.mem_image.mpr ⟨⟨idx.1, idx.2.1, j⟩,
        Finsupp.mem_support_iff.mpr hvne, rfl⟩)
    change (F.rep idx.2.1).act g (fun j => v ⟨idx.1, idx.2.1, j⟩) idx.2.2 ≠ 0 at hne
    rw [hzero, unitaryRep_act_zero] at hne
    exact hne rfl
  have hP2 : ∀ idx ∈ v.support, (idx.1, idx.2.1) ∈ P :=
    fun idx hidx => Finset.mem_image.mpr ⟨idx, hidx, rfl⟩
  rw [hsum _ hP1, hsum _ hP2]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  exact (F.rep p.2).act_normSq g (fun j => v ⟨p.1, p.2, j⟩)

private theorem linHom_g_equiv {G : Type*} [Group G] (F : RepFamily G) {P : Type*}
    (gAct : G → P → P) (A B : P → EG F)
    (hAg : ∀ g x, (A (gAct g x)).1 = univAct F g (A x).1)
    (hBg : ∀ g x, (B (gAct g x)).1 = univAct F g (B x).1)
    (hne : ∀ (t : UnitInterval) (x : P),
      smulUniv ((1 - t.1 : ℝ) : ℂ) (A x).1 + smulUniv ((t.1 : ℝ) : ℂ) (B x).1 ≠ 0)
    (t : UnitInterval) (g : G) (x : P) :
    (linHom A B hne t (gAct g x)).1 = univAct F g (linHom A B hne t x).1 := by
  have hw : smulUniv ((1 - t.1 : ℝ) : ℂ) (A (gAct g x)).1 +
      smulUniv ((t.1 : ℝ) : ℂ) (B (gAct g x)).1 =
      univAct F g (smulUniv ((1 - t.1 : ℝ) : ℂ) (A x).1 +
        smulUniv ((t.1 : ℝ) : ℂ) (B x).1) := by
    rw [hAg, hBg, univAct_add, univAct_smulUniv, univAct_smulUniv]
  change smulUniv ((univNorm _ : ℂ)⁻¹) _ = univAct F g (smulUniv ((univNorm _ : ℂ)⁻¹) _)
  rw [hw, univNorm_univAct, univAct_smulUniv]

private theorem linHom_s_equiv {G : Type*} [Group G] {F : RepFamily G} {P : Type*}
    (sAct : Circle → P → P) (A B : P → EG F)
    (hAs : ∀ u x, A (sAct u x) = circleActEG u (A x))
    (hBs : ∀ u x, B (sAct u x) = circleActEG u (B x))
    (hne : ∀ (t : UnitInterval) (x : P),
      smulUniv ((1 - t.1 : ℝ) : ℂ) (A x).1 + smulUniv ((t.1 : ℝ) : ℂ) (B x).1 ≠ 0)
    (t : UnitInterval) (u : Circle) (x : P) :
    linHom A B hne t (sAct u x) = circleActEG u (linHom A B hne t x) := by
  have hw : smulUniv ((1 - t.1 : ℝ) : ℂ) (A (sAct u x)).1 +
      smulUniv ((t.1 : ℝ) : ℂ) (B (sAct u x)).1 =
      smulUniv u.val (smulUniv ((1 - t.1 : ℝ) : ℂ) (A x).1 +
        smulUniv ((t.1 : ℝ) : ℂ) (B x).1) := by
    rw [hAs, hBs]
    ext idx; simp only [Finsupp.add_apply, circleActEG, smulUniv_apply]; ring
  have hnu : univNorm (smulUniv u.val (smulUniv ((1 - t.1 : ℝ) : ℂ) (A x).1 +
      smulUniv ((t.1 : ℝ) : ℂ) (B x).1)) =
      univNorm (smulUniv ((1 - t.1 : ℝ) : ℂ) (A x).1 + smulUniv ((t.1 : ℝ) : ℂ) (B x).1) := by
    unfold univNorm
    rw [univNormSq_smulUniv, u.normSq_eq, one_mul]
  apply Subtype.ext
  change smulUniv ((univNorm _ : ℂ)⁻¹) _ = smulUniv u.val (smulUniv ((univNorm _ : ℂ)⁻¹) _)
  rw [hw, hnu]
  ext idx; simp only [smulUniv_apply]; ring

private theorem part5_homotopy_uniqueness {G : Type} [Group G] (F : RepFamily G)
    (P : Type) (dP : P → P → ℝ) (gAct : G → P → P) (sAct : Circle → P → P)
    (f₀ f₁ : P → EG F)
    (hf₀_cont : IsMetricContinuousMap dP f₀)
    (hf₁_cont : IsMetricContinuousMap dP f₁)
    (hf₀_g : ∀ g x, (f₀ (gAct g x)).1 = univAct F g (f₀ x).1)
    (hf₁_g : ∀ g x, (f₁ (gAct g x)).1 = univAct F g (f₁ x).1)
    (hf₀_s : ∀ u x, f₀ (sAct u x) = circleActEG u (f₀ x))
    (hf₁_s : ∀ u x, f₁ (sAct u x) = circleActEG u (f₁ x)) :
    ∃ hom : UnitInterval → P → EG F,
      (∀ x, hom ⟨0, le_rfl, zero_le_one⟩ x = f₀ x) ∧
      (∀ x, hom ⟨1, zero_le_one, le_rfl⟩ x = f₁ x) ∧
      (∀ t g x, (hom t (gAct g x)).1 = univAct F g (hom t x).1) ∧
      (∀ t u x, hom t (sAct u x) = circleActEG u (hom t x)) ∧
      IsMetricContinuousHomotopy dP hom := by
  have hev_inj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
  have hodd_inj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp only at h; omega
  let f₀E : P → EG F := fun x =>
    ⟨shiftMap (fun k => 2 * k) (f₀ x).1, by rw [univNormSq_shiftMap hev_inj, (f₀ x).2]⟩
  let f₁O : P → EG F := fun x =>
    ⟨shiftMap (fun k => 2 * k + 1) (f₁ x).1, by rw [univNormSq_shiftMap hodd_inj, (f₁ x).2]⟩
  have hneA : ∀ (t : UnitInterval) (x : P),
      smulUniv ((1 - t.1 : ℝ) : ℂ) (f₀ x).1 + smulUniv ((t.1 : ℝ) : ℂ) (f₀E x).1 ≠ 0 :=
    fun t x => even_shift_ne_zero (f₀ x) t
  have hneB : ∀ (t : UnitInterval) (x : P),
      smulUniv ((1 - t.1 : ℝ) : ℂ) (f₀E x).1 + smulUniv ((t.1 : ℝ) : ℂ) (f₁O x).1 ≠ 0 :=
    fun t x => disjoint_combo_ne_zero (f₀E x) (f₁O x) (fun idx => by
      by_cases hev : idx.1 % 2 = 0
      · right; exact shiftMap_apply_not_mem (f₁ x).1 idx (fun k hk => by omega)
      · left; exact shiftMap_apply_not_mem (f₀ x).1 idx (fun k hk => by omega)) t
  have hneC : ∀ (t : UnitInterval) (x : P),
      smulUniv ((1 - t.1 : ℝ) : ℂ) (f₁O x).1 + smulUniv ((t.1 : ℝ) : ℂ) (f₁ x).1 ≠ 0 :=
    fun t x => odd_shift_ne_zero (f₁ x) t
  let H_A : UnitInterval → P → EG F := linHom f₀ f₀E hneA
  let H_B : UnitInterval → P → EG F := linHom f₀E f₁O hneB
  let H_C : UnitInterval → P → EG F := linHom f₁O f₁ hneC
  have hf₀E_g : ∀ g x, (f₀E (gAct g x)).1 = univAct F g (f₀E x).1 := fun g x => by
    change shiftMap (fun k => 2 * k) (f₀ (gAct g x)).1 = univAct F g (shiftMap (fun k => 2 * k) (f₀ x).1)
    rw [hf₀_g, univAct_shiftMap F hev_inj]
  have hf₁O_g : ∀ g x, (f₁O (gAct g x)).1 = univAct F g (f₁O x).1 := fun g x => by
    change shiftMap (fun k => 2 * k + 1) (f₁ (gAct g x)).1 = univAct F g (shiftMap (fun k => 2 * k + 1) (f₁ x).1)
    rw [hf₁_g, univAct_shiftMap F hodd_inj]
  have hf₀E_s : ∀ u x, f₀E (sAct u x) = circleActEG u (f₀E x) := fun u x => Subtype.ext (by
    change shiftMap (fun k => 2 * k) (f₀ (sAct u x)).1 = smulUniv u.val (shiftMap (fun k => 2 * k) (f₀ x).1)
    rw [hf₀_s]; exact shiftMap_smulUniv hev_inj u.val (f₀ x).1)
  have hf₁O_s : ∀ u x, f₁O (sAct u x) = circleActEG u (f₁O x) := fun u x => Subtype.ext (by
    change shiftMap (fun k => 2 * k + 1) (f₁ (sAct u x)).1 = smulUniv u.val (shiftMap (fun k => 2 * k + 1) (f₁ x).1)
    rw [hf₁_s]; exact shiftMap_smulUniv hodd_inj u.val (f₁ x).1)
  have hf₀E_cont : IsMetricContinuousMap dP f₀E := by
    intro x₀ ε hε
    rcases hf₀_cont x₀ ε hε with ⟨δ, hδ, hc⟩
    refine ⟨δ, hδ, fun x hx => ?_⟩
    change univDist (shiftMap (fun k => 2 * k) (f₀ x).1) (shiftMap (fun k => 2 * k) (f₀ x₀).1) < ε
    unfold univDist; rw [← shiftMap_sub, univNormSq_shiftMap hev_inj]; exact hc x hx
  have hf₁O_cont : IsMetricContinuousMap dP f₁O := by
    intro x₀ ε hε
    rcases hf₁_cont x₀ ε hε with ⟨δ, hδ, hc⟩
    refine ⟨δ, hδ, fun x hx => ?_⟩
    change univDist (shiftMap (fun k => 2 * k + 1) (f₁ x).1) (shiftMap (fun k => 2 * k + 1) (f₁ x₀).1) < ε
    unfold univDist; rw [← shiftMap_sub, univNormSq_shiftMap hodd_inj]; exact hc x hx
  let H_AB : UnitInterval → P → EG F := concatHom H_A H_B
  let H_all : UnitInterval → P → EG F := concatHom H_AB H_C
  refine ⟨H_all, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change concatHom H_AB H_C ⟨0, le_rfl, zero_le_one⟩ x = f₀ x
    rw [concatHom_zero]
    change concatHom H_A H_B ⟨0, le_rfl, zero_le_one⟩ x = f₀ x
    rw [concatHom_zero]
    apply Subtype.ext
    have hw : smulUniv ((1 - (0 : ℝ) : ℝ) : ℂ) (f₀ x).1 +
        smulUniv (((0 : ℝ) : ℝ) : ℂ) (f₀E x).1 = (f₀ x).1 := by
      ext idx; simp [smulUniv_apply]
    change smulUniv ((univNorm _ : ℂ)⁻¹) _ = (f₀ x).1
    rw [hw]
    have hnf : univNorm (f₀ x).1 = 1 := by unfold univNorm; rw [(f₀ x).2, Real.sqrt_one]
    rw [hnf, Complex.ofReal_one, inv_one, smulUniv_one_left]
  · intro x
    change concatHom H_AB H_C ⟨1, zero_le_one, le_rfl⟩ x = f₁ x
    rw [concatHom_one]
    apply Subtype.ext
    have hw : smulUniv ((1 - (1 : ℝ) : ℝ) : ℂ) (f₁O x).1 +
        smulUniv (((1 : ℝ) : ℝ) : ℂ) (f₁ x).1 = (f₁ x).1 := by
      ext idx; simp [smulUniv_apply]
    change smulUniv ((univNorm _ : ℂ)⁻¹) _ = (f₁ x).1
    rw [hw]
    have hnf : univNorm (f₁ x).1 = 1 := by unfold univNorm; rw [(f₁ x).2, Real.sqrt_one]
    rw [hnf, Complex.ofReal_one, inv_one, smulUniv_one_left]
  · intro t g x
    change (concatHom (concatHom H_A H_B) H_C t (gAct g x)).1 =
      univAct F g (concatHom (concatHom H_A H_B) H_C t x).1
    unfold concatHom
    split_ifs
    · exact linHom_g_equiv F gAct f₀ f₀E hf₀_g hf₀E_g hneA _ g x
    · exact linHom_g_equiv F gAct f₀E f₁O hf₀E_g hf₁O_g hneB _ g x
    · exact linHom_g_equiv F gAct f₁O f₁ hf₁O_g hf₁_g hneC _ g x
  · intro t u x
    change concatHom (concatHom H_A H_B) H_C t (sAct u x) =
      circleActEG u (concatHom (concatHom H_A H_B) H_C t x)
    unfold concatHom
    split_ifs
    · exact linHom_s_equiv sAct f₀ f₀E hf₀_s hf₀E_s hneA _ u x
    · exact linHom_s_equiv sAct f₀E f₁O hf₀E_s hf₁O_s hneB _ u x
    · exact linHom_s_equiv sAct f₁O f₁ hf₁O_s hf₁_s hneC _ u x
  · have hAB_cont : IsMetricContinuousHomotopy dP H_AB := by
      refine concatHom_continuous dP H_A H_B
        (normalized_lin_homotopy_continuous dP f₀ f₀E hf₀_cont hf₀E_cont hneA)
        (normalized_lin_homotopy_continuous dP f₀E f₁O hf₀E_cont hf₁O_cont hneB)
        (fun x => ?_)
      have hw1 : smulUniv ((1 - (1 : ℝ) : ℝ) : ℂ) (f₀ x).1 +
          smulUniv (((1 : ℝ) : ℝ) : ℂ) (f₀E x).1 = (f₀E x).1 := by
        ext idx; simp [smulUniv_apply]
      have hw2 : smulUniv ((1 - (0 : ℝ) : ℝ) : ℂ) (f₀E x).1 +
          smulUniv (((0 : ℝ) : ℝ) : ℂ) (f₁O x).1 = (f₀E x).1 := by
        ext idx; simp [smulUniv_apply]
      exact normalizeUniv_eq_of_eq (hneA ⟨1, zero_le_one, le_rfl⟩ x) (hneB ⟨0, le_rfl, zero_le_one⟩ x)
        (hw1.trans hw2.symm)
    refine concatHom_continuous dP H_AB H_C hAB_cont
      (normalized_lin_homotopy_continuous dP f₁O f₁ hf₁O_cont hf₁_cont hneC)
      (fun x => ?_)
    change concatHom H_A H_B ⟨1, zero_le_one, le_rfl⟩ x = H_C ⟨0, le_rfl, zero_le_one⟩ x
    rw [concatHom_one]
    have hw1 : smulUniv ((1 - (1 : ℝ) : ℝ) : ℂ) (f₀E x).1 +
        smulUniv (((1 : ℝ) : ℝ) : ℂ) (f₁O x).1 = (f₁O x).1 := by
      ext idx; simp [smulUniv_apply]
    have hw2 : smulUniv ((1 - (0 : ℝ) : ℝ) : ℂ) (f₁O x).1 +
        smulUniv (((0 : ℝ) : ℝ) : ℂ) (f₁ x).1 = (f₁O x).1 := by
      ext idx; simp [smulUniv_apply]
    exact normalizeUniv_eq_of_eq (hneB ⟨1, zero_le_one, le_rfl⟩ x) (hneC ⟨0, le_rfl, zero_le_one⟩ x)
      (hw1.trans hw2.symm)

/-! ### Part 6: Concrete Compact Lie Group Realizations ($G = S^1$ and $G = \mathbb{Z}/2\mathbb{Z}$) -/

private theorem stageDim_dim_one {G : Type*} [Group G] (F : RepFamily G)
    (hdim : ∀ r, F.dim r = 1) (n : ℕ) : stageDim F n = (n + 1) ^ 2 := by
  have hlen : ∀ l : List (ℕ × ℕ),
      (l.flatMap (fun p => (List.finRange (F.dim p.2)).map
        (fun j => (⟨p.1, p.2, j⟩ : UnivIdx F)))).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
        hdim hd.2, List.length_cons, ih]
      omega
  have hshell : ∀ m, (shellPairs m).length = 2 * m + 1 := by
    intro m; unfold shellPairs
    simp only [List.length_append, List.length_map, List.length_range]
    omega
  have hall : ∀ m, (allPairsUpTo m).length = (m + 1) ^ 2 := by
    intro m
    induction m with
    | zero =>
      change (shellPairs 0).length = 1
      rw [hshell 0]
    | succ m ih =>
      change (allPairsUpTo m ++ shellPairs (m + 1)).length = (m + 2) ^ 2
      rw [List.length_append, ih, hshell (m + 1)]
      ring
  unfold stageDim stageIdxList
  rw [hlen, hall]

private theorem part6_concrete :
    (∀ n : ℕ, stageDim circleCompleteFamily n = (n + 1) ^ 2) ∧
    (∀ (H : Circle → Prop) (k : ℤ),
      HasCharVector circleCompleteFamily H (fun g => g ^ k)) ∧
    (∀ n : ℕ, stageDim z2CompleteFamily n = (n + 1) ^ 2) ∧
    (∀ (H : Z2 → Prop) (α : Z2 → Circle),
      α Z2.pos = 1 → (H Z2.neg → α Z2.neg * α Z2.neg = 1) →
      HasCharVector z2CompleteFamily H α) := by
  refine ⟨stageDim_dim_one circleCompleteFamily (fun _ => rfl), ?_,
    stageDim_dim_one z2CompleteFamily (fun _ => rfl), ?_⟩
  · intro H k
    let r : ℕ := if 0 ≤ k then 2 * k.toNat else 2 * (-k - 1).toNat + 1
    have hr : intOfNat r = k := by
      unfold r intOfNat
      split_ifs with hk hmod
      · omega
      · omega
      · omega
      · omega
    refine ⟨r, fun _ => 1, ?_, fun h _ => ?_⟩
    · unfold finNormSq
      have : ∑ _i : Fin 1, Complex.normSq (1 : ℂ) = 1 := by
        simp [Complex.normSq_one]
      exact this
    · ext i
      change (h ^ intOfNat r).val * 1 = (h ^ k).val * 1
      rw [hr]
  · intro H α hpos hneg
    by_cases hH : H Z2.neg
    · have hsq : (α Z2.neg).val * (α Z2.neg).val = 1 := by
        have := congrArg Circle.val (hneg hH)
        exact this
      have hpm : (α Z2.neg).val = 1 ∨ (α Z2.neg).val = -1 := by
        have hfac : ((α Z2.neg).val - 1) * ((α Z2.neg).val + 1) = 0 := by
          calc ((α Z2.neg).val - 1) * ((α Z2.neg).val + 1)
              = (α Z2.neg).val * (α Z2.neg).val - 1 := by ring
            _ = 1 - 1 := by rw [hsq]
            _ = 0 := sub_self 1
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2
      rcases hpm with h1 | hm1
      · refine ⟨0, fun _ => 1, by unfold finNormSq; simp [Complex.normSq_one]; rfl, fun h _ => ?_⟩
        ext i
        change (1 : ℂ) = (α h).val * 1
        rw [mul_one]
        cases h
        · rw [hpos, circle_val_one]
        · exact h1.symm
      · refine ⟨1, fun _ => 1, by unfold finNormSq; simp [Complex.normSq_one]; rfl, fun h _ => ?_⟩
        ext i
        cases h
        · change (1 : ℂ) = (α Z2.pos).val * 1
          rw [hpos, circle_val_one, mul_one]
        · change (-1 : ℂ) = (α Z2.neg).val * 1
          rw [hm1, mul_one]
    · refine ⟨0, fun _ => 1, by unfold finNormSq; simp [Complex.normSq_one]; rfl, fun h hh => ?_⟩
      ext i
      cases h
      · change (1 : ℂ) = (α Z2.pos).val * 1
        rw [hpos, circle_val_one, mul_one]
      · exact absurd hh hH

end OMA.S_mo_443715

theorem OMA.solution : type_of% @OMA.S_mo_443715.main :=
  ⟨OMA.S_mo_443715.part1_atlas,
   OMA.S_mo_443715.part1_action_charts,
   OMA.S_mo_443715.part2_stage_props,
   OMA.S_mo_443715.part2_colimit,
   OMA.S_mo_443715.part3_principal_bundle,
   OMA.S_mo_443715.part4_contractible,
   OMA.S_mo_443715.part5_homotopy_uniqueness,
   OMA.S_mo_443715.part6_concrete⟩
