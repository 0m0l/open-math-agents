import OMAReductions.R_mo_296585_R1

/-!
# Proof of mo-296585.R1.H2

A Jordan curve `a : Circle → Plane` on which every nonzero linear functional has a unique
maximizer is the frontier of its convex hull `K = convexHull ℝ (range a)`, and `K` is a
convex body.

Proof outline (elementary convex geometry and topology of `Circle`, avoiding the Jordan
Curve Theorem):
1. `K` is compact (`IsCompact.convexHull`) and convex (`convex_convexHull`).
2. `interior K` is nonempty: pick two distinct points `a 1 ≠ a (-1)`, take a nonzero functional
   perpendicular to `a (-1) - a 1`, and maximize it at `a s₃`. By uniqueness of maximizers,
   `a 1, a (-1), a s₃` are non-collinear, so their barycenter has an open neighborhood in `K`
   via Cramer's rule.
3. `frontier K ⊆ range a`: every `x ∈ frontier K` is supported by a nonzero functional `ℓ`
   (Hahn-Banach). Its maximum on `range a` is attained at a unique `a i`, which forces every
   convex combination of `range a` summing to `x` to place all positive weight on `a i`.
4. Radial projection from `p ∈ interior K` gives a homeomorphism `frontier K ≃ₜ Circle`.
5. `range a ⊆ frontier K`: if some `q : Circle` satisfied `a q ∉ frontier K`, composing
   `Circle ≃ₜ frontier K ↪ Circle \ {q}` with stereographic projection `Circle \ {q} → ℝ`
   would produce a continuous injective map `Circle → ℝ`, contradicting the intermediate value
   theorem on the two arcs between its minimum and maximum.
-/

open OMA.S_mo_296585 Set Topology
open scoped Real

namespace MO296585H2

private noncomputable def toC (x : Plane) : ℂ := ⟨x 0, x 1⟩

private noncomputable def fromC (z : ℂ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]

private lemma toC_fromC (z : ℂ) : toC (fromC z) = z := by
  apply Complex.ext <;> simp [toC, fromC]

private lemma fromC_toC (x : Plane) : fromC (toC x) = x := by
  ext i
  fin_cases i <;> simp [toC, fromC]

private lemma toC_add (x y : Plane) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

private lemma toC_sub (x y : Plane) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

private lemma toC_smul (t : ℝ) (x : Plane) : toC (t • x) = (t : ℂ) * toC x := by
  apply Complex.ext <;> simp [toC]

private lemma norm_toC (x : Plane) : ‖toC x‖ = ‖x‖ := by
  have h1 : ‖toC x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [toC, sq]
  have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (toC x), norm_nonneg x]

private lemma norm_circle (u : Circle) : ‖(u : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.2

private lemma continuous_toC : Continuous toC := by
  have h0 : Continuous (fun x : Plane => x 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun x : Plane => x 1) := PiLp.continuous_apply 2 _ 1
  exact ((Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul (continuous_const (y := Complex.I)))).congr fun x => by
    apply Complex.ext <;> simp [toC]

private lemma circle_one_ne_neg_one : (1 : Circle) ≠ (-1 : Circle) := by
  intro h
  have hc : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg Subtype.val h
  simp at hc
  norm_num at hc

private lemma nonempty_interior_convexHull (a : Circle → Plane) (ha : IsEmbedding a)
    (huniq : ∀ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 →
      ∀ i j : Circle, (∀ s, ℓ (a s) ≤ ℓ (a i)) →
        (∀ s, ℓ (a s) ≤ ℓ (a j)) → i = j) :
    (interior (convexHull ℝ (range a))).Nonempty := by
  let s₁ : Circle := 1
  let s₂ : Circle := -1
  have hs12 : s₁ ≠ s₂ := circle_one_ne_neg_one
  let p₁ : Plane := a s₁
  let p₂ : Plane := a s₂
  let u₁ : Plane := p₂ - p₁
  have hu₁ : u₁ ≠ 0 := by
    intro h
    exact hs12 (ha.injective (sub_eq_zero.mp h).symm)
  let ℓ : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun x => u₁ 1 * x 0 - u₁ 0 * x 1
      map_add' := fun x y => by simp; ring
      map_smul' := fun r x => by simp; ring }
  have hℓ : ℓ ≠ 0 := by
    intro h0
    have e0 : ℓ (fromC 1) = 0 := by rw [h0]; rfl
    have e1 : ℓ (fromC Complex.I) = 0 := by rw [h0]; rfl
    have h0' : u₁ 1 = 0 := by
      simpa [ℓ, fromC] using e0
    have h1' : u₁ 0 = 0 := by
      have : -u₁ 0 = 0 := by simpa [ℓ, fromC] using e1
      linarith
    apply hu₁
    ext i
    fin_cases i
    · simpa using h1'
    · simpa using h0'
  have hℓ12 : ℓ p₁ = ℓ p₂ := by
    have hdiff : ℓ (p₂ - p₁) = 0 := by
      simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk]
      change u₁ 1 * u₁ 0 - u₁ 0 * u₁ 1 = 0
      ring
    rw [map_sub, sub_eq_zero] at hdiff
    exact hdiff.symm
  obtain ⟨s₃, -, hs₃⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set Circle).Nonempty)
    ((ℓ.continuous_of_finiteDimensional.comp ha.continuous).continuousOn)
  let p₃ : Plane := a s₃
  have hmax₃ : ∀ s, ℓ (a s) ≤ ℓ p₃ := fun s => hs₃ (mem_univ s)
  have hstrict : ℓ p₁ < ℓ p₃ := by
    refine lt_of_le_of_ne (hmax₃ s₁) ?_
    intro heq
    have hm1 : ∀ s, ℓ (a s) ≤ ℓ (a s₁) := fun s => (hmax₃ s).trans_eq heq.symm
    have hm2 : ∀ s, ℓ (a s) ≤ ℓ (a s₂) := fun s => (hm1 s).trans_eq hℓ12
    exact hs12 (huniq ℓ hℓ s₁ s₂ hm1 hm2)
  let u₂ : Plane := p₃ - p₁
  let det : ℝ := u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0
  have hdet : det ≠ 0 := by
    have hval : det = -(ℓ p₃ - ℓ p₁) := by
      have : ℓ p₃ - ℓ p₁ = ℓ (p₃ - p₁) := (map_sub ℓ p₃ p₁).symm
      rw [this]
      simp only [det, ℓ, LinearMap.coe_mk, AddHom.coe_mk]
      change u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = -(u₁ 1 * u₂ 0 - u₁ 0 * u₂ 1)
      ring
    linarith
  let p : Plane := (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂ + (1 / 3 : ℝ) • p₃
  let t₁ : Plane → ℝ := fun q => ((q - p) 0 * u₂ 1 - (q - p) 1 * u₂ 0) / det
  let t₂ : Plane → ℝ := fun q => (u₁ 0 * (q - p) 1 - u₁ 1 * (q - p) 0) / det
  have ht₁_cont : Continuous t₁ := by
    have h0 : Continuous (fun q : Plane => (q - p) 0) :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_id.sub continuous_const)
    have h1 : Continuous (fun q : Plane => (q - p) 1) :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_id.sub continuous_const)
    exact ((h0.mul continuous_const).sub (h1.mul continuous_const)).div_const det
  have ht₂_cont : Continuous t₂ := by
    have h0 : Continuous (fun q : Plane => (q - p) 0) :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_id.sub continuous_const)
    have h1 : Continuous (fun q : Plane => (q - p) 1) :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_id.sub continuous_const)
    exact ((continuous_const.mul h1).sub (continuous_const.mul h0)).div_const det
  let U : Set Plane := {q | |t₁ q| < 1 / 6 ∧ |t₂ q| < 1 / 6}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp ht₁_cont) continuous_const).inter
      (isOpen_lt (continuous_abs.comp ht₂_cont) continuous_const)
  have hpU : p ∈ U := by
    simp [U, t₁, t₂]
  have hU_sub : U ⊆ convexHull ℝ (range a) := by
    intro q hq
    have hq1 : |t₁ q| < 1 / 6 := hq.1
    have hq2 : |t₂ q| < 1 / 6 := hq.2
    rw [abs_lt] at hq1 hq2
    let w₁ : ℝ := 1 / 3 - t₁ q - t₂ q
    let w₂ : ℝ := 1 / 3 + t₁ q
    let w₃ : ℝ := 1 / 3 + t₂ q
    have hw1 : 0 ≤ w₁ := by dsimp [w₁]; linarith
    have hw2 : 0 ≤ w₂ := by dsimp [w₂]; linarith
    have hw3 : 0 ≤ w₃ := by dsimp [w₃]; linarith
    have hcomb : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = q := by
      ext i
      fin_cases i
      · change w₁ * p₁ 0 + w₂ * p₂ 0 + w₃ * p₃ 0 = q 0
        dsimp only [w₁, w₂, w₃, t₁, t₂, p, u₁, u₂]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hdet]
        dsimp only [det, u₁, u₂]
        simp only [PiLp.sub_apply]
        ring
      · change w₁ * p₁ 1 + w₂ * p₂ 1 + w₃ * p₃ 1 = q 1
        dsimp only [w₁, w₂, w₃, t₁, t₂, p, u₁, u₂]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hdet]
        dsimp only [det, u₁, u₂]
        simp only [PiLp.sub_apply]
        ring
    have hp1K : p₁ ∈ convexHull ℝ (range a) := subset_convexHull ℝ _ ⟨s₁, rfl⟩
    have hp2K : p₂ ∈ convexHull ℝ (range a) := subset_convexHull ℝ _ ⟨s₂, rfl⟩
    have hp3K : p₃ ∈ convexHull ℝ (range a) := subset_convexHull ℝ _ ⟨s₃, rfl⟩
    have hconv : Convex ℝ (convexHull ℝ (range a)) := convex_convexHull ℝ (range a)
    have hsum12 : 0 < w₁ + w₂ := by dsimp [w₁, w₂]; linarith
    have h12 : (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂ ∈ convexHull ℝ (range a) := by
      refine hconv hp1K hp2K (div_nonneg hw1 hsum12.le) (div_nonneg hw2 hsum12.le) ?_
      rw [← add_div, div_self hsum12.ne']
    have h123 : (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂) + w₃ • p₃ ∈
        convexHull ℝ (range a) := by
      refine hconv h12 hp3K hsum12.le hw3 ?_
      dsimp [w₁, w₂, w₃]
      ring
    have heq : (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂) + w₃ • p₃ = q := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum12.ne',
        mul_div_cancel₀ _ hsum12.ne', hcomb]
    rwa [heq] at h123
  exact ⟨p, mem_interior.mpr ⟨U, hU_sub, hU_open, hpU⟩⟩

private lemma frontier_has_max {K : Set Plane} (hK : IsConvexBody K)
    {x : Plane} (hx : x ∈ frontier K) :
    ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ y ∈ K, ℓ y ≤ ℓ x := by
  have hnot : x ∉ interior K := hx.2
  obtain ⟨ℓ, hl⟩ := geometric_hahn_banach_open_point hK.2.1.interior isOpen_interior hnot
  refine ⟨ℓ.toLinearMap, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hK.2.2
    intro hzero
    have hlt := hl z hz
    change ℓ.toLinearMap z < ℓ.toLinearMap x at hlt
    simp [hzero] at hlt
  · have hsub : interior K ⊆ ℓ ⁻¹' Iic (ℓ x) := fun y hy => (hl y hy).le
    have hclosed : IsClosed (ℓ ⁻¹' Iic (ℓ x)) := isClosed_Iic.preimage ℓ.continuous
    have hlimit := closure_minimal hsub hclosed
    rw [hK.2.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2,
      hK.1.isClosed.closure_eq] at hlimit
    exact hlimit

private lemma frontier_subset_range (a : Circle → Plane) (ha : IsEmbedding a)
    (huniq : ∀ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 →
      ∀ i j : Circle, (∀ s, ℓ (a s) ≤ ℓ (a i)) →
        (∀ s, ℓ (a s) ≤ ℓ (a j)) → i = j)
    (hK : IsConvexBody (convexHull ℝ (range a))) :
    frontier (convexHull ℝ (range a)) ⊆ range a := by
  intro x hx
  obtain ⟨ℓ, hℓ, hmaxK⟩ := frontier_has_max hK hx
  obtain ⟨i, -, hi⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set Circle).Nonempty)
    ((ℓ.continuous_of_finiteDimensional.comp ha.continuous).continuousOn)
  have hmaxi : ∀ s, ℓ (a s) ≤ ℓ (a i) := fun s => hi (mem_univ s)
  have hleK : ∀ y ∈ convexHull ℝ (range a), ℓ y ≤ ℓ (a i) := by
    have hc : Convex ℝ (ℓ ⁻¹' Iic (ℓ (a i))) := (convex_Iic _).is_linear_preimage ℓ.isLinear
    exact convexHull_min (by rintro _ ⟨s, rfl⟩; exact hmaxi s) hc
  have hxK : x ∈ convexHull ℝ (range a) := by
    have := hx.1
    rwa [hK.1.isClosed.closure_eq] at this
  have hℓx : ℓ x = ℓ (a i) :=
    le_antisymm (hleK x hxK) (hmaxK (a i) (subset_convexHull ℝ _ ⟨i, rfl⟩))
  rw [convexHull_eq] at hxK
  obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hxK
  have hsum_zero : ∑ k ∈ t, w k * (ℓ (a i) - ℓ (z k)) = 0 := by
    have h1 : ∑ k ∈ t, w k * ℓ (a i) = ℓ (a i) := by
      rw [← Finset.sum_mul, hw1, one_mul]
    have h2 : ∑ k ∈ t, w k * ℓ (z k) = ℓ (a i) := by
      rw [← hℓx, Finset.centerMass, hw1, inv_one, one_smul, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
    calc
      ∑ k ∈ t, w k * (ℓ (a i) - ℓ (z k))
          = ∑ k ∈ t, (w k * ℓ (a i) - w k * ℓ (z k)) := by
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = (∑ k ∈ t, w k * ℓ (a i)) - ∑ k ∈ t, w k * ℓ (z k) := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [h1, h2, sub_self]
  have hnonneg : ∀ k ∈ t, 0 ≤ w k * (ℓ (a i) - ℓ (z k)) := by
    intro k hk
    obtain ⟨s, hs⟩ := hz k hk
    exact mul_nonneg (hw0 k hk) (sub_nonneg.mpr (hs ▸ hmaxi s))
  have hall_eq : ∀ k ∈ t, w k • z k = w k • a i := by
    intro k hk
    have hterm : w k * (ℓ (a i) - ℓ (z k)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero k hk
    rcases mul_eq_zero.mp hterm with hwk | hdiff
    · simp [hwk]
    · obtain ⟨s, hs⟩ := hz k hk
      rw [← hs] at hdiff
      have hle : ℓ (a s) = ℓ (a i) := by linarith
      have hsi : s = i := huniq ℓ hℓ s i (fun r => (hmaxi r).trans_eq hle.symm) hmaxi
      rw [← hs, hsi]
  refine ⟨i, ?_⟩
  rw [Finset.centerMass, hw1, inv_one, one_smul, Finset.sum_congr rfl hall_eq, ← Finset.sum_smul,
    hw1, one_smul]

private lemma open_ball_in_convex_of_interior {K : Set Plane} (hconv : Convex ℝ K)
    {p y : Plane} {δ t : ℝ} (hball : Metric.ball p δ ⊆ K) (hy : y ∈ K)
    (ht0 : 0 < t) (ht1 : t < 1) :
    Metric.ball ((1 - t) • p + t • y) ((1 - t) * δ) ⊆ K := by
  intro z hz
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let w : Plane := p + (1 - t)⁻¹ • (z - ((1 - t) • p + t • y))
  have hw : w ∈ Metric.ball p δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hsub : w - p = (1 - t)⁻¹ • (z - ((1 - t) • p + t • y)) := by
      dsimp [w]
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1t), ← div_eq_inv_mul,
      div_lt_iff₀ h1t]
    linarith [hz]
  have hz_eq : (1 - t) • w + t • y = z := by
    dsimp [w]
    rw [smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
    abel
  rw [← hz_eq]
  exact hconv (hball hw) hy h1t.le ht0.le (by ring)

private lemma radial_homeomorph {K : Set Plane} (hK : IsConvexBody K) :
    Nonempty (frontier K ≃ₜ Circle) := by
  obtain ⟨p, hp⟩ := hK.2.2
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hballK : Metric.ball p δ ⊆ K := hball.trans interior_subset
  have hne : ∀ x : frontier K, toC ((x : Plane) - p) ≠ 0 := by
    intro x h0
    have hxp : (x : Plane) = p := by
      rw [← sub_eq_zero, ← norm_eq_zero, ← norm_toC, h0, norm_zero]
    exact x.property.2 (hxp ▸ hp)
  let r : frontier K → Circle := fun x =>
    ⟨toC ((x : Plane) - p) / (‖toC ((x : Plane) - p)‖ : ℂ),
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (norm_pos_iff.mpr (hne x)), div_self (norm_ne_zero_iff.mpr (hne x))])⟩
  have hr_cont : Continuous r := by
    apply Continuous.subtype_mk
    have hnum : Continuous (fun x : frontier K => toC ((x : Plane) - p)) :=
      continuous_toC.comp (continuous_subtype_val.sub continuous_const)
    exact hnum.div (Complex.continuous_ofReal.comp hnum.norm) fun x =>
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne x))
  have hr_inj : Function.Injective r := by
    intro x y hxy
    have hceq : toC ((x : Plane) - p) / (‖toC ((x : Plane) - p)‖ : ℂ) =
        toC ((y : Plane) - p) / (‖toC ((y : Plane) - p)‖ : ℂ) := congrArg Subtype.val hxy
    have hnx : 0 < ‖(x : Plane) - p‖ := by
      rw [← norm_toC]
      exact norm_pos_iff.mpr (hne x)
    have hny : 0 < ‖(y : Plane) - p‖ := by
      rw [← norm_toC]
      exact norm_pos_iff.mpr (hne y)
    have hscale : (x : Plane) - p = (‖(x : Plane) - p‖ / ‖(y : Plane) - p‖) • ((y : Plane) - p) := by
      apply (fromC_toC _).symm.trans
      rw [← fromC_toC ((‖(x : Plane) - p‖ / ‖(y : Plane) - p‖) • ((y : Plane) - p))]
      congr 1
      rw [toC_smul]
      rw [norm_toC, norm_toC] at hceq
      have h1 : toC ((x : Plane) - p) =
          (‖(x : Plane) - p‖ : ℂ) * (toC ((y : Plane) - p) / (‖(y : Plane) - p‖ : ℂ)) := by
        rw [← hceq, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnx.ne')]
      rw [h1, Complex.ofReal_div]
      ring
    rcases lt_trichotomy ‖(x : Plane) - p‖ ‖(y : Plane) - p‖ with hlt | heq | hgt
    · exfalso
      let t := ‖(x : Plane) - p‖ / ‖(y : Plane) - p‖
      have ht0 : 0 < t := div_pos hnx hny
      have ht1 : t < 1 := (div_lt_one hny).mpr hlt
      have hx_eq : (x : Plane) = (1 - t) • p + t • (y : Plane) := by
        have := congrArg (fun v => p + v) hscale
        simp only [add_sub_cancel, smul_sub] at this
        rw [this, sub_smul, one_smul]
        abel
      have hyK : (y : Plane) ∈ K := by
        have := y.property.1
        rwa [hK.1.isClosed.closure_eq] at this
      have hsub := open_ball_in_convex_of_interior hK.2.1 hballK hyK ht0 ht1
      have hxint : (x : Plane) ∈ interior K := by
        rw [hx_eq]
        exact mem_interior.mpr ⟨_, hsub, Metric.isOpen_ball,
          Metric.mem_ball_self (mul_pos (sub_pos.mpr ht1) hδ)⟩
      exact x.property.2 hxint
    · apply Subtype.ext
      rw [heq, div_self hny.ne', one_smul] at hscale
      exact sub_left_inj.mp hscale
    · exfalso
      let t := ‖(y : Plane) - p‖ / ‖(x : Plane) - p‖
      have ht0 : 0 < t := div_pos hny hnx
      have ht1 : t < 1 := (div_lt_one hnx).mpr hgt
      have hscale' : (y : Plane) - p = t • ((x : Plane) - p) := by
        dsimp [t]
        nth_rw 2 [hscale]
        rw [smul_smul, div_mul_div_comm, mul_comm ‖(y : Plane) - p‖,
          div_self (mul_pos hnx hny).ne', one_smul]
      have hy_eq : (y : Plane) = (1 - t) • p + t • (x : Plane) := by
        have := congrArg (fun v => p + v) hscale'
        simp only [add_sub_cancel, smul_sub] at this
        rw [this, sub_smul, one_smul]
        abel
      have hxK : (x : Plane) ∈ K := by
        have := x.property.1
        rwa [hK.1.isClosed.closure_eq] at this
      have hsub := open_ball_in_convex_of_interior hK.2.1 hballK hxK ht0 ht1
      have hyint : (y : Plane) ∈ interior K := by
        rw [hy_eq]
        exact mem_interior.mpr ⟨_, hsub, Metric.isOpen_ball,
          Metric.mem_ball_self (mul_pos (sub_pos.mpr ht1) hδ)⟩
      exact y.property.2 hyint
  have hr_surj : Function.Surjective r := by
    intro u
    let v : Plane := fromC (u : ℂ)
    have hv_norm : ‖v‖ = 1 := by
      rw [← norm_toC, toC_fromC]
      exact norm_circle u
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ p + t • v ∈ K}
    have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using interior_subset hp⟩
    obtain ⟨R, hR⟩ := hK.1.isBounded.subset_closedBall 0
    have hS_bdd : BddAbove S := by
      refine ⟨R + ‖p‖, fun t ht => ?_⟩
      have h1 : ‖p + t • v‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR ht.2
      have h2 : ‖t • v‖ ≤ ‖p + t • v‖ + ‖p‖ := by
        have := norm_sub_le (p + t • v) p
        simpa [add_sub_cancel_left] using this
      rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1] at h2
      linarith
    let t₀ := sSup S
    have hhalf : δ / 2 ∈ S := by
      refine ⟨by linarith, hballK ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by linarith) (le_csSup hS_bdd hhalf)
    have ht₀_mem : p + t₀ • v ∈ K := by
      have hcl : t₀ ∈ closure S := csSup_mem_closure hS_ne hS_bdd
      have hcont : Continuous (fun t : ℝ => p + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem_cl : p + t₀ • v ∈ closure K := by
        refine (image_closure_subset_closure_image hcont ⟨t₀, hcl, rfl⟩) |>
          closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact ht.2)
      rwa [hK.1.isClosed.closure_eq] at hmem_cl
    have ht₀_not_int : p + t₀ • v ∉ interior K := by
      intro hint
      obtain ⟨ε, hε, hball'⟩ := Metric.isOpen_iff.mp isOpen_interior (p + t₀ • v) hint
      have hmem' : p + (t₀ + ε / 2) • v ∈ K := by
        apply interior_subset
        apply hball'
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : p + (t₀ + ε / 2) • v - (p + t₀ • v) = (ε / 2) • v := by
          rw [add_smul]
          abel
        rw [hsub, norm_smul, hv_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      have hle : t₀ + ε / 2 ≤ t₀ :=
        le_csSup hS_bdd ⟨by linarith, hmem'⟩
      linarith
    have hx_fr : p + t₀ • v ∈ frontier K :=
      ⟨by rwa [hK.1.isClosed.closure_eq], ht₀_not_int⟩
    refine ⟨⟨p + t₀ • v, hx_fr⟩, ?_⟩
    apply Subtype.ext
    change toC (p + t₀ • v - p) / (‖toC (p + t₀ • v - p)‖ : ℂ) = (u : ℂ)
    rw [add_sub_cancel_left, toC_smul, toC_fromC, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht₀_pos, norm_circle, mul_one,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht₀_pos.ne')]
  have : CompactSpace (frontier K) := isCompact_iff_compactSpace.mp
    (hK.1.of_isClosed_subset isClosed_frontier (by rw [frontier, hK.1.isClosed.closure_eq]; exact sdiff_subset))
  exact ⟨hr_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r ⟨hr_inj, hr_surj⟩)⟩

private lemma circle_exp_injective_on_Ioo {t₁ t₂ : ℝ}
    (h1 : 0 < t₁) (h1' : t₁ < 2 * π) (h2 : 0 < t₂) (h2' : t₂ < 2 * π)
    (heq : Circle.exp t₁ = Circle.exp t₂) : t₁ = t₂ := by
  have hc : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
    congrArg Subtype.val heq
  have h1eq : Complex.exp (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hc, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1eq
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.intCast_re,
    Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
  have hpi : 0 < π := Real.pi_pos
  have hn_lt : (n : ℝ) < 1 := by nlinarith
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith
  have hn0 : n = 0 := by
    have h1z : n < 1 := by exact_mod_cast hn_lt
    have h2z : -1 < n := by exact_mod_cast hn_gt
    omega
  subst hn0
  simp at him
  linarith

private lemma exists_exp_eq_of_ne_one (z : Circle) (hz : z ≠ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 2 * π ∧ Circle.exp θ = z := by
  let α := Complex.arg (z : ℂ)
  have hα_lo : -π < α := Complex.neg_pi_lt_arg (z : ℂ)
  have hα_hi : α ≤ π := Complex.arg_le_pi (z : ℂ)
  have hexp : Complex.exp ((α : ℂ) * Complex.I) = (z : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [norm_circle, Complex.ofReal_one, one_mul] at h
    exact h
  have hα_ne : α ≠ 0 := by
    intro h0
    apply hz
    apply Subtype.ext
    rw [← hexp, h0]
    simp
  rcases lt_or_gt_of_ne hα_ne with hneg | hpos
  · refine ⟨α + 2 * π, by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩
    apply Subtype.ext
    change Complex.exp (((α + 2 * π : ℝ) : ℂ) * Complex.I) = (z : ℂ)
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexp, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
  · refine ⟨α, hpos, by linarith [Real.pi_pos], ?_⟩
    apply Subtype.ext
    exact hexp

private lemma no_continuous_injective_circle_to_real (φ : Circle → ℝ)
    (hcont : Continuous φ) (hinj : Function.Injective φ) : False := by
  obtain ⟨s₀, -, hs₀⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set Circle).Nonempty) hcont.continuousOn
  obtain ⟨s₁, -, hs₁⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set Circle).Nonempty) hcont.continuousOn
  have hs01 : s₀ ≠ s₁ := by
    intro heq
    subst heq
    have hconst : ∀ s : Circle, φ s = φ s₀ := fun s =>
      le_antisymm (hs₁ (mem_univ s)) (hs₀ (mem_univ s))
    exact circle_one_ne_neg_one (hinj ((hconst 1).trans (hconst (-1)).symm))
  have hlt : φ s₀ < φ s₁ :=
    lt_of_le_of_ne (hs₀ (mem_univ s₁)) (fun h => hs01 (hinj h))
  have hne1 : s₁ * s₀⁻¹ ≠ 1 := by
    intro h
    exact hs01 (mul_inv_eq_one.mp h).symm
  obtain ⟨θ₁, hθ₁_lo, hθ₁_hi, hθ₁_eq⟩ := exists_exp_eq_of_ne_one (s₁ * s₀⁻¹) hne1
  let ψ : ℝ → ℝ := fun θ => φ (Circle.exp θ * s₀)
  have hψ_cont : Continuous ψ :=
    hcont.comp ((Circle.exp.continuous).mul continuous_const)
  have hψ0 : ψ 0 = φ s₀ := by simp [ψ]
  have hψ1 : ψ θ₁ = φ s₁ := by simp [ψ, hθ₁_eq]
  have hψ2π : ψ (2 * π) = φ s₀ := by
    have h2pi : Circle.exp (2 * π) = 1 := by
      apply Subtype.ext
      change Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
    simp [ψ, h2pi]
  let m : ℝ := (φ s₀ + φ s₁) / 2
  have hm_lo : φ s₀ < m := by dsimp [m]; linarith
  have hm_hi : m < φ s₁ := by dsimp [m]; linarith
  have hm1 : m ∈ Icc (ψ 0) (ψ θ₁) := ⟨by rw [hψ0]; exact hm_lo.le, by rw [hψ1]; exact hm_hi.le⟩
  have hm2 : m ∈ Icc (ψ (2 * π)) (ψ θ₁) := ⟨by rw [hψ2π]; exact hm_lo.le, by rw [hψ1]; exact hm_hi.le⟩
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc hθ₁_lo.le hψ_cont.continuousOn hm1
  obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc' hθ₁_hi.le hψ_cont.continuousOn hm2
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 (by
    rintro rfl; rw [hψ0] at ht₁_eq; linarith)
  have ht₁_lt : t₁ < θ₁ := lt_of_le_of_ne ht₁_mem.2 (by
    rintro rfl; rw [hψ1] at ht₁_eq; linarith)
  have ht₂_gt : θ₁ < t₂ := lt_of_le_of_ne ht₂_mem.1 (by
    rintro rfl; rw [hψ1] at ht₂_eq; linarith)
  have ht₂_lt : t₂ < 2 * π := lt_of_le_of_ne ht₂_mem.2 (by
    rintro rfl; rw [hψ2π] at ht₂_eq; linarith)
  have hexp_eq : Circle.exp t₁ = Circle.exp t₂ :=
    mul_right_cancel (hinj (ht₁_eq.trans ht₂_eq.symm))
  have ht_eq : t₁ = t₂ :=
    circle_exp_injective_on_Ioo ht₁_pos (ht₁_lt.trans hθ₁_hi) (hθ₁_lo.trans ht₂_gt) ht₂_lt hexp_eq
  linarith

private lemma stereo_injective {q : Circle} {z₁ z₂ : Circle} (h1 : z₁ ≠ q) (h2 : z₂ ≠ q)
    (heq : ((z₁ * q⁻¹ : Circle) : ℂ).im / (1 - ((z₁ * q⁻¹ : Circle) : ℂ).re) =
           ((z₂ * q⁻¹ : Circle) : ℂ).im / (1 - ((z₂ * q⁻¹ : Circle) : ℂ).re)) :
    z₁ = z₂ := by
  let w₁ : ℂ := (z₁ * q⁻¹ : Circle)
  let w₂ : ℂ := (z₂ * q⁻¹ : Circle)
  have hw₁_norm : w₁.re ^ 2 + w₁.im ^ 2 = 1 := by
    have h := Complex.sq_norm w₁
    rw [norm_circle, one_pow, Complex.normSq_apply] at h
    linarith [sq w₁.re, sq w₁.im]
  have hw₂_norm : w₂.re ^ 2 + w₂.im ^ 2 = 1 := by
    have h := Complex.sq_norm w₂
    rw [norm_circle, one_pow, Complex.normSq_apply] at h
    linarith [sq w₂.re, sq w₂.im]
  have hw₁_ne : 1 - w₁.re ≠ 0 := by
    intro h0
    have hre : w₁.re = 1 := by linarith
    have him : w₁.im = 0 := by nlinarith
    have hw1 : z₁ * q⁻¹ = 1 := Subtype.ext (Complex.ext hre him)
    exact h1 (mul_inv_eq_one.mp hw1)
  have hw₂_ne : 1 - w₂.re ≠ 0 := by
    intro h0
    have hre : w₂.re = 1 := by linarith
    have him : w₂.im = 0 := by nlinarith
    have hw2 : z₂ * q⁻¹ = 1 := Subtype.ext (Complex.ext hre him)
    exact h2 (mul_inv_eq_one.mp hw2)
  set t := w₁.im / (1 - w₁.re)
  have ht2 : w₂.im / (1 - w₂.re) = t := heq.symm
  have hy1 : w₁.im = t * (1 - w₁.re) := (div_eq_iff hw₁_ne).mp rfl
  have hy2 : w₂.im = t * (1 - w₂.re) := (div_eq_iff hw₂_ne).mp ht2
  have hx1 : (1 - w₁.re) * (1 + w₁.re - t ^ 2 * (1 - w₁.re)) = 0 := by
    rw [hy1] at hw₁_norm
    nlinarith
  have hx2 : (1 - w₂.re) * (1 + w₂.re - t ^ 2 * (1 - w₂.re)) = 0 := by
    rw [hy2] at hw₂_norm
    nlinarith
  have h1' : 1 + w₁.re - t ^ 2 * (1 - w₁.re) = 0 := (mul_eq_zero.mp hx1).resolve_left hw₁_ne
  have h2' : 1 + w₂.re - t ^ 2 * (1 - w₂.re) = 0 := (mul_eq_zero.mp hx2).resolve_left hw₂_ne
  have hre_eq : w₁.re = w₂.re := by nlinarith [sq_nonneg t]
  have him_eq : w₁.im = w₂.im := by rw [hy1, hy2, hre_eq]
  have hw_eq : z₁ * q⁻¹ = z₂ * q⁻¹ := Subtype.ext (Complex.ext hre_eq him_eq)
  exact mul_right_cancel hw_eq

private lemma isCompact_convexHull_range (a : Circle → Plane) (ha : Continuous a) :
    IsCompact (convexHull ℝ (range a)) := by
  let S : Set ((Fin 3 → ℝ) × (Fin 3 → Circle)) :=
    stdSimplex ℝ (Fin 3) ×ˢ (univ : Set (Fin 3 → Circle))
  let F : (Fin 3 → ℝ) × (Fin 3 → Circle) → Plane :=
    fun p => ∑ i : Fin 3, p.1 i • a (p.2 i)
  have hS : IsCompact S := IsCompact.prod (isCompact_stdSimplex ℝ (Fin 3)) isCompact_univ
  have hF : Continuous F := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_fst).smul
      (ha.comp ((continuous_apply i).comp continuous_snd))
  have himg : F '' S = convexHull ℝ (range a) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨w, s⟩, ⟨hw, -⟩, rfl⟩
      exact (convex_convexHull ℝ (range a)).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ _ ⟨s i, rfl⟩)
    · intro x hx
      obtain ⟨ι, hfin, z, w, hz_sub, haff, hw_pos, hw_sum, hx_eq⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hcard_le : Fintype.card ι ≤ 3 := by
        have h := AffineIndependent.card_le_finrank_succ haff
        have hle := Submodule.finrank_le (vectorSpan ℝ (range z))
        rw [finrank_euclideanSpace_fin] at hle
        omega
      let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      have hpre : ∀ j : Fin (Fintype.card ι), ∃ s : Circle, a s = z (e j) :=
        fun j => hz_sub ⟨e j, rfl⟩
      choose s hs using hpre
      let w' : Fin 3 → ℝ := fun i => if h : i.val < Fintype.card ι then w (e ⟨i.val, h⟩) else 0
      let s' : Fin 3 → Circle := fun i => if h : i.val < Fintype.card ι then s ⟨i.val, h⟩ else 1
      have hw'_mem : w' ∈ stdSimplex ℝ (Fin 3) := by
        refine ⟨fun i => ?_, ?_⟩
        · dsimp [w']
          split_ifs with h
          · exact (hw_pos (e ⟨i.val, h⟩)).le
          · exact le_rfl
        · have hsum : ∑ i : Fin 3, w' i = ∑ j : Fin (Fintype.card ι), w (e j) := by
            have h1 : ∑ i : Fin 3, w' i =
                ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.val < Fintype.card ι), w' i := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp [w']
              split_ifs <;> rfl
            rw [h1]
            refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun i₁ _ i₂ _ h => Fin.ext (congrArg (fun j : Fin (Fintype.card ι) => j.val) h))
              (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard_le⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              (fun i hi => ?_)
            simp only [w', dif_pos (Finset.mem_filter.mp hi).2]
          rw [hsum, Equiv.sum_comp e w, hw_sum]
      refine ⟨(w', s'), ⟨hw'_mem, mem_univ _⟩, ?_⟩
      change ∑ i : Fin 3, w' i • a (s' i) = x
      rw [← hx_eq]
      have hsum2 : ∑ i : Fin 3, w' i • a (s' i) = ∑ j : Fin (Fintype.card ι), w (e j) • z (e j) := by
        have h1 : ∑ i : Fin 3, w' i • a (s' i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.val < Fintype.card ι), w' i • a (s' i) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [w', s']
          split_ifs with h
          · rfl
          · simp
        rw [h1]
        refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h => Fin.ext (congrArg (fun j : Fin (Fintype.card ι) => j.val) h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun i hi => ?_)
        have hi' : i.val < Fintype.card ι := (Finset.mem_filter.mp hi).2
        simp only [w', s', dif_pos hi', hs]
      rw [hsum2, Equiv.sum_comp e (fun y : ι => w y • z y)]
  rw [← himg]
  exact hS.image hF

end MO296585H2

theorem OMA.solution : OMA.R_mo_296585_R1.H2 := by
  intro a ha huniq
  let K := convexHull ℝ (range a)
  have hcomp : IsCompact K := MO296585H2.isCompact_convexHull_range a ha.continuous
  have hconv : Convex ℝ K := convex_convexHull ℝ (range a)
  have hint : (interior K).Nonempty := MO296585H2.nonempty_interior_convexHull a ha huniq
  have hK : IsConvexBody K := ⟨hcomp, hconv, hint⟩
  refine ⟨hK, ?_⟩
  have hfr_sub : frontier K ⊆ range a := MO296585H2.frontier_subset_range a ha huniq hK
  refine Subset.antisymm ?_ hfr_sub
  rintro _ ⟨q, rfl⟩
  by_contra hnot
  obtain ⟨e⟩ := MO296585H2.radial_homeomorph hK
  have hex : ∀ u : Circle, ∃ s : Circle, a s = (e.symm u : Plane) :=
    fun u => hfr_sub (e.symm u).property
  choose g hg using hex
  have hg_cont : Continuous g := by
    rw [ha.continuous_iff]
    exact (continuous_subtype_val.comp e.symm.continuous).congr (fun u => (hg u).symm)
  have hg_inj : Function.Injective g := by
    intro u₁ u₂ h
    apply e.symm.injective
    apply Subtype.ext
    rw [← hg u₁, ← hg u₂, h]
  have hg_ne : ∀ u : Circle, g u ≠ q := by
    intro u hq
    apply hnot
    rw [← hq, hg u]
    exact (e.symm u).property
  let φ : Circle → ℝ := fun u =>
    ((g u * q⁻¹ : Circle) : ℂ).im / (1 - ((g u * q⁻¹ : Circle) : ℂ).re)
  have hφ_cont : Continuous φ := by
    have hmul : Continuous (fun u : Circle => ((g u * q⁻¹ : Circle) : ℂ)) :=
      continuous_subtype_val.comp (hg_cont.mul continuous_const)
    refine (Complex.continuous_im.comp hmul).div
      (continuous_const.sub (Complex.continuous_re.comp hmul)) ?_
    intro u h0
    let w : ℂ := (g u * q⁻¹ : Circle)
    have hw_norm : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h := Complex.sq_norm w
      rw [MO296585H2.norm_circle, one_pow, Complex.normSq_apply] at h
      linarith [sq w.re, sq w.im]
    have hre : w.re = 1 := by linarith
    have him : w.im = 0 := by nlinarith
    have hw1 : g u * q⁻¹ = 1 := Subtype.ext (Complex.ext hre him)
    exact hg_ne u (mul_inv_eq_one.mp hw1)
  have hφ_inj : Function.Injective φ := fun u₁ u₂ heq =>
    hg_inj (MO296585H2.stereo_injective (hg_ne u₁) (hg_ne u₂) heq)
  exact MO296585H2.no_continuous_injective_circle_to_real φ hφ_cont hφ_inj
