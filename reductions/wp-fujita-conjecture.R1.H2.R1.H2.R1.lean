import OMAReductions.R_wp_fujita_conjecture_R1_H2_R1
import Mathlib

/-!
# Weighted correction and two-point separation

Credit: @ihor-sokoliuk

One input concerns singular metrics built from finite linear systems on powers
of L. Another is a weighted analytic correction statement with no specified
point values. A compactly supported smooth section is one near the isolated
point of nonintegrability and zero near the remaining nonintegrability locus.
Division on a smaller compact neighborhood forces the correction to vanish at
each of the two marked points.
-/

namespace OMA.R_wp_fujita_conjecture_R1_H2_R1_H2_R1

open OMA.S_wp_fujita_conjecture Filter Function Set MeasureTheory
open scoped Manifold ContDiff Topology

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  (L : HolomorphicLineBundle n M)

-- Credit: @pmaster, with OpenAI GPT-6.2 Astra (Ultra) in Codex.
-- The cutoff lemmas below through build are adapted from
-- https://github.com/lefttosolve2/open-math-agents/blob/4518283b514d8c5412fca1c4e109eeb4b8ffc62c/proofs/wp-fujita-conjecture.R1.H1.R1.H1.lean
-- We allow every exponent and control the germ off a prescribed neighborhood.
private lemma overlap (i j : M) {z : Coordinates n}
    (hz : z ∈ (L.chart j).target) (hi : (L.chart j).symm z ∈ (L.chart i).source) :
    ∀ᶠ w in 𝓝 z, w ∈ (L.chart j).target ∧ (L.chart j).symm w ∈ (L.chart i).source :=
  ((L.chart j).isOpen_inter_preimage_symm (L.chart i).open_source).mem_nhds ⟨hz, hi⟩

private lemma coord_smooth (i j : M) {z : Coordinates n}
    (hz : z ∈ (L.chart j).target) (hi : (L.chart j).symm z ∈ (L.chart i).source) :
    ContDiffAt ℂ ω ((L.chart i ∘ (L.chart j).symm)) z := by
  have h := (IsManifold.compatible_of_mem_maximalAtlas (L.compatible j) (L.compatible i)).1
  have h' : ContDiffOn ℂ ω ((L.chart i ∘ (L.chart j).symm))
      ((L.chart j).target ∩ (L.chart j).symm ⁻¹' (L.chart i).source) := by
    simpa [contDiffPregroupoid, mfld_simps] using h
  exact h'.contDiffAt (overlap L i j hz hi)

private lemma det_smooth {z : Coordinates n}
    {F : Coordinates n → Coordinates n →L[ℂ] Coordinates n}
    (hF : ContDiffAt ℂ ∞ F z) :
    ContDiffAt ℂ ∞ (fun w => LinearMap.det (F w).toLinearMap) z := by
  classical
  simp_rw [← LinearMap.det_toMatrix', Matrix.det_apply', LinearMap.toMatrix'_apply]
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro j _
  exact (contDiffAt_apply ℂ ℂ (σ j) _).comp z (hF.clm_apply contDiffAt_const)

private lemma adj_comp (m : ℕ) (i j k y : M)
    (hi : y ∈ (L.chart i).source) (hj : y ∈ (L.chart j).source) (hk : y ∈ (L.chart k).source) :
    adjointTransition L m j k y * adjointTransition L m i j y = adjointTransition L m i k y := by
  let z := L.chart k y
  have hz : z ∈ (L.chart k).target := (L.chart k).map_source hk
  have hky : (L.chart k).symm z = y := (L.chart k).left_inv hk
  have hc : ((L.chart i ∘ (L.chart j).symm)) ∘ ((L.chart j ∘ (L.chart k).symm)) =ᶠ[𝓝 z] (L.chart i ∘ (L.chart k).symm) := by
    filter_upwards [overlap L j k hz (hky ▸ hj)] with w hw
    simp only [comp_apply, (L.chart j).left_inv hw.2]
  have hkj := (coord_smooth L j k hz (hky ▸ hj)).differentiableAt (by simp)
  have hji := (coord_smooth L i j ((L.chart j).map_source hj)
    (by simpa only [(L.chart j).left_inv hj] using hi)).differentiableAt (by simp)
  have hjz : (L.chart j ∘ (L.chart k).symm) z = L.chart j y := congrArg (L.chart j) hky
  have hd : fderiv ℂ ((L.chart i ∘ (L.chart k).symm)) z =
      (fderiv ℂ ((L.chart i ∘ (L.chart j).symm)) (L.chart j y)).comp (fderiv ℂ ((L.chart j ∘ (L.chart k).symm)) z) := by
    rw [← hc.fderiv_eq, fderiv_comp z (hjz ▸ hji) hkj, hjz]
  unfold adjointTransition
  change _ * _ = LinearMap.det (fderiv ℂ ((L.chart i ∘ (L.chart k).symm)) z).toLinearMap * _
  rw [hd]
  change _ = LinearMap.det ((fderiv ℂ ((L.chart i ∘ (L.chart j).symm)) (L.chart j y)).toLinearMap.comp
    (fderiv ℂ ((L.chart j ∘ (L.chart k).symm)) z).toLinearMap) * _
  rw [LinearMap.det_comp, ← L.transition_comp i j k y hi hj hk, mul_pow]
  ac_rfl

private lemma adj_self (m : ℕ) (i y : M) (hi : y ∈ (L.chart i).source) :
    adjointTransition L m i i y = 1 := by
  have hg : (L.chart i ∘ (L.chart i).symm) =ᶠ[𝓝 (L.chart i y)] id := by
    filter_upwards [(L.chart i).open_target.mem_nhds ((L.chart i).map_source hi)] with w hw
    exact (L.chart i).right_inv hw
  have ht := L.transition_comp i i i y hi hi hi
  have ht' := (mul_eq_left₀ (L.transition_ne i i y hi hi)).mp ht
  unfold adjointTransition
  change LinearMap.det (fderiv ℂ ((L.chart i ∘ (L.chart i).symm)) _).toLinearMap * _ = 1
  simp [hg.fderiv_eq, ht']

private lemma adj_smooth (m : ℕ) (i j : M) {z : Coordinates n}
    (hz : z ∈ (L.chart j).target) (hi : (L.chart j).symm z ∈ (L.chart i).source) :
    ContDiffAt ℝ ∞ (fun w => adjointTransition L m i j ((L.chart j).symm w)) z := by
  have hg := coord_smooth L i j hz hi
  have ht := L.transition_holomorphic i j ((L.chart i ∘ (L.chart j).symm) z)
    (show (L.chart i ∘ (L.chart j).symm) z ∈ (L.chart i).target ∩ (L.chart i).symm ⁻¹' (L.chart j).source from
      ⟨(L.chart i).map_source hi, by
        change (L.chart i).symm (L.chart i ((L.chart j).symm z)) ∈ (L.chart j).source
        rw [(L.chart i).left_inv hi]
        exact (L.chart j).map_target hz⟩)
  have hc : ContDiffAt ℂ ∞
      (fun w => (L.transition i j ∘ (L.chart i).symm) ((L.chart i ∘ (L.chart j).symm) w)) z :=
    ht.contDiffAt.comp z (hg.of_le (by simp))
  have ht' : ContDiffAt ℂ ∞ (fun w => L.transition i j ((L.chart j).symm w)) z := by
    apply hc.congr_of_eventuallyEq
    filter_upwards [overlap L i j hz hi] with w hw
    simp only [comp_apply, (L.chart i).left_inv hw.2]
  have hd := det_smooth (hg.fderiv_right (m := ∞) (by simp))
  apply ((hd.mul (ht'.pow m)).restrict_scalars ℝ).congr_of_eventuallyEq
  filter_upwards [(L.chart j).open_target.mem_nhds hz] with w hw
  simp only [adjointTransition, (L.chart j).right_inv hw]

private lemma local_cutoff (x : Coordinates n) {U : Set (Coordinates n)} (hU : U ∈ 𝓝 x) :
    ∃ (b : Coordinates n → ℝ) (K : Set (Coordinates n)), IsCompact K ∧ K ⊆ U ∧
      (∀ w ∉ K, b w = 0) ∧ ContDiff ℝ ∞ b ∧ b =ᶠ[𝓝 x] 1 := by
  obtain ⟨f, hfU, hfK, hfs, _, hf1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  let g : ContDiffBump (1 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have hg0 : g 0 = 0 := g.zero_of_le_dist (by norm_num [g, Real.dist_eq])
  refine ⟨g ∘ f, tsupport f, hfK, hfU, ?_, g.contDiff.comp hfs, ?_⟩
  · intro w hw
    have hf0 : f w = 0 := notMem_support.mp (fun h => hw (subset_tsupport f h))
    simp only [comp_apply, hf0, hg0]
  · have hft : Tendsto f (𝓝 x) (𝓝 1) := hf1 ▸ hfs.continuous.continuousAt
    exact g.eventuallyEq_one.comp_tendsto hft

private theorem build [T2Space M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (m : ℕ) (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ s : M → Coordinates n → ℂ,
      (∀ i, ContDiffOn ℝ ∞ (s i) (L.chart i).target) ∧
      (∀ i j y, y ∈ (L.chart i).source → y ∈ (L.chart j).source →
        s j (L.chart j y) = adjointTransition L m i j y * s i (L.chart i y)) ∧
      (∀ᶠ z in 𝓝 (L.chart x x), s x z = 1) ∧
      ∀ y ∉ U, ∀ᶠ z in 𝓝 (L.chart y y), s y z = 0 := by
  classical
  have hx := (L.chart x).map_source (L.mem_source x)
  have hpre : (L.chart x).symm ⁻¹' U ∈ 𝓝 (L.chart x x) := by
    apply (L.chart x).symm.continuousAt hx
    rwa [(L.chart x).left_inv (L.mem_source x)]
  obtain ⟨b, K, hK, hsub, hb0, hbs, hb1⟩ :=
    local_cutoff (L.chart x x) (inter_mem ((L.chart x).open_target.mem_nhds hx) hpre)
  have hKU : K ⊆ (L.chart x).target := fun z h => (hsub h).1
  let C := (L.chart x).symm '' K
  have hC : IsClosed C :=
    (hK.image_of_continuousOn ((L.chart x).continuousOn_invFun.mono hKU)).isClosed
  have hCU : C ⊆ (L.chart x).source := by
    rintro y ⟨v, hv, rfl⟩
    exact (L.chart x).map_target (hKU hv)
  let s (i : M) (z : Coordinates n) : ℂ :=
    if (L.chart i).symm z ∈ (L.chart x).source then
      adjointTransition L m x i ((L.chart i).symm z) * (b ((L.chart x ∘ (L.chart i).symm) z) : ℂ)
    else 0
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro i z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hxi : (L.chart i).symm z ∈ (L.chart x).source
    · have hcoord : ContDiffAt ℝ ∞ ((L.chart x ∘ (L.chart i).symm)) z :=
        ((coord_smooth L x i hz hxi).of_le (show ∞ ≤ ω by simp)).restrict_scalars ℝ
      have hb : ContDiffAt ℝ ∞ (fun w => (b ((L.chart x ∘ (L.chart i).symm) w) : ℂ)) z :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp z (hbs.contDiffAt.comp z hcoord)
      apply ((adj_smooth L m x i hz hxi).mul hb).congr_of_eventuallyEq
      filter_upwards [overlap L x i hz hxi] with w hw
      simp [s, hw.2]
    · have hnot : (L.chart i).symm z ∈ Cᶜ := fun h => hxi (hCU h)
      have hnear := ((L.chart i).isOpen_inter_preimage_symm hC.isOpen_compl).mem_nhds
        (show z ∈ (L.chart i).target ∩ (L.chart i).symm ⁻¹' Cᶜ from ⟨hz, hnot⟩)
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hnear] with w hw
      by_cases hwx : (L.chart i).symm w ∈ (L.chart x).source
      · have hk : (L.chart x ∘ (L.chart i).symm) w ∉ K := by
          intro h
          apply hw.2
          exact ⟨(L.chart x ∘ (L.chart i).symm) w, h, (L.chart x).left_inv hwx⟩
        simp only [s, if_pos hwx, hb0 _ hk, Complex.ofReal_zero, mul_zero]
      · simp [s, hwx]
  · intro i j y hi hj
    by_cases hy : y ∈ (L.chart x).source
    · simp only [s, comp_apply, (L.chart i).left_inv hi, (L.chart j).left_inv hj,
        if_pos hy, ← mul_assoc, adj_comp L m x i j y hy hi hj]
    · simp [s, (L.chart i).left_inv hi, (L.chart j).left_inv hj, hy]
  · filter_upwards [(L.chart x).open_target.mem_nhds hx, hb1] with z hz hb
    have hin := (L.chart x).map_target hz
    have hdiag := adj_self L m x ((L.chart x).symm z) hin
    change b z = 1 at hb
    simp [s, hin, hdiag, (L.chart x).right_inv hz, hb]
  · intro y hy
    have hnot : y ∈ Cᶜ := by
      rintro ⟨z,hz,rfl⟩
      exact hy (hsub hz).2
    have hnear := ((L.chart y).isOpen_inter_preimage_symm hC.isOpen_compl).mem_nhds
      (show L.chart y y ∈ (L.chart y).target ∩ (L.chart y).symm ⁻¹' Cᶜ from
        ⟨(L.chart y).map_source (L.mem_source y),by
          simpa only [mem_preimage, (L.chart y).left_inv (L.mem_source y)] using hnot⟩)
    filter_upwards [hnear] with w hw
    by_cases hwx : (L.chart y).symm w ∈ (L.chart x).source
    · have hk : (L.chart x ∘ (L.chart y).symm) w ∉ K := by
        intro h
        apply hw.2
        exact ⟨(L.chart x ∘ (L.chart y).symm) w, h, (L.chart x).left_inv hwx⟩
      simp only [s, if_pos hwx, hb0 _ hk, Complex.ofReal_zero, mul_zero]
    · simp [s, hwx]

end

/-- A locally square-integrable correction with respect to a nonintegrable
weight vanishes at the singularity, provided the correction is continuous
on a neighborhood. No regularity of the weight is required. -/
lemma vanish {n : ℕ} {f : Coordinates n → ℂ} {w : Coordinates n → ℝ}
    {z : Coordinates n} {V : Set (Coordinates n)}
    (hz : V ∈ 𝓝 z) (hc : ContinuousOn f V)
    (bad : ¬ IntegrableAtFilter w (𝓝 z) volume)
    (good : IntegrableAtFilter (fun t => ‖f t‖^2*w t) (𝓝 z) volume) :
    f z = 0 := by
  by_contra nz
  have nb : {t | f t ≠ 0} ∈ 𝓝 z := (hc.continuousAt hz).eventually_ne nz
  obtain ⟨S,hs,hg⟩ := good
  obtain ⟨K,hk,hsu,hcpt⟩ := LocallyCompactSpace.local_compact_nhds z _
    (inter_mem hs (inter_mem hz nb))
  have nn (t) (ht : t ∈ K) : f t ≠ 0 := (hsu ht).2.2
  have inv : ContinuousOn (fun t => (‖f t‖^2)⁻¹) K :=
    ((hc.mono fun _ h => (hsu h).2.1).norm.pow 2).inv₀
      (fun t ht => pow_ne_zero _ (norm_ne_zero_iff.mpr (nn t ht)))
  have mul := (hg.mono_set (fun _ h => (hsu h).1)).mul_continuousOn inv hcpt
  apply bad
  refine ⟨K,hk,mul.congr_fun ?_ hcpt.measurableSet⟩
  intro t ht
  dsimp
  rw [mul_comm (‖f t‖^2),mul_assoc,mul_inv_cancel₀
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (nn t ht))),mul_one]


/-- The geometric input. Choose a finite system in degree k with ak < m.
Its inverse weight is nonintegrable at x and y, with y isolated in that locus. -/
def H1 : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M), IsPositive L →
    ∀ d : ℕ, 0 < d → SpannedBySections L (fun i j x => L.transition i j x ^ d) →
    ∀ m, n+2 ≤ m → m < n+2+d → ∀ x y : M, x ≠ y →
    ∃ k N : ℕ, ∃ a : ℝ, 0 < k ∧ 0 < N ∧ 0 < a ∧ a*k < m ∧
    ∃ P : Fin N → GlobalSection L (fun i j x => L.transition i j x ^ k),
      let w := fun i (z : Coordinates n) => (∑ j : Fin N, ‖(P j).val i z‖^2)^(-a)
      let bad := fun i => ¬ IntegrableAtFilter (w i) (𝓝 (L.chart i i)) volume
      bad x ∧ bad y ∧ ∀ᶠ i in 𝓝 y, i ≠ y → ¬ bad i

/-- Weighted correction, independent of any interpolation data. If a smooth
section is analytic near the nonintegrability locus, its ∂̄ can be solved
by a locally weighted square-integrable correction. Equality of ∂̄ is
expressed by local analyticity of the difference. -/
def H2 : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M), IsPositive L →
    ∀ (m k N : ℕ) (a : ℝ), 0 < k → 0 < N → 0 < a → a*k < m →
    ∀ P : Fin N → GlobalSection L (fun i j x => L.transition i j x ^ k),
    let w := fun i (z : Coordinates n) => (∑ j : Fin N, ‖(P j).val i z‖^2)^(-a)
    let glue := fun s : M → Coordinates n → ℂ =>
      ∀ i j p, p ∈ (L.chart i).source → p ∈ (L.chart j).source →
        s j (L.chart j p) = adjointTransition L m i j p * s i (L.chart i p)
    ∀ s : M → Coordinates n → ℂ,
    (∀ i, ContDiffOn ℝ ∞ (s i) (L.chart i).target) → glue s →
    (∀ i, ¬ IntegrableAtFilter (w i) (𝓝 (L.chart i i)) volume →
      AnalyticAt ℂ (s i) (L.chart i i)) →
    ∃ u : M → Coordinates n → ℂ, glue u ∧
      (∀ i, IntegrableAtFilter (fun z => ‖u i z‖^2*w i z) (𝓝 (L.chart i i)) volume) ∧
      ∀ i, AnalyticOnNhd ℂ (fun z => s i z - u i z) (L.chart i).target

/-- The correction theorem preserves the value of the original data at
every nonintegrability point simultaneously. -/
lemma preserve (correct : H2)
    {n : ℕ} (hn : 0 < n) {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M) (pos : IsPositive L)
    {m k N : ℕ} {a : ℝ} (hk : 0 < k) (hN : 0 < N) (ha : 0 < a) (lt : a*k < m)
    (P : Fin N → GlobalSection L (fun i j x => L.transition i j x ^ k))
    (s : M → Coordinates n → ℂ)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (s i) (L.chart i).target)
    (glue : ∀ i j p, p ∈ (L.chart i).source → p ∈ (L.chart j).source →
      s j (L.chart j p) = adjointTransition L m i j p * s i (L.chart i p)) :
    let w := fun i (z : Coordinates n) => (∑ j : Fin N, ‖(P j).val i z‖^2)^(-a)
    let bad := fun i => ¬ IntegrableAtFilter (w i) (𝓝 (L.chart i i)) volume
    (∀ i, bad i → AnalyticAt ℂ (s i) (L.chart i i)) →
    ∃ v : GlobalSection L (adjointTransition L m),
      ∀ i, bad i → v.val i (L.chart i i) = s i (L.chart i i) := by
  intro w bad hol
  obtain ⟨u,gu,integral,diff⟩ := correct n hn M L pos m k N a hk hN ha lt P s smooth glue hol
  refine ⟨⟨fun i z => s i z - u i z,diff,?_⟩,?_⟩
  · intro i j p hi hj
    dsimp only
    rw [glue i j p hi hj,gu i j p hi hj,mul_sub]
  · intro i hi
    have hc : ContinuousOn (u i) (L.chart i).target := by
      have h := (smooth i).continuousOn.sub (diff i).continuousOn
      change ContinuousOn (s i - (s i - u i)) (L.chart i).target at h
      simpa only [sub_sub_cancel] using h
    have nb := (L.chart i).open_target.mem_nhds ((L.chart i).map_source (L.mem_source i))
    have zero := vanish nb hc hi (integral i)
    exact sub_eq_self.mpr zero

/-- Obtain exact values, independently of the scalar in the parent problem. -/
theorem unit_pair (geometry : H1) (correct : H2) :
  ∀ (n : ℕ) (_ : 0 < n) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M), IsPositive L →
    ∀ d : ℕ, 0 < d → SpannedBySections L (fun i j x => L.transition i j x ^ d) →
    ∀ m, n+2 ≤ m → m < n+2+d → ∀ x y : M, x ≠ y →
    ∃ v : GlobalSection L (adjointTransition L m),
      v.val x (L.chart x x) = 0 ∧ v.val y (L.chart y y) = 1 := by
  intro n hn M _ _ _ _ _ L pos d hd spans m low high x y ne
  obtain ⟨k,N,a,hk,hN,ha,lt,P,hP⟩ := geometry n hn M L pos d hd spans m low high x y ne
  let w := fun i (z : Coordinates n) => (∑ j : Fin N, ‖(P j).val i z‖^2)^(-a)
  let bad := fun i => ¬ IntegrableAtFilter (w i) (𝓝 (L.chart i i)) volume
  have hx : bad x := hP.1
  have hy : bad y := hP.2.1
  let U := {i | i ≠ y → ¬ bad i}
  have nb : U ∈ 𝓝 y := hP.2.2
  have outside (i : M) (hi : bad i) (h : i ≠ y) : i ∉ U := fun mem => mem h hi
  obtain ⟨s,smooth,glue,one,zero⟩ := build L m y nb
  have germ : ∀ i, bad i → AnalyticAt ℂ (s i) (L.chart i i) := by
    intro i hi
    by_cases e : i = y
    · subst i
      apply (analyticAt_const (v := (1 : ℂ))).congr
      exact one.mono fun _ h => h.symm
    · apply (analyticAt_const (v := (0 : ℂ))).congr
      exact (zero i (outside i hi e)).mono fun _ h => h.symm
  obtain ⟨v,hv⟩ := preserve correct hn L pos hk hN ha lt P s smooth glue germ
  exact ⟨v,(hv x hx).trans (zero x (outside x hx ne)).self_of_nhds,
    (hv y hy).trans one.self_of_nhds⟩

theorem main : H1 → H2 → OMA.R_wp_fujita_conjecture_R1_H2_R1.H2 := by
  intro geometry correct n hn M _ _ _ _ _ L pos d hd spans m low high x y ne c
  obtain ⟨v,hx,hy⟩ := unit_pair geometry correct n hn M L pos d hd spans m low high x y ne
  exact ⟨v,by rw [hx,hy,mul_zero]; exact one_ne_zero⟩

end OMA.R_wp_fujita_conjecture_R1_H2_R1_H2_R1
