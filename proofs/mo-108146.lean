import OMAStatements.S_mo_108146
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

open OMA.S_mo_108146
open Filter MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace Pointwise

namespace OMA.P_mo_108146

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma expandsAt_of_zero {n : ℕ} (f : E n → E 0) (x : E n) : ExpandsAt f x := by
  refine ⟨1, zero_lt_one, fun r hr _ => ?_⟩
  have hsub : Subsingleton (E 0) := inferInstance
  have hball : ball (0 : E 0) r = Set.univ := by
    ext y
    simp [Subsingleton.elim y 0, hr]
  have himg : f '' ball x r = Set.univ := by
    ext y
    simp only [mem_image, mem_univ, iff_true]
    exact ⟨x, mem_ball_self hr, Subsingleton.elim (f x) y⟩
  rw [hball, himg]

lemma normalQuadrature_eq_volume {n k : ℕ} (hk : k ≠ 0)
    (z : E k → E n) (x : E n) (y₀ : E k) (η r : ℝ) :
    normalQuadrature z x y₀ η r = volume {y : E k | y ∈ ball y₀ η ∧ z y ∈ ball x r} := by
  haveI : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  haveI : Nontrivial (E k) := inferInstance
  have hdim : Module.finrank ℝ (E k) = k := by
    simp [E, finrank_euclideanSpace]
  have hmp : MeasurePreserving (homeomorphUnitSphereProd (E k))
      ((volume : Measure (E k)).comap ((↑) : ({(0 : E k)}ᶜ : Set (E k)) → E k))
      ((volume : Measure (E k)).toSphere.prod (Measure.volumeIoiPow (k - 1))) := by
    simpa [hdim] using Measure.measurePreserving_homeomorphUnitSphereProd (μ := (volume : Measure (E k)))
  let S : Set (sphere (0 : E k) 1 × Ioi (0 : ℝ)) :=
    {p | p.2.1 < η ∧ z (y₀ + p.2.1 • p.1.1) ∈ ball x r}
  change ((volume : Measure (E k)).toSphere.prod (Measure.volumeIoiPow (k - 1))) S = _
  rw [← hmp.map_eq, (homeomorphUnitSphereProd (E k)).measurableEmbedding.map_apply,
    comap_subtype_coe_apply (measurableSet_singleton (0 : E k)).compl]
  have himg : ((↑) : ({(0 : E k)}ᶜ : Set (E k)) → E k) ''
      (homeomorphUnitSphereProd (E k) ⁻¹' S) =
      {v : E k | v ∈ ball (0 : E k) η ∧ z (y₀ + v) ∈ ball x r} \ {0} := by
    ext v
    simp only [mem_image, mem_preimage, mem_setOf_eq, mem_diff, mem_singleton_iff, S,
      mem_ball_zero_iff]
    constructor
    · rintro ⟨⟨w, hw⟩, ⟨h1, h2⟩, rfl⟩
      have hne : w ≠ 0 := hw
      have hsmul : (homeomorphUnitSphereProd (E k) ⟨w, hw⟩).2.1 •
          (homeomorphUnitSphereProd (E k) ⟨w, hw⟩).1.1 = w := by
        simp [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
          smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne)]
      have hnorm : (homeomorphUnitSphereProd (E k) ⟨w, hw⟩).2.1 = ‖w‖ := by
        simp [homeomorphUnitSphereProd_apply_snd_coe]
      rw [hsmul] at h2
      rw [hnorm] at h1
      exact ⟨⟨h1, h2⟩, hne⟩
    · rintro ⟨⟨h1, h2⟩, hne⟩
      refine ⟨⟨v, hne⟩, ?_, rfl⟩
      have hsmul : (homeomorphUnitSphereProd (E k) ⟨v, hne⟩).2.1 •
          (homeomorphUnitSphereProd (E k) ⟨v, hne⟩).1.1 = v := by
        simp [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
          smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne)]
      have hnorm : (homeomorphUnitSphereProd (E k) ⟨v, hne⟩).2.1 = ‖v‖ := by
        simp [homeomorphUnitSphereProd_apply_snd_coe]
      rw [hsmul, hnorm]
      exact ⟨h1, h2⟩
  rw [himg, measure_diff_null (measure_singleton (0 : E k))]
  have hpre : {v : E k | v ∈ ball (0 : E k) η ∧ z (y₀ + v) ∈ ball x r} =
      (fun v : E k => y₀ + v) ⁻¹' {y : E k | y ∈ ball y₀ η ∧ z y ∈ ball x r} := by
    ext v
    simp [mem_ball, dist_eq_norm]
  rw [hpre, measure_preimage_add]

lemma expandsAt_of_normalCriterionAt {n k : ℕ} (hk : k ≠ 0)
    {f : E n → E k} {x : E n} (h : NormalCriterionAt f x) : ExpandsAt f x := by
  rcases h with ⟨_, z, mult, η, _, _, _, _, _, hfz, r₀, hr₀, hvol⟩
  refine ⟨r₀, hr₀, fun r hr hrr₀ => ?_⟩
  have h1 := hvol r hr hrr₀
  rw [normalQuadrature_eq_volume hk] at h1
  refine h1.trans (measure_mono ?_)
  intro y hy
  exact ⟨z y, hy.2, (hfz y hy.1).1⟩

lemma surjective_fderiv_of_expandsAt {n k : ℕ} (hk : k ≠ 0)
    {f : E n → E k} (hf : ContDiff ℝ ∞ f) {x : E n} (hexp : ExpandsAt f x) :
    Function.Surjective (fderiv ℝ f x) := by
  by_contra hnsurj
  set L : E n →L[ℝ] E k := fderiv ℝ f x
  have hne_top : LinearMap.range L.toLinearMap ≠ ⊤ := by
    intro htop
    apply hnsurj
    intro y
    have hy : y ∈ LinearMap.range L.toLinearMap := by rw [htop]; trivial
    exact hy
  have horth_ne : (LinearMap.range L.toLinearMap)ᗮ ≠ ⊥ := by
    intro hbot
    apply hne_top
    have := congrArg Submodule.orthogonal hbot
    simpa [Submodule.orthogonal_orthogonal] using this
  rcases Submodule.exists_mem_ne_zero_of_ne_bot horth_ne with ⟨w₀, hw₀_mem, hw₀_ne⟩
  set u : E k := ‖w₀‖⁻¹ • w₀
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  have hu_orth : ∀ v : E n, ⟪L v, u⟫ = 0 := by
    intro v
    have h1 : ⟪L v, w₀⟫ = 0 := hw₀_mem (L v) ⟨v, rfl⟩
    simp [u, inner_smul_right, h1]
  set M : ℝ := ‖L‖ + 1
  let A : ℕ → Set (E k) := fun m => {w : E k | ‖w‖ ≤ M ∧ |⟪w, u⟫| ≤ (m + 1 : ℝ)⁻¹}
  have hA_anti : Antitone A := by
    intro m₁ m₂ hm w hw
    refine ⟨hw.1, hw.2.trans ?_⟩
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hA_fin : volume (A 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (measure_closedBall_lt_top (μ := (volume : Measure (E k))) (x := (0 : E k)) (r := M)).ne ?_
    refine measure_mono fun w hw => ?_
    simpa [mem_closedBall_zero_iff] using hw.1
  have hA_meas : ∀ m, NullMeasurableSet (A m) volume := by
    intro m
    have hclosed : IsClosed (A m) := by
      have h1 : IsClosed {w : E k | ‖w‖ ≤ M} := isClosed_le continuous_norm continuous_const
      have h2 : IsClosed {w : E k | |⟪w, u⟫| ≤ (m + 1 : ℝ)⁻¹} :=
        isClosed_le (continuous_abs.comp (continuous_id.inner continuous_const)) continuous_const
      exact h1.inter h2
    exact hclosed.measurableSet.nullMeasurableSet
  have hA_inter : (⋂ m : ℕ, A m) ⊆ ((Submodule.span ℝ ({u} : Set (E k)))ᗮ : Set (E k)) := by
    intro w hw
    rw [mem_iInter] at hw
    have hzero : ⟪w, u⟫ = 0 := by
      have habs : |⟪w, u⟫| ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        rw [one_div] at hm
        have hwm := (hw m).2
        linarith
      exact abs_nonpos_iff.mp habs
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro y hy
    rw [Submodule.mem_span_singleton] at hy
    rcases hy with ⟨c, rfl⟩
    rw [inner_smul_left, real_inner_comm, hzero]
    simp
  have hsub_ne_top : (Submodule.span ℝ ({u} : Set (E k)))ᗮ ≠ ⊤ := by
    intro htop
    have hu_mem : u ∈ (Submodule.span ℝ ({u} : Set (E k)))ᗮ := by rw [htop]; trivial
    have h0 := hu_mem u (Submodule.subset_span (mem_singleton u))
    exact hu_ne (inner_self_eq_zero.mp h0)
  have hinter_zero : volume (⋂ m : ℕ, A m) = 0 := by
    refine measure_mono_null hA_inter ?_
    exact Measure.addHaar_submodule volume _ hsub_ne_top
  have htend : Tendsto (fun m => volume (A m)) atTop (𝓝 0) := by
    rw [← hinter_zero]
    exact tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, hA_fin⟩
  have hball_pos : (0 : ENNReal) < volume (ball (0 : E k) 1) :=
    measure_ball_pos volume (0 : E k) zero_lt_one
  have hball_fin : volume (ball (0 : E k) 1) ≠ ⊤ := (measure_ball_lt_top).ne
  have hev : ∀ᶠ m in atTop, volume (A m) < volume (ball (0 : E k) 1) :=
    htend.eventually (gt_mem_nhds hball_pos)
  rcases hev.exists with ⟨m, hm⟩
  set ε : ℝ := (m + 1 : ℝ)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 := by
    exact inv_le_one_of_one_le₀ (by linarith)
  have hfd : HasFDerivAt f L x := (hf.differentiable (by simp) x).hasFDerivAt
  have ho := hfd.isLittleO.bound hε_pos
  rw [Metric.eventually_nhds_iff] at ho
  rcases ho with ⟨δ, hδ, hδ_bound⟩
  rcases hexp with ⟨r₀, hr₀, hexp_r⟩
  set r : ℝ := min r₀ (δ / 2)
  have hr_pos : 0 < r := lt_min hr₀ (half_pos hδ)
  have hr_le : r ≤ r₀ := min_le_left _ _
  have hr_lt : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hsub_img : f '' ball x r ⊆ (fun w : E k => f x + w) '' (r • A m) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz_dist : dist z x < r := hz
    have hz_δ : dist z x < δ := hz_dist.trans hr_lt
    have hrem : ‖f z - f x - L (z - x)‖ ≤ ε * ‖z - x‖ := hδ_bound hz_δ
    have hzx_lt : ‖z - x‖ < r := by simpa [dist_eq_norm] using hz_dist
    set w : E k := r⁻¹ • (f z - f x)
    have hw_in : w ∈ A m := by
      refine ⟨?_, ?_⟩
      · have hnorm1 : ‖f z - f x‖ ≤ M * r := by
          have htri : ‖f z - f x‖ ≤ ‖f z - f x - L (z - x)‖ + ‖L (z - x)‖ := by
            have := norm_add_le (f z - f x - L (z - x)) (L (z - x))
            simpa [sub_add_cancel] using this
          have hL : ‖L (z - x)‖ ≤ ‖L‖ * ‖z - x‖ := L.le_opNorm (z - x)
          have h1 : ‖f z - f x‖ ≤ (ε + ‖L‖) * ‖z - x‖ := by linarith
          have h2 : (ε + ‖L‖) * ‖z - x‖ ≤ M * r := by
            have hL0 : 0 ≤ ‖L‖ := norm_nonneg L
            nlinarith
          exact h1.trans h2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
        exact (inv_mul_le_iff₀ hr_pos).mpr (by linarith)
      · have hinner : ⟪f z - f x, u⟫ = ⟪f z - f x - L (z - x), u⟫ := by
          rw [inner_sub_left (f z - f x) (L (z - x)), hu_orth (z - x), sub_zero]
        have habs : |⟪f z - f x, u⟫| ≤ ε * r := by
          rw [hinner]
          calc |⟪f z - f x - L (z - x), u⟫|
              ≤ ‖f z - f x - L (z - x)‖ * ‖u‖ := abs_real_inner_le_norm _ _
            _ = ‖f z - f x - L (z - x)‖ := by rw [hu_norm, mul_one]
            _ ≤ ε * ‖z - x‖ := hrem
            _ ≤ ε * r := mul_le_mul_of_nonneg_left hzx_lt.le hε_pos.le
        rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
        exact (inv_mul_le_iff₀ hr_pos).mpr (by linarith)
    refine ⟨r • w, Set.smul_mem_smul_set hw_in, ?_⟩
    simp [w, smul_smul, mul_inv_cancel₀ hr_pos.ne']
  have hvol_le : volume (f '' ball x r) ≤
      ENNReal.ofReal (r ^ Module.finrank ℝ (E k)) * volume (A m) := by
    calc volume (f '' ball x r)
        ≤ volume ((fun w : E k => f x + w) '' (r • A m)) := measure_mono hsub_img
      _ = volume (r • A m) := by
          rw [image_add_left, measure_preimage_add]
      _ = ENNReal.ofReal (r ^ Module.finrank ℝ (E k)) * volume (A m) := by
          rw [Measure.addHaar_smul_of_nonneg volume hr_pos.le]
  haveI : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  haveI : Nontrivial (E k) := inferInstance
  have hball_eq : volume (ball (0 : E k) r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ (E k)) * volume (ball (0 : E k) 1) := by
    rw [Measure.addHaar_ball volume (0 : E k) hr_pos.le]
  have hpow_pos : (0 : ENNReal) < ENNReal.ofReal (r ^ Module.finrank ℝ (E k)) :=
    ENNReal.ofReal_pos.mpr (pow_pos hr_pos _)
  have hpow_ne_top : ENNReal.ofReal (r ^ Module.finrank ℝ (E k)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hstrict : volume (f '' ball x r) < volume (ball (0 : E k) r) := by
    refine hvol_le.trans_lt ?_
    rw [hball_eq]
    exact ENNReal.mul_lt_mul_right hpow_pos.ne' hpow_ne_top hm
  exact hstrict.not_ge (hexp_r r hr_pos hr_le)

lemma injective_adjoint_of_surjective {n k : ℕ} {A : E n →L[ℝ] E k}
    (hsurj : Function.Surjective A) : Function.Injective A.adjoint := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  rcases hsurj y with ⟨v, hv⟩
  have h0 : ⟪y, y⟫ = 0 := by
    calc ⟪y, y⟫ = ⟪A v, y⟫ := by rw [hv]
      _ = ⟪v, A.adjoint y⟫ := (ContinuousLinearMap.adjoint_inner_right A v y).symm
      _ = 0 := by rw [hy, inner_zero_right]
  exact inner_self_eq_zero.mp h0

lemma surjective_of_injective_adjoint {n k : ℕ} {A : E n →L[ℝ] E k}
    (hinj : Function.Injective A.adjoint) : Function.Surjective A := by
  have hker : A.adjoint.ker = ⊥ := by
    ext y
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    exact ⟨fun h => hinj (by simpa using h), fun h => by simp [h]⟩
  have horth : A.rangeᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range, hker]
  have hrange : A.range = ⊤ := by
    have := congrArg Submodule.orthogonal horth
    simpa [Submodule.orthogonal_orthogonal] using this
  intro y
  have hy : y ∈ A.range := by rw [hrange]; trivial
  exact hy

lemma comp_adjoint_equiv {n k : ℕ} {A : E n →L[ℝ] E k}
    (hsurj : Function.Surjective A) :
    ∃ e : E k ≃L[ℝ] E k, (e : E k →L[ℝ] E k) = A.comp A.adjoint := by
  have hinj : Function.Injective (A.comp A.adjoint) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h0 : ‖A.adjoint y‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left A (A.adjoint y) y]
      have hy' : A (A.adjoint y) = 0 := hy
      rw [hy', inner_zero_right]
    have hadj0 : A.adjoint y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    exact injective_adjoint_of_surjective hsurj (by simpa using hadj0)
  let leq : E k ≃ₗ[ℝ] E k := LinearEquiv.ofInjectiveEndo (A.comp A.adjoint).toLinearMap hinj
  refine ⟨leq.toContinuousLinearEquiv, ContinuousLinearMap.ext fun y => rfl⟩

lemma normalMap_deriv_equiv {n k : ℕ} {A : E n →L[ℝ] E k}
    (hsurj : Function.Surjective A) :
    ∃ e : (E n × E k) ≃L[ℝ] (E n × E k),
      ∀ p : E n × E k, e p = (p.1 - A.adjoint p.2, A p.1) := by
  let L : (E n × E k) →L[ℝ] (E n × E k) :=
    (ContinuousLinearMap.fst ℝ (E n) (E k) - A.adjoint.comp (ContinuousLinearMap.snd ℝ (E n) (E k))).prod
      (A.comp (ContinuousLinearMap.fst ℝ (E n) (E k)))
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dz, dμ⟩ h
    have h1 : dz - A.adjoint dμ = 0 := congrArg Prod.fst h
    have h2 : A dz = 0 := congrArg Prod.snd h
    have hdz : dz = A.adjoint dμ := sub_eq_zero.mp h1
    have hcomp : A (A.adjoint dμ) = 0 := by rw [← hdz, h2]
    have h0 : ‖A.adjoint dμ‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left A (A.adjoint dμ) dμ,
        hcomp, inner_zero_right]
    have hadj0 : A.adjoint dμ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hdμ : dμ = 0 := injective_adjoint_of_surjective hsurj (by simpa using hadj0)
    exact Prod.ext (by simp [hdz, hadj0]) hdμ
  let leq : (E n × E k) ≃ₗ[ℝ] (E n × E k) := LinearEquiv.ofInjectiveEndo L.toLinearMap hinj
  refine ⟨leq.toContinuousLinearEquiv, fun p => rfl⟩

lemma lagrange_orth_ker {n k : ℕ} {f : E n → E k} (hf : ContDiff ℝ ∞ f)
    {x w : E n} {r : ℝ} (hw_ball : w ∈ ball x r)
    (hsurj : Function.Surjective (fderiv ℝ f w))
    (hmin : IsMinOn (fun u => ‖u - x‖ ^ 2) (closedBall x r ∩ f ⁻¹' {f w}) w) :
    w - x ∈ (LinearMap.ker (fderiv ℝ f w).toLinearMap)ᗮ := by
  set A : E n →L[ℝ] E k := fderiv ℝ f w
  rw [Submodule.mem_orthogonal']
  intro v hv
  have hAv : A v = 0 := hv
  rcases comp_adjoint_equiv hsurj with ⟨eAA, heAA⟩
  let Ψ : ℝ × E k → ℝ × E k := fun p => (p.1, f (w + p.1 • v + A.adjoint p.2))
  let LΨ : (ℝ × E k) ≃L[ℝ] (ℝ × E k) := ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) eAA
  have hΨ_cd : ContDiff ℝ ∞ Ψ := by
    refine contDiff_fst.prodMk ?_
    refine hf.comp ?_
    refine (contDiff_const.add (contDiff_fst.smul contDiff_const)).add ?_
    exact A.adjoint.contDiff.comp contDiff_snd
  have hΨ_deriv : HasFDerivAt Ψ (LΨ : (ℝ × E k) →L[ℝ] (ℝ × E k)) (0, 0) := by
    have hinner : HasFDerivAt (fun p : ℝ × E k => w + p.1 • v + A.adjoint p.2)
        (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).comp
          (ContinuousLinearMap.fst ℝ ℝ (E k))) +
          A.adjoint.comp (ContinuousLinearMap.snd ℝ ℝ (E k))) (0, 0) := by
      have h1 : HasFDerivAt (fun p : ℝ × E k => p.1 • v)
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).comp
            (ContinuousLinearMap.fst ℝ ℝ (E k))) ((0 : ℝ), (0 : E k)) := by
        exact ((hasFDerivAt_id (0 : ℝ)).smul_const v).comp ((0 : ℝ), (0 : E k))
          (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : E k))))
      have h2 : HasFDerivAt (fun p : ℝ × E k => w + p.1 • v)
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).comp
            (ContinuousLinearMap.fst ℝ ℝ (E k))) ((0 : ℝ), (0 : E k)) :=
        h1.const_add w
      have h3 : HasFDerivAt (fun p : ℝ × E k => A.adjoint p.2)
          (A.adjoint.comp (ContinuousLinearMap.snd ℝ ℝ (E k))) ((0 : ℝ), (0 : E k)) :=
        A.adjoint.hasFDerivAt.comp ((0 : ℝ), (0 : E k))
          (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : E k))))
      exact h2.add h3
    have hf_at : HasFDerivAt f A (w + (0 : ℝ) • v + A.adjoint (0 : E k)) := by
      simpa using (hf.differentiable (by simp) w).hasFDerivAt
    have hcomp := hf_at.comp ((0 : ℝ), (0 : E k)) hinner
    have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : E k)))).prodMk hcomp
    have hder_eq :
        (ContinuousLinearMap.fst ℝ ℝ (E k)).prod
          (A.comp
            (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).comp
              (ContinuousLinearMap.fst ℝ ℝ (E k))) +
              A.adjoint.comp (ContinuousLinearMap.snd ℝ ℝ (E k)))) =
        (LΨ : (ℝ × E k) →L[ℝ] (ℝ × E k)) := by
      refine ContinuousLinearMap.ext fun ⟨dt, dμ⟩ => Prod.ext ?_ ?_
      · simp [LΨ]
      · simp [LΨ, heAA, hAv]
    rwa [hder_eq] at hprod
  let φ := hΨ_cd.contDiffAt.toOpenPartialHomeomorph Ψ hΨ_deriv (by simp)
  let γ : ℝ → E n := fun t => w + t • v + A.adjoint (φ.symm (t, f w)).2
  have hΨ0 : Ψ (0, 0) = (0, f w) := by simp [Ψ]
  have hsrc0 : ((0 : ℝ), (0 : E k)) ∈ φ.source :=
    hΨ_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hΨ_deriv (by simp)
  have htgt0 : ((0 : ℝ), f w) ∈ φ.target := by
    rw [← hΨ0]
    exact hΨ_cd.contDiffAt.image_mem_toOpenPartialHomeomorph_target hΨ_deriv (by simp)
  have hsymm0 : φ.symm (0, f w) = (0, 0) := by
    rw [← hΨ0]
    exact φ.left_inv hsrc0
  have hγ0 : γ 0 = w := by simp [γ, hsymm0]
  have hsymm_deriv : HasFDerivAt φ.symm (LΨ.symm : (ℝ × E k) →L[ℝ] (ℝ × E k)) (0, f w) := by
    have h := (hΨ_cd.contDiffAt.hasStrictFDerivAt' hΨ_deriv (by simp)).to_localInverse
    simpa [φ, ContDiffAt.toOpenPartialHomeomorph, HasStrictFDerivAt.toOpenPartialHomeomorph,
      HasStrictFDerivAt.localInverse, hΨ0] using h.hasFDerivAt
  have hpath_deriv : HasDerivAt (fun t : ℝ => φ.symm (t, f w)) (1, (0 : E k)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t, f w)) (1, (0 : E k)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (f w))
    have h2 := hsymm_deriv.comp_hasDerivAt (0 : ℝ) h1
    have hval : (LΨ.symm : (ℝ × E k) →L[ℝ] (ℝ × E k)) (1, (0 : E k)) = (1, (0 : E k)) := by
      apply LΨ.injective
      simp [LΨ]
    rwa [hval] at h2
  have hμ_deriv : HasDerivAt (fun t : ℝ => (φ.symm (t, f w)).2) (0 : E k) 0 := by
    have h := (ContinuousLinearMap.snd ℝ ℝ (E k)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath_deriv
    exact h
  have hγ_deriv : HasDerivAt γ v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
      have hsm : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const v
      rw [one_smul] at hsm
      exact hsm.const_add w
    have h2 : HasDerivAt (fun t : ℝ => A.adjoint (φ.symm (t, f w)).2) 0 0 := by
      have hc := A.adjoint.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hμ_deriv
      rw [map_zero] at hc
      exact hc
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ closedBall x r ∩ f ⁻¹' {f w} := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (t, f w) ∈ φ.target :=
      ((continuous_id.prodMk continuous_const).continuousAt).eventually (φ.open_target.mem_nhds htgt0)
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ ball x r := by
      have hcont : ContinuousAt γ 0 := hγ_deriv.continuousAt
      exact hcont.eventually (isOpen_ball.mem_nhds (by rwa [hγ0]))
    filter_upwards [h1, h2] with t ht1 ht2
    refine ⟨ball_subset_closedBall ht2, ?_⟩
    have hright : Ψ (φ.symm (t, f w)) = (t, f w) := φ.right_inv ht1
    have hfst : (φ.symm (t, f w)).1 = t := congrArg Prod.fst hright
    have hsnd : f (w + (φ.symm (t, f w)).1 • v + A.adjoint (φ.symm (t, f w)).2) = f w :=
      congrArg Prod.snd hright
    rw [hfst] at hsnd
    exact hsnd
  have hlocmin : IsLocalMin (fun t : ℝ => ‖γ t - x‖ ^ 2) 0 := by
    filter_upwards [hγ_mem] with t ht
    simpa [hγ0] using hmin ht
  have hsq_deriv : HasDerivAt (fun t : ℝ => ‖γ t - x‖ ^ 2) (2 * inner ℝ (w - x) v) (0 : ℝ) := by
    have hsub : HasDerivAt (fun t : ℝ => γ t - x) v 0 := hγ_deriv.sub_const x
    have h := hsub.inner ℝ hsub
    have hfun : (fun t : ℝ => ‖γ t - x‖ ^ 2) = fun t => inner ℝ (γ t - x) (γ t - x) := by
      ext t
      exact (real_inner_self_eq_norm_sq _).symm
    have hval : inner ℝ (γ 0 - x) v + inner ℝ v (γ 0 - x) = 2 * inner ℝ (w - x) v := by
      rw [hγ0, real_inner_comm v (w - x)]
      ring
    rw [hfun, ← hval]
    exact h
  have hzero := hlocmin.hasDerivAt_eq_zero hsq_deriv
  linarith

set_option maxHeartbeats 800000 in
lemma normalCriterionAt_of_expandsAt {n k : ℕ} (hk : k ≠ 0)
    {f : E n → E k} (hf : ContDiff ℝ ∞ f) {x : E n} (hexp : ExpandsAt f x) :
    NormalCriterionAt f x := by
  have hsurj : Function.Surjective (fderiv ℝ f x) := surjective_fderiv_of_expandsAt hk hf hexp
  refine ⟨hsurj, ?_⟩
  let G : E n × E k → E n × E k := fun p => (p.1 - x - (fderiv ℝ f p.1).adjoint p.2, f p.1)
  have hadj_cd : ContDiff ℝ ∞ (fun u : E n => (fderiv ℝ f u).adjoint) := by
    have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    exact ContinuousLinearMap.adjoint.toContinuousLinearEquiv.contDiff.comp hf'
  have hG_cd : ContDiff ℝ ∞ G :=
    ((contDiff_fst.sub contDiff_const).sub
      ((hadj_cd.comp contDiff_fst).clm_apply contDiff_snd)).prodMk (hf.comp contDiff_fst)
  rcases normalMap_deriv_equiv hsurj with ⟨eG, heG⟩
  have hG_deriv : HasFDerivAt G (eG : (E n × E k) →L[ℝ] (E n × E k)) (x, 0) := by
    have h1 : HasFDerivAt (fun p : E n × E k => p.1 - x)
        (ContinuousLinearMap.fst ℝ (E n) (E k)) (x, 0) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : E k)))).sub_const x
    have hA : HasFDerivAt (fun p : E n × E k => (fderiv ℝ f p.1).adjoint)
        (fderiv ℝ (fun p : E n × E k => (fderiv ℝ f p.1).adjoint) (x, 0)) (x, 0) :=
      ((hadj_cd.comp contDiff_fst).differentiable (by simp) (x, 0)).hasFDerivAt
    have h2 : HasFDerivAt (fun p : E n × E k => (fderiv ℝ f p.1).adjoint p.2)
        ((fderiv ℝ f x).adjoint.comp (ContinuousLinearMap.snd ℝ (E n) (E k))) (x, 0) := by
      have hclm := hA.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, (0 : E k))))
      have hclm_eq :
          (fderiv ℝ f (x, (0 : E k)).1).adjoint.comp (ContinuousLinearMap.snd ℝ (E n) (E k)) +
            (fderiv ℝ (fun p : E n × E k => (fderiv ℝ f p.1).adjoint) (x, (0 : E k))).flip
              (x, (0 : E k)).2 =
          (fderiv ℝ f x).adjoint.comp (ContinuousLinearMap.snd ℝ (E n) (E k)) :=
        ContinuousLinearMap.ext fun p => by simp
      rwa [hclm_eq] at hclm
    have h3 : HasFDerivAt (fun p : E n × E k => f p.1)
        ((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ (E n) (E k))) (x, 0) :=
      (hf.differentiable (by simp) x).hasFDerivAt.comp (x, 0) hasFDerivAt_fst
    have hprod := (h1.sub h2).prodMk h3
    have hder_eq :
        ((ContinuousLinearMap.fst ℝ (E n) (E k) -
            (fderiv ℝ f x).adjoint.comp (ContinuousLinearMap.snd ℝ (E n) (E k))).prod
          ((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ (E n) (E k)))) =
        (eG : (E n × E k) →L[ℝ] (E n × E k)) :=
      ContinuousLinearMap.ext fun p => (heG p).symm
    rwa [hder_eq] at hprod
  let φ := hG_cd.contDiffAt.toOpenPartialHomeomorph G hG_deriv (by simp)
  have hG0 : G (x, 0) = (0, f x) := by simp [G]
  have hsrc0 : (x, (0 : E k)) ∈ φ.source :=
    hG_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hG_deriv (by simp)
  have htgt0 : ((0 : E n), f x) ∈ φ.target := by
    rw [← hG0]
    exact hG_cd.contDiffAt.image_mem_toOpenPartialHomeomorph_target hG_deriv (by simp)
  rcases Metric.isOpen_iff.mp φ.open_target (0, f x) htgt0 with ⟨η, hη, hball_tgt⟩
  let z : E k → E n := fun y => (φ.symm (0, y)).1
  let mult : E k → E k := fun y => (φ.symm (0, y)).2
  have hsymm0 : φ.symm (0, f x) = (x, 0) := by
    rw [← hG0]
    exact φ.left_inv hsrc0
  have hsymm_cd : ContDiffAt ℝ ∞ φ.symm (0, f x) := by
    have h := hG_cd.contDiffAt.to_localInverse hG_deriv (by simp)
    simpa [φ, ContDiffAt.toOpenPartialHomeomorph, ContDiffAt.localInverse,
      HasStrictFDerivAt.toOpenPartialHomeomorph, HasStrictFDerivAt.localInverse, hG0] using h
  have hslice_cd : ContDiffAt ℝ ∞ (fun y : E k => φ.symm (0, y)) (f x) :=
    hsymm_cd.comp (f x) (contDiffAt_const.prodMk contDiffAt_id)
  have hz_cd : ContDiffAt ℝ ∞ z (f x) := contDiffAt_fst.comp (f x) hslice_cd
  have hmult_cd : ContDiffAt ℝ ∞ mult (f x) := contDiffAt_snd.comp (f x) hslice_cd
  have hnorm_eq : ∀ y ∈ ball (f x) η, f (z y) = y ∧ z y - x = (fderiv ℝ f (z y)).adjoint (mult y) := by
    intro y hy
    have hmem : ((0 : E n), y) ∈ φ.target := by
      apply hball_tgt
      simpa [Metric.mem_ball, Prod.dist_eq] using hy
    have hright : G (φ.symm (0, y)) = (0, y) := φ.right_inv hmem
    have h1 : z y - x - (fderiv ℝ f (z y)).adjoint (mult y) = 0 := congrArg Prod.fst hright
    have h2 : f (z y) = y := congrArg Prod.snd hright
    exact ⟨h2, sub_eq_zero.mp h1⟩
  -- Now prove the volume inequality for small r
  rcases Metric.isOpen_iff.mp φ.open_source (x, 0) hsrc0 with ⟨δ₃, hδ₃, hball_src⟩
  have hf_cont : ContinuousAt f x := (hf.continuous).continuousAt
  rcases Metric.continuousAt_iff.mp hf_cont η hη with ⟨δ₁, hδ₁, hδ₁_map⟩
  -- Uniform lower bound on (fderiv ℝ f w).adjoint near x
  rcases comp_adjoint_equiv hsurj with ⟨eAA, heAA⟩
  set C₀ : ℝ := ‖(eAA.symm : E k →L[ℝ] E k)‖ * ‖fderiv ℝ f x‖ + 1
  have hC₀_pos : 0 < C₀ := by positivity
  set c : ℝ := C₀⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hC₀_pos
  have hbound_x : ∀ μ : E k, c * ‖μ‖ ≤ ‖(fderiv ℝ f x).adjoint μ‖ := by
    intro μ
    have h1 : ‖μ‖ ≤ C₀ * ‖(fderiv ℝ f x).adjoint μ‖ := by
      have heq : μ = eAA.symm ((fderiv ℝ f x) ((fderiv ℝ f x).adjoint μ)) := by
        have : (eAA : E k →L[ℝ] E k) μ = (fderiv ℝ f x) ((fderiv ℝ f x).adjoint μ) := by
          rw [heAA]; rfl
        rw [← this]
        exact (eAA.symm_apply_apply μ).symm
      calc ‖μ‖ = ‖eAA.symm ((fderiv ℝ f x) ((fderiv ℝ f x).adjoint μ))‖ := congrArg norm heq
        _ ≤ ‖(eAA.symm : E k →L[ℝ] E k)‖ * ‖(fderiv ℝ f x) ((fderiv ℝ f x).adjoint μ)‖ :=
            (eAA.symm : E k →L[ℝ] E k).le_opNorm _
        _ ≤ ‖(eAA.symm : E k →L[ℝ] E k)‖ * (‖fderiv ℝ f x‖ * ‖(fderiv ℝ f x).adjoint μ‖) := by
            gcongr
            exact (fderiv ℝ f x).le_opNorm _
        _ ≤ C₀ * ‖(fderiv ℝ f x).adjoint μ‖ := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            simp only [C₀, le_add_iff_nonneg_right, zero_le_one]
    exact (inv_mul_le_iff₀ hC₀_pos).mpr h1
  have hadj_cont : ContinuousAt (fun u : E n => (fderiv ℝ f u).adjoint) x :=
    hadj_cd.continuous.continuousAt
  rcases Metric.continuousAt_iff.mp hadj_cont (c / 2) (half_pos hc_pos) with ⟨δ₂, hδ₂, hδ₂_map⟩
  have hbound_w : ∀ w ∈ ball x δ₂, ∀ μ : E k, (c / 2) * ‖μ‖ ≤ ‖(fderiv ℝ f w).adjoint μ‖ := by
    intro w hw μ
    have hdiff : ‖(fderiv ℝ f w).adjoint - (fderiv ℝ f x).adjoint‖ < c / 2 := by
      simpa [dist_eq_norm] using hδ₂_map hw
    have h1 := hbound_x μ
    have h2 : ‖(fderiv ℝ f x).adjoint μ‖ - ‖(fderiv ℝ f w).adjoint μ‖ ≤
        ‖((fderiv ℝ f w).adjoint - (fderiv ℝ f x).adjoint) μ‖ := by
      have := norm_sub_norm_le ((fderiv ℝ f x).adjoint μ) ((fderiv ℝ f w).adjoint μ)
      simpa [norm_sub_rev] using this
    have h3 : ‖((fderiv ℝ f w).adjoint - (fderiv ℝ f x).adjoint) μ‖ ≤
        ‖(fderiv ℝ f w).adjoint - (fderiv ℝ f x).adjoint‖ * ‖μ‖ :=
      ContinuousLinearMap.le_opNorm _ μ
    have h4 : ‖(fderiv ℝ f w).adjoint - (fderiv ℝ f x).adjoint‖ * ‖μ‖ ≤ (c / 2) * ‖μ‖ :=
      mul_le_mul_of_nonneg_right hdiff.le (norm_nonneg μ)
    linarith only [h1, h2, h3, h4]
  rcases hexp with ⟨r₀, hr₀, hexp_r⟩
  set r₁ : ℝ := min r₀ (min δ₁ (min δ₂ (min δ₃ ((c / 2) * δ₃))))
  have hr₁_pos : 0 < r₁ := by
    refine lt_min hr₀ (lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ ?_)))
    exact mul_pos (half_pos hc_pos) hδ₃
  refine ⟨z, mult, η, hη, congrArg Prod.fst hsymm0, congrArg Prod.snd hsymm0,
    hz_cd, hmult_cd, hnorm_eq, r₁, hr₁_pos, fun r hr hrr₁ => ?_⟩
  have hvol_exp := hexp_r r hr (hrr₁.trans (min_le_left _ _))
  rw [normalQuadrature_eq_volume hk]
  refine hvol_exp.trans (measure_mono ?_)
  rintro y ⟨u₀, hu₀, rfl⟩
  have hr_δ₁ : r ≤ δ₁ := hrr₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_δ₂ : r ≤ δ₂ := hrr₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_δ₃ : r ≤ δ₃ := hrr₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hr_cδ₃ : r ≤ (c / 2) * δ₃ := hrr₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hy_η : f u₀ ∈ ball (f x) η := by
    exact hδ₁_map (lt_of_lt_of_le hu₀ hr_δ₁)
  -- Find minimizer of ‖u - x‖^2 on closedBall x r ∩ f ⁻¹' {f u₀}
  let K : Set (E n) := closedBall x r ∩ f ⁻¹' {f u₀}
  have hK_comp : IsCompact K :=
    (isCompact_closedBall x r).inter_right (isClosed_singleton.preimage hf.continuous)
  have hK_ne : K.Nonempty := ⟨u₀, ball_subset_closedBall hu₀, rfl⟩
  have hobj_cont : ContinuousOn (fun u : E n => ‖u - x‖ ^ 2) K :=
    ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  rcases hK_comp.exists_isMinOn hK_ne hobj_cont with ⟨w, hw_K, hw_min⟩
  have hfw : f w = f u₀ := hw_K.2
  have hw_ball : w ∈ ball x r := by
    have hle : ‖w - x‖ ^ 2 ≤ ‖u₀ - x‖ ^ 2 := hw_min ⟨ball_subset_closedBall hu₀, rfl⟩
    have hdist_le : ‖w - x‖ ≤ ‖u₀ - x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
    have hu₀_lt : ‖u₀ - x‖ < r := by simpa [mem_ball, dist_eq_norm] using hu₀
    simpa [mem_ball, dist_eq_norm] using hdist_le.trans_lt hu₀_lt
  have hw_δ₂ : w ∈ ball x δ₂ := lt_of_lt_of_le hw_ball hr_δ₂
  have hw_adj_inj : Function.Injective (fderiv ℝ f w).adjoint := by
    intro μ₁ μ₂ hμ
    have hsub : (fderiv ℝ f w).adjoint (μ₁ - μ₂) = 0 := by
      rw [map_sub, hμ, sub_self]
    have hle : (c / 2) * ‖μ₁ - μ₂‖ ≤ 0 := by
      have := hbound_w w hw_δ₂ (μ₁ - μ₂)
      rwa [hsub, norm_zero] at this
    have hnorm0 : ‖μ₁ - μ₂‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle (half_pos hc_pos)) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hw_surj : Function.Surjective (fderiv ℝ f w) := surjective_of_injective_adjoint hw_adj_inj
  have hw_orth : w - x ∈ (LinearMap.ker (fderiv ℝ f w).toLinearMap)ᗮ := by
    refine lagrange_orth_ker hf hw_ball hw_surj ?_
    simpa [hfw] using hw_min
  have hw_range : w - x ∈ LinearMap.range (fderiv ℝ f w).toLinearMap.adjoint := by
    rw [← LinearMap.orthogonal_ker (fderiv ℝ f w).toLinearMap]
    exact hw_orth
  rcases hw_range with ⟨μ, hμ⟩
  have hμ_eq : w - x = (fderiv ℝ f w).adjoint μ := by
    rw [← hμ]
    rfl
  have hμ_lt : ‖μ‖ < δ₃ := by
    have h1 : (c / 2) * ‖μ‖ ≤ ‖w - x‖ := by
      have := hbound_w w hw_δ₂ μ
      rwa [← hμ_eq] at this
    have h2 : ‖w - x‖ < r := by simpa [mem_ball, dist_eq_norm] using hw_ball
    exact lt_of_mul_lt_mul_left (h1.trans_lt (h2.trans_le hr_cδ₃)) (half_pos hc_pos).le
  have hw_lt : ‖w - x‖ < δ₃ := lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hw_ball) hr_δ₃
  have hmem_src : (w, μ) ∈ φ.source := by
    apply hball_src
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [dist_eq_norm] using hw_lt, by simpa [dist_eq_norm] using hμ_lt⟩
  have hGw : G (w, μ) = (0, f u₀) :=
    Prod.ext (by simp [G, hμ_eq]) hfw
  have hzw : z (f u₀) = w := by
    have hleft : φ.symm (0, f u₀) = (w, μ) := by
      rw [← hGw]
      exact φ.left_inv hmem_src
    exact congrArg Prod.fst hleft
  exact ⟨hy_η, by rwa [hzw]⟩

end OMA.P_mo_108146

theorem OMA.solution : type_of% @OMA.S_mo_108146.main := by
  intro n k f hf x
  constructor
  · intro hexp
    by_cases hk : k = 0
    · exact Or.inl hk
    · exact Or.inr (OMA.P_mo_108146.normalCriterionAt_of_expandsAt hk hf hexp)
  · rintro (rfl | hcrit)
    · exact OMA.P_mo_108146.expandsAt_of_zero f x
    · by_cases hk : k = 0
      · subst hk
        exact OMA.P_mo_108146.expandsAt_of_zero f x
      · exact OMA.P_mo_108146.expandsAt_of_normalCriterionAt hk hcrit
